import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2107561 : Store4 := (node (node (node (node (node (lf 548883) (lf 33539064487979) (lf 811075) (lf 548883)) (node (lf 0x6c82e4132097) (lf 565315) (lf 62129856897103) (lf 0x6c82e4132097)) (node (lf 1351717) (lf 0xda06703301960c2) (lf 0x8083fc1de0bf) (lf 1351717)) (node (lf 11879686309) (lf 0x6f03601ae0c6) (lf 3178833) (lf 11879686309))) (node (node (lf 1679533) (lf 4094124061) (lf 60480052543526) (lf 1679533)) (node (lf 0x6d8274136093) (lf 0x28c056027012008e042) (lf 0x7f83c41de0e7) (lf 0x6d8274136093)) (node (lf 0x7382bc1520a7) (lf 6376005711) (lf 3350935) (lf 0x7382bc1520a7)) (node (lf 16040452267) (lf 0x6f836c19609b) (lf 0x5b02a006c028) (lf 16040452267))) (node (node (lf 1677893651) (lf 69823216705591) (lf 0x7803a41900a8) (lf 1677893651)) (node (lf 14832345243) (lf 44535120453701) (lf 1974385) (lf 14832345243)) (node (lf 0x1d00b80548298148088) (lf 5436465225) (lf 3178773) (lf 0x1d00b80548298148088)) (node (lf 0x7802c415c0ac) (lf 6376087639) (lf 0x7302d80cc036) (lf 0x7802c415c0ac))) (node (node (lf 0x6b827c132097) (lf 34088887451680) (lf 7315742797) (lf 0x6b827c132097)) (node (lf 14966841503) (lf 1663051) (lf 6577340466) (lf 14966841503)) (node (lf 0xba05702b01560a2) (lf 5839151123) (lf 3162411) (lf 0xba05702b01560a2)) (node (lf 0x5f02e016e096) (lf 0x7f837c1b60cf) (lf 0x7f03580fc056) (lf 0x5f02e016e096)))) (node (node (node (lf 1597587) (lf 0x3e01e00ec06401a) (lf 6913024035) (lf 1597587)) (node (lf 0x1b00b804c8258128088) (lf 0x66032018a0c2) (lf 69826438324327) (lf 0x1b00b804c8258128088)) (node (lf 95119098552483) (lf 5436448837) (lf 0x8003fc1dc0be) (lf 95119098552483)) (node (lf 3288719399) (lf 0x6f035c18c096) (lf 3342701) (lf 3288719399))) (node (node (lf 1695903) (lf 1564735) (lf 0x7703a01ce0c6) (lf 1695903)) (node (lf 0x6d82ec13e09b) (lf 0x73832418e0c3) (lf 0x7f83c41de0af) (lf 0x6d82ec13e09b)) (node (lf 0x7382dc14e0a3) (lf 7449731143) (lf 3178765) (lf 0x7382dc14e0a3)) (node (lf 0x1dc0be05802bc1540a6) (lf 0x6e036c19409a) (lf 0x7f02a00fc028) (lf 0x1dc0be05802bc1540a6))) (node (node (lf 10470203538) (lf 69823216672799) (lf 0x6c035818809402a) (lf 10470203538)) (node (lf 1302559) (lf 0x74832418e0c5) (lf 62129722499121) (lf 1302559)) (node (lf 58827831894059) (lf 7583965257) (lf 3277079) (lf 58827831894059)) (node (lf 3691405331) (lf 6376054863) (lf 0x6402e809003a) (lf 3691405331))) (node (node (lf 0x6b82dc13e097) (lf 4765294659) (lf 0x2d807003681a809802c) (lf 0x6b82dc13e097)) (node (lf 270365) (lf 0x29405a0270130096042) (lf 17248919773) (lf 270365)) (node (lf 3020251173) (lf 5570600981) (lf 3195187) (lf 3020251173)) (node (lf 1515577) (lf 0xdf06d035819c09e) (lf 0x7f03980fc066) (lf 1515577)))) (node (node (node (lf 0x840120030009) (lf 0x5f82ec15609b) (lf 6644342821) (lf 0x840120030009)) (node (lf 32437673631771) (lf 1630279) (lf 69826438324271) (lf 32437673631771)) (node (lf 56628003282983) (lf 14027432139) (lf 17249059056) (lf 56628003282983)) (node (lf 4228243495) (lf 1794139) (lf 3187075) (lf 4228243495))) (node (node (lf 1543675923) (lf 8523341883) (lf 0x77039c18c0a6) (lf 1543675923)) (node (lf 2214830101) (lf 0x6b833c18e0c3) (lf 0x7f83bc1d60cf) (lf 2214830101)) (node (lf 1384489) (lf 13893198023) (lf 3293453) (lf 1384489)) (node (lf 3288703017) (lf 6241869901) (lf 1753174) (lf 3288703017))) (node (node (lf 47832447000599) (lf 0x7f82fc1760af) (lf 0x7703b01d60ca) (lf 47832447000599)) (node (lf 6375596055) (lf 0x7483441920c5) (lf 62129655382064) (lf 6375596055)) (node (lf 0x7582bc15a0ab) (lf 0x6883381980c8) (lf 3178789) (lf 0x7582bc15a0ab)) (node (lf 1499191) (lf 8523603999) (lf 0x7802e80e003a) (lf 1499191))) (node (node (lf 18143619768341) (lf 6644359235) (lf 15906726093) (lf 18143619768341)) (node (lf 1335331) (lf 0x75833c19a0cb) (lf 0x8003b01b80bc) (lf 1335331)) (node (lf 4094009381) (lf 6174572564) (lf 3162439) (lf 4094009381)) (node (lf 3825655849) (lf 6376005665) (lf 3825655849) (lf 3825655849)))) (node (node (node (lf 630829) (lf 0x5e02ec15409a) (lf 7248314404) (lf 630829)) (node (lf 0x23405a00f0070036012) (lf 56630151028807) (lf 0x7883bc1d60e7) (lf 0x23405a00f0070036012)) (node (lf 0x24c03601700a004e022) (lf 14027432133) (lf 3219847) (lf 0x24c03601700a004e022)) (node (lf 11879702695) (lf 0x5c02d814809401a) (lf 0x5d0260074018) (lf 11879702695))) (node (node (lf 0xa403200d0058028013) (lf 8523341871) (lf 0x7883a41920a9) (lf 0xa403200d0058028013)) (node (lf 6241361941) (lf 0xd6067032018e0c2) (lf 0x1fc0f007783a81cc0ce) (lf 6241361941)) (node (lf 0x3801800a4048008) (lf 16040714439) (lf 3244303) (lf 0x3801800a4048008)) (node (lf 97318524526761) (lf 761885) (lf 1966192) (lf 97318524526761))) (node (node (lf 47832447049751) (lf 0xbf05d02d815c09e) (lf 0x7703ac1940aa) (lf 47832447049751)) (node (lf 12819095707) (lf 0x1b00d00648318188088) (lf 0x2000f107703b01a00b0) (lf 12819095707)) (node (lf 0x5d82bc1560a3) (lf 680003) (lf 3162407) (lf 0x5d82bc1560a3)) (node (lf 0x3e01c00dc04c016) (lf 69825364418591) (lf 0x6d03580b4056) (lf 0x3e01c00dc04c016))) (node (node (lf 0x380100064028008) (lf 13624729795) (lf 69826572574827) (lf 0x380100064028008)) (node (lf 3422871587) (lf 0x6d833c1960c3) (lf 8523726910) (lf 3422871587)) (node (lf 11879686315) (lf 51682885648406) (lf 3342663) (lf 11879686315)) (node (lf 0x5c82dc152099) (lf 6308888608) (lf 0x5c82dc152099) (lf 0x5c82dc152099))))) (node (node (node (node (lf 548899) (lf 33539064487963) (lf 811043) (lf 548899)) (node (lf 0x6c82e4132095) (lf 598085) (lf 62129856897071) (lf 0x6c82e4132095)) (node (lf 2751766563) (lf 0xea06703301960c2) (lf 0x8083fc1be0bf) (lf 2751766563)) (node (lf 15906349229) (lf 0x6f03601ae096) (lf 3211601) (lf 15906349229))) (node (node (lf 13691617436) (lf 0x13c01e80e805801c) (lf 56631426072614) (lf 13691617436)) (node (lf 0x6d82ec13a09b) (lf 0x28c066027012008e042) (lf 0x7883bc1ce0cf) (lf 0x6d82ec13a09b)) (node (lf 0x7382dc1520a7) (lf 7449747535) (lf 3178761) (lf 0x7382dc1520a7)) (node (lf 12819226791) (lf 0x6f03701b60ca) (lf 0x5d02a0074028) (lf 12819226791))) (node (node (lf 1946329107) (lf 69823216705583) (lf 1925227) (lf 1946329107)) (node (lf 10805813397) (lf 43985364631620) (lf 62129856946257) (lf 10805813397)) (node (lf 0x1d00b805802a414c088) (lf 7583965263) (lf 3227925) (lf 0x1d00b805802a414c088)) (node (lf 0x7802c415c0a8) (lf 6376087631) (lf 0x7502d80d4036) (lf 0x7802c415c0a8))) (node (node (lf 0x6b82dc132097) (lf 34088618950688) (lf 7315742765) (lf 0x6b82dc132097)) (node (lf 1318945) (lf 58829979623499) (lf 2105581) (lf 1318945)) (node (lf 0xea05702b01560a2) (lf 6107586627) (lf 3195179) (lf 0xea05702b01560a2)) (node (lf 0x5c02dc14c096) (lf 0x7f837c1b609f) (lf 0x7303680cc05a) (lf 0x5c02dc14c096)))) (node (node (node (lf 1597603) (lf 0x3e01e00ec05401a) (lf 7181459523) (lf 1597603)) (node (lf 0x1b00b8050026412c088) (lf 13423386818) (lf 61030076833871) (lf 0x1b00b8050026412c088)) (node (lf 1368103) (lf 7315529805) (lf 0x8003fc1bc0be) (lf 1368103)) (node (lf 4228259887) (lf 0x6c835c192099) (lf 3285391) (lf 4228259887))) (node (node (lf 1695919) (lf 4228341815) (lf 0x7703a01ce0a6) (lf 1695919)) (node (lf 0x6d82ec136093) (lf 0x6b833c1920c7) (lf 0x7f83bc1d60e7) (lf 0x6d82ec136093)) (node (lf 0x7382dc15e0a7) (lf 7449862223) (lf 3195149) (lf 0x7382dc15e0a7)) (node (lf 1450033) (lf 0x6f036c19409a) (lf 1490998) (lf 1450033))) (node (node (lf 1237015) (lf 0x5f82ec16e0af) (lf 0x6e035818809402a) (lf 1237015)) (node (lf 4228128799) (lf 0x6c83441920c7) (lf 62129789829200) (lf 4228128799)) (node (lf 58827831861283) (lf 0x2a00700288138098048) (lf 3162395) (lf 58827831861283)) (node (lf 3959840803) (lf 8523604055) (lf 0x6b02e80ac03a) (lf 3959840803))) (node (node (lf 0xb604f026012e092) (lf 5033730115) (lf 16175177963) (lf 0xb604f026012e092)) (node (lf 270361) (lf 0x29406a0270130096042) (lf 17248788669) (lf 270361)) (node (lf 3288703013) (lf 6174687300) (lf 3277117) (lf 3288703013)) (node (lf 3825655849) (lf 0xfe06f835819c09e) (lf 0x7803a80e006a) (lf 3825655849)))) (node (node (node (lf 0x6482a4132089) (lf 0x5f02f01760aa) (lf 7248560196) (lf 0x6482a4132089)) (node (lf 50031738724379) (lf 47833655337027) (lf 69826438291535) (lf 50031738724379)) (node (lf 56628540153895) (lf 13758980293) (lf 3162371) (lf 56628540153895)) (node (lf 7449468967) (lf 0x5e02e016c0a404a) (lf 3219847) (lf 7449468967))) (node (node (lf 3422724115) (lf 4228309039) (lf 0x7883a41ce0c9) (lf 3422724115)) (node (lf 4093911069) (lf 0x73833c18e0c3) (lf 0x7f83bc1d60af) (lf 4093911069)) (node (lf 26940786663461) (lf 14966972619) (lf 3326221) (lf 26940786663461)) (node (lf 7583703085) (lf 6241869853) (lf 1785946) (lf 7583703085))) (node (node (lf 30238650327059) (lf 0x7f82fc17609f) (lf 0x7703b01d60aa) (lf 30238650327059)) (node (lf 6375858207) (lf 0x7483641920c5) (lf 0x8083c41de0e9) (lf 6375858207)) (node (lf 0x5d82b41560a3) (lf 0x78034419c0cc) (lf 3195173) (lf 0x5d82b41560a3)) (node (lf 0x3e01c00dc064026) (lf 69825364451407) (lf 0x7f02e80fc03a) (lf 0x3e01c00dc064026))) (node (node (lf 18143619751945) (lf 0xc40520250118088043) (lf 15906726061) (lf 18143619751945)) (node (lf 2617548835) (lf 0x6d83341960c3) (lf 2089087) (lf 2617548835)) (node (lf 7315234853) (lf 1761367) (lf 3211591) (lf 7315234853)) (node (lf 3825541145) (lf 6241787937) (lf 3825541145) (lf 3825541145)))) (node (node (node (lf 0x86013005801c) (lf 0x5f02ec15409a) (lf 1892455) (lf 0x86013005801c)) (node (lf 0x5d827c13a09b) (lf 56630687899719) (lf 0x7f83c41de0eb) (lf 0x5d827c13a09b)) (node (lf 0x24c06601700a004e022) (lf 14832738501) (lf 3227907) (lf 0x24c06601700a004e022)) (node (lf 12819243183) (lf 0x5e02d814809401a) (lf 0x7802600e0018) (lf 12819243183))) (node (node (lf 10403111059) (lf 8523341855) (lf 0x7803a41cc0c8) (lf 10403111059)) (node (lf 6241624093) (lf 0xe6067032018e0c2) (lf 0x1fc0f007783a81cc0ae) (lf 6241624093)) (node (lf 0x7482a414e0a5) (lf 16040845519) (lf 3260687) (lf 0x7482a414e0a5)) (node (lf 0x7882c415e0ad) (lf 14832853197) (lf 2080894) (lf 0x7882c415e0ad))) (node (node (lf 0x22c03600f006002e012) (lf 0xfe05f82d815c09e) (lf 1941613) (lf 0x22c03600f006002e012)) (node (lf 14966579355) (lf 0x1d00d00648318188088) (lf 811091) (lf 14966579355)) (node (lf 0x7582bc1560a3) (lf 679955) (lf 3211559) (lf 0x7582bc1560a3)) (node (lf 0x5c82dc14e097) (lf 0x6f836c1ae0cf) (lf 0x7303580cc056) (lf 0x5c82dc14e097))) (node (node (lf 88520954929289) (lf 0x6503181880c3) (lf 62129856929871) (lf 88520954929289)) (node (lf 11476967587) (lf 0x75833c1960c3) (lf 8523595838) (lf 11476967587)) (node (lf 11611234469) (lf 47834259308566) (lf 3195211) (lf 11611234469)) (node (lf 12416516248) (lf 6174670880) (lf 12416516248) (lf 12416516248))))) (node (node (node (node (lf 0x810108044012) (lf 0x7c03c01d80c805401a) (lf 7181492323) (lf 0x810108044012)) (node (lf 0x1700a004c8258128088) (lf 630853) (lf 69826572574799) (lf 0x1700a004c8258128088)) (node (lf 3020234789) (lf 5167996997) (lf 0x7f83bc1be0bf) (lf 3020234789)) (node (lf 0x1d80bc05802b41540a4) (lf 0x6c035c18c096) (lf 3342673) (lf 0x1d80bc05802b41540a4))) (node (node (lf 0x87013805c01e) (lf 12685107373) (lf 60480052314150) (lf 0x87013805c01e)) (node (lf 0x5d827c136093) (lf 0x28c06602b013808e042) (lf 0x7883bc1ce0af) (lf 0x5d827c136093)) (node (lf 0x5b82bc14e0a3) (lf 7449731147) (lf 3211529) (lf 0x5b82bc14e0a3)) (node (lf 16040452263) (lf 0x6f03701b609a) (lf 0x6402a0090028) (lf 16040452263))) (node (node (lf 1946361877) (lf 69823216705567) (lf 0x6e03601ac0c404a) (lf 1946361877)) (node (lf 14832607389) (lf 43985364631560) (lf 62129856946225) (lf 14832607389)) (node (lf 1400875) (lf 5436448841) (lf 3277077) (lf 1400875)) (node (lf 3959873587) (lf 8523604059) (lf 0x7802d80e0036) (lf 3959873587))) (node (node (lf 0x6b827c12e093) (lf 32989107322912) (lf 7584194637) (lf 0x6b827c12e093)) (node (lf 2214846493) (lf 58829979639883) (lf 2105565) (lf 2214846493)) (node (lf 1417261) (lf 6107586579) (lf 3309867) (lf 1417261)) (node (lf 0xbe05c02dc14c096) (lf 0x7f837c1ae0cf) (lf 0x7503980d4066) (lf 0xbe05c02dc14c096)))) (node (node (node (lf 13020446866) (lf 0x3e01d80c805401a) (lf 7181459491) (lf 13020446866)) (node (lf 1269787) (lf 13691822274) (lf 61030076833839) (lf 1269787)) (node (lf 30239321546787) (lf 6241755205) (lf 0x7f83b81bc0be) (lf 30239321546787)) (node (lf 7449485359) (lf 14564376728) (lf 3309935) (lf 7449485359))) (node (node (lf 13825851550) (lf 4228341807) (lf 0x74039c18c0a6) (lf 13825851550)) (node (lf 0xba04f0270136092) (lf 0x73833c1920c7) (lf 0x7783ac1ce0cf) (lf 0xba04f0270136092)) (node (lf 0xb605702a014e0a2) (lf 14027448523) (lf 3244301) (lf 0xb605702a014e0a2)) (node (lf 3288719401) (lf 1810525) (lf 1523770) (lf 3288719401))) (node (node (lf 30238650343447) (lf 0x5f82ec16e09f) (lf 0x7783b41d60cb) (lf 30238650343447)) (node (lf 6375612447) (lf 0x7483441920c7) (lf 62129789829168) (lf 6375612447)) (node (lf 0x25403a01700b0056022) (lf 0x68833c19a0c9) (lf 3244315) (lf 0x25403a01700b0056022)) (node (lf 3959840787) (lf 6376054815) (lf 0x7302e80cc03a) (lf 3959840787))) (node (node (lf 0xd604f026012e092) (lf 5033746499) (lf 0x7883b41d60cd) (lf 0xd604f026012e092)) (node (lf 10805821596) (lf 0x29406a02d013809804b) (lf 1941725) (lf 10805821596)) (node (lf 4094042157) (lf 6174687252) (lf 3309885) (lf 4094042157)) (node (lf 3825655833) (lf 6376104017) (lf 0x7f03a80fc06a) (lf 3825655833)))) (node (node (node (lf 368669) (lf 0x5f02f017609a) (lf 7248560164) (lf 368669)) (node (lf 50031738740763) (lf 56629748359235) (lf 69826438291503) (lf 50031738740763)) (node (lf 56628540137507) (lf 14832738507) (lf 3187075) (lf 56628540137507)) (node (lf 7449600047) (lf 0x5e02e016c0a401a) (lf 1245208) (lf 7449600047))) (node (node (lf 1812127763) (lf 4228309023) (lf 0x7883a41ce0a9) (lf 1812127763)) (node (lf 6241394717) (lf 0x73835c18e0c3) (lf 0x7f83bc1ce0cf) (lf 6241394717)) (node (lf 0x3801800a404c024) (lf 16040714443) (lf 3162383) (lf 0x3801800a404c024)) (node (lf 7583703081) (lf 6241869901) (lf 1884262) (lf 7583703081))) (node (node (lf 47830836371475) (lf 0x7f82fc16e0af) (lf 0xee07603ac1940aa) (lf 47830836371475)) (node (lf 14966595743) (lf 0x74832418a089) (lf 0x7883a41a20b1) (lf 14966595743)) (node (lf 0x7582b41560a3) (lf 712787) (lf 3227941) (lf 0x7582b41560a3)) (node (lf 0x3e01c00dc064016) (lf 69825364451359) (lf 0x7503200d4048) (lf 0x3e01c00dc064016))) (node (node (lf 0x38010006402c014) (lf 13356277955) (lf 1957999) (lf 0x38010006402c014)) (node (lf 3422855203) (lf 0x7583341960c3) (lf 69826438225983) (lf 3422855203)) (node (lf 7315365933) (lf 52232641470535) (lf 3227975) (lf 7315365933)) (node (lf 466985) (lf 6308986960) (lf 466985) (lf 466985)))) (node (node (node (lf 1417373) (lf 1548349) (lf 61029808136231) (lf 1417373)) (node (lf 0x6d827c13a09b) (lf 56630687883331) (lf 0x7883bc1d60cf) (lf 0x6d827c13a09b)) (node (lf 0x7382a414e0a3) (lf 0x1d80dc06803341940c4) (lf 3260675) (lf 0x7382a414e0a3)) (node (lf 11745452199) (lf 0x6f83741b60cb) (lf 0x7f02600fc018) (lf 11745452199))) (node (node (lf 84672462880915) (lf 34638576148527) (lf 0x7803a41cc0a8) (lf 84672462880915)) (node (lf 0xb803c0100074034014) (lf 0xe606b033818e0c2) (lf 0x1e00ef075039819c0ae) (lf 0xb803c0100074034014)) (node (lf 0x7482c41520a7) (lf 0x1dc0de068033c1940c6) (lf 3293455) (lf 0x7482c41520a7)) (node (lf 0x7882c415e0a9) (lf 14832853149) (lf 0x5d02d8074036) (lf 0x7882c415e0a9))) (node (node (lf 0x6b826412e093) (lf 4228259873) (lf 7584194667) (lf 0x6b826412e093)) (node (lf 12819095703) (lf 0x1d00d80648318188088) (lf 811059) (lf 12819095703)) (node (lf 0x7582ec15e0ab) (lf 6107619411) (lf 3227943) (lf 0x7582ec15e0ab)) (node (lf 0x5f82dc14e097) (lf 0x7f837c1b60d7) (lf 0x7503580d4056) (lf 0x5f82dc14e097))) (node (node (lf 0x6c8284132097) (lf 1613893) (lf 62129856929839) (lf 0x6c8284132097)) (node (lf 11476983971) (lf 0x75836c19e0cb) (lf 69826371108926) (lf 11476983971)) (node (lf 12684992683) (lf 51682885550102) (lf 3244363) (lf 12684992683)) (node (lf 1531963) (lf 843875) (lf 1531963) (lf 1531963))))) (node (node (node (node (lf 1335443) (lf 0x3e01e00ec06402a) (lf 6913024067) (lf 1335443)) (node (lf 0x1b00a004c8258128088) (lf 0x66832418a0c3) (lf 69826572574767) (lf 0x1b00a004c8258128088)) (node (lf 0x12401600a004a022) (lf 7315497035) (lf 0x8003fc1dc0de) (lf 0x12401600a004a022)) (node (lf 1433647) (lf 0xde06c035c18c096) (lf 3318163) (lf 1433647))) (node (node (lf 1433759) (lf 12685107357) (lf 0x77839c18e0a7) (lf 1433759)) (node (lf 0x6d827c136093) (lf 0x67832418e0c3) (lf 0x7f83c41de0cf) (lf 0x6d827c136093)) (node (lf 0x7382bc14e0a3) (lf 6375989319) (lf 3227913) (lf 0x7382bc14e0a3)) (node (lf 16040583343) (lf 0xde06e036c19409a) (lf 0x7302a00cc028) (lf 16040583343))) (node (node (lf 0x11400e006002a012) (lf 69823216672815) (lf 0x6e03601ac0c402a) (lf 0x11400e006002a012)) (node (lf 0x1b80bc0500274134094) (lf 43985364615176) (lf 62129856716849) (lf 0x1b80bc0500274134094)) (node (lf 58827831877675) (lf 7583965261) (lf 3326229) (lf 58827831877675)) (node (lf 3691405347) (lf 6376087583) (lf 0x7f02d80fc036) (lf 3691405347))) (node (node (lf 0x6b82dc12e093) (lf 1597507) (lf 7584194605) (lf 0x6b82dc12e093)) (node (lf 270367) (lf 58829979607107) (lf 2105533) (lf 270367)) (node (lf 3288703019) (lf 6241804357) (lf 3178801) (lf 3288703019)) (node (lf 0x5f02dc14c096) (lf 0x7f837c1ae09f) (lf 0x7803980e0066) (lf 0x5f02dc14c096)))) (node (node (node (lf 40134926082057) (lf 0x5e82ec15609b) (lf 7315677253) (lf 40134926082057)) (node (lf 0xf8074036013) (lf 13691846853) (lf 69826438324303) (lf 0xf8074036013)) (node (lf 56627600613411) (lf 7315628109) (lf 17249067249) (lf 56627600613411)) (node (lf 3154468903) (lf 14564262040) (lf 3252619) (lf 3154468903))) (node (node (lf 1204243) (lf 4228341791) (lf 0xee074039c18c0a6) (lf 1204243)) (node (lf 1286173) (lf 0x73835c1920c7) (lf 0x7783ac1ce0af) (lf 1286173)) (node (lf 0xe605702a014e0a2) (lf 14966989007) (lf 3260685) (lf 0xe605702a014e0a2)) (node (lf 7583703087) (lf 761947) (lf 1638472) (lf 7583703087))) (node (node (lf 47830836387863) (lf 0x7f82fc1760b7) (lf 0x7783ac1960ab) (lf 47830836387863)) (node (lf 4228112411) (lf 0x7483641920c7) (lf 62129789599792) (lf 4228112411)) (node (lf 0x5d82bc15a0ab) (lf 0x78834419a0c9) (lf 3277083) (lf 0x5d82bc15a0ab)) (node (lf 0x26403a01b00cc044012) (lf 8523604047) (lf 0x7502e80d403a) (lf 0x26403a01b00cc044012))) (node (node (lf 1253401) (lf 5570617411) (lf 0x7883b41d60ad) (lf 1253401)) (node (lf 10805821592) (lf 0x6d833c19a0cb) (lf 1810621) (lf 10805821592)) (node (lf 7315267629) (lf 5503483924) (lf 3350935) (lf 7315267629)) (node (lf 466999) (lf 6376103969) (lf 0x7f03c00fc070) (lf 466999)))) (node (node (node (lf 630813) (lf 0xbe05e02ec15409a) (lf 6577225764) (lf 630813)) (node (lf 0x23403a00f0070036012) (lf 47834058006599) (lf 0x5b80e006f035019809c02e) (lf 0x23403a00f0070036012)) (node (lf 56628540203047) (lf 15906480331) (lf 3195139) (lf 56628540203047)) (node (lf 11879702699) (lf 0x5e02e016c09401a) (lf 0x5b026006c018) (lf 11879702699))) (node (node (lf 3422740499) (lf 8523341879) (lf 0x74839c1920a9) (lf 3422740499)) (node (lf 4093878293) (lf 0x73835c19e0c7) (lf 0x7f83bc1ce0af) (lf 4093878293)) (node (lf 0x3801800a404c008) (lf 14966972615) (lf 3211535) (lf 0x3801800a404c008)) (node (lf 0x26007001880b8058028) (lf 761933) (lf 1917034) (lf 0x26007001880b8058028))) (node (node (lf 47832446984211) (lf 0x7f82fc16e09f) (lf 0x7603ac1940aa) (lf 47832446984211)) (node (lf 10671579287) (lf 0x1d00d8068032418c0c4) (lf 0x1e20ee07603a01a00b0) (lf 10671579287)) (node (lf 0x7582ec15a0ab) (lf 745555) (lf 3309861) (lf 0x7582ec15a0ab)) (node (lf 0x3801b80c804c016) (lf 69825364418639) (lf 0x7803200e0048) (lf 0x3801b80c804c016))) (node (node (lf 0x38010006402c008) (lf 13624713411) (lf 62129856929895) (lf 0x38010006402c008)) (node (lf 2886000675) (lf 0x75836c19a0cb) (lf 8523726942) (lf 2886000675)) (node (lf 0xd803c01800b4054024) (lf 51682885648454) (lf 3293511) (lf 0xd803c01800b4054024)) (node (lf 466969) (lf 6308986912) (lf 466969) (lf 466969)))) (node (node (node (lf 1679517) (lf 4094124077) (lf 60480052543558) (lf 1679517)) (node (lf 0x5d8274136093) (lf 56630687948871) (lf 0x7883bc1d60af) (lf 0x5d8274136093)) (node (lf 0x5b82bc1520a7) (lf 1695823) (lf 3326211) (lf 0x5b82bc1520a7)) (node (lf 12819226795) (lf 0x6f83741b609b) (lf 1376296) (lf 12819226795))) (node (node (lf 1220629) (lf 34638576148511) (lf 0x7483981900a8) (lf 1220629)) (node (lf 12684861595) (lf 1646665) (lf 0x1fc0f0077839819c0ae) (lf 12684861595)) (node (lf 0x1700b00548298148088) (lf 1712209) (lf 3326223) (lf 0x1700b00548298148088)) (node (lf 97318457409704) (lf 1826911) (lf 0x6b02d80ac036) (lf 97318457409704))) (node (node (lf 0x5b827c132097) (lf 34088887451696) (lf 62129722712109) (lf 0x5b827c132097)) (node (lf 14966579351) (lf 0x1d00d8068032418c088) (lf 679987) (lf 14966579351)) (node (lf 0x7582ec1560a3) (lf 5839151171) (lf 3309863) (lf 0x7582ec1560a3)) (node (lf 0x5f02e016e0a6) (lf 0x6f836c1ae09f) (lf 0x7803580e0056) (lf 0x5f02e016e0a6))) (node (node (lf 0x5c826412e089) (lf 5167947843) (lf 69826572574823) (lf 0x5c826412e089)) (node (lf 93469629776035) (lf 0x75836c1960c3) (lf 0x8083fc1de0df) (lf 93469629776035)) (node (lf 15906218155) (lf 0x6f835c18e097) (lf 3342667) (lf 15906218155)) (node (lf 34638710399027) (lf 876643) (lf 34638710399027) (lf 34638710399027))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe122f8c1ef0b55 0x9dc22845f380c6 0x17de29b80248beb 0x9428b85930a6d) (w 0x45408b85f9800a 0x17f617c827a8bf7 0x90427c42a7854e 0x18061f083a28bff)) (q (w 0x11c4011460385fa 0x16442c0447188e6 0x164429446058a6a 0x181e002801b0a26) (w 0x12304c2ff08ad 0x11dc21045138a26 0x6c28c852a8c17 0x8a29bc5370a57))) (q (q (w 0x114c22c8183062e 0x18361dd80228307 0x74a307c5170009 0x1440ea46118226) (w 0x185614084128c27 0x17ea30bc0ab0749 0x141a30cc05900ae 0x1876253861b8a1e)) (q (w 0x112a10bc14f042d 0x69c016461f87fe 0xffc22e84468c43 0x188619c86208c47) (w 0x146428b84010009 0x189e1fe84148c4b 0x15d2314c283082d 0xabc21645758b1e)))) (q (q (q (w 0xddc195841e8c57 0x163c2ae462d853e 0xa6614c841e8abb 0xe22317c3dd0711) (w 0xf1427d463187be 0x18d61df84fa8c67 0x13da31bc48509ed 0x13e231cc3770652)) (q (w 0x96a31dc4fb0656 0x16442a5425b81c2 0xc8e19184f68a97 0x10a231ec1a30059) (w 0x12d4283463f855e 0x13ea321c3e50c83 0x11fc21046458796 0xff420f464787fa))) (q (q (w 0x13da325c47f0c93 0x2ac10d44938926 0x193e1a483f88c9b 0x14fa328c2290c89) (w 0xc8a290c0250a42 0x8dc27d43238642 0x194e11b84f88a7f 0xfda32ac2910861)) (q (w 0x42c21846578782 0x196e23a84f88cb3 0xe1232ec12303c5 0x136c3144385855e) (w 0x198615684288cbf 0xe22306c3bd0c19 0x2b2165c3830596 0xe8c1c4803b077a))))) (q (q (q (q (w 0xc6c14646638756 0x199e09181428ccb 0x9dc334c3130519 0x14f42c3858c8cd7) (w 0x104a336c025092e 0xa6c1bb466f8506 0x144e28a85128ce3 0x10a228ac5290035)) (q (w 0x11743374529886e 0x111c18382e88ce7 0x5ac13243078896 0x5ac12f467582e2) (w 0x14dc012467782e2 0x1464140860e8a6f 0x145e2c985168a33 0x104a307c0050ab6))) (q (q (w 0x138233cc3ff08ba 0xa14209467b838a 0x108a33ec3ff08c2 0x8ac0ea467f8226) (w 0xe8a341c0510d03 0x12242104685877e 0x1a261a484d08d0f 0x13da345c1c503a9)) (q (w 0x122420f468d8796 0x1a4618183aa8d1f 0x1382349c3ff0829 0xd541b6469586aa) (w 0x1a6623c84f68d2f 0xdaa34dc3c107e9 0xa0c1b5469d86aa 0x1a860da84cc8d3f)))) (q (q (q (w 0x19ca351c05106f1 0xd541bc467387fe 0x1a9e07583f68d4b 0x1082354c3550ce1) (w 0x22a355c3fd022a 0xd241fa46ad80c6 0x1ac608984208d5f 0x1ace23b8405083d)) (q (w 0x108235ac47f09ed 0xff433f46b789ba 0x1ae602583788cff 0xfea35dc48909ed) (w 0x9235ec34901d6 0x18640e945398a72 0x117434946bf83aa 0x1b0614d86488d27))) (q (q (w 0x141a361c23109f1 0x142a362c50f0942 0x8a427c46c789ca 0xb0e14182c28d93) (w 0xa4416146cb8692 0x2401d86908d9b 0x1b3e0da84d08d23 0x1522368c4670829)) (q (w 0x9402d853b0b16 0x1b561e083768da7 0x14d236bc2770605 0xffc2f245358b22) (w 0x94428446d987fa 0xd5c27046db8952 0x1b7e11581d28dbb 0xf6427d46e1838a)))))) (q (q (q (q (q (w 0xa6c1be42498492 0xf6609481e686fb 0x15c2371c12303bd 0x2fc0c145718b22) (w 0x10820c1c21b0426 0xf7428646e587fa 0x1ba60af82128dcf 0x92375c3c509ed)) (q (w 0x1432302c34b0c0a 0x57410946ed8956 0x1bc61d683a28ddf 0x104a28bc5170009) (w 0x161c29846f389b6 0xf4427d45318036 0x6540c981d28deb 0x14d629a80248def))) (q (q (w 0x8a37cc1570425 0x852236c46d08de 0x12b422846fb81b6 0xadc21844ad85fa) (w 0x1bfe0bc81c08dfb 0x13740e381070829 0x1b5e18986d68e03 0x1228dc51b0009)) (q (w 0x147c002451d8a3a 0x147e297801a800b 0x6a296c52d0035 0x14ec012401b8a66) (w 0x9629e80248a5f 0x15620e7c569039d 0x16442b045338b22 0x14f62c985528a77)))) (q (q (q (w 0x15ea2a9c5930ac5 0x164c0e745598b26 0x149e2c78526839f 0x15522a1c58f0a85) (w 0x163c28d45558b1e 0x14762c5851c8a37 0x14ba28fc58b0a3d 0x161c2bb452f8b16)) (q (w 0x962c380248ac3 0x122a3c56f0a8d 0x15bc00d40058ade 0x65e0cb86fe8037) (w 0x18422b1c1050c4d 0x7cc132456983d6 0x5fc22c456f81d6 0xbfc13d417f88a2))) (q (q (w 0x15ee00f80ac8aef 0x16a42f4867f0b8d 0x162e12084fa8b0f 0x170a2c7c3ff0825) (w 0x16462c585c50d32 0x1a1a2c9c23109f5 0x10cc2144611880a 0x1a1e23684508cff)) (q (w 0x11b60af846d08a5 0x14da37fc1270861 0x60a381c3470686 0xcdc16f418382be) (w 0xf9c0164705865e 0x74a384c3e50e0f 0x7c42d5470b838a 0x7d42cf470d8b3e))))) (q (q (q (q (w 0x1c461e085b08e1f 0xff427047138b66 0x1c5e28d857c8e2b 0xedc38cc28506d5) (w 0x1c7623185628e37 0x173a0bbc46302ed 0xff41ff85cd0956 0x1c8611585c68e3f)) (q (w 0x87c0d8814702ed 0x14742a24177820a 0x1c603883f68a3b 0x1382391c3ff09c1) (w 0x150c2a64725880a 0x15361d7836c8a87 0x1842393c1b5099d 0x18c0f047298226))) (q (q (w 0x1cb60da825e8e57 0xec4397c34507e9 0x1cce1b184e08e63 0xa9239ac0630705) (w 0xd9428d42a584d2 0x1a7e1d7869e8e6f 0xedc397473986ae 0xd641ad85128e5f)) (q (w 0x136c1b484168e77 0xee41db852a8e7b 0x1d0619986d68e7f 0x1d0e23283470995) (w 0x1d161dc80e907ed 0xfd23a3c15508a5 0x9fc1b543238646 0xa141b8427f86b2)))) (q (q (q (w 0x14d42fb85150e7e 0x6340c981348e93 0xa0c32f836a831b 0x1cfc23384968cbf) (w 0x197c20c83ff07fa 0xb220cc2830c52 0xe2c1c24497856e 0x197e1488648870b)) (q (w 0x5823a5c3550bc1 0xd6c28b474d81fa 0xf2c352474f86b2 0x189620186248ea3) (w 0x138420b81cb0a31 0xabc21845198c4a 0x1d562ac85f68ea7 0x9fe28a827f0a2d))) (q (q (w 0x12c031868b0b55 0x18fa345c38b0706 0x1a2c2d747578866 0x10439e85188eb3) (w 0x984110821f0e92 0x10643ac859501d6 0x6342fb80250b1a 0x145402185168833)) (q (w 0xdb41b582850502 0x14d42fb873f0e9e 0x16bc36683888a33 0x16522c6c68b00c6) (w 0x16ac2c6868b81d6 0x64c131870b07e2 0x40c0828519035a 0xf442d8870f0832))))))) (q (q (q (q (q (q (w 0x13ec322832b077e 0x10662cf823109f2 0x16362db84790b71 0x1b362dc847f0b69) (w 0x16ea3acc3ff0b6d 0x9fc2fb475b8832 0xf3c191427f8a6a 0x1d7619483768647)) (q (w 0xde231cc3d70c71 0xfe201ac361006a 0xd841bc43418682 0xa94163475f8062) (w 0x10c2152c00f058a 0x36c1d442c58256 0x1d86049839481b7 0xd2435780b507f1))) (q (q (w 0x1d861d987608d5f 0xe8a3b1c34707e9 0xb2414440db81b6 0x13a41d1428984ea) (w 0x9c4151476588a2 0x1d3c2b982a084e3 0x1da61aa83768ecf 0x8b6116822f0bf1)) (q (w 0x1dae204810f0841 0x7cc3b6c0eb04c5 0x107c26d83768edf 0x1dce22084288ee3) (w 0x90c3bac48709f1 0x1de61ab83948eef 0x10aa1e9c3d309ed 0x1014305477b8932)))) (q (q (q (w 0xd7c149837a8c17 0xc9c06985f68527 0x1df606b806a86bf 0x1dfe1f284b50a19) (w 0xeac06283150045 0x3dc0a640c5874a 0x5f410d4781831e 0xa7c2fc417d842a)) (q (w 0xd543514783853a 0x1e1e25585088f0b 0x41a3c4c1b50269 0x2123c5c73b0aa2) (w 0x103c1b5408581c6 0x8dc0e940e389c2 0x1e360ae8452881f 0x91e12386f709f1))) (q (q (w 0x13321ebc3d70c6d 0x13da31bc1af0dee 0x1a5a3c7c485079e 0x1a5a3c8c0bb016e) (w 0x1e4413080b50162 0x98c059825e8163 0x91612286f4816b 0xba237ac05906f1)) (q (w 0x147c2b5479384d6 0x84c0ce81628a3f 0x1e5624785348ad7 0x86a3cbc3c10d45) (w 0x86a3ccc15d04a2 0x484217479b82ba 0x183e307811a8f3b 0xd2a3cfc2510425))))) (q (q (q (q (w 0x13823d0c3fb0642 0x97a3d1c1c906b6 0x14323d2c1910312 0x134c28547a7849e) (w 0x66c0e047a98a1a 0x32c06684fa8337 0x12c41f0850c8197 0x1eae19d84508383)) (q (w 0xd541bd47ad8746 0x1ec624e84508f5f 0xf041bc47b385fa 0x143c28547b586ba) (w 0x1ee611d85368f6f 0x1c0a3ddc24f0a11 0xcfc16d47bd835e 0x1efe24484f885b7))) (q (q (w 0x4d23e0c06903cd 0x1b523e1c1b1020a 0x1f1614d86d586ba 0x1f0a3e3c50f0a11) (w 0x12bc3c647c98216 0x4140818606895f 0x1f2e25584308f1b 0x10c20bdc17b02c1)) (q (w 0x2fc05647cd88ea 0x1f3e0d98536817f 0x146a3e8c4770b6d 0x10aa3e9c7a3038e) (w 0x1f5e21a87d58242 0xfd406781950c09 0xa0c3bc84fb0646 0xf14375836b050a)))) (q (q (q (w 0x18160e584e0819f 0x1dd21b1c3630e6d 0xca4151418b8316 0x1cde1e584f706ee) (w 0x4623bac45d0889 0xea23ecc0250abe 0x160c1a547db8156 0x1f7605582188b07)) (q (w 0xe8a3efc16f04bd 0x8dc30947e185fe 0xc8419584ca8c27 0x1d76195875c8643) (w 0x10523e7c1af0f9d 0x9e415d47e381e6 0x1f9e1e2853e8fcb 0x14523f4c3fd0d61))) (q (q (w 0x8ec27d47eb88ce 0xd023f7c3d10fdb 0x5b40db4341879e 0xc3c18583fa8fe3) (w 0x5bc0ba82648fe7 0x1bce379836a8feb 0x13323fbc3fd0825 0x117426547f988ba)) (q (w 0x1f8a3fec3490ff7 0xe8410a47e38806 0x200639f836a8fff 0x88a401c15f08a5) (w 0x5b409a451f8a3e 0x150c04b413582e2 0x93c0ef416d808e 0x1986330802c8a87)))))) (q (q (q (q (q (w 0x5ea3bec03b0ef9 0xcc43f240fb81f6 0x1d360ce874c82f7 0x1a3a3ebc4a50fad) (w 0xffc3ba468f880a 0x1f4e26e87d28eeb 0x12e625c802b0975 0xb225dc1ed0c25)) (q (w 0xc6414641a5834a 0xde2309c2dd05be 0xa7435f46198c32 0x20160d384bc8fcb) (w 0x222403c3fd0d29 0x3b407780c30026 0xcb418883528113 0x16e43e885b48187))) (q (q (w 0xc4601d80ac81db 0xeac1d180c10159 0x1f4618a8302865b 0x20262d681c50b55) (w 0x19b2405c5930b59 0x13dc1c98195064a 0x114c2db480d89f6 0x10a419b863c901f)) (q (w 0xf2408c0e10856 0x16ca032c065014e 0xd541ab85b107ba 0x20561aa867a9027) (w 0x141a0ddc1bb09b1 0x1c0431b44a7894e 0x145429685350aaa 0x44c08a8106902f)))) (q (q (q (w 0xe4c1c487109033 0x10c41d7835703ba 0x12b417083310b66 0x39c28c471188a2) (w 0x1a84081826308fa 0x1c3c2cf81b50f86 0x10a421884370216 0x19cc22e85af055a)) (q (w 0x4b240dc31f0d26 0xa0c2d784370e22 0xebc1ab80fd06d6 0xcc42d984290862) (w 0x16dc2288453095a 0x12d428384e31036 0x1b142dc82290056 0x87c19085188e23))) (q (q (w 0x81c1c984030c6e 0xebc1ab84e101c6 0x16ac2d981c503de 0x94c12b83a50b5a) (w 0x67c01680c901b2 0x114422982e1028a 0x141c27284e30452 0x16cc0e286dc81c7)) (q (w 0x95c1d285ad0b56 0x1e32103c0d904a6 0x167c2d887a30162 0x16ac21b82af03de) (w 0x18f412a842b0862 0xa042d78207005a 0x1a4c33e86790ce6 0xffc28384e50452))))) (q (q (q (q (w 0x16e438880e30b6e 0x95401642078d8a 0x183a40dc2570643 0x1c2c0d787a30fc6) (w 0x16b435084cd0502 0x94c1ff845d0cf2 0x69c255802d0b6e 0x16ac0f7820708ea)) (q (w 0x106c11487111036 0xe2103c6c50b72 0x16404781c90086 0x1cec28985310542) (w 0x15442ab85710a6a 0x107c0b581af020e 0xa0431384cd0d56 0x1ac433c82850506))) (q (q (w 0x1542021c45d07fa 0x1b9408381190a66 0x51c0a5808f8d42 0x16b434984470292) (w 0x117402185ab049e 0xff423a84b10b6e 0x16e418f82070b6a 0x6cc047460f8c3a)) (q (w 0x133422387e3031e 0x11dc22e86930dca 0x120c266408f87fa 0x14542fb84670366) (w 0x73404985130a2e 0xf1c14282810396 0xe4c1b584e10732 0xb842d983af06ae)))) (q (q (q (w 0x23c2db84510c06 0xff42d5824f0b5a 0x141c27284e3063e 0x16d430e85b90c1e) (w 0x1f416c408f840e 0x31c01e80ef00f6 0xdb4141803f0b5e 0x341d7835706d6)) (q (w 0x55c0af85b30046 0x19ac17882fb0422 0x114422986030186 0x141c27284e709c6) (w 0x74412c861d0c1e 0x1ee0158029011e 0x16d42db80ed0085 0xcc403d40438b72))) (q (q (w 0x138c047804308a2 0xc7c30e860f0a0e 0x18b43f2407b840e 0x16b42d881c506aa) (w 0xa4406e82530712 0x11d40d3841f005a 0x206c2d583fd0452 0x1f610385b500f6)) (q (w 0x141c071850f0b71 0x206c2d581ef00fa 0xd0c265408f80f6 0x16e402180ed08ba) (w 0x1f42db85070a1e 0x206c2d581ef011e 0x1c8a021c20700f6 0x9442d681c51026)))))))) (q (q (q (q (q (q (q (w 0x16ac02180e1005a 0xddc2d8407b9036 0x9e418083dd00fb 0x16d2047c3bf0522) (w 0x23c21880938e2a 0x16b40e2863d1026 0xc5c40d85ab04a2 0x1ec2db845908a6)) (q (w 0x384016819f0a0a 0x120c3c1407b8086 0x1afc2dc86e5038e 0x16414e846b0bf6) (w 0xd741bc837700ae 0xefc11481ef0b6a 0x16c41f085b3063e 0xccc282845107ca))) (q (q (w 0x78a047c04300f6 0x4c09f40c78d72 0x1e342ca859f03f2 0x1a9c2d782850502) (w 0xebc354836b082a 0x65c05784dd039a 0x1d3423584710126 0x16ac12785ad01f6)) (q (w 0xac1df85b5011e 0x16c41f085b306ba 0x116c0bf845907ca 0x1ec199850508a2) (w 0x6cc40b408f8086 0x16434486af0e62 0x10dc0ec85b90b5e 0x4b40f78131086a)))) (q (q (q (w 0x3f43a6824f0b56 0x23c40884310216 0x1164228817f08b6 0xac28283bf0452) (w 0x16cc1998337063e 0x1ec1f285b107c2 0x5b43bc408f8086 0x1643a283af06da)) (q (w 0x7f41bc86a300ae 0xac07083bf04b2 0x16cc1f285b106ba 0x744021807b07c2) (w 0xa0428e80468127 0xebc34e836d0d4e 0x1c8c3b081cb039a 0x24c2d5824f0b5a))) (q (q (w 0xf842d9835d077e 0x10c03d83e50b62 0xe92021c08f0b6e 0x12242db407b81b2) (w 0x24e1018394811f 0xe02071c0dd0705 0x192c27e8291077e 0x16dc23585b908fe)) (q (w 0x10c2dd82290f7e 0x16d43df85b708a6 0x69c0d1819f0ea6 0x3be02185bb0452) (w 0x3bc01680e101c5 0x135c0d5876c81c7 0x16dc32585b908d6 0x10c2dd82290f7e))))) (q (q (q (q (w 0xb3c2da865b03ee 0xe241658291055e 0x8a401680e101ba 0x3be07180430b76) (w 0x132c1e8816b0e05 0x2bc23f84fd099a 0x189c23584710b72 0x1efc2db845308b6)) (q (w 0x68c0cf87530b6a 0x16ec1148187034e 0x3bc2ca40fb8086 0x38e07180fb0716) (w 0x3be02186510b75 0x16c207dc0a30431 0x17da071c0e301de 0x118c407413f87a2))) (q (q (w 0x38403d416d88b6 0xb0c31e865480f7 0x16cc23a83ed00f6 0xebc27c84fb0b6a) (w 0x19bc37983fd075a 0x10c2dd82290506 0x13ea0bfc0e30b5e 0x16dc27c848f027e)) (q (w 0x67c0b684530e7e 0x1ec0168187034e 0x8a41d683af0b66 0x5fc22d80430b76) (w 0x16d43eb85b8827f 0x40c3df86730b3e 0x17dc22985170b6e 0x5fc22d8187033e)))) (q (q (q (w 0x1cf41ac835b0646 0x11d4141836b06e2 0x4fc27d83d109f2 0x16ec11480e30b5e) (w 0x1d1c006416d8086 0xc5430682790606 0x1ec03283890756 0x5b401680dd01b2)) (q (w 0xfc23a83bf0b66 0xdc427c84fb06ae 0x8a4141813f06d6 0x38c2d780430b76) (w 0x5fc22d80ef0b62 0x10c36485ba80cb 0x8a431a83a281c7 0x4fe27680430b76))) (q (q (w 0x4fc0b6c6330b65 0x4fe02185bb0452 0x10c2dd82290c65 0x18a4080818482ff) (w 0x10a419e85af09aa 0x16d423a85b90cfe 0x1efc27c847907fe 0x183410884570b6e)) (q (w 0xe8c33183ab09de 0x10c2dd822907b6 0x16cc09f80650052 0xefc378419782fe) (w 0x16bc14184fb06d6 0x16ec11484a30cfe 0x5fc2d980650086 0x5fe0cb85b106aa)))))) (q (q (q (q (q (w 0x16d43df87b10b6d 0x10c2dd822902fe 0x16da0bfc13f00ca 0x38c23a847908a2) (w 0x10c2dd817f0b72 0xadc2d840e3827e 0x16dc3df85b50c8a 0x4fc071833908a2)) (q (w 0x19402185bb0452 0x16ac38681d881c7 0x16e408581dd086a 0x16d423c84310852) (w 0x16ec11487bf09f2 0xe2402583350086 0xccc19880ef0b62 0x5b2077c06501c6))) (q (q (w 0x38c07785b705fa 0x8a402185bb00ca 0x3be06b831081c7 0xebc1ab847f019d) (w 0x12dc28640cf8dd6 0x5fe03381e6827f 0x58a0cbc4370c55 0xc020d5c00b05f6)) (q (w 0x1afa101c33104f2 0x846115820783de 0x115c22881a102c1 0xb0e07086fa82c3) (w 0xe8c060c0c101dd 0xcd4165c3ab0c5e 0xe241c5806a85b3 0x11c422942fb8702)))) (q (q (q (w 0x190c07083208603 0x1caa188c5090a0e 0x24429c432183f2 0x7e435640918a5a) (w 0xcde156842e8647 0x8a1ccc4330946 0x8540ab83ed8146 0xd6c2fd44d58426)) (q (w 0x127c01644d786b2 0x434207449d893a 0x1f7a24fc1eb038e 0x18ec33644ed82ea) (w 0x89401144ef89f2 0x56c0164505844e 0x14760da876e82b7 0x165a307c3af0d35))) (q (q (w 0x1be22cbc1f703de 0xbdc011462b844a 0x18ce1d283a30146 0x1e522a6c3570a99) (w 0x1c241c446358922 0x195625b802c8ca3 0x12d437e465b896a 0x14b2094c129005a)) (q (w 0x19c1c4467f8aaa 0x19dc0d8813880cf 0x1a6e15a84308363 0xadc125824d0059) (w 0x1abe12b87c08d5b 0x5fc32d869b0019 0x1a432d469b8d5e 0x1ac615a800c8d5f))))) (q (q (q (q (w 0x1ae612b805f03c9 0xcda0cbc123032d 0xac43284337896a 0xebc2f142b1805a) (w 0xcde21b83368bc7 0x792364c1f90d71 0x95c01646eb823e 0x1be625487c68de3)) (q (w 0x142a37dc0a90059 0x1c3632186fd9036 0xac40eec1dd0861 0x14040948497001a) (w 0xe22094c25504ae 0x143435783d90d62 0x109c0bf41298252 0x125a158c0670a1a))) (q (q (w 0x19c158825504ae 0x19c094870c80cf 0xf941f3865480cf 0x1bfa094c31100ce) (w 0x4ac0f3869b06fe 0x4a428184ff0e0e 0x1cb2033c06707ca 0x6d4344412983ea)) (q (w 0xc46255863e8563 0x17da213c1cd09c1 0x1a1a11ec23d047e 0x8a11fc02305ee) (w 0x19e42db44ff844e 0x19e42ee45018b72 0xa6c2eb45038bbe 0xf2c2ed463f8bce)))) (q (q (q (w 0xb4c16483808cab 0x1a1e1aa85ca8593 0x114a34dc3550bbd 0x17ba357c1a7033e) (w 0xb22f6c5ed0cf2 0x1ac612885ef84a6 0x1c1e1688319051d 0xa2c14780090af5)) (q (w 0x1c36089860a8af7 0xea4388c0ab0019 0xd42396c66b0e2b 0x1b2168c2d10632) (w 0x23c2da43518076 0x1cc613b800c811f 0x166239ec02b04b1 0x166634385cb0d46))) (q (q (w 0xe8a2c6c58d0b75 0x1b62351c6170e62 0x3bc1d547318862 0x1a1c1b54747870e) (w 0xbf425f474d8eb6 0x1abc0ab845308ae 0x1e561ee83808ef3 0x115a3d8c33d0059)) (q (w 0xf8401647c182ae 0x1f7e34e85028f8f 0x1f962f384890bd5 0x1f9423f84790bc9) (w 0x1f1e1f187c688f3 0x1f9607187a90df2 0x79a407c2310b9d 0xca411e48118256))))))) (q (q (q (q (q (q (w 0x1b940e981030a2e 0x138420b83590b0e 0x171c0e2811303e2 0x7c62e985e90b52) (w 0x1f9421c875b0b59 0x1c0b0423d8516 0x56e0ad8452800f 0x1b5a194c2370b79)) (q (w 0x11e427b4587866a 0xe8a2f4c5ed0b53 0x10c22c3c50d0b0e 0xd42090c4b70242) (w 0x47c0ef81e703f2 0x5442294351805a 0x68422b41518966 0x9f428047e588a2))) (q (q (w 0x2b211ec23d102f 0x7c01083a9000e 0x8f4332828d0cd6 0x8f62cc85bc800f) (w 0x17842e387850b39 0x36a11ec23d0b26 0x1e33280070cd6 0x2e61b780b906d5)) (q (w 0x41a2ccc22b0b89 0x28400645c78cfe 0x49609281e68cff 0xb405081510045) (w 0xea41f086d682a3 0xbf43d546d7874a 0x1eae17e87ac8f0b 0x17323d6c6990ba1)))) (q (q (q (w 0x1c842e9481d8462 0x16443d685ce8ba7 0x203c244881c8b23 0x8ac2e0472189f6) (w 0x11443f284be8f5b 0x1a36244868c897f 0x6a2407c15f0435 0x10cc145413b8276)) (q (w 0x19a41d141a9902e 0x19a639680068517 0x1cb601680a90435 0x12b4257866902be) (w 0x6a600380e30352 0xe8c1d2831307d9 0x1a8c3a0871487db 0x38c2c344ad800e))) (q (q (w 0xf8437c802c8b0f 0x1b5c05480e30b0e 0x84a2c3c817000e 0x38c1f68153044a) (w 0x13da0a9c007095a 0x12b62dd83ed811e 0x54c1df81a90b0e 0xea4107845682a7)) (q (w 0x38c3ff87148353 0x38c374828b000e 0x1412107c153000e 0x1c0a981a90626) (w 0x136c3384153841e 0x1f9401641a98846 0x1362107c0db0f56 0x84a145c32f0676))))) (q (q (q (q (w 0x6fc1454313829e 0x4ec0c241bf805a 0x484220413b829e 0x83c1df84ac8243) (w 0x10cc145c15304ee 0xa3c11284f10a22 0x9dc1d480a30046 0x15ac218432f82a6)) (q (w 0x6fa19dc4f109a6 0x139c26c41bf89ce 0x6fc25284310332 0x38c14584350676) (w 0x83c06d82750016 0xcbc01082770e0e 0x83c13e850102a6 0x1402010c15304ee))) (q (q (w 0x841f0802d0df2 0x83c06d80e304fa 0x13da010c15304ee 0x10cc25641998e42) (w 0x15ec28083bf0a1e 0x36c10780bf09e2 0x2413e80210752 0x9dc1d1815304ee)) (q (w 0xf7c016402182a6 0x199401040bf87b6 0x54e0ab860c81b7 0x21c09781e70479) (w 0x12416982d50872 0x58400e8499051e 0x12613e874c803b 0xa3c21b8087875a)))) (q (q (q (w 0x3540a9801d097e 0x2fc01683e301be 0x17d430487850fca 0xe741df831b01c6) (w 0x36c00580090042 0x66434e85e0803b 0x9f4147843302fa 0x12a40dd412f877e)) (q (w 0xf8c28782d1005a 0x54e010860d07c2 0xc6c1d680e3025d 0x84306801d073e) (w 0x89410b412f82a6 0x16742f981f082c3 0xefc1b586a706b6 0x1b641df827d07da))) (q (q (w 0xa3c16984330872 0x58413a831b075a 0x183406d812f017e 0x54c0718021073e) (w 0x9f43ef412f803a 0x84097801d075a 0x6661df85e882a7 0x164427b84750589)) (q (w 0x9f40cc83bf0bda 0x2fc0b0812f04ea 0x841cf860d01b6 0x740a983dd01c6) (w 0x36e18d828e803b 0x1452097c14f0f61 0x8c42e94153816e 0x134c09782128333)))))) (q (q (q (q (q (w 0x1a743b3836a825f 0x105c372841f01e6 0x16ec36c83ed0caa 0x13640168475063e) (w 0xe041098179029e 0xeb4071827d025e 0xb4c15f87070512 0x1f041128267051e)) (q (w 0x741d580a90c1a 0x19ac010831b051a 0xb40dc813a825f 0x4bc21e84b9067a) (w 0x38c11287c10152 0xeac30687070512 0x19ac010831b003a 0xa3c21c8048825f))) (q (q (w 0xa3c1698747075a 0x741de812f0512 0x12633580210636 0xa402484bf0fbd) (w 0x9f40978747015a 0xa3c1698289075a 0x741d583bd0012 0x19ac010831b051a)) (q (w 0x8400e80e30d8e 0x10cc1c087de8093 0x19ac14787c105a6 0xc6c1d6827d0512) (w 0x843068049003a 0x2b43188086825f 0x9dc1d580ef0012 0x1c13a83bd003a)))) (q (q (q (w 0xc6c1478437025e 0xeaa003c0490042 0x1f7a043c02d0152 0x1bb43d4828f0592) (w 0xeb4071827d000e 0x12400e80210636 0x7617c802c800f 0x1bba010c17b0711)) (q (w 0xa9c00640498d5e 0x5f40628214825f 0x28c1798022818b 0x129a09dc3a50746) (w 0x9ec006417987c2 0x34406680768373 0x28605083a481a3 0x6ee1c482cf0705))) (q (q (w 0x16820dfc407083d 0x16b20f8c5c50252 0x118c3c0420f8d86 0x417484450896) (w 0x15643a784e1039e 0x1dac118867d0aa6 0xe442cf835f0e52 0x13dc34783270db2)) (q (w 0x18443df81910912 0xa820e7c5b70b6a 0x85e193837504de 0x108a11ec3d10a31) (w 0x43e001810f0542 0x149c09c856f0021 0x158c082816f02ea 0x8e43b5823d0a72))))) (q (q (q (q (w 0x7d41e883cf09ea 0xd2c06583f882df 0x6c29585850bee 0x43e2ba810e8037) (w 0x18ca0bac2f70639 0xc3c20942678c1a 0x44424a86e484df 0x8f408785388223)) (q (w 0xff41e583cf07a2 0x13b2087c2bf0222 0xafc087856302de 0xfec18487f6821f) (w 0x99a088c0eb0fe6 0x7d4087416f8c56 0x12437d8218821f 0x99c0ab82250f66))) (q (q (w 0x10642d1404988d6 0x43e1df810f0092 0x149439d87190a55 0x4dc1f780110a46) (w 0x2d4131876f0206 0x13e40d6818d0326 0x207209bc3d109de 0x6320b7c22902de)) (q (w 0x1b0c09b84ef020a 0xf441df844302de 0x169c0fa80490b9a 0xafc26083bf021e) (w 0x4e2024c1cf087e 0x97400885190206 0x18341fb86a702ca 0x14d429181f5075a)))) (q (q (q (w 0x135431584fe821f 0xc7209cc5ad026f 0x43c09c82f7069e 0x11ac15f85930476) (w 0x43e27d82290926 0xd2c142830b0825 0xfd406585350b02 0xeec18e413987ee)) (q (w 0x5be23582f7069e 0x1c27b8495021d 0x89c26a410f88d6 0x1d6c0b285a30046) (w 0x4e41db83b90036 0x124c27d84950452 0x130408783fd09ee 0x11ac003816f057e))) (q (q (w 0x6e02481cf087e 0x8a43ad81370b99 0x11ac003816f09f6 0x73c21f80490036) (w 0x1260e687828037 0x8fa087c34b07e9 0x5540c24139803e 0x5a420a41558212)) (q (w 0x464120878108c6 0x15642ae830701ee 0xa5406985390aa6 0x1efc0c8832706be) (w 0x13ea0b7c6110d1e 0x15e410b418d903a 0x1cc02341cf8a42 0x5c1a287f3058e))))))))) (q (q (q (q (q (q (q (q (w 0xdac1b8846906b6 0x16241fe82830cde 0x14842fb873f0a8a 0x18a433781730a5e) (w 0x1304195849507a2 0x5e2d783fd0886 0x5cc2fb874f1001 0xa0c314866f01e6)) (q (w 0x1b940698191064e 0x16bc00b84f9083e 0x6c21c85b507fa 0x1cbc3a287b8802f) (w 0x1724337862902e6 0x125424983fd0b26 0x4e2039c4fb09ee 0x11d411481370c56))) (q (q (w 0x1cc069c4f709f6 0x34c0c640738872 0x5e00b801b00e6 0xa8410b82810171) (w 0x14d428a857900e7 0xf4433e81910a42 0x1a3c30883cb079e 0x5ba05cc5d50f7e)) (q (w 0x34e05c85b70912 0x34c09cc6bb0b6d 0x18340b286d90b6a 0x2e20b7c1310722) (w 0xe8c170844508c6 0x34a05cc5d50912 0x2e4314866f02e6 0x1b6421c81310722)))) (q (q (q (w 0x6c21c801702de 0x6e2da80170272 0x6c2da83bf0271 0x67c10a4017802e) (w 0x2e607d80a30037 0x144a00bc0170b75 0x1454069c73b084e 0x6361ad804682df)) (q (w 0x13840c880f90fb1 0x1de409b419189f2 0x7d630684730776 0x85e36186530b79) (w 0x5ac18487e30b8d 0x1fdc26684cb0c8e 0x5143114225882a 0x89e07185b70426))) (q (q (w 0x1a1211ec4df06d9 0x8fe3ba869905c2 0x642120c1570fb9 0xf443bb85ff039e) (w 0x192c40583270b5a 0x16e423f81918c8e 0x10f409883fd03ea 0x73e00b843b057e)) (q (w 0x16e4282847f041d 0x12fa0fac51109e2 0x7d417b8175069a 0x5c21d8007039e) (w 0x89c2dc40078b6a 0x16e20bac4790a0a 0x11e409881750322 0xafc21e83bb0b6a))))) (q (q (q (q (w 0x5c00386d90876 0x16e411f85b682eb 0x1c0ba819188f2 0x15641af4007802e) (w 0x1efc3c787930316 0x1dd4266864b0b52 0x16e42db86f30cfa 0x183423985b508f2)) (q (w 0x5d622d8391075a 0xff42dc86cd0449 0x116c0988471015e 0x64400b843d000e) (w 0x16d400b800702ea 0x5e1708774800f 0x16ea057c71705d1 0x6242664007800e))) (q (q (w 0x141a0bac4830dca 0x143c003418987ba 0x64624d85068317 0x32056c67f0159) (w 0x820c1c2510306 0x5dc29640218376 0x36401083aa82ef 0x1422010c3dd01ba)) (q (w 0x1ea20ddc4a904aa 0x1c0c5817900ca 0x73e254802c82f3 0xf8c0e780650a11) (w 0x1c0c5817907c2 0x5e60e5816e80cb 0x1aba0c5c50f0321 0x94437c419188d6)))) (q (q (q (w 0x7d61778022839f 0x42407f813d02a9 0x1a6c33d85c481ff 0x4f60e282108213) (w 0x8431082d90059 0x1e52010c50b034e 0xc541d241558556 0xee01d86910756)) (q (w 0x5ba0d3c33905b1 0xa040bc416f8296 0x1a7405886950e36 0x16d42d883fd06aa) (w 0x201c2e5417982ca 0x41c31342118b9a 0xff42da42258b6a 0x8fe186826e844f))) (q (q (w 0xbdc0a8815b0159 0xe943f0860300f6 0x143427284e30eca 0xfd2056c0070a0e) (w 0x107c28c8343064e 0x3243728115022e 0x174438f802d0b7a 0x17c40bc84750b9a)) (q (w 0x8428582290dfa 0xeb430684e502ca 0x1c25984b100ca 0x8c07f800c82a3) (w 0x142a04ec09d014e 0xb403d809d09ce 0xe8c17b844d089e 0x12c40a883a50fc2)))))) (q (q (q (q (q (w 0x10f400380ad0966 0x11dc3ba409d80ca 0x3b43fc85b8814f 0x3fe12b850c815b) (w 0x16c20a8c2550a19 0xa439e41798d2a 0x176c23b85de84df 0xa260f785c284ef)) (q (w 0x1432145c6930ba1 0x82021c0070086 0x34c2a8402189ca 0x1a4c22e80f3044a) (w 0x16e42da86e50502 0x1f7c36c85ad0b6e 0xeb430681650042 0x10f4098809d000e))) (q (q (w 0x1e021847500ca 0xb842db87750b71 0x10c23a80070746 0xeaa003c065013a) (w 0x2012010c3a30182 0x10e283850b034e 0x167a047c08f0b75 0x11742db409d8d42)) (q (w 0xa4419f82d68183 0x7140f6868281a7 0x7b6137850c82cb 0x1382112c29105b5) (w 0x206c3db426f8db2 0xf24176428d8c3a 0x17da139c27306ee 0x1e94210428f8902)))) (q (q (q (w 0x39c1fb42958906 0x1342162c3cd054f 0x5ac0b9867507e2 0xb1e1f8826282e7) (w 0x6aa164c3050f25 0x7f40cc41ab8056 0xb3e09584968333 0xb2a0c1c4b30305)) (q (w 0xc5c10142cb87ba 0xb40cf84590d5e 0x141c1f3863d0862 0x12ac0c487870c86) (w 0xb4623b87fc8407 0x1baa0c8c1910df1 0x19f417442d383f2 0xbfc22c42d58eea))) (q (q (w 0x60e259815d0306 0x1e62043c2ff010d 0x13320c1c1830156 0x97426742d9835e) (w 0x39c1fc425d89fa 0x97612e83f885b7 0x58a0dfc29d037d 0x1adc0e9416382fa)) (q (w 0x141417b87da82fb 0x1df41d542e989d6 0xbbe06085b885db 0x16920f5c1eb0b3d) (w 0xb4622e82d10d42 0xbce1d587d10749 0x189c0a3878b09c1 0xd4a0a3c45d0c46))))) (q (q (q (q (w 0xb7616f82dd0632 0xe041c1817b05d9 0x6e00d821882f7 0x6f60de811f0285) (w 0x21e0138029010d 0x5640a7813b0019 0xc4c011413b8c2e 0x10b40d28428829f)) (q (w 0xbb636585d485bf 0x10ac09380fd0e59 0xa400e83a2824f 0xacc2fe401d8056) (w 0xbb617685ea8567 0x16ba062c0a90189 0x11bc22942f98ce6 0x58c10d430582ae))) (q (q (w 0x94409f4163804e 0x341548428861f 0x12dc09342a9896e 0x1bfa093c02d0d62) (w 0x2c01682b9096e 0x2a412981628573 0x174438585c482c7 0xc5e17f832c862b)) (q (w 0x204218cc3e10c81 0x12d40f6431b84aa 0xbcc00f80ee83db 0x16ba00fc0210606) (w 0xacc01640ef8d12 0x48609082de8567 0xb40ac86b10425 0x8541d081b882b3)))) (q (q (q (w 0x564128801b0156 0x1f3a0acc3e107c6 0x8d42fd41b981ce 0x13340b5881885bf) (w 0x53a181c4770c16 0xc241fa40b98172 0x10dc3ea414f861a 0x4ee09d879e861b)) (q (w 0xbca189c2510625 0x6f2193c33104f2 0x492195c1f90026 0x10cc032412584aa) (w 0xcbe129850c80cb 0x2e2193c3270755 0x139c00d40b98a0a 0x6e05c831d0742))) (q (q (w 0x2e6306839f02c1 0x5862dc82f90b6d 0x6e05c84e30035 0x9f41df83f5067e) (w 0x94428483dd0fbe 0xb340ac40b9896e 0x9f412884e70036 0x19e412884b70a12)) (q (w 0x1f61b3807c8037 0xa4403e87690a05 0xaa4326819d085e 0xf8c1f0801b024e) (w 0xefc1ee8251096e 0x1f621b879c8037 0x58405c801b0b6d 0x11ec393401b8b72))))))) (q (q (q (q (q (q (w 0x12c18d88088173 0x204c1ff86a509c2 0xf741df85b70b62 0xd54391401b8036) (w 0x145402a8512824f 0x1a940d987cf0fc6 0x6fc3b88745053e 0x16c405684210e86)) (q (w 0x16dc07680c10b6a 0x5662dc80ad8db2 0x6e1ee801b077e 0x1b3c08280550e05) (w 0xa0403e85a30f1a 0x19cc33c867d0b92 0x1560c3828b08ba 0x7143c6831b0b41))) (q (q (w 0x19f42708281039a 0x1f41ff86930cf2 0x12dc3a280550242 0x12c3b4829106aa) (w 0x6e41fc407d8d4a 0x4161a482970d12 0x137c0f782df0d7d 0xffc0bc412186c2)) (q (w 0x5e61ee88090b6e 0x73c0bc82550df1 0x4242e8401b8036 0x5e627184528213) (w 0x1da414887cb033a 0x73e00d84b3077e 0x16c2145c3dd0b61 0x6c1ee8787039e)))) (q (q (q (w 0xa2e3b4828a839f 0x73c0d187cb0522 0x1a520e7c01b077e 0x1643c18409038e) (w 0x16f41bb837900ae 0xa5e34385cd0b96 0xa2a154c7690b61 0x4f42d5428b877e)) (q (w 0x16d4166c29f053a 0x61c00d8183052e 0xf742d883bf07ba 0x60c2d6428b8516) (w 0x9f42bb42df8036 0xbc3af800d06de 0xb4c04e431b86aa 0x98c2ca84c9098e))) (q (q (w 0x39c117804f07f2 0x87c132404f8096 0x3ac1db873f0f9e 0x13c2fb86d30d4e) (w 0x13e3a281d1030e 0x2760f486eb0e1d 0xc6c04e804f0b71 0x12c09285b5053e)) (q (w 0x16c414882550d4a 0xa2c1df83dd0552 0x6440e782df0036 0xcb200dc7c70036) (w 0x13a4050404f84f2 0x1542e7409d8602 0xa443528745102a 0x1f2c39881090ed2))))) (q (q (q (q (w 0x12dc1b987690522 0x1f2c03e85c280ab 0x1542e287690522 0x1b1418780270056) (w 0x6c09f82550346 0x24027843080ab 0x1c6c0d8852a80fb 0x1cfc13f40a18b46)) (q (w 0x284385811b0362 0x14e42af85270022 0x14405880250bee 0x461aa81ef00ae) (w 0x1c6c3c8821f0a55 0x442de81f10bee 0xa4415f830d0f5e 0x3421880f10572))) (q (q (w 0x8a420d8187004e 0x12dc0d1835504aa 0x1b42008c02b06e6 0x189429580a182e6) (w 0x97a078c5d10e36 0x4263e7852b043e 0x15141db804706d9 0x59c10241258a5e)) (q (w 0x14520c8c21f04be 0x7140c88165024a 0x14d42a7809901e2 0x7bc058852f0bee) (w 0x2661e483cd06aa 0x17c4078c0b10211 0x17142de85f70e36 0xe44008802f0132)))) (q (q (q (w 0xd5412a8229030e 0x3c2008c3c9079a 0x152017c3550e36 0xc3c03e86c50022) (w 0x6c09f81a3004e 0x48430c4011896e 0x183202ac29d053e 0x122078c13b0626)) (q (w 0xdd418384e10296 0x12623b86b3037e 0x186a084c1bf0279 0xdcc0ac41218952) (w 0x4ee00d850c824b 0x5cc083416584a2 0x1c3435581738d26 0x17c401285570b56))) (q (q (w 0x16d431685b9079a 0x18fa0e7c6d906aa 0x1fc21e82dd05a2 0x86c03683510102) (w 0x16dc0e7854303ce 0x4942da841f0522 0x11d40d281a10c9a 0x9c01586d902ca)) (q (w 0x60c1b98011030e 0x1242d6406d84a2 0x5641e685210afe 0xd5436c862d030e) (w 0x1b41c885b506e6 0x8ac01740498022 0x16e402485b6805f 0xddc16682968093)))))) (q (q (q (q (q (w 0x16aa03fc35506e6 0xdcc2fb8211005e 0xf241e685f11012 0x9ca017c5b500fe) (w 0x71c3e987830502 0x1c6c10887a300ff 0xd541b985bd07fa 0x4f400080988103)) (q (w 0xba000c3c90456 0x6c02484b302a2 0xbe0c3801100da 0x1b7c000805506ed) (w 0x17442e281ef038a 0x12cc0a8802f0bce 0x61c00d83910092 0x46008806d06aa))) (q (q (w 0x17dc08d83430171 0x102c20685170ab6 0x754270805700b2 0x7bc11581c50dbe) (w 0x6c0908010805f 0x17040e2826e8023 0x1561e686f48093 0x6c28584e701e1)) (q (w 0x442d8405784a2 0x16633985c88023 0x5ba036c2f905d9 0x8341ac86770442) (w 0x7bc270867d0412 0x175c1ff8629038a 0x1b42e885eb0b8a 0x18bc0468291055e)))) (q (q (q (w 0x68c03e801f05e6 0x4fc25b822904aa 0x15c013802b0036 0xec17d406d8022) (w 0x16435982910c5e 0xee013802b0b9a 0x1acc14880170cc5 0x2ba02cc7ad002f)) (q (w 0x74c07983430502 0x1fec33c867d0eea 0x7140f787a30d26 0x16400b807d8b82) (w 0x1b64013839108ea 0x2f202cc01b0076 0x145404880e90442 0xda41b3873b0a36))) (q (q (w 0x74c33b80f30502 0x19e433e847b09c2 0x7140f787a30d26 0x5a03ec5c100fa) (w 0x1b9c114807d08ee 0xe4436c803b00b2 0x5e00d8187004e 0x5a004c009009d)) (q (w 0x16dc02b801100da 0x166c0db876c802f 0xaec046838b0322 0xe0c2b3800905e6) (w 0x454025873b0c5e 0x15a4270831503aa 0x166420281c503de 0x179c2e885eb0b8a))))) (q (q (q (q (w 0x1b40c38027002e 0x6c01580570022 0xb8423a87748013 0x5440d2817f065a) (w 0x15c008800904aa 0x16dc01580270036 0x1b2c2d740098b72 0x9c18b800c8023)) (q (w 0x67c04e86ae802f 0x5c259850d0a0e 0xac271815a802f 0x12cc2838017004e) (w 0x6c02b81210012 0x5e25a802c8013 0x6c2868009018a 0x7406d82b28057))) (q (q (w 0xee27283a2803b 0x3408e84310662 0x58200ec507003a 0x1982027c01b0d8a) (w 0x7d202bc009086e 0x139c0c283a301f6 0x3f428384e309ca 0x166156812f0862)) (q (w 0x86417081450891 0x185c05584eb0756 0x40413e805907fe 0x141c22e86930cf2) (w 0x17bc2db86c50386 0x94c02780570012 0x1052027c01b0056 0x16e202bc4630cee)))) (q (q (q (w 0x5c00d86c5009e 0x5e01582530012 0x1332015c637005d 0xbe22e87fb0f7a) (w 0x16dc2d583550055 0x20242d885ad0182 0x17da015c41b0be2 0xbc295847d0eba)) (q (w 0x19dc33e83550162 0x5c015402f8d26 0x13e1e487688057 0x17ac2e281c5024d) (w 0x1b1401585df0ba2 0xcda015c0170036 0x39c13140598246 0x1642cf802f036a))) (q (q (w 0x8a42db85b105f2 0xac00d84b50a1a 0x1b609186c8805f 0xd0c16481490ea9) (w 0x19e43fd87750c46 0x11d42d685b70192 0xbc01682570a1a 0x5c00d80090722)) (q (w 0x1b42ca40178056 0x143425a802d0e1e 0xb402c82f8805f 0xbc12b85b70e1e) (w 0x2400d801703ee 0x6c36285b90056 0x12f4197802c802f 0xbe23b85b48057)))))))) (q (q (q (q (q (q (q (w 0x13340d781cf0159 0x5c01784c108ba 0x17dc29e8172805f 0x6cc22f84cc80b3) (w 0xa842b0855680db 0x1a4c33982810606 0x1acc260850308ba 0x16fc2ed802b063e)) (q (w 0x5c004801b005e 0x1242e6402b8982 0xc0c349402f86aa 0x45c2fb853d08ba) (w 0x1014316860b00aa 0x15f416a404986aa 0x13840e681cb0a36 0x6fc31680490b7a))) (q (q (w 0xd540178477080a 0x15a43558146805f 0x176c0e2822b080a 0xbc2e585bf04ee) (w 0x130400b83910056 0x1e8c38d807e8057 0xd542f286d909c2 0xbe2fb85390ab2)) (q (w 0x1542f283910906 0x154017404986aa 0x8cc0be402f86aa 0xe44024802f022e) (w 0xa7c027402f8bca 0xa242f2802f0093 0x5c01585dd0b86 0x16e407187b68057)))) (q (q (q (w 0x1802015c01b0056 0x162017c2c5075a 0x30435081750fc6 0x12c01786a50c16) (w 0x42c2a181e703d2 0x12f418f83350c16 0x6c3d385b508ea 0xac004824f0982)) (q (w 0xbe2d885b7002e 0x12f4027c0ff0059 0x11f41e6853880b3 0x15fc15182d50ed2) (w 0x145c002851b0ae6 0x19cc0e681cb0502 0x17941aa826f0cf2 0x16418f85cd0722))) (q (q (w 0x1f600d84c10012 0x46203fc4c100b1 0xc1c0a482010252 0x145c002855b0afe) (w 0x72c11681cd0396 0x16b4002c4e1039a 0x101423b860b037e 0xe440e8831f06aa)) (q (w 0x1f4004807f0b6e 0xac00d8017005e 0x1f8c3c5800480fb 0x117434982810d42) (w 0x1b420284c10a06 0x182c02c831f0bba 0x177413b85db0b96 0xe44260802f00fa))))) (q (q (q (q (w 0x74400b80090036 0xa3402c40058056 0x16e2017c01b0012 0x6c00b802f0c3a) (w 0xbca002c0050056 0x2e0b180a90016 0x99c274815708a9 0xb400bc2fd0c02)) (q (w 0x24016402b865e 0x240158506805f 0x902015c01b000a 0x203c006826705d2) (w 0x142c01680870152 0x242f7801b0012 0xae002802b0962 0x183417b80a9074d))) (q (q (w 0x7043158137005a 0x12c400b850680b3 0xb41298058802f 0x14e42ac808080b3) (w 0x1b611582330bee 0x45c20e80010ed1 0x124036870b0212 0x139403d400183de)) (q (w 0x96403ec50700f7 0x4ec00d80090056 0x17ec0e4820680ff 0x1240df86e500da) (w 0x1261aa80550b9a 0xd5402a80010b69 0x9f41b540018092 0x1263f08577075a)))) (q (q (q (w 0x110c1c880010b55 0x1fc255802b08ea 0x6002801b0316 0x13a02ac6f10dd9) (w 0x16d2027c01b0012 0x1b600d800900aa 0x1261aa865f0091 0x30c33582d70b5d)) (q (w 0x79c02f838d0042 0x62c36086e50216 0x12415e802f08ea 0x13c23a800700da) (w 0x2400080550056 0x2437880050036 0x141a000c5b10002 0x12c400d82fd0eca))) (q (q (w 0x4b2000c0050002 0x2c016400581fa 0xe92003c0090036 0xad431880d709ca) (w 0x1edc25e850b005a 0x2400086e70036 0x18bc15781608017 0x12f4003800b003e)) (q (w 0x4373801b0f6e 0xc9c31740078012 0xb400380dd01b2 0x1e00d80010012) (w 0xb4376807b0405 0x6c0048001000e 0x7e32485b48017 0x1b9c23a80218522)))))) (q (q (q (q (q (w 0x16aa015c00b0002 0x165c40485ad0d02 0xac318804b00c2 0x40048059005a) (w 0x16d2003c0070036 0xa440f3810b084a 0xb400380690c5e 0x1b9c23a800b0012)) (q (w 0xb403e80078002 0x7a015c01b0012 0x18bc148802b08ea 0xb4003800b01ba) (w 0x1dca003c0010012 0xa402e838b003a 0xe0431784b50c3a 0x139430b400b856e))) (q (q (w 0x240f6800b00d6 0xadc31783190052 0x774000801b000e 0x1dfc15b84b50c5e) (w 0xea005c0070002 0x58200ec50b066a 0x7e00d80070c3a 0x400f838b02a9)) (q (w 0xe3c0bd401f800e 0x139419a81888057 0xbec3be86170756 0x7c01582ab0c5e) (w 0x1c01480010036 0x964373401f8016 0xa4004801f034e 0x2600380010036)))) (q (q (q (w 0x1c127801d0f4d 0x16d2004c01b0012 0xb842dc85b7014e 0x2c00480430076) (w 0x1c000801b0c3a 0xaac00885b88013 0xbf400b82cb0522 0x400d861d0012)) (q (w 0xd743cb4001800e 0xfd413e8224800f 0xebc1e0869d0daa 0xd5c1aa85d88013) (w 0xfa400083ea8017 0x5e34985b68023 0x171a00dc0df0021 0x13343f1816b0266))) (q (q (w 0x11943f5401d8c4e 0x174c0cc8328803f 0x1d2c000800a8053 0xbe1cc802c8057) (w 0xee172848b0889 0x10e27b819509f5 0x18c19180d50111 0xb2024c0130e6a)) (q (w 0x1dea027c4a50946 0xe3a02ac123086a 0x1661c48383055e 0x13e202ec4070e65) (w 0x16c2035c4950486 0x16ba036c5af0d52 0x1ee2dc85950d7a 0x7203ec2290dc5))))) (q (q (q (q (w 0x92c3cd401d88ce 0x1b6c070802c80ff 0x1472040c5070a12 0x38400840878452) (w 0x23600085ba8113 0x2462d887130796 0x3204cc1b501dd 0xd5c2d9403d807a)) (q (w 0x12c4259802c813b 0x2ae1f284a6814f 0xfe2056c2370b75 0x2ec1fb40af81d2) (w 0xfc04240b18166 0x2162b882a2807f 0x16aa059c3550c71 0xebc15340ad815a))) (q (q (w 0x296052800c8173 0x1142006c09f0019 0x101401d409f8956 0x7600c801c8077) (w 0x1260fc838b0091 0xfda05dc0b706e1 0x13da061c3d10196 0x3161df837f0f9a)) (q (w 0x7a064c23f0e31 0x41424380e70a6a 0xf5c3b4825d07f2 0xb6a065c3490796) (w 0x1fd428f40d987a2 0x7cc0da80eb0ade 0x226199808881b7 0x1fb206ec2910da9)))) (q (q (q (w 0x71439140df87aa 0x10d4091842e81c3 0x3be2f7850a81c7 0x13e2078c483051d) (w 0x3f627980fb815a 0x54a07fc51d0b71 0xa9403c8261068a 0x18d4290857901d6)) (q (w 0x3c27d81b101a2 0x124424787570b5e 0x7ac2cf85b70b1a 0x42dd841b0b56) (w 0x1e62d884750b66 0x19b2068c75701fd 0x1dc1a081ad009a 0x3c28e80eb0ede))) (q (q (w 0x1e422180d10b5e 0x11d4056841b0b2a 0x16c42d581eb01fa 0x167c2d980010b76) (w 0x104c05a801e801f 0x16bc03285b9036a 0x145c21782690526 0xdec2fb85350522)) (q (w 0x42c0c986390492 0x76426e84df0392 0x11d405684bb093e 0x14400085bb01fa) (w 0x16cc00785ab0b2a 0x3e2d581eb0b3e 0xec41d9836302ed 0x1b8408686a701c2))))))) (q (q (q (q (q (q (w 0x80c04085b70b5a 0x12842878643077e 0x16ea026c5950d8a 0x167c02680658fce) (w 0x13600785ab03d6 0x1de00780650b55 0x1ec3f983b301b5 0x165407585b90132)) (q (w 0x42c3e5801680f3 0x5e157813502e2 0x147c38187f30d9d 0xecc04e836c80f7) (w 0x1e400b807b016e 0x8d4119822b0ade 0x6d403b80eb0a3a 0x7ac2cf804d0b72))) (q (q (w 0x3c1c885950b56 0x5c00385b0802f 0x1e00785950b56 0x12c02883890b61) (w 0x108c0ec83bf0522 0x16542b484dd0a7e 0x16ec05685ab0226 0x16ac0f5859f0002)) (q (w 0x16aa007c0070b6a 0x21c2dc40178fd2 0x1a9c1df861b0a1a 0x5c23a859f075e) (w 0x167c00385b50b2a 0x16cc032800f0b66 0x1ed2003c5ab001e 0xf4a007c3c100e2)))) (q (q (q (w 0x5e06f85350c6a 0x1da2026c4370ccd 0x1a7413e83f501a6 0x196201860480a3) (w 0xbaa038c3c70171 0xf0c1fa407784d6 0x100427040798686 0x2063d083f680f7)) (q (w 0x8a006c00d0045 0x55c052809b05ea 0x244036408782be 0x1944005836b0bc6) (w 0x413e8275050e 0x1b4010827a80db 0x11d406b86ed004e 0x29404d847108a2))) (q (q (w 0x21c16182530dd2 0x55c10a809b0046 0x1c22010c2530426 0x1abc38440278376) (w 0x105a036c5090a0e 0xecc29640999032 0x26e1cd839706c6 0x1a2204ec80b0b75)) (q (w 0x167a05cc64f0372 0x76c01e40d1836a 0x14240448450807b 0x34e24285f68113) (w 0x6c00880d50115 0x6040a140118e0a 0x674002401b8282 0x2ac38480ee800b))))) (q (q (q (q (w 0xc40ea408b8db6 0x3561b285fa8157 0x35e27686770c4d 0x36e17183b50725) (w 0xa0420887d309c1 0x1f8c0e381d281c3 0xbc40d5800c81d7 0x5740ab8087005a)) (q (w 0x340538450801b 0x1ba410a82130042 0x8601980aa801b 0x20c01e80a5059d) (w 0x1ab439581e707b2 0x18c39a8389056a 0x3dc0018306807b 0x14ac2c140038232))) (q (q (w 0x21e23e82d88107 0x29617382e30c0d 0x26e04d83b1072d 0x16ca053c0e90371) (w 0x1b404440ab8002 0x11ac287849b0c36 0x18c0fc81e280db 0x6c0cd86e28113)) (q (w 0x27200dc123009a 0x136279838b0122 0x1ecc016824d03c1 0x16cc352804b08d6) (w 0xcac0f4804d019e 0x2442f8870f0872 0x24409c838b0b62 0x242d9404d8716)))) (q (q (q (w 0x16c402685bb0002 0x1c3c00984390716 0x124008828c8013 0x184a026c4390026) (w 0x16cc14883ad0fc2 0x16dc067876900a2 0x2442d880110d1a 0x16ec00984390092)) (q (w 0x1c3c2da8009009a 0x272004c1e90be2 0x1ae40f285f1049a 0x7dc2ca805f03d2) (w 0xfc32b40118be2 0x1ed402583af0d2e 0x7dc2ca801303d2 0xfe00085b30e1e))) (q (q (w 0x16e401f86b50b75 0x16541b980910012 0x17c409185b503ee 0xa6c0d4403f8e1e) (w 0x48c2da803f0b5e 0x24438785f10216 0x1914046403f86e6 0x79433882290016)) (q (w 0x1261b9837d0096 0x42dd807d09f5 0x1c3c2f881e90016 0xde4025865c809b) (w 0x1c3c2f881e9009a 0x24402485b506e6 0x1262f881e906e6 0x1c3c0fb80890b29)))))) (q (q (w 0x5b42dd404d8be2 0x18c1c48709017e 0x14638785f1023e 0x14414882270845) (w 0x18c32e85b50452 0x42c0f481f70b2a 0x1654190870f0be2 0x1c3c2f8804d03ee)) (w 0x9b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2089179),(1,0x52824c06e03581880b404e01b00b8050027),(2,0x5b02ac1500a7),(3,12215189656),(4,0xf10730324132039),(5,14631485523),(6,0x1fe0ec07582f81780bb),(7,0x5c02d815c032015),(8,91270136184889),(11,0x18503f81ac0b602e),(13,0x7803a01ce0c905c02dc152088),(14,0xe206e03380b404e01c),(15,0xc201c40da01c),(16,0x3e01c00dc02a013),(18,0xca813805c01e),(19,0x2000ff078837c1ae0b7),(20,0x7f02e816c03f),(21,14362329171),(23,0x1e20e706482b814c09e),(26,51682885197843),(29,0x6c035819c0b604f),(30,0x1ce0de06b82ec16e099),(31,11207893049),(33,8523595823),(36,91265304174649),(38,1761337),(39,0x7883bc1ce09e),(42,0xf1075839c16e0a9),(43,0x6b03100f807002d),(44,0xe706f035c130096),(46,56630956286002),(50,5503410211),(51,0x7f839c1ae0b7),(53,69825901060143),(54,17114734827),(56,745503),(57,0x5180be056027012008e01d),(59,0x29406a0270130096045),(60,62128581730383),(61,5503475762),(63,0xeb05d82dc15e09a),(64,0x2a007002e0130090020),(65,0x1c00a204e026012005801c),(66,0x30a066027012008e042),(67,62129655603247),(69,0x10007f83c41ae0bb),(71,0x7f03a81cc06f),(72,1753183),(73,0x1780b805b02900f4076033),(76,0x4900ce06202200dc058027),(77,0xbc05b02500b004401a),(79,0xff07603ac1ce0ca),(80,0x71031017c07002d),(82,0x1ac0b604b0160088038012),(83,0x710270130062021),(85,2089050),(86,17047142463),(87,6308888605),(88,6308732957),(89,8523538511),(90,34088618950685),(92,0x1c40d805e027013009201c),(93,50582098780189),(96,15704399981),(97,8523579423),(98,0x1ce0df06b829812e07f),(99,0x1700b705301780ae052),(100,6577340493),(101,0xfe07102b813009201c),(103,8523669595),(104,11275214897),(105,0x31007f03881bc05c01e),(106,0x33816c0a604e02100dc04e01e),(107,56629010038829),(108,8523481119),(109,0x6b02f016c0a404d),(110,13355409495),(111,8523571231),(112,0x18d029011406e025),(113,0x1e20ee073831816e0a9),(117,0x6c01f00e006e023),(118,0x7803a81cc06f),(120,0x18803881bc0ce01e),(125,0x7f02d80fe06e),(135,0x5400e005e02e0138098048),(136,56631023476761),(167,6308864069),(186,62129655570479),(188,0x8083b81d60aa),(198,0x1140298070030015),(203,0xe706b832416e0a9),(222,0x3c41d00b805b82bc152088),(223,60480052453443),(257,0x10007f83ac1ce0d7),(263,12483289198),(267,0x5d02d80fe06e),(275,1884259),(286,6174433300),(287,6577430605),(290,8523309087),(291,0x7f01c00dc06402f),(301,0xfe06f82fc16c0ae),(302,0x7f03881b80bc050),(312,0x28c0660318138090047),(326,0x7f83c41bc0b7),(330,0xe206703100f007002f),(332,0x6e033818809e049),(344,62129655324713),(355,0x5f02880f8070030),(375,16108044397),(386,0xf107703ac1760ad),(387,0xa501b80d606202d013808402a),(392,0x1fe0eb074039c1ae0c9),(450,0xe706b8324132096),(502,0x7503980fe05e),(519,0x7f01c00dc064026),(566,0x1e20ee07582ec14609c),(590,0x7883bc1d609e),(599,0xec075839c1760af),(619,0xce05302700dc04e01e),(631,0x1fc0e006a03300f805c01e),(642,13691756731),(649,0xc28108044012),(650,0xc2013005801c),(651,0xc48108044012),(653,0xc68108044012),(655,0x4c01e80e805801c),(656,0xcc813805c01e),(660,0xee073832418c0a9),(661,0xc4813005801c),(663,0xc8813805c01e),(664,0xca813005801c),(665,3186983),(666,0xc2813805c01e),(667,0x9c04c01700b003c01c),(668,0xc6013805c01e),(669,3186987),(670,3219749),(671,8523595831),(675,3350805),(677,3186971),(678,745492),(681,3219755),(682,3252517),(684,3219787),(709,69825297080375),(711,7248633924),(713,8523595835),(739,0x9802c014009404401c),(760,1491001),(763,0xc4013805c01e),(764,0x9c042017008803c012),(765,0x19c09c04201b809c03c012),(771,0x980420160088038012),(775,6107619408),(778,7248560195),(781,0x7f83c41dc0de),(783,60480320782378),(785,62129789820970),(786,26374594578),(794,0x18503f81bc0d601e),(797,8523472958),(804,7382818886),(805,69826572509254),(812,0x77039c18c027),(813,0x7f83bc1ce09e),(822,0x1c00de06a033013805c01e),(826,30789345779744),(828,7584178244),(830,876621),(836,62129655324720),(837,1245217),(839,69826169856070),(842,6577381426),(847,6107578441),(848,62129789829161),(851,6308986905),(857,62129588461638),(858,69826572509278),(865,8523726907),(866,0x7f83c41ce0de),(870,0x7803980fe06f),(871,62129655382057),(874,6107619398),(876,15705358435),(878,6577414194),(880,32439351566374),(882,7382818854),(889,7248511044),(891,0x6f01c00dc06402f),(896,0x24806c01b80cc058028),(903,1376313),(904,0xdb06102ec14409b),(910,58830784667689),(913,7181320242),(914,58830784970802),(915,62129789599785),(923,0x5180fe06602b8148090042),(924,745545),(927,26374545452),(929,7584202829),(930,770077),(932,0x9c02e0160078038014),(936,8523538454),(937,0xee073835c1920a6),(939,0xf1077039c1ae0c9),(940,1917027),(941,17047027771),(942,61028734484559),(944,0x5e02d814807601d),(945,62128715956301),(948,6308945990),(954,62129789821002),(960,0x12a01d00b0056027),(964,0x7101c00a404c024),(986,6107619350),(989,0x10007f83b81760b7),(993,30789345812518),(994,56630956449865),(996,91812979384361),(997,0xff075839c18c0a6),(999,0xe204e02600c403c01c),(1003,0x78839c15e0a9),(1004,0x13806c02e014009c04401e),(1015,1040415),(1016,0x26007001e80c405c028),(1019,7248601156),(1025,0xee07603ac1760a3),(1028,12483739699),(1030,0x7f03801a80cc05e02e016c0a401e)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2107561,get4 s2107561 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2107561 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x1342d8803f0091 0x2440f480c68093 0x2c2f885b1007e 0xba000c04d0002) (w 0x2e21b801b037a 0x16d400486b50b71 0x4c00085bb0016 0xfc00880490b5e)) (q (w 0x165402685b10122 0x1c3c2f881e903ee 0x261ab80da8003 0x16ca005c3fd0131) (w 0xbfc2d9401185ee 0x6e1ed85b28027 0x16ca017c2fd0b65 0xeec2d9403f87be))) (q (q (w 0x13605485b28093 0x16ca028c0a30b65 0x1c442d9405f877a 0x1f61d285b280c7) (w 0x72044c3a90b65 0xc2c2674015802a 0x1d64270401d899a 0x10142458298811b)) (q (w 0x334052839a8133 0x52c26f81cd01ca 0x82412f826102ce 0x27611780950416) (w 0x11d407683bf0c35 0x804052844b0736 0x16d43928065039a 0x87c05585b7044e)))) (q (q (q (w 0x26a051c5ad0442 0x8340a580a5078e 0x88405184df06ca 0x2542db809d043e) (w 0x42d6822f0156 0x1acc16086788137 0x16e407682ef0996 0x1a7a04ec5b70b6a)) (q (w 0x13cc287808b0056 0x2aa015c09d0156 0xa32051c5b50f8a 0x352013c50f004e) (w 0x2024370872500ba 0x28c2d880270b56 0x2742d680ab0b6a 0x26c2da85b70132))) (q (q (w 0xe2015c0010056 0xd940e4802100a6 0x4640a68095045e 0x14cc29d85350a26) (w 0x1a8408382e70aa2 0x543ba86230076 0x1b9420a80f302ea 0x89c2dc80ed05de)) (q (w 0x2aa010c5b70b6a 0x7340a6403980e2 0x5a42fb85530a2e 0xec2238269031e) (w 0xee07c858f082a 0x16c43b081bf0c0d 0x20241468027077e 0x16d405581fd039a))))) (q (q (q (q (w 0x183c14f808280a7 0x22c2d880910e8a 0x118423180530b5a 0x1b9432480f90076) (w 0x143c260802b044e 0x2ac39280390042 0xee2da80010b6e 0x130439f80e90101)) (q (w 0x14e23084630a56 0x9c13486d50b61 0x7f40e688090a36 0x3842d540278156) (w 0x3d401385ad0f76 0x1604029858f082a 0x12342fb85350a72 0x1c9401d84750916))) (q (q (w 0x143c01585b7044e 0x16d400080ab0042 0x8605583570072 0x89c27083570155) (w 0x2ac1d78078804f 0xae010806d0b72 0xfdc01cc3b30b8d 0x14d407383c7029e)) (q (w 0x104c07a81070aa2 0x6d40d781b3082a 0x2ac1e383f88077 0x17ec134800a80a7) (w 0x14e43ec85550392 0x1b9432480f900a6 0x119426284c9014e 0x6cc0d781b50076)))) (q (q (q (w 0x16e42da82270156 0x2e013802100da 0x7fc10e800d0b59 0x413182650452) (w 0x36010845b004e 0x88c1f983f10125 0x17dc0788295099e 0x15b407380e909be)) (q (w 0x34074852b0a62 0x89c055846508ce 0x1b42dc80010b6a 0x3600580270042) (w 0x17dc1c9855900ed 0xc2407383f307e2 0xecc05b823c8077 0x99433a81ff0a3e))) (q (q (w 0x1344184803b04c6 0x3420a81750826 0x16d411380ab0016 0x1b42dc80010886) (w 0xac01384df0042 0x361d783928017 0x116c177809f05c2 0x13041e184df0016)) (q (w 0x8fc01c40218156 0x3d40d983250726 0x105426886cf0996 0xf0c26f84dd0042) (w 0x32010c3430156 0x16e403685b705ca 0x137c05583c30042 0x144c0328096801b)))))) (q (q (q (q (q (w 0x11c17385410a96 0x1a9c1c983950e8a 0xcc03886c5077e 0x1b42db854d075e) (w 0x8626f800b0156 0x9e14080710bf1 0x19e401380330479 0x21c26e841501ea)) (q (w 0x16dc2dc80c1075e 0x86010800d0156 0x15e2013c7390155 0x1d1415180470a8e) (w 0x16c40488769001e 0x5e2007c3af0a9a 0x10dc3e58067000a 0x3c1018311055e))) (q (q (w 0xebc1b582810066 0x12ac01385af0a9a 0x2c20d80ab0042 0x16c2002c00d09be) (w 0x12ac188842901ba 0x2c01385af0156 0xc443ac86dc801b 0x9c2d780050156)) (q (w 0x34046400f8016 0x2ac00785b106ba 0x196c32c400d800a 0x3e025806103ae) (w 0x16ac003838b070e 0xefc04882af00ce 0x340008437000a 0x8600580270b5e)))) (q (q (q (w 0x16ac003800f0709 0x10dc00282af00ce 0x9c2d7800d0002 0x2c405e400f8016) (w 0xc401a80e90766 0xa8c2b985170a56 0x1b543da8343068e 0x7c3ae80848057)) (q (w 0xac05786cf0e4e 0x40c03d86d506ba 0x1f2c08587c30f12 0x1b5414887230b6e) (w 0x8400785b106ba 0x10cc21b85b90b3e 0x1401385af001a 0x2c20d80ab0002))) (q (q (w 0x3a40738536800b 0xfc00d802c8017 0x3e1c78380801b 0x92c09581fb03bd) (w 0x9b4347401b8fae 0x15641ff861f060e 0x18ec2fb40218bee 0x9e27c84910fde)) (q (w 0x222015c06300f9 0x44011403180a2 0x34a019c451060a 0x4c2284035890e) (w 0x4c23680628027 0x13424e403980a2 0x4404480398072 0x1f3c00f84cc8077))))) (q (q (q (q (w 0x7428f403f8a6a 0x8e40d78295016a 0x7c14287f6803b 0x7e2fb85350a56) (w 0x11e13187f104c1 0x1d8a026c24709dd 0x1463a28515076e 0xfe2029c2710c29)) (q (w 0x17623284c30016 0x157c380811b081d 0x6cc01a80250a7a 0xd24158868901b2) (w 0x1860f78487090a 0x16ec2d580910a7d 0x2c39f83fa80c7 0x130c06c803500cb))) (q (q (w 0x1a033c46708ca 0xabc29483810716 0x14fc23a83bf0b5e 0x8dc20d80eb00c2) (w 0x2c131400783de 0x1c2338465098a 0x121c242823703de 0x16e403185bb0b56)) (q (w 0x32c0298736800f 0x16c400c83550ed2 0x14d429080510af2 0x121c24284fb0476) (w 0x172029c0910e8a 0x1214048805308ce 0x2d2029c41b090e 0x16bc295819701a2)))) (q (q (q (w 0x1cfc3798283050a 0x6cc16384d080bb 0xf4427a803500ba 0x1d4c3e4859e806b) (w 0x6405c85af032e 0x13ec11d853500a2 0x121423a80350e8a 0x121c2428067090e)) (q (w 0x16ec003800100a6 0xd0c12e40078b72 0x8e401f4019879e 0x24427e87450476) (w 0x662dd80190e86 0x28201ac0070b72 0x10402285370c4a 0x1a2c02c804b00ea))) (q (q (w 0x17dc107803d0b2a 0x1d0c00084f90472 0x1061e883cf077e 0x8ec11c8343007d) (w 0xfe27e825d0e8a 0x16ec3a180fb0082 0x1e01a80070b72 0x1ca01ac5bb0d9a)) (q (w 0x148403285790692 0x5400e801f0bee 0x16d411386e50c96 0xf441e787430d86) (w 0x1d0c00c8373007e 0x1c00080350b72 0xa0c05d40078b76 0x194005834b04c2))))))) (q (q (q (q (q (w 0x19f402b873f0a2a 0x9c1ff84c10b02 0xf441e784910c6a 0x1c00085b709ea) (w 0x1d5c15b800e8017 0x6c034804f005a 0x3e2d6803d00b2 0x1c00586c301f6)) (q (w 0x1e02005c091077e 0xe00180210e3a 0x1b9200ac08f01f5 0x15942bf85b50006) (w 0x8e401285210abe 0x16dc36181d109f2 0xf4400a86d9011e 0xe1e2800b079e))) (q (q (w 0x7ea005c0ad09f5 0x12c14881e101c6 0x562d887510ed2 0x1d4434a803700b5) (w 0xffc0e8806f0b62 0x123c2978549002a 0x10c3f7822908ea 0x5600384fb09ee)) (q (w 0x10c3f780b30cd9 0x130400a85dd09ee 0x56001841b000e 0x3409580c503cd) (w 0x1c27d8229001e 0x2c2c980150006 0x2e00183ed0006 0x241d78739021d)))) (q (q (q (w 0x130400b848f0b02 0x2602184f7000e 0xd5c1d780cf1019 0xc00384c10012) (w 0xe2dd800b01be 0x7142c583d10099 0x262e085cd03de 0x85412d805f0055)) (q (w 0x12bc40180330a0a 0x114400880130072 0xc003846b0932 0x13bc37b85aa8017) (w 0x202400082170fde 0x130420d800b0052 0x2e00380030886 0x200c015805f0065))) (q (q (w 0x13ec23a83bf0026 0x1c056846b09f2 0x135c0e9400d8006 0x241fe84e10b56) (w 0x440487ef0c76 0x1304005800d0052 0x260018443000e 0x2e074822104c1)) (q (w 0xc2004c0090b75 0xb4011802f00be 0x85410c824d02ae 0xea006c07f0a0a) (w 0x11ac01c800d0092 0x16b402a875a801b 0xc00485b5001a 0x4440c6400f800e))))) (q (q (w 0xff43a485150192 0xfbc06b85350a82 0x4c429a8567008e 0x914035800b0c76) (w 0x42d6875b0b26 0x2400684c1001e 0x16b2000c0070006 0x24000800d0462)) (q (w 0x62dd80070006 0x33c1d780c31019 0x110c26083c506ae 0x400380030b76) (w 0xa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

set_option maxRecDepth 65536 in
private def yy_s2108728 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1089656) (lf 286725) (lf 286725)) (lf 0x7382bc1520a7) (lf 0x660314184084) (lf 0x74839c18e0a7)) (node (node (lf 1695879) (lf 0x7302600cc018) (lf 1695879) (lf 1695879)) (lf 12684992683) (lf 0x6d833c1960c3) (lf 69826438324271)) (node (node (lf 0x1ac0b604f025c124086) (lf 0x7f03980fc066) (lf 0x1ac0b604f025c124086) (lf 0x1ac0b604f025c124086)) (lf 30239992635415) (lf 5839151171) (lf 69826371108926)) (node (lf 2080595991) (lf 0x5e82e815809c) (lf 0x6e836819809c) (lf 3309887))) (node (node (node (lf 73733) (lf 688135) (lf 73733) (lf 73733)) (lf 0x3801800a404c008) (lf 0x6b832418e0c3) (lf 61030211084363)) (node (node (lf 1812111379) (lf 0x5d02d8074036) (lf 1812111379) (lf 1812111379)) (lf 7449468971) (lf 13758980293) (lf 0x7783ac1ce0af)) (node (lf 0x1b00b8050026412c088) (lf 466999) (lf 47834326425623) (lf 3227907)) (node (lf 1318945) (lf 69823216672815) (lf 0x5780fc05f02d015809c01e) (lf 3342673))) (node (node (node (lf 1630343) (lf 10201735192) (lf 1630343) (lf 1630343)) (lf 25841543503907) (lf 40136872591368) (lf 0x7703ac1940aa)) (node (node (lf 5704425491) (lf 0x7802e80e003a) (lf 5704425491) (lf 5704425491)) (lf 62125695688745) (lf 7449862223) (lf 62129789829168)) (node (lf 0x6d82ec13a09b) (lf 66524279021593) (lf 0x6c8358190098) (lf 3211535)) (node (lf 11476967587) (lf 4228259873) (lf 51683221176352) (lf 3252619))) (node (node (node (lf 1286277) (lf 15436226662) (lf 1286277) (lf 1286277)) (lf 0xea05702b01560a2) (lf 0x1d00d00648318188088) (lf 16175177901)) (node (node (lf 47832446984211) (lf 983124) (lf 47832446984211) (lf 47832446984211)) (lf 417827) (lf 5436448841) (lf 6577340466)) (node (lf 0xb803c0100074034014) (lf 0x5f82ec15609b) (lf 0x6f03701b60ca) (lf 3244315)) (node (lf 1368103) (lf 13624713411) (lf 7248560196) (lf 12483338298)))) (node (node (node (node (lf 0x204042011004800c004) (lf 1105937) (lf 0x204042011004800c004) (lf 0x204042011004800c004)) (lf 0x7382dc14e0a3) (lf 56629748359235) (lf 0x74039c18c0a6)) (node (node (lf 0xce0570278120086) (lf 0x7f02600fc018) (lf 0xce0570278120086) (lf 0xce0570278120086)) (lf 15906250925) (lf 0xda06703301960c2) (lf 0x5b80fc06f035019809c02e)) (node (node (lf 31337759301653) (lf 16107110512) (lf 31337759301653) (lf 31337759301653)) (lf 0x3801b80c804c016) (lf 0x5480b405602a014c084012) (lf 0x7f83bc1be0bf)) (node (lf 6375596055) (lf 4228341791) (lf 8523604059) (lf 3227973))) (node (node (node (lf 1122437) (lf 14630838362) (lf 1122437) (lf 1122437)) (lf 0x7482e41520a7) (lf 0x73835c1920c7) (lf 0x6e03601ac0c402a)) (node (node (lf 3422740499) (lf 0x6d02d80b4036) (lf 3422740499) (lf 3422740499)) (lf 11879702699) (lf 15906513101) (lf 0x7f83bc1ce0af)) (node (lf 32437539397651) (lf 3825655833) (lf 47834259308566) (lf 3326211)) (node (lf 2214830105) (lf 0x5f82ec16e09f) (lf 0x7f837c1b60cf) (lf 3195229))) (node (node (node (lf 0x420090018008002400c004) (lf 12215001142) (lf 0x420090018008002400c004) (lf 0x420090018008002400c004)) (lf 0x25406a01700b0056022) (lf 0x64831c18a089) (lf 62129722712109)) (node (node (lf 5704491029) (lf 0x6b03200ac048) (lf 5704491029) (lf 5704491029)) (lf 7583703081) (lf 13893198023) (lf 0x8083c41de0e9)) (node (lf 0x6d82ec136093) (lf 12416516248) (lf 51133398278219) (lf 3326223)) (node (lf 2751766563) (lf 34088887386144) (lf 876643) (lf 1089543))) (node (node (node (lf 1679517) (lf 16107315312) (lf 1679517) (lf 1679517)) (lf 1417261) (lf 1663051) (lf 69826572574827)) (node (node (lf 0x4580ac03600f006002e006) (lf 0x7503580d4056) (lf 0x4580ac03600f006002e006) (lf 0x4580ac03600f006002e006)) (lf 3691405331) (lf 0x5400e00510270130090010) (lf 17248919773)) (node (lf 14832345243) (lf 0x5e02ec15409a) (lf 0x6f036c19409a) (lf 3227943)) (node (lf 56628003282983) (lf 4899512387) (lf 7248314404) (lf 1089620)))) (node (node (node (node (lf 1204359) (lf 11274616839) (lf 1204359) (lf 1204359)) (lf 0x1cc0b6057029c144086) (lf 47834057990211) (lf 0x7883a41ce0a9)) (node (node (lf 401425) (lf 11274977320) (lf 401425) (lf 401425)) (lf 0x1d80bc05802b41540a4) (lf 7315497035) (lf 0x7883bc1d60af)) (node (lf 0x6c826412e095) (lf 0x5c82dc14e097) (lf 51132995510293) (lf 0x10007f83b81bc0be)) (node (lf 14966595743) (lf 8523341879) (lf 6376054815) (lf 3227975))) (node (node (node (lf 1105927) (lf 15704580202) (lf 1105927) (lf 1105927)) (lf 0x7482c4152089) (lf 0x73835c19e0c7) (lf 0x6e035818809402a)) (node (node (lf 10134659219) (lf 12214796342) (lf 10134659219) (lf 10134659219)) (lf 12819226795) (lf 5436465227) (lf 0x1fc0f0077839819c0ae)) (node (lf 0x23403a00f0070036012) (lf 466985) (lf 0x6f03601ae0c6) (lf 3227913)) (node (lf 88521290481808) (lf 0x7f82fc16e0af) (lf 0xdf06d035819c09e) (lf 3178861))) (node (node (node (lf 237585) (lf 13422960712) (lf 237585) (lf 237585)) (lf 0x5d82b41560a3) (lf 0x7483641920c7) (lf 7584194605)) (node (node (lf 1237015) (lf 0x7803200e0048) (lf 1237015) (lf 1237015)) (lf 0x7882c415e0a9) (lf 16040714439) (lf 0x2000f107703b01d00b0)) (node (lf 1946378261) (lf 0x3e01e00ec06402a) (lf 0x5e02e016c0a401a) (lf 3277077)) (node (lf 3020234789) (lf 4765294659) (lf 6913024067) (lf 1187973))) (node (node (node (lf 647199) (lf 17046839422) (lf 647199) (lf 647199)) (lf 3288703013) (lf 0x29405a0270130096042) (lf 62129856897103)) (node (node (lf 0x5b827c132097) (lf 0x7303680cc05a) (lf 0x5b827c132097) (lf 0x5b827c132097)) (lf 4094058533) (lf 0xd10670330190090) (lf 1810621)) (node (lf 12684861589) (lf 4094124077) (lf 6241869853) (lf 3244331)) (node (lf 56628540137507) (lf 46734412161093) (lf 61029808136231) (lf 14630821978)))) (node (node (node (node (lf 1597587) (lf 12482723847) (lf 1597587) (lf 1597587)) (lf 26940786663433) (lf 0x5180ac04e024011c084006) (lf 0x7803a41cc0a8)) (node (node (lf 1450129) (lf 0x7502a00d4028) (lf 1450129) (lf 1450129)) (lf 4228259887) (lf 6241755205) (lf 0x7f83c41de0cf)) (node (lf 0x6c82e4132095) (lf 0x5c02dc14c096) (lf 50583239688212) (lf 3162371)) (node (lf 12819095703) (lf 34638576148511) (lf 69825364451407) (lf 3244363))) (node (node (node (lf 581639) (lf 1106040) (lf 581639) (lf 581639)) (lf 0x1d00b80548298148088) (lf 1646665) (lf 0x7703b01d60ca)) (node (node (lf 1220629) (lf 0x6b02e80ac03a) (lf 1220629) (lf 1220629)) (lf 16040583343) (lf 5302214727) (lf 62129856946225)) (node (lf 0x5d827c13a09b) (lf 8120639513) (lf 0x6f035c18c096) (lf 3260685)) (node (lf 2886000675) (lf 0xfe05f82e816c09e) (lf 6376005665) (lf 3211631))) (node (node (node (lf 0x21804c0160070020004) (lf 14362484822) (lf 0x21804c0160070020004) (lf 0x21804c0160070020004)) (lf 0x7582bc1560a3) (lf 0x74832418a089) (lf 0x7883b41d60ad)) (node (node (lf 47830836387863) (lf 14630469716) (lf 47830836387863) (lf 47830836387863)) (lf 0xf005882b8150090) (lf 5436465229) (lf 0x2000f107603a01a00b0)) (node (lf 6241394717) (lf 0x3e01d80c805401a) (lf 0x6f83741b60cb) (lf 3277079)) (node (lf 95119098552483) (lf 5033746499) (lf 7315677253) (lf 11275378728))) (node (node (node (lf 1433745) (lf 0x640260090018) (lf 1433745) (lf 1433745)) (lf 7315234853) (lf 0x75833c19a0cb) (lf 69826438324327)) (node (node (lf 0x6b82dc12e093) (lf 0x7f03680fc05a) (lf 0x6b82dc12e093) (lf 0x6b82dc12e093)) (lf 32989107339284) (lf 6107603027) (lf 8523726942)) (node (lf 2214846491) (lf 499757) (lf 6241820701) (lf 3211569)) (node (lf 96218610196643) (lf 0x5100a804c0240114084004) (lf 56631426072614) (lf 15704563818))))) (node (node (node (node (node (lf 286739) (lf 17046683653) (lf 286739) (lf 286739)) (lf 0x7382dc1520a7) (lf 0x66032018a084) (lf 0x77839c18e0a7)) (node (node (lf 1433759) (lf 0x7502600d4018) (lf 1433759) (lf 1433759)) (lf 15906218155) (lf 0x75833c1960c3) (lf 69826438291535)) (node (node (lf 1253401) (lf 0x7803a80e006a) (lf 1253401) (lf 1253401)) (lf 34638307581975) (lf 5839151123) (lf 0x8083fc1de0df)) (node (lf 4228112411) (lf 1564735) (lf 1826911) (lf 3350935))) (node (node (node (lf 172037) (lf 1106004) (lf 172037) (lf 172037)) (lf 0x3801800a4048008) (lf 0x73832418e0c3) (lf 61030211084331)) (node (node (lf 3422724115) (lf 0x6402d8090036) (lf 3422724115) (lf 3422724115)) (lf 4228243495) (lf 14832738507) (lf 0x7f83bc1d60cf)) (node (lf 0x1b00b80500264128088) (lf 3825655833) (lf 52232641372183) (lf 3252619)) (node (lf 2214846489) (lf 69823216672799) (lf 0x6f836c1ae0cf) (lf 3195219))) (node (node (node (lf 1122313) (lf 11274616849) (lf 1122313) (lf 1122313)) (lf 58827831894059) (lf 43985364631560) (lf 1941613)) (node (node (lf 1946361877) (lf 12483231802) (lf 1946361877) (lf 1946361877)) (lf 7583703087) (lf 14027448523) (lf 62129789599792)) (node (lf 0x5d827c136093) (lf 0x5c82dc152099) (lf 14564262040) (lf 3244303)) (node (lf 11476983971) (lf 4094042145) (lf 6308888608) (lf 3187075))) (node (node (node (lf 1417349) (lf 15704342545) (lf 1417349) (lf 1417349)) (lf 0xea05d02b81580ab) (lf 0x1d00d80648318188088) (lf 0xf007683a81980ac)) (node (node (lf 47832447049751) (lf 17046683732) (lf 47832447049751) (lf 47832447049751)) (lf 417811) (lf 62127843418185) (lf 2105581)) (node (lf 10805813403) (lf 0x5f02f01760aa) (lf 0x6f03701b609a) (lf 3277083)) (node (lf 30239321546787) (lf 13624729795) (lf 7248560164) (lf 13422362629)))) (node (node (node (node (lf 1204357) (lf 1187975) (lf 1204357) (lf 1204357)) (lf 0x7382dc15e0a7) (lf 47834058006599) (lf 0xee074039c18c0a6)) (node (node (lf 1187857) (lf 0x5b02a006c028) (lf 1187857) (lf 1187857)) (lf 12684992677) (lf 0xea06703301960c2) (lf 0x7883bc1d60e7)) (node (node (lf 0x38010006402c014) (lf 0x7f03c00fc070) (lf 0x38010006402c014) (lf 0x38010006402c014)) (lf 0x3e01b80c804c016) (lf 51132995625029) (lf 0x8003fc1dc0de)) (node (lf 6375858207) (lf 8523341883) (lf 6376087583) (lf 3342661))) (node (node (node (lf 1220741) (lf 15435874311) (lf 1220741) (lf 1220741)) (lf 0x7482a414e089) (lf 0x6b833c18e0c3) (lf 0xdc06c035818809402a)) (node (node (lf 5570224147) (lf 0x7302d80cc036) (lf 5570224147) (lf 5570224147)) (lf 11879702695) (lf 14832738501) (lf 0x1fc0f007783a81cc0ce)) (node (lf 50031738724379) (lf 8120639543) (lf 51682885550102) (lf 3350935)) (node (lf 270365) (lf 0x7f82fc1760b7) (lf 0x7f837c1b609f) (lf 3277149))) (node (node (node (lf 0x420090028008002400c004) (lf 12482723857) (lf 0x420090028008002400c004) (lf 0x420090028008002400c004)) (lf 0x25406a01d00b805802b) (lf 0x6c83441920c7) (lf 7315742797)) (node (node (lf 0x4500a801c00c0054024004) (lf 0x6d03200b4048) (lf 0x4500a801c00c0054024004) (lf 0x4500a801c00c0054024004)) (lf 0x4c00e003101700b0050010) (lf 14966972619) (lf 0x7883bc1d20b1)) (node (lf 0xba04f0270136092) (lf 1531963) (lf 51133398278171) (lf 3178773)) (node (lf 2751766563) (lf 34088618950688) (lf 811075) (lf 1106053))) (node (node (node (lf 1679533) (lf 983057) (lf 1679533) (lf 1679533)) (lf 3288703019) (lf 58829979623499) (lf 62129856929871)) (node (node (lf 0x4580ac03600f005c024006) (lf 0x7803580e0056) (lf 0x4580ac03600f005c024006) (lf 0x4580ac03600f005c024006)) (lf 3959840803) (lf 0x68833c19a0c9) (lf 17248788669)) (node (lf 10805813397) (lf 0x5f02ec15409a) (lf 1810525) (lf 3309863)) (node (lf 56628540153895) (lf 46734412128323) (lf 1892455) (lf 14362001413)))) (node (node (node (node (lf 1335431) (lf 11275395112) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 56630151012419) (lf 0x74839c1920a9)) (node (node (lf 663569) (lf 0x6b02a00ac028) (lf 663569) (lf 663569)) (lf 1433647) (lf 5436448837) (lf 0x7f83c41de0e7)) (node (lf 0x6c8284132097) (lf 0x5f82dc14e097) (lf 50583239802948) (lf 0x7f83b81bc0be)) (node (lf 10671579287) (lf 8523341871) (lf 8523604047) (lf 3342663))) (node (node (node (lf 73735) (lf 16107044871) (lf 73735) (lf 73735)) (lf 0x1700b00548298148088) (lf 0x1ac0ce064031c184086) (lf 0x7783b41d60cb)) (node (node (lf 10403094675) (lf 0x7f02d80fc036) (lf 10403094675) (lf 10403094675)) (lf 16040452267) (lf 5436465223) (lf 0x1fc0ef075039819c0ae)) (node (lf 0x23405a00f0070036012) (lf 466969) (lf 0x6f03601ae096) (lf 3178765)) (node (lf 1335331) (lf 0x7f82fc16e09f) (lf 0xfe06f835819c09e) (lf 3195245))) (node (node (node (lf 368669) (lf 688145) (lf 368669) (lf 368669)) (lf 0x7582b41560a3) (lf 0x74832418e089) (lf 0x2d807003681a809802c)) (node (node (lf 30238247673875) (lf 13422755912) (lf 30238247673875) (lf 30238247673875)) (lf 0x7882c415a0a9) (lf 16040845519) (lf 0x1e20ee07603a01a00b0)) (node (lf 6241361947) (lf 0x3e01e00ec06401a) (lf 0x5e02e016c09401a) (lf 3162391)) (node (lf 3020234789) (lf 5033730115) (lf 6913024035) (lf 10200743941))) (node (node (node (lf 647215) (lf 92369177608216) (lf 647215) (lf 647215)) (lf 4094042157) (lf 0x29406a0270130096042) (lf 62129856897071)) (node (node (lf 0x6b827c132097) (lf 0x7503680d405a) (lf 0x6b827c132097) (lf 0x6b827c132097)) (lf 3422855189) (lf 0xf00688338198090) (lf 0x8003b01b80bc)) (node (lf 14832607389) (lf 4094124061) (lf 51133398294605) (lf 3260715)) (node (lf 56628540203047) (lf 5167980613) (lf 60480052543558) (lf 15435874309)))) (node (node (node (node (lf 1597603) (lf 12483354682) (lf 1597603) (lf 1597603)) (lf 26940786647049) (lf 0x5180cc04e024011c084006) (lf 0x7483981900a8)) (node (node (lf 1712273) (lf 0x7802a00e0028) (lf 1712273) (lf 1712273)) (lf 7449485359) (lf 7315497029) (lf 0x7f83c41de0af)) (node (lf 0x1700a004c8258128088) (lf 0xbe05c02dc14c096) (lf 1761367) (lf 3187075)) (node (lf 14966579351) (lf 69823216705591) (lf 69825364451359) (lf 3342667))) (node (node (node (lf 1122439) (lf 17046683655) (lf 1122439) (lf 1122439)) (lf 0x1d00b805802a414c088) (lf 44535120453701) (lf 0x7703b01d60aa)) (node (node (lf 1677893651) (lf 0x6d02e80b403a) (lf 1677893651) (lf 1677893651)) (lf 0x1dc0be05802bc1540a6) (lf 7449731147) (lf 62129856716849)) (node (lf 0x6d827c13a09b) (lf 3825541145) (lf 0x6c835c192099) (lf 3293453)) (node (lf 3422871587) (lf 0xfe05f82e815c09e) (lf 6241787937) (lf 3285391))) (node (node (node (lf 1286289) (lf 14630469649) (lf 1286289) (lf 1286289)) (lf 0x7582ec15e0ab) (lf 0x748364192089) (lf 15906726093)) (node (node (lf 47832447000599) (lf 15435874388) (lf 47832447000599) (lf 47832447000599)) (lf 0xf005882b0150090) (lf 62127843434573) (lf 811091)) (node (lf 4093878293) (lf 0x5f82f41760ab) (lf 0x6f83741b609b) (lf 3326231)) (node (lf 92370051022980) (lf 5570617411) (lf 7315677221) (lf 12214255621))) (node (node (node (lf 1695889) (lf 10201235480) (lf 1695889) (lf 1695889)) (lf 7315365933) (lf 0x6d83341960c3) (lf 61030076833871)) (node (node (lf 0x6b82dc13e097) (lf 0x7503980d4066) (lf 0x6b82dc13e097) (lf 0x6b82dc13e097)) (lf 30789681315860) (lf 5704933443) (lf 8523726910)) (node (lf 2214846487) (lf 499741) (lf 0x2b805d02d015009801c) (lf 3244337)) (node (lf 0x5b82a414e0a3) (lf 0x66832418a0c3) (lf 60480052314150) (lf 16107044869))))) (node (node (node (node (node (lf 548883) (lf 17046741118) (lf 548883) (lf 548883)) (lf 0x5b82bc14e0a3) (lf 1630279) (lf 0x7703a01ce0c6)) (node (node (lf 1695903) (lf 0x7802600e0018) (lf 1695903) (lf 1695903)) (lf 11879686309) (lf 0x75836c19e0cb) (lf 69826438291503)) (node (node (lf 18143619768341) (lf 15704457322) (lf 18143619768341) (lf 18143619768341)) (lf 0x3e01c00dc064026) (lf 6107586627) (lf 0x8083fc1de0bf)) (node (lf 6375596059) (lf 4228341815) (lf 6376087639) (lf 3178821))) (node (node (node (lf 303109) (lf 14362001415) (lf 303109) (lf 303109)) (lf 0x7482a414e0a5) (lf 0x6b833c1920c7) (lf 61030076801067)) (node (node (lf 5570207763) (lf 12214501430) (lf 5570207763) (lf 5570207763)) (lf 7449468967) (lf 15906480331) (lf 0x7f83bc1d60af)) (node (lf 1269787) (lf 8120639543) (lf 51682885648454) (lf 3260675)) (node (lf 270367) (lf 0x4f80fc03f01d00d805c01e) (lf 0x7f837c1b60d7) (lf 3277139))) (node (node (node (lf 40134926082057) (lf 11275477032) (lf 40134926082057) (lf 40134926082057)) (lf 58827831861283) (lf 43985364615176) (lf 7584194667)) (node (node (lf 46731190542357) (lf 0x7f02e80fc03a) (lf 46731190542357) (lf 46731190542357)) (lf 3288703017) (lf 14966989007) (lf 62129655382064)) (node (lf 0x6d827c136093) (lf 12416630952) (lf 1794139) (lf 3260687)) (node (lf 93469629776035) (lf 34088887451696) (lf 6174670880) (lf 3219847))) (node (node (node (lf 1679493) (lf 15704662122) (lf 1679493) (lf 1679493)) (lf 0xea05d02b01560a2) (lf 0x1d00d8068032418c088) (lf 1957999)) (node (node (lf 0x45806c01e00c005c024006) (lf 0x6d03580b4056) (lf 0x45806c01e00c005c024006) (lf 0x45806c01e00c005c024006)) (lf 3959873587) (lf 7583965261) (lf 2105565)) (node (lf 10537361557) (lf 0x5f02f017609a) (lf 0xde06e036c19409a) (lf 3162407)) (node (lf 56627600613411) (lf 0x6503181880c3) (lf 6577225764) (lf 13422862408)))) (node (node (node (node (lf 1335429) (lf 10200743943) (lf 1335429) (lf 1335429)) (lf 0x16c0ae054029c144086) (lf 56630151028807) (lf 0x77039c18c0a6)) (node (node (lf 139273) (lf 0x5d02a0074028) (lf 139273) (lf 139273)) (lf 15906218149) (lf 1679437) (lf 0x7f83c41de0eb)) (node (node (lf 0x38010006402c008) (lf 17046683768) (lf 0x38010006402c008) (lf 0x38010006402c008)) (lf 0x5f82e416e0a7) (lf 51132995624981) (lf 0x8003fc1dc0be)) (node (lf 10805829787) (lf 4228309039) (lf 6376054863) (lf 3162439))) (node (node (node (lf 1351813) (lf 15436144742) (lf 1351813) (lf 1351813)) (lf 0x7482e41520a5) (lf 0x73833c18e0c3) (lf 0x6e03601ac09402a)) (node (node (lf 5570256915) (lf 0x7502d80d4036) (lf 5570256915) (lf 5570256915)) (lf 12819243183) (lf 0x1d80dc06803341940c4) (lf 0x1fc0f007783a81cc0ae)) (node (lf 50031738740763) (lf 66524279136297) (lf 0x6c835c18e097) (lf 3178761)) (node (lf 270361) (lf 0x7f82fc1760af) (lf 0x7f837c1ae0cf) (lf 3277151))) (node (node (node (lf 0x6482a4132089) (lf 12483436602) (lf 0x6482a4132089) (lf 0x6482a4132089)) (lf 0x5d82bc15a0ab) (lf 0x7483441920c7) (lf 7315742765)) (node (node (lf 86321931657363) (lf 0x7303200cc048) (lf 86321931657363) (lf 86321931657363)) (lf 97318524526761) (lf 16040714443) (lf 0x8083c41d20b1)) (node (lf 0xda04f0270136092) (lf 34638576115755) (lf 52232909905947) (lf 3195157)) (node (lf 3020202019) (lf 32989107322912) (lf 811043) (lf 1187845))) (node (node (node (lf 0xcc0560270120084) (lf 1187960) (lf 0xcc0560270120084) (lf 0xcc0560270120084)) (lf 3020251173) (lf 58829979639883) (lf 62129856929839)) (node (node (lf 0x5b826412e093) (lf 14362280022) (lf 0x5b826412e093) (lf 0x5b826412e093)) (lf 3959840787) (lf 0x78834419e0c9) (lf 1941725)) (node (lf 12684894365) (lf 1548349) (lf 6241869909) (lf 3162411)) (node (lf 30239724199971) (lf 5167947843) (lf 61029808365607) (lf 14362386518)))) (node (node (node (node (lf 1597575) (lf 12214255623) (lf 1597575) (lf 1597575)) (lf 26940786663461) (lf 56630687883331) (lf 0x7883a41920a9)) (node (node (lf 1187977) (lf 0x6d02a00b4028) (lf 1187977) (lf 1187977)) (lf 3288719403) (lf 6241787981) (lf 0x7883bc1ce0cf)) (node (lf 0x5c826412e089) (lf 0x5f02e016e0a6) (lf 50583239802900) (lf 17249067249)) (node (lf 12819095707) (lf 8523341855) (lf 8523603999) (lf 3162443))) (node (node (node (lf 188423) (lf 16107233392) (lf 188423) (lf 188423)) (lf 0x1d00b805802a414c0a4) (lf 0x1cc0ce064031c184086) (lf 0x7683ac1960ab)) (node (node (lf 10403111059) (lf 0x6402e809003a) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 6376005711) (lf 1974385)) (node (lf 0x23405a01d007803801b) (lf 991289) (lf 0x6c035c18c096) (lf 3195149)) (node (lf 2617548835) (lf 0xbf05d02d815c09e) (lf 6376104017) (lf 3309933))) (node (node (node (lf 630813) (lf 1187924) (lf 630813) (lf 630813)) (lf 0x7582ec15a0ab) (lf 0x7483441920c5) (lf 16175177963)) (node (node (lf 47830433718291) (lf 0x7f03200fc048) (lf 47830433718291) (lf 47830433718291)) (lf 0xb105702b0150090) (lf 0x1dc0de068033c1940c6) (lf 0x2000f107703b01a00b0)) (node (lf 2214830101) (lf 0x3e01e00ec05401a) (lf 0x5c02d814809401a) (lf 3211543)) (node (lf 335909) (lf 5570601027) (lf 7181459523) (lf 10201636888))) (node (node (node (lf 0x21c04e0170078020006) (lf 0x5b026006c018) (lf 0x21c04e0170078020006) (lf 0x21c04e0170078020006)) (lf 7315267629) (lf 0x29406a02d013809804b) (lf 69826572574799)) (node (node (lf 0x6b82dc132097) (lf 0x7803680e005a) (lf 0x6b82dc132097) (lf 0x6b82dc132097)) (lf 4093943829) (lf 0xf00688338190090) (lf 2089087)) (node (lf 0x1b80bc0500274134094) (lf 4094124077) (lf 51133398294557) (lf 3309867)) (node (lf 0x49806c02e014009c044006) (lf 5704851525) (lf 60480052543526) (lf 15436128358)))) (node (node (node (node (lf 0xc2051024810c084) (lf 13422362631) (lf 0xc2051024810c084) (lf 0xc2051024810c084)) (lf 0x3801800a404c024) (lf 0x5180cc056027011c084006) (lf 0x7803a41900a8)) (node (node (lf 1204243) (lf 11275272232) (lf 1204243) (lf 1204243)) (lf 3154468903) (lf 7315628109) (lf 0x7f83bc1d60e7)) (node (lf 0x1b00a004c8258128088) (lf 0x5f02dc14c096) (lf 52232641470535) (lf 3195139)) (node (lf 14966841503) (lf 69823216705583) (lf 69825364418639) (lf 3178833))) (node (node (node (lf 1237127) (lf 17046757502) (lf 1237127) (lf 1237127)) (lf 0x1d00b805802a4148088) (lf 44535120437257) (lf 0xee07603ac1940aa)) (node (node (lf 46730922074131) (lf 0x7302e80cc03a) (lf 46730922074131) (lf 46730922074131)) (lf 1450033) (lf 6375989319) (lf 62129722499121)) (node (lf 0x5d8274136093) (lf 8120639529) (lf 14564376776) (lf 3326221)) (node (lf 6644129827) (lf 0xfe05f82d815c09e) (lf 6308986960) (lf 3309935))) (node (node (node (lf 1417361) (lf 14630920282) (lf 1417361) (lf 1417361)) (lf 0x7582ec1560a3) (lf 0x1d00d8068032418c0c4) (lf 15906726061)) (node (node (lf 30238650327059) (lf 15704342612) (lf 30238650327059) (lf 30238650327059)) (lf 450611) (lf 5436465225) (lf 811059)) (node (lf 6241361941) (lf 0x5f82f417609b) (lf 0x6e836c19609b) (lf 3162395)) (node (lf 94569074278532) (lf 0xc40520250118088043) (lf 6644342821) (lf 12214902838))) (node (node (node (lf 1302663) (lf 0x6b02600ac018) (lf 1302663) (lf 1302663)) (lf 11879686315) (lf 0x7583341960c3) (lf 61030076833839)) (node (node (lf 0x16c09e04c025c124086) (lf 0x7803980e0066) (lf 0x16c09e04c025c124086) (lf 0x16c09e04c025c124086)) (lf 32989107224596) (lf 5704933395) (lf 8523595838)) (node (lf 4228128799) (lf 12685107373) (lf 14832853197) (lf 3260721)) (node (lf 0x7382a414e0a3) (lf 0xcc0640314184084) (lf 0x7783a41ce0c7) (lf 16107217008))))) (node (node (node (node (node (lf 548899) (lf 1187847) (lf 548899) (lf 548899)) (lf 0x7382bc14e0a3) (lf 47833655337027) (lf 0x7703a01ce0a6)) (node (node (lf 1695919) (lf 10201530392) (lf 1695919) (lf 1695919)) (lf 12685025453) (lf 0x75836c1960c3) (lf 0x5b80e006f035019809c02e)) (node (node (lf 0xc805c02a009) (lf 0x7f03a80fc06a) (lf 0xc805c02a009) (lf 0xc805c02a009)) (lf 0x3e01c00dc064016) (lf 6107586579) (lf 0x8083fc1be0bf)) (node (lf 4228112407) (lf 4228341807) (lf 6376087631) (lf 3195205))) (node (node (node (lf 565253) (lf 14362402902) (lf 565253) (lf 565253)) (lf 0x7482c41520a7) (lf 0x73833c1920c7) (lf 0x6e03601ac0c404a)) (node (node (lf 1812127763) (lf 0x6b02d80ac036) (lf 1812127763) (lf 1812127763)) (lf 7449600047) (lf 14027432133) (lf 0x7f83bc1ce0cf)) (node (lf 32437673631771) (lf 3825655849) (lf 51682885648406) (lf 3293443)) (node (lf 2214830105) (lf 0x5f82ec16e0af) (lf 0x6f836c1ae09f) (lf 3342675))) (node (node (node (lf 0x420050018008002400c004) (lf 12214255633) (lf 0x420050018008002400c004) (lf 0x420050018008002400c004)) (lf 0x25403a01700b0056022) (lf 0x74832418e0c5) (lf 62129722712141)) (node (node (lf 5704458261) (lf 13422461000) (lf 5704458261) (lf 5704458261)) (lf 7583703085) (lf 16040730831) (lf 0x7883bc1da0e9)) (node (lf 0x6d82ec13e09b) (lf 12416630936) (lf 52233044189267) (lf 3293455)) (node (lf 1351717) (lf 34088887451680) (lf 843875) (lf 1105925))) (node (node (node (lf 1417373) (lf 16107044881) (lf 1417373) (lf 1417373)) (lf 0xea05d02b81560a2) (lf 0x1d00d80680324188088) (lf 62129856929895)) (node (node (lf 0x4580ac01e00c005c024006) (lf 0x7303580cc056) (lf 0x4580ac01e00c005c024006) (lf 0x4580ac01e00c005c024006)) (lf 3691405347) (lf 7583965257) (lf 2105533)) (node (lf 12684861595) (lf 0xbe05e02ec15409a) (lf 0x6e036c19409a) (lf 3211559)) (node (lf 30239724216359) (lf 1613893) (lf 59380205125668) (lf 688133)))) (node (node (node (node (lf 1597573) (lf 10201653272) (lf 1597573) (lf 1597573)) (lf 0x1cc0ae054029c144086) (lf 56630687899719) (lf 0x7883a41ce0c9)) (node (node (lf 270353) (lf 0x6402a0090028) (lf 270353) (lf 270353)) (lf 15906349229) (lf 5167996997) (lf 0x7883bc1d60cf)) (node (lf 0x380100064028008) (lf 0x5f82e416e097) (lf 46734814781461) (lf 0x8003fc1bc0be)) (node (lf 12819112095) (lf 4228309023) (lf 8523604055) (lf 3211591))) (node (node (node (lf 1613957) (lf 15704342535) (lf 1613957) (lf 1613957)) (lf 0x7482e41620a9) (lf 0x73835c18e0c3) (lf 0x6c035818809402a)) (node (node (lf 0xa403200d0058028013) (lf 0x7802d80e0036) (lf 0xa403200d0058028013) (lf 0xa403200d0058028013)) (lf 11745452199) (lf 1695823) (lf 0x1e00ef075039819c0ae)) (node (lf 50031738707987) (lf 66524279136281) (lf 0x6f835c18e097) (lf 3211529)) (node (lf 88521290514576) (lf 0x7f82fc17609f) (lf 0x7f837c1ae09f) (lf 3318163))) (node (node (node (lf 0x1900a8048022410c084) (lf 13422362641) (lf 0x1900a8048022410c084) (lf 0x1900a8048022410c084)) (lf 0x7582bc15a0ab) (lf 0x68832418e089) (lf 7584194637)) (node (node (lf 85771907383428) (lf 0x7503200d4048) (lf 85771907383428) (lf 85771907383428)) (lf 0x7882c415e0ad) (lf 14966972615) (lf 0x2000f107703b01d00d0)) (node (lf 1286173) (lf 0x7c03c01d80c805401a) (lf 0x5e02e016c0a404a) (lf 3227925)) (node (lf 303139) (lf 1597507) (lf 7181492323) (lf 1089553))) (node (node (node (lf 385055) (lf 17046683665) (lf 385055) (lf 385055)) (lf 4094009387) (lf 58829979607107) (lf 69826572574823)) (node (node (lf 0x6b826412e093) (lf 0x7f03580fc056) (lf 0x6b826412e093) (lf 0x6b826412e093)) (lf 3825623061) (lf 0x78834419a0c9) (lf 1941693)) (node (lf 14832378013) (lf 499771) (lf 6241869901) (lf 3195179)) (node (lf 56628003266595) (lf 5704818755) (lf 56631493189671) (lf 14630469637)))) (node (node (node (node (lf 1335443) (lf 12214919222) (lf 1335443) (lf 1335443)) (lf 22542605918217) (lf 56630687948871) (lf 0x7803a41cc0c8)) (node (node (lf 1319057) (lf 0x7302a00cc028) (lf 1319057) (lf 1319057)) (lf 3288719399) (lf 7315529805) (lf 0x7883bc1ce0af)) (node (lf 0x6c82e4132097) (lf 0x5f02e016e096) (lf 46734747664404) (lf 17249059056)) (node (lf 14966579355) (lf 34638576148527) (lf 69825364451415) (lf 3195211))) (node (node (node (lf 319495) (lf 983047) (lf 319495) (lf 319495)) (lf 0x1d00b00548298148088) (lf 0x1cc0d6067031c184086) (lf 0x7783ac1960ab)) (node (node (lf 84672462880915) (lf 12482936890) (lf 84672462880915) (lf 84672462880915)) (lf 16040452263) (lf 7449747535) (lf 62129856946257)) (node (lf 87421711769747) (lf 8120639529) (lf 0xde06c035c18c096) (lf 3244301)) (node (lf 2885984291) (lf 0xfe05f82e816c0ae) (lf 6376103969) (lf 3342701))) (node (node (node (lf 630829) (lf 14362001425) (lf 630829) (lf 630829)) (lf 0x5d82bc1560a3) (lf 0x7483641920c5) (lf 0x7883b41d60cd)) (node (node (lf 30238650343447) (lf 14362001492) (lf 30238650343447) (lf 30238650343447)) (lf 0xf005882b8158090) (lf 1712209) (lf 0x2000f107703a01a00b0)) (node (lf 4093911069) (lf 0x3c01d80c805401a) (lf 0x5e02d814809401a) (lf 3227927)) (node (lf 368677) (lf 6644342851) (lf 7181459491) (lf 11274616837))) (node (node (node (lf 1302673) (lf 0x5d0260074018) (lf 1302673) (lf 1302673)) (lf 4094009381) (lf 0x6d833c19a0cb) (lf 69826572574767)) (node (node (lf 0x5b827c12e093) (lf 14630715482) (lf 0x5b827c12e093) (lf 0x5b827c12e093)) (lf 32989107339300) (lf 5839167571) (lf 69826438225983)) (node (lf 1302559) (lf 4094124061) (lf 6241820749) (lf 3178801)) (node (lf 0x4980cc02e014009c044006) (lf 5704884293) (lf 0x6e033818808c026) (lf 15704342533)))) (node (node (node (node (lf 1089541) (lf 13422878792) (lf 1089541) (lf 1089541)) (lf 0x380148098048008) (lf 0x67832418e0c3) (lf 1925227)) (node (node (lf 1543675923) (lf 0x7f02a00fc028) (lf 1543675923) (lf 1543675923)) (lf 4228243499) (lf 14027432139) (lf 0x7783ac1ce0cf)) (node (lf 0x1b00b804c8258128088) (lf 1515577) (lf 52232641470487) (lf 3219847)) (node (lf 0x1bc0be050027c134096) (lf 69823216705567) (lf 69825364418591) (lf 3211601))) (node (node (node (lf 1368199) (lf 10200743953) (lf 1368199) (lf 1368199)) (lf 1400875) (lf 43985364631620) (lf 0x7603ac1940aa)) (node (node (lf 46731190509587) (lf 0x7502e80d403a) (lf 46731190509587) (lf 46731190509587)) (lf 3288719401) (lf 7449731143) (lf 62129789829200)) (node (lf 0x6d8274136093) (lf 8120639513) (lf 14564376728) (lf 3162383)) (node (lf 0xc40320150098048023) (lf 4228358177) (lf 6308986912) (lf 3342703))) (node (node (node (lf 1679505) (lf 15435874321) (lf 1679505) (lf 1679505)) (lf 0xba05702b01560a2) (lf 0x1b00d00648318188088) (lf 16175177933)) (node (node (lf 47830836371475) (lf 16107044948) (lf 47830836371475) (lf 47830836371475)) (lf 483379) (lf 7583965263) (lf 679987)) (node (lf 6241624093) (lf 0x5e82ec15609b) (lf 0x6f836c19609b) (lf 3195163)) (node (lf 94569275629700) (lf 13356277955) (lf 7315431461) (lf 12482723845))) (node (node (node (lf 1433735) (lf 0x6d02600b4018) (lf 1433735) (lf 1433735)) (lf 11611234469) (lf 0x75836c19a0cb) (lf 69826438324303)) (node (node (lf 0x1ac09e04c025c124086) (lf 15436021862) (lf 0x1ac09e04c025c124086) (lf 0x1ac09e04c025c124086)) (lf 1499191) (lf 6107619411) (lf 69826371108926)) (node (lf 6375612447) (lf 12685107357) (lf 14832853149) (lf 3309873)) (node (lf 0x5b82bc1520a7) (lf 0x640314184084) (lf 0x7783a41ce0a7) (lf 983045))))))
set_option maxRecDepth 65536 in
private def yy_prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18e2487c0f50a69 0x1d0403a491187c2 0x1c743e287409227 0x7cc48ac00900ea) (w 0xd842b1491783e2 0x246638587130dca 0x107c48dc48107c9 0x24762148530883f)) (q (w 0x247e267852f0b65 0x1582490c39b0df5 0x249624289238b52 0x249e32e865b00d9) (w 0x24a639f87c30f39 0x1c64495c7c30e65 0x24be004892d80b2 0x121c31f49318192))) (q (q (w 0x24d638c80089267 0x17d249bc71b0182 0x1c7c39a49398cce 0x24f63a0893b80b2) (w 0x190414784a500d9 0xdfc493428f8c76 0x25062be806c927f 0x24b600481d71259)) (q (w 0xc124a1c70906c9 0x36c183494583d6 0x25260a48562928f 0x252e1d785af0e25) (w 0x253607180e1122d 0x1a644a7c7150e15 0xd9e126836692a3 0x2224a9c5c90c61)))) (q (q (q (w 0x1a2c32049558572 0x1724322862892af 0x256e12e864092b3 0x257635484d10111) (w 0x91a4aac4d112a9 0x172c004495f852a 0x178a38fc71f0e3a 0xfd42f249618b8e)) (q (w 0x1d8c3dd877292c7 0x259627c87e68ee7 0x145a4b3c6930dad 0x1f043c8496989f2) (w 0x25ae21486088f23 0x14944b6c4c10be5 0x1b6c2f2496f882e 0x8c17d49718a2e))) (q (q (w 0x25d616f8973804a 0x25de30786930c15 0x17924bcc7c10ed1 0x9c012897b8b8e) (w 0x25fe20685f292fb 0x1bea4c0c5a50a71 0x169c29c49838cde 0x261e2c486fc930b)) (q (w 0x25a6013802312d1 0x15a24c4c6930e19 0x145a4c5c5a3090a 0x9c011898d89ee) (w 0x149425f86f8931f 0x1d7e3e2875e9323 0x264e03a81330e82 0x265637e84c10df5))))) (q (q (q (q (w 0x1d724cbc19d0779 0x1984036475d8f86 0x266e25b86f89333 0x17ca4cec5930b86) (w 0xad4044499f880a 0x8c010810e9343 0x10a430249a3867e 0x268e0d689a2934b)) (q (w 0x16b44d3c6a70e15 0x26ae2c786fc9353 0x181a4d6c3ab06c9 0x19bc2fa49af8406) (w 0x171c2fc49b18b8e 0x26d62e385f29367 0x197c4cc49b78cde 0x26e64be87f29333))) (q (q (w 0x1be24ddc5930dfd 0x5241b549bd8d06 0x27060d6810e937f 0xbea4e1c4e70889) (w 0x1b7c28b49c585ba 0x272627385c2938f 0x170a4e5c3831355 0x1bfc4e6c3cb0d76)) (q (w 0x1d43958748939f 0x1d2625a899a8e57 0x27124cdc9a30ffd 0x17ca4d1c0250046) (w 0x274e2e789d1881e 0xbf24eac3910df9 0x27524ebc0250046 0x263c3f349d98b1e)))) (q (q (q (w 0x27760f0831893b7 0x181a4efc98f0fd5 0xe4437d49e183c2 0x279614d83ca93c7) (w 0x18324f3c39b1355 0x16142df49e9880a 0x268e19289a293d7 0x25c24f6c58313a9)) (q (w 0x1f9c01380250046 0x27be101831892e3 0x181a4f8c6650df1 0x10a429a49f38c1e) (w 0x27de0c7831693eb 0x18124fcc6db12c5 0x15fc4a049fb884e 0x14cc22585389283))) (q (q (w 0x2d42bf814a93fb 0x27fe2b485610a72 0x1002500c6970dad 0x81c3034a038956) (w 0x80c11d4a058d2e 0xf842508400940f 0x1e563e187949413 0x1a1c3a387af0f79)) (q (w 0xfd42f047bd80ea 0x283606382f89417 0x1492507c6d910d1 0x1c6c49a4a11881e) (w 0x284e1f38460926b 0x145250ac2e31269 0x286627b8a17818e 0x218250dca0b10a1)))))) (q (q (q (q (q (w 0x191443486930be6 0x7544b14a1d8b92 0x183c3088851108a 0x28863998058943f) (w 0x178438c864b0e36 0x3240e781d70012 0xbdc27e84fb0a1e 0x288e2e486e105f2)) (q (w 0x288a512c6130c09 0x219440387cd0116 0x21b442a833506da 0x184c1018236944f) (w 0xb2442881c7108a 0x19143608a0b0bc6 0x1c34332869310d2 0x289c16e88490756))) (q (q (w 0x172442a8099012a 0x17402d838110ca 0x15b42894a278dce 0x21642d2885d09f2) (w 0x2102514c3f5081e 0x31c18a831d022e 0x7540f582fd1092 0x28a44288615108a)) (q (w 0x17d42f986d903c2 0x1c3c38686650d5e 0x26c04c807b00f2 0x1b9c37788650b92) (w 0x21b442a833506da 0x288a513ca2710c2 0x289c1d5884905ba 0x219440387cd0116)))) (q (q (q (w 0xdb402e805b0702 0x289e4368855066a 0x45c179810b1081 0xc742f183c101a2) (w 0xe0c32286c1062a 0x17d437d886903c2 0x218435986790daa 0x26c04c807b00f2)) (q (w 0x288c16e88490b92 0x1b9c3778a2710e2 0x21b442a836d066a 0x22c3e6880710ca) (w 0xfd43098850944f 0x211428b8203046e 0x2540e381d505e6 0xb7442486df0132))) (q (q (w 0x21a450f86d89457 0x289c51585e30c8a 0xdb437386ef1446 0x1f3404d80990116) (w 0x21942e48855100e 0x1492513c86d066a 0x21c442c84f70b1e 0x118438a84050852)) (q (w 0xf9c4348a1f0db2 0x179442886430c8a 0x26404a89630bc6 0x2132516c5c90136) (w 0xe0c1c28a2f86c6 0x80c1308849060a 0x1e402e81e103fa 0x28ce3228a0a9463))))) (q (q (q (q (w 0x1844309886910a2 0x28ac4228a31046e 0x25451681c703aa 0xcd443285c90132) (w 0x259a515c85510da 0x259e04d80990e2a 0xd240d9821303e9 0x1c8c08b82610ed2)) (q (w 0x1d0c18e831506c6 0xe2c03a8849109a 0x12f40c583830722 0x1be437d81e10546) (w 0x17433c85f50be6 0x1724403808b00f2 0x289c515886110ca 0x28b60d6810a8ed3))) (q (q (w 0x45c4208a31818e 0x215418e831501a2 0x28d61c1886d066a 0x245c11f84b90c61) (w 0x213427e84fb06c6 0xb741c2838f0dc2 0x17cc0f08a351092 0x201c3e6808b0bea)) (q (w 0x218443285c910aa 0x28d61c18a271456 0x199c386871510d1 0x28a43874a378cca) (w 0x28e630a871510a2 0x21941c18a371469 0x21c45138a2b10c2 0x25344244a358ed2)))) (q (q (q (w 0xb7c1b78a229477 0x256411f8363109a 0x201c3e6808b10d2 0x1da44388a3710aa) (w 0x2184436833510ca 0x258251eca271456 0x8dc36c81c70c86 0x78451e87151472)) (q (w 0x25451b85f50be6 0x172442a809b0132 0x289c515886110ca 0x118251bc76910e2) (w 0xf9c42888690c2a 0x25842f289630c8a 0x28e62e4809b012a 0x28f608b830f068d))) (q (q (w 0x212416e894d060d 0x25bc20a853f0686 0x22c29c885909ee 0x28d42e488070f9a) (w 0x101451c81c70466 0x28ac430886d066a 0x2544328855144e 0x213251ac09903c2)) (q (w 0x8fc511836905be 0x16fc4ac855b0786 0x1bcc360856b0b02 0x185443486630c8a) (w 0x160c3838a2910a2 0x8dc1198a3d146a 0x7842028a39038e 0x17402d85f50be6))))))) (q (q (q (q (q (q (w 0x26404a808b00be 0x172442a88070f9a 0x289c515886110ca 0x1da4438886d066a) (w 0x185450d43c3946e 0x1c5436a86d70c86 0xf0c332866710d2 0x172442a809b0132)) (q (w 0x289c515886110ca 0xbda1e1c76910e2 0x286e19a82df06de 0xc7405a855b0299) (w 0x21341d583650e1e 0x7840f588491436 0x1b5437986650bea 0x190c32288690e2a))) (q (q (w 0x1dc02d81d512c2 0x288e2e4809b0132 0x21c451183c31089 0x289c51588610ed2) (w 0x245a1e1c86510da 0x1f3404580d301ae 0x6b40864769900e 0x289e1b783c69447)) (q (w 0xbe24c6c0c71319 0xe3c1e54a298186 0x19e44f14a2b834a 0x18a42488470946b) (w 0xb741834a378c62 0x28f627386be9473 0xf3251fc0db0611 0x1d92520c27704e2)))) (q (q (q (w 0xf12495c0591256 0x291613b8a4384e2 0x42a49ec93d00e9 0x1182061c0c30352) (w 0x26c04a86130852 0x29263e2871c948f 0xc72525c0090ece 0x19142f04a4d8706)) (q (w 0xb943704a4f8b92 0x2f4062892e94a3 0x294e40387cd0116 0x2643218645141d) (w 0x86c0874a0f8136 0x192c1fb85e094ab 0x13f44974a578b92 0x296e2bc8a5989f6))) (q (q (w 0x7ac2fc4a5d8a2e 0x29861c2830694bf 0x160c2b04a6381b6 0x299e280893494cb) (w 0x29a61f484070881 0xf12535c3f30bc1 0x19e42fa4a6d842a 0x29c627386c494df)) (q (w 0xc1a539c2150d81 0xfd44e14a7585ca 0x29de2c786f89387 0x19e42f94a798cd2) (w 0x29f60d683c694f7 0xe2c4c34a7f8716 0x2a0e24585689503 0x1832542c5c90bc5))))) (q (q (q (q (w 0x13dc3704a878412 0x2a2e0d185c29513 0x1bf2546c4f70a29 0x19a437c4a8f8706) (w 0x2a4e33285f29523 0x144a54ac5850b79 0xfd42894a9789ee 0x2a6e16486c09533)) (q (w 0x26434686550da9 0x36c2934a9d8136 0x28ce2e48a32953f 0x344550c4f70a4d) (w 0x2a8e42a858310b2 0xbea552c1ad0b7d 0xb241104aa783aa 0x2aae0ea897a9553))) (q (q (w 0x2a32556c1d505f9 0x2a94420811d0172 0x160c2b58097012a 0x2a8e42a88591546) (w 0xcfc557c1211081 0x2ac604b8095063e 0x1f4421b840108c1 0x25403d880b00be)) (q (w 0x13dc5084ab38136 0x2ade16e86e0956b 0xe1455cc36f06a5 0x1c8c3b081331092) (w 0xf4406480090e42 0x144c546809f01c6 0x201c3e685270a4a 0x17d2391c84909ee)))) (q (q (q (w 0x1c8a55dc5c703e2 0x2acc30c82330686 0x6c0d981c10386 0x250c426825f05be) (w 0x14fc31c863f0d3a 0x1bb43788a9d0a7a 0x1e402e83c30dca 0x160c2b58099012a)) (q (w 0x151442a88591546 0x1ec2d8855b0ab2 0x1ec03b85b300ee 0x250e07a81208e47) (w 0xbda359c6550d65 0x139c2de4aa383aa 0x2af60f585f49567 0x178255fc0c705f5))) (q (q (w 0x190c31c4ac18c86 0x1bb44f886389587 0x15642c18a9110ca 0x21c402f805b0b02) (w 0x1b5c37486d2958b 0x162563c09b0132 0x282c28c827902aa 0x172452b83f512c6)) (q (w 0x1ccc563860f10a2 0x5f403a873f0e36 0x19fc33c88610b7e 0x1be437e8665054e) (w 0x15ac40387cd0116 0x2b1a38dc86510e2 0x1b2431c4ac993e2 0x2b265648acb8caa)))))) (q (q (q (q (q (w 0x26c32a89f10da9 0x7542f24acd8132 0x1c6c5648acc959f 0x16042ac8ac510d2) (w 0x160c02f805b10e2 0x16942c0471b90aa 0x17c02d87230e36 0x1c8e1f3845e8e37)) (q (w 0x2a4a562c1d512c1 0xb7417b4ac9880a 0x199c2e785f2959b 0x2b4e33786f895a3) (w 0x17d256ac6b10c71 0x171c52f4ad78dba 0x183c2e3886094bf 0x21842e7886495b3))) (q (q (w 0x211256dc6930d1a 0x18dc2454add83aa 0x2b8622f885095bf 0x2b8e00c81491505) (w 0x2a92572c6790df1 0x6b42e24ae78b12 0x103c2944ae989ce 0x1d0e3a1807495d7)) (q (w 0x2bb6183894d0609 0x26d2577c6451509 0xe2c37d4af1881e 0x2bd60fe860695e7) (w 0x1ec56386b30db1 0x1ace04d809900f2 0x19e436a865510c9 0x2bde04d80990cca)))) (q (q (q (w 0x2be638a86930e15 0x160602d805f0b01 0xcfc57dc0c70215 0x21040688afd835a) (w 0x2c06372870e95ff 0xcac16e83070706 0x34457f80f51092 0x2bfe38d88550a66)) (q (w 0x1bea581c0b506c9 0xfd421f4b058706 0x2144584c4e7160f 0x26dc4308b0b8852) (w 0x1c6c42a8531080a 0x146257fcaff10e2 0x199431d4b0d87ea 0xbec5238adc961f))) (q (q (w 0x285c28c86df07ce 0x21542b5833f018e 0x291e57f85431082 0x14e42738405160d) (w 0x291c29d80f510a2 0x291e42a8aff0e36 0x3d44208afd10a9 0x1c6c29c8add81a2)) (q (w 0x171c549870a95fb 0x2bfe37289b710e2 0x291c4308afd080a 0x1c6c57f4a478e36) (w 0x1014585840510c2 0xe444384afd90aa 0xb7418383830e1e 0x14e406886e5064a))))) (q (q (q (q (w 0x291c424871b15fa 0x2bf61c88848948f 0x2bfe42080f51091 0x2c2e00c80b51505) (w 0x17cc20283c30a61 0x1c2c430866515b6 0x1c6c38a8a9d15f2 0xd2256dca4710d2)) (q (w 0xc5437286b30c2a 0x150c56d8a4710d2 0x78407a871b0a62 0x21c458288610bea) (w 0x144a359c85915b6 0x25436d8ad91426 0x1b9457b4a138136 0x2b6c4388a4710d2))) (q (q (w 0x15ac50986b295b3 0x150c42a8a4710d2 0x2b6407a871b0a62 0xf0a359c85910c2) (w 0x1acc3078ac70d16 0x21a438d85310a86 0x1ace42c80f5148e 0x1bb436a85fd0db1)) (q (w 0x1b6604d80990dca 0x21843728af71369 0x1b6620286d91427 0x21c452388690d66) (w 0x21a2359c85915b6 0x2b6c4388a471426 0x1a2c36a4a13880a 0x26c04c86ed0786)))) (q (q (q (w 0x14e42998a130dca 0x291c434871b0d66 0x1b6443446b390b2 0x1b6656d8871148e) (w 0x284e16e8325060d 0x1b6429c80d115fa 0x2b6c43888490e36 0xf2a359c8590d66)) (q (w 0x1acc43646d98592 0x291e27b8a988d67 0x254202840f15c1 0xb243624ac78136) (w 0x2b6e32885e295b3 0x144c1f38ac70a49 0xc72570c4f70b1e 0x15a40a58af78756))) (q (q (w 0x253400c83e31092 0x14a421b81e101a2 0x214422f896f0bf2 0xf9c1fa83ef158e) (w 0x202c3e6807b0a26 0x254045807700b6 0x13dc28d88070136 0x14a257ec5c70bd6)) (q (w 0x2bf44384b0581a2 0xbda570c85515c2 0x9040df4afd85be 0x1640f281cf05c2) (w 0x1cfc39a800900ea 0x1e7c3e187c50e32 0x185427488450f3a 0x201c04587cd0d6a)))))))) (q (q (q (q (q (q (q (w 0x17d2120c4390b8e 0x186433783431476 0x6ac08d824110d2 0x16fc068809f034a) (w 0x1f342c785270b7a 0x201c04b80950116 0x105420b85c70bd6 0x1b9438842418172)) (q (w 0x17d418286650706 0x69442482dd122e 0x46c2df831f0686 0x15ac0688523013e) (w 0x25c04a808b0f9a 0x105420b871b100e 0x1b1238cc0b90d66 0x6ac02c8651058e))) (q (q (w 0x28ee04587cd0b72 0xf24588c3830e25 0x32402c4b1384ee 0x1adc35d89611626) (w 0x1f1439a8a3b0b8a 0x199433980750e82 0x1aee403808b0f9a 0x1d415183350795)) (q (w 0x16439987c30e7e 0x71c2f186510d7a 0x25404587cd0466 0x7842e388070132) (w 0x212406089168e83 0x201c04587cd0686 0x1b0c2dc87409477 0x1f0c39f80750586)))) (q (q (q (w 0x178c32880590e66 0x32451d8233038e 0x164435d85f503c2 0x21a430c87190a4e) (w 0x201c04c808b0f9a 0x105420b85c70bd6 0x118428a824110e2 0xfdc04a809b07ce)) (q (w 0x14fc29e84050a26 0x13dc38d886d15c2 0x1acc2c0851b10aa 0x2a741e146bb8ad6) (w 0x90443886bb0e2a 0xf9c1fb84610a2a 0x13dc04d80950a26 0x2b8429e853f10aa))) (q (q (w 0x160428d856b0e36 0x1d62120c6b3080a 0x1d407287450f76 0x253404f85910d77) (w 0x17e42948525054a 0xfbc28a85f312de 0x14fc08182410a26 0x1f342b585c715c2)) (q (w 0x146c38d88070116 0x1acc2c0885509ee 0x1606372870a8483 0x1c6638d83c30d3a) (w 0x7441bc82e105ed 0x1cd438e80590012 0xc7c3c788450f8a 0x118408d841b0c26))))) (q (q (q (q (w 0x34404f84b302aa 0x149c2de85bf080a 0x25404587cd0a4a 0x2184403809b012e) (w 0x2c1238ec0b910a2 0x1c6422f811d080a 0x2e438e858f10e2 0xfd41f788510a2a)) (q (w 0x15ac28983e707ee 0x13dc04d8097012a 0x1c6643086b310aa 0x21c438983830db1) (w 0x21a408281090b1e 0x14542948525108a 0x10142fe86130c1e 0x14fc428845f08ce))) (q (q (w 0x1c641f383f51082 0x26c04a856b0a26 0x1acc42a84f70a36 0x906120871b10c2) (w 0x122a2fec5850a49 0x1f0c39f46d987c2 0x171c2e488fa8e33 0x1c7641c80888e37)) (q (w 0x1cce16f82dd1141 0x1c3239ac4f91531 0x268239fc69b075a 0x10ec2de4741807e) (w 0x28ee1c283049343 0x12a42784ae185ca 0x1a403583808953 0x2c4e2598524960b)))) (q (q (q (w 0x2b9a58ac58d0b86 0xea44aa4ae78ada 0xe8c2cf86fc962f 0x2c6e207852a9633) (w 0xede1dc8083076d 0xee603480670cc5 0xd4a331c2090639 0xc5258ec2e50736)) (q (w 0x172c1fc4b1f8406 0x1e32590c5e30bd2 0x59c147478d8f86 0x17d2591c36b06c6) (w 0x13fc46c4b258b8e 0x2ca624183e4964f 0x1be2595c5a50e25 0x9741b14b2d8b06))) (q (q (w 0x2cc62c486f8965f 0x13a4494c92900e9 0x2cd62c48ae49667 0xd8a59bc69d0e25) (w 0x13408d4b398386 0x7060e081dc9677 0x2cf60598165019d 0x1e1a59fc64511b9)) (q (w 0xdb41b147878f8a 0x2d0e12d83629683 0x2d1614c82970609 0x14e23c4c7c10f11) (w 0x2d1e20286f90b06 0x1cbc524ca490011 0x2d2e36d85e09693 0x2d362cb84ff0a49)))))) (q (q (q (q (q (w 0x1cee02c87af0e75 0xe8c5a7c5950df9 0xa9c152830496a3 0x2d562e4868696a7) (w 0xd8a38cc71900e9 0x19640364b5784aa 0x65c1b246578cae 0x18d631a856696b3)) (q (w 0x18e25adc04d0245 0x18325aec4850d3e 0xccc1e34b5f8862 0x9f416b4b61835a) (w 0x28260178a0896c7 0x2cf236cc4a10db1 0xb40ed4b3d8056 0x77601681dc83b7))) (q (q (w 0xff2201c02f0805 0xbc20043fd805e 0x83e01f820e8803 0x6ba108c03f0421) (w 0xb40ef41af812e 0xb5e04c82d683bf 0x832080c03d0201 0xf407f420d807e)) (q (w 0x3f601e80fc81ff 0x255248fc19b123d 0x9ac4af49558082 0x6c604b81b092bf) (w 0xb6216dc09905b5 0x26416a42d98132 0x33e01580ce85ab 0x13c2279c09b09e5)))) (q (q (q (w 0xec02744f18136 0xffe01783fe809f 0x10ca21ac0410869 0x10421b44338082) (w 0x13d604d84f4886f 0x2a72501c02f1405 0x26c2544a9d8e2a 0x2d8e04c8b628953)) (q (w 0x12a0e0c27f0381 0x24c274404b8042 0x11e010804684ff 0xfe2024c0210091) (w 0xe420d43f9804e 0x107601c841c8837 0x7d220cc0390831 0xdc0fb41f5806e))) (q (q (w 0x3a601a80e883ef 0x3aa072c03501c9 0x8c06540eb806a 0xb2e04882ca8197) (w 0x2572073c03501cd 0x10458b44e98082 0x2c5e33389d292bb 0x245a061c3330185)) (q (w 0xd44a64917806e 0x28763328a1c929b 0x22390c7210011 0x1c9c00447258e4a) (w 0x2639480088e4f 0x162394c73900b1 0x1cf402c47378e6e 0x1ce63a2807480b3))))) (q (q (q (q (w 0x142203ac74700e9 0x1e8c284473d8f4e 0x14263d285088e8b 0x1d923a3c7c30ea5) (w 0x1f0c3b647538f86 0x1d363e2874c8ecb 0x1e5a3b6c7c50edd 0x1f143d4476f8f8a)) (q (w 0x1e8e3e287b28f2f 0x1cc23a2c7c50e89 0x1f043a747318f82 0x1d5e3e087568e9f) (w 0x1df2390c7c10e41 0x1eec392477d8f76 0x1ca63dd87288e4b 0x1c9a39cc7bb0e71))) (q (q (w 0x1ebc03a47278f5e 0x1d6e3c1875a80eb 0x162004c7830011 0xf400e40598f06) (w 0x206040801c807b 0x723c1c7c70039 0xec00e40318062 0xfe01f801c8077)) (q (w 0x72020c0410039 0x1fc00e407d80fa 0x1e96404801c80ff 0x723d3c80b0039) (w 0x206c00e47a99052 0x1ece409801c8f5f 0x723ddc82d0039 0x207c00e47c1901e)))) (q (q (q (w 0x1f16418801c8f87 0x723e3c83d0039 0x205c00e48099072 0x203e411801c9017) (w 0x72409c8270039 0x44044401d906a 0x4e00980888023 0x22200ac0150111)) (q (w 0xcc02540898f96 0x11e01980468097 0x12a024c0330091 0x234023404b811a) (w 0x1260468048808f 0x2d8a027c029009d 0xb40e042a98552 0x1e0e00f87828383))) (q (q (w 0xea018c7c90061 0x1f3c3d2403b8052 0x1e9e3e887a68f4b 0x1ea2044c7d10111) (w 0x1f843d747a98fe2 0x1ece3ec87b28f5f 0x1f023ddc7f50f75 0x1f943e147c18faa)) (q (w 0x1f163fc87c48f87 0x20223e3c8050f8d 0x1f7440547cb9002 0x1fc63f4880e8fa3) (w 0x72404c7ed1025 0x74c4b0401d8ffa 0x88454f80489017 0x2512407c32703d6))))))) (q (q (q (q (q (q (w 0x204e1728385064e 0x205e0d6833b0799 0x206e31c82830c81 0xf1240fc48707c9) (w 0x2a8a411c385064e 0x1832413c2df0662 0x52a414c041007e 0xc9c43a482d80d2)) (q (w 0xca443948318676 0x13a418c8311116 0x66c080404f812a 0x20e60cd80fe906b) (w 0x20f6040807d0b65 0x227c4808a5f1165 0x297e1cd86fc90e7 0x2282551c5c90bc1))) (q (q (w 0x65c0a54b6393aa 0x2d9e333862696cb 0x297c4578a911159 0x2dae1c586fc96d3) (w 0x173c5374b6396c6 0x2db626284f494df 0x2dbe020803d0a69 0x97a5b8c60f0c09)) (q (w 0x21c26586411036 0x2dd632b863896e7 0x2dde12e86570c75 0x5325bcc2070c19) (w 0x36c2954b7b832e 0x139426f893c96fb 0x2e0612e8b2296ff 0x2e0e2d685af0029)))) (q (q (q (w 0xc125c2c24f0c79 0x161447c4b8785ca 0x163c4724b8991de 0x209a5c4cb890b12) (w 0xc944454b8b86de 0x15dc49e4b8d866e 0x24525c7c5bf133a 0x17342de80a10962)) (q (w 0x14542a8854f0b96 0xe7c1ce856d0dc2 0x20443eb88430dfa 0x2e463af89128963) (w 0x1e625c9c5c70dc1 0x171c46d4b958e42 0x144a5ccc6e1172f 0x2e762bb8b9b87ee))) (q (q (w 0x3041ba89351442 0x2bf42e585cd0192 0xdd616f86e105f6 0x12e420d80090f25) (w 0x1d5c3a14b9f8072 0x171c2e68b9e9743 0x2e96326880a9747 0x4c417087210ec1)) (q (w 0x149c5d181810dc2 0x2e440984ba38a4a 0x2e9e16f86e09723 0x172446d869d11b9) (w 0xcdc1ba4ba98b8e 0x4c3d44bab83aa 0x217642e80150022 0x172445e869d117d))))) (q (q (q (q (w 0x2e8c2a74bad8b8e 0x23c2e14ba38aa2 0xe144594baf8126 0x2ece27384429763) (w 0x24ba5dac74f0e6d 0x4142df4bb7825e 0x2eee2e486e09773 0x2ef61cf839d1279)) (q (w 0x178c489864b1275 0x2f063a580ca977f 0xc1a5e1c5cf0dc1 0xcc41e24bc58736) (w 0xc9c1824bc78592 0x15b428a4bc985ca 0x233a5e6c0c71797 0x1b0a5e7c90309ce))) (q (q (w 0x1e343c24bd18592 0x2f560e882f697a7 0xf125ebc0f5062d 0x13842de4bd98592) (w 0x1e125eec56f17b7 0xdbc17c4bdf8e32 0x7a40f2891497c3 0x2f9628286e097c7)) (q (w 0x3d42994be78baa 0x217c415893c97d3 0x194c02c87b697d7 0x1d0c3ab80ea97db) (w 0x244c24d893a97df 0x141c3904bf18bca 0x162427c84b097e7 0x12c616f8891112a)))) (q (q (q (w 0x2fd627c856d1531 0x24d25edc57717b5 0x17925fbc4fb09fa 0xbec5fcc6db0a1e) (w 0x15e42bb893a97f7 0x12c65c584b097fb 0x24325ffc4930b89 0x238c47c84f91756)) (q (w 0x200c41d886f113e 0x15cc5cd44b18962 0x300626586d89757 0x17a24c9c2a11325) (w 0x75457e4c0383aa 0x301e3a680ca980b 0x2efa604cb8b1121 0x2fc25dfc5c90d02))) (q (q (w 0x7542e38ac50d0a 0x302e325862897e3 0x303632784e50d7d 0x303e27080450889) (w 0x247e18e891f0c19 0x304600a8011007d 0xddc609c0c905f1 0x6ac2df4c1585be)) (q (w 0x6941e34c178af2 0x18ea60dc36f1833 0x31c5864c1d84a6 0x30862e488e8983f) (w 0x1dce09987730491 0x2162611c3f50bd1 0x3044c94c259542 0x305417c835306a2)))))) (q (q (q (q (q (w 0x1bec37e85950b26 0x210c408838b06de 0x16f2613c2df0a8a 0x2e840734c298e92) (w 0x309a5d0c30716a6 0x309e1b78afd03aa 0xfae27d83eb0a25 0x30ae27e80c10a29)) (q (w 0xb7c0ea8bfb06e9 0xfac615872086eb 0x1d0c4898a2117fa 0xfdc28c4c2d8e32) (w 0x1c644898a2117fa 0x30c60928352985f 0x14645fb83f71441 0xf5c3704c338a2a))) (q (q (w 0xa6c152821c986b 0xfd44fc8512986f 0x30e62e4890493f3 0x30ee04680910445) (w 0x304261ec3f50a2d 0x27d261fc2090862 0x10144da49f58a76 0x310e1988c269883)) (q (w 0x2272622c0f513e9 0x309c6218c47866a 0x200c19b8374984f 0x227c486886f1076) (w 0x310e27b88ee86eb 0xdd2624c36f16c1 0x12410f4375984e 0x24d4613c73103ca)))) (q (q (q (w 0x3240608a210e6e 0x30241ba84b09897 0x6043b0813286eb 0x70c12f44b18e42) (w 0x13ec27e8a48989b 0x31465fe8a17189f 0x2a82629c38b1891 0x173438f4c558b1e)) (q (w 0x315e214860c8e3f 0x292262cc76f1225 0x2f462dca2107d6 0x313c28a40bd818a) (w 0x1c644898bfd017a 0xfd46278512817b 0x317630789a4818b 0x292262fc3f50881))) (q (q (w 0xfdc1f78a21017e 0x2ff462785150a26 0x244a05fc7191226 0x30a262dc71918b6) (w 0x73c6274c298b26 0x318e25f852498c3 0x9224c8c59d1321 0xcdc60246258c4a)) (q (w 0x140c0538526980b 0x319e26e85c298cb 0x149a634c67911fd 0x392635c09f0a06) (w 0x31b629585250156 0x1f6a5dacbb50195 0x4c3e549a39346 0x31c605080ca98df))))) (q (q (q (q (w 0x44639c0130f65 0x1ca43d54c75802a 0x31e63af813298ef 0x31ee0c5858d1225) (w 0x31f646d866f11bd 0x2f1263fc49f09e1 0xe744894bc585ca 0x23c2e24c81873e)) (q (w 0xddc5144c838126 0x72417d4a2985be 0x3040c289928393 0xb7c17c835306a2) (w 0x32160ea8bbe9327 0xe40198bb31039 0x321e25f843e9767 0xcc01b81d5043d))) (q (q (w 0x322e105860c9913 0x32362e184950b7d 0x3212647c1970acd 0x4ac2a84c858cfe) (w 0x2acc0ac85c29923 0x15c46484c9389ce 0x325627285bc9923 0x325e2bc80c91519)) (q (w 0x15823a7c74f0195 0x111c1fe4c8f991e 0xdbc5e34c9987be 0x18e437485609937) (w 0x265460a8992993b 0x106264fc6fd0df6 0x328e6278ca18f1e 0x6ba652c4f70a49)))) (q (q (q (w 0x329e08f812102d6 0x1492654c09316fd 0x5742df4cab8a02 0x101c6554cad8356) (w 0x32c62ea8720995f 0x32ce272849b0d7d 0x194465ac7310e6d 0x12841fe4cb78c9e)) (q (w 0x7942fa4cb987c2 0x72c05e4cbb8ba6 0x32fe0d683ca997b 0x1b6c2924cc18676) (w 0xdbc5ec4cc38be6 0x331e30e8604998b 0x33261fb864f1805 0x1bea49bc9371441))) (q (q (w 0xd42944ccb8cd2 0x75461d4ccd8072 0x333e33b86fa9877 0x2443614cd1873a) (w 0x12f45834cd38126 0x30438f4cd58e92 0x2a4433788fa99af 0x7545774cd98df2)) (q (w 0x337638f86e099b7 0x337e27b80c71879 0xf12670c3331419 0x3043904ce38586) (w 0x6dc136824899cb 0x13e42a84ce786a2 0x33ae2cc86f899d3 0x24c0468445109d))))))))) (q (q (q (q (q (q (q (q (w 0x33be2808a4899db 0x26f2678c68b0c0d 0x5401e45998b32 0x173c49c4cf38026) (w 0x33d617182f89273 0x101c2944cf78176 0xa8c18444078a02 0x62c4894cf9860e)) (q (w 0x3f267ec4bd19f7 0x1a9c3894cff8326 0x9cc49d4d018b5a 0x24ec67e4d0382be) (w 0xb843704d058072 0x73c4964d078b9a 0x5cc251806c925b 0xfe20b9c5630ad2))) (q (q (w 0xeac1b14d09891e 0x343636e82f69a17 0xe3c38c4d0f8bc6 0x91a688c30719f2) (w 0xdaa14ec29d0372 0x1492689c3650502 0x13e45e64d158b06 0x105420b89149a2f)) (q (w 0x346e0eb8a849a33 0x2a7a68ec191035d 0xfbc4974d1f89ee 0x73c0648d2187ee) (w 0x2f8a691cc2b03ae 0x1c32692c5f901b2 0xb244114d278d3a 0x34a62e6892e9047)))) (q (q (q (w 0x872695c6db0a2d 0xaac16b4d2d8592 0xa40168239047a 0x173449a4d2f80c6) (w 0x1a640444d318b96 0x2a843f64d338d36 0x34de0d0811a9a6b 0x7542f14d3981a2)) (q (w 0x34f621487f49a77 0x1712542c1d51509 0x17642894d3f8352 0x1a2c62e45d98dc2) (w 0x350e28882fa9a83 0x1b846a2c5dd0a2d 0xc126a4cbf71a8f 0x96c31d4d4b8722))) (q (q (w 0xe845a986fa9a9b 0x75c1bc82f69a9f 0x354e27385c49aa3 0x1b026aac6a90111) (w 0x1be26abc2c316a6 0x356e33a8d598b26 0x357636183c10b89 0x1f643fa8613046d)) (q (w 0xa4c0f381f305ae 0x7840318029005a 0x358629d85329abf 0x358e0af815b1519) (w 0xf1c0ac81551519 0x125454b4d659ac6 0x2d4c3614d678926 0x55c1e24d698586))))) (q (q (q (q (w 0x19d44dd41578796 0x35ae19c8a0c9377 0x34d21cfc39f169d 0x306a5a7c0d101ea) (w 0xdb43794c1b8712 0x15a431b836a9a6b 0x38c2934d6d828e 0x34642e986e09adf)) (q (w 0x35ce1e984709ae3 0x9fa6bac5dd0dc1 0x10fa21ec10f087a 0x9826bbc3f3092a) (w 0x4c26bcc363055e 0x62437e4d7b8142 0xfe21d1c3a3060e 0x1e143968049018e))) (q (q (w 0x35fe33f87189afb 0x244a6c0c20d0c19 0xde46824d83989e 0x6b41908afa9b0b) (w 0x2b7a57dc7dd01b6 0x244c2b08713095e 0x1ea449d85a506c6 0x15e4404836d06f2)) (q (w 0x2bec506856d0aee 0x7c032856b0fd2 0xb7419087cf0f92 0x20141c7838d0706) (w 0x1f741c287af0722 0x2b7e005800d001e 0x2bec50b84f90b41 0x12d439c87ad0722)))) (q (q (q (w 0x2b7c55281ad0b8a 0xe343e787c9071e 0x3400787f10fba 0x31c3f845a18016) (w 0x8cc3d98219021e 0xc141e581e1057a 0xa401681ad0b42 0x40c1a382dd0642)) (q (w 0x3c006800b0fba 0x16865248cfc8433 0x1c2a203c4071491 0xd943d747ad8b06) (w 0xc1c0cc838515bf 0x2c06881010326 0xb74190800f001a 0x98257dc7dd0a36))) (q (q (w 0x361e15980890d46 0x289e1908385144d 0x14926c4c1a10239 0x101a2cec59d0816) (w 0x1f2400f8303036a 0x304e1bd8c12880f 0xc841c780e3060d 0xeb41b54d8b85ba)) (q (w 0x361c3894d8d84b6 0xe0c1c287af06c6 0x18c007800d0016 0x1a9c6aa4d878fba) (w 0xc140da80c49aab 0x30ac073875505ee 0x47429d87e50fd2 0xac014801f01a2)))))) (q (q (q (q (q (w 0x8643ea82dd0f92 0xc841e381a50a36 0x1d5407340c58fba 0x9c404f81a517fa) (w 0xbe41e383c5018a 0x7c18387e905ee 0x1f7416e83210f9e 0x17ca6c7c51b0432)) (q (w 0x171c2e18d91897a 0xf041638b7f185a 0x2dfe3e787c9003e 0x1b0436182791951) (w 0x2aec3f48c1316fe 0x355400e87bb05ee 0x1c3c38987150cca 0x363c1c1838d071e))) (q (q (w 0x3c006801f0016 0x6bc16e83210f92 0x11a6c9c7dd00c2 0x11042708cb5996a) (w 0x14e420283f5087e 0x14ec1a287e50426 0xc1c068811d0236 0x1f3c0158029003e)) (q (w 0x1fa43ee82dd0642 0xdec1bc82190faa 0x6bc6c9836d1b0e 0xdbc6c74d8780c2) (w 0x1cfc38687e10706 0x1840d787151a66 0x34ce6c385ad0112 0x14ec08e852f08bd)))) (q (q (q (w 0x364e017802b0052 0x1ff26cac25b06d5 0x364c3f28ab31a66 0x1f542b685bd09ae) (w 0x160c03081af0432 0x346c385a50f52 0x34ce3f4800b001e 0x2d4437d89951741)) (q (w 0xb743e787c91856 0xde45fe4d878a36 0x2ff41bc82f89b27 0x7c5d089130182) (w 0xe4410c87cf0f92 0x1f7419082dd16a6 0x2d4437d89951b0e 0xe4428d82190642))) (q (q (w 0x34cc6c3c8050fba 0x3c006800b0fe2 0x47468e85329a67 0x3cc03080290056) (w 0x365e10c87d51a66 0xf1c513836d15bd 0xc84007800d0016 0x35a45bf4adf8fba)) (q (w 0x139c56f83cd1576 0x1a7400e81a10f76 0x1c4c38a819f0cca 0x14ec3f281770b5e) (w 0x340058d971826 0x1f7419082dd001e 0x1f5469980f30fd2 0x2ff43aa4b7f8432))))) (q (q (q (q (w 0x6840738271018a 0x7c56f8307078a 0xbdc0bb851b0f9e 0xc8416e82f90182) (w 0x86469987e90fba 0x16bc5bf870e818b 0xdb40628391100a 0x341b5836504c2)) (q (w 0x34cc04187dd00c6 0x3141d78d86818b 0x1ea2062cd330fd2 0x1f94062814717ea) (w 0x365c69987e90a76 0x3400582190faa 0x6846c740c5801e 0x1f841c2836f144e))) (q (q (w 0x1eea062c7dd018a 0x8dc2928613082e 0x85461687d90b1a 0xf1415e8271168a) (w 0x7c005802d0a7a 0x1f24014800f001a 0xb7460984f70f9e 0x2e1c0da81e11b16)) (q (w 0x2bf406287ed070a 0x2bf63ee832106de 0xf1c0d08afb0239 0x1f54190802b0052) (w 0xe1406287ed0432 0xd2c1c0836f0fba 0x1fc457e806300c2 0x2bee007800d0016)))) (q (q (q (w 0x2bf61bd81ab078d 0x6bc0c7818d15bd 0x354c165418f8342 0xdec17c83cd02ba) (w 0x3040574adf80a6 0xbe46c98a8c96ff 0xbda699c7cf003e 0x2ff41bc8d539482)) (q (w 0x35a63e7801f0b6e 0x2a5c1e889170835 0x4d43c88b7f1ad2 0x31ec2c6875f0e86) (w 0xc2455085290b0a 0x362c3e787c9003e 0x3143f68c1309ee 0x361e3ee832105ba))) (q (q (w 0x17e42e983d71491 0xdaa1ebc7c9003e 0x1aa434e814704c2 0xf5c3fa87131aaa) (w 0x31ec3d48d69152e 0x2c2c185850a46 0x1f24031800f001a 0x13ca1ebc3830f9e)) (q (w 0x148e3898af90d4e 0x2246c7c2010c15 0x148c2d585a91aaa 0x135c2de856d0f52) (w 0x194005861308c2 0xbc014800f001a 0x364e0e782f68a47 0x10142918d710f75))))))) (q (q (q (q (q (q (w 0x38418183d70a4a 0x1f2400f83831b0e 0x362c57d87af0f9e 0x3400587e909ee) (w 0xc8416e87ed001e 0x31429e84390fba 0xde452182f69ae3 0x104452581f69487)) (q (w 0x16342928d191b2f 0x1f3c3e4801f185a 0xebc6aa4d9989ee 0x149420285230c16) (w 0xd8a291c61309ee 0xaa416b8d55875a 0x8dc291858315f2 0xbdc3fa836d0c26))) (q (q (w 0x290c6cc81b503e2 0xc1c18280e103c2 0x18c014802d1ae2 0x14f46c58afb0f5e) (w 0x3400587e91826 0xb7406287ed001e 0x35c63ec87dd0642 0x1fd4291858315f1)) (q (w 0xc140f081f31abe 0xb743ec8d71071a 0x2c1908afb0f5e 0x1f743f6800f001a) (w 0x148e062853d0fd2 0x2a825eac37917a9 0xa42c68b151a72 0x16f269cc4f70056)))) (q (q (q (w 0x359c182830907ae 0x2ff449d800303c6 0x1f2400f8913185a 0x3457d87af0f9e) (w 0x304c6c5800b001e 0xb7406287ed17aa 0xc126afc7dd0642 0x34e46af838d03ce)) (q (w 0x1fa42918213068a 0xc8410c87d505ba 0x148e3ee80c50fda 0x33e41e580d11b11) (w 0xac014838d168a 0x8643ea82dd0642 0x63c08e4d398fba 0xac014830701a2))) (q (q (w 0x1f5416e832100c2 0x2ff20c7c7dd0432 0xd94489836d1aa6 0x6bc0c68b150b7e) (w 0xc0c08e83d70342 0xa400f80d101c2 0x1f3c3e480610056 0x362c10c87d505ba)) (q (w 0x148c0c783831a72 0x2bec3d787dd0642 0x13dc005800f001a 0xbda10cc0c50fda) (w 0x2a5c20383f11b0a 0x31ec6998d690182 0xc2455085291b0e 0x7c27b8c130432))))) (q (q (q (q (w 0x34e416e87cf0f92 0x1fb41908523031e 0x1fc457d87dd018a 0x63e005800f001a) (w 0x63c40289d90fb9 0x144a062c0c50fda 0x1af41e6418f87de 0xc0e207827e8433)) (q (w 0xf5e1fa8d2b1415 0xfc617484fd0dc1 0x7d2203c2970789 0x6d417b45239256) (w 0xa8c20347dd8376 0x24ae3b381f4880f 0x1f841b78a6d1435 0x3d41a44a6d8756))) (q (q (w 0x31418a831d15f7 0x2c541c18a6c962b 0x2c3d980c503c2 0x1b82536c00f001a) (w 0x78418e4b1585c6 0x34ce15a820e9a57 0x34e61d883b30111 0x1c3a6a9c3ab0e25)) (q (w 0xb5a6afc7130d92 0x5fc37e4d69855a 0x16a4389417f82fa 0x134c31c4d718d46) (w 0x8ca6c3c5611b0b 0x36261018b1f1ad2 0x1fb46ccc4f70a51 0x183406884050862)))) (q (q (q (w 0xf226cdc0c50632 0xa41c183131a6e 0x31269bc0c50056 0x1a3c31c4d9d862e) (w 0xcd44004d9f890a 0x1fb427b8aea9003 0x31418b80d101ea 0x44c4fb81ae95d7)) (q (w 0x149a089c0c500c2 0x1c3a4fbc4ff0b0a 0xe5449e4da18e2a 0x36961d5870c9b47) (w 0x36226d3c2c31951 0x3140318029005a 0x1f540d08b3a9b13 0xb7c1b78a0d078e))) (q (q (w 0x26c440283ab0fc2 0x35a411981e10626 0xac014802d0706 0x36243dd80c500c6) (w 0x3c005800d0d6a 0x2242d688389b53 0x1c4c2c1819b169e 0x17d44d88665100a)) (q (w 0x31400581e103fe 0x36a46ce83150b8e 0x3146c487bb0c2e 0x3c006800b0fd2) (w 0x366a41cc6b51002 0xea41d380890d3e 0x1f143d781e1062a 0xb2466d8b8b043a)))))) (q (q (q (q (q (w 0x20e43d9861903aa 0x2c3f480c50d6a 0x20e6400800f001a 0x145c6098bd5126d) (w 0x1b742e685cb093a 0x258c4fc8c030db6 0x1f3c3e4801f07ea 0x31c6254d8983aa)) (q (w 0x1f2400f82fb17aa 0x88a6cdc1d50f9e 0x31c6be8c4b04ea 0x7543e787c9003e) (w 0x1cda625c3ef07ee 0x312c17e837906f6 0xb8c17089350e42 0x25ec1fb83ef1b36))) (q (q (w 0x1f0c30787bb158a 0x7c00581d51b12 0x1f3c3e4800f001a 0x12746098a209afb) (w 0x145c28c86df17ee 0x36763e787c9003e 0x24d402384090881 0x24ec510872f1b53)) (q (w 0x36ae3e787c9003e 0x111449a872d008d 0x36ac24b849d07d6 0x367406080c70192) (w 0x17844b18279039e 0x1f943dd83f50b8e 0x35f43ec86150c22 0x1f2400f88390ffa)))) (q (q (q (w 0x3c006800b0fd2 0x3c404443eb9002 0x3d451887c09073 0x3c006800b01a2) (w 0x165c2934a31818a 0x26cc06889dc9afb 0x1c4a4eec0c50a52 0x160c402869b074e)) (q (w 0x3c45a78c550112 0x14fc089811b01a2 0xa4230846309da 0x1fa4062802f0056) (w 0xea4044402b8a36 0xc5c18c820b084e 0x14a44ee80d10fea 0xfac062802b080a))) (q (q (w 0x2772015c7e909ee 0x8e410187bb081e 0xac3f28d890fb2 0x2004062802909ee) (w 0x3c01683eb0fd2 0x2baa015c00d0016 0x31c17a87d51a6e 0x258c0e781d71b3a)) (q (w 0x1eec15e85c71416 0x1f6411c8203047a 0xa401683f51b12 0x2c3f48801018a) (w 0x44e1f5800f001a 0x3141d483a70111 0x314518831695d7 0x1182518c7e91002))))) (q (q (q (q (w 0x28c457584ed084a 0xac40481130f86 0xa4007800d0016 0x2772015c3eb005e) (w 0x109c3f687bb09ee 0x13b42308405084a 0x2c3f4802f0052 0x28c61f5800f001a)) (q (w 0xf1269bcd390189 0x30143ec823d057a 0x2004014802d0706 0x3c1b783eb0f96) (w 0xb63f0800d0016 0x31c0ff88390fa9 0xc545c582f90fb2 0x1f0c518802d062e))) (q (q (w 0x1fa440080c50226 0x2c007836f05be 0xae01587e1001a 0xb23ecc4d708c1) (w 0x344213831715d6 0x10144db85290fea 0x2c015801d018a 0x1fa427b800f001a)) (q (w 0x19bc30287f4805b 0x118426b8bd10cca 0x20223f0c02f0052 0x101401689b71a7a) (w 0x7469787b30fc2 0x3400583eb0056 0x7844d9402d801e 0x10a469b87bb062a)))) (q (q (q (w 0x340058405084a 0x2c423f0c0c5001e 0x1f043328cc1098a 0x135c29d8bd109e6) (w 0x1943f0846108c6 0x74164802f0052 0x1f86007800d0016 0x1c4c31e83ab04bd)) (q (w 0x3404384c50986 0x1f1427980c500c6 0x2f4432186450cca 0x19423084d70d8a) (w 0x74164802f0052 0xa6007800d0016 0x1fd418b84271a6d 0x101429489dd01a2))) (q (q (w 0x1f843f684f70052 0x1fa4062802d100a 0xfac0158d2f0f66 0xa6007800d0016) (w 0xa601481130fc9 0xb8c015c2e11269 0x1792016c7c9003e 0x1bea017c3e90b96)) (q (w 0x1b744b140638cf2 0x35f2089c1d5154e 0x3ec18e43eb89fe 0xfbc0168a208fc3) (w 0x1f3c00f849b0fcb 0xbec13d837b1073 0x754562897b05fa 0x312c0168d9a93bb)))))))) (q (q (q (q (q (q (q (w 0x36244ee849b07de 0x200469d87e912f6 0x2c3d981d50b8e 0x8724eec00f001a) (w 0x14e2518c2c503a6 0x13fc2fe4b11886a 0xde40eb82fc8bfb 0x12c0d3810e9897)) (q (w 0xb43968d2f9442 0x145c1fb83f507de 0x31c3e7801f0dbe 0x1cbc02589c0805b) (w 0x34de1fb83f51276 0x178269cc7cf003e 0x171c0e78d391b3a 0x31c625802d1826))) (q (q (w 0x1f043f488010426 0x31401489dd0686 0xbec005800f001a 0x1fa40638c4b005a) (w 0x277410983430f82 0x314007800d0016 0x2d2a4eec0291002 0x73c69b85171b3a)) (q (w 0x7c01682fb1826 0xb640080c70f9e 0xdec28b83f70fc9 0x7c17d82fd0dbe) (w 0x84c1a447e58f9e 0x312c01680290206 0x26ba016c0c71002 0x64c07f4d378c22)))) (q (q (q (w 0x3401687f09a73 0x1c32016c00b001e 0x160c2954d3d8e2a 0x1fb4389840501a2) (w 0x29b434e860d063a 0x336c10e87c503c2 0xeac4ee87f50592 0x1f2c4008a1b0f5e)) (q (w 0x1f541a187b303aa 0x340628029005a 0x2622536c00b001e 0x29b43fe8d7d8e2a) (w 0x1ebc4ee87f50756 0x1ecc0ea87cb1436 0xa401687d50686 0x2c007800d018a))) (q (q (w 0xb2432a87fc94db 0x247c31c81e1043a 0x65c2af80890d3e 0x3141b1836504b6) (w 0x784518491f83aa 0x2d3c0648839063a 0x1b743f48d3b0bca 0x247c1b682fd05ee)) (q (w 0x286c3d789dd0fea 0xd0c3d981d51002 0xb43ea87cb14da 0x3400580c50052) (w 0x122248fc583001e 0x34ec32186390996 0xdb433282f70dba 0x247c5bd83650df2))))) (q (q (q (q (w 0x201403080650b06 0x200450d87af14da 0xd0c3d981d50f96 0x314014802d0faa) (w 0x247e005800f001a 0x155c257815d1721 0x18e423484890a9e 0x1be41ca83930cca)) (q (w 0x1f3c3e480650dfa 0xbf405187a91436 0x1b7469d86430dbe 0x1ecc40081d505ee) (w 0x1f2c53688050686 0x314014802d0faa 0x1624007800d0016 0x1ea4536880506da))) (q (q (w 0x1ea6005800f001a 0x1a2c5a7c6550c71 0x78410e82c90ffa 0x2140788489063a) (w 0x1943d48365029a 0x1ebc4ee87f500c2 0x7543e588011436 0xb43ea83430f66)) (q (w 0x3c00680c50052 0xfdc49b40618016 0xbdc17d87e906f6 0x1b742e685cb17aa) (w 0x1f2400f85e30bd2 0x2e3a032c1d50f9e 0xbf415f80c90b1e 0xdb40d08a31043a)))) (q (q (q (w 0xc741b2819f03c2 0x7c0bb80f1028e 0x286c3d787cf0f92 0x1fb4536880503aa) (w 0x1ecc6c487c3188a 0x200401487cb0686 0x1f54007800b001a 0x27743fa80c5005a)) (q (w 0x1ea63508d4c803f 0x1ea4044801f0fe1 0x184032864316ba 0x1ebc4ee87f5123e) (w 0x7543e588011436 0xb43ea83430f66 0x3c00680c50052 0x2d3c30e401f8016))) (q (q (w 0x183430384270992 0x7c1868aeb0d3e 0x286c3d789dd0fea 0xd0c3d981d50f96) (w 0x314014802d0faa 0x7e005800f001a 0x2fe406488390dc1 0x19343f885e50fca)) (q (w 0x7c3fc85c91a76 0x1f541a187b303aa 0x2c4008029005a 0x2e062800f001a) (w 0xbea006c0c70225 0x1eba007c1cf05c2 0xb7416f87d115ee 0x7e005803f007a)))))) (q (q (q (q (q (w 0x178c390827b0e6d 0xbf436e82e31ac6 0x75400783ef05f6 0x24ba014c4f70a2e) (w 0x1860e9802d8396 0x1960f48c370be9 0x244c10e82751275 0x202c016408997c6)) (q (w 0x12f4293402d92c2 0x19404440c58a52 0xb62e38061005a 0x25bc20a847507b9) (w 0xc3615185a08113 0x16861fb83ef1259 0x1bfa3e4c58f0b79 0x1eea3e7c59f072a))) (q (q (w 0x1f56332866f1052 0x33ea3f2c69d0c19 0xc9456647e9896a 0x1f5600587d48fdb) (w 0x52a3fac6650c19 0xcfc53e47f982ce 0x20066918a8c8ffb 0x22c3e685a105f9)) (q (w 0x184c4304805900e 0xa42d0884512c2 0x20141b686f30c86 0x20e627b8c3c900b) (w 0x145c1718d7505f5 0x1184402833509ee 0x20e428b885107ce 0x26c04a808b0f9a)))) (q (q (q (w 0x15e427b8335100e 0x12a402c4050aee 0x312c0878c510e5e 0x20e606381ad001e) (w 0x247e403808b0f9a 0x2124496c4f7156d 0x210429d834310b2 0x84c21c8855123e)) (q (w 0x21824eec31f0b8e 0xb7427b86131726 0x24fe005893e94db 0xa3a493c00b124d) (w 0x2c036428f8016 0x2506005894080db 0x195a4ccc00b1331 0x2c59146578016))) (q (q (w 0x20a6005882894fb 0x2dba020c00b0081 0x2c01f4aeb8016 0x2060058080807f) (w 0x1f201ec00b0079 0x2c5ba407d8016 0x20f6005883c9647 0x2e0203fc00b00fd)) (q (w 0x2c5bb4b4f8016 0x2dd60058c1096df 0x33ca5bbc00b187d 0x2c0b94b7b8016) (w 0xf0c34e86048017 0x5ce20289dd10c2 0x215438984f71a29 0x212416e83050706))))) (q (q (q (q (w 0x181c4d7885903c2 0xc7c1e1869d134a 0x190c31d83c293bb 0x71c0e0866512c2) (w 0x26cc0f082370be6 0x5cc4ee88610b8e 0x21220b9c099012a 0x14ec1a1885914da)) (q (w 0x84c21c891f1082 0xf4465549dd863e 0x2e06163893c94db 0xd6c2b187090c75) (w 0x1bcc432838106ba 0x17402d86430c8a 0x13942bb87c886b7 0xb74190830497f3))) (q (q (w 0x30fe16e8b929823 0x1c82655c5db1a19 0x17a2679c3f105ce 0x244a67dc027004a) (w 0x1bec4ca817f0536 0x4400a87d09a2b 0x181a691c8490026 0x35d63088d4d8402)) (q (w 0x153c0c181531721 0xa9c5994b918aae 0x1bf461485bd0306 0x144c1fb83f519d2) (w 0x2fca599c5891662 0x140c6924bf38a0a 0x14ac34186db0a02 0x333a692ccc30a4a)))) (q (q (q (w 0x1cac3df4ccf8532 0x366e12e863e9b13 0x34ce18c8d33062d 0xbea6cec6450c4d) (w 0x21726d5c5e50dba 0x144c2b68dad8ac2 0x149456383e71412 0x1dc03d885509ee)) (q (w 0x1dc03d85b300f2 0x9042c786f50a36 0x119c1ef8400958f 0x26c04a805f08ca) (w 0x19d40e589149b5f 0x140437c85e50cee 0x201c04587cd0db6 0x244c38f8ace9b63))) (q (q (w 0x22c3e686770cea 0x21141f386f9100e 0x36ce30788690c26 0x2a3e3008a8f0639) (w 0x21245478db308bd 0x25406d80d901aa 0x344430858f0136 0xf9c0ea8daa81ab)) (q (w 0x211404d8a8f08be 0x25c08e80b90c26 0x145c42a4a8f812a 0x21526d8c0b91b62) (w 0x10142928db389ee 0x3846d883e708be 0x474547884901c6 0x25c04a80d51082))))))) (q (q (q (q (q (w 0x184c422858f0136 0x344430860f10d2 0xc7c1a08aae81ab 0x25c04a80d101aa) (w 0x21846d78613108a 0x72c52440d5958e 0x106c1f3878f0bca 0x140c280867508be)) (q (w 0x149c37c84050db6 0x211443480d50a56 0x163c6d786130c1e 0x26c04a87cd0872) (w 0x3565638861100e 0x2152547c337154d 0x402553c58f1542 0x2abe09181210162))) (q (q (w 0x80c49d8a311089 0xa9c18e891303c2 0x1f3437e86f90706 0x111424a88070116) (w 0x36c06c81071092 0x57408e88410212 0x167428985170172 0x25c04a84f707ea)) (q (w 0x354428885501a2 0x2a9c56388610b1e 0x36617081c881ab 0x36b2083c1490acd) (w 0x6fa084c5830b0a 0x1d9417081c98496 0x1f3439b8a210e42 0xda22cec8070116)))) (q (q (q (w 0x78411b4aa78292 0xc741148316958f 0x36b60af82f88453 0x21726d8c2750789) (w 0x31c4e34db58ada 0x283619c89c7941a 0x2bfa10cc2190b85 0x2ac61958ab1067e)) (q (w 0x158257fc04b021d 0x19a45794db7890e 0x12d426086be9b73 0x173452985169b77) (w 0x1bea6dec6db0b96 0x37061c98dbf8d0a 0x22c1c983951225 0x13046314dc3900e))) (q (q (w 0x371606382fc98c7 0xdaa6e3cd15078d 0x34408e4dc98386 0x2e061618b809b97) (w 0x3736403808b0f9a 0x48c09080b1019d 0x2c604b809500b6 0x2aa26e7c1870a4d)) (q (w 0x7841018845008a 0x1814101861c9553 0xb7417c4dd18c1a 0x144c13c8bfc9ba7) (w 0x172c1ed802f1416 0x37561fa808b0f9a 0x1e346ea89830839 0x10fc023872d0e5e))))) (q (q (q (q (w 0x26ec27383f5088a 0x16540d289ce9307 0x184c4d249cf8722 0x1bec332866f10c2) (w 0x84c28d898310a2 0x19bc51288609307 0x1bfc29e84050cca 0x163c27b80d50a4a)) (q (w 0x2154436898310b2 0x278c42449838722 0x375e0da85e29bab 0x352c06981f70e3e) (w 0x19bc35c82dd060e 0x1d0c48989791baa 0x6b44e783cb0586 0x21b419589bb1306))) (q (q (w 0xe44403808b0f9a 0x1b4a4c1c2131092 0x26430886d70dc6 0x195436949cf8136) (w 0x10d26ecc09b0132 0x16244ea4ddb87c6 0x1e9c0a4825e9bbb 0x52a6efc07900ba)) (q (w 0x16c6ef801704ba 0x27b42b14de180ee 0x18e431d84871bc2 0x21246ee885d0caa) (w 0x219403b807900f6 0x1acc4e788610cf2 0x260c4348dd50cca 0x2a6a4c1c84913b2)))) (q (q (q (w 0x7ac60849cf8cd2 0x260c422839113db 0x287c42a4de39092 0x26469d86430da6) (w 0x287e4c188450136 0xdb437986431a75 0x21a438b82c9078a 0xc9c1c886f5143e)) (q (w 0x21241208983108a 0x287e6f188610cca 0x18ec3778375145d 0x15842b184871bc2) (w 0x17244ea88650b06 0x1ec6ee885d143e 0x1e437a8077077a 0x199412089831092))) (q (q (w 0x287e2e38abc9307 0x3752517c6511441 0x198c43049839306 0xf8c0f085fb0f4e) (w 0x2af629c831d080a 0x2af26eac0c710a9 0x158c2b0814915ba 0x1ec2c1858910ba)) (w 0x2164359807900ee 0xe2c426886d0706 0x29dc37c89830df6 0xd67))))))))
set_option maxRecDepth 65536 in
private def yy_delta0 : List (Nat × Nat) := [(4,0x332042011004800c004),(5,0x1bc0db05e82b0134090),(6,0x5502480e0052019),(7,3758383124),(8,0xce0570278126090),(9,0xce057028c13c090),(10,0xce06182b813c090),(14,0xf00610288124070),(15,0xff0610288124033),(20,0x5702a813007002900a004000c004),(21,0x30a042019804800c004),(22,0x33813809804201c00a403c01c009004000c004),(23,4899495972),(24,0x610288124007),(29,0x610288124089),(30,0x61028812e092),(31,0x61029c144092),(32,0x638308144092),(35,0x8400a0030009),(36,0x840120030009),(37,0x840120050009),(39,13423149193),(44,0x33204c0160070020004),(48,0x4c02100a404a01c009004000c004),(49,69826169856062),(50,0xce06201c00bc052024),(54,0x6602b0138090),(58,0x32a04e0170078020006),(62,0x61028813e092),(63,0x6102bc144092),(64,0x678308144092),(68,0x29406a03381880b40570290130088043),(88,0x6c02e0132091),(94,0xaa04e01700b004401e00c804000c004),(95,0x5502700b805802200f004000c004),(97,1946361878),(98,47834259382294),(101,0x22805400e006002a012),(103,10470203538),(106,0xd804881fc0f2057),(108,30789077327892),(114,0x22c03600f006002e012),(115,0x22c05600f006002e012),(116,0x22c05601b0078030017),(117,0x22c05601b007802e012),(126,0xb604f026012e092),(127,0xd604f026012e092),(128,0xd605b027812e092),(131,0xdc06d8328176093),(132,0x37019c0ca05702780be057),(137,0x5502480e0052014),(171,34088618950685),(185,0x3fc1d00d906482e4152091),(191,8523096095),(199,50583239802947),(215,10805821596),(216,10805821592),(224,1400997),(228,0x25406a03100e806402e0160098048023),(237,11275640994),(238,11544076450),(239,11544101029),(250,0x24c03601700a004e022),(251,0x24c06601700a004e022),(262,0xb605702a014e0a2),(263,0xe605702a014e0a2),(264,0xe605b02b814e0a2),(268,0xe206d02f00f0070020),(276,0xe905f02dc152096),(288,1810577),(319,0x2a00700288138098048),(327,0x1dc0eb05e82a8138090),(334,0x12a01d00b0056027),(340,16107577515),(357,0x26007001880b8058028),(362,97318457409704),(363,0x7802c415c0ac),(364,0x7802c415c0a8),(365,0x7802c41580a8),(385,0xa801c00ce0570288138098047),(390,0xbe04702100fc04e022009004000c004),(429,0x8003fc1b80db05f82440e206d),(435,0x17c0bc05d82bc15a09a),(442,17047027771),(463,8523309087),(465,0x7f01c00dc06401f),(475,0x7f02fc1740b6),(476,0x7803b41d409d),(481,15705251985),(491,59379332751380),(501,69825095983126),(504,53881774465043),(508,0x288054026012008a042),(510,0x66032018a0c2),(511,13423386818),(512,13691822274),(513,13691846853),(515,32989107314727),(524,0x28c056027012008e042),(525,0x28c066027012008e042),(526,0x28c06602b013808e042),(527,0xdb06783241880c3),(537,0xd6067032018e0c2),(538,0xe6067032018e0c2),(539,0xe606b033818e0c2),(542,0x2a0070028813809804501c0080032014),(596,0x76834419c0c8),(600,0x5a021008803801b00b804800c004),(628,0x1fe0ef073831c13c090),(632,0x6883381980c8),(633,0x78034419c0cc),(634,0x78034419c0c8),(644,0x6400b405602a014c084012),(657,0x9803601700b00500270110070020004),(704,0x7f83b81bc0dd),(716,69825901322319),(718,0x4881a80c404c02100e805c02c0130090038012),(720,0x2a811404a01c009004000c004),(748,0x6d02e01540a4032),(766,6107619398),(786,0x4a80de06301700b0056022),(794,0x1da0eb06e036c15609a),(811,0xf107683ac138090),(817,0xe705f02dc146096),(857,9731825774),(861,0x4e01b00b803c01800b8048020006),(876,0x7503381960c5),(908,0x30a04e0170078020006),(909,15705358435),(910,0xce0570278120078),(911,0x189031804800c004),(912,0x31a042011004800c004),(913,0x1b00d00648318110045),(914,0x322042011004800c004),(915,0x32a042011004800c004),(916,0x32204c0160070020004),(917,0x33204e0170078020006),(920,3252489),(921,12483739699),(922,50583642480713),(923,0x31804c0160070020004),(924,0x32204e0170078020006),(925,0x32a04c0160070020004),(926,0x6600b405602a014c084012),(927,0x10007f83c41760af),(928,0xce05f829c13c090),(929,0x31804e0170078020006),(930,0x6240b405602a014c084012),(931,3186967),(932,8523489359),(934,3219733),(935,0x31a05400e006002a012),(937,3186983),(939,3252503),(941,3350807),(942,3186971),(943,3219739),(946,3186987),(948,0x48819c09c04201b809c032017),(950,3219755),(951,3219787),(953,0xd405a01700b005602200f0070036012),(958,3285297),(961,0x610288124005),(963,3219781),(964,3252549),(966,3187015),(968,3252551),(970,3187019),(971,3219805),(977,3219821),(978,0x610288124011),(979,0x610288124091),(980,0xec075839c1760af),(982,0x8003fc1dc05f),(983,0xc205d028812403a),(985,0xc20540288124028),(989,0xe60610288124066),(990,0x7003781a80cc04e0170078020006),(992,0xc20510260124018),(993,0xc80610288124048),(994,0xea061028812406a),(995,0xfe061028812407e),(996,69825163092048),(997,0x610288124078),(999,69826371051551),(1000,0xc205b0288124036),(1002,0x1840a204901fc0e206f),(1004,0x1d00c90630310110051),(1006,32989107249187),(1008,0xd705f02dc14c09f),(1010,0xff075839c18c0a6),(1012,0x6200be05101f80b8020006),(1014,66524480462884),(1016,0x610288124054),(1018,0x73831814c06f),(1020,0xbd05d0278136092),(1022,66524614721561),(1024,0x2e015c0aa045012804000c004),(1026,0x10006e02440f205d02b815408e014),(1028,0xd60610288124056),(1029,59380540481577),(1031,0x10803381780ae05202400dc060029),(1033,56628808704041),(1035,32988570394649),(1037,0x7703ac1940ad),(1039,0xeb06d83181880c3),(1041,0x7101e00ec06e029),(1043,4027015209),(1044,0xee0738308144092),(1046,0xcd05d0278136092),(1048,0x5b02a0130039),(1050,0xdf06b02d812e092),(1052,0x2a812007002800c804000c004),(1054,0x1fc0df06b0308144092),(1070,0xda06702b813c05a),(1081,0x1fc0e605b02a00fc046),(1159,0xd806b831816e099),(1160,0xee07603ac18a0c3),(1161,0x31004e0170078020006),(1162,0x4e02100b804401e009004000c004),(1163,0x67027010806e02700f0048020004),(1164,0x1fe0ee06f036c1760ab),(1165,0xdb06783181880c3),(1166,0xe706f03601ae0c9),(1167,0x12205502400e0050019),(1168,69826370822199),(1169,0xff06e036c19e0ca),(1170,0xff07583701b60cf),(1171,0x7683ac138090),(1172,0x2a204e0170078020006),(1173,0x31003601700a004e022),(1174,53881908928567),(1175,0x4c02100b004401c009004000c004),(1176,0xaa04c02100b0044015009004000c004),(1177,0xec075836c1860aa),(1178,0x30a042011004800c004),(1179,0xaa04c02100b004401c00a804000c004),(1180,62129588461606),(1181,0x31204c0160070020004),(1182,0x4e02600b805801e00e004000c004),(1183,0xed07582f4176090),(1184,0x6e836c158090),(1185,0x3601ae0b805b8280132088),(1186,0xce03e01c00dc064029),(1187,0xae03e01c00dc064019),(1188,0xde06e036c176093),(1189,0xff077035c17609f),(1190,0x6702b8138084037013805c020004),(1191,0x7f83c41dc0de),(1192,0x7f83c41bc0cf),(1193,60480320782378),(1194,0xef06382fc13c090),(1195,0xf1075839c1940aa),(1196,62129789820970),(1197,0xee07583281760a3),(1198,0x1de0c705f82ec16e090),(1199,0x12a01d00c4056022),(1200,7248601124),(1201,53881774612516),(1202,6107586565),(1203,0xff07883a01ce091),(1204,6107602949),(1205,0xe8073835c1920a6),(1206,0x67031017c09e046),(1207,0x67031015c0a404f),(1208,5),(1209,3758505989),(1210,3959881733),(1211,0x1fe0f1073832418c0a6),(1212,3252519),(1213,6912770084),(1214,843781),(1215,0x6e033818809e049),(1216,0xff06d835c18c096),(1217,12215001215),(1218,0xdb06b831813e096),(1219,8523571262),(1220,0x10007f83c41ce0be),(1221,0xeb06d835c19e09a),(1222,47834460618777),(1223,5839167493),(1224,69824827506767),(1225,0x37817c0b405502700f807803b01c0070020006),(1226,8523472958),(1227,0xfe06f82fc16c0ae),(1228,0x7883b4138090),(1229,204805),(1230,8523472928),(1231,0x6381b80ce062),(1232,0x5e02e012408e045),(1233,12214804485),(1234,0xee074039c1ae0c9),(1235,0x10007f839c1bc0cf),(1236,0x10007f839c1ae0cf),(1237,8523538494),(1238,0xff05e02ec16e09a),(1239,0xee074039c16e0a9),(1240,69826572509222),(1241,6912786470),(1242,7382818886),(1243,69826572509254),(1244,1884165),(1245,69826572312638),(1246,69825901346895),(1247,0xdb05f02ec154093),(1248,30788003463176),(1249,62128111820808),(1250,30790016860180),(1251,0x5502200f0070019),(1252,62128715800608),(1253,12818833495),(1254,0xe206f02f00f8070020),(1255,0x7f03881b00d6029),(1256,0x6e03381880ae049),(1257,0x6e035819c0ae049),(1258,8523595831),(1259,4026990597),(1260,8523538487),(1261,712709),(1262,0x3a41b20c905c82a4122055),(1263,14361993221),(1264,0x7703a01ce027),(1265,8523726903),(1266,0x6f01f00e005e020),(1267,69824827318327),(1268,0x77039c14c047),(1269,50583642497056),(1270,56629010030633),(1271,0xe705c02dc152096),(1272,16040058974),(1273,0xf1077039c1920a6),(1274,0xe706b8324132096),(1275,6107619350),(1276,50583239729188),(1277,0xee074039c19e0c9),(1278,0xde06b8344192096),(1279,0x3781b60d7065031817409e),(1280,0x4001e20e807383401600af),(1281,14832672962),(1282,0xf1074039c15e0a3),(1283,0x3a01ce0b805b82c0152088),(1284,1663173),(1285,59380205264969),(1286,0x7902a8110078019),(1287,0x10007402440da06b),(1288,0x6702f015c0a4049),(1289,66524614680598),(1290,0x30a042019808800c004),(1291,50583239802905),(1292,50583374045209),(1293,8120655908),(1294,0x1fe0ef04881b40d6046),(1295,60480052191273),(1296,0x30804c0160070020004),(1297,30788003479560),(1298,0xee073832418c0a9),(1299,3959873568),(1300,32439351353369),(1301,30790016958495),(1302,30788003479572),(1303,0x6100e206d0260070020004),(1304,30789345812518),(1305,62129588314185),(1306,69826169856055),(1307,0xa501b80d606202d013808402a),(1308,34088619008022),(1309,0x3b01c00dc064026),(1310,62129789829193),(1311,0xae03801b80c804c019),(1312,30789345779744),(1313,34088618967085),(1314,34088618926117),(1315,50583374045257),(1316,0x312042011004800c004),(1317,0x24e042011004800c004),(1318,0x5b829812c03f),(1319,7584178244),(1320,53881573171255),(1321,0x4881540980420160088032015),(1322,0xe00620290128080032014),(1323,7181344845),(1324,0x55029813005802200e004000c004),(1325,0x5d02a814c09802c011004000c004),(1326,0xba055026011005802200a004000c004),(1327,69825297080375),(1328,0x3b01c00dc064016),(1329,0xae03b01c00dc064019),(1330,0x6e036c19405f),(1331,0x6140ae053011004800c004),(1332,47833655304200),(1333,59380205199433),(1334,51682885541955),(1335,69826169856038),(1336,62129655324720),(1337,0xe206e03600a404e025),(1338,0x3e01d80e006e016),(1339,8523726935),(1340,69826572542039),(1341,0x7f035819c0c4046),(1342,0x1dc0eb05f02ec154090),(1343,0x7f01e00ec070019),(1344,8523571259),(1345,0x3a81bc0db067033018409a),(1346,7248633897),(1347,0xee073831816e0a3),(1348,53881908928562),(1349,51682415468569),(1350,50583374045204),(1351,66523809259540),(1352,69826572542046),(1353,0x77819c0c4046),(1354,50583642497104),(1355,50583374045252),(1356,50583239802953),(1357,62129789829161),(1358,0x7f83c41d6091),(1359,0x5e02b814806e019),(1360,51682885672982),(1361,7248633924),(1362,6308986905),(1363,0xdb05e02ec154093),(1364,0x7382dc14e0910388124070019),(1365,6912770089),(1366,32989107265556),(1367,0x6c03581700b60500278132088),(1368,0xd806b82440f2039),(1369,62128715956297),(1370,0x6702f015c0aa049),(1371,6577340471),(1372,34088820293658),(1373,60480052191267),(1375,0x5501c00c8048019),(1376,15905603652),(1377,0x7703ac19406d),(1378,7248601129),(1379,0x1d00b00548290110027),(1380,0x77831c0ce062),(1381,0x10107883ac1d20ca),(1382,32989107380260),(1383,6577225769),(1384,62129588461638),(1385,69826572509278),(1386,0x7f03c01d80eb07303381940ae),(1387,60480052158502),(1388,62129655382057),(1389,62128984006692),(1391,0x98012407003201700a004001d),(1392,32439351566374),(1393,0x3a81bc0db0670330176093),(1394,69826169856094),(1395,69825095966745),(1396,62128581582873),(1397,0xd806b8308144092),(1398,0x19c0ae04e02100f8070037019004000c004),(1399,7584178212),(1400,60480052453449),(1401,8523726907),(1402,0xee074039c1520a3),(1403,0xff05d82dc14c096),(1404,0x7f83c41ce0de),(1405,0xd705c82dc150097),(1406,4161208349),(1407,0x4200900380140080032014),(1408,0x7f83781ba0be),(1409,0xbe05e02ec12e093),(1410,13758865594),(1411,46734613487686),(1412,62128111820870),(1413,0x3a81bc0db067033012e093),(1414,50583239729172),(1415,0x7603ac15406f),(1416,0x3981bc0d70670320184096),(1417,0x5e02b81480a204f),(1418,6577340435),(1419,0x71035819c0ae049),(1420,69824827285535),(1421,0x6702f015c092016),(1422,0x7f01e00ec06e01a),(1423,0xe705f02e016e0a9),(1424,0x5100d80540260120048004),(1425,0x1e20ee0758328138090),(1426,7382818854),(1427,0x6d015c0a8053),(1428,0xeb06783181880c3),(1429,0xff077036c1ae0be),(1430,14966317166),(1431,0xeb05f02f01760a3),(1432,8523726939),(1433,0x3f81c00b805b02a8148020006),(1434,69826169856091),(1435,0xff075839c1bc0be),(1436,0xbe05e02ec14e0a3),(1437,0x3241700a9050026412c094),(1438,1269909),(1439,0x7501c40da054),(1440,0x5f02ec15403d),(1441,0xeb05f02f01760af),(1442,0x3801b80c806202f),(1443,0xd704b01fc0dc047),(1444,0x212042011004800c004),(1445,7248437316),(1446,69825095983174),(1447,0x1dc0eb05f02ec146090),(1448,8523276319),(1449,0x6f01c00dc06402f),(1450,0x5b80e006f033018c09c02e),(1451,0xeb05f02f01760ad),(1452,0xdf05f02f017609f),(1453,0x3601920b80548280132094),(1454,0xec075839c1b60cf),(1455,0xee073835c19e0a6),(1456,4161241113),(1457,0x5d02d80fe05e),(1458,0xdf05d0270136092),(1459,0xe206c035819c0c404a),(1460,0x1e00ea05b01fc0bc03b),(1461,8523595835),(1462,0x78037c1a20c8),(1463,0x3c41dc0eb05d828c138090),(1464,0xf1077039c1920c6),(1465,0x1dc0eb06f833c1740a2),(1466,0x19c0ae053828813c090),(1467,0x73835c18e0b7057029c13c090),(1468,0xee073831815e0a3),(1469,0x19c0ae04f025c124090),(1470,0x5e02b811806e019),(1471,0xaa052019006802c013),(1472,0x71027013006201e00e004000c004),(1473,0x1fe0df06b830c15c090),(1474,0x1dc0ec075832815e0ad),(1475,0x3e01d80e006e026),(1476,0x7f03681ac05f),(1477,483369),(1478,0x5b02a00f2039),(1479,0x1fc0bc05501700b004001e00e004000c004),(1480,0x1780b6052027012807e03a0170048020006),(1481,6912884786),(1482,0x296042011004800c004),(1483,15435849812),(1484,0x7301500a4032),(1485,50583239802957),(1486,5704925261),(1487,0x33012c0900470210088024004),(1488,0x37815809c03e01c00dc06401e00c0048020006),(1489,0x2f01700b6057029012008403a00e004800c004),(1490,58830784667689),(1491,6577340475),(1492,0x7f83bc0c6054),(1493,50033483989069),(1494,0xff07782e80c603a),(1495,770065),(1496,0xfe05b01f807e03b),(1497,13422698503),(1498,0x5402600b003801800a8048020004),(1499,0x16c09804201d80b004401c00d804000c004),(1500,0x5e02e006402e015),(1501,7181320242),(1502,0xfe04e02600fc07602c00e004000c004),(1503,0x1fc0de06b02700b004801e00e004000c004),(1504,0x30805400e006002a012),(1505,58830784970802),(1506,0x7f01d80e006e016),(1507,62126568210473),(1508,0x3e01d80dc052026),(1509,50033483989012),(1510,50033483989017),(1511,0xf007503200d4051),(1512,62129789599785),(1513,2679109),(1514,30789681389609),(1515,0xd705f02e016e099),(1516,0x7101f00f0070029),(1517,51682751389769),(1518,51683154042953),(1519,0x28a04e0170078020006),(1520,32439351525396),(1521,0xce04e02100a404e01e009004000c004),(1522,53882177216562),(1523,58829979541554),(1524,0xde06c035c16e099),(1525,0xe6033013809802e0160078038004),(1526,0x3801b40d404c0160070020004),(1527,0x5602700d805c01e00b8048020006),(1528,0x1fc0de06702700b005201e00e004000c004),(1529,0x31a05b029808800c004),(1530,6107603017),(1531,0x30a055029808800c004),(1532,0x7f038815c0aa04d),(1533,0x5502980e0064024),(1534,0x31205d02a80b0020004),(1535,50582702825504),(1536,0x75037c1960c5),(1537,7248314409),(1538,66524480495657),(1539,0x31205400e006002a012),(1540,11274977339),(1541,0x6e035818809a02a),(1542,7584202829),(1543,0x4d0248110052019),(1544,4161200166),(1545,46733002686493),(1546,46733204062237),(1547,6308929565),(1548,34088887451679),(1549,3959881759),(1550,0xee07603ac15a0a3),(1551,50583239729177),(1552,0x7503580c6056),(1553,59379332751396),(1554,0xd604881780aa016),(1555,0xc6819c0900380148090046018),(1556,8523579471),(1557,6174711827),(1558,0xaa04e01700b004401e00e004000c004),(1559,0xaa04e01700b003c01c00a004000c004),(1560,0x9b01f00f0076032),(1561,0x5c02a80b004401c00a004000c004),(1562,45084607799346),(1563,0x6f01c00bc052024),(1564,15704457315),(1565,3758432273),(1566,46734747705364),(1567,6912884791),(1568,13355565159),(1569,0xfe06b01f80aa053),(1570,0xe706b832416e099),(1571,11274756136),(1572,4161232921),(1573,3758465044),(1574,0xba05702b01560a7),(1575,0x312055029808800c004),(1576,0xc4815405802200c804000c004),(1577,8523309081),(1578,69824827531286),(1579,0xee073835c1920a6),(1580,0x29604e0170078020006),(1581,0x2e015409c02e016008803c01c009004000c004),(1582,0xf1077039c1ae0c9),(1583,46734143701000),(1584,0x312055029809400c004),(1585,61028734484559),(1586,51682885197843),(1587,51682348703776),(1588,0xe603f81e00de06b),(1589,51682885148691),(1590,0x4580bc05702300d803c018),(1591,0x3381840ae04f0248120078),(1592,0x22805400e006c030015),(1593,0x67030815c0a804f0248120028),(1594,0x19c0ae0540278120028),(1595,0x2ba04c0160070020004),(1596,0x31205a00f0070036012),(1597,0x6200be05701f80b8020006),(1598,0xf007301fc0de054),(1599,0x6883381960c8),(1600,0x6200fe04e01f80ec020006),(1601,753681),(1602,0xfe06f03580b005201e00e004000c004),(1603,0x6f028013c092044),(1604,3758432263),(1605,0xee073831816e0af),(1606,6308864032),(1607,0x6e036c19409f),(1608,0x5e02d814807601d),(1609,62128715800605),(1610,62128715956301),(1611,5839167517),(1612,0x74833018e0c5),(1613,62126568202281),(1614,0x2020ee07583781b60ca),(1615,0x7f02d015407c03c01d80e0020006),(1616,0x310056027012008e042),(1617,0xac0550298138090047021008800c004),(1618,51682885673030),(1619,0x1b00b804f026412c088),(1620,0x38814405c02c00f007000c004),(1621,59930027982904),(1622,6308470805),(1623,51682885574723),(1624,0x6340d6063011004800c004),(1625,62129789575237),(1626,0x2600b005001c00c0040012004),(1627,0x2120710368070020004),(1628,13624737989),(1629,60480052076579),(1630,0x15409c02e01600a404a01e00c804000c004),(1631,34088618950681),(1632,34088082022425),(1633,0x6e03381780ae046),(1634,0x7101f00ec070029),(1635,0x1e00ee073832018c0a8),(1636,62128111853609),(1637,69826572542014),(1638,5839142919),(1639,69826572066863),(1640,69826572148783),(1641,7584202769),(1642,0x7f02f815409e049),(1643,0x31206302a805400c004),(1644,0xea07301fc0e205e),(1645,7584178217),(1646,0x312052019004800c004),(1647,47834460659737),(1648,46733271121945),(1649,0x7101f00f007002f),(1650,0x6340aa042011005400c004),(1651,0x9501a807c03c01d80c805c025),(1652,0x5e02e016c0aa01a),(1653,69826371084367),(1654,13422329873),(1655,0x6240ae053011004800c004),(1656,0xf107583a01ce0a6),(1657,0xc681880aa04201b80cc00c004),(1658,32989107093523),(1659,32989107134483),(1660,0x3801b80c805e016),(1661,884741),(1662,0x6200be04701f80b8020006),(1663,0xb604d826012e092),(1664,0xff073835c19e0be),(1665,0x6240ba04c01e80c4020004),(1666,0x5f026011c07e02e0160070020004),(1667,671779),(1668,0x288054025812008a042),(1669,0xff05e02ec16e0aa),(1670,54429852565540),(1671,59377654890532),(1672,0xc281380700370190058020006),(1673,0x5f02ec15a09a),(1674,0x6200fe03e0188084020006),(1675,6107602969),(1676,0xce05702380b804401e009004000c004),(1677,7248633901),(1678,14966595740),(1679,0x5e02b815406e019),(1680,0x5502280b004401c009004000c004),(1681,0xce05b02b813c036),(1682,0xfe06702f015c08c02900c804000c004),(1683,0x10007f83ac1ce0be),(1684,0x63026010805801c009004000c004),(1685,0x5f02dc12c027),(1686,0x7101c00a404c024),(1687,0x61021004c02400e005802800c8050020004),(1688,0x185031804800c004),(1689,0x1cc0b805b82a0144096),(1690,0x8003b01b803d),(1691,0xf1077039c16e0a9),(1692,0xd604d826012e092),(1693,7248560169),(1694,0x7f83c41dc0be),(1695,50582903824409),(1696,0xf1075839c1ae0c9),(1697,0xba05502280e0064024),(1698,0x6302a814804a014),(1699,0x5502900c804a014),(1700,0xc28154064025011005000c004),(1701,0x7f01c00dc064026),(1702,0xee074039c15e0a9),(1703,0x7f01c00dc06402f),(1704,3758506029),(1705,0xff07703781760b7),(1706,0xff05e02ec15e0aa),(1707,0xe206c01c00dc06402f),(1708,8523726927),(1709,8523751503),(1710,0x7103701700a003f),(1711,0xff07883a41bc0be),(1712,0xde06b8324132096),(1713,47834460561437),(1714,0x5702a80f807001d),(1715,47834460725325),(1716,0x7802fc1620ac),(1717,0x7902a80f0064019),(1718,0x3bc1d60de06d82f817609f),(1719,0x5e02b814806e01f),(1720,0xff075836c19e0be),(1721,0x29405a0270130096045),(1722,0xf1077039c15e0a9),(1723,51132458672198),(1724,0x3a817c0bc05d82b014e0a2),(1725,0x23403a00f0070036015),(1726,0x7f83c41ce0be),(1727,0xc281fc0de06b0170078020006),(1728,0x3b81ce0c605b02b81500a2),(1729,0x55029813805c02200f004000c004),(1730,0xec075837c19e0ca),(1731,0x1d80eb06e036c19e0ca),(1732,0x2de04e0170078020006),(1733,5838921759),(1734,0xff07582ec15e09a),(1735,0x1dc0e8073831815e0a9),(1736,0x6e03381880be04f),(1737,32989107339299),(1738,0xeb05f02ec15e09a),(1739,0x1980ae04f02380b8050027011004800c004),(1740,47834460635158),(1741,0xec07583281760a3),(1742,0x7103701ac0c404a),(1743,0xf107603ac1b60cf),(1744,0x7f83c41bc0be),(1745,0xfe04e02600fc05c02c00e004000c004),(1746,0x10007f83b81760b7),(1747,0x38814406202c00f007000c004),(1748,0x614210067024811005002200c004800c004),(1749,37387153735700),(1750,0x5d01c00c803a014),(1751,0x740360192091),(1752,0x6d01f00f007002d),(1753,9731498067),(1754,0x1b40ce05702780ba055),(1755,0xeb06f03701b60c3),(1756,69826572542011),(1757,62129655504975),(1758,0x2440c60550260110058019),(1759,69825901084719),(1760,8523669551),(1761,0x18804881fc09c03f),(1762,0x5501e00e0048019),(1763,0xc401fc07c03c01c00c4020006),(1764,0xbe05d829c14609a),(1765,0x1b00a004c8250110017),(1766,0x2440e204e02600c403c01c),(1767,0x5e02b814807e01f),(1768,0x1e00ee073832018c0b7),(1769,32989107380244),(1770,9730990101),(1771,59380204888099),(1772,0xf107703ac1d0091),(1773,0xe6067032c1900c7),(1774,8523571255),(1775,0x1b60c20558288136091),(1776,0x1d60db06102ac136091)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready0 : fits4 (runProg 6 (evenMask 217) (yy_s2108728,get4 yy_s2108728 0) yy_prog0).1 yy_delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank0 : Store4 := carry4 6 yy_s2108728 yy_delta0
set_option maxRecDepth 65536 in
private def yy_prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14f255ecdd90785 0x1acc3328abd0c1e 0x2b7643680d50a36 0x1d5c63684051ba1) (w 0x170c08181a50e86 0x22c21c84e70a82 0x21a428d82ff100e 0x24ec39780489ba3)) (q (w 0xcf41648a310442 0x183430981e1108a 0x2fe429284050c0a 0x1f3442a84f7182e) (w 0x163c35986650116 0x40c29f4bf990a2 0x19d433b8dd117f2 0x163c06a8add10d2))) (q (q (w 0x260c35986650a36 0xe5465e4add90da 0xb246608a31043a 0x211433a8677067e) (w 0x21a442a884103c2 0x317429d860d0c26 0x22c3e68429134a 0x2fe63598665100e)) (q (w 0x340a65ec15f1275 0x244c1e583c71aee 0x18342ca86f7080a 0x139c55485c30b8a) (w 0x22c3e686750cee 0x260c3598665100e 0x22c5f74aa9835a 0xe5437e4bef900e)))) (q (q (q (w 0x319a6bbc5951a07 0xe4c4f24c678b26 0x27c6bb8c6717de 0x2114022810f021a) (w 0x2aa44348abd0c22 0x199417f81ad067e 0x2fe442889830d66 0x27964368add10b2)) (q (w 0xcf45f7c1d5186d 0x21a455e8611108a 0x21b435986650cee 0x1c842ca8742957b) (w 0xbc2e686fd132a 0x21140ea80c10bca 0x1f3405c811b0686 0x201c04b80950116))) (q (q (w 0x30ba017c3f51306 0x26544b1859504f2 0x145c2bc86db0dfa 0x1f3401783d70a32) (w 0xbe1fa88070116 0x7545c783c10439 0xd0c0f088451462 0x305c18b831d063e)) (q (w 0xbc1c186f7072a 0x210407a8855157a 0x1f345fc885113ca 0x260c35988070116) (w 0x279656e885910da 0x1e9c6ef80f9016d 0x18ec31c825d090e 0x21942b680b910ba))))) (q (q (q (q (w 0x172432185d90a2e 0x258c61186db0dba 0x1e403b807b07ea 0x78469688448f4f) (w 0x3174306861310d2 0x1e9c4288429134a 0x28c40e580be8f4f 0x21a40f088450cea)) (q (w 0x269462e860d0c26 0x201c04587cd0852 0x321a55ec6b30cca 0x29c45aa4b8f89ba) (w 0x288413c82711416 0x2e3c39587190f7e 0x2af442883f517b6 0x22c3e68c170f4e))) (q (q (w 0x260c33285eb100e 0x21341ca86b30dee 0x279455888550716 0x1e9e56e885910da) (w 0x2aa455ec2730595 0x21441e583c7008a 0x34421481ad021a 0x2fa429985311082)) (q (w 0x160c2ca80750efe 0x22c3d386fd132a 0x27945588983100e 0x1e9e56e885910da) (w 0x37643088bef1089 0x19dc340886910ca 0x21644f28ab10f4e 0x21b4359866515ba)))) (q (q (q (w 0x126c1bd8bec8f4f 0x34ec4bd82fd13cb 0xd0c625884503aa 0x1f3408e81210172) (w 0x171c04b80950116 0x305c5ed893a9553 0xbc13c86f71b86 0x214442a89631416)) (q (w 0x171c04587cd0a76 0x218435986850d06 0xbe4c180f50f4e 0x3d40178ab11551) (w 0x19e4337886d1306 0xbe35987a710c2 0x2aa624e84970b89 0x2ac613a827b0799))) (q (q (w 0x1ec456ecd770e31 0x22c5548ab10ca6 0x1a143418679100e 0x6b419f86b30cde) (w 0x1e9c430802f1082 0x32b421e4ab190da 0x35dc49481ad0b86 0x1a0c33788070116)) (q (w 0x210419f86b30d0a 0x21b455885e1005e 0x10f63d388610b8e 0x1f3421e8add1441) (w 0x1a1434188070116 0x2ac44b08a410d66 0xbc420833f035a 0x10f643687a710c2)))))) (q (q (q (q (q (w 0x2884165815b14a9 0x1c641e583c70efe 0x10f42ca86f700ea 0x19bc403808b0f9a) (w 0x290435986850d06 0xcfc0d68ab112c2 0x1e9c430802f1082 0x12645ff443d90da)) (q (w 0x6b455885e1087a 0x21842e3802f1082 0x13dc5ce402f8f4e 0xcf4518443d90aa) (w 0x103c4288615108a 0x1d5c5108c6d0be2 0x6b40d287430e32 0x201c04587cd0356))) (q (q (w 0x1e841818c6c9253 0x22c3a1872b0eae 0xe544d54303900e 0x24a42e1830314ab) (w 0x19e44328dd9087a 0x1a1433788690cca 0x260c17f86b30d06 0x163c43687a710c2)) (q (w 0x1c62181c02f10b2 0x10e413f879d14aa 0x170c18181030a82 0x163c06a843d1252) (w 0x201c045802f10b2 0x1a14341898305fe 0x219433788691bb2 0x218435986650cf2)))) (q (q (q (w 0x34ca017c86d0f4e 0x2d2c28940d581fe 0x10f62e385e08607 0x21622a0c69313e5) (w 0x160c202842916fa 0x219434e87130c1a 0x21c42a0886915de 0x74c0fb46b3805e)) (q (w 0x16443a180bd12f2 0x1f3427b8aa1018a 0x1e9e0da88070116 0x219410a86450d81) (w 0x184c332869d108a 0x216421486090c1a 0xe0c42a86b30f4e 0x21a42f58cf9060e))) (q (q (w 0xbc43881e10a82 0x17841f384668d67 0x14a442c47a78786 0x293a494c4050852) (w 0x1a7443283c30e46 0x1b7c49487238c1a 0x21a404d80950d66 0x21c419481e10a82)) (q (w 0x29cc57746b3805e 0x1a7442288650c8a 0x182430686130cca 0x21a406d88590852) (w 0xbc43881e10a82 0x36cc49446b38d66 0x1c8a494c42910b2 0x1504434809b012a))))) (q (q (q (q (w 0x2132391c02f10e2 0x260e1c183ab1892 0x1c8c49480d1063a 0x1acc424802f10e2) (w 0x375408546b383c2 0x6b44c1831d01a2 0xbc438833f03c2 0x24a652581f48e47)) (q (w 0x1afa391c72310d9 0x292e27389f38c8a 0x1a4c34e886910ca 0x21c435988510cca) (w 0x32f41e34a73805e 0x1c4c34483830f72 0x170c2e285831b76 0x22c3e681ad058e))) (q (q (w 0x1b14438861f0bd6 0x1a266c486888f73 0xa9421f83f30f71 0x183420283290d7e) (w 0x21a427381e114e6 0x1acc42887231092 0x17346eb47b9805e 0x16946f085629563)) (q (w 0xf8c2198add8912 0x1ee432186390c76 0x1834120807b00be 0x784017887114e6) (w 0x6a456f47b98d66 0x1d4c49d877705ba 0x9c415281f70ece 0x2bbc35f86c51562)))) (q (q (q (w 0xfcc3dc88650c8a 0x139c30e8213087e 0x17ac04587cd10d2 0x212419486b310a2) (w 0x183420286070e46 0x24520d4c1e114e6 0x22c3e680d701a6 0x13741f48a23100e)) (q (w 0x79c02284430882 0x6a4308884503c6 0x29cc3068607080a 0xca4359885103c2) (w 0x36f2069c7231092 0x215450583f5181e 0xd04022821f03a6 0x1b543088643108a))) (q (q (w 0x34c04d80990dae 0xbc438886d0d26 0x6a601788710e2a 0x1afc33289830e25) (w 0x170c2c1802f10e2 0x6a443484e7035a 0x87c6088848843f 0x1afc33287130706)) (q (w 0x160c017887101a6 0x21a427381ad0b86 0x36d442a421f8352 0xe0c624884d1232) (w 0x219434e863b0e26 0x160c10f86430c8a 0x1ec0d685c50b86 0x21a4273807900ee))))))) (q (q (q (q (q (q (w 0x6a601788710352 0xc2210fcc4d0c75 0x183c369434185ba 0x178c43486430d26) (w 0x21c404d809919b6 0x21440ea85c9005e 0x19143d344418352 0x2114309896710d2)) (q (w 0x25443285c90882 0x214401788710136 0x100423344418352 0x18144d284230a7e) (w 0x1ace04d809500be 0xb0428a85790b39 0x1b7436f82df05c6 0x2afc10e83ef04e6))) (q (q (w 0x7546648dab05fa 0x184c307884510d2 0x34c08183390d66 0x215406381a910a2) (w 0x21c4220869d0c3e 0x422069c86d005e 0x216421b852507c6 0x101403c807700f6)) (q (w 0x282a084c85909ee 0x1ec4288ddb1586 0x2bfa0d4c8610b8e 0x314405e872f0346) (w 0x1f34562896103ae 0x31c00788070116 0x18e205ec0d310c2 0x2f4321863b15ba)))) (q (q (q (w 0x4240d484390842 0xa94338866710ca 0x17c20285f90be6 0x21c412085c700f6) (w 0x21540698861005e 0x1864109891e8347 0x219431c8a0908c2 0x26c04a86430c8a)) (q (w 0x10e442a80d30d6a 0x6a4562891e8353 0x218442a81a30872 0x194452e41a381a6) (w 0x282c1fa8b0d0c9e 0x31c00781a310a2 0x171c403808b0f9a 0x68e42a80d310c2))) (q (q (w 0x31c50685df05f9 0x12f420487688353 0x2f442e1891f03ea 0x17cc59286c3052e) (w 0x6b4085800f0b8e 0xb0606380d310c2 0x2164424880f0095 0xc7427386bd0b6a)) (q (w 0xb046198bf70a72 0x42c0878a2101a2 0x1c1438181ad06f6 0x1d9c0d4836d0de6) (w 0x1f343288c510e5e 0x21c412088070116 0x2c940f08c0d005e 0x171c33285f3080a))))) (q (q (q (q (w 0x34c43080c7001e 0x137c14b80bc8217 0x171c50586bf0d82 0x2f60698861164a) (w 0x199405e86430215 0x21b419f88550346 0x42e5628844817b 0x190c379836d138d)) (q (w 0x21b419f8a0b07ea 0x1c5406988610b8e 0x2f4434802f10e2 0x7546e241a390aa) (w 0x1bcc30a836d108a 0x219438a8643141e 0x6a60178871153a 0x72c10b8a531381))) (q (q (w 0x101442285f91016 0xfbc233845f0c2a 0x25842f083c307ce 0x2540d188510352) (w 0x2a744328a570136 0x21842e3886d067e 0x21a4017887101a6 0x2f61208855017a)) (q (w 0xf1c1e682990595 0x68e2af836481a7 0x2fc0d2838f078d 0x21242fa840d080e) (w 0xd0c1b68665143a 0x190c42286f30daa 0x75419a81d7039e 0x21540588a0b12c6)))) (q (q (q (w 0x26404587cd0786 0x2f442088070136 0x2a7443285c90482 0x21120d4c02f10e2) (w 0x117c30a83e7159e 0x85e04d809508ca 0x1b5430a86430215 0x17cc200866508ce)) (q (w 0x85c20281090842 0x26404a805f0786 0x21942e482410136 0x21540178871153a) (w 0x17e0d488510bd6 0x1b5442286431509 0x21844b386930c22 0x26454e886500be))) (q (q (w 0x17e01788710136 0x172c02380c11691 0x282c60183d70b9a 0xfd405e88070f9a) (w 0x4265fe85128137 0x11c396872f17ee 0x32ac4b181d5039e 0x190c32886f306da)) (q (w 0xfd419a84450136 0x201c04587cd10aa 0x21a42738241017a 0x29d2085c86d00be) (w 0x2bf46e641a9870a 0xe0c1ad8c0d0d82 0x904385870f0cca 0x21c419a805f10d2)))))) (q (q (q (q (q (w 0x160c2c8885d005e 0x13dc0628aa113ee 0x34429d885510b2 0x25c04a8b3b0246) (w 0x1e403b80bd1082 0x5c067421780f6 0x8f411986130422 0x212416e82fb038e)) (q (w 0x1e404c809500b6 0x20144d9423d8172 0x2a340f0820310c2 0x14ec08888590632) (w 0x2f442088550162 0x7ec18a41118172 0x85c088823c8583 0x2882088c3350482))) (q (q (w 0xbec61985771a92 0x22c3e6800f1896 0x24ba10bcc13100e 0x17840eb81cf0b96) (w 0x1f342bb85110bd2 0x8f606088070116 0x1fb42f183791a51 0xc0c1fb83ef0b42)) (q (w 0x22c3e680c1047a 0xd6e10b823d900e 0x110616e8c130c86 0x176c5108bf70dc1) (w 0x75c0e7823d0c9e 0x1bcc1b687ed05f2 0x22c3e68c130882 0x21a416e8241100e)))) (q (q (q (w 0x2154220c33500be 0x210408883431092 0x160c6124111817a 0xc7438780d101ea) (w 0x87442681e10756 0x11041648b8b1092 0xcd40ea80bd1082 0x17c434802f10e2)) (q (w 0x2144088884510aa 0x260202fc86d0216 0x97431d410b81a2 0x21c44ee81728223) (w 0x270c4284173805e 0x24ec397804702e6 0x85c11e864f0ca2 0x21a405e808b0f9a))) (q (q (w 0xbfc1a282130e2a 0x17c436831f1826 0x8f616e802f10e2 0x111404d8cb7008d) (w 0x22c3e683f509ce 0x21c438a8869017a 0x17ca04dc05f005e 0x19c439084418826)) (q (w 0x3441848d1103e2 0x288405c80c1023a 0x193c32882170e6e 0x25c04a808b0f9a) (w 0x21a405e8841100e 0x21c402f8c130e2a 0x119e2e382dd005e 0xd6a2cec99f08bd))))) (q (q (q (q (w 0x36bc309886108ce 0x304c11e809b10a2 0xb741a2821310aa 0x8f617f831f10da) (w 0x171c03281e51a31 0x304389869d10c2 0xa429485830b22 0x215466484f71542)) (q (w 0xc7406880f510b2 0x336c10e886503c2 0xeac42281d50592 0x1f3411e88490686) (w 0x2f442088070116 0x21c402f871510d2 0x2112045c31f005e 0x2f442083431716))) (q (q (w 0xd6e1098344847b 0x21540b9809b10a1 0xbe40d580b9023a 0xd6c422836f144e) (w 0xb941c2830701a2 0x22c426823d1092 0x210404b8095063e 0x71c50d408b817a)) (q (w 0xc140f082330137 0x26404a838505ca 0x5ce436832b0116 0x34408d80b905f5) (w 0x210404b823d860e 0x71c436832b017a 0x25404c808b0466 0x7045a087ec86b7)))) (q (q (q (w 0x71c16e835b0706 0x21b404c80950466 0x2660b9884d0116 0x46c05c821710a9) (w 0x25416e830901a2 0x22c05e8841012e 0x2640f0886d0656 0xb740ea823c8133)) (q (w 0x2f44208097012a 0x2114436832b0116 0x14b408041738132 0x48c34e860d1606) (w 0xdb405c88610236 0xbec43281e103d6 0x75466d821d0fda 0x25c04a807705ba))) (q (q (w 0xbfc04580bd1082 0x2114164886d0656 0xe0c38a88690132 0x17c0b98385109a) (w 0x342a04ac02f10e2 0x15840a584871bc2 0x2a8442e85830ac6 0x1ec06880ed13ee)) (q (w 0x90403c807700b6 0x215437380951092 0x2f442080b10786 0x17c01788710116) (w 0x1c141d5821e80b7 0x1e402e83170632 0x3d402d885880bb 0x1b8c05883c300ba)))))))) (q (q (q (q (q (q (q (w 0x210404580951092 0xbc438805f017a 0x16e1c88c10805f 0x17621f85b51421) (w 0x52a02fc5931379 0xeac18a40778032 0x1ee3d1891280f3 0x2dd2045c3211599)) (q (w 0xbc3a040958026 0x227410188fe812f 0x5400988288133 0x34e2058c02f0022) (w 0x27ec05840bd816a 0x4400a87ba8237 0x33fa0b9c02f0026 0x13246ed4217816a))) (q (q (w 0x8f61578c4c843f 0x33f2120c3d31a11 0x24c3f443098072 0xf0e34b8d7486b7) (w 0x2dca233c5cf14f5 0xf645cf452d89a6 0x1c8e1988bd48d67 0x2faa3a0c5c91b39)) (q (w 0xdc5f147698fe6 0x1ee637a83748f4f 0x16823e6c0391a31 0x9403045a1804a) (w 0x1fa636e8cf280c3 0x1ab2402c4ff1745 0x346a355c6ab010e 0xf418e46ad8c9a)))) (q (q (q (w 0x4c0088d23007e 0x201e01785af1706 0xadc04ac02f0129 0x203e0cc8954856f) (w 0x118c23284a70801 0x21164a685269083 0x1aba424c4250a61 0x1a8c385484d8572)) (q (w 0x78459248518b5a 0x21662e38a8890ab 0x2186017825b14f9 0x6c40b5804d023d) (w 0xccc51641b1835e 0x103c5844865818e 0x130c24f84f290d3 0x13ec0e7893090db))) (q (q (w 0x112422784ac90e3 0x1c4c15886408893 0xbc0088b7a9233 0x24c605a814a923f) (w 0x15a42b081690295 0x260e0ea888c92cf 0x1ef24cfc4a30915 0x1be42a782a70976)) (q (w 0xfc448b44bb8dfa 0x270e2618c7e9383 0x1b524e3c4f714a1 0x8fc14842cf859e) (w 0x27ee34c870a93bb 0x15542a781851af5 0x283e026853e830b 0x288438c82dd1aad))))) (q (q (q (q (w 0x138c1f9843e943b 0x28b60ca856289c7 0x28b2529c14106d1 0x64c4984a2d833a) (w 0x13e43378b329263 0x1c4a52ecb310ada 0x3e418e4a738d52 0x25ae309896a94eb)) (q (w 0x120e00d848304c1 0x122626483e30911 0x2bb253dc2b104bd 0x2a761c28a7d8656) (w 0x4c00880150f5d 0xacc12f47af805e 0x1bfa561c63f0c72 0x6745ac4acd8722))) (q (q (w 0x2b7e0b4893095bb 0x2bb62b489810ac2 0x203c3034aff899a 0x203e01783190c12) (w 0x2c0e017801518e5 0x1b44a0847b0ac1 0x14ec07e4b0d805e 0x18ea599c5310a72)) (q (w 0x31d25a0c02f124e 0x1c2c4d4819d0762 0x242a5a4c02f0e1a 0xadc18e4b4b8722) (w 0xb843914b558e1a 0x1c725acca491276 0x1c7601785a90b56 0x2dce017801518dd)))) (q (q (q (w 0x2f5a5bac33319ed 0x49c3a14b7b8686 0xd0c4a141278e6e 0x181421380969287) (w 0x182a2a0c6930a82 0x4400a80130082 0x182a5bec02f012a 0x9ec17b4b8f884e)) (q (w 0x1b25cfc1d712c2 0xd8c1b282550282 0x13f448b4ba3805e 0xbc49f4bd589f6) (w 0x249e0178926927f 0x1b2147c02f051d 0xbc4aa406d805e 0x13a601784e892ab))) (q (q (w 0x26624a0c02f1281 0xbc32b4999805e 0x2576017895c8caf 0x525c1c02f1705) (w 0xbc0084015805e 0x4e01780128023 0x2d3a591c02f1645 0xbc5b74b4f805e)) (q (w 0x2dde0178b7696df 0x2c0a005c02f0015 0x18e431f82b30d1e 0x1a3c3488010805f) (w 0x2fae1b08a7a97c7 0x1ef25f7c27b1b61 0x1b23dec6fb132a 0xd425fcc37f06fa)))))) (q (q (q (q (q (w 0x173c5d34bff8716 0x30960d083c6981f 0x23a212cc2590025 0x28ac6544c338c8a) (w 0x2a562b68a94989b 0x314619f832b10e9 0x1b25abc37d16ad 0x158c2b0814108fe)) (q (w 0x2f2e27c8bca98cf 0x14e2637c6811afd 0x14f408f4c739706 0x1aa448f4c75809e) (w 0xec418a4c7f8d4e 0xa1416b4c878416 0x202216bc23b0472 0x32de00a80110026))) (q (q (w 0x82400986a716bd 0x10c4008804096bf 0x180c29c4cbd885e 0xb52679c5af01f6) (w 0xa2636b86cf0512 0x33f634a8697123d 0x88a67fc0f90a71 0x1f1a684ca45058a)) (q (w 0x231268cc011002a 0x10bc3064d1b86de 0x34ce3c887369a53 0x25741d383a90161) (w 0xecc3f0495d8862 0x31fc694803c8fc3 0x34e63f0831d14ea 0x1026a4c0fb18fd)))) (q (q (q (w 0x3c418d4d57885e 0x80c4b54d758766 0x2e3e3538b8e92d7 0x3de1d980f70639) (w 0x35ee00a842b18e5 0x2e3a6bfc56d11e1 0xd0c6ba4d898c26 0xc6e0ff831a9aeb)) (q (w 0x36761d883b30029 0x34f26d7c1ff0639 0x51c0b94db18d36 0x1ecc662801c9b67) (w 0xecc3d78b5f0022 0xcd41c183ab0762 0x33164d4870f1b3a 0x35ec6dac3130c19))) (q (q (w 0x2d7c65e80b10102 0x35ee1d883b30e0a 0x35243318d570a71 0x29d26bdcd7b0e26) (w 0x180e67f87130c06 0x180c1d883b31979 0x3312301c01719fe 0x180c6bd870b0d26)) (q (w 0x32f666d87c48c07 0x2e0c5af8b03003a 0x16bc35486930d3a 0x1eba5afc6030b5a) (w 0x2d241d583b11716 0x16b42d78b5f0e1a 0xec45aa4b498c06 0x16bc5a480f90022))))) (q (q (q (q (w 0x2de25a4c6030b5a 0x82c18e8d390a5e 0x1c1c381880716bf 0x180e30185ad1692) (w 0xdac56e828104c1 0x3b41a44807832e 0x2e0e50484609693 0x2f62106c2b50419)) (q (w 0x4ac5db4bd9867a 0xe963c083a4976f 0x1e060d581ad1969 0x1b8265ac2c914e1) (w 0x21c42894cc585da 0x21c64b18c2b0a32 0x346267fc3f514ae 0x19f42fa4d198026))) (q (q (w 0xe644894d3983d2 0x2d40804397872e 0x11fc59143998326 0x245c1824d7b80da) (w 0x370e1bf806c9b7b 0x10026e2c2dd1289 0x6c2d4856108ee 0x23ac52788e89b9b)) (q (w 0x237452788de9ba3 0x375e2e485e49bab 0xd746ecc7170de5 0x37366e68a090ace) (w 0x2a164818a851135 0x23426edc58f11d9 0x23aa6efc8fd081e 0x239a6f0c90b0b1e)))) (q (q (q (w 0x2b3c44f4de38b1e 0x379e56788969bcb 0x1bfc33c8acf1131 0x1c6c1c18de51bce) (w 0x37a60e385e4959f 0x15842c185a9159d 0xffc30786151b36 0x373400d83e71412)) (q (w 0x31a66348904959f 0x52c1dd85a90ac9 0x5c2008a0900d2 0x2b3c04380850036) (w 0x115c2238530959f 0x22e427b88b69b9b 0x237c4c688849bd7 0x23742e788da9bdb))) (q (q (w 0x237c27b88ea9bdf 0x230462488849be3 0x22f462488809be7 0x37de2e785f49beb) (w 0x47c090816b019d 0x4860b2814a823f 0x59604280870775 0x37e61d983b10025)) (q (w 0x37ee00b814b0acd 0x37f60ce81950ac9 0x1c6c6f44dfb9bf6 0x28240348dfa9bff) (w 0x18ea6fdc01b0802 0x21da700c2b90562 0x380e46188b71ad6 0x1bf4702cdd7120d))))))) (q (q (q (q (q (q (w 0x95c2c181c5038e 0x241c527890a9c0f 0x159a705c6fd1c13 0xeb47034e0d86ba) (w 0x15840ce8013012e 0xe0c1f38a091b36 0x4a567cdfb159e 0x7126fdc3ad075e)) (q (w 0xf7c1ff4e0784ae 0x129c2014e0f888e 0x644164e1188aa 0x2f0a709c3ff0806) (w 0x2cc0904e1589ee 0x59c03b84008167 0x20c38386f3160a 0xdd44c185e480ef))) (q (q (w 0x382c30786150e36 0x384c2c1838307ce 0x28242b3856100ee 0xdd445b40778106) (w 0x4441684008243 0x385e2b3882d802a 0x37f41dd8a091246 0x22ca03bc0771412)) (q (w 0x22c270cc6fd1472 0x145a70dc3350642 0x28845fb8935013e 0x17943568c17039e) (w 0x387601a88e3120e 0x387e38d8ced0dfa 0x14d422b8403091a 0x16cc70c80d112e2)))) (q (q (q (w 0x38862c18e0f07ce 0x1fc1e7860d1c36 0xe9c2b385610292 0x21c15c82b5075a) (w 0x37f47078acf0706 0x72711c0771412 0x38343794e258022 0x20f6575883c9c1b)) (q (w 0xffc22b85670292 0x17246f24e279412 0xcc40064e29920e 0x184437e8e289c57) (w 0x387c58d4e2d8706 0x200c477890111aa 0x38c655a88ec9c5f 0x123471686fd1c5d))) (q (q (w 0x38b61c183e70806 0x185403681db0521 0xd740a08e2d07f6 0x542b385a306c2) (w 0x2b3c3668e27079e 0x1c1c2c18e231bfa 0x1dc50485611c1a 0x3834383871686bb)) (q (w 0x1dc504835d0ac2 0x115425384f080ef 0x22fc52788c086bb 0x1b3605a80fe88ab) (w 0x388e22383df0865 0x2baa713c9831bad 0x2bae2d180150022 0x202716c37508a9))))) (q (q (q (q (w 0xed2717c6d907c2 0xc3c0914e33810e 0xb7c55c4e35823a 0x22e454f88769573) (w 0x266c3e94a9f9bd6 0x230c16f83528fa7 0x4426581069337 0x252471785609c6f)) (q (w 0x38e637e87c69c5f 0x385a71dc2b90c71 0x14b42b04e3d9412 0x28246fe8e3b1c7a) (w 0x231416f82f89c7b 0x1dc5678e3c9c7f 0xae4488807e9c7b 0x542c18e389c83))) (q (q (w 0x390431c870909a6 0x28246fe81070ac2 0x38f403b8acf0706 0x5a40ca814a80ef) (w 0x64567c56902d3 0xa426feca091406 0x183438d86f11bd2 0x5404b82b1055a)) (q (w 0x6744a087090b52 0x38e637286d49bd3 0x71c6f98cd91c09 0x14d44a1830f0466) (w 0x18341568383035e 0xad40ce80870b66 0x18641db85830572 0xad4156860d1c72)))) (q (q (q (w 0x6741dd857f0572 0x11640b485691bd2 0x280c201801908ae 0xf9c5048e0f1c22) (w 0x15a20b4c0770956 0xc3e04281950db2 0x15a21dbc60d0e35 0x1da6f4c5371262)) (q (w 0x14b400a4dfd9bfa 0x38ec0ce8a030036 0x5a403b8dfd0ab2 0x14b6269801482d3) (w 0x144a6fec1c500fd 0x38161ba88b71bd6 0x2b3a71cc3751189 0x2512567c019090e))) (q (q (w 0x134c3584e3d865a 0x247a720c5590c72 0xd842b44e438332 0x391e54b87f09c8b) (w 0x18ec31f84850d61 0x1da724ce0104aa 0x16942984e4b9406 0x168c0098aea9c9b)) (q (w 0x14da575c3a90a62 0x2bac1de8199033a 0xc3e0ce830e8a6f 0x13521fec61507f9) (w 0xebc00a85a90d32 0x135400a4e4f875a 0xab46ff82909ca3 0xd2406a4dff8562)))))) (q (q (q (q (q (w 0xea40d780cf1c6a 0x14dc1de801b0032 0xc3c1be8e4f1bfe 0x392c1ef83e107ce) (w 0x183c22c84571c22 0x15fc25584030c2a 0x3560b480771282 0x35429bc2550c7d)) (q (w 0xf840b480771282 0x16a400a40d59c96 0x2a5c6e84dff875a 0x293c46e4e359baa) (w 0x394e7268e349c9f 0x2bae1d38aeb1c69 0xac4298855b06d1 0x38d44a0837d077a))) (q (q (w 0xf9c1878e5315d6 0x392c1ef81690ad6 0x12ac201845701aa 0x674296407780ee) (w 0x380448883610ad2 0x392c03b83e10c7e 0x37b4475407782d2 0x23f433c890281ab)) (q (w 0x19bc33488fa82d3 0x7546eb416982d2 0x25448f831c861f 0x2bae008814a8a5b) (w 0x28242d585a91c2d 0x1dc5018d5f1b62 0x392e1c588be9c2f 0x22fa729c67915e5)))) (q (q (q (w 0x147c3704e279c4e 0x3956105831c8a3f 0x2ca72bca090ac1 0x12fc1cb40b3832e) (w 0x2c9418281cb1492 0x1b842f284fb10e6 0x238c17281eb065a 0x2434480889f1166)) (q (w 0x21bc401883b118a 0xf9c1ba8e2690e7 0x385e1ff8e170c2a 0x39664748e4b1355) (w 0x18e272dcc1d00f9 0x32e665c861b0d16 0x2ce2b080b30acd 0xc7418a8b490079))) (q (q (w 0x51472d806c9693 0x5c5614e5b8276 0x397e129863e9cbb 0x34f2730c2590c75) (w 0xe444504d3d8d1a 0x18e45f18b649cc7 0x1a42b08567191e 0x280c70b84011412)) (q (w 0x385e30a83fe97c7 0x1be2732c4cd0db1 0x39a67048e6782d2 0x39963898e650ac1) (w 0x39ae35482010c19 0xc5418e83430d99 0x39b629686cd83fe 0x1f9431d82af0161))))) (q (q (q (q (w 0x2d7469385ab0e06 0x51403e4e6f966e 0x1a94127863a9ce3 0x20c3588e5a849f) (w 0x39d60ec81c49ce7 0x18fa5c2c6a51709 0xa273bc6390566 0x237444c8883018e)) (q (w 0x37b45d78a4f105e 0x20c422a8dd112ea 0x47413282bb0416 0x24c416d81af16f2) (w 0x115c22c86130d52 0x20b4034806b091a 0x388c1f3840107fe 0x169436c85670166))) (q (q (w 0x160c5f180770b52 0x38b216dca031cae 0x2f8c1f383ff0c26 0x293c45742db85b6) (w 0x2a247274975915a 0x6bc08e8dd11bda 0x221a6f6c7330e36 0x39b46f64e239a3e)) (q (w 0x24c41f385a90b4a 0x1a42b380b31cd2 0x115c22c84011412 0xf9c16d86170c32) (w 0x395c2c18be300ee 0x39740a542db9406 0x2824034806b0ace 0xb6e16d8a030802)))) (q (q (q (w 0x222254fca9f1141 0x23bc47188b31a3e 0x22c25f1ca9f16d6 0x37b647688e11c46) (w 0x1f32711c6f91c7d 0x28246474e2d81c2 0x20a216dca0305b6 0x22c2414c0b116f2)) (q (w 0x5742894e5785ca 0xe144524e5d8a2e 0x39ee1c288ae9cf3 0x39f647f88131161) (w 0x97a73fc0c70a2d 0x3a06033813f00fe 0x236c46b8a11118d 0x816102831c9d07))) (q (q (w 0x4409f824f00d9 0xd4c14f8248849f 0x9d435f424986ae 0xd1c1194e858d86) (w 0x159c2d486d89d0f 0x37f435846d98ac6 0x158a6fec63b056e 0x39ce0428e730b4e)) (q (w 0x3612744c58f1171 0x9646fe4d85890a 0x361e2428d869bfb 0x238a745ca911181) (w 0x376c4864c439886 0x3a3e1c588bc9d1b 0xf25d8cbb11189 0x3a2c45f4e91816a))))))))) (q (q (q (q (q (q (q (q (w 0x19e47474b6996d2 0x22d2745c6fd1c96 0x61c4894e938716 0x2a5c207805c9d2b) (w 0x17647188ef1886 0x22aa74bc66f15e5 0x2e2c44b4e99870a 0x39dc6c38ad49d37)) (q (w 0x3a766ef88ea95ab 0x3a7e31c8e770d61 0xf1a750c68d1af5 0x4a751c8ad0722) (w 0xe444584e079c0e 0x3a9e33c8a769d4b 0x1f02754c25d06d5 0xe4445547c1823a))) (q (q (w 0x2d2e5a588ae9d57 0x3ab600e8a4f0f89 0x1f12757c2250575 0x222a187c7b3061e) (w 0xb74758c8af19b6 0x381c2ff88289d67 0x4a2ffc5a91d5a 0x2d2a414ce07040e)) (q (w 0x220a705ce0b149e 0xb7470589051ad6 0x6bc1a2812312ea 0x18345438b3906da) (w 0x20a42c18dd509a6 0x33c0ef85ff1d5a 0x184c0838c8f0ac2 0x1a4035845708b2)))) (q (q (q (w 0x10041ff8a091c1e 0x48e16d807707ce 0x18320efc3e71d59 0x1fb22ffc4cf09a6) (w 0x241444c88ad03aa 0x244c2818cee92eb 0x48c30783fe950f 0x111c59584328247)) (q (w 0x2d7403b8e6f0d3a 0x1f1c3ea86f89673 0x27c43e347d5803a 0x1584250840099df) (w 0x1f5450481069bab 0x2ce416d8dd50b06 0x184465c47d58246 0x51c1b54b398c1e))) (q (q (w 0x1f5412e80131973 0x48c5ae87a91672 0x22b2091c2db00ee 0x50403647d58722) (w 0x2ce62b085630942 0x38bc600810703bd 0x6bc22b87c083bf 0x1fc406787d11a3e)) (q (w 0x202438a8b5507fe 0xf464785830b4a 0x159c0a080810076 0x38bc600810703be) (w 0x1f1a0efc2db00ee 0x1eec3e281df15ca 0x38bc2c18c01020e 0x220a0efc12305b6))))) (q (q (q (q (w 0x3547278a0d149e 0x3561cc811d1bda 0xdb40d780cf1cda 0x16a4009825706c6) (w 0x111c7268e650b06 0x186430b845708b2 0x5c091807707ce 0x1b640a0814703be)) (q (w 0x1dc732439985b6 0x16a46d8801287ff 0x51c0ef807707fe 0xe661cc82db0db2) (w 0x2ce4128837d06c5 0xc5411681c487ff 0x8b470341fb83f6 0x4c10b81f916b6))) (q (q (w 0x7ec06a85a30a6a 0x115c30c83e7035e 0xdb42c1844708b2 0x185c64780cf06be) (w 0x30042b38141002e 0x1dc09181df07fe 0x7e61cc8dd905b6 0xb6c0ef807707fd)) (q (w 0x75433c889883bf 0x1c6c37c85e51bce 0xffe57288fe83f7 0xf9c223c1fb1c51) (w 0x77c2c181230732 0xe660d580d283bf 0xe5438c87690eee 0x1ea36cc82b066a)))) (q (q (q (w 0x19e44178653072a 0x9e437c82a70db2 0x1bf467685e50bc2 0x385c0ef407b8e36) (w 0x2aac3d941df83f2 0x363471b41f98f76 0x18fa36cc5ab0292 0x18e23d9c56706be)) (q (w 0x160c0d1810719de 0x1eec36c81f88f77 0x77c16d807707ce 0x34620fcc1231baa) (w 0x2047508d7b13e2 0x12840838c8f00fe 0x7e41fe806900d6 0x77c16d8077165e))) (q (q (w 0x2fe20fccdd50b06 0x77c1fec7b30942 0x37520fcc1f905b6 0x68e03b82db0346) (w 0x3a7c31c87030de5 0x77c6ea8d870346 0xb6c1fe812303f2 0x191474e412383be)) (q (w 0x361c73b80148347 0x275445641df991e 0x131426986d483f3 0x1286126836287fb) (w 0xb5600a82d507f9 0x1b661268eaf0521 0x237447d8ab511d1 0x7fc15d47bb919e)))))) (q (q (q (q (q (w 0x7e45488b4a83ff 0xdb414847c18dfa 0x27c6735861c9013 0x100c223c615088d) (w 0xf840ef858307ce 0xe447104aab8246 0x3aaa59cc907115a 0x2d7637c86fd0cf2)) (q (w 0x28843908bf716fd 0x1ab40e782dd0e6e 0x17944598e1d182e 0x21bc401883b11c6) (w 0xf9c19a8b3916ba 0x2ce638d8583079e 0x300646e88651105 0x19e446d88651101))) (q (q (w 0x2222677cc010df2 0x34467788e310ca 0x160c59c822916f6 0x243259cc5b30c36) (w 0x2ce41ffc90507fe 0x1dc1b18261010e 0x49464785830036 0x1ac1f081df0ace)) (q (w 0x48c55583fb091a 0x235402e89009673 0x38c4470407b80f6 0x168c03d88ff11a6) (w 0x386203dc583095e 0x1fdc45683911c3e 0xbe25aec33516ba 0x73c16e873719ca)))) (q (q (q (w 0x17944598c170d5a 0x200c41d890711c6 0x160c19a8b5d10de 0x28344444b5d8e36) (w 0x2dec0688cef11c6 0xffc2c18b5d1b5e 0xdb403d80150b66 0xfec30d82131672)) (q (w 0x1dc1f38aab091a 0x77c6478583079e 0x1ee35a812307c2 0xdf437987170c1e) (w 0x159c0a0806d0806 0x18321ffc12307c2 0x2aae37986c91af2 0xb5259cc1d51121))) (q (q (w 0x1b9c36a42d58dce 0xb5434b860d0556 0x1dc03d86111556 0x77c64783df0036) (w 0xffc03583e11c22 0xacc306407b8246 0xb561b18261055e 0x17fc101822b01a9)) (q (w 0x185c2c185b30a7a 0x1be4704422b8c3a 0x54100860d0cca 0x64067822b0b46) (w 0x34742c1861d0c2e 0x19a451e422b8282 0xdb41154aab8c8a 0xfec03d861705aa))))) (q (q (q (q (w 0x1dc1f383ff00d6 0x77c64783df0036 0x1ee09183e10ace 0xb3437987030db1) (w 0x18641fd806d06fa 0x1b2115cdb10c2e 0x11641fd80d51012 0xabc155820b08ae)) (q (w 0x183468e861d03b6 0x36c411586a91cd6 0x1ec2d485a5002a 0xf7c00d807707ce) (w 0x33c0ef8c8f0b06 0xf842b381410032 0x3a2c37c407b8246 0x229451f887a83b7))) (q (q (w 0x1c5430784468457 0x384c38b82ab8b06 0xb561f38c8f0ace 0x35606a836f08a9) (w 0x3521ffc6191cda 0x20b41ff860d0416 0xb542d485a50e06 0x384c22b84590556)) (q (w 0x2d943fc81630de6 0x159c64781df0166 0x1dc1f3858300f6 0x48c1ef83e10032) (w 0x1ee09183e10ac2 0x2ce37c867903f1 0x226446e800d1105 0x300c44c400d919e)))) (q (q (q (w 0x169c00a40d59546 0x280c03d41238b46 0xb5612a89408557 0x474107831d17c5) (w 0x33c22b84590c2a 0x2b0c033868b0806 0x83e1f38e04819f 0x100c30983ff8ad6)) (q (w 0x64416a80cf1d3e 0x48c00a85ab0336 0x24444998d851cee 0x15642c184ab00ee) (w 0xaac00d801900f6 0x23bc54b88e2819f 0x100c3078d1303b6 0xb3a16ac58307ce))) (q (q (w 0x1c541ae80150d36 0x250415585a90b56 0x1dc16a42cf80f6 0x33c2ad84ab0ad6) (w 0xb56167807b1282 0x21ca1aec37d06cd 0x2a9427e8889121e 0x7ec2c188e30a26)) (q (w 0x185438d858307ce 0x15ac20184570c1e 0x48c1ae83df0956 0x156c4a082ab05aa) (w 0x33c167807700f6 0x15ac1f38e34859f 0xb5603d82cf019e 0x322a1b3c5831cd1))))))) (q (q (q (q (q (q (w 0x38245b486f90cca 0xf7c1f383670b06 0xaac091835d059e 0x1dc03d855b1282) (w 0x33e06782d50b4a 0x3942091c4ab0805 0x7ac45242ab849a 0x391c65b41eb9122)) (q (w 0x139c46342cf8026 0xd9e1c58bb085ab 0xaae36482ab06c5 0x6d454b8ca30a25) (w 0x25f42f98b39006e 0x7ec6f185e5164a 0x19942578e290e36 0x9f412686d5002a))) (q (q (w 0x1854155853106c6 0x32642b5807707ce 0x100c22b84391c22 0x250429b837d079e) (w 0x10040678569028e 0x7ee504807b0956 0x135400a82cd0db1 0x51c0fd86190d56)) (q (w 0x326403b837d0a6e 0x33c2b489411c22 0x282403d84ab0802 0x100c30a820e83f7) (w 0x100c22b8de90ad6 0x33c2bf81fb1932 0x83e504807b0956 0x2141078e9f1c69)))) (q (q (q (w 0xf9c0fd8de90296 0x100c22b8c990ad6 0x33c2b4857f0032 0x282403d84ab0802) (w 0x1ec06780771602 0x183c2988e3483f7 0x2824201853708ae 0x12ac2b583e71932)) (q (w 0x1ec4a081fb019e 0x52c4c283fe841f 0xf842b489310032 0xb6c1ef857f019e) (w 0x12ac2018613041e 0x15a2107c1fb00f6 0x38d213ec015028e 0x2cdc6af84031b9a))) (q (q (w 0x15ac03b83e7041e 0x7ec067807b0956 0x1ee1968dc480ef 0x2c42067c4810029) (w 0x2182107c015123e 0x87c29c42ab8d22 0xaae70082aa85b7 0x2dca196ce011685)) (q (w 0x107c04043e18022 0x344c005836487ff 0x50423d806c8803 0xf92201c5630ac2) (w 0x134474f441f8842 0x111e24383e50c72 0xdac15d81470025 0x11662d489fa88af))))) (q (q (q (q (w 0x5cc5b9807b1605 0xf9403f407b9a46 0x12ae752890c8903 0x2c3a26ac1690df5) (w 0x14de1a886fb047e 0x259a09fc13f0ac5 0xf46fe84851b0a 0x14ca36cc0f901f6)) (q (w 0x1b64228c53908a2 0x20262e885f28db3 0x20b64608921115d 0x21864578bd91115) (w 0x25a439caf3116d 0x29bc481490f945a 0x11c44a9491191fa 0x1db43b783d1053a))) (q (q (w 0x280e18485e50c96 0xfe251fc68317e1 0x2b0e02c8a6d0f16 0xe2c69d81d51405) (w 0x1ab415184bd1876 0x32400781f49407 0xe4452b8a210ed6 0x210c448871900ea)) (q (w 0x12f401b86ad1406 0x15144be82a30316 0x1be423383350e36 0x280e53780630cf2) (w 0x1da405f82e11825 0x2c063f9882b10be 0x1bec0c583930b26 0x16545804b0f8df2)))) (q (q (q (w 0xbf2580c67f0d02 0x2efc588c0c906f6 0x19fc58086fd072a 0x1fcc415885f161e) (w 0x236c44b833703aa 0x225c69d864d0c96 0x2c52501c71b1406 0x62c18487a7189e)) (q (w 0x17d437c86fb097a 0xfbc0328cbb0be6 0x1e9e0ea83370bca 0x5fc580c37b078d) (w 0x1ec43da87190e76 0xb2587cbef0ca6 0x194c0298b9f05c6 0x2d0e19b87190f62))) (q (q (w 0x1a0c5a18395161d 0x34ec24d80650f4e 0x75419b85e507de 0x36450a82fa8f4f) (w 0x1ec43da873b0192 0x23723d8c3370ca6 0x1fdc47d88990f4e 0x1ad45018863105e)) (q (w 0xf6c20c4a038e36 0x1b821edc4bd0a3a 0x1e440fa83db0376 0x62c03a87430ed6) (w 0x18c51a84bd0726 0x6ee33c8b2508ce 0x17e228ec595017d 0x79600381e50832)))))) (q (q (q (q (q (w 0x1cc411188170091 0x202c0e9827504f6 0xe4c65d851d0e86 0xcf42ca85930dee) (w 0x28d65f7880a942b 0x7ee1f38ac103f5 0x244c13f817f0b85 0x2b0602c893b0f42)) (q (w 0x12b23c8c79103c9 0x25046334b0f88fe 0x2d7619b8c3a9687 0x2d9601c80370bf1) (w 0x2c925b9c49d0bc1 0x1d0a0f4c1e90d0a 0x164c2ca851d0f22 0x171c5b2897d0b1e))) (q (q (w 0x9fc2e2479183d2 0x1e4621c879097b3 0x2d944be8a1517dd 0x10e43c8880b0b8e) (w 0x8541e5479196ba 0xf442f985f90dee 0x10f44b081ab07f2 0x1e1c4be86531276)) (q (w 0x2d942c989130f46 0x7a62ca81e90b8e 0x2aa42e284930879 0x28fc37d47a3835a) (w 0x214c2e38b6512fa 0x2d0a405c0550b2a 0xe2c45b8a1596ae 0x202c0f44be38706)))) (q (q (q (w 0x10e435a8be3146a 0x1e4442985830c3e 0x51c58141e9867a 0x2a9c6cf832d06d2) (w 0x19545a1825506fa 0x1e443dc888c8f23 0x24ea0f4c58303d2 0x1cb43978bf71736)) (q (w 0x72c11085b70092 0xa940ab83cb1982 0x1ef437d82bf186e 0x285474741cb8b2a) (w 0x36cc1b442218706 0x9541be8d9f065a 0x30da15fc6551686 0x2bcc0e587bd03a6))) (q (q (w 0x217c2c1861f0442 0x22f42ca87f31056 0x225c46d833d057e 0x10e435a858303d2) (w 0x9fa0e5ca030c36 0x2d5c6e141e98f3a 0x1ad43d342219746 0x17823c8c5c70c3e)) (q (w 0x1e7413f83f7092e 0x16fc2de817f0e32 0x13bc2be84ac8f4f 0x1e42277c65508fe) (w 0x171c4be8b65175e 0x1bf41c182208f23 0x13bc3c88b6b116e 0x1ee625985f28f23))))) (q (q (q (q (w 0xbdc39189e512f5 0x1c8e2e38d3b067a 0x1e4632a80770f21 0x2234036837f1745) (w 0x15e4560837504d2 0x1a141c187a70aee 0x171c37c89bd0dfa 0x1e9e42188110fae)) (q (w 0x22423ebc0111605 0x10e435a87910f4e 0x186c32a807709de 0x22f23c8c1cb1406) (w 0x1bf41c183750442 0x1e4432a807709de 0x72e501861b0396 0xf2a3c8c2550c75))) (q (q (w 0x32a3d3c08f0122 0x124111480b902e 0x279669d888c902f 0x170220fc487083d) (w 0x280e489827f034a 0x28561d483a707c1 0x2a2a560c27f0b79 0x24ec3d0891304fe)) (q (w 0x391431e4a8b80b2 0xe9c1f084850d1e 0x12ac4f64b9b8752 0x27b644e88ff1162) (w 0x13bc4f68b9b0441 0x2e6e0e5861b00ee 0x6741d38d9f07c1 0x13bc5cd89ed0442)))) (q (q (q (w 0x27b630d81cb00ee 0x22744f68b8b1185 0x219444349ed8396 0x114406880f51737) (w 0x186c50f88b11d1a 0x27b44828679113a 0x160c0e588e111fe 0x2e8e3cf8a02943f)) (q (w 0x2fc62de893b0966 0x287c37c4c37982e 0x23fc4f689050cf2 0x394c48249ed8396) (w 0x30ee4618a1f91fe 0x30ec633c1410ac5 0x266432a81cb0b06 0x1be44f686611282))) (q (q (w 0x27b432a89050cf2 0x1f0a0e5c1cb11fe 0x2a9c0e381d912c6 0x3aac37d49ed8522) (w 0x32660348d7a9877 0x121c6cf82ab04f9 0x328e0e780be8557 0x1112660c47f1b35)) (q (w 0x94c1484ce5808e 0x2b24591425383b2 0x3982564c48707ca 0x2c8e6cf80130d22) (w 0x178a677c0810915 0xe6c14e864d04da 0x25e451b81b903ea 0x62c3a1876d0ede)))))))) (q (q (q (q (q (q (w 0xa8c25e83090812 0x347e537846700c6 0x146428980c914b1 0x21c61fa88709af3) (w 0x1bf26bdcb6b116d 0xbcc28b4d859d1e 0x12fc25b8b069b37 0x36ce20483dc896f)) (q (w 0x23442b840f0885 0x2a9c3f8440f8126 0xb4c12a825313da 0x19541558b4306fa) (w 0x179424d865293db 0x313c4d981b51562 0x1edc16f86e107b6 0x1a1439589130f26))) (q (q (w 0x171c5b2897d0d6a 0x9a42ca8593109e 0x370c74986fa9b87 0x2ae26e1c8b51282) (w 0x37562b18dc5824a 0x17cc395879307b5 0x1b846ea86f7073a 0x164c2ca8dc305be)) (q (w 0x187c42788c7116a 0x160c2e389ed16ca 0x375663085129b87 0x2d944be83f512c6) (w 0x13843294dd98b8e 0xfa420485e1087e 0x27416f86e10a12 0x1edc6ec88b70fe2)))) (q (q (q (w 0x151439c872b1226 0x15ac2e38b650d6a 0x1654641894104d2 0x19942608685183a) (w 0x25042b586550c3e 0x144c0da8d8287d3 0x2f8c1fa896319da 0x2c940c582a3097a)) (q (w 0x2b241f486fb0be6 0x2d944be856b0afe 0x370c2c185c713da 0x10265fe8dd887d3) (w 0x14260928ab9116d 0x10244894ac98ac6 0x258c5058ced04f2 0x1a142ca8ac907ea))) (q (q (w 0x2d944be86f70982 0x160c6e185c713da 0x244c627810893db 0x282c67681b504f2) (w 0x2f8c25e83f512c6 0x17cc592818b0546 0x370c1f489ed0df6 0x171c5b2897d0a36)) (q (w 0xbd41a841098b06 0x15ac28985190dbe 0x121472d81729593 0x36dc2b1856108fe) (w 0x1ef414982a11592 0x160c30f86650dee 0x3752564c82b10be 0x2b2437d8c8117fa))))) (q (q (q (q (w 0x1ad44b18a0b04f2 0x1fcc415885f0caa 0xfd42c182bf117a 0x1e3a15fc5950b26) (w 0x16d4583841d19ae 0x1b6c2e585170a26 0x236c1fa8593057e 0x42441587f3119a)) (q (w 0x163c1f441098a36 0xafe32a80770c2a 0x258c18481d70811 0x2c942078be30546) (w 0x27b46e186fb0be6 0xafc4be85c70b06 0x1dc0848de30c2a 0xf12084c6150caa))) (q (q (w 0x72a15fc36f066a 0x31842f241098212 0x305c6d143e98dc2 0x9e45d788b717b6) (w 0x2dac45a8a0b12c6 0x26f42e38b6512fa 0x102637e86f90d0a 0x326220ecbf90de5)) (q (w 0x19941c1822116ae 0x35ea4f6c6f90dfa 0x102630a89ed0812 0x72c20489ed1b09) (w 0xfbc72e41098212 0x28843c9841907b6 0x295c151872b0e32 0x29bc2c785930b2a)))) (q (q (q (w 0x233c463806308ce 0x1cbc6724409909e 0xfa4564c4e113db 0xfd428c8871018e) (w 0x307633c8d1e97c7 0x33b428986df17c5 0x2f8e5b2897d07ea 0x2f8c46e88531839)) (q (w 0x2f8e4be8b650812 0x233447d8cff11b5 0x307642f882b0fe6 0x233c46e8bdb10e1) (w 0x2d945f18baf15ca 0x9a438d8c1d12fa 0x84c2a2856b1282 0x189c3268408983b))) (q (q (w 0x233c33c856108d2 0x2fb2204c7e3103a 0x9e45f185790aee 0x218c46e89631416) (w 0xfd46764be392fa 0x2f8c33c8d1f10a6 0x1ad42a2840916ca 0x307438d86150426)) (q (w 0x10260e586150212 0x1cea5f1cae5119d 0x194c43887b50af2 0x258c505827917b6) (w 0x20bc3fb87b591ba 0x2b9438d86b510c6 0x1854084840917c6 0x39fc02344098396)))))) (q (q (q (q (q (w 0x2884222872f17ee 0x21c42bc85b517fa 0x295c505864d039e 0x217c46d83f512c6) (w 0x307646687f31056 0x21c42bc83950ed1 0x1bf432686810cfe 0x236c52b8a0b0df2)) (q (w 0x1fcc415885f18c3 0x102446688fb183a 0x1854084871b0426 0x296c37044098396) (w 0x21c616f81cf10e2 0x1ed252dcbe31199 0x2b944be8b6510c6 0x23ea3dac58314b6))) (q (q (w 0x217c41587f318c2 0x160c35a8a5b0f6a 0x72c20486150e36 0x2fec37041098212) (w 0x102627b88a48397 0x1ed60ea83370395 0x50452dc2b106c9 0x9541b44be394a6)) (q (w 0x50432b8b2297f7 0x9745978369032a 0x195e4a48db70f8e 0xd441ab83890265) (w 0x52472f87c686af 0xaac4a08bfb0aba 0x30da155c6550cae 0x195e33d85f3097a)))) (q (q (q (w 0x1e7c501859103c9 0x24ec016878d126a 0x195c58885c71442 0x38a40ea8d3907de) (w 0x33fc46a8615113e 0x295c19a81e59856 0x15ac4a088e304d2 0x20ec401886f0d6a)) (q (w 0x241c48085c7121a 0x1ad40f24a038212 0x171c41d880310de 0x7964838a570d5a) (w 0x36417d82e30e41 0x38a40ea83ef0a22 0x2c4641d8803113e 0x158449a84691b65))) (q (q (w 0x73c5fb85170182 0x185446a83f512c6 0x15e451087371622 0x21bc4718a5703ca) (w 0x1ab42e3883b1006 0x318619a8c1d920e 0x243448082ab1406 0x2b246bc42ab8212)) (q (w 0x16840e788d507d2 0x286c60a86151ad6 0xdbc16f8c2b1716 0x200c43783351c72) (w 0xfa647188c51076 0x1c643cf81a517b1 0xfa2501ca211276 0x24342b5894104d2))))) (q (q (w 0x2b2608489010b8e 0x396c49882591d01 0x17436485390c76 0x235410f86f307ea) (w 0x19546db8d9f08fe 0xcd471c8c1d0c2a 0x2b242b1856111c6 0x42448689010556)) (w 0xbb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def yy_delta1 : List (Nat × Nat) := [(4,0x332042011004800c004),(5,0xde06d82f415809a),(6,0x1d40c805402600d4038),(7,3758383124),(8,0x6702b813c093),(9,0x6702b814609e),(10,0x67030c15c09e),(14,0xf00610288124070),(15,0xff0610288124033),(20,0x5702a813007002900a004000c004),(21,0x30a042019804800c004),(22,0x33813809804201c00a403c01c009004000c004),(23,0x7883b01d60ca0540278124028),(24,0x610288124007),(29,0x610288124089),(30,0x61028812e092),(31,0x61029c144092),(32,0x638308144092),(35,0x8400a0030009),(36,0x840120030009),(37,0x840120050009),(39,13423149193),(44,0x33204c0160070020004),(45,8523276326),(46,0x3f81e20e907303781b60bc),(47,8523669583),(48,0x26010805202500e0048020006),(49,69826169856062),(50,0xce06201c00bc052024),(54,13691617436),(58,0x32a04e0170078020006),(59,0x7603a41b60c5),(60,0xff05d82e016e0a6),(61,0x73033816c0ae054027812403e),(62,0x61028813e092),(63,0x6102bc144092),(64,0x678308144092),(68,0x29406a03381880b40570290130088043),(69,4026982436),(74,0x6702b814e09e),(75,0x6702fc14e09e),(76,0xb705381e00cc028),(77,11073953851),(88,0xee073833815c09e),(89,0xea05b01fc0ce05e),(94,0x6b026c130097),(95,0x5502700b805802200f004000c004),(97,1946361878),(98,47834259382294),(101,0x22805400e006002a012),(103,0xdb065830c15c09e),(105,0x4c00e003c01c00b0050020),(106,0x7502a00d8044),(108,30789077327892),(114,0x22c03600f006002e012),(115,0x22c05600f006002e012),(116,0x22c05601b0078030017),(117,0x22c05601b007802e012),(123,0xff05b829813e093),(126,0xb604f026012e092),(127,0xd604f026012e092),(128,0xd605b027812e092),(131,0xdc06d8328176093),(132,0x1fc0f107483981b607f),(133,0xff06d835c18c017),(136,0xee07603ac1760a3),(137,0x5502480e0052014),(141,0x1dc0e8073832415c09e),(143,0x1b00b804c8258124088),(144,0x7f02e8150054),(145,14832697541),(147,0x31804e02600ec05c02c00d804000c004),(159,0xde06e036c13a093),(171,34088618950685),(178,0x7f033c17e0ba),(180,0xf007503980fe06f),(185,0xe606702b813c066),(191,8523096095),(194,0x8d01700b605202500e8038015),(199,50583239802947),(209,0x3c01cc0d606401b40d6047),(212,32439351566358),(215,10805821596),(216,0x3601920b8054828413c096),(221,0x7f035819c0c405f02400a0020006),(224,1400997),(228,0x25406a03100e806402e0160098048023),(229,0x6202a80e0064024),(237,0xea07302e80fe05e),(238,11544076450),(239,0x1d80eb06e036c1940c3),(242,0xfe07883a81d207e03381700aa038),(244,0x3080700288138098048),(245,0xb6054019c0a8027),(250,0x24c03601700a004e022),(251,0x24c06601700a004e022),(252,0xea05b01fc0d405e),(253,0xe9073036c18a062),(255,0x3b817c0b705802bc1540a9),(258,0xbe05b82bc146096),(262,0xbf05b02a014e0a2),(263,0x3981bc0d7067032015c09e),(264,0xe605b02b814e0a2),(267,0x5b026c130097),(268,0xe206d02f00f0070020),(271,0x73032c1900c7),(272,0xeb06d833017c0bb),(276,0xe905f02dc152096),(277,0x2d813005702a00e0064026),(286,0x5d02b01560a7),(288,0x14402a012c090045),(292,0x9501a807803b01900b004401a),(295,0xff07603ac1b60ce0660278136093),(297,0x3b01d60bc05802b41520a3),(318,0x3781b60ce065030c1760ae),(319,0x2a00700288138098048),(324,0x4001e20ee074034015c0a8),(327,0xee07582f415409c),(334,0x12a01d00b0056027),(340,16107577515),(347,0x77833814e09e),(351,66524614713392),(352,0xbe05c02dc1520a3),(357,0x26007001880b8058028),(359,0x6b03381840ae04f02480b8044),(362,0x6401c40a8051),(363,0x3c01d00b805702a414c088),(364,0x7802c415c0a8),(365,0x1cc0de06b832c190096),(385,59379802611780),(388,0x31005f02380fc05c010),(390,0xbe04702100fc04e022009004000c004),(391,0x1d40c20540288124044),(397,0x17c0b805b82bc152096),(406,0xec07582f01760af),(416,30790016876566),(427,0x8d016807803b01900a8038012),(429,0x31005f02880fc05c006),(430,0xbe05d82bc15a09a),(435,0xfe05d02d807e03b),(442,17047027771),(459,0x62009c03f01d80dc020006),(460,0x4c00e003c01c00b005001d),(463,8523309087),(465,0x7f01c00dc06401f),(466,0x6500fc03f01d00d805c01e),(475,0xee075031814c063),(476,0x7803b41d409d),(481,0x78839c15e0a9),(491,59379332751380),(493,0x14602f814c090047),(496,0x6702b813c078),(500,0xfe07883a417407e03c81880b802c),(501,69825095983126),(504,53881774465043),(508,0x288054026012008a042),(510,0x2000f1076037c19e0b0),(511,0x1b60cf0648310144092),(512,0xde06d82f817609a),(513,0x1bc0dc06d830c1760ac),(515,32989107314727),(516,0x5b015c0a6036),(519,0x6b019c092011),(524,0x28c056027012008e042),(525,0x28c066027012008e042),(526,0x10007603701980bb),(527,0x1d60db06b83241880c3),(537,0xd6067032018e0c2),(538,0xe6067032018e0c2),(539,0xe606b033818e0c2),(542,7248601156),(544,0x6e033818809e043),(547,0x7f03c01d80eb073036c1880c3),(548,0x3b01b80cd065032418e089),(552,0xe906f035c192096),(554,0xf007502e808803a),(555,0xee06d833817c0bb05802a814c0a3),(556,0x10007f83c41b60cf),(563,69826169856070),(576,0x1940c606202bc144092),(577,0x19e0cb06182b81580ab),(580,0x6d03301960c7),(592,0xbe05e02ec15e0ad),(596,0x76834419c0c8),(597,0x7f02d80f003f),(600,0x5a021008803801b00b804800c004),(603,61028600242249),(605,0x1fc0e006a03301780b805b0290078020006),(618,0xf007503980fe03e),(625,62127574949958),(628,0xff077839c18e09e),(631,0x1e20eb06d83341920c4),(632,0x6883381980c8),(633,0x78034419c0cc),(634,0x78034419c0c8),(644,0x5d026c0a803e),(654,0xfe05f02a813805c02c011004000c004),(655,0x6202f815c064017),(657,0x9803601700b00500270110070020004),(662,0xce05f02dc15c09e),(667,0x3b01d607f01f00f0076032),(672,0x3fc1e20e8073832417e09e),(704,0x7f83b81bc0dd),(716,69825901322319),(718,0x6c03401920c404401b80ce062),(720,0x15408a02500e0048020006),(748,0x6d02e01540a4032),(766,6107619398),(767,0x73837c19e0a6),(769,0x3fc1ce0d705b82a00f2036),(786,0x4a80de06301700b0056022),(794,0x1da0eb06e036c15609a),(811,0xe006b03381880b8055027813009002e016004000c004),(817,0xe705f02dc146096),(836,0x7e03781a80cc04e0170078020006),(853,0xfe07803bc1d40e6),(854,876589),(857,0x1980960480238088024004),(861,0x4e01b00b803c01800b8048020006),(870,0x35817c0b705782a413c09b),(876,0x1fc0f007603ac1d20e606f036c1ae0c906102e816e0a4),(908,0x30a04e0170078020006),(909,15705358435),(910,0xff06f836c15c078),(911,0x189031804800c004),(912,0x31a042011004800c004),(913,0x7903801a80ce0320148090020004),(914,0x322042011004800c004),(915,0x32a042011004800c004),(916,0x32204c0160070020004),(917,0x33204e0170078020006),(920,3252489),(921,12483739699),(922,50583642480713),(923,0x31804c0160070020004),(924,0x32204e0170078020006),(925,0x32a04c0160070020004),(926,0x6600b405602a014c084012),(927,0x10007f83c41760af),(928,62129789821002),(929,0x31804e0170078020006),(930,0x6240b405602a014c084012),(931,3186967),(932,8523489359),(934,3219733),(935,0x31a05400e006002a012),(937,3186983),(939,3252503),(941,3350807),(942,3186971),(943,3219739),(946,3186987),(948,0x73019809c04c01700b003c01c),(950,3219755),(951,3219787),(953,0xd405a01700b005602200f0070036012),(958,3285297),(960,0x1300580280108040012004),(961,0x610288124005),(963,3219781),(964,3252549),(966,3187015),(968,0xee07603ac1760ad),(970,3187019),(971,3219805),(977,56631023476761),(978,0x610288124011),(979,4161208337),(980,0xec075839c1760af),(982,0x8003fc1dc05f),(983,0xce05d02b813c03a),(984,0x7903801b40d40550260108058029012004000c004),(985,0x3b01d60dc06d832817a0bb),(986,0x790310154064029),(988,0x6e03381880a204f),(989,0x1d40e606b03200d405e),(990,0x7f03801a80cc03e0170078020006),(992,0x1fc0f007502d80fe05e),(993,0xc80610288124048),(994,0xea061028812406a),(995,0xfe061028812407e),(996,69825163092048),(997,0x610288124078),(998,0x6702b811c05c02200f0048020004),(999,69826371051551),(1000,0xc205b0288124036),(1001,1245189),(1002,0xea05b01fc0d403f),(1003,0xce05702a013c028),(1004,0x1d00c90630310110051),(1006,32989107249187),(1008,0xff06b82dc14c09f),(1010,0xff075839c18c0a6),(1012,0x6340aa04201b80cc00c004),(1014,66524480462884),(1016,0x610288124054),(1018,0x73831814c06f),(1020,0xbd05d0278136092),(1022,66524614721561),(1024,0x2e015c0aa045012804000c004),(1026,0x1780b805b02b812008403a00e004800c004),(1027,0x3a81be0be05d82b814409f),(1028,60480052314179),(1029,0x8a0150078030014807002a012),(1031,0x1d00e705f82e016e0a6),(1033,56628808704041),(1035,0x42009003801800a4048018),(1037,0x7703ac1940ad),(1039,0xeb06d83181880c3),(1041,0x7101e00ec06e029),(1043,4027015209),(1044,0x1ce0ce05d829014609e),(1046,0x1e00ba05b01fc0e006e),(1048,0x5b02a0130039),(1050,0xdf06b02d812e092),(1052,0x2a812007002800c804000c004),(1054,0x1fc0df06c0308144092),(1056,0x1d00d80648318184088),(1058,0xce05e02b814809c04201b809c020004),(1060,0xde06c035c19e0c9),(1062,0x1e00ef075039819c0bf),(1064,0x10007f83ac1ae0cf),(1066,11208081511),(1068,56630687998002),(1070,0xda06702b813c05a),(1072,0x3c016c0a803c80f8078036),(1074,5704458262),(1076,0x71033815c0aa049),(1078,16107839691),(1080,0xc4055026012407602c012804000c004),(1081,0x5d01fc0dc054),(1159,0xdc06d833817e0a7),(1160,0x1e00ea07301fc0e0026),(1161,0x31004e0170078020006),(1162,0x4e02100b804401e009004000c004),(1163,0x67027010806e02700f0048020004),(1164,0x1fe0ee07583781940af),(1165,0xdb06783181880c3),(1166,0xe706f03601ae0c9),(1167,0x6702b813c097),(1168,69826370822199),(1169,0xff06e036c19e0ca),(1170,0xff07583701b60cf),(1171,15906726044),(1172,0x4201b00b8050027011004800c004),(1173,0x31003601700a004e022),(1174,53881908928567),(1175,0x4c02100b004401c009004000c004),(1176,0x5d0270136097),(1177,0xec075836c1860aa),(1178,0x30a042011004800c004),(1179,0xaa04c02100b004401c00a804000c004),(1180,62129588461606),(1181,0x31204c0160070020004),(1182,0x4e02600b805801e00e004000c004),(1183,0x7683ac17a0bb),(1184,14832853164),(1185,0x3601ae0b70548280132088),(1186,0xce03e01c00dc064029),(1187,0xae03e01c00dc064019),(1188,0xde06e036c176093),(1189,0xff077035c17609f),(1190,0x6702b8138084037013805c020004),(1191,0x7f83c41dc0de),(1192,0x7f83c41bc0cf),(1193,60480320782378),(1194,0x77831c17e09e),(1195,0xf1075839c1940aa),(1196,62129789820970),(1197,0xee07583281760a3),(1198,0x1ce0d706382fc1760b7),(1199,0x12a01d00c4056022),(1200,7248601124),(1201,53881774612516),(1202,6107586565),(1203,0x1bc0db06502e813c092),(1204,6107602949),(1205,0xe706b832416e0a9),(1206,0x67031017c09e046),(1207,0x67031015c0a404f),(1208,5),(1209,3758505989),(1210,0xea05b02a00d403c),(1211,0x1fe0f1073832418c0a6),(1212,3252519),(1213,6912770084),(1214,843781),(1215,0x6e033818809e049),(1216,0xff06d835c18c096),(1217,0x5d02a0074025),(1218,0xdb06b831813e096),(1219,8523571262),(1220,0x10007f83c41ce0be),(1221,0xeb06d835c19e09a),(1222,47834460618777),(1223,5839167493),(1224,69824827506767),(1225,0x37817c0b405502700f807803b01c0070020006),(1226,8523472958),(1227,0xfe06f82fc16c0ae),(1228,16175177884),(1229,0xba03c00f807801a),(1230,8523472928),(1231,0xea06e83381960c2),(1232,0x5e02e012408e045),(1233,12214804485),(1234,0xee074039c1ae0c9),(1235,0x10007f839c1bc0cf),(1236,0x10007f839c1ae0cf),(1237,8523538494),(1238,0xff05e02ec16e09a),(1239,0xee074039c16e0a9),(1240,69826572509222),(1241,6912786470),(1242,7382818886),(1243,69826572509254),(1244,1884165),(1245,69826572312638),(1246,69825901346895),(1247,0xdb05f02ec154093),(1248,0xce06202a81380840370138078020004),(1249,14027415752),(1250,30790016860180),(1251,0x6202b8154076037),(1252,62128715800608),(1253,12818833495),(1254,0xe206f02f00f8070020),(1255,0x7f03881b00d6029),(1256,0x6e03381880ae049),(1257,0x6e035819c0ae049),(1258,8523595831),(1259,4026990597),(1260,8523538487),(1261,712709),(1262,0x1d80bc05802b414802b),(1263,14361993221),(1264,0x7703a01ce027),(1265,8523726903),(1266,0xba05401b00c403a),(1267,69824827318327),(1268,0x77039c14c047),(1269,50583642497056),(1270,0x3100500248110050018),(1271,0xe705c02dc152096),(1272,0x3fc1e00e9073832018c0af),(1273,62129789821008),(1274,0xe706b8324132096),(1275,6107619350),(1276,50583239729188),(1277,0x10007f83c41bc0cf),(1278,0xde06b8344192096),(1279,0x3781b60d7065031817409e),(1280,0x4001e20e807383401600af),(1281,0x1c00b804e026012005c02c00e004000c004),(1282,0xf1074039c15e0a3),(1283,0x3a01ce0b805b82c0152088),(1284,1663173),(1285,59380205264969),(1286,0x7902a8110078019),(1287,0xd906b0324152089),(1288,0x6702f015c0a4049),(1289,66524614680598),(1290,0xce05f82ec16e078),(1291,50583239802905),(1292,50583374045209),(1293,8120655908),(1294,0x3881b009c04c01c00dc05801e00e004000c004),(1295,0xea07301fc0f003b),(1296,0x30804c0160070020004),(1297,30788003479560),(1298,0xee073832418c0a9),(1299,3959873568),(1300,32439351353369),(1301,30790016958495),(1302,0x6e036c17e09f),(1303,0x6100e206d0260070020004),(1304,30789345812518),(1305,62129588314185),(1306,0x6701f00e005a029),(1307,0xa501b80d606202d013808402a),(1308,34088619008022),(1309,0x3b01c00dc064026),(1310,62129789829193),(1311,0xfe06f03380b005201e00e004000c004),(1312,30789345779744),(1313,34088618967085),(1314,34088618926117),(1315,50583374045257),(1316,0x312042011004800c004),(1317,62129789821001),(1318,0x5b829812c03f),(1319,7584178244),(1320,53881573171255),(1321,0xdb05e02ec15409d),(1322,8523538463),(1323,7181344845),(1324,0x55029813005802200e004000c004),(1325,0xbc05d82bc15609a),(1326,0xfe06702d8154020006),(1327,69825297080375),(1328,0x3b01c00dc064016),(1329,0xae03b01c00dc064019),(1330,0x6e036c19405f),(1331,0x6140ae053011004800c004),(1332,47833655304200),(1333,59380205199433),(1334,51682885541955),(1335,69826169856038),(1336,62129655324720),(1337,0xff073837817c0af),(1338,0xd705f02dc14c093),(1339,8523726935),(1340,69826572542039),(1341,0xbf05d02b01560a2),(1342,0x1e40ce057027010807c037019004000c004),(1343,0x7f01e00ec070019),(1344,8523571259),(1345,0x3a81bc0db067033018409a),(1346,0xf007502a00e006c),(1347,0x57029813805c02200f004000c004),(1348,53881908928562),(1349,0x38017809c04c02400b805801c00c804000c004),(1350,50583374045204),(1351,66523809259540),(1352,69826572542046),(1353,0x77819c0c4046),(1354,50033618231376),(1355,50583374045252),(1356,50583239802953),(1357,62129789829161),(1358,0x1e40ce0570270108076037019004000c004),(1359,0x1ac0ba05b02600bc03a),(1360,51682885672982),(1361,7248633924),(1362,6308986905),(1363,0xdb05e02ec154093),(1364,7315496992),(1365,69826572542025),(1366,32989107265556),(1367,0x6c03581700b60500278132088),(1368,7248076835),(1369,62128715956297),(1370,0x6702f015c0aa049),(1371,6577340471),(1372,4161232922),(1373,60480052191267),(1374,0x26007001e80c405c028),(1375,0x5501c00c8048019),(1376,0x5400e005e02e0138098048),(1377,0xbc05702a01300900450160070020004),(1378,7248601129),(1379,0x1d00b00548290110027),(1381,0x10107883ac1d20ca),(1382,69826371108919),(1383,0x3ac1bc0dd06d830c17e0ba),(1384,62129588461638),(1385,69826572509278),(1386,0x7f03c01d80eb07303701b60ca),(1387,60480052158502),(1388,62129655382057),(1389,62128984006692),(1390,0x6f82f017609f),(1391,0x6e82e8136097),(1392,32439351566374),(1393,0x3a81bc0db0670330176093),(1394,69826169856094),(1395,69825095966745),(1396,62128581582873),(1397,0x19c0ba057027813809b),(1398,0x3fc1bc0db06b832818c0ba),(1399,7584178212),(1400,60480052453449),(1401,8523726907),(1402,0xee074039c1520a3),(1403,0xff05d82dc14c096),(1404,0x7f83c41ce0de),(1405,0xd705c82dc150097),(1406,4161208349),(1407,0x7f83bc1bc0db06b833c18c0ba),(1408,34088618819613),(1409,0x19c0ae0540278124028),(1410,13758865594),(1411,46734613487686),(1412,62128111820870),(1413,0x3a81bc0db067033012e093),(1414,0xde06d830c15809c),(1415,0x3b01d60dc06d834019a0c4),(1416,0xc683f81d40a803f01740aa038),(1417,0x5e02b81480a204f),(1418,6577340435),(1419,0x71035819c0ae049),(1420,69824827285535),(1421,0x6702f015c092016),(1422,0x7f01e00ec06e01a),(1423,0xe705f02e016e0a9),(1424,0x5100d80540260120048004),(1425,0x1e20ec075836c14609e),(1426,7382818854),(1427,0x6d015c0a8053),(1428,0xeb06783181880c3),(1429,0xff077036c1ae0be),(1430,14966317166),(1431,0xeb05f02f01760a3),(1432,8523726939),(1433,0x3781ae0c906302d813c092),(1434,69826169856091),(1435,0xff075839c1bc0be),(1436,11274977317),(1437,0x3241700a9050026412c094),(1438,1269909),(1439,0x7501c40da054),(1440,0x7703ac15409c),(1441,0xeb06f036c1760ac),(1442,0x3801b80c806202f),(1443,0xd704b01fc0dc047),(1444,0x1840be05b82a014c0a2),(1445,0xfe07802d80e003f),(1446,69825095983174),(1447,0xee07582f81760a3),(1448,8523276319),(1449,0x6f01c00dc06402f),(1450,0x4001fe0ce05f02dc13c096),(1451,0x7582f81760ad),(1452,0x189026010805201c009004000c004),(1453,0x3601920b80548280132094),(1454,8120508433),(1455,0x7f83b81ce0df06b82f816e0af),(1456,4161241113),(1457,0x5d02d80fe05e),(1458,6913015815),(1459,0xe206c035819c0c404a),(1460,0x1e00ea05d02d80fe05e),(1461,8523595835),(1462,0x78037c1a20c8),(1463,0x1e20ee07582ec14609c),(1464,0xf1077039c1920c6),(1465,53882311516228),(1466,4026736659),(1467,0x39c1ae0c705b82b814e09e),(1468,0xee073831815e0a3),(1469,0xd705f02dc152099),(1470,0x1dc0e8073833815c09e),(1471,0xaa052019006802c013),(1472,0x71027013006201e00e004000c004),(1473,0x1d00d0065832418c088),(1474,0x1fe0ec075832815e0ad),(1475,0x3e01d80e006e026),(1476,0x7f03681ac05f),(1477,483369),(1478,0x5b02a00f2039),(1479,0x1fe0e8073833c1920a6),(1480,0x1780b6052027012807e03a0170048020006),(1481,6912884786),(1482,0x296042011004800c004),(1483,15435849812),(1484,0x7301500a4032),(1485,83570937470998),(1486,5704925261),(1487,56628607336493),(1488,0x37815809c03e01c00dc06401e00c0048020006),(1489,0x31007002f017009c04c02400b8020006),(1490,58830784667689),(1491,6577340475),(1492,0x7f83bc0c6054),(1493,50033483989069),(1494,0xff07782e80c603a),(1495,770065),(1496,0xfe05d02d80fc03f),(1497,13422698503),(1498,0x5402600b003801800a8048020004),(1499,0xb604c02100ec05802200d804000c004),(1500,0x5e02e006402e015),(1501,7181320242),(1502,0xfe04e02600fc07602c00e004000c004),(1503,0x1fc0de06b02700b004801e00e004000c004),(1504,0x30805400e006002a012),(1505,58830784970802),(1506,0x7f01d80e006e016),(1507,62126568210473),(1508,0x3e01d80dc052026),(1509,6107602964),(1510,50033483989017),(1511,0xf007503200d4051),(1512,62129789599785),(1513,2679109),(1514,0x6702a814c09c0370138078020004),(1515,0xd705f02e016e099),(1517,51682751389769),(1518,51683154042953),(1519,0x28a04e0170078020006),(1520,32439351525396),(1521,0xdb05e02ec15e09d),(1522,53882177216562),(1523,58829979541554),(1524,0xde06c035c16e099),(1525,0xbf05602ac14409b),(1526,0x3801b40d404c0160070020004),(1527,59927544922157),(1528,0x3801780b804c024011c05c02c00e004000c004),(1529,0x31a05b029808800c004),(1530,6107603017),(1531,0x30a055029808800c004),(1532,13691756731),(1533,0xeb05e02ec15a09a),(1534,0x31205d02a80b0020004),(1535,0x7f01e00ec06402a),(1536,0x7502600d4016),(1537,7248314409),(1538,66524480495657),(1539,0x31205400e006002a012),(1540,11274977339),(1541,0x6e035818809a02a),(1542,7584202829),(1543,58830784970811),(1544,4161200166),(1545,46733002686493),(1546,46733204062237),(1547,6308929565),(1548,34088887451679),(1549,3959881759),(1551,50583239729177),(1552,0x7503580c6056),(1553,59379332751396),(1554,88514847277112),(1555,0xc6819c0900380148090046018),(1556,8523579471),(1557,6174711827),(1558,0xaa04e01700b004401e00e004000c004),(1559,0xaa04e01700b003c01c00a004000c004),(1560,0x9b01f00f0076032),(1561,0xea06b01c40da056),(1562,45084607799346),(1563,0x3801780b8055026012008e02e016004000c004),(1564,15704457315),(1565,0xe605b01fc0dc066),(1566,46734747705364),(1567,6912884791),(1568,13355565159),(1569,0x7f03580fc053),(1570,0xe706b832416e099),(1571,11274756136),(1572,4161232921),(1573,3758465044),(1574,0xe205101c00dc06002e016007000c004),(1575,0x312055029808800c004),(1576,0x5b02600f2039),(1577,8523309081),(1578,69824827531286),(1579,0xee073835c1920a6),(1580,0x29604e0170078020006),(1581,0x2e015409c02e016008803c01c009004000c004),(1582,0xf1077039c1ae0c9),(1583,46734143701000),(1584,0x1fc0f107503a41bc0dc06d81f80f2067),(1585,61028734484559),(1586,51682885197843),(1587,0xde06e036c17609d),(1588,0xea07301fc0f006f),(1589,51682885148691),(1590,0x4580bc05702300d803c018),(1591,0x6140fe06f0358078020006),(1592,0x22805400e006c030015),(1593,0x1fe0d7063030c15c096),(1594,0x3581900b8054026412c094),(1595,0x2ba04c0160070020004),(1596,0x31205a00f0070036012),(1597,0x6200be05701f80b8020006),(1598,0xf007301fc0de054),(1599,0xff077839c13c097),(1602,0xfe06f03580b005201e00e004000c004),(1603,0xff07382e016e0af),(1604,3758432263),(1605,0xee073831816e0af),(1606,6308864032),(1607,0x6e036c19409f),(1608,0x5e02d814807601d),(1609,62128715800605),(1610,62128715956301),(1611,5839167517),(1613,62126568202281),(1614,0x2020ee07583781b60ca),(1615,0x7f02d015407c03c01d80e0020006),(1616,0x310056027012008e042),(1617,0x5502700b805802500f004000c004),(1618,51682885673030),(1619,0x1b00b804f026412c088),(1620,0x38814405c02c00f007000c004),(1621,59930027982904),(1622,6308470805),(1623,51682885574723),(1624,0x6340d6063011004800c004),(1625,62129789575237),(1626,62129655324713),(1627,0xd606702b813c056),(1628,0xdb05f02ec15409f),(1629,60480052076579),(1630,0x1d40c205102480e2029),(1631,34088618950681),(1632,0x1d80eb06d83341760a3),(1633,0x6e03381780ae046),(1634,53881573171219),(1635,0x1e00ee073832018c0a8),(1636,62128111853609),(1637,69826572542014),(1638,5839142919),(1639,69826572066863),(1640,69826572148783),(1641,7584202769),(1642,0x7f02f815409e049),(1644,0xea07301fc0e205e),(1645,7584178217),(1646,0x312052019004800c004),(1647,47834460659737),(1648,46733271121945),(1649,0x7101f00f007002f),(1650,0x2100500248110050018),(1651,0x9501a807c03c01d80c805c025),(1652,0x5e02e016c0aa01a),(1653,69826371084367),(1655,0x1d40cc0658308144092),(1656,0xf107583a01ce0a6),(1657,0x3fc1de0e706b82dc14e09f),(1658,32989107093523),(1659,32989107134483),(1660,0x3801b80c805e016),(1661,884741),(1662,0xf1077839c13c097),(1663,0x6b03101700aa049016004000c004),(1664,0xff073835c19e0be),(1665,8523595807),(1666,0x5f026011c07e02e0160070020004),(1667,671779),(1668,0x3e01c00b4052008),(1669,0xff05e02ec16e0aa),(1670,54429852565540),(1671,59377654890532),(1672,0xc281380700370190058020006),(1673,0x5f02ec15a09a),(1674,0x6200fe03e0188084020006),(1675,6107602969),(1676,0xfe06702b813c07e),(1677,0x7f02e80fc03d),(1678,14966595740),(1680,0x5502280b004401c009004000c004),(1681,0xce05b02b813c036),(1682,0xfe06702f015c08c02900c804000c004),(1683,0x10007f83ac1ce0be),(1684,0xee073835c1860a6),(1685,0x5f02dc12c027),(1686,0x7101c00a404c024),(1687,0x61021004c02400e005802800c8050020004),(1688,0x185031804800c004),(1689,0x28e04c0160070020004),(1690,0x8003b01b803d),(1691,0xf1077039c16e0a9),(1692,0x6b033818805e029),(1693,7248560169),(1694,0x7f83c41d60be),(1695,50582903824409),(1696,0xf1075839c1ae0c9),(1697,0xba05502280e0064024),(1698,0x6302a814804a014),(1699,0x5502900c804a014),(1700,0x1fe0ef073835c16e097),(1701,0x7f01c00dc064026),(1702,0xee074039c15e0a9),(1703,0x7f01c00dc06402f),(1704,3758506029),(1705,0xff07703781760b7),(1706,0xff05e02ec15e0aa),(1707,0xe706b831c144092),(1708,8523726927),(1709,8523751503),(1710,0x7103701700a003f),(1711,0xff07883a41bc0be),(1712,0xde06b8324132096),(1713,47834460561437),(1714,0x5702a80f807001d),(1715,47834460725325),(1716,0x7802fc1620ac),(1717,0x7902a80f0064019),(1718,0x3bc1d60de06d82f817609f),(1719,0x5e02b814806e01f),(1720,0xff075836c19e0be),(1721,0x29405a0270130096045),(1722,0x1fe0b7054829813e099),(1723,1040415),(1724,0x5c02a813008802c011004000c004),(1726,0x7f83c41ce0be),(1727,0xe606d01980ba055),(1728,0x3b81ce0c605b02b81500a2),(1731,0xec07583701b60cf),(1732,0x1fe0e706783241520a6),(1733,5838921759),(1734,0xff07582ec15e09a),(1735,0x1dc0e8073831815e0a9),(1736,0x6e03381880be04f),(1737,32989107339299),(1738,0xeb05f02ec15e09a),(1739,0x1980ae04f02380b8050027011004800c004),(1740,47834460635158),(1741,0x550290110066025),(1742,0xff067030c17e0b7),(1744,0x7f83c41bc0be),(1746,0x10007f83b81760b7),(1747,0x38814406202c00f007000c004),(1748,0x614210067024811005002200c004800c004),(1749,37387153735700),(1750,0x5d01c00c803a014),(1751,0xbe05b82bc152096),(1752,0x7f83c417c0af),(1754,0x1dc0e706302fc16e097),(1755,0xeb06f03701b60c3),(1756,69826572542011),(1757,62129655504975),(1758,0x19c09c04201f00e006e03200f0048020004),(1759,69825901084719),(1760,8523669551),(1762,10402381883),(1763,0xc401fc07c03c01c00c4020006),(1764,0xbe05d829c14609a),(1765,0x1b00a004c8250110017),(1766,0xe906f035c1920c5),(1767,0x5e02b814807e01f),(1768,0xf007503580ac044),(1769,32989107380244),(1771,7181205540),(1773,0x6b01fc0f005f),(1774,8523571255),(1775,0x1e00e606401c00ae047),(1776,0xfe07803580e005f),(1777,0xe606b01fc0cc05f),(1778,0xfe05401f80c4044),(1780,0x6f036c1b00d7065031817409c),(1781,0x6b02e80a603a),(1782,0xd605b02600f005e),(1783,0x7503980c6054),(1784,0x7803580e0053),(1785,0xf005d02600e003e),(1786,0xe605d02600cc03e),(1787,60480321019942),(1788,0xff06702fc16e0a3),(1789,0xff06702fc1760a3),(1791,0x3fc1be0db06182fc17609e),(1792,0x7603ac17e0af),(1793,0xba04c00f0074032),(1796,0xfe07803a80fc044),(1798,0x4001d80dc06d832817e0bb),(1802,0x6b033815c0aa032),(1805,1491001),(1809,0x3f817406e02f00f0070014),(1810,0x3c019c0c2057028813c070),(1811,0xea05d02a008803a),(1813,46734143463449),(1814,0xce05702380dc05c02200f005c020004),(1817,0xcf05f82e816c09e),(1818,0xf007503580b8044),(1819,0x37c1b80db05d82b813c093),(1820,0x7f02e815007e),(1821,0xec075832817e0af),(1822,0xf206701f00dc064029),(1823,0x1fc0ba03f00f0070014),(1824,0xfe07803b01d60e606f83741b60ae),(1825,0x6702fc15c097),(1828,0xfe07803b01d60e606d82fc1760ad),(1829,0xea05d01fc0d403f),(1830,0xff06d83601ae0c6),(1834,0xe705f02dc15e096),(1835,0x5b01e0076033),(1836,0xea06b02e80fe06a),(1838,46734747664413),(1840,0x1dc0ec075833814609e),(1841,0xba05b01fc07e03a),(1843,0xf007503980fe05e),(1845,0xff073831815e0a9),(1846,0x35819c0be05b82a413c09b),(1848,0xdb061028813e09b),(1849,0x3f81e00ec07583981b80db06b833018409f),(1850,0xad05502a414c0a3),(1852,0x5b015007e03b),(1853,0xf005b01c007e03b),(1854,0xe605b01e0076029),(1855,46734747664409),(1856,0x36c1840ba055828813a09b),(1857,0x1cc0d606401780a8052),(1858,62129789599789),(1859,0x2d81600a90530290130088),(1860,0xd605d01fc0be03a),(1862,0x7f03580f005f),(1863,0xe605d01fc0cc03f),(1864,0x610288136097),(1866,0x62009c03f017005c020006),(1867,69826572509243),(1868,0xe605b019807e03b),(1869,0x7302a00cc03b),(1871,0x3f81e00ec075839819c0ca),(1873,0x3a816c07f03500f0070020),(1875,69826169856087),(1876,0xeb05f02ec14609a),(1877,0xe605b01fc0cc03f),(1880,0xf005b02a00d6036),(1881,0xf005b02a00d6033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready1 : fits4 (runProg 6 (evenMask 217) (yy_bank0,get4 yy_bank0 0) yy_prog1).1 yy_delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank1 : Store4 := carry4 6 yy_s2108728 yy_delta1
set_option maxRecDepth 65536 in
private def yy_prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f1c6608c611219 0xdf458689411292 0x24045fc865f06fe 0x21c212cc05d0212) (w 0x21bc47183e90aee 0x185446a883b1006 0x227c5cf88c51436 0x243419a82df180a)) (q (w 0x17412c88c506da 0x17608489010b8e 0x9665fb8cc51269 0x29406542ab9442) (w 0x88232fc2f907d3 0x2c4439b46c989de 0x21bc48381e50d5a 0x379424d833d1006))) (q (q (w 0x243444f85c71a76 0x1ec41c18a3483cb 0xfbc0f2861f0d92 0x37940ea8d3b0936) (w 0x20ec401886f0d6a 0x305c48085c703f6 0x227c19e858311c6 0x424486805d0c36)) (q (w 0xfe20f2c1091c72 0x31c6d446c997be 0x73c5fb85170182 0x9e451087370e62) (w 0x258c5058c1717b6 0x200c43788e307ea 0x160c48085c71076 0x185446a821300ba)))) (q (q (q (w 0x21c202ec10903ca 0x2212084c96303ae 0x17920f2c8771d2e 0x6ec57247b185e6) (w 0x240c0dd86f88f8f 0x5a4433883311fa 0x14764dd851c8377 0x22dc1c88abb159a)) (q (w 0x334c40c88bd1142 0x1ccc4b9882d15e6 0xa4c7008315066a 0x13342ae86b106d2) (w 0xa2c5a0863f0cca 0x18640e08225045a 0x250432e82690afe 0xb7c29b422580ba))) (q (q (w 0x882116c38b06de 0x250432e857d1c92 0x8b611688c08a6f 0x8fc1b782df17fd) (w 0x19943378b41117a 0x18fc26686b08abb 0x197415482cd1682 0x2c946f186fe8553)) (q (w 0x1b6407682290706 0xfc15782111c82 0x111c30b861903c2 0x14dc4a0865d00ee) (w 0x7cc28e403f80ba 0x2c941c88abb159a 0x206445e88b71142 0x25cc076ccd315e6))))) (q (q (q (q (w 0x8cc18f83430e66 0xaa41298291007e 0x13429b822d0aba 0x9a42bf86170c32) (w 0x89402e89410cba 0x313c6e382be807f 0xb7c0e586e1039e 0x23042e383350716)) (q (w 0x1fec41988fd11be 0x8b62ae821190ce 0x22f2223c1e11361 0x844116844715e6) (w 0x3b228ec04d0466 0xd0c3998973045a 0xa1c108851d063e 0x89401f836d06fa))) (q (q (w 0x18644a0857f04d2 0x228201fc05d0c2e 0x1672076caf313c6 0x8b62e3866f03f6) (w 0x147633786bf09ae 0xbe405c8c3102e9 0x22f419a836f05be 0x18d4529455d9d1e)) (q (w 0xdbc460459d8282 0xe4450942118422 0x1c640fa841901be 0x28843a9878d126a) (w 0x124c55884b307a2 0x26c44db8271052e 0x334c36086bf16ca 0x19bc2f18025087a)))) (q (q (q (w 0x10e430c82130b8e 0x309231ac05d0c2e 0x22f42ae833506de 0x167410886351d1e) (w 0x1bcc3218927029e 0x157601f805d0e2e 0x2b54108847f17f1 0xfc02e86ef0d63)) (q (w 0xcd464f482d8aba 0x20ac46d8e8f117a 0x163c566487190be 0x2bcc29d88a11172) (w 0x19bc0268343045a 0xa2c14382329377 0x66c29d85b2850f 0x5c40058b5b1676))) (q (q (w 0xa1c1c0816d02ce 0x2fe443889bb088e 0x361c56a886d08fe 0x185c30c804d0a8a) (w 0x20b42ae836d007e 0x2e2ae86ef00ba 0x14dc01fcaf31185 0x242447f866f0de6)) (q (w 0x167401f416d80ba 0x1c5c0b689270afe 0x2c48488ff0cde 0xf943e5417180ba) (w 0x33045878107089a 0x1dc5fc857d08fe 0xfe337803e850f 0x5c401f893f050d)))))) (q (q (q (q (q (w 0x185c00588ff1212 0x1f24474400b80ba 0x135c27984c51092 0x5c628e822d0c8a) (w 0x305c37f83931951 0x23a42c787c90f9e 0x14ec145c7c711ba 0xdc4be8cd302e2)) (q (w 0x1340b48439164a 0x5c610984390376 0x304c1c0c6df0a29 0x178c2d084478192) (w 0xcd43228c2b149e 0x217c41588fb11b6 0x15f44a0826902e2 0x10e40dd86f30ad6))) (q (q (w 0x9414541718426 0x178c29d80370126 0x10e428e8b250d7e 0x15ac4a082690517) (w 0x5643e38ea28a3b 0x144029828b06f6 0xd0c18f8b650c6a 0x71c4d881e10466)) (q (w 0x13436082bd0bc6 0x1c5c0b8864302d2 0x10e4005871b0376 0x17430c82130c2e) (w 0x14ec5f48c3a80a3 0x14437c85831bc6 0x17400581690c2e 0x2fe432288be80a3)))) (q (q (q (w 0x20f2029c57d0a3a 0xf9415e835f08ae 0x383408385670ac2 0x135c43684eb0d86) (w 0x1dc0b486ab045a 0x5665fc89b7080a 0x3441c182290fa9 0x23a42c78c550dfe)) (q (w 0x237445f81590a76 0x14c3e38169009a 0x78401b8cd315e6 0x5a421c81bb164a) (w 0x2c38d8213009a 0x1c5c02886190c2e 0x14e02886ef00ba 0x14ec5f48eab078d))) (q (q (w 0x1be42c18de30b72 0x23ec19a86450d7e 0x6ec028836d00a6 0x185c21c86190426) (w 0x17400581690e36 0x3a345f484aa80a3 0x23fc57280630b06 0x14e028800b120a)) (q (w 0x14c29d8ddb1ccd 0x17430b800b00a2 0x37a40a480808017 0x21b427984c50ad2) (w 0x1464db822d080a 0x2992029ca7711ad 0x5663a08a9108d2 0x25842d080e118a9))))) (q (q (q (q (w 0xaa4129805082e3 0x107c2bf89410afa 0x39d4028422d80ee 0x25042be822d0502) (w 0x84433788550afe 0x185c03b841f0a6e 0x14c2028c05d0c32 0x17430b805108a6)) (q (w 0x168c2ac8e9e80a3 0x3a1a028c05d00a2 0x250430c86d90552 0x185c03b841f0afe) (w 0x784596805d0a6e 0x19bc028845b1362 0x185c11285370422 0x2a9a028c00b00ba))) (q (q (w 0xce443b421184aa 0x286462988b8844b 0x8b462988b6845b 0x1442b5853703ca) (w 0x1fe2028c00b00ba 0x7962b18451016a 0x22dc11280c71c45 0x2cb40f2422590ee)) (q (w 0x19bc23f8e7317f2 0x1c5c37986b115aa 0x185c03b841f00a2 0x15dc28c41e580ba) (w 0xddc39085a10e6e 0x13ec27e81cf03ae 0xb7c37081cb05f2 0x237c4608339018e)))) (q (q (q (w 0x219c3fd8833110a 0x22e42c78224845b 0x1ac45fc866f15e6 0x89638b86f306da) (w 0x11fc58784eb1d3d 0x1440f282250517 0x17430b800b00ee 0xfdc3978d2e80a3)) (q (w 0x3c28c8c4f17ee 0x236c13480c7142e 0x20ac42f856b1282 0x79644083390fe6) (w 0x314c3798bf91179 0x9dc61642258e2e 0x28a46ad8d6b157e 0xce416f839f19a2))) (q (q (w 0x79414582248553 0x186410980511102 0x2c02e86170872 0x1f1c441405180ee) (w 0x33643c783da844b 0x31c50b800f189e 0x1f1c46e428b8672 0x26dc112828b06bf)) (q (w 0x6ec4be8cd316ca 0x1682145c21302d2 0x293c1edc6df1826 0xce450b8aef1856) (w 0x23f444088fb11b6 0x15ac145885f1056 0x2c30b84390c32 0x107e02e80510e36))))))) (q (q (q (q (q (q (w 0xfbc66c830d09a9 0x1f7467b835f141a 0x26dc4d882250672 0x5a44be8cd316ca) (w 0x10e40dd42258376 0x1c5c69a82248377 0x56447d42258872 0x5a420f822511fa)) (q (w 0x84c30b80510e36 0x146005805d0c32 0x197438d828b03c9 0x566109856b1282) (w 0x8b40f2c93f0b39 0x171c21c8159124e 0x185c30c800b00a2 0x5c40fa422580ba))) (q (q (w 0x1e4c3b583f90832 0x16439d83d10f16 0x73c0eb829709be 0x32cc5b289b71362) (w 0x10f466986c10d7e 0x19bc2e3897d12c2 0x249c0a7822502e3 0x10e402886430426)) (q (w 0x89602e86190c2e 0x23720ddc5c70375 0xa2c2bc85b515ca 0x171c10981710d7e) (w 0x84c11281bb02d2 0x10e400580510c86 0x5c602e86190c2e 0x3c15481e51179)))) (q (q (q (w 0x1fcc415885f018e 0x236c493833911fa 0x185c21c805102b2 0x2c440805d0c32) (w 0x1dbc1ad415982e2 0x124c3a48ccf1ae6 0x1b043a08a910df6 0x5a447d85e10d7e)) (q (w 0x20ac47e81590e36 0x1514028864302e2 0x13dc5d3405180ba 0x5b4143803e82b3) (w 0x242447f86170e2e 0x17820b6c05d00a2 0x7920b8c9610b42 0xfc0ddc9270afe))) (q (q (w 0x171c0b8403f9212 0x17401f816c82e3 0x304a01fc05111fe 0x30ac1ed416d8dbe) (w 0xccc1818961142e 0x20dc2b588e103cb 0x11a43a0422590d6 0x19bc2c18561045b)) (q (w 0x191411288fe850f 0xa1c5724225920a 0xfc112890511fe 0x144484800b110e) (w 0x2e54238400b80ba 0x1463278d78807f 0x286c2d08171039e 0x30ac13488c5182a))))) (q (q (q (q (w 0x21bc2b589410a6e 0x242c480883b1006 0x101429d845e844b 0x24d404483dd11de) (w 0x35e4510850d0f2a 0x16840b881cf0c9e 0x305450d80c1173e 0x2fe44628e3f05be)) (q (w 0x2b54234886d08fe 0x151411286f306da 0x171c41d880310de 0x238c48589010c3e) (w 0x20e44714225809a 0x10e410982251112 0x89641d880310de 0x238c143c0c10b41))) (q (q (w 0x53c462836f1c7e 0x249c0dd85e3087a 0xcd40fd82250c86 0x24042e3883b10de) (w 0x22cc6c588ee83f7 0x8cc22f83430a76 0x2fc41c8889009a 0x200c43784390426)) (q (w 0x362c0fa42259076 0x238a119c7530e32 0xaf41618405044a 0x135c26f86c115a2) (w 0x71c0e781d703c2 0x178c59286bf07ce 0x19143338335149e 0x186438b81fb120e)))) (q (q (q (w 0x174485890d0c2e 0x2e00589010b8e 0xbec5fb85df0a2d 0x22449a405d801e) (w 0x193c02e8a208113 0x2c9414b86c080bb 0x2fac2b441fb8ce6 0x443f842258e0e)) (q (w 0xa2e1d78dfb002a 0x1f0a154c5a50e15 0x32dc0b987f1156a 0x11642c18dff0022) (w 0xc361d782a90e16 0xd6e58d8aa111b5 0xd7e005868d0f21 0x443d78b8b005d))) (q (q (w 0xa04147402f9c76 0x16ac01785590de6 0x1c5422c870b0e1a 0x2c346806706be) (w 0x13bc4a0841c805f 0x186c03b800b0e2a 0x2c8c53d428f805e 0x250469e863b145a)) (q (w 0x2c346802f051e 0xebc591830c805f 0x34f438a868d075a 0xa3e01786150016) (w 0x77a1afc7150015 0x1a3438541df890e 0xb4c27886d487b7 0x29ea20ec9410afa)))))) (q (q (q (q (q (w 0x1074379863b0502 0x1c2c38685ab1646 0x2c346835f08b2 0xbe147802f0c2a) (w 0x2792140ce810295 0xba147c8bd0b8e 0x2d3c03f402f8caa 0x114416d441f875a)) (q (w 0x16940cc81950ad2 0x1b843ee8a8685b7 0xb7c19a836f1836 0x115e1d8870c88a7) (w 0xb6c107445b8d36 0xaa422c8d5f0d36 0x33c245420f8b4a 0x1bcc5828561145a))) (q (q (w 0x1c2c6af86c70d36 0x33fc45b445f88b2 0x206442588bf116a 0x5454144c58fbe) (w 0x26c14844d595d6 0x122c00d82670de2 0x250426a81950ad2 0x357c34d857f0afa)) (q (w 0x250433084590e16 0x2bc4463426788be 0x131226ac8db11ae 0x250413482d304ce) (w 0xbc38d845f0ad6 0x1316005835f0c36 0x5465b8af10f85 0x1a6c0b980130022)))) (q (q (q (w 0x198420e44eb8cca 0x37ac508441d9282 0x13be45e88b9116a 0x1fac4128bdb0211) (w 0xafa084cbaf11ae 0x2c1427886d5057a 0x24ba278c3830de6 0x3a0c35681cf0a06)) (q (w 0x1784505814f07e6 0x13c432189990bc6 0x32bc1ad803512e2 0x13c62778baf0212) (w 0x2a5c28ec8011435 0x1f8c40e88c71192 0x13c62778baf09e2 0x91405681530961))) (q (q (w 0xb7c1a883530dc2 0xd41c186f306da 0x15ec3568c76815b 0x1784505814f0932) (w 0x25c405686431332 0x2ebc0848caf06b6 0x231c0ac88c8815b 0x42405684f08213)) (q (w 0x13ac20e870d09de 0x160c2d485ab0f76 0x151430d820f098a 0x2c1af802f0e36) (w 0x357c34d8e42815b 0x54e154845108b2 0x25bc69c8cbb1859 0x37ac4468d6502ee))))) (q (q (q (q (w 0x22fc45c87af116e 0x1f7c40c88bd1096 0x2e2c44c435b866a 0xe0c133835a883b) (w 0x357c332869b0d96 0x9a430a871b0e16 0x54c017845f1282 0x2c1af8951015a)) (q (w 0x235c3da889284cf 0x2a24604435b85be 0x280a1adc2df06b6 0x193469c80290a22) (w 0x389c60b8a5712de 0x22dc6f5828f111a 0x206445e88bf1172 0xcd45d7871b0fbe))) (q (q (w 0x169438d86b506b6 0x10e430a82670b06 0x2b6005802f015a 0x99e2fc83010dc1) (w 0x83a147c0190915 0x1c2a0a9c5a502a6 0x357c1d7845909d6 0x2c1af8153015a)) (q (w 0x1164008807a841f 0xe0c1d683ab075e 0x83c30a800b1abe 0xc3203dc0ad06be) (w 0x13ac39f870d0026 0x16ac2d48153015a 0x83e005835f00f6 0xa45ac85111745)))) (q (q (q (w 0x25bc5ce82e307de 0x13dc391897b00ca 0x226447481d5182e 0x23ec41787f711ba) (w 0x19619a8baf0e36 0x34e45d286571405 0x20944498a57182e 0xc3647388d70fd6)) (q (w 0x25ec0d584931585 0x2ce42df85bd0d5a 0x1e7c356893a86b7 0x16fc2de815504fe) (w 0x295c27b8a8d12de 0xd6e4ed8baf06b6 0x13dc1498c370a49 0x236c0b986ad14ae))) (q (q (w 0xc344ed835b1056 0x350c187430d975e 0x2c0c0ea87f1003e 0x1cfc71b8013002a) (w 0x16ac2d4830d0ad6 0x1c6c2c18065066a 0x83c21c86150d6a 0x54c056802f00f6)) (q (w 0x213a017c00b06be 0x22b2032c85f081e 0x237447488bf138e 0x2b622c83e080f7) (w 0xf6a107c3b30762 0x2944461430d8e2a 0x171c47688e109ee 0x22c40a9835b91fe)))))))) (q (q (q (q (q (q (q (w 0x54e0058715041e 0x54a1afc6551c01 0x36c438e4153805e 0xbc00581531abe) (w 0xeb41d780ac82a7 0x36c2056c7150e1e 0x2b438e83db875a 0xbe005802f02a6)) (q (w 0x22dc0f58b871149 0x54e2518568815b 0x94a0f5c47700d9 0x7660ec81c5044e) (w 0x393449884211505 0x1abc389422788a2 0x37c452888ae84a7 0x158c0c98450881f))) (q (q (w 0x117e1728a9c88b3 0x11444aa8aff123d 0xae638782b905b6 0x2d9a16dc4851035) (w 0x109472644778b9e 0x15a425185628963 0x2bfa251c0b51616 0x2c5c45f44c589a2)) (q (w 0x22f446088b51172 0x21404186ae89d7 0xaae12282aa89df 0x13c64818bd11131) (w 0xc43c188010fe1 0x32dc50d82cf0f4a 0x14de1618c2c859f 0x71c1a882bd13b9)))) (q (q (q (w 0xb7c50d836f057e 0x22dc42c88b88abb 0xe14691459d917a 0x22ac42c88a68c37) (w 0x18d62ce8e79070a 0x2dca32bc2e31511 0x398414046618932 0x28b431d847f049e)) (q (w 0x32742b18db7124a 0x1c2c38986e50dc6 0xb3c3d7424f8016 0x1c3c1d98df90022) (w 0xa540bc87728503 0x16f2167c3c5078e 0x17cc05f84df097a 0x5dc59281f103e6))) (q (q (w 0x22dc5d687af1142 0x206445e88c11096 0xd4a355c6650fbe 0x157435546b18c6a) (w 0x1c3c1c18acf0502 0x1bb437882690572 0x185c2b589410dca 0x2c35286a3005e)) (q (w 0x28b40c982288503 0xc7438286f28453 0xadc008891f0ff2 0x11642ce42298452) (w 0x76403e44598f5e 0x4ee09d814500da 0x1c3a0ecc61b1571 0x764516813b0dce))))) (q (q (q (q (w 0x18dc114873308b2 0x1584092847f0c66 0x185c14085631b6e 0x93c35286a3005e) (w 0x4ee01786190016 0x2c9461583ef1251 0x2bbc0fd8303039e 0x22dc45f86670c8a)) (q (w 0x1f7c40c88bd1182 0x8a6333874083b3 0x22fc45c880115dd 0x2064460884b116e) (w 0xa1c46e4281804e 0xecc3894459905e 0x30ac60981708abb 0x212c45b88bf0c8a))) (q (q (w 0x186e40c88bd1182 0x1c4a03dc71b00f5 0x2c2c07e46338762 0x89e22882270a76) (w 0x236c46b87cd15a1 0x143c052824502f2 0x2e9c207835106a6 0x286c17c815508b2)) (q (w 0x11661e387a70e36 0x1162355c0851c65 0x22ba22cc02706de 0xafc22c82c3168a) (w 0x1ccc31a8e35066a 0x18d639986b088b3 0x115430d851105f1 0xcd43998635116e)))) (q (q (q (w 0x25342c885268c37 0x7ec49c896f017e 0x19141f786671576 0x22fc45088b91bd6) (w 0x22f4460884b116e 0x2fe013871b1032 0x23aa31ac22911b5 0x1d04358c8e70cce)) (q (w 0x9b431546c791d6 0x293c5778667017e 0x22f446088bf0c8a 0x8a445540bf8e36) (w 0x1b1c31a8a8905ca 0x2fc38d807b081e 0x9b619588ac80f7 0x286c315caef1181))) (q (q (w 0x98c0e281c71802 0xc4c498803d00ce 0x114407a80d101f2 0x7ec0e7892a84c7) (w 0x1ab4577893917fa 0x22dc45f81d90c8a 0x1f7c45e88c11096 0xb0c60d8ca28627)) (q (w 0xcd450d8a4312de 0x237447482bf09ee 0x23ec431882f0fee 0x1b2e16f871b1206) (w 0x37c431a84f70d8d 0x98c18986cb174e 0x185c17f8633019e 0x1864109813b0e36)))))) (q (q (q (q (q (w 0x1c4c5168383005e 0x1b942b084690ac6 0x122a131c00b0e16 0x2d40348b330842) (w 0x2fa05ac4511262 0x1aac05a861b06de 0x1584092846904c6 0x1c4c3728a2d0ac6)) (q (w 0x185c09d800b0e16 0x219444240bf805e 0x1b9415c426391be 0x237428e88e88573) (w 0xc4e0138863105e 0x114a28ecdf1174d 0x2b4425c861b880e 0x208446b8635164a))) (q (q (w 0xdbc17c850f11b6 0x1c6c16f8ba7066a 0xc4c28e8cd3004e 0xae471a871b03b2) (w 0x185c09d800b0ad6 0x199401786190426 0x98a0ecc2ff017e 0x3d40688c010e82)) (q (w 0x1b342b0846908a2 0x1584266884d0d5e 0x186430b81d90ac6 0x4ec05f84ef0cca) (w 0x131411341d9805e 0x38d422c8280844f 0x15ac2be857f044e 0x2fc27786170016)))) (q (q (q (w 0xa060ec802f0276 0x11a426680b500f5 0x76414085630ac2 0x4ec05f84ef0c2e) (w 0x6b4441407b805e 0x23a44a38882816b 0x4ee266848a817f 0x76645b886510ed)) (q (w 0x56644881591125 0xa0644b88990b9e 0x23f46f88c0f1205 0xc4e2c0800a8573) (w 0x11da22cc0e1060d 0xc4c28ec56108d2 0x93c482864511fe 0x93e017807b1212))) (q (q (w 0x3122189c0c9050d 0x221c4588581870a 0x230c22880f301f6 0x18d6017861700f6) (w 0x1b1e6db8e710ac5 0x18d44768a8911c1 0x23fc2e388c305be 0x2c35286a307c2)) (q (w 0x221a31ac07b049e 0x20dc22880f503ca 0x30ac5ca41e590d6 0x256420b8d73048a) (w 0xfbc1fb8ad108ee 0x1ffc0f288ed1c6a 0x191447f8617106e 0x2424470856b120a))))) (q (q (q (q (w 0xd6a0f2c545005e 0x185c0f288b1044e 0x2c12784ef0cca 0x230c31a857f0afa) (w 0x23fc28e807b005e 0x18d448489050c8a 0x15a203dc07b005e 0x21320f2c56115be)) (q (w 0x25441f04227898a 0x1c2c113870e849f 0x237433c88e2844f 0x1146413889286b7) (w 0xeea277ce9b1179 0xfd446a43bb9c02 0x199c483451d91c6 0xfd4468461782d2))) (q (q (w 0x1b2e2f0863591be 0x273a366cc4d15b1 0x315447446d58c8a 0x191454d46d991ba) (w 0x224c66d88e88ddb 0x1bc61d98cb68ddf 0xca6172832914c5 0x3382382c6ab0e25)) (q (w 0x299a391c36f05be 0xca445247538a06 0x1f623b9c8d710f6 0x1c6c3704791880a) (w 0x23ec52588cc8f3f 0x2fb40b847b591fa 0xe6406547c7973e 0x73c3a9874b0eee)))) (q (q (q (w 0xb7c19a8c05173e 0xe662818a1b06de 0x1f2e16f8a8911d9 0x83e38a820f1b41) (w 0x37da3e7c71b1511 0x1c6433ec67d03e6 0x2e745cf896f1442 0x1a1437f47d98b9e)) (q (w 0x1e6c04447e38726 0x73c14380591442 0x30427b8b9d173e 0x20dc32281708113) (w 0xa1e48488ff10d6 0xf74292858d08e9 0x209e33889129037 0x20b633984070be9))) (q (q (w 0x7be33981ef0be9 0x164441ec1a50b7d 0x24e420b861a9093 0x236c46e8def15a2) (w 0xdbc41088530fce 0x110449a461b866a 0x193c6168a210ce2 0x11065cf8171039e)) (q (w 0x209442b87eb105a 0xdbc17c80c90182 0x286c19a8c1b05be 0x21661c48c18909b) (w 0x9e452085b90d89 0x7bc49a427184e2 0x21c649d8a211226 0x120a247c48f1ae5))))))) (q (q (q (q (q (q (w 0xd2c1b34483810e 0x224e1058b7686cf 0x36da06cc33701b1 0x17ac30b4929959e) (w 0x107e352841e8c2f 0x2bf2495c4fd16fd 0x183c2a0493f866a 0x251e2d28aec8a83)) (q (w 0x7ba4bdc57f18cd 0x20c40341ef8ba6 0x26663548b5e900f 0x2c823c0c0210f01) (w 0x24468a49b199f6 0x1f0637a87c09377 0x2efa400c0271001 0x2ebc54549cf8cfe))) (q (q (w 0x264e260899293bb 0x20e2014c98f0051 0x194402e48398666 0xde01b845280bb) (w 0x36f2229ccfb1439 0x279618380e301c2 0x190470084a50911 0x25c30680b10562)) (q (w 0x349c4d4870b0b5e 0x185a4d4c69d0552 0xb8c49546178d6a 0x201e0ce88069257) (w 0x1e024ccc3b11331 0x75c4b04781811e 0x32428a4a1d8ca2 0x287449d8bfd146b)))) (q (q (q (w 0x15e428a4a41973a 0xe2455c4a518192 0x299628086e094c7 0x1142533cc2b02e1) (w 0x4c3f8445186de 0x5400987c294ef 0x199c52547c38022 0x4400a8a7694f7)) (q (w 0x1b5c25486d094ef 0x1b5e67088888953 0x230a1afc35f1b61 0xc6a3e5c8e10f96) (w 0x7c43e6431b8686 0x2a0e6c58c110a4a 0x1f2e47f85c70f95 0x2a1e3a08a5708e1))) (q (q (w 0x15644a086e91709 0x2a2e0718e2c8ab3 0xfe254ec31305ed 0x27442f98c0d082a) (w 0xeb414549d18b8e 0x105c11987848517 0x171c2f985f513a2 0xd861b0863c8467)) (q (w 0x96c20f84870c81 0x121c13e441f8d4a 0x107c0a48d8c84fb 0x274616186c0883f) (w 0x2b0e0d680430219 0x1c3a564c1a50b85 0x88a567c5ab075e 0x1cb4510804903a2))))) (q (q (q (q (w 0x88e20a880883a3 0x4d2404cb810d85 0x139c4044ad58ec6 0xe3416183ca9013) (w 0x2bae689826095bf 0x348a112c2250c81 0x2bb604a891f15ee 0x18b431381bd1961)) (q (w 0x1d0c395879b091e 0x1bfa0dec58d0b22 0xba439046ff82d2 0x2b5e56b830495ef) (w 0x1bac5fc847f020d 0x2bfe10b8568820f 0x3aac37f8ae50fa9 0x219443a46ff8dfe))) (q (q (w 0x22b432288ae9607 0xc861908a38960b 0x22ac4578a7b1145 0x3ac44564a39915a) (w 0x217c41c88809617 0x170a586c7f31056 0x223a05ac0b5179e 0x2c3e3228a7b1536)) (q (w 0x267e2b4899f0ac5 0x13ca588cb6b1181 0x118e2328463094e 0x14c4299821f15fd) (w 0x7840e38236894f 0x2cc75586fc89e7 0x296e52d83688167 0x14e2191c323157d)))) (q (q (q (w 0x24f201ec041007a 0x2bfe3fb882f10c6 0x9f21adc35b11b5 0xf1a13ec083010a) (w 0x10244534b1b82fe 0x934201807e8813 0x1b2126c94904ae 0x11ec25644038942)) (q (w 0x2c862e7862888f7 0x2c8e30384d10c11 0x2cb626684c90c09 0x2d6e30482b70c09) (w 0x228a5afcb09119d 0x20c40064b67947a 0x70c65c8b7c801b 0x2372103c607040e))) (q (q (w 0x33c2b04b738cd2 0xf25bbc087010a 0x233a5bfc0150026 0x2e1646488d114f2) (w 0x240a48dc42d1235 0x51c2004b5f96be 0x25c4aa86068803 0x54c571409796b6)) (q (w 0x2fe4128836882a7 0x256a128c57d1282 0x24d24aac4850d3e 0x54c4a4495b8822) (w 0x196431d41538292 0x8ac46b465984aa 0x232450c88788457 0x2dcc46f487987ea)))))) (q (q (q (q (q (w 0x226c71588d09433 0x23aa571c8df110a 0xacc3034b738dde 0x2bac1b54b95855e) (w 0x16cc6ab8b5a95d7 0x23ac6f885249747 0x2f665af88dc977f 0x2f7e26784d30c09)) (q (w 0x2fae45384090a49 0x18125ffc08315d5 0x29ca216c6a7085a 0x108c3024c05875a) (w 0x81a211c6a900fe 0x81e0098dfb0d52 0x223a60cca330f89 0x1aa45bc488f83aa))) (q (q (w 0x2de600d80130866 0x51c5ffc3af17fd 0x23045c388ae983b 0x30c62438966984b) (w 0x353261bc43316b5 0x16a44d34c3b8d42 0x31360e78752934f 0x314e00880150039)) (q (w 0xee00880150075 0x31862d485ab0029 0x1c12633c3b11ca9 0xf8c30247058d4e) (w 0x1c4c0ca899f0ad2 0x16a42d58c369903 0x267c0348930986f 0x52498c1e50916)))) (q (q (q (w 0x16ac058491b9236 0x1aa46a64c838b52 0x52c03382649933 0xf8c30085670576) (w 0xf8c6c046018032 0xecc4cf85690036 0x227264fc085032a 0x3202651c90519b6)) (q (w 0x27c45ad4c81810a 0x242458b88fe93e3 0x32be46988ed120a 0x4c12b8dfb06c5) (w 0x157c240826084af 0x296c0a4836506c6 0x16a42d58257075a 0x9860d28b8084af))) (q (q (w 0x1b142e186610cd6 0x19145598c9313e6 0x233447d88fd09ce 0x19438d87f31056) (w 0x23a457888ce8903 0x32e61c789169963 0x2602532c5d114c9 0x36dc2b184350326)) (q (w 0x5160a285689977 0x100a660c6130469 0x124c2de440397c6 0x184c6a644938932) (w 0x17246268ba697c7 0x12e625c848e989b 0x33161d781471a25 0x1282126c24d1aa9))))) (q (q (q (q (w 0xf8c4cf44a1875a 0xec46d74ccf8992 0x8d61a3823499a3 0x7fa66bc6651ab9) (w 0x73c3e641ff85a2 0x8161d8820499b3 0x8da670c60f005d 0x33de1008ced809a)) (q (w 0x15a267fc3af0e25 0x80c5c74ccf999e 0xeb4371870c971f 0x100e5fc84029a27) (w 0x237c4638b1711b5 0x1b9c52d4d1591ae 0x100c256855f1a3f 0x2db468980771a5f))) (q (q (w 0x2bba689c3ad0e1a 0x8ac447ca33111e 0x1b9c1b1422b9062 0x344c1d6870d172a) (w 0x293c55a88d09063 0x37443dd84811a2a 0x1b8c20184ad07ce 0x2db41d685830abe)) (q (w 0xd72201cd1f0b4a 0x100a1aec9410ab6 0xeb4386835d1062 0x18b425c8aa28807) (w 0x1e5412381a30973 0x1ab460b8a210eca 0xcd468a87dd12fa 0x19465885f50be6)))) (q (q (q (w 0x32bc38d87b5091a 0x15141b1836d17f2 0x199435482b30696 0x16942c183ad0806) (w 0x144443c40658526 0x2a8c1b7877305f2 0x1ccc19a8a9f016a 0x8c46438aaf1bda)) (q (w 0x2d630e853d045e 0xaec0d1c28304c9 0x190c1dc8d1d016a 0x187410086a90b06) (w 0x2f643228bbe845f 0x159c0368163016a 0x18041f1847b059a 0x1dc30684050866))) (q (q (w 0x160c30e8201045e 0x2de4354806516da 0x1de2d485a50b56 0x47c571822b0019) (w 0x643998101068a 0x181c61b81e10416 0x16ac35480650a7a 0x2d62d28c99009e)) (q (w 0x52c3fc83b90de5 0x10cc1f180190ace 0x16a42d285ab13e2 0x19405a80770e0e) (w 0x2d616a88de80ef 0x2ecc2f188011191 0x282c468411f9566 0x2efa08fc11f0297))))))))) (q (q (q (q (q (q (q (q (w 0x47a115c8d11342 0x2d411586450b92 0x38d45d785bd179e 0x160c03b856b023f) (w 0x173c08440778b4a 0x372c550422b919a 0x68402188e71102 0x14342e18445181e)) (q (w 0x2acc27380b90a22 0x345411582f91ad6 0x1eec19a836f05be 0x1dc3e584eb0572) (w 0x16942c1853d00ca 0xd743718d2e8087 0x160c2de84d700cb 0x1c342d28e3507ce))) (q (q (w 0x2bba03bc6a9075a 0x8ae41280b98b42 0x237466d8be31121 0x113412b422f8d52) (w 0xeb437380650942 0xeb4354870d07ce 0x14941154065949e 0x32946e8422b8a16)) (q (w 0xabc30584050456 0x81c211809d137e 0x1aa42d585a900ca 0x16941178579075a) (w 0xedc2f240658b06 0xa410e851103c2 0x81e19a81d50592 0x2264115c6131b1d)))) (q (q (q (w 0x13dc2928405040e 0x15dc032882f11d2 0x1aa40218077045e 0x1962c185a5175e) (w 0x75401485111bad 0x1dc115889a80ef 0xcd4356840517e2 0x240c5df8b9d14a2)) (q (w 0x20cc3fd8df111d6 0x160c5d7806511be 0x10c21c85a50526 0x2f8c44e40658d52) (w 0x24144848cdb0d52 0x260a032c04300ca 0x17245778cdb02b2 0x3044ad415997c6))) (q (q (w 0x24ec60d82f91226 0x73c0eb8b9d1442 0x329419a836f05be 0x22fc50d84f7192e) (w 0x5643fb882f11d2 0x2ebc354822f0526 0x17245d341598b06 0x37c448188c1040f)) (q (w 0x10c2d28159045f 0x13dc5dd415980ca 0x238416f88ed0463 0x1940ac89051186) (w 0x73c11940658b4a 0x2b145778a4f0cce 0x208446b88db0c8a 0x91c33584b882b3))))) (q (q (q (q (w 0x37c3b28795185e 0xc4c64b85a11442 0x13dc6668ca51542 0x295c3568a4f0696) (w 0x2bbc0e7864519f6 0x28843c6841884af 0x2b444f98c1709be 0xfbc12b88e70d62)) (q (w 0x293c3568a5719f6 0x2ebc0ac82658c8a 0xb3668389348507 0x10545108aff01be) (w 0x2a8450e8417173a 0x23ec64b84f7194a 0x23743fb882f11d2 0x22ba141cbaf0506))) (q (q (w 0x1c6444d831b1b16 0x3445108077110a 0xcd43568bf113ba 0x325c5ce852712de) (w 0x23ac48188fd177e 0x237c41987fb1be2 0x1c6c14983ad0506 0x7d449c435d975e)) (q (w 0x168445e876701c2 0x20045288ba717fa 0x73c27b8ccd1542 0xb7c19a8be08807) (w 0x100c41288b90626 0x293c66d86ad19f6 0x1c6c0ac864515de 0x22417c4403975e)))) (q (q (q (w 0x325c19a836f05be 0x23a447d88bf1436 0x100c46e87f7105e 0x2302044cbaf0e36) (w 0xd7404484038572 0x186c45b444d8526 0x359c2de447b91ae 0x1132275cbfd1276)) (q (w 0x10c21c85830a8a 0x12e2021c5a500ca 0x1cec3cd8775048e 0x1ab452b800300b2) (w 0x199c43587ff050e 0x12e6484864511fe 0x13dc14985450a4a 0x160c2d288ed182e))) (q (q (w 0x24143e5834b11c2 0x10e2d280650086 0x29c42bd82c718ed 0x22032cab31926) (w 0xe1407083051562 0x32a22adc32b05ca 0x18456c81d301be 0x22d41f7822b111a)) (q (w 0x19145198a4f14ae 0x222a06fc2930c56 0xbb4172806118ce 0x293c52b86e107de) (w 0x27c411585c915de 0x263c3548c1701be 0x329420284f7199a 0x170a0e9caa101a2)))))) (q (q (q (q (q (w 0x139c2058a7104c2 0x242451988e084c3 0xb1c291455f920a 0x2a6c3608ab1129a) (w 0x105432286671272 0x305c52b896f1bbe 0x345427b8ca51542 0x1c6c24087bb12fa)) (q (w 0x7342f14481975e 0x38443887cd0ca2 0x27920e6c41501c6 0x140c36f832b1972) (w 0x18063088c988a47 0x258a3dacc09116d 0x22fc45a89830b92 0x159c14788348f77))) (q (q (w 0x5ac034816f18ea 0x16a455781af02c6 0x13c2d2853d0b56 0x1724544845082c7) (w 0x1ccc1a28163001a 0x58e3da87bb0b4a 0xf6c0b183b11b61 0x22e20b1c0430c02)) (q (w 0x1b420b5cdeb0a4a 0x77415d828d0e0e 0x1b4a0b7c69b0382 0x113c1d881ff0346) (w 0x33dc11b8cc1068e 0xb44100822b02de 0x22e20b7ca050d36 0x1ccc3da88bf0462)))) (q (q (q (w 0x1144118841c8347 0x68e3da87330346 0x68c10583b11691 0x108c00c83db02de) (w 0x16940b18ce1140a 0xf6c02141638086 0x12a41568db082df 0xbc34d85a90e2a)) (q (w 0x34a0d1c04302c6 0x9fc56441c1835a 0x16449d87a11226 0x7020eeca570d5a) (w 0x1ab462683990eee 0xdbc17c8a1b1716 0xb7c37082df066a 0x23746f788db116e))) (q (q (w 0x70635a87e71042 0x7fe45e82df0f3d 0x263c1498c1703b9 0x329420b84f7199a) (w 0x10e435a8baf03fe 0x1f2c0e084f70346 0x10c2d2816302de 0x38454141dd8b06)) (q (w 0x22fc4568aa1070a 0x7743fb886311f6 0x1c540e084f708ae 0x10c34d82930b06) (w 0x58c2d2816f0f96 0x1d4c122835683bb 0x7fe3ae86df0a06 0x286c60882d109e5))))) (q (q (q (q (w 0x38f443e8281009a 0x1ccc1b783851ad6 0x1a6c38a8457114e 0x77446b88b911ce) (w 0xbc0d1816f0f96 0xbe02185a502c6 0xfe2021c40f1181 0x156c249878b00ca)) (q (w 0x140436d852b0bc2 0x184c3da40658a4a 0x19432181df0866 0xcac5c381e10fca) (w 0x160c2a288a51cf2 0x208442987e70b52 0x58e45b85a511ae 0x349c2ac841f18ce))) (q (q (w 0x235c29580d1005e 0x22920b7c5830b4a 0x18ec105864300ca 0x15140b78b950c0e) (w 0x214c3f386a50b06 0x22dc2d288d71042 0x2e1a0b7c02f083e 0x7844528e790656)) (q (w 0x68e35287e51916 0x25c5a0857f02c5 0x10140b783b10562 0x1a942d585a90346) (w 0x237c017841f116e 0x22344c18d2c82c7 0x68e371863a82df 0x329420287e5055e)))) (q (q (q (w 0x77601786a50b06 0x23240efc61308a1 0x80630384051612 0xe145c381e10fca) (w 0x1832115c5a50656 0x8ac453820b0402 0x107c69381dd1172 0x77601785a50d4a)) (q (w 0x32940b5822b17d5 0xec415a87e5080a 0x1a9420f858303ba 0x30920eec02f0b4a) (w 0x78473d88af0656 0x2efc20287e51916 0x107c2c181dd1182 0x58c01785a50d4a))) (q (q (w 0x7845e4889c82c7 0xe1420287e51cd6 0x77647688b10a4a 0x184c100cb0911a5) (w 0x160c0ee422b9876 0x23b427b841f1186 0x23820eec8e10b4a 0x1a9430684050456)) (q (w 0x2272115c02f0416 0x230c0ee822b1716 0x58c484802f083e 0x117a0b1c02f06be) (w 0x330c29286710a02 0x7c407080e30f9a 0xcac1728b87060e 0x214c3f388a51cf2))))))) (q (q (q (q (q (q (w 0xdc2fc41dd9042 0x330c29286710db6 0x235c42987e70b06 0x306c6358cd8806f) (w 0xdbc16f8a1b05f2 0xdc42987e7066a 0x169446b841f116e 0x237c46d85830526)) (q (w 0x107c2d281630f96 0xb9c5444037805e 0x38407187cd0ba6 0x22e445085250a4e) (w 0x8ae6f587df117a 0x30b42e386710be5 0xe141958c1b1486 0x2e1c60b81f105ca))) (q (q (w 0x1fac412832b070a 0x2efc6528beb11ce 0x107c3e58baf0456 0x160c2d28293005e) (w 0x1f746cb8c2c846f 0xe41b78a431936 0x2e1c07080e30503 0x22ac195838505ca)) (q (w 0x305c550898f0526 0x31ac35d428d8b06 0xdbc6b582f91836 0x117c5508733066a) (w 0xa34147c417082a 0x1f2c5d7822b131e 0x1694149802f083e 0x2132146c0390b06)))) (q (q (q (w 0xcac1c28b870bde 0x8ac14688e7114e 0xbc20f87cb175e 0xa362c185a50526) (w 0x105419582e513c9 0x23f44578e7b082e 0x8ac14687fb11d6 0xbc20f87cb175e)) (q (w 0x8dc2c185a50526 0x2884054802a846f 0x171c50e8b9d1512 0x5ac2938c17082a) (w 0x206446088bd1172 0x107c5d78deb0fbe 0x16940b180370b06 0x171c220416b805e))) (q (q (w 0x286c60d82f90182 0x305c19a836f05be 0x239c3f58825051b 0xabe5d78bbf194a) (w 0x225c26f84bf17a1 0x2204635831b0d76 0xb7c3918c1b05f2 0xa4c47e833506de)) (q (w 0x2a84068803905fe 0x145c1f3881e8577 0x13dc04e8c6b00fe 0x306c6b586ba8637) (w 0xc6c19a836f05be 0x34410282bb082e 0xbfc5d782931542 0xaee20280390762))))) (q (q (q (q (w 0x239c3f5828d11d5 0xa4c15780390576 0x107c2d287cb175e 0x5ac01782370b06) (w 0xbc1af803702c6 0x237c0ee88b6805f 0x2a2c550403791ae 0x13dc37085d3194a)) (q (w 0x5ae01a86ba82c7 0x29b430980610fad 0x28cc52b8a4f0f86 0x2a840708b7d15de) (w 0xb1c22940619a46 0x295c4f986c109be 0xc403086650c8a 0x1043f287c50f4a))) (q (q (w 0x31840088013012a 0xcac55080e3182e 0x32dc6918a770b06 0x1862d585a90b4a) (w 0x2df41fa8611061d 0x29dc4bb86930f86 0x4c00880410fca 0x184c2304237812a)) (q (w 0x8dc030801c851b 0x318400880130e3a 0x2d52030c5ab0b52 0x247c64187030e12) (w 0xbc03085ab0b52 0x7343398b2480c3 0x245c27b85c7173a 0x38420b841501c6)))) (q (q (q (w 0x2a846528031182e 0x1e0c2d28cb70b06 0x440098a770f4a 0x73663085ab0b52) (w 0x38c5ce87d90f8d 0xb745288aa101c2 0x160c69181cd064a 0x1e943c1803109ee)) (q (w 0x32dc0098c610022 0x16a42d58a770b4a 0x1d5452184ea81c7 0x105c35d80e5070e) (w 0xbe45508ca50182 0xcd41b788591ad6 0x1ebc0e6c2df182e 0x160c07182ff15da))) (q (q (w 0xc42d28cb714ee 0x318400887a50f06 0x1840b9871d0026 0xbe01785a90b56) (w 0xf8c2198be30f69 0x3014041808712ce 0x1aa453982b50c1a 0x18ec46e40318a36)) (q (w 0x1b82030c6430c8a 0x101429087e5076e 0x1f9c183806100ca 0xcac172882110a6) (w 0xc1c38f851e80c3 0x1842c8858d1226 0xb941958031013a 0x208445b88df114a)))))) (q (q (q (q (q (w 0x151447087e710a6 0x2be43548c050526 0xec415882b50706 0x259a018c02f14e6) (w 0x1ba409f406187c6 0x37c45f40659682 0x305c27b8ccd138e 0x10c65284051542)) (q (w 0x2ebc20287e5076e 0x1aa428d898f194a 0x1f940e988ac8087 0x22bc4238ca5080a) (w 0x301404180870086 0x29cc1d882b515f2 0x1832021c031005e 0x24ea06fc01900c2))) (q (q (w 0x1e9c4468b9d1a12 0x34245fe8c5a81c7 0x1240718b8703ee 0x244c3a1876b0e62) (w 0x36c6b287a700ea 0xd427b832b01c2 0x36e1b8893a8093 0x21844898b9d1ac6)) (q (w 0x25c402488a1108e 0x10e45f18d99006a 0x18340d98b79080a 0x17ac149808300fe) (w 0xad427b83b10706 0x126043851b0d52 0x1c7c49d827115b5 0xf12071c8c1173a)))) (q (q (q (w 0x1e9c5c0893b06e2 0x316c0da8a1a827f 0xd3a0e9c0570aee 0x8de1b883c504d6) (w 0x2e1c11b81d31441 0x1d8c09980e305ca 0x1e9c39c89130e32 0xcac4c78ccd1aca)) (q (w 0x38e2c6859109ee 0xcd40e9cd65027d 0x1f6c4238913173a 0x38c45788a1102a) (w 0xa4c2a28049013a 0x164427b83b10706 0x2e740e940498b1a 0xc9c41b87ff09ee))) (q (q (w 0x1fc5bc8be3113a 0xec445883830106 0x244c043851b0d52 0x1644149883710d6) (w 0x27466e42718b1a 0x22c448982e504e2 0x20dc43588c31212 0x16442c680490ffe)) (q (w 0xec457c82930086 0x301406f803109ee 0xbc53982b50106 0x10e414140318d52) (w 0x10e28d848111be 0x12634d87150e21 0x105420b85231089 0xa4c2a2804284e3))))) (q (q (q (q (w 0xbc1d68049083e 0x1a9430d40438062 0xa4c46f80370c66 0xde46d88b70a36) (w 0xdc017830d0381 0x10c01888e1005e 0x73c119843c806f 0x214c577864519b6)) (q (w 0x237446f86671042 0x12844a0404391b6 0x12402141c1849a 0xc4017841f075a) (w 0x21b45c140498526 0x231c02689190467 0x11c1e78a69086e 0x204c194845f015a))) (q (q (w 0x22943b98e790656 0x21c02186a50c66 0x1cc446d87e70a36 0xa4c41085910e86) (w 0x1ec01b858d10a6 0xc402488b7005e 0x88c22f403791c2 0x2b634d894e8093)) (q (w 0xd7201bc02f006e 0x146c14984810872 0x1ab464b893c849b 0xabe47d85910b1a) (w 0x1c4a15dcc970fb1 0xc6e1d6830f805e 0x217c47d8a57055d 0xd1e5208912855f)))) (q (q (q (w 0x13dc666898f19a6 0x1fa415d43578b22 0xd5c43388af0e86 0xabc111896f0b22) (w 0x1c6c4c784f7199a 0x16441a342bb866a 0x13dc431890306af 0x118c5878dde86bb)) (q (w 0x39b408b81150c32 0x1e418e836b01fe 0x17cc202835d0576 0x26fc12682af12de) (w 0xc6c33282b70566 0x151438d898f199a 0xc41498083010e 0xeb420f84f70a36))) (q (q (w 0x294425c40ff806e 0x9361a584f70a4a 0x9342c8858d068d 0x21ac41b87ff09ee) (w 0x2414126c8ff1212 0xa4c2a2841f01fe 0x22f207fc0370062 0xace38d84f7174e)) (q (w 0x263c14983570899 0x13dc38d896f199a 0x146c3338cd3162e 0x3fc3e585450566) (w 0xc6e01b851b0062 0x263c149835d0899 0x146c38d896f199a 0xacc18d886909ee)))))))) (q (q (q (q (q (q (w 0xdc07f87cb0a8a 0x3fc20180310a36 0x149218dc51b0062 0x305422c80e30502) (w 0x22ac1c28a3b1b16 0x1ccc27b885f117a 0xa3c1154281866a 0x333428d8baf0a4a)) (q (w 0x263c1a3422b89ee 0x16342c884f7199a 0x211c513884a851f 0xa04115828f011e) (w 0x74c489422b931e 0xfbc40d41d3931e 0xa3e17387e90f9a 0x171c5ce859d07e2))) (q (q (w 0x263c27b851b1142 0x117c00280e286af 0x8aa071c58d070a 0xbc18d86a50c66) (w 0xc401b80ff0f96 0x8ae2a282930a36 0x28ec07182710a49 0x2304457832b05ca)) (q (w 0x18cc115886711fa 0x263c666831b0d4a 0x13dc149802f0a8a 0xc428d80ff0f96) (w 0xabc12b4031806e 0x33344c7885f11f6 0x2b4018403789ee 0xb943cf4031805e)))) (q (q (q (w 0x16446b740ff9156 0x9c618085f88457 0x288413d82770bc5 0x2cca13bc98f1ac6) (w 0x16d461542af8842 0x28cc4f9817104ca 0x99616e8c130c8a 0xbc38786e70381)) (q (w 0xdcc51041c1875a 0x2ac4092825906a6 0xfdc1f78b87133e 0x19145778a4f148a) (w 0x37c19582e51842 0xe0c1d882b5114e 0x20c0438a730d52 0x235c41288570fd6))) (q (q (w 0x213212cc8b911d2 0x964180c8e70b9e 0x235c47488eb1172 0x9660e08031005e) (w 0x2ae418dca331169 0xd7e2848bd9024a 0x13ec52283730555 0x1b8452b835306b2)) (q (w 0x17244b182e50656 0x230448188af11a2 0x237c43388330ff6 0x494202842906be) (w 0x37c498899f1302 0x1aa41c183b1056a 0x20c043802f14e6 0x42a155c2590382))))) (q (q (q (q (w 0xcac5688307080a 0x22dc73c88a505ca 0x128c599410b91b6 0xc6c56884051302) (w 0xd7e0418087117a 0x2b44202822d13fd 0xfa1ccce99045b 0xc140da84df07de)) (q (w 0x27cc5278a570e82 0xb9419583f115de 0xfe3f9882b1156 0x15143328399045a) (w 0x42c1af871b0106 0xdcc0b04399805e 0x1c8451081270356 0xfbc287850b17ee))) (q (q (w 0x1b841828a45036a 0x2bbc5278a570cd6 0xfc172832b07e2 0x1fcc42f882b1156) (w 0xfc333822c807f 0xd7c1cc8b2b0706 0xa4c04185450e36 0x18201fc02f0216)) (q (w 0xaac01f40618032 0x220a01fc1c104b2 0x18421a853b1892 0xc1c06889810a66) (w 0x9b445682e5070a 0x20c043803f117e 0x70412c802f0556 0x22141658cbe807f)))) (q (q (q (w 0x10d4092853b046e 0x14cc3bb8061133e 0x7c40688bf71302 0x38f43708c25060e) (w 0x39ec2e782e50656 0x23f44608903115e 0xfc46f88330ff6 0x96415582930106)) (q (w 0xfe01780870382 0x259c23486650e81 0xec431982b714ea 0xbc0e08259007e) (w 0x3002030c0870106 0x10144c080d101ea 0x18cc332871b0be6 0xfc155806111f6))) (q (q (w 0x98a030c02f04b2 0x10144c080d101ea 0x23f431986650be6 0x18448188fd0b9e) (w 0xbc12c82ab007e 0x22dc58488b4807f 0x1c2c15881a280c3 0x20c618807e8217)) (q (w 0xac40328e00824f 0x19635287130e16 0x21b41198a0f08b9 0x19409341619412) (w 0x21c3718e6080cb 0x1a9438580650106 0xbc0e080ad007e 0x24c4102807e807f)))))) (w 0x37c4984065810e 0x1aa421482b51302 0x37e041808714e6 0x0))))
set_option maxRecDepth 65536 in
private def yy_delta2 : List (Nat × Nat) := [(4,0x332042011004800c004),(5,0x7f03a41cc0db),(6,0x1d40c805b02a013006a),(7,3758383124),(8,0x6702b813c093),(9,0x6702b814609e),(10,0x67030c15c09e),(14,0xf00610288124070),(15,0xff0610288124033),(20,0x2b81540980380148050020006),(21,0x30a042019804800c004),(22,0x33813809804201c00a403c01c009004000c004),(23,17114587355),(24,0x7f836c15e057),(27,0xea07302ec0e206602d015c0aa02e),(29,0xce057028813c089),(30,0xde06b8308144092),(31,0x7f836c15e079),(32,0x638308144092),(33,0x1e00ea073015c0a802e),(35,0x8400a0030009),(36,0xf206e033815c09c03b01b804000c004),(37,0x840120050009),(39,13423149193),(40,0xe206d02e015408802c011004000c004),(41,0x6b01fc0dc054),(44,0x33204c0160070020004),(45,8523276326),(46,0xe206d02a80e006401c00a004000c004),(47,8523669583),(48,0xc805d01c408c03a),(49,69826169856062),(50,0xff07503781b60c205d02dc15e092),(54,13691617436),(58,0x32a04e0170078020006),(59,0x6b02e815c0aa04c01c00a4020006),(60,0xff05d82e016e0a6),(61,0xe907303781b60ba),(62,0x61028813e092),(63,0x6102bc144092),(64,0x678308144092),(68,0xea073035817407903881780b402e),(69,4026982436),(74,0x6702b814e09e),(75,0xe8073833817e09e),(76,0xb705381e00cc028),(77,11073953851),(86,0x7f83c41bc0af),(88,0xee073833815c09e),(89,0xea07302d80fe05e),(90,0x7803200a8051),(92,0x3881ac0aa04500e0048020006),(94,0x6b026c130097),(95,0x75035813006a01f00e006e032),(97,1946361878),(98,47834259382294),(101,0x22805400e006002a012),(103,0xdb065830c15c09e),(105,0x4c00e003c01c00b0050020),(106,0x7502a00d8044),(108,66523205230612),(109,0x62409803d01d8070020004),(111,0xff075039c1bc0db06b83241740af),(113,0x1e00ba03c819c0be05a02b8154076037017004000c004),(114,0x22c03600f006002e012),(115,0x22c05600f006002e012),(116,0x22c05601b0078030017),(117,0x22c05601b007802e012),(118,0x5d02d80fe06e),(123,0xff05b829813e093),(126,0xb604f026012e092),(127,0x1d40e605b01980a403b),(128,0xd605b027812e092),(131,0x2020eb06d82f4176093),(132,0xd6064018809003b),(133,0x1fe0ee075837817e0af),(136,0xee07603ac1760a3),(137,0x5502480e0052014),(141,0x1dc0e8073832415c09e),(143,0x1e00ea06b03200bc05c),(144,0x7f02e8150054),(145,14832697541),(157,0xef07503301960c2),(159,0x6240e204e02600f807603800f007000c004),(162,0xde06d832813e093),(165,0x1e00c803801b00c4055),(169,0x1d40de06d8338176093),(171,34088618950685),(172,0x3981ac071035815005c010),(176,0x3c01d00d6065832418c0a9),(177,0x6702f015c0aa03701900b8020004),(178,0x7f033c17e0ba),(180,0xf007503980fe06f),(181,0x2700d805c01e00c005c024010),(182,46734814674973),(183,0x1740a803880e8070026),(184,0x1b00ce05500e0048020006),(185,0xe606702b813c066),(191,8523096095),(194,0x8d01700b605202500e8038015),(199,50583239802947),(212,32439351566358),(215,10805821596),(216,0x3601920b8054828413c096),(221,0x7683ac1b60bb),(222,0x3701b00d605f02d015c08a02e009004000c004),(224,0x7f836c1760af),(228,0x25406a03100e806402e0160098048023),(229,0x6202a80e0064024),(230,0xf206702f015c0aa03b01b004000c004),(232,0x30804c02400e006002900e0060020004),(233,0x38815c0aa04e02600f80760380170078020006),(236,0x5d0260074016),(237,0xea07302e80fe05e),(238,0xb603c81c40ce05e02b815007602e),(239,0x1d20e706b03240ac03b),(242,0xde06d8328174097),(244,0x3080700288138098048),(245,0xdb067832c15809c),(247,62129319567395),(250,0x24c03601700a004e022),(251,0x24c06601700a004e022),(252,0xea05b01fc0d405e),(253,62129655570479),(255,0x30a06b02d015c0a603c01d807000c004),(256,0xc803c01c40aa046),(258,0xff05b82bc146096),(259,7181320251),(262,0xbf05b02a014e0a2),(263,0x1fe0f106f036c16e078),(264,0x1d60db05e02ec15a093),(267,0x5b026c130097),(268,0xe206d02f00f0070020),(271,0x73032c1900c7),(272,0xeb06d833017c0bb),(273,60480052453443),(274,0x10107f83b81d60db06502fc1580a2),(275,0x10007f83c01d40e606f036c1ae0ba),(276,62129588461642),(277,47834259185695),(279,0xf00750358174070),(280,58829711253554),(281,0x1e00e8065832418c088),(282,0x3a016c0b00548298148098),(286,0x5d02b01560a7),(288,0x14402a012c090045),(292,0x9501a807803b01900b004401a),(294,0xf007302ec0f006b02d015c0aa02e),(295,0x1fe0f106f02b813c078),(296,0xdd06d82ec14609a),(297,0x7f83c01d40e606f033817c0ae),(299,0xbb03881ac0bc05a02b815405c010),(304,0x1c40d805e02b813009204700e004000c004),(305,0x7802600e0016),(306,0x3c01cc0d605d81c40dc06b03381680aa03801b80b8020006),(307,0xce062029011806e017),(310,0xea05b01e40d4039),(312,0xce06202300dc066017),(315,0x6100c405702a813007a010),(318,0x1d60de06d830c17609f),(319,0x2a00700288138098048),(320,0x7803981740b603c81c40cc05a02b815405c004),(321,0x1e00ea073035817607102f016809002e),(323,0x3c01cc0780358154038012),(324,0x4001e20ee074034015c0a8),(325,0xff06702fc176054),(326,0x39c1a00c90630310152088),(327,0x31a14a035019c0c405a02b81540a404c01b80cc05c01e009004000c004),(334,0x12a01d00b0056027),(340,0x10007f83b81b60d7),(343,0x3781ae0c906182d813c092),(345,0x1d40e605d01980ae055),(347,0x77833814e09e),(348,0x1e00ea07303580e003b),(349,0x3c01d40e605b01e40dc06b02f815c0aa02e),(351,66524614713392),(352,0xbe05c02dc1520a3),(357,0x26007001880b8058028),(358,0x30a052021004800c004),(359,0x1a80b403e01e00e005802b0110070036012),(362,0x6401c40a8051),(363,0x3c01d00b805702a414c088),(364,0x7802c415c0a8),(365,0xee075836c19e0ad),(384,0x7303580f207103581580aa03b),(385,59379802611780),(388,0x31005f02380fc05c010),(390,0x7f83c41d60de),(391,0x7f83b81b60be),(393,0xaa0450128054020006),(397,0x1900ba03881ac0aa03a),(400,4161200150),(401,0x5501b80c8048019),(404,47832715681817),(406,0xec07582f01760af),(416,30790016876566),(419,0xe206702a814809c02e00f004000c004),(427,0x6342940e605d02d80d406702d015c0aa03a0170078020006),(429,0xfe07503980de054),(430,0x3c01d406a033817c0ae05502700b800c004),(432,0x3b81d80eb06502fc17609b),(435,0x7f02d807e03b),(442,17047027771),(448,50583239548948),(459,0x62009c03f01d80dc020006),(463,8523309087),(465,0x7f01c00dc06401f),(466,0x6500fc03f01d00d805c01e),(476,0x7803b41d409d),(477,0x1fc0ec07582fc17409e),(481,0x78839c15e0a9),(491,59379332751380),(496,0x6702b813c078),(500,0x2280540298070030015),(501,69825095983126),(504,53881774465043),(508,0x288054026012008a042),(510,0x2000f1076037c19e0b0),(511,0x1b60cf0648310144092),(512,0xde06d82f817609f),(515,32989107314727),(516,0x6b02d80a6036),(524,0x28c056027012008e042),(525,0x28c066027012008e042),(526,0x7502a00d403b),(534,0xff074039c19e0c3),(537,0xd6067032018e0c2),(538,0xe6067032018e0c2),(539,0xe606b033818e0c2),(542,7248601156),(547,50583239589917),(548,0x3b01b80cd065032418e089),(552,0x6b02a00ac03b),(553,0x1c40d804e02600e006e02c00f0070020006),(554,0xf007502e808803a),(556,0xae03e01c00dc064013),(557,0x10007f83c416e0af),(563,69826169856070),(571,0x7103601ac0ce04a),(573,0x3a81cc0d605d01e40e2054),(577,0xcf065830c1580ab),(580,0x6d03301960c7),(583,0x14a02d0138096045),(585,6308864069),(595,0x7303781b60d806b832016c098),(597,0x7f02d80f003f),(600,0x1fe0db06c035c19e0c9),(603,61028600242249),(605,0x1fc0e006a03301780b805b0290078020006),(610,0x3fc1de0de06d835c19e0ba),(618,0xe606b03200dc054),(625,62127574949958),(628,0xff077839c18e09e),(631,0x7302e8150066),(632,0x1e00ea05401b80d4050),(634,0x78034419c0c8),(654,0x7f03200fc045),(662,0xce05f02dc15c09e),(667,0x1c40aa04e01880b004401e00e004000c004),(672,0x1fe0f1073832417e09e),(686,0xff077037816e09f),(687,0x7803a80f0049),(704,3959873561),(716,69825901322319),(720,0x15408a02500e0048020006),(748,0x6d02e01540a4032),(766,6107619398),(767,0x73837c19e0a6),(769,0x3fc1ce0d705b82a00f2036),(779,0xfe07501c40de067),(786,0x4a80de06301700b0056022),(789,0xf005d01ac074024),(793,0xff077037816e0af),(794,0x7803200e0045),(811,53881908928531),(812,0xf107703ac1760ad),(815,0x8a01500a603c01c00c8038018),(816,6577430605),(817,0xe705f02dc146096),(830,58830784749615),(836,0x7e03781a80cc04e0170078020006),(853,0x6782fc1740b6),(854,876589),(856,0x1e00e606b01bc0d6056),(857,0x1980960480238088024004),(861,0x4e01b00b803c01800b8048020006),(867,0x1d60de06e036c14409f),(868,0xa804e026012008a0420170078020006),(869,0xf006401c00d8062),(870,0x1c40d803801b80c005c02c014807000c004),(874,69826572541993),(875,0x1fc09803f0154078032),(876,0xea06b01fc0d4016),(886,62129789820969),(887,0xea06b02a00e2056),(888,0x3fc1ac0ce05f82dc15c056),(895,0x1e00ea07302d80fe05e),(898,0x1fe0e706f033c1740b6),(908,0x30a04e0170078020006),(909,15705358435),(911,0x189031804800c004),(912,0x31a042011004800c004),(913,5704736793),(914,0x322042011004800c004),(915,0x32a042011004800c004),(916,0x32204c0160070020004),(917,0x33204e0170078020006),(920,3252489),(921,12483739699),(922,50583642480713),(923,0x31804c0160070020004),(924,0x32204e0170078020006),(925,0x32a04c0160070020004),(926,0x6600b405602a014c084012),(927,0x10007f83c41760af),(928,62129789821002),(929,0x31804e0170078020006),(930,0x6240b405602a014c084012),(931,3186967),(932,8523489359),(934,3219733),(935,0x31a05400e006002a012),(937,0x30a057029808800c004),(939,3252503),(941,3350807),(942,3186971),(943,3219739),(946,3186987),(948,0x73019809c04c01700b003c01c),(950,3219755),(951,3219787),(958,3285297),(960,0x4c01600a0042009),(963,3219781),(964,3252549),(966,3187015),(968,0x1d00c906202200a2047),(970,3187019),(971,3219805),(975,0x7503980a4032),(977,56631023476761),(978,0x610288124011),(979,4161208337),(980,0xec075839c1760af),(982,0x8003fc1dc05f),(983,0xce05d02b813c03a),(984,53880633581589),(985,0x3b01d60dc06d832817a0bb),(988,0x6e03381880a204f),(989,0x1d40c805d02a00aa03a),(990,0x7f03801a80cc03e0170078020006),(992,0xf007502d80fe05e),(993,0xce06402b813c048),(994,0xea061028812406a),(996,69825163092048),(997,0x730358174078),(998,0x6702b811c05c02200f0048020004),(999,0xea073015c0aa032),(1000,0xc205b0288124036),(1001,1245189),(1002,0xea05b01fc0d403f),(1003,0xce05702a013c028),(1008,0xff06b82dc14c09f),(1009,69825901346863),(1010,0xff075839c18c0a6),(1014,66524480462884),(1016,0x610288124054),(1018,0x73831814c06f),(1022,66524614721561),(1026,0x1780b805b02b812008403a00e004800c004),(1027,0xea06f82ec14409f),(1028,0xe206e027013009201e00e004000c004),(1029,0x8a0150078030014807002a012),(1031,0x1d00e705f82e016e0a6),(1033,56628808704041),(1035,0x42009003801800a4048018),(1039,0xeb06d83181880c3),(1041,0x7101e00ec06e029),(1043,0xc401c40de0670170078020006),(1044,0x1ce0ce05d829014609e),(1046,0xe206703100f007002f),(1052,0x15409002800c804000c004),(1054,6308986911),(1056,0x1d00d80648318184088),(1060,6174728223),(1062,0x6b01e40e206703101580aa03b),(1064,0x10007f83ac1ae0cf),(1066,11208081511),(1068,32989308715039),(1070,0xda06702b813c05a),(1074,5704458262),(1076,0x71033815c0aa049),(1078,16107839691),(1080,0x71033818809c04c02100b003c01c009004000c004),(1081,0x5d01fc0dc054),(1095,0xc805401c40d6055),(1097,0x1ce0d706382dc14e09e),(1159,0xdc06d833817e0a7),(1160,0x1e00ea07301fc0e0026),(1161,0x31004e0170078020006),(1162,0x4e02100b804401e009004000c004),(1163,0x67027010806e02700f0048020004),(1165,0x1ce0db062030c15c09e),(1166,0xe706f03601ae0c9),(1167,0x6702b813c097),(1168,69826370822199),(1169,0xff06e036c19e0ca),(1170,0xff07583701b60cf),(1171,15906726044),(1172,0x1d60de06d830c17e0ba),(1173,46730989191187),(1174,53881908928567),(1175,0x4c02100b004401c009004000c004),(1176,0x3a81bc0db0670308174097),(1177,0xec075836c1860aa),(1178,0x30a042011004800c004),(1179,0xaa04c02100b004401c00a804000c004),(1180,62129588461606),(1181,0x31204c0160070020004),(1182,0x4e02600b805801e00e004000c004),(1183,8120680477),(1184,14832853164),(1185,0x3601ae0b70548280132088),(1186,0xce03e01c00dc064029),(1187,0x1fe0db06b832818c0ba),(1188,0xde06e036c176093),(1189,0xff077035c17609f),(1190,0x6702b8138084037013805c020004),(1191,0x7f83c41dc0de),(1192,0x7f83c41bc0cf),(1193,60480320782378),(1194,0x1d60e706d833c1760a3),(1195,0xf1075839c1940aa),(1196,62129789820970),(1198,0x1ce0d706382fc1760b7),(1199,0x12a01d00c4056022),(1200,7248601124),(1201,53881774612516),(1202,6107586565),(1203,0x1bc0db06502e813c092),(1204,6107602949),(1205,0xe706b832416e0a9),(1206,0x67031017c09e046),(1207,0x67031015c0a404f),(1209,3758505989),(1210,0xea05b02a00d403c),(1212,3252519),(1213,0x6f036c17609d),(1215,0x6e033818809e049),(1216,0xff06d835c18c096),(1217,0x5d02a0074025),(1218,0xdb06b831813e096),(1219,8523571262),(1220,0x10007f83c41ce0be),(1221,0xeb06d835c19e09a),(1222,47834460618777),(1223,5839167493),(1224,69824827506767),(1225,0x1bc0be05a02a80f807803b01c0070020006),(1226,8523472958),(1227,0xfe06f82fc16c0ae),(1228,0x1fe0e706f835c16e0af),(1229,0xba03c00f807801a),(1230,8523472928),(1231,0x1d40de06d833818409a),(1233,12214804485),(1234,0xee074039c1ae0c9),(1235,0x10007f839c1b60cf),(1236,0x10007f83ac1ce0d7),(1237,8523538494),(1238,0xff05e02ec16e09a),(1239,0xee074039c16e0a9),(1240,0x28806c02a0130090024),(1241,6912786470),(1242,7382818886),(1243,69826572509254),(1244,1884165),(1245,0x31007f01f00c4042006),(1246,69825901346895),(1248,0xce06202a81380840370138078020004),(1249,14027415752),(1250,30790016860180),(1252,62128715800608),(1253,12818833495),(1254,0xe206f02f00f8070020),(1255,0xfe06f03580b004801e00e004000c004),(1256,62129789829167),(1257,0x6e035819c0ae049),(1258,8523595831),(1259,4026990597),(1260,8523538487),(1261,712709),(1263,14361993221),(1264,0x7703a01ce027),(1265,8523726903),(1266,0xce057027010807c03801b80c8020004),(1267,69824827318327),(1268,0x77039c14c047),(1269,50583642497056),(1270,0x3100500248110050018),(1271,0xe705c02dc152096),(1273,62129789821008),(1274,0xe706b8324132096),(1275,6107619350),(1276,50583239729188),(1277,0x10007f83c41bc0cf),(1278,0xde06b8344192096),(1280,0x4001e20e807383401600af),(1281,0x1c00b804e026012005c02c00e004000c004),(1283,0x3a01ce0b805b82c0152088),(1285,59380205264969),(1286,0x7902a8110078019),(1288,0x6702f015c0a4049),(1289,66524614680598),(1290,0xce05f82ec16e078),(1291,50583239802905),(1292,0xf007501fc0de054),(1293,8120655908),(1294,7584145453),(1295,0xea07301fc0f003b),(1296,0x30804c0160070020004),(1297,30788003479560),(1298,0xee073832418c0a9),(1299,3959873568),(1300,32439351353369),(1301,30790016958495),(1302,0x6e036c17e09f),(1303,0x6100e206d0260070020004),(1304,30789345812518),(1305,62129588314185),(1306,50583239802909),(1307,0xa501b80d606202d013808402a),(1308,0x1e00ea073032016c036),(1309,0x3b01c00dc064026),(1310,62129789829193),(1311,0xfe06f03380b005201e00e004000c004),(1312,0x6240e206702a8148020004),(1313,34088618967085),(1314,34088618926117),(1315,50583374045257),(1316,0x312042011004800c004),(1317,62129789821001),(1318,0x5b829812c03f),(1319,7584178244),(1320,5704925213),(1321,0xdb05e02ec15409d),(1322,8523538463),(1323,7181344845),(1324,0x55029813005802200e004000c004),(1325,0x5e02ec15e09a),(1326,0xfe06702d8154020006),(1327,69825297080375),(1328,0x3b01c00dc064016),(1329,3959676954),(1330,56630687850546),(1331,0x1b00ce05c02a8070020006),(1333,59380205199433),(1334,51682885541955),(1335,69826169856038),(1336,62129655324720),(1338,0xd705f02dc14c093),(1339,0x6702b813c054),(1340,69826572542039),(1341,62129588461641),(1342,0x1e40ce057027010807c037019004000c004),(1343,0x7f01e00ec070019),(1344,8523571259),(1346,0xf007502a00e006c),(1347,0xa501c40dc06b02d015409c042),(1348,53881908928562),(1350,50583374045204),(1351,66523809259540),(1352,69826572542046),(1353,0x77819c0c4046),(1354,50033618231376),(1355,50583374045252),(1356,50583239802953),(1357,62129789829161),(1358,0x2a81140780380190054020006),(1360,51682885672982),(1361,7248633924),(1362,6308986905),(1363,0xdb05e02ec154093),(1364,7315496992),(1365,69826572542025),(1366,32989107265556),(1367,0x6c03581700b60500278132088),(1368,7248076835),(1369,62128715956297),(1370,0x6702f015c0aa049),(1371,6577340471),(1372,4161232922),(1373,60480052191267),(1374,0x26007001e80c405c028),(1375,0x5501c00c8048019),(1376,0x5400e005e02e0138098048),(1377,75320304803862),(1379,0x1d00b00548290110027),(1380,6308888607),(1381,0x10107883ac1d20ca),(1382,69826371108919),(1383,0x10007f836c17609f),(1384,62129588461638),(1385,69826572509278),(1386,0x32005a01d007803801b),(1387,0xdc06701f00e006e026),(1388,62129655382057),(1390,0x6f82f017609f),(1391,0x7101c00dc05e020),(1392,32439351566374),(1394,69826169856094),(1395,69825095966745),(1396,62128581582873),(1397,0x1d40be05d82b814409a),(1398,0x1fe0ce05d82b813c036),(1399,7584178212),(1400,60480052453449),(1401,8523726907),(1402,0xee074039c1520a3),(1403,0x634084037019808800c004),(1404,0x7f83c41ce0de),(1405,0xd705c82dc150097),(1406,4161208349),(1407,0x7501a809c04c01700b003c01c),(1408,34088618819613),(1409,0xb604c015406c016),(1410,0xf007502d80da036),(1411,46734613487686),(1412,62128111820870),(1413,0xf007502d8150036),(1414,0x1cc0980330154090028),(1416,0xf005d01fc0e005e),(1417,0x5e02b81480a204f),(1418,6577340435),(1420,69824827285535),(1421,0x7f01f00f007001f),(1422,0x7f01e00ec06e01a),(1423,0xe705f02e016e0a9),(1424,0x6e03601ac0ce02a),(1425,0x74039c19e0a6),(1426,7382818854),(1427,0x6d015c0a8053),(1428,0xeb06783181880c3),(1429,0xff077036c1ae0be),(1430,0x74039c19e0cb),(1431,0xeb05f02f01760a3),(1432,8523726939),(1433,0x3781ae0c906302d813c092),(1434,69826169856091),(1435,0xff075839c1bc0be),(1436,11274977317),(1437,0x3241700a9050026412c094),(1438,1269909),(1439,0x7501c40da054),(1440,0x7703ac15409c),(1441,0xeb06f036c1760ac),(1442,0x3801b80c806202f),(1443,0xd704b01fc0dc047),(1445,0xfe07802d80e003f),(1446,69825095983174),(1447,0xee07582f81760a3),(1448,8523276319),(1449,0x6f01c00dc06402f),(1451,0x7582f81760ad),(1452,0x189026010805201c009004000c004),(1453,0xe8073833818c09e),(1454,8120508433),(1455,0x1e00ea06401a80aa046),(1456,4161241113),(1457,0x5d02d80fe05e),(1458,6913015815),(1459,0x1900b603881b80d8036),(1460,0x1e00ea05d02d80fe05e),(1461,8523595835),(1463,0x1e20ee07582ec14609c),(1464,0xf1077039c1920c6),(1465,0xf00750358150056),(1466,4026736659),(1467,0xde06e036c19e0c3),(1469,0xd705f02dc152099),(1470,0x1dc0e8073833815c09e),(1471,0x1bc0d706702b813c092),(1472,0x71027013006201e00e004000c004),(1474,0x1e00ea06b03200fe048),(1475,0x3e01d80e006e026),(1476,0x7f03681ac05f),(1477,483369),(1478,0x5b02a00f2039),(1479,0x3fc1d00e7067832416e0a9),(1480,0x1780b6052027012807e03a0170048020006),(1481,6912884786),(1483,15435849812),(1484,0x7301500a4032),(1485,83570937470998),(1486,5704925261),(1487,56628607336493),(1488,0x37815809c03e01c00dc06401e00c0048020006),(1489,0x7f03a01ce0df067028813c092),(1490,58830784667689),(1491,6577340475),(1492,0x7f83bc0c6054),(1493,50033483989069),(1494,0xff07782e80c603a),(1495,770065),(1496,0xfe05d02d80fc03f),(1497,13422698503),(1498,0x5402600b003801800a8048020004),(1499,0xb604c02100ec05802200d804000c004),(1500,0x5e02e006402e015),(1502,0xfe04e02600fc07602c00e004000c004),(1504,0x30805400e006002a012),(1505,58830784970802),(1506,0x7f01d80e006e016),(1507,62126568210473),(1509,6107602964),(1510,50033483989017),(1512,62129789599785),(1513,2679109),(1514,0x6702a814c09c0370138078020004),(1515,0xd705f02e016e099),(1517,51682751389769),(1518,51683154042953),(1519,0x74039c1be0cf),(1522,53882177216562),(1523,58829979541554),(1524,0xde06c035c16e099),(1526,0x3801b40d404c0160070020004),(1527,59927544922157),(1529,0x31a05b029808800c004),(1530,6107603017),(1531,0x30a055029808800c004),(1532,13691756731),(1533,0xeb05e02ec15a09a),(1534,0x31205d02a80b0020004),(1535,0x1fe0ea05d828813e09a),(1536,0x7502600d4016),(1537,7248314409),(1538,0xff07383781760af),(1539,0x31205400e006002a012),(1541,0x6e035818809a02a),(1542,7584202829),(1543,58830784970811),(1544,4161200166),(1545,46733002686493),(1546,46733204062237),(1547,6308929565),(1548,0x3a81840a204901c40aa049),(1549,3959881759),(1550,0x1fe0ea06d82ec14409f),(1551,50583239729177),(1552,0x7503580c6056),(1553,59379332751396),(1555,0xc6819c0900380148090046018),(1556,8523579471),(1557,6174711827),(1558,0xaa04e01700b004401e00e004000c004),(1561,0xea06b01c40da056),(1562,45084607799346),(1564,15704457315),(1565,0xeb074039c15e0a9),(1566,46734747705364),(1567,6912884791),(1568,13355565159),(1569,0x7f03580fc053),(1570,0xe706b832416e099),(1571,11274756136),(1572,4161232921),(1573,3758465044),(1574,0x6140d605701d809400c004),(1575,0x312055029808800c004),(1576,0x5b02600f2039),(1577,0x1e00ce057028813c070),(1578,69824827531286),(1579,0xee073835c1920a6),(1580,0x29604e0170078020006),(1582,0xf1077039c1ae0c9),(1583,46734143701000),(1585,61028734484559),(1586,51682885197843),(1588,0xea07301fc0f006f),(1589,51682885148691),(1590,0x4580bc05702300d803c018),(1591,0x6140fe06f0358078020006),(1592,0x22805400e006c030015),(1593,0x1fe0d7063030c15c096),(1596,0x31205a00f0070036012),(1597,0x6200be05701f80b8020006),(1598,0xf007301fc0de054),(1599,0xff077839c13c097),(1600,0x7f83b81d40e807383781b609f),(1602,0xfe06f03580b005201e00e004000c004),(1604,3758432263),(1606,6308864032),(1607,0x6e036c19409f),(1608,0x5e02d814807601d),(1610,62128715956301),(1611,5839167517),(1614,0x2020ee07583781b60ca),(1615,0x1fe0ee075039c1bc0db05f82b815009f),(1616,0x310056027012008e042),(1617,0x7502a00f0071),(1618,51682885673030),(1619,0x1b00b804f026412c088),(1620,0x38814405c02c00f007000c004),(1621,59930027982904),(1622,6308470805),(1625,62129789575237),(1626,62129655324713),(1627,0xd606702b813c056),(1629,0x1fe0eb07303781b80db06b833819009f),(1630,0x1d40c205102480e2029),(1634,0xff06d82ec15a09f),(1635,0x1e00ee073832018c0a8),(1636,62128111853609),(1637,69826572542014),(1638,5839142919),(1639,0xea06f036c18e09a),(1640,0xff05b82bc152096),(1641,7584202769),(1642,0x7f02f815409e049),(1643,0xef03881700a003f),(1647,47834460659737),(1649,0x7101f00f007002f),(1650,0x2100500248110050018),(1651,0x9501a807c03c01d80c805c025),(1652,0x5e02e016c0aa01a),(1653,69826371084367),(1654,0x3a01920b00548298148099),(1655,0x1d40cc0658308144092),(1656,0xf107583a01ce0a6),(1657,0x3fc1de0e706b82dc14e09f),(1658,32989107093523),(1660,0x3801b80c805e016),(1661,884741),(1662,0xf1077839c13c097),(1663,0xff077037817609f),(1664,0xff073835c19e0be),(1665,8523595807),(1666,0x5f026011c07e02e0160070020004),(1667,671779),(1669,0xff05e02ec16e0aa),(1670,54429852565540),(1671,59377654890532),(1672,0xc281380700370190058020006),(1675,6107602969),(1676,0xfe06702b813c07e),(1677,0x7f02e80fc03d),(1678,14966595740),(1680,0x5502280b004401c009004000c004),(1681,0xce05b02b813c036),(1682,0xfe06702f015c08c02900c804000c004),(1684,0xee073835c1860a6),(1685,0x5f02dc12c027),(1686,0x7101c00a404c024),(1688,0x185031804800c004),(1689,0x28e04c0160070020004),(1691,0xf1077039c16e0a9),(1693,7248560169),(1695,50582903824409),(1696,0xf1075839c1ae0c9),(1697,0xba05502280e0064024),(1698,0x6302a814804a014),(1699,0x5502900c804a014),(1700,0x1fe0ef073835c16e097),(1701,0x7f01c00dc064026),(1703,0x7f01c00dc06402f),(1704,3758506029),(1705,0xff07703781760b7),(1707,0xe706b831c144092),(1708,8523726927),(1709,8523751503),(1710,0x7103701700a003f),(1712,0xde06b8324132096),(1714,0x5702a80f807001d),(1715,47834460725325),(1716,0x7802fc1620ac),(1717,0x7902a80f0064019),(1718,0x3bc1d60de06d82f817609f),(1720,0xff075836c19e0be),(1722,0x1fe0b7054829813e099),(1723,1040415),(1726,0x7f83c41ce0be),(1727,0xe606d01980ba055),(1732,0x1fe0e706783241520a6),(1733,5838921759),(1736,0x6e03381880be04f),(1737,32989107339299),(1738,0xeb05f02ec15e09a),(1740,47834460635158),(1741,0x550290110066025),(1742,0xff067030c17e0b7),(1744,0x7f83c41bc0be),(1746,0x10007f83b81760b7),(1747,0x38814406202c00f007000c004),(1749,37387153735700),(1750,0x5d01c00c803a014),(1754,0x1dc0e706302fc16e097),(1755,0xeb06f03701b60c3),(1756,69826572542011),(1757,62129655504975),(1759,69825901084719),(1760,8523669551),(1762,10402381883),(1764,0xbe05d829c14609a),(1766,0xe906f035c1920c5),(1767,0x5e02b814807e01f),(1769,32989107380244),(1771,7181205540),(1774,8523571255),(1776,0xfe07803580e005f),(1781,0x6b02e80a603a),(1783,0x7503980c6054),(1784,0x7803580e0053),(1785,0xf005d02600e003e),(1786,0xe605d02600cc03e),(1787,60480321019942),(1788,0xff06702fc16e0a3),(1789,0xff06702fc1760a3),(1792,0x7603ac17e0af),(1793,0xba04c00f0074032),(1796,0xfe07803a80fc044),(1802,0x6b033815c0aa032),(1805,1491001),(1810,0x3c019c0c2057028813c070),(1813,46734143463449),(1818,0xf007503580b8044),(1820,0x7f02e815007e),(1822,0xf206701f00dc064029),(1829,0xea05d01fc0d403f),(1834,0xe705f02dc15e096),(1835,0x5b01e0076033),(1836,0xea06b02e80fe06a),(1838,46734747664413),(1841,0xba05b01fc07e03a),(1852,0x5b015007e03b),(1853,0xf005b01c007e03b),(1854,0xe605b01e0076029),(1855,46734747664409),(1858,62129789599789),(1860,0xd605d01fc0be03a),(1862,0x7f03580f005f),(1863,0xe605d01fc0cc03f),(1864,0x610288136097),(1866,0x62009c03f017005c020006),(1868,0xe605b019807e03b),(1875,69826169856087),(1876,0xeb05f02ec14609a),(1877,0xe605b01fc0cc03f),(1881,0xf005b02a00d6033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready2 : fits4 (runProg 6 (evenMask 217) (yy_bank1,get4 yy_bank1 0) yy_prog2).1 yy_delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank2 : Store4 := carry4 6 yy_s2108728 yy_delta2
set_option maxRecDepth 65536 in
private def yy_prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37c093ca3311a5 0xaba06fc90511c2 0x101456841a38032 0x234c0d189311302) (w 0x21c06f88ff14f6 0x23b448289090106 0x70401780ad0062 0x42c59540ad807e)) (q (w 0xc447680ad0d4a 0x221a056c03f005e 0x1c8c44340df9892 0xf8c4c080f50217) (w 0xadc53a896700ca 0x2b431983b10d4a 0x23b44708083010e 0x704461802f0062))) (q (q (w 0x292c00e4031807e 0x5400987c30f8a 0x237416a89f2807f 0x32a464b88c880cb) (w 0x2ecc2e28adf09ce 0xfd446940ad8656 0x7065828b668347 0x3574116c0d11425)) (q (w 0x2b40d085b9033e 0x1940d1811f0382 0x18d471a802702ee 0x15ac4a082691c6a) (w 0xc401f81470ac6 0x199457c802f02a6 0x19601787130d4e 0xf9c3eb84d70519)))) (q (q (q (w 0x19145278a9b0d7e 0x4c01d87c5003a 0x1a9c33284e9002a 0x2be40188401003b) (w 0xbc38986a702a6 0x362c5c0406580ca 0x293c49f8a7107e6 0x229446384af0c8a)) (q (w 0x235c53b88dd11be 0x23843f388531042 0x5460c87c2815b 0x246a08fc3af1bf6) (w 0x1582091cb770246 0x1834264819f8dca 0x1c2c091808103fa 0xebc0a4811f0247))) (q (q (w 0x213c6b280b8823f 0x2e61fa88c9119e 0x68c04e83351766 0x15f40678e3519de) (w 0x158c2b482510ad6 0xebc056861d023e 0xbc57c80650706 0x172449640cf8062)) (q (w 0x8de4758903115e 0xe0c01880ad019e 0xbc57c8065075e 0x9460fe8b22819f) (w 0x2742b580b91c69 0x47c12880810ac6 0x2df4216838315f2 0x3205cc335075e))))) (q (q (q (q (w 0x2cb42b2400d911e 0x3208fc1410afe 0x2e40278345155e 0x47c0d7853d1766) (w 0xe0c1d780ad16fa 0xc40178af900ca 0x342af88d2801b 0x2b411b802f15f2)) (q (w 0xe0c0178af90062 0x360678065075e 0x1a9c01fc011007d 0x2be4018800d0cca) (w 0x3603283af005e 0x2ce460881e11b11 0x237446f88a515de 0x184c08d40ad94ee))) (q (q (w 0x32f43eb40b98062 0xebc6fd8011002a 0x158452981ea819f 0x1b8c37286e70522) (w 0xffc30681c30e16 0x8fc317411f884e 0x1bac2b4836908d2 0x47c2e489490292)) (q (w 0x2bbc52781c707ce 0x2be416c870b0c8a 0x33245a98afe823f 0x35946c5837905ba) (w 0x23a44ba88ad1132 0xe0c06784af023e 0xc41c180ad066a 0x1941d7800d0172)))) (q (q (q (w 0x1b320d7c02f15f2 0x1ffc5e3837906f6 0xb244588327106e 0x24143368645113a) (w 0x3405c8383035e 0x17620d7c065075e 0x219c5428eb300ee 0x226c4818a571066)) (q (w 0xebc6fd8c528387 0x193452285e283d7 0x37c45c681c2846f 0x2b40d788eb1212) (w 0x3405c80310706 0xbc57c8065075e 0xde40f38ca8835f 0x25d444c84f1060a))) (q (q (w 0x333408f8c9705ba 0xcd44c780cf0456 0xe0c0568b7309ee 0x3405c8b0b0062) (w 0xbc57c8065075e 0x3405c8ca3035e 0x280a067c065075e 0x1ab4608807703ce)) (q (w 0x2e342578d6514ae 0x240c457889b03d6 0x20cc3fd88eb1212 0x10e405c80cf10ce) (w 0xe0c1d7800d015a 0xc40178af900ca 0x1a9c008801c80ef 0x2be4018800d00ee)))))) (q (q (q (q (q (w 0x3603283af005e 0x51c66289410ac5 0xbfc6a986a715da 0x360178031001a) (w 0x31340708bc105f1 0x24fc1838aef06de 0x237473c88a50652 0x25cc41088d7116e)) (q (w 0x27ca00ec3350e66 0x91461680658cd6 0xdbc16183511952 0x2ecc4b9831b057e) (w 0x1ccc60987a71486 0xb0c0e94077866a 0x13dc15f840b173a 0x23a445f8b5f119e))) (q (q (w 0xcd45d987a700ee 0x184c6404077803a 0x5dc03b8c9f015b 0xbc3898383076a) (w 0xc6c45f40b98062 0xfc0bb8077070a 0x1f1201fc01d0382 0x4c3d784f7040e)) (q (w 0x1de65b8011002a 0x1ab436082991951 0x2092067c64513e6 0x47e01c80351b32) (w 0x33c45f83851159 0x369c36041af823e 0x47c0e1c64513e6 0x71c15e8ac683cf)))) (q (q (q (w 0x286c15f8b87009a 0x79c45f88ad017e 0x25cc60981af1486 0x79a05fc3350e66) (w 0x6be60981af1486 0xdbc4ba8613017d 0x1dc0bb81af117e 0x7405c8665007e)) (q (w 0xc4399833512e6 0x244a00ec02f0e0a 0x70c49d866d18c6 0x295c3d384f71aca) (w 0x2bbc522864519f6 0x2d4c63181d2807f 0x2e6172838509ee 0x340178af90039))) (q (q (w 0x2fe2c68ca4803b 0x90c12286b303a6 0x2e407086290c4e 0x2e61728385060e) (w 0x15ac65281bd152d 0xc2c0708c8f0d66 0x784121824508d2 0x199416b86290c4e)) (q (w 0x2274056804d0c26 0x234c05c831f064e 0xca45ce8a33110e 0xb942e48645070a) (w 0x22c4461817709ee 0xf8447088ed120a 0x743ff883710d6 0x2be42f580310a8a))))) (q (q (q (q (w 0x76006802f0e0a 0x240c45782e50461 0x7446f88eb1182 0x76006802f15f2) (w 0x1c6449a80e10189 0x1de03b8a76815b 0x16443c9841b1949 0x28cc1f78a4500b2)) (q (w 0x18ac5ce8d65007e 0x206445c88bf08aa 0x1e9c45b8deb0fbe 0xbe43a58c708173) (w 0xdbc6248c4d1572 0x237457782df127e 0x3163f3882111ae 0xb0c2ea85d71229))) (q (q (w 0xafc5d382f90142 0xb7c1b78c1b1572 0x80c6c441af8f4e 0x263c66681ae837b) (w 0x4220d7c4af09ee 0x30845198451037a 0x14dc15f4109835e 0x73c16f8c1b1486)) (q (w 0x20bc4748a1b1aca 0x1e9c25781090fee 0x1c4c1c180b9018a 0x2be42f584af0d4e) (w 0x2e600e800d005e 0x1b0426f8a511701 0x22fc3228a5713e6 0x37ac3ef88191096)))) (q (q (q (w 0x139c3644109916e 0x27cc60683d309be 0x31452783870e82 0x316429882111ba) (w 0x17244ac834d1511 0xb7c60980ce835f 0x1c4c33281af0fd6 0x80c6ba40cf823e)) (q (w 0x2e2c39188991106 0xecc0bb80cf035f 0x123c1218c58819f 0x27cc3a0895909be) (w 0x1e9c08f8177149e 0x42406280cf035e 0x5dc1d987130cca 0xc42a280b900ee))) (q (q (w 0xcd400e800d005e 0x2e60de812680ef 0x2e41f08d750215 0xc45c5889d0406) (w 0x1dc48288c311c2 0x389200ec01d001a 0x1de1d98df91b3a 0x2be4006801d045d)) (q (w 0x7cc592400d805e 0x22940218667003b 0x95a021c6b511b6 0x1e9c01f806f0b22) (w 0xa9c3338036807f 0xb0c15d8282806f 0x1ad43228a330d82 0x47c2a2803f006e))))))) (q (q (q (q (q (q (w 0xde0068043066a 0x1b0435f8d671701 0x1b0201fccd3131e 0x992021c2c70c92) (w 0xcac41288570a8a 0x1ad435888e711ae 0x229c473893903e6 0x77201bc00d006e)) (q (w 0x199c02480730b1a 0x208446d88b7114a 0x22f2039c7e710a6 0xd1a05cc4f701fe) (w 0x24e44c7822b03e6 0x334c27b85cf12de 0x1e6454340c58cce 0x1b8417682eb0e42))) (q (q (w 0x88c4b780c51142 0x263c05c86670b9e 0x1ce03984f7023e 0x235c05cc3011171) (w 0x342a2803700e6 0xfc45ce828e806f 0x20bc3fb871b0dc2 0x1dbc27b88fb10c6)) (q (w 0x19cc039c9130e86 0x23ec431882f0a8a 0x33e46e84f70456 0x8ac431882f00e5) (w 0xe3456b407389ee 0x1514067807303e6 0x2fa039c8dd11f6 0x23ec03980bf882e)))) (q (q (q (w 0x237447488ad04da 0xa2a01bc00d006e 0x1dda039cda112a2 0xafc0f982cb03fe) (w 0x2e9c1b7893f1486 0x22dc1c28b871026 0x229419582dd00e6 0x208446d8def11be)) (q (w 0x1ce01785450fce 0x1c54567895102e5 0x9c429440cf91fa 0x385417482e70f9a) (w 0x8ac4c785cf10ce 0x3fe332894f09ee 0x42664b81351255 0x244c4a689170ebe))) (q (q (w 0x42e1a5854510ce 0xe0c3d382dd13c9 0x37dc111810b1b42 0x13dc115898f01fe) (w 0x1cc08f867d017e 0xc40068037019e 0x348a07fc32b005e 0x22bc38a8acf12a2)) (q (w 0xdc018802f01fe 0x173c3998a8881ff 0x3407f80730566 0x254465b4073806e) (w 0x296207fc715159e 0x2e9c52181f114ae 0x3fc45c83851476 0xcac2e782dd1826))))) (q (q (q (q (w 0x235c45388eb11ce 0x1cc3f58857104a 0xdc0068031005e 0xb743e788dc806f) (w 0x3401b88e9115a 0x1abc67f83e0806f 0x1ca456a80ae80e7 0x287452b80e10182)) (q (w 0x23fc43587ff050e 0x8ac16e86b509ee 0x29443e5834b0a8a 0x241447688e109ee) (w 0x3fe00680371162 0x42e38a8acf049d 0xdc3e580ff1212 0xde0068031005e))) (q (q (w 0x3fe424856b1245 0x20ac3f980430385 0x236c47d80ff192e 0x354c35784cd0cca) (w 0x49e35a8031005e 0x5640d7c64503f5 0x28843ae810882b3 0x325c01f864710e2)) (q (w 0x2d94021822319a6 0x276c0ac80ff0b9e 0x24e40f0831d01a2 0x12bc266834b0a8a) (w 0x49c3328cd30d5e 0xeac35a802f1aa6 0xfe00680370062 0x28745ce865710e1)))) (q (q (q (w 0x13dc41787f70e36 0xfc46e80ff192e 0x334c35784af099a 0x354c09386650446) (w 0xdc01886b5005e 0xd0c377403f801a 0xc74068886510fa 0x239c6fb81e100f2)) (q (w 0x199401f88d711d2 0x340178d530756 0x15740b9403f806e 0x16443a140ff8d5e) (w 0x106c5438ca50cda 0x24390878f0f36 0xbb417583ef1492 0x1fcc3cf8a4f1466))) (q (q (w 0x23ec27b882b10be 0x12bc46d88bd0a8a 0xbc35a803101fe 0x1f1427b8c0e81ff) (w 0x36743d78a770022 0x1abc38983b31bf2 0xfc23d41098d6a 0x16440444127801a)) (q (w 0x10c32281c303f6 0x263c08f8c970cce 0x20b41ae40898a8a 0xdbc0e686b50e36) (w 0x218c4c7811f066a 0x12bc0938089117e 0xfc07f80310212 0xdc017800d05fe)))))) (q (q (q (q (q (w 0x235c05c88e88113 0xfe006803f0112 0xbc46d80cf0565 0xecc53b40898062) (w 0x2e646f8da112a2 0x354c1d58da10d5d 0x3fe03b8252819f 0x36841d98ba70f5d)) (q (w 0x2e427b80cf01fe 0x2242e7802f0062 0x45c30c84648173 0x3441318343022a) (w 0x23440f08079063a 0x131c1d589d31bee 0x2246a9866509a2 0xbc00680b912a2))) (q (q (w 0xae2044c03f006e 0x254401f88c1001a 0xfc05c8089005e 0x1f12044c00d006e) (w 0xecc6fc8d9d0022 0x2e64818da112a2 0x23ac6d089510de1 0xbc01f80b90112)) (q (w 0x93201fc0370062 0x23fc48288ed035e 0x83c47085451212 0xdc00687cb005e) (w 0x6c4cf400d807e 0x33e200dcc1d028e 0x288439080ad01c2 0xb6c11240378e6e)))) (q (q (q (w 0x1c2c058848512aa 0xfe59b869d075e 0x248c2b486e906c1 0x1c4c3858a77090a) (w 0x226017803119fe 0x1a8c1458d6d14ed 0x226018802f0112 0x2d0c37482550c79)) (q (w 0x5cc056c4851246 0x348a05cccff007e 0x2b427b8031187e 0x224018870b0172) (w 0x2e60178cff001a 0x1f45a181070421 0x38613e81471d52 0x270459240ff82e6))) (q (q (w 0x2fc11587a50b8e 0x348c00880150026 0x426111898f09ee 0xfc38780ff01c2) (w 0x5ca070c02f0062 0xfc07083af0212 0x1994044802f0062 0xfe00680b90d46)) (q (w 0x250423f81470ac9 0x35c45ab822115da 0x32da044c2ff0756 0x2e66b887131ada) (w 0x2b635180ad0e15 0xfc65b83af0171 0xc40178089015a 0x35b467f403f801a))))) (q (q (q (q (w 0x22605683e1075e 0x244c3a1876f06ad 0x329205cc385071a 0x1240f985f101c6) (w 0x2fc4c780b9170e 0x1b9451640e18656 0xed407fc70b01c7 0xc3c0178031007e)) (q (w 0x17cc20b80488213 0x22dc45288db1752 0x19943f388531042 0xba453e40498d3a) (w 0x88c59280b9122e 0x8ac42588bd017e 0xa0447e40b989ee 0x4545a282be822b))) (q (q (w 0xcac1c287a701c2 0x2e417284f70456 0xf9c28940b9931e 0x3866db881f0ad6) (w 0xf3432881ab1275 0x1f208ac2c91536 0x7d40b081b3028a 0xcf408a41179116)) (q (w 0x1c644bc8277022e 0x263c08f89130e86 0x2e740bb88af108e 0xbc00684f701c2) (w 0xe1c14b82be822b 0x228c2f98405022a 0x2fc5788b250b8e 0x2e445588a11a46)))) (q (q (q (w 0x1ec332861f0a8a 0xc401f8049023e 0xbc18681090d3a 0xecc0584049801a) (w 0x1f0a058cb370d3a 0x29dc01d823310d2 0x10dc008817312ce 0x24a403b8df90766)) (q (w 0x2c403d830d0e26 0x36da01dc02f0062 0x210205cc70f0dca 0xc7c29f887b1586) (w 0xc7418a80d101e2 0x7842f984050172 0xecc5928ba909aa 0x199403d8a7711b6))) (q (q (w 0x124058803f0076 0x1ee006802f0062 0x220205cc6e50d8d 0x13bc16087230686) (w 0x5cc38780b9117a 0x2e601780310162 0x38627b8c4101c1 0x712084c0310a59)) (q (w 0x7640f286370136 0xc7403e80d101e2 0x199459281e101ee 0x199405c80e10212) (w 0x12403d803f0076 0xafa04dc00d005e 0xcd460d8c971702 0x1ebc0b980bf173a)))))))) (q (q (q (q (q (q (q (w 0xe0c03b83b319a6 0x13dc08f898f0136 0xc4058830d00f6 0x12401d8665005e) (w 0x10ca01dc00d007e 0x784306860703be 0x1a74494832b1476 0x12645c82e5166e)) (q (w 0x171c45c884d11ad 0xc34475804911ce 0xbc006803f114e 0x219443e40498076) (w 0x78418e80d101e2 0xecc3898665164a 0x12405888e7196e 0x235c006802f0062))) (q (q (w 0x312443d403b8076 0x1de16f83588093 0xbc2428c9d0e15 0xee006803b0d46) (w 0x181a00ec6730039 0x255c16d8acb047a 0x2a74289407b890a 0x7f44f483dc8137)) (q (w 0x288436389351a62 0x75c0e783130ad6 0x2e745c5889d0136 0xbe443588370ffe) (w 0x325c22c836f05ee 0xb9447684f71c36 0x23842b484691162 0x6541c1869d1186)))) (q (q (q (w 0xc40588b3707c2 0xfc017803b0f96 0x2c2447040b9801a 0x1834202842711a6) (w 0x1ec3208909047a 0x1c2c05c848505b6 0xfc01d87cb0d3a 0xf2006c02f001a)) (q (w 0xee1d78dfb002a 0xbc0a9801b16fd 0xf200dc00d0062 0x2a9c499803b165e) (w 0x2d0c32e825506fa 0xfe0088b7e8077 0x64c03dc6e50ac5 0x1c3c01f842f130a))) (q (q (w 0x2cac0178da10d5e 0x22d205cc031001a 0x38645f88c11496 0x2ae41c281c11cf5) (w 0x2604092842901c2 0x6c05c8931133e 0xbc6d086af0cca 0x6e018800d1656)) (q (w 0x26043318a751aad 0x1abc00d8d4919e6 0x3401f8b2b1b42 0x260200dc02f0062) (w 0x6c0cc8195199e 0xbc0068031007e 0x18603088c08037 0x2e659b80e31351))))) (q (q (q (q (w 0xc4006801b007e 0x26d446d40e1805e 0xfc3728cba81c7 0x34017870f0062) (w 0x22f2078c0e10036 0x3a646fa40f7936a 0x358207bc0f7136a 0x3c407b810981e6)) (q (w 0xc401d803f080a 0xbc0068b2b0cca 0x12208ac0e10036 0x298458141179cf2) (w 0x314439981d9022e 0x4544c280d101e6 0x34018803b007e 0x2c3208ac01b005e))) (q (q (w 0xd240f082130bf6 0x10e40848317063a 0x260420280e301e2 0xc401f811501f6) (w 0x2cac332802f01c2 0xfc07f80e3801a 0x3c6006802f0062 0xecc078866501ed)) (q (w 0x260421a8109080a 0x38c49480e10332 0xc401f801b0076 0x331a01dc02f001a) (w 0x214077853b0246 0x14c44c086a712a2 0xc84452403f8862 0x3f4372894881c3)))) (q (q (q (w 0x2140188705007e 0xec2188981134e 0x26046da800d005e 0x3468084310d4e) (w 0x13340cf40e38076 0x2cac078c70f01df 0x3de01d800d005e 0x3f6264819f0e15)) (q (w 0x2602084c02f09a2 0x3dc1c18109045a 0x344a880e31472 0x12c207bc02f0076) (w 0xec00680f70a76 0x4262a184a681ef 0x15a437284cd0551 0x45659982171292))) (q (q (w 0x3dc08484251302 0xec042800d005e 0xed459540f781c6 0x21401880f7098a) (w 0x3de01d800d005e 0xec1d580f11aa5 0x37d2078c02f01ee 0x3d46f98c010452)) (q (w 0x11a4264898101a2 0x89c5958383033e 0x38c07b80f1098a 0xec006802f12a2) (w 0x8fc03b806081c7 0xe0c20284250c7a 0x2b44a381250dd2 0x21444c589251ae2)))))) (q (q (q (q (q (w 0x254407186a3090a 0xee01d800d005e 0x18626286ab1655 0x10bc1f08147133d) (w 0x109446940778862 0x1dc47f807314f6 0x1ce4848089120a 0x34447080f31735)) (q (w 0xfc10b807a80ef 0x45201fc3e1134e 0x23fc53d88d30a76 0x14c403b83e1007e) (w 0x241448480731302 0xc4017810b0112 0x1f8201fc03b001a 0xf84067807399e6))) (q (q (w 0x354c04480ef1aa6 0xbc01f83ab0e1e 0xfe01d800d0062 0x37a03bc4c501f9) (w 0x18403b898101ea 0x6c2628b2b0706 0xfc461800d005e 0x2e41f0401b8076)) (q (w 0xf8407f8b2a80c3 0x18447f85c71526 0x16044434061880a 0x22c4030898101e6) (w 0x17da030c3e11186 0x23fc2e387e103c2 0x199407d8981080a 0x18405883b31656)))) (q (q (q (w 0x34018802f07c2 0xc600d803f0076 0x251c20284250401 0xc344848031090a) (w 0x2384006802f0036 0x1afa006c03b007e 0x9141a8401b816a 0x2fc115893c805f)) (q (w 0xc945cf8c97173a 0x2784182403189ee 0x4400987c48077 0xeac387403f802a) (w 0x242c4ea88ae80c3 0x1ee1898dd280ef 0x2ebc471883b1166 0x172419a85e31522))) (q (q (w 0x224548890c8113 0x9b403d87ec8113 0x20bc4318905115a 0x2e8a03dc08911ba) (w 0x2743098bdf1052 0x305c69d85a1113e 0x2b74471883b0a3a 0x71c1b68a91175e)) (q (w 0x3452785e300f6 0x22632285c90b06 0x3404487c1120d 0x2da468d40898b06) (w 0x1ee3228a4f00f6 0x160c03d8b69120d 0x3403b8089001a 0x31447740778b06))))) (q (q (q (q (w 0x2404471883b120e 0x305c699407b8dfe 0xfbc26f84190086 0x29ec2f989f307ee) (w 0x21bc4838e090c2e 0x3448088e31006 0x146c37f871b0b06 0x1ee2c1800d00f6)) (q (w 0x3403d86ff1165 0x5a4566407b8b06 0x3403d890b115e 0xc1a03bc0770b06) (w 0x1d0203dc17d02f6 0x104429240898cd2 0x292403a85010b1a 0x2b60fb87670ed6))) (q (q (w 0x1e42058c5a10a2d 0x2a5c2fe85bd07ce 0xb8c05d82fa8173 0x161405c40bb8672) (w 0x13e427b88e48173 0x2e006800a818b 0x33e2d8800d0b65 0x149435d80050835)) (q (w 0x1cac3c984f71542 0x3be0cd80ce81c7 0x3c61f18b2d0915 0x28ba07bc5d70dc1) (w 0x3fe69880fd8c9e 0x42646089b71179 0x2c9a085c367170d 0xe444544115818a)))) (q (q (q (w 0x2ec41b38e62822f 0x45406288d68247 0x49e621800d022b 0x36a0a2c9d5114d) (w 0x90c1a840db86e6 0x22cc00688a882a7 0x21ba0acc58f0b0a 0x189a0b0c85b001a)) (q (w 0xbe20bdc46d0cf6 0x33f20ccc6df0672 0x67e4fa8c5d01e6 0x6be297819b16b5) (w 0x2d0201ec03d196d 0x298a0dec06704aa 0x172401f412d825a 0x4402080950fca))) (q (q (w 0xf201fc013002a 0x1f4201ec5830b1e 0x2544ea86fd149a 0x540098011123e) (w 0x540098011007a 0x2560d380d2807b 0xfe0b9803f0dc1 0x2e4a0b9c4bd12d9)) (q (w 0x3464006885d09f2 0x217427c803f007a 0x7c01e8d19001a 0x346400a80130022) (w 0x5400887f1007a 0x191446740118026 0x1c34269870e8027 0xecc00840158d56))))))) (q (q (q (q (q (q (w 0x1be415386fc803f 0x250c0c881b0807b 0xfe0268be901ea 0xec41d98b8f0021) (w 0xbdc0ad8bb48323 0x69e0e78003001e 0x8d20d8c6650075 0x1c420d41c199da)) (q (w 0x70e293852501ca 0x420e2c42716e1 0x33c20e6c6970d2a 0x1720e9c2030c22) (w 0x2b742b1405d82be 0x122411e857f020e 0x1040348067026e 0x2b84462406787c6))) (q (q (w 0x2434195806d037a 0x19c0f081d31166 0x7f41e18b2d0022 0x18ec31c8cf10c0a) (w 0x19e30886550d16 0xcac1b283830609 0x8f40a186e705ba 0x104008806700d6)) (q (w 0x2cb40f081fd07c6 0x18e41e18cf10c0a 0x1a2c48686550c76 0x1060e988b30c22) (w 0x12245fc8add12f5 0x446788605047a 0x18e424f84c300da 0xb4416986cf0c76)))) (q (q (q (w 0x1a2c30880410da2 0x1fc00840418caa 0x2422033c07d0102 0x10a42a140698cd2) (w 0x2d6a035c5390a66 0x6bc298407d97be 0x17445f2407f8a6a 0x1a141ce86fa8103)) (q (w 0x4de12e8368820f 0x420d7c2dd0645 0xeb400841dd8b5e 0x6541de41df875e) (w 0x23420cac36906c6 0x15b447c41e58e6a 0x7ae1d38d9483cf 0x24ea0e0c6150381))) (q (q (w 0x7da0feca4907da 0x1afa0ffc5c70b9a 0x3482100c6710f72 0x177c05d82fd02be) (w 0x2ee0638339001e 0x145c50686df00b9 0x31c19c86510176 0x1cdc6138d2080bb)) (q (w 0xb8c1bd8d208177 0x312c17d800f05fa 0x1a3c3488010841f 0x133c0cd80108423) (w 0x88626980ce842f 0x33a00dc6b50035 0x134c03f4223833a 0x89616f88c480ff))))) (q (q (q (q (w 0x89e386819d0e15 0x22ea05bc0b700cd 0x38ac45142298716 0x8b644588a510ea) (w 0x22ec45b8d1710ed 0x22045e688f0845f 0x79e0f388e28463 0x8ce35186a50021)) (q (w 0x3fa11ac5ad13f5 0xebc00840ff8182 0x23a455588ea847b 0x6b4442424d9192) (w 0x5660ac88a6849f 0x3242128c1ab0b85 0x1644af858b0a0e 0x1e2c3b28719126a))) (q (q (w 0x67404b42538f0a 0x95e2e48ab6812f 0x153c0a883d3125d 0x3447a42598aa2) (w 0x9963c6841a84c7 0x146c2c282631bc1 0x4434f811a84c7 0x9b627b89908237)) (q (w 0x236a08dcc3b0235 0x15b441e42318462 0x40600b810084e3 0x53200bc0170299) (w 0x27403340198032 0x5260a48066813b 0x19a066c0cd00cd 0x50c03340f981f2)))) (q (q (q (w 0x19e09e80668287 0x180a09ec5cf02f5 0xbfc085414d85fe 0x5ee2e382008217) (w 0x962100cc151325 0x10ec28942598046 0x1d0c1cb815284ef 0x54e17287211492)) (q (w 0x178c2f081cf03f9 0x1dac0fb41fd8e3e 0xa064c187ec84fb 0x34c40f18d210bc9) (w 0x206432880fd02de 0xa040ad87df1096 0xcdc16e82fb0182 0x22dc10989831186))) (q (q (w 0x348413981d082df 0x308c2e682739a62 0x3040b785e31806 0x332417d81af02b6) (w 0x1f7c42588190502 0xcdc1098983116e 0x20120b7c2dd1186 0x287405d41af8b0a)) (q (w 0x6bc45c814d117a 0x27e42898c2b07de 0x13e42b68a511a2e 0x212c40c800d1176) (w 0x332445082130fbe 0x4220d7c337116e 0x14ec6228535080a 0x17469d410981ea)))))) (q (q (q (q (q (w 0x75455f8a170dba 0x3fc4b1405d866e 0x42445a8c230226 0x2064528805d10ee) (w 0x75435a87df1096 0x1b7c0e540ff866e 0x1e340e141098db6 0x3f41f780bb0e8e)) (q (w 0x34ec4b185e50ca2 0x2ee664833703aa 0x356c4d5803d1d29 0x315406080bb0e3e) (w 0x3fc45c80290b1e 0x23140848a5100ba 0x75419b8cc9035e 0x22843ef884b1032))) (q (q (w 0x22d2014c8b71186 0xc54611880f0c26 0x80c698834301fa 0x2afc45e80c110ee) (w 0x206436e85c705f6 0x17645b87df1096 0x2ee17180c105f5 0x179407e83ef059a)) (q (w 0x212c40c805d0bc6 0x1b8202ec8b70fbe 0x34c405880ff85e6 0x1740eb8a211032) (w 0x22dc52887df173a 0x3046a340b19096 0x223402e80b105c6 0x230a02ec8b714a2)))) (q (q (q (w 0x3f42f040b1866a 0x73c5fb8c130b42 0x1b6c36f84fd0212 0x206401480b100ba) (w 0x22dc45087df1096 0xe0c4dd83c48053 0xbd470180d316f6 0x1de451085770a32)) (q (w 0x73c2d08c4f17ee 0x1f7c425881903ae 0x22dc27e86df0426 0x1b7c60981091bd6) (w 0x14ec01f405d916e 0x20e443b803f8686 0x1f7c4258819116a 0x59448740b18426))) (q (q (w 0xd0c07a8b7b0632 0x15ac2b688771176 0x2c41fa85131cfe 0xc5a089c6f5116e) (w 0x22dc62a80d11396 0x21dc66f883882cb 0x44c45c81650686 0x1f7c425881900ba)) (q (w 0x230c19a88b70426 0x13405c88b880bb 0x1cd445a80b10c2a 0x15b428a80c710ee) (w 0x231400688bb09f2 0x17646088b700ba 0x375c5f6827b1955 0x2c619b8c030bca))))) (q (q (q (q (w 0x348436e827b1a75 0xcdc06c82fb05fa 0xbdc01581d08173 0x3482015c27b04ea) (w 0x212c40c802b1a0e 0xfd405d81090fbe 0x9cc686402b87de 0x31c01585e30b9a)) (q (w 0x206405883f50172 0xcdc05d87df1096 0xcdc0848b9d14a2 0xa402e888d1306) (w 0xa645088b71186 0x16fa015c15b0a31 0x1be202ec59502fe 0x2e62c1852f0fea))) (q (q (w 0x1bea06cc1ad1339 0x343a089c6770726 0x56e328837903ae 0x596260829b0e31) (w 0x212c450873302c5 0x42468341638fbe 0x5411141af839e 0x19dc38c80fc802b)) (q (w 0x139c5c088090d8a 0x72e2ca8ac88387 0x3b20e8c4cb0445 0xbfc46281230362) (w 0x17f20d8c8c30656 0x2eb445d8605080a 0x1ccc49681b1001a 0x6c645c88b705fe)))) (q (q (q (w 0xa2111c5dd1a85 0x3441a041b18362 0xcbc37c858300d6 0x14ec01488c310ee) (w 0x10a430481e10cca 0x2472139c1b1134a 0x1fe4d2842900fe 0x9cc462800d045d)) (q (w 0x1fe0d8807f0a76 0x1dd40f881ef0391 0x2e7c39d8d2117da 0xfdc064831302e2) (w 0x144c28a8c2b1786 0xc942e384f90ada 0x212c40c8733116e 0xa417f88c30fbe))) (q (q (w 0x8be19588c28363 0x340d8c1b11175 0x313c65085f884e7 0x1b840d784fb17aa) (w 0x22dc2e38b5100be 0xa417f822f0e66 0x206428d8273118a 0x22f421c87df1096)) (q (w 0x58c45b422f80fe 0xa417f858f007a 0x58c13988c482c7 0x8bc45c807f117a) (w 0x58e2cd8d0280ff 0x1fc2f5800b0361 0x22340b780288017 0x22f430788c10c26))))))))) (q (q (q (q (q (q (q (q (w 0x1462005c07f0016 0x32419282dd1b5a 0x22d445b83f50052 0x11a014c8c30016) (w 0x125c28c8445018e 0x2fdc3968a21093a 0x282c0ea81d7039e 0x1fe1fa86db0bca)) (q (w 0x12540fe8c0313d9 0x179202bc057093a 0x5be5108d3101fe 0x1a2c4468d371141) (w 0x22f446080b10fda 0x22fc2e3865104f6 0x75c35689630bd2 0x39fc28b80c100ae))) (q (q (w 0xa41fa807f0a26 0x2c45a88c3116e 0x5bc40c884b0fbe 0x39fc28b80c100ae) (w 0xa41fa807f0a26 0x206400588b5116e 0x3642005c7df1096 0x62014c9bd0d06)) (q (w 0x5a00cce910326 0x1b3a00bc0190326 0x1f200cc60f09da 0x15e29a853101e6) (w 0x182a03ec2e701ed 0x772079c6110406 0xe5458d40f78b5a 0x17e415285f282df)))) (q (q (q (w 0x77611e870e8363 0x3da117c673104d 0x8f6385870d075a 0x161c2b784d90b79) (w 0x16145dc89f684e7 0xc74353801e84f7 0x184c4d742818c1a 0x1c646378cea8507)) (q (w 0x184c503428782c6 0x2c9414e862c8517 0x2cea146c6450c2e 0x2cf41a180af01a2) (w 0x159c68e8077024a 0x15ac37983b90ac2 0x1c5c41c8c2b1112 0xbd417885a117ee))) (q (q (w 0x288444f85e3039e 0x20ec1bc837b1a76 0x1ad41b6886f1006 0xfd432285c90c3e) (w 0x1de006851d07ee 0x1bcc23084a501e1 0x30ac444856b009a 0x21b448088390c26)) (q (w 0x16843b2828d0e2e 0x178c510889f08d2 0xde41bd8d3b00ee 0xdb443788031076) (w 0x19142e4861f0d6a 0x14741fb83f507ce 0x15b40f24077801a 0x20c0678c04815f))))) (q (q (q (q (w 0xe9c00840f1810e 0x4320f2c3630752 0x1eca146c1ad0676 0xa3e23f865b0afa) (w 0xa462888cf50b41 0xa3c4838e0915de 0x21bc41d836d17f2 0x1dc148428f9216)) (q (w 0x6ec4838e0915de 0xcd42bc828f0de6 0x21bc41d81e711c6 0x2434485856b0696) (w 0xb84690851280ef 0x14418141bb8dbe 0x20ec0d78d2080a3 0x56c615886f1006))) (q (q (w 0x243419a84471216 0x1440e78108851f 0xcd40ad828f0a26 0x200c41d807711c6) (w 0x1c5c486890b10de 0x42651683ba80ef 0x22cc085840703ed 0x84c2f58b1f0217)) (q (w 0x17cc2098c2c851f 0x42a148c82d045e 0xa44480828f0686 0x34c42f086430212) (w 0x79c5108767126a 0x1442b5857717fa 0x56c0e785a11c12 0x242c43788031076)))) (q (q (q (w 0x305450d821306de 0x304462890d1836 0x24346b5888905f2 0x89447188c506de) (w 0x1dc4868e39066a 0x1de26f806480a3 0xfe2084c58b04e1 0x922085c41b17a6)) (q (w 0x161c2de41e786ee 0xd0c05e427189be 0x144c5288d20817b 0xf5461a428f9856) (w 0x25e5ef80968523 0xa5e41b87ff1229 0x1c8437085050265 0x1ca439b85db0ec6))) (q (q (w 0x2d744354299804a 0x16142c78160854f 0x43c063885282c3 0xf2c1c18b7b107e) (w 0x23c5d7816110ae 0xa9c4218091011a 0x2f418e408d866a 0x19c03640bd862a)) (q (w 0x58619a87a680cf 0x19943898583175d 0xe0c1c8886f0d86 0x211c048809302c2) (w 0x582049c867011a 0x23604688470722 0xe0c5d785831b41 0xcd4048808f0796)))))) (q (q (q (q (q (w 0x236046886f0126 0x21aa047c6670d7d 0xcc49e408d811a 0x2cda010c08d0042) (w 0x1b2048c5830706 0x9540a1813908fa 0x6d449b409384ba 0x2c942e385e504f2)) (q (w 0x234011811f087a 0x145c2898e5d1afe 0xfec639811509aa 0xf3c00683e707be) (w 0x26d41184161891a 0x11242258115023a 0xf9427a89fd080a 0x21459e8161095a))) (q (q (w 0x64c59b800d0106 0x18e43468665031a 0x2cbc0a18139124e 0x2b7438786e5075e) (w 0xd9409c806d0126 0x2161d7836304aa 0x183c50082ad1311 0x4761738af6822b)) (q (w 0xd601980351445 0x3da09cc45b01ed 0x586386870b1c02 0x15a0c6c5c716c9) (w 0x15e30984290a76 0xce019803918bd 0xe641b833d1911 0x47c02b80331039)))) (q (q (q (w 0x2044410818d1056 0xcfc01a40338072 0xce41b8033101a 0x2c741ac826f0c49) (w 0x2ac05387750dc2 0xe8c2608ba100ea 0x297c1cd8bc51a9e 0x23401982e51242)) (q (w 0xe6309811a806b 0x245a053ce571185 0x234510411b811a 0x636046893a823f) (w 0x162118c08d0e6d 0x2343944059811a 0xcc046807484df 0xcc046873880eb))) (q (q (w 0xcc046872a854f 0x23401987188553 0xcc04687428557 0xcc0468912855b) (w 0xac60198934855f 0x2922159c0330e41 0xcc39242b58066 0x260198008856f)) (q (w 0x31ea15cc0330e4d 0x321215dc033011a 0x2e82160c08d0066 0x32a2166c033011a) (w 0xcc5de42d18066 0x23461642d5811a 0xcc51f42d78066 0xcc10042d9811a))))) (q (q (q (q (w 0xcc38f4201811a 0x23401989ce85b7 0xbb60468bfc85d3 0x313a17ac03317ed) (w 0x23468242fd8066 0xc2e04687cc8603 0x3442184c08d0611 0xb2186c08d0066)) (q (w 0x1682016c08d0066 0x26ea187c033011a 0xcc69243198066 0xcc5f9431b811a) (w 0xcc0468b90863f 0x2340198a5c8647 0x2340198b58864f 0xcc04684ba8653))) (q (q (w 0xcde0468bd4865f 0xcee046803308a5 0xd1e019808d18dd 0x2eda1a6c0331a61) (w 0x1ef21abc033011a 0x20e21aec08d0066 0x5c21afc033011a 0xc4a0b8c08d0066)) (q (w 0x2e02189c08d0066 0x2fb21b0c033011a 0xcc3a94367811a 0x5ae046816a86fb) (w 0xc6019808d0061 0x986046803304c1 0x26e04680330135 0xda09fc033027d)))) (q (q (q (w 0x290201bc033011a 0xcc6264397811a 0xcc04680ac8733 0xcc0468d20815b) (w 0xcc04680e28737 0x234019868881c7 0x234019820e873b 0x69e04681a6841f)) (q (w 0xe8e019808d14cd 0x36a07ec08d01f9 0x23412c40db811a 0xcc0b242598066) (w 0xcc0fe4165811a 0x23405841fd811a 0xcc04681c28163 0xcc04681528387))) (q (q (w 0xcc046825282a7 0xcc046822e84a7 0xcc0468286845f 0xcc046807e850f) (w 0x23401981ba80ff 0xcc046828e8377 0xa5e0468296851f 0x236019808d0531)) (q (w 0x47a019c0330239 0xac408f411d8556 0xece0d280e68533 0x232a1dac2b70ec5) (w 0x8c21dbc8f11422 0x155c2a9831f0ae2 0x161400688f68773 0x24121ddc8ed1d1a))))))) (q (q (q (q (q (q (w 0x19e43fb406980d2 0x39a1dec8030fe6 0x36ec37c43d58156 0x6941b043db8cde) (w 0x7e1d8801e87bf 0xb2a05bc311016d 0x23aa188c0750efe 0x1e5408f426384c6)) (q (w 0xab44bc81f48763 0x21c04180ce87c3 0x1c340e886388107 0x33e33a82ae810f) (w 0x183c34981150511 0x8e4142823a822b 0x1b04129824083a3 0x199c23b8b21181a))) (q (q (w 0x8ee2158b288473 0x28a2120c36d1b25 0x94e43f88bb0672 0x9f2142c32b115d) (w 0x32414c427d8572 0x59c00b42898182 0x59e3b682ae802f 0x1792022c0450519)) (q (w 0xaac0f4428d87f2 0xd1c08f41e98e92 0x58c01e82ae8533 0xfbc2e585e08573) (w 0x54409843398836 0x36d429c43e38142 0xf9e00f83e58862 0x1a9c35480730021)))) (q (q (q (w 0x1cc1f3871280e7 0xf9e4cc80f680e7 0x1cfc11a80f703b9 0x616239818483bb) (w 0xae42a8875f0261 0xc1a11ac5971322 0xacc3cc43ed813e 0xfee171813087e7)) (q (w 0xffe5f78a4512c1 0x100623585730a9d 0x2d84118809f0e9d 0xb7417c8a431426) (w 0x5f41e644038656 0x5f635c822f078a 0x1ee1c7807b078d 0x7ce0f9838d0609))) (q (q (w 0x2f0a205c965063d 0x7a207c8e109f2 0x1a4c4c480f3099e 0x21c385441195f2) (w 0xc7220bc6550d1a 0x105a20fc8071b92 0xff44a8441783ba 0x4f4237823887fb)) (q (w 0xb442e1413d88ee 0x26cc0d883e08473 0x1d41d241b18b8e 0x108628b88d8874b) (w 0x318c6dd8b130d7d 0x3bc0cb841e8847 0x3be1d586990442 0x65e6d08951003d))))) (q (q (q (q (w 0xe645518493023d 0xff4321865511e6 0x286c52183c5057a 0xb7c19a836f127e) (w 0x3dc47288bb0fde 0xe0c47b871508b6 0x2362110c197003e 0x173c16f83999512)) (q (w 0x1c34478868d11e6 0x3dc47282211312 0x22ec38a845b032e 0x17ac1be83b68443) (w 0xb2c05681c10eee 0x85420382bd112a 0x71c63581e1036a 0xbe45708a43078a))) (q (q (w 0x1fbc47288591436 0xe14172832b0d6a 0x2b647b836f1152 0x39c165877d0eb1) (w 0x854203809f01cf 0x6a452183c51892 0x884454838515c2 0xbe45b58c1b11f2)) (q (w 0xcd416f86b51436 0x146c47b88bb06de 0x2dac11088f8836b 0x2b645d81b5015a) (w 0x55418c80a118f1 0x167c1e283c71572 0xdbc17c88f90452 0x23dc19a88bb05be)))) (q (q (q (w 0x7063bb82ca836b 0x163452183110789 0xe1403d81f31c7a 0x65c57c88a911e2) (w 0x1ad40568583036a 0xdbc47b833505be 0x6dc1a741b59176 0x1fbc065813305ae)) (q (w 0x1d8c155874b05be 0x28455c40cb854e 0xf1462482c30196 0xbe450d8afd1486) (w 0x23dc19a82df06de 0x171424e86be8197 0x23d43f782d1031a 0x71c64b88d8838f))) (q (q (w 0x23d442c82c70782 0x23dc19a836f036a 0x35720e3c8bb070e 0x71c1e685b70b72) (w 0xe1c15d87130cca 0x6d447a80cb0706 0xcd45c488590b1a 0x160c45d836f11ee)) (q (w 0x65c45440cb8a36 0x41407341c7944e 0xf142038215013e 0xbe457081a91486) (w 0xe140da807b1436 0xcd40e381971152 0xdbc16f834b11ee 0x160c05640e791ea)))))) (q (q (q (q (q (w 0x2b647a834b01ce 0x2ae40d581ad18e1 0x5943a582f90402 0x2dac1e383c502fe) (w 0x2b447c822915e6 0xb7c1a588f7066a 0x136c03240ad86de 0x4cc3b1826f054e)) (q (w 0x5e40508295059e 0x1fbc1a88ab9036e 0x2b41e28a431436 0xf1c16f82f902aa) (w 0x1961b788f7066a 0x39e3f78cad0471 0x191412480a50119 0x193c2ed87650dc2))) (q (q (w 0xf0416886c501fa 0x73c0eb80e702aa 0xbe450d80ad0fde 0x23dc19a82df06de) (w 0x23603283870712 0x39e1e082c701cd 0x16dc2dc8cd70e25 0xcd41e6808d0b06)) (q (w 0x8a447c838311ee 0xdbc056834b00ca 0x1eac286857a811b 0x5742ed826f0dc2) (w 0x1afc3f785c51552 0x232c01f8252820b 0x199408284e705a2 0x160c065871311ca)))) (q (q (q (w 0xb2416380e7112a 0x286c3f7808d0782 0xe0c47b833505f2 0xe1445483870712) (w 0xd2c032822911f2 0x19616f836f015a 0x23655882e70609 0x11c2056c38f055d)) (q (w 0x120c03340cb8762 0x954049801108f2 0xb746a7406784b6 0x39e28186e08127) (w 0x5e0f2801706d5 0x23da082c1d51a59 0x3ec29c4133866a 0xacc1718c1282ab))) (q (q (w 0x145c24c83ef023e 0x145a0bcca8d1896 0x1bb444a417f8f62 0x2cdc47986650406) (w 0x354c34988f50756 0x64c37389ac8353 0x1a9c00881a9063a 0x30141d580611aa6)) (q (w 0x6a603288ba8327 0xeac0d441938326 0x35f408288f48353 0x22540f081a90266) (w 0x31fc30641058406 0x41418e819b042e 0x64c1f380830352 0x354c12d80f6820b))))) (q (q (q (q (w 0x1dbc18441339a16 0x37dc15183d908e2 0x1bec605863108ce 0x23e42c988f30cf2) (w 0xaca0c9c8f30b9e 0x1c5420b419b85c6 0x17020dac8f50353 0x6240d28a2b0d7a)) (q (w 0x1fbc327818d055e 0x217425783ab1152 0x1b820c4c3ad075e 0x23642e381c785ea) (w 0x7c40c4849d023e 0xb74608832103e6 0x1fbc1c183ab1152 0x23dc19a80651176))) (q (q (w 0x18e20c4c37b06f2 0x21403382158466 0x85e597836506c6 0x85a110c0651176) (w 0x19445d836d0312 0x8820c4c64311e6 0x69418542218c86 0x1fbc47285250432)) (q (w 0x6ec2dd8bd08453 0x194410c889502fa 0x5c5288cd1072e 0x3dc2d6825b11b2) (w 0x22a46a985830452 0xb8417182dd105a 0xcd43f786dd0dbe 0x5e47b80651176)))) (q (q (q (w 0xdfc07b825b1681 0xaca07bc0651176 0x31ac6568231039e 0x160c07b88e514ca) (w 0x2fe424688f30fde 0x9e417c80651176 0x62447b833505ee 0x62411080170e26)) (q (w 0x73c0e3401791e6 0x9e4609811f0b8e 0xcd43f782f711b2 0x19445d8bf9091a) (w 0x1f8447240f791ee 0x17cc45481e10616 0xb8c16e882d0bea 0x5dc07b86dd05c2))) (q (q (w 0x88400b86650466 0x23dc19a88f30fde 0x27c60340178312 0xc8415782d705f2) (w 0x69425782dd1576 0x217445482c30d72 0x2bf41e283c717de 0xeb41d783ab16c2)) (q (w 0x1fbc0c480170706 0x23dc03288bb066a 0x19445d88f9036a 0x1b9c386401791e6) (w 0xa441fc40f791f2 0xb7460985c70bc2 0xabc57e8787074a 0x1b040bb84df06c2)))))))) (q (q (q (q (q (q (w 0x19941198a3d0d7e 0x1fbc5fc848d01ee 0x23d400b833503f6 0x19445d88f30352) (w 0x8ca07bc8f911ee 0x5f603288bb010a 0x22ec0a78927042d 0x3040b8414f80ca)) (q (w 0xcd417c814f11b2 0x61c1e3414f91ee 0x1494293830b034a 0x354c099858311ca) (w 0xb8417182dd1152 0x7ec3f7814f0dbe 0x22ec0d488f5066a 0x53e0be88f700ca))) (q (q (w 0x1cf408f85910925 0x5c41588009055e 0x178c0e785e103fa 0x13f446c40098b8e) (w 0xbc437082910012 0x171c2f085e302f6 0x3dc0a7837906f6 0x23d400b81fb0fde)) (q (w 0x19445d88f30352 0x17b435f40f791f2 0x2ac06e86e105a2 0x1afc272811e81bb) (w 0x53e2e885ed0562 0x1b842f082910011 0x290c0f880dd029e 0x12bc16e83211822)))) (q (q (q (w 0xeac57e885d1152 0x3dc1c183ad075e 0x5c0d488f503f6 0xcd447c87ef11e6) (w 0x2647b80651176 0xf6423881b907e5 0x11dc3148ad11272 0x199c04784e509be)) (q (w 0xe6447240178b9e 0x32a06ec71503ba 0xbe423b804306f6 0x139426f8005014a) (w 0x2f0c333808f002e 0xcd43f780dd11ea 0x173c47b80651176 0x23e077870c8087))) (q (q (w 0xeac38a8da103ba 0xb7400b88a911ea 0x22ec3f7804305c6 0x18200bc61f00ca) (w 0x22a4021c3ab011e 0x1c5406e81dd05ba 0x23d2030c0651176 0x173c00b80610c8a)) (q (w 0x2647c80090c3e 0x172c11182890a2d 0x6bc3708b9d051e 0x13f41cd85e0802f) (w 0x56c0d780170db6 0x23ca030c3351826 0x23e0d480dd0b92 0x6bc00b82f501f9))))) (q (q (q (q (w 0xcd4609815b00c2 0x23d43f782dd11b2 0x22a416e808f11ee 0x23c403288bb020a) (w 0xfe2004c8f90012 0x1b6c6a240178926 0xd400182cc80c3 0xfb201ac99505ca)) (q (w 0xb5c46c408f8146 0x1fbc08182cd0006 0x1bec4ca8afd1aee 0xb7452180931356) (w 0x1ac00488f7066a 0x26ac472832101a2 0x29600486fd0b06 0x32e43280d100d5))) (q (q (w 0x50c44940dd8206 0xc743318119016e 0x14e4217895d17ae 0x236205bc0f517d2) (w 0x22a405b887f01ba 0x1bf44728583014a 0x2403288bb1356 0x3ac1bc8b74814b)) (q (w 0x3aa077c86505da 0x3de1bd80c316ea 0x21940778c2b01d5 0xabc156875711b2) (w 0x35dc3f781ad133a 0x2405283910726 0xfd405840eb8a36 0x23640ea8c1717b6)))) (q (q (q (w 0x2dc2c181d51a5a 0x225462281e11196 0x21fc07a8b7b063a 0x23dc19a87ef01d6) (w 0x45c03288bb0706 0x392058c009014a 0x5e43ab80c1018e 0x9b468382ab055a)) (q (w 0x1fbc46c8aa1018a 0xe4c47b8d77066a 0x2e2447280a50722 0x29600486f50162) (w 0x7d40dc8007146d 0x29bc14e81928163 0x1bd44798ae50d5a 0x17c157876d00ca))) (q (q (w 0x23c40048d771b82 0xf444da40c5814a 0xb8c37b85e5056a 0xcd45cf83ff03ae) (w 0x84c57d40eb8b8e 0xe441f0831d062a 0x17c6bb8383022e 0x2405288f11b82)) (q (w 0x2ac166410583c2 0x1e8c16e832104ce 0x17c416c866103ea 0x41457e86fb023e) (w 0xaac19a87ef01d6 0x17c1568979055e 0x23c42e38d771b82 0x1bd45c488f7014a)))))) (q (q (w 0x1d1208bc0090b1e 0xc0038d07035e 0xabc19a858f022e 0x246bb8dc100be) (w 0xe47b80a511e2 0x32b42f2849b06cd 0x3c0e78ab1173e 0x1e2e3833505c2)) (q (w 0xf84472831b18d9 0x2b4c2f88007020a 0xc37e89d50df2 0x17c15687570fde) (w 0x23c40048d771b82 0x31430f88f7014a 0x7 0x0))))))
set_option maxRecDepth 65536 in
private def yy_delta3 : List (Nat × Nat) := [(1,14630469671),(4,14630764634),(5,1523770),(6,2089179),(7,3758383124),(8,13825851550),(9,0xea06401c40da048),(10,0x4001fe0df06b02fc1740b6),(11,0x28805e02a012008a042),(12,0x4001e20ee076039c19e0c9),(13,0xc803881b80d8054),(14,62129319632943),(15,0x7f833817e0b7),(16,0x13809802e0160078038009),(20,69825901379663),(21,0x5c02a811007a01d),(22,0xce04e026010807002900f0070024004),(23,0xd603e01e00ec064023),(24,0x3c819c0ae05501b80c805c004),(25,0x18d02100dc066004),(26,0x7f037815807c03b01c00dc03c018),(27,0x2b814809804201c00dc06402c0110078038004),(28,0xeb073832415209e),(29,0x3b81d00e701f00e006e032),(30,8523595823),(31,0xd706482dc152099),(32,0x1fc0f1075839c15207e),(33,0x4001fe0f107503581760b7),(34,40134926082070),(35,0x8400a0030009),(36,83568521363515),(37,0x840120050009),(39,13423149193),(40,17047617662),(41,0x6b01fc0dc054),(43,0xe706b8324152099),(44,0x19902600b0038004),(45,8523276326),(46,8523579423),(47,8523669583),(48,54431530131476),(49,69826169856062),(50,14630469691),(51,0x1d60cb05d82ac14409b),(52,0xf007501fc0f006f),(53,0xe706f035c130096),(54,13691617436),(57,0xff07383781ae0b7),(58,0xca813805c01e),(59,7584178255),(60,0xff05d82e016e0a6),(61,0x3c01c00dc06401f),(62,58829375463459),(63,0x550298124038004),(64,56630956286002),(65,14967029935),(66,0xff07582f017609f),(67,0x4001fe0ee07603ac1be0d6),(68,69826572542026),(69,4026982436),(70,0x6c01f00e006e023),(71,0x3e01c00dc02a013),(72,0xff075839c0be03f),(73,69822746910767),(74,0x9801c007803801600a003a019),(75,0x74039c1be0bf),(76,0xb705381e00cc028),(77,0x1700aa05201e00e0064015),(78,13020446739),(82,15503933530),(83,0x5d02d80f0033),(86,0x18802700fc06e02e),(87,0xf006401c00b6055),(88,0x52824c06e03581880b404e01b00b8050027),(89,0xea07302d80fe05e),(90,0x7803200a8051),(91,0x1ce0de06b82ec16e099),(92,0x1ce0df06b829812e07f),(93,46733002571795),(94,0x1ac0be05b82a414c09b),(95,56630687998031),(97,1946361878),(98,15705260122),(101,0x1ce0de06b82600aa019),(102,0xc20510274132095),(103,0x31007f03881bc05c01e),(105,0x4c00e003c01c00b0050020),(106,0x7502a00d8044),(108,8523472921),(109,0x18902600f4076004),(110,0xe706f035c0aa019),(111,83570937282619),(112,0x5b015007c016),(113,0xcc05e02b815409c04801b00b803c018),(114,0x22c03600f006002e012),(115,53881908641811),(116,0x22c05601b0078030017),(117,0xc481fc0f206702f80b4044004),(118,0x5d02d80fe06e),(119,0x18908b01740ac05501b0078032004),(120,0xff07383581760af),(121,0x1e20ee073831816e0a9),(123,0x22c05601b007803a019),(124,0xd706102dc144097),(126,0x18403881b4038004),(127,53881572990997),(128,0xd605b028c13c097),(131,69825901060143),(132,6107602975),(133,0x33015009c04c024011c08a042),(136,0xee07603ac1760a3),(137,8523751471),(138,0x4001fe0f107383401920a8),(141,0x3381380840370138078024004),(142,0x13809802e0160078038004),(143,0x18402600b0038004),(144,0x7f02e8150054),(145,0x7f02e816c03f),(147,14362329171),(150,6107389983),(153,0x3fc1dc0eb06b82f01760b7),(155,0xeb05e02ec14609a),(156,0x2000ff078837c1ae0b7),(157,0xef07503301960c2),(158,0x3881b00d606702d815009004501700b0044004),(159,0x312071027013007c03b01c0078038004),(162,0xd605b01fc0bc056),(164,0xdb06102ec14409b),(165,0x1e00c803801b00c4055),(166,0x1fe0e706b82dc150079),(169,0xd604e02100f00760370110078024004),(170,0xde06b831816e09f),(171,34088618950685),(172,0x6b02d80be036),(173,7583760429),(176,0x2000ff07703b01d60d7),(177,8523571231),(178,0x185037817c06201e),(179,0x95813805c01e),(180,0xf007503980fe06f),(181,0x13806c02e00f006002e012),(182,46734814674973),(183,69823015354399),(184,0x6c0338154038012),(185,56631426277455),(191,0x6202a8148088033),(194,0xa504680d405c02d814809c04c02100e8038015),(198,0x18902600b0038004),(199,50583239802947),(200,0x3fc1d00e706482fc16e0a9),(202,0x1fc0bc05d82d815c0aa),(203,0x7f83c41bc0b7),(204,0x7902980f0032014),(205,0x18d02100cc044004),(207,0xf1073835c192099),(209,0x6401e00aa045),(211,0x2a0130070032016008c030004),(215,5704712227),(216,0x19c09c04601b00a004401e),(222,0x7703ac1760ad),(224,0x30807001880b8058028),(225,0x3f81c409c04c0248078038004),(226,0xf1077039c19e0c9),(228,0x25406a03100e806402e0160098048023),(229,8523481119),(230,0x7883bc1ce09e),(232,0x1d00b805682a414c088),(233,0xf1075839c16e0a9),(236,0x5d0260074016),(237,0xea07302e80fe05e),(238,0x10007f83c41ae0bb),(239,0x7f833817e0bb),(242,0xce05e02ec16e0aa),(243,0x9501a8076032016008803a01a),(244,0x1fc0e0051026012005c01e),(245,0xeb05d82dc15e09a),(247,62129319567395),(249,0x6701c00dc06402f),(251,0x24c06601700a004e022),(252,0xea05b01fc0d405e),(253,62129655570479),(254,0x31206c0160070024004),(255,0x12603180b8050027),(256,0x37817c0b405501f00f0076038),(258,0xff05b82bc146096),(259,7181320251),(262,0xbf05b02a014e0a2),(263,0xaa04501c0090028004),(264,0x7883bc1d609e),(266,0xff07603ac19409e),(268,0xe206d02f00f0070020),(271,0x73032c1900c7),(274,0x7f02e80fc033),(275,0x8003fc1dc09f),(277,47834259185695),(278,0xc805b02a0130036),(279,0x18803881bc0ce01e),(280,0x18c02600b0038004),(281,0x7f83bc1d609e),(282,0x7f02e016c0ae05201d0078038012),(283,0x6b03100f807002d),(285,0xeb06b833c1880c3),(286,0x10007f83b81ae0bb),(288,0x5e80e0064023),(292,0x9501a807803b01900b004401a),(294,0x1e00ea06b03200fe056),(295,0x7802600e0021),(296,6308888605),(299,7181320247),(300,0xbc05c02d8148098045016008802a012),(304,0x7103601780ae04c024811c038004),(305,0x7803580e005f),(306,0x30a066027012008e042),(310,69824827531343),(311,0x19102600b0038004),(312,62128581730383),(313,6107553869),(315,0xb80550290144092047),(317,0x5c02d815c032015),(318,0x33010805c0280138088024004),(319,0x2a00700288138098048),(320,0x3fc1ce0c605b82b814c096),(321,0xee073832416e0a9),(322,0xf005b01e40e0039),(323,0x18503f81ac0b602e),(324,0x154098042016008802a004),(325,0x39c1920b805b82c0152088),(326,0x5100c40540260120084024),(327,0xb805502900b0044004),(331,0x1e009c042017008803c012),(332,0x3f81bc0d604c0160078038004),(334,0x12a01d00b0056027),(339,0xc8813805c01e),(340,0xcc813805c01e),(341,0xc2813805c01e),(342,0xc6013805c01e),(343,0xc4013805c01e),(344,0x1850210088024004),(345,0x18d0210088024004),(346,0x1890210088024004),(347,0x1910210088024004),(348,0x18803f81780b604e),(351,66524614713392),(352,0x3f81bc0d602c0148078038004),(358,0xde05602700f80700370190078030012),(362,0x3f813809803f01d80b0038004),(363,0x2a813805c02c0110078038004),(365,0xc4818c024004),(372,0x3f81bc0d602c0120078038004),(374,0x18902e8154058004),(378,0x18502a814c044004),(382,0x18902a814c044004),(384,0x2f813008e03f01700b0038004),(385,59379802611780),(388,0x18802f811c07e02e),(389,0x33815c08e02e0110078024004),(390,0x30a04e01c00dc064016),(391,0x550228094038012),(393,46733874995221),(399,0x18d02d814c044004),(400,4161200150),(401,0x5e02d814809c04a01f80e805c012),(403,69825901322325),(404,0x6240980420148070024004),(406,0xec07582f01760af),(407,0x7f03801a80cc05e02e016c0a401e),(411,0x3381540a604e01b809c03c004),(412,0x5180d806602a8138090047),(413,0x71036013809803801b80b003c01c),(416,30790016876566),(419,0x18503f81bc0d601e),(422,0xc2818c024004),(427,0x2d813008403b0160088036004),(429,0xfe07503980de054),(430,0x1fc0e006a03300f805c01e),(431,0x5502400a0032004),(432,0x1c409c04c0188078038004),(435,0x1c00da06a02600b0038004),(442,17047027771),(448,50583239548948),(461,0x15408a02c0110070024004),(462,0x1f80de06a033013805c01e),(463,8523309087),(465,0x6c03381700aa01c),(466,0x1f809c03f01d00d805c01e),(473,0x22c056010806002e012),(474,0x11b0210088024004),(476,0x2f016c09804a0160088034004),(477,14362280031),(478,0xfe07503980de005),(481,0x78839c15e0a9),(490,0x22c0560298078030017),(491,59379332751380),(493,0x7f03881b00ce04f),(495,0x1c409c04c0188084038004),(497,0x11a01d0078036015),(498,0x3b81ce0de06b833c17e0b7),(499,0xff073837c1ae0b7),(500,0x2280540298070030015),(501,69825095983126),(504,53881774465043),(509,0x23403a019807803801b),(511,56629010038829),(512,0xd605e02d81540a404d),(513,0x3c815009803e01e00dc038004),(516,0x6b02d80a6036),(517,0xc6816c0a6022),(519,0x78035819c0b6032),(520,0x2000ff078839c16e0a9),(524,0x28c056027012008e042),(525,0x28c066027012008e042),(526,0x7502a00d403b),(528,0xda02d0148088014),(529,0x71036015c0a404f),(542,7248601156),(554,0xf007502e808803a),(563,69826169856070),(583,0x14a02d0138096045),(597,0x7f02d80f003f),(603,61028600242249),(625,62127574949958),(654,0x7f03200fc045),(672,0x1fe0f1073832417e09e),(716,69825901322319),(766,6107619398),(767,0x73837c19e0a6),(812,0xf107703ac1760ad),(815,0x8a01500a603c01c00c8038018),(816,6577430605),(854,876589),(869,0xf006401c00d8062),(874,69826572541993),(875,0x1fc09803f0154078032),(876,0xea06b01fc0d4016),(909,15705358435),(920,3252489),(921,12483739699),(934,3219733),(941,3350807),(942,3186971),(943,3219739),(946,3186987),(948,0x73019809c04c01700b003c01c),(950,3219755),(951,3219787),(960,0x4c01600a0042009),(963,3219781),(964,3252549),(971,3219805),(977,56631023476761),(980,0xec075839c1760af),(982,0x8003fc1dc05f),(989,0x1d40c805d02a00aa03a),(996,69825163092048),(1001,1245189),(1002,0xea05b01fc0d403f),(1009,69825901346863),(1010,0xff075839c18c0a6),(1022,66524614721561),(1029,0x8a0150078030014807002a012),(1033,56628808704041),(1035,0x42009003801800a4048018),(1041,0x7101e00ec06e029),(1046,0xe206703100f007002f),(1066,11208081511),(1081,0x5d01fc0dc054),(1160,0x1e00ea07301fc0e0026),(1171,15906726044),(1173,46730989191187),(1174,53881908928567),(1186,0xce03e01c00dc064029),(1189,0xff077035c17609f),(1191,0x7f83c41dc0de),(1193,60480320782378),(1196,62129789820970),(1201,53881774612516),(1204,6107602949),(1205,0xe706b832416e0a9),(1215,0x6e033818809e049),(1219,8523571262),(1220,0x10007f83c41ce0be),(1222,47834460618777),(1223,5839167493),(1224,69824827506767),(1226,8523472958),(1227,0xfe06f82fc16c0ae),(1229,0xba03c00f807801a),(1230,8523472928),(1233,12214804485),(1234,0xee074039c1ae0c9),(1238,0xff05e02ec16e09a),(1240,0x28806c02a0130090024),(1241,6912786470),(1242,7382818886),(1243,69826572509254),(1244,1884165),(1249,14027415752),(1250,30790016860180),(1252,62128715800608),(1254,0xe206f02f00f8070020),(1256,62129789829167),(1258,8523595831),(1259,4026990597),(1260,8523538487),(1263,14361993221),(1265,8523726903),(1267,69824827318327),(1269,50583642497056),(1271,0xe705c02dc152096),(1275,6107619350),(1285,59380205264969),(1290,0xce05f82ec16e078),(1291,50583239802905),(1292,0xf007501fc0de054),(1293,8120655908),(1294,7584145453),(1295,0xea07301fc0f003b),(1298,0xee073832418c0a9),(1304,30789345812518),(1306,50583239802909),(1307,0xa501b80d606202d013808402a),(1310,62129789829193),(1313,34088618967085),(1314,34088618926117),(1315,50583374045257),(1317,62129789821001),(1319,7584178244),(1320,5704925213),(1322,8523538463),(1323,7181344845),(1325,0x5e02ec15e09a),(1327,69825297080375),(1333,59380205199433),(1334,51682885541955),(1336,62129655324720),(1340,69826572542039),(1343,0x7f01e00ec070019),(1344,8523571259),(1346,0xf007502a00e006c),(1348,53881908928562),(1350,50583374045204),(1351,66523809259540),(1352,69826572542046),(1354,50033618231376),(1355,50583374045252),(1356,50583239802953),(1357,62129789829161),(1360,51682885672982),(1362,6308986905),(1364,7315496992),(1366,32989107265556),(1369,62128715956297),(1370,0x6702f015c0aa049),(1371,6577340471),(1372,4161232922),(1374,0x26007001e80c405c028),(1375,0x5501c00c8048019),(1376,0x5400e005e02e0138098048),(1388,62129655382057),(1391,0x7101c00dc05e020),(1392,32439351566374),(1394,69826169856094),(1395,69825095966745),(1396,62128581582873),(1397,0x1d40be05d82b814409a),(1399,7584178212),(1401,8523726907),(1402,0xee074039c1520a3),(1404,0x7f83c41ce0de),(1406,4161208349),(1407,0x7501a809c04c01700b003c01c),(1408,34088618819613),(1411,46734613487686),(1412,62128111820870),(1416,0xf005d01fc0e005e),(1418,6577340435),(1420,69824827285535),(1423,0xe705f02e016e0a9),(1426,7382818854),(1432,8523726939),(1434,69826169856091),(1435,0xff075839c1bc0be),(1436,11274977317),(1439,0x7501c40da054),(1443,0xd704b01fc0dc047),(1445,0xfe07802d80e003f),(1446,69825095983174),(1447,0xee07582f81760a3),(1449,0x6f01c00dc06402f),(1457,0x5d02d80fe05e),(1461,8523595835),(1463,0x1e20ee07582ec14609c),(1474,0x1e00ea06b03200fe048),(1477,483369),(1483,15435849812),(1484,0x7301500a4032),(1486,5704925261),(1487,56628607336493),(1490,58830784667689),(1491,6577340475),(1493,50033483989069),(1505,58830784970802),(1509,6107602964),(1512,62129789599785),(1518,51683154042953),(1523,58829979541554),(1524,0xde06c035c16e099),(1527,59927544922157),(1530,6107603017),(1532,13691756731),(1533,0xeb05e02ec15a09a),(1535,0x1fe0ea05d828813e09a),(1541,0x6e035818809a02a),(1542,7584202829),(1545,46733002686493),(1547,6308929565),(1551,50583239729177),(1552,0x7503580c6056),(1556,8523579471),(1557,6174711827),(1561,0xea06b01c40da056),(1564,15704457315),(1566,46734747705364),(1567,6912884791),(1570,0xe706b832416e099),(1571,11274756136),(1572,4161232921),(1573,3758465044),(1578,69824827531286),(1579,0xee073835c1920a6),(1582,0xf1077039c1ae0c9),(1585,61028734484559),(1586,51682885197843),(1588,0xea07301fc0f006f),(1590,0x4580bc05702300d803c018),(1598,0xf007301fc0de054),(1606,6308864032),(1610,62128715956301),(1611,5839167517),(1618,51682885673030),(1619,0x1b00b804f026412c088),(1621,59930027982904),(1625,62129789575237),(1626,62129655324713),(1636,62128111853609),(1637,69826572542014),(1642,0x7f02f815409e049),(1649,0x7101f00f007002f),(1650,0x2100500248110050018),(1651,0x9501a807c03c01d80c805c025),(1652,0x5e02e016c0aa01a),(1661,884741),(1667,671779),(1669,0xff05e02ec16e0aa),(1675,6107602969),(1684,0xee073835c1860a6),(1685,0x5f02dc12c027),(1686,0x7101c00a404c024),(1691,0xf1077039c16e0a9),(1693,7248560169),(1695,50582903824409),(1696,0xf1075839c1ae0c9),(1701,0x7f01c00dc064026),(1703,0x7f01c00dc06402f),(1704,3758506029),(1708,8523726927),(1709,8523751503),(1716,0x7802fc1620ac),(1723,1040415),(1726,0x7f83c41ce0be),(1733,5838921759),(1741,0x550290110066025),(1746,0x10007f83b81760b7),(1749,37387153735700),(1756,69826572542011),(1757,62129655504975),(1759,69825901084719),(1760,8523669551),(1762,10402381883),(1766,0xe906f035c1920c5),(1767,0x5e02b814807e01f),(1771,7181205540),(1774,8523571255),(1784,0x7803580e0053),(1802,0x6b033815c0aa032),(1805,1491001),(1820,0x7f02e815007e),(1829,0xea05d01fc0d403f),(1834,0xe705f02dc15e096),(1836,0xea06b02e80fe06a),(1854,0xe605b01e0076029),(1855,46734747664409),(1858,62129789599789),(1860,0xd605d01fc0be03a),(1863,0xe605d01fc0cc03f),(1875,69826169856087),(1877,0xe605b01fc0cc03f)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready3 : fits4 (runProg 6 (evenMask 217) (yy_bank2,get4 yy_bank2 0) yy_prog3).1 yy_delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank3 : Store4 := carry4 6 yy_s2108728 yy_delta3
set_option maxRecDepth 65536 in
private def yy_prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e18582e301cd 0x39e3f782fd11b1 0xf442f282f30841 0x39c37082e3056a) (w 0x171c4d9805f055e 0x35dc05288f11b82 0x39e00480030fde 0x73c0df8b9f0495)) (q (w 0x187c00180e705c2 0xabc3b685c7018a 0x294478805f1b82 0xcd403280091aee) (w 0x198408f400391ee 0xbe2004c5bd04a2 0x16fc08f815d06f6 0x19b44e84065991a))) (q (q (w 0x31619a8d50814b 0x18ec0ca84cd03c9 0x1552073c32d0c7e 0xae2082c5570b6e) (w 0x1dd414e41178b32 0x50e0b382468233 0x53e1dc856f0aa5 0xa0b3c1ab07bd)) (q (w 0x4c468400d801a 0x1ce1f380728027 0xc720bcc2a90f7d 0x173401b417b90aa) (w 0x58404340378b96 0x195438a868d129e 0x5866328550810f 0x5f66bb803d0555)))) (q (q (q (w 0x61e07a8b4708cd 0xa2c0e88d69163d 0x15a400141898406 0x6562b080028327) (w 0x13602686130311 0x1020c4c0f513dd 0xa144844041810e 0x6d64d187fe8353)) (q (w 0x622033c25d00cd 0x184c0c841898686 0x6ee34a81c48323 0xe6a00cc6950031) (w 0xf4408541c5804e 0x71e01182888217 0x56a0e8c4f90801 0x9c107415b866a))) (q (q (w 0x7d667d81fc83cb 0xbe2049c3250125 0x40d3409b8136 0xde36e80368003) (w 0xa0d3c47f0005 0x168c00141fd890e 0x85e2428002841f 0xa110c5a70005)) (q (w 0x51c00142238afa 0x5060a08002828f 0xa114c57f0005 0x158c00141498292) (w 0xe2b380028473 0x2123c7150821 0xb74018400185c2 0xde36d80368063))))) (q (q (q (q (w 0x139c2e18bdd02cd 0x161c2b880208497 0x1e044e485c50b16 0x2f44221843f1966) (w 0x139c36182c31d0a 0x2aa42b8836084a7 0x32cc672425b8b8a 0x1cc412d8167035a)) (q (w 0x1034125858b055a 0x1afc36182c304a6 0x65a0b3c4e717a2 0x29c209cc7150272) (w 0x94e155819781fa 0x1e4c15a81ef0551 0x220f7c4190f1e 0x5c21e86510d6e))) (q (q (w 0x19c411782ab0f0e 0x694129425b8ce6 0x139c4e4824b04a2 0x65e0ab81968497) (w 0x29c451e82c30739 0x1d6c0b080e484a7 0x12cc27f841b0f26 0x97659f88de82c3)) (q (w 0x99e48286451211 0x7c35383e707c9 0x33a41758356850b 0x11bc2a742898dc2) (w 0x2a6446942898512 0x20c0ce80110032 0x15b438a8af91afa 0x6cc5ff4019801a)))) (q (q (q (w 0x230c0518259024a 0xa24546851319d2 0x13fc48287ff0dc2 0x1a6c34c8011001a) (w 0x192c2e4851b0776 0x15b448282670c9a 0xeac4614083801a 0x23fc61f88b10512)) (q (w 0x190c28d870d0032 0x193432585c90ffe 0x342b684f90e2a 0x8f414488c28033) (w 0x17243ff801911da 0x13e438a864d0c96 0x1c543d6800d0ada 0x77405386e08033))) (q (q (w 0x6404188ed0272 0x241413387150b92 0x66470800d09f2 0x386c1988d371139) (w 0x28e55680d28107 0x29e0d581a50239 0x64486834b03b5 0x24341a58b6281a7)) (q (w 0x221c0c4889c823b 0x234a0cecc491716 0x24320d9ca99188a 0x24341c586230e02) (w 0x8f607d806a83b7 0x966486838b0e01 0xd620cec38b0339 0x63416a82af0302)))))) (q (q (q (q (q (w 0x23b427b8a511542 0x96433f8681033a 0x193432587ff03b6 0x4208ec11d121a) (w 0x34a0c0c221041e 0x6447082df023a 0x150c29840d3920a 0x4942348192823b)) (q (w 0x24320cec3590c62 0x20c17c41db943e 0xa5c11183cf0276 0x49409482390326) (w 0x63406483771336 0x1ffc1218245055e 0xa62092c34b120a 0x4941a8819d06ee))) (q (q (w 0x76c1c589050ffe 0x160c2c485950b26 0x192c2e482df01a6 0x6448682670c9a) (w 0x221a069c8e1120a 0xbd428b40cb8196 0x2afc007811f0bbe 0x49606383331826)) (q (w 0x4a66bb83470df5 0x29c08f80831601 0x265409486650d02 0xc52041c7ff0df6) (w 0xf0c1d3820b0692 0x4ec0c080ca8277 0x19343258082833b 0x99c00c890d120a)))) (q (q (q (w 0x6760ce84aa83b7 0x2dc07a8e550301 0xe0c0ce84ab0443 0x238400c826703b6) (w 0x1be20cec0d31186 0xeec52a8c170532 0x192c3ff819d11da 0x241400c890d0c9a)) (q (w 0x60c380419d91c2 0x33a431080a10262 0x9bc3b184f90a9e 0x1ffc28a8ce902a2) (w 0x24342c4864d0c96 0x640ce856d09f2 0x28606988e1120a 0x254c51b83d908cd))) (q (q (w 0x34e157876f0b92 0x2844828bc311fd 0x28403188fe8307 0x6764828019121a) (w 0x221a0bdc0f502f5 0xe0c255817b024a 0x60c27b88ed033a 0x1ffc05088ff18d2)) (q (w 0x64486864d0c96 0x3562050c8e1120a 0x294408f41258cfe 0xe541c981250556) (w 0x243448286df0ffe 0x35dc4ca82ae824b 0x60e37d868102f7 0x494031808311fd))))) (q (q (q (q (w 0x2434133864d0c96 0x28447089050032 0x20e4c8817c8033 0x1f22021c7150085) (w 0xd8a050c497093a 0x1234605823f17f2 0x50e14f8142824b 0xa1a0cece1511d9)) (q (w 0x52411c41db807a 0x9160a080028487 0x73c0eb81fb0279 0x65209ecaef087a) (w 0x50411c4195834e 0x99e10b863884b3 0x5d406681fd0005 0x1b2066c141026e))) (q (q (w 0x18e432c8137834e 0x4de09b863882eb 0x33a133c69f04cd 0xe846df40cf8cee) (w 0x7f60fe86388513 0x5040fe8b6f0291 0x15ec13787aa8293 0xa2e16f88c284df)) (q (w 0xa4619a8afd0805 0xaba056c38d0159 0x62c6e742958b16 0x171c338897e8533) (w 0x23ac1c88cca853f 0x22e215ac8e9114e 0x162447742bb9b72 0x46c4d942bd8b0a)))) (q (q (q (w 0xb0e488890a8237 0xb2e485838b1181 0xb3e26e85870b85 0x1320a1c14312b1) (w 0x51c108404d8686 0x69c00181478292 0x16fc646826e8007 0x29c2b885be8293)) (q (w 0x76c356867f023e 0x221a0edc03d0df2 0x5041b242118312 0x141ec832284df) (w 0xc5c0818348800b 0x101406880e501e6 0x27aa072cb4d07d6 0x29aa168c1ab0ae2))) (q (q (w 0x7bc08d42d58c9e 0xb7404086e10a0e 0xa640d289cc8237 0x7be292841504b6) (w 0x16f413884e5014d 0x5c2f2425b8b7e 0x8c40a78789039e 0x15bc2b885490a96)) (q (w 0x7cc370808104b6 0x86212dc15b05ba 0x8662f285e105e2 0x46e2c585870235) (w 0xa5214cc5711a7d 0xa642e182d9831a 0x170c2b882d88533 0xa0216cc0a70b8a))))))) (q (q (q (q (q (q (w 0x5457c42818412 0xa0200ac7151312 0x27dc20280d1040a 0x5a102c00d0bfa) (w 0xab43c2858b0496 0x73c052831f0562 0x2bbc03b8a4f0c8a 0x54a00bc5050a0e)) (q (w 0x9cc17c8321013e 0x1ec148807d17ce 0xb3c14c407786de 0x1f627381ad15be) (w 0xb62052c56f1929 0x19cc27382d5053e 0x8c20b3c5c702ce 0xc7c1ab877103ce))) (q (q (w 0x1d441f441e785be 0x152c0db8aa5056e 0xd44283854d0256 0x1b8450d82f91572) (w 0x2061b782df0102 0x338a095c1f5055d 0xb840cd41b7870e 0x9cc01781528337)) (q (w 0x1ec14885070a0a 0xbe1c2836f00ee 0x64400f84ed0229 0x50a00fcd7d002a) (w 0x332c3348dbb0316 0x282c46e40779522 0x73c3658077119e 0x30f203dc5e303ae)))) (q (q (q (w 0x1b84009896305e6 0x258c009407b80f6 0x172403d40138bc6 0x47a08ac8df1206) (w 0xb741a38a431826 0x1fec5a588af0df6 0x73c03b41439216 0x2cfc2e485e303ae)) (q (w 0x5e60bc868682a7 0x52c3308a4506cd 0x2a6446887fb12c6 0x2d4c0ab86dd0dbe) (w 0x22120abc8d10536 0x1be20c5c8df1cfe 0xa6c15f419199aa 0x84c30e41f595e6))) (q (q (w 0xc14370803b03fe 0x4de49381368077 0x2520ffc4f91755 0x66c178830f0ef6) (w 0x31c1f781e51896 0xb8c0268885131a 0xcd44968a89115e 0x237c54285c90426)) (q (w 0x237204ac7fb1206 0x295457f415382a6 0x23aa140c26d0226 0x6bc03b42919866) (w 0x1de33486c1058e 0x1b742e681c705f5 0x34ec0ea8cc907de 0x1dc44c80d502b6))))) (q (q (q (q (w 0x227203bc33502a6 0x1de03b89050daa 0x3240f240d5950a 0x6bc05d85e5038a) (w 0x226c32685c903aa 0x80457940bb9206 0x224459c8d2c83ab 0x126c24e8a9683cb)) (q (w 0x178424884748403 0x1c0cd83ef07ba 0x171c27b8d070dc2 0x1e157876f055a) (w 0xa7e25984b51949 0xade1e58abd078d 0x28d2167cd4f06b9 0x47a16ac4f90aea))) (q (q (w 0xd6c43942d98d5a 0x6c4002819a85cf 0xabc68380c501d6 0x339c50d4005855a) (w 0x179a0d8c2df06de 0x235a16fc6e11b36 0x14446e88df14f2 0x2c242c7826085d7)) (q (w 0x2e1408a8b9d192e 0x2c6419d411589ee 0x56c53c8423115a 0x45404a8b9d192e) (w 0x386c0da82b509ee 0x45204ac0510696 0x21f208ac24d19f6 0xd7c442888314f2)))) (q (q (q (w 0x45421c804d0fa6 0x2541a580d50426 0xbac321809580a2 0x1934041811e822b) (w 0x56c14040838b1e 0x13dc64b80831206 0x1444eb80950522 0xdb45fc848d066a)) (q (w 0xbac38b81150de6 0x47c1328ca4822b 0x163c1fa83ef053e 0x2a5c3e4898f192e) (w 0x17ac04a82910402 0x88c036826900a2 0xbac08a856b0452 0x8d414880948403))) (q (q (w 0x14544c380c9072a 0xd2c08a856b1856 0xbac10084f900a2 0x4560a988de812b) (w 0x282c02b835f1109 0x1fec48185c90296 0xbf452840578426 0x356c0d782af05ae)) (q (w 0x52e0ad81131aee 0xcd4028805719f6 0xd2c02880d5022a 0x54e04a864300af) (w 0x221403d80c70331 0x2ec0a1818912d6 0x5bc0a58cab1206 0xdb45fc848d13ae)))))) (q (q (q (q (q (w 0xd2c08a83350de6 0x1c5c0a9805700a2 0x307c1af407b812a 0x35dc0a18189110a) (w 0x240c05d864b0426 0x1fdc0a540bb8ff6 0x1ec2b580bb0c8a 0x14419a811500ae)) (q (w 0x2c4202bc0950696 0x29e415d407b84c6 0x1ee0288e5900f6 0xba204aca1910e5) (w 0x4341b983710436 0xcfc53f83cb056e 0x14ec0688885049e 0x1b2c21485310a72))) (q (q (w 0x1ddc34085c90ff6 0x1bf437d81290b06 0x240c16588c11aee 0x22203dc05100f6) (w 0x2bcc2c48455091e 0xabc3b786691522 0x22fa044cd770226 0xe0205dce4b0362)) (q (w 0xbb41a8835502a2 0x60c311811f01b6 0x192c3268af30252 0x240c16588c100f6) (w 0x1ee02880950ff6 0x1db405d8d5b0111 0x356c6bb8113055e 0x15e02b807b00a2)))) (q (q (q (w 0x1db40dc80eb0539 0xa46bb82af01a6 0x2b9437d82a3064e 0x237c48182c311fa) (w 0x5a457989b90e36 0x22608a805080f7 0x22404ac3350295 0x5a44dc807b15e6)) (q (w 0x1bea02bc05100ae 0x25ac06a407b8956 0x292c46980190696 0x29e4476806900f6) (w 0x15c4848051120a 0xe2c62280de8113 0x1ec47680891186 0x1a452588d314f2))) (q (q (w 0x15c484890500a2 0x23fc75388ec8113 0x31c08740bb920a 0xfc44381ad0666) (w 0x1cb436a80770096 0x2bcc0898d770556 0x23fc00c83db00f6 0x24140348a4b11a6)) (q (w 0x22405d890911c2 0xea02bc05100ae 0x1b6c36e82db0ece 0x10e41eb8a0b011e) (w 0x1a65a586fc8077 0x28c40c6878f0671 0x226c30e833d0872 0x183430281e10406))))) (q (q (q (q (w 0x32946318c17080a 0x237c3fd85eb173a 0x87444d40778cca 0x9e413a81e10406) (w 0xcd420283670c1a 0x1dc0508ca5182e 0x98c4758df100d2 0x1fec02b861f00a2)) (q (w 0xea034c66511be 0x19943fd843902ae 0x22bc02d80508077 0x165460b836680b7) (w 0xec270817917de 0x10144688b07096e 0x784152860d18ae 0x2d2c45781a900b6))) (q (q (w 0x15c2f5861f00a2 0xee46f86650ff6 0x3ec07c823b0021 0x2b9c0c085391b9a) (w 0x82c1048c45110a 0x16e62b89a50852 0xf2c46080b7049d 0xe4c14d81f50302)) (q (w 0xcd46bb81790526 0x16c05788d1096e 0x14433280690076 0x237c2f580570c3e) (w 0x14413186f88077 0x1de5a586fa80d3 0x2cc40c081550021 0x10a402d86a10d3e)))) (q (q (q (w 0xabc17e818a80b7 0x6441c183930442 0xfd46bb81af0df6 0x1dc02d80af11a2) (w 0x2bcc4608069066a 0x1fec02b80510076 0xdfc066403b91be 0x6840d6813710f6)) (q (w 0x2acc4e4824b0ad6 0x163c33b86750fce 0x1e1202dc665037a 0x2b6427289b102fa) (w 0x1adc05385c280d3 0x2ce40ad80690c9e 0x16c46382831122 0x2dac45b89d9114a))) (q (q (w 0x19943f388d70b1e 0x352a02dc6770cea 0x1d43b582dd03ee 0x19d42738cb50396) (w 0x792034c32b0cee 0x315c512807783c2 0x23403440898852 0x72c15581970d72)) (q (w 0xcac04488c7016a 0x19943f385eb0722 0x15c02d86770cea 0x57c3fe406980a2) (w 0x272414c857b0dee 0x10140d68ae909c6 0x6243cb860d10f6 0x224416380cf0406)))))))) (q (q (q (q (q (q (q (w 0x139c65a8a710396 0x19dc33a86650fce 0x78419e81e48113 0x2864b58c571122) (w 0x171437b815f0791 0x1ae40e180a704a2 0x2240e586510c9e 0x1f9c05088c7016a)) (q (w 0x22633b86750cca 0x2292050c96b1121 0x14402d80690112 0x6a02dc03b00ae) (w 0x8f200dca9b0142 0x99c0c08011016e 0x2cc400d86430f52 0x21cc4f188a500a6))) (q (q (w 0xec02b805100b6 0x29c17685c48037 0x8c0128daa80b7 0x14419a8095004e) (w 0x60200dc01b0076 0xdfc0a0823914b6 0x8e0de81370452 0xc9c4758d77000d)) (q (w 0x2bf41ff82d6800f 0x1a0c2ca86f7035e 0x8c46040258d0a 0x1a14003802516d6) (w 0x26e447e83270d06 0x199402b861f066a 0x52c028801b18fa 0x6c19a89b918fa)))) (q (q (q (w 0x2e74180400780a2 0xc2417e80eb14a2 0x17cc0d786fb1b82 0x23f437c80278b8e) (w 0xf2a01dc9b911be 0x4341b080210726 0x3d443d81ad0186 0x164c2ca853901a2)) (q (w 0x229420286f90b06 0x278c606815b136e 0xcd44dc88db00a6 0x844dc814a8043) (w 0x6c19a80070076 0x5b4528400780a2 0x16dc1fb83028037 0xf1c57e813f0d72))) (q (q (w 0x33c461836f078a 0x16242ca86f70046 0x19d433287ff0776 0x1bf402840219212) (w 0x4dc1bf826e8047 0x291c071403b837a 0x15b447684f7142e 0x2acc469405391c2)) (q (w 0x13e450b8887188a 0x230c01d856d00a6 0x8c1c1838b072a 0x199447089d51162) (w 0x19bc47f86770cea 0x15c003890900a2 0x15c00388e10042 0xeec652402180a2))))) (q (q (q (q (w 0x18340c4840511da 0xccc44e8099110e 0x8447f8e1b0662 0x242402886650cde) (w 0x652010c00711c2 0x95407340238446 0x2fe402b892700da 0xec11482588077)) (q (w 0x162457988c30046 0x8402b80510b06 0x8402886f9000e 0xf1c1fa802a800f) (w 0x47c02d80a704fe 0x1e7452b823705da 0xae1a382af0043 0x164c35a86810dee))) (q (q (w 0xcd42c787eb0b2a 0x1461f782de8077 0x31432686df0336 0xaac092811f00af) (w 0x3a241c18393055a 0x6c01d8af30df6 0x16542c98007066a 0x30842c787eb11ae)) (q (w 0xf5201dc58f11d2 0xb7403586e10206 0x16e07088a501a2 0x34446380451121) (w 0x21ec0358c5d1a6e 0x122022c05b016e 0x11445b81210312 0x1a04153875900b6)))) (q (q (q (w 0x11633288dd0b92 0x172435a81b50041 0x16e3e980208093 0x1a62e486b5016e) (w 0x16e2e486b500b5 0x62462283750f75 0x60c024806900b6 0x164c2c18681068e)) (q (w 0x22fa024c6f70b2a 0xafc4568883016e 0x5e414d809301ba 0x1bdc19a80450092) (w 0x163c2c180070d6a 0x17ac01d85950b26 0x49407b82d8808b 0x22943ac80b710f6))) (q (q (w 0xe4c1c882a70556 0x172437d88730706 0xb62024c7e711ba 0x6d400d805b94ae) (w 0x10c408e4069866a 0x3ec0e6801118ba 0x22605b806b0276 0x1ae03580d103b1)) (q (w 0x1ac0c48c450f75 0xaac034406b8112 0x1bea034c6fb0726 0x2bcc03580690faa) (w 0x160c00380450092 0xec2ca85930b1e 0xabc19580208077 0x19e434083471156)))))) (q (q (q (q (q (w 0x8637b85950b26 0x2c40698ba50539 0x1d408c80d2808b 0xd2c37d83930d5a) (w 0x236c1ad82e7164a 0x9447d404991ba 0x860da8021004b 0x8437d80271d55)) (q (w 0xaa010c1b50e36 0xef437b80250d02 0xcd438d85950b26 0x49402b8768804b) (w 0xe0c3f98e8f0036 0x2c92015c393055a 0x1dd43cd802b008a 0xe4c03a82a90ed6))) (q (q (w 0xae57982ff0df6 0xac3fb802711f5 0x124010871b004a 0xec19a85930b2a) (w 0x862c480070d6a 0x96110813b0301 0x5240af815d0145 0x42a013c1ad154a)) (q (w 0xb046eb80550876 0x101407988911672 0x1ab4004802718da 0x17243f385eb0d6a) (w 0x1ddc33f8665114a 0xa9c3ac8335068e 0x1be401e8a550cfe 0x9e46b89d5000e)))) (q (q (q (w 0x22dc1c180250111 0x9c0038b6b0dfa 0x8446e89d5114a 0x6b40f485c2804b) (w 0x2a4041816b1416 0x102462a86e1173a 0x27546bb81450cfe 0x277c2e486f9007a)) (q (w 0x1c35a81f9182e 0xae0778aa4804f 0x1fc4b180ff1879 0xac43a819f1146) (w 0x19fc15382af0eb2 0x1be401e8d770fb6 0x146c00385c913aa 0x9e0fc8c17004e))) (q (q (w 0x35dc01dc34700b5 0x1164ef8c170df2 0xf46bb826d02f1 0x1ad402288e90df2) (w 0x11601085eb000e 0x60410580b90639 0x1c37e838300d6 0x9c5b580450042)) (q (w 0x236a012c021004a 0xea013c8dd15ca 0x2b9437c8d770fe6 0x6b40b5403b982e) (w 0x1b840f480a90b86 0x2fc55a8b9d1aee 0xbfc47486d909ee 0x2cc01d88fb0fc6))))) (q (q (q (q (w 0x1c35a871b004e 0x1792022c021004a 0x75c159804987de 0x4d407482d71256) (w 0x1d8c3ac802b035e 0xa9c15682af066a 0x2dac17f8d770052 0x23ec3f187f7182e)) (q (w 0x1c6c01380b30076 0x11428d8021004a 0x13fc58a80e4804b 0x76a013c8a511ae) (w 0x2f740ed4029991a 0x6b443d8c45118e 0x236c45280270052 0xe0c33280070fce))) (q (q (w 0x2b942e489d50dfa 0x1be433f82a70eb2 0x2b02013c163007a 0x9c0e8856d17ea) (w 0x1ad4143867f0f3a 0x9e01e86f9000e 0x13e42b68327065d 0x1c35a802711ba)) (q (w 0x8601281630042 0x9628a83e319d1 0x71428b82f31bad 0x9e17a86e105c6) (w 0x6bc00d86ad00b6 0x241c2e48803066a 0x9a010c02111c6 0x16c35685c9035e)))) (q (q (q (w 0xa655b88b0804f 0xa40448ba71185 0xeec2c18c39000e 0xc3c2f140298042) (w 0x305c37082df05c6 0x88409d402b91c2 0x30e400c802a8077 0x2382014c0290042)) (q (w 0xbf40c1402b8196 0x73c2f340458ffe 0xac0cf81a3008a 0x13dc476890d0b06) (w 0x12ac37e84ab11c2 0x3124108402b921a 0x116486838b06ea 0x83c0c08a150075))) (q (q (w 0xac02288c30112 0x238401484f711da 0x30e448280070032 0x1ec48640298042) (w 0xb8c02882968057 0xe4c031403b85c2 0x16542c9803b008b 0x221a01dc6e115ca)) (q (w 0xec4704051830e 0x23fc61c89050032 0xee010890d0052 0x31c199800f052d) (w 0x11457285930b2a 0x13f40ce802b00a2 0x238401d86df09f6 0xa463488ff120a))))))) (q (q (q (q (q (q (w 0x1bf2007c021121a 0xa648685890956 0x1be401e867f00a5 0x221c0d985891aee) (w 0x13e448685eb142e 0x238401482ff0ada 0x241459a88fe8053 0x3c48689050052)) (q (w 0x1ddc15b400f8042 0x37744524021835a 0x9627c80248053 0x162408b81630ebe) (w 0xaac010402b8ada 0x41c1cf84c1006a 0x21cc52f881313ce 0x236c1c8832b116e))) (q (q (w 0x16541674021914a 0x22f419582e514be 0x63c01940359156 0xcdc6a540338dbe) (w 0xab417680330dc2 0x164c2ca817b07fe 0xcac2e382890dfa 0x90a019c8a10fbe)) (q (w 0x2fe41b289970452 0x51c3d4811102ea 0x1a2c31c81a703fa 0xee00780070caa) (w 0x2d4c14d82bf1141 0xcd40768d7706ba 0x17ac01d81230e66 0x1c007861f0d6a)))) (q (q (q (w 0xb342b587a2808b 0x5ec0558239031a 0x2bf437086fb0b06 0xffc02f82dd0642) (w 0xe444ec89d51b82 0x6d445288db172e 0x8a40ba40519aee 0x160c0fe81110486)) (q (w 0x195437d86fd0cca 0x75c024819a80a7 0x6bc17e82d70dc2 0xab4157801b0b8e) (w 0x14c755839300be 0xcd40da8d7700a2 0x1c32a8147008a 0x1db40d84049801e))) (q (q (w 0xd434282af0066 0x840768d77132a 0x1ad402280490246 0x86007861f000e) (w 0x1c020803b1c71 0xd7c1d94033801e 0x1fc1b38aa90eaa 0xfc4370817105fa)) (q (w 0xc45cf801b0b8e 0x7c44a2830703e6 0xc619582dd060a 0x125c05681730011) (w 0x5c417e82f506ce 0xfc40d786e10062 0x1ad416e801b173e 0x171c19588030c3e))))) (q (q (q (q (w 0x238c45980331202 0x2600780070042 0x8c11c822900d9 0x85c11482448037) (w 0xea412a801100da 0x7ac5fc836506d2 0x8411180028043 0xdd2001c655028e)) (q (w 0x1dd40d8402183a6 0x164c2ca8dc100ea 0x236c30f80318dfa 0x2400188b70042) (w 0x2a019c007001e 0x2daa01ac0030042 0xd445e836f03aa 0x3c0048003066a))) (q (q (w 0xb5a01ac033000e 0x6bc4ca8d771b82 0xc43ef83ff15fa 0x187c0198035066a) (w 0x1c00780090006 0xc1c5800a8063 0x1c00780090062 0x1fc01f88d48017)) (q (w 0x5c41b38b9d024e 0xdbc17c86d70182 0x38e411280c51826 0x23140108901066a) (w 0x1ad4005880311c6 0x3c00480030c3e 0x160c0114009800e 0x1b4c169825e8017)))) (q (q (q (w 0xdd430883c315ea 0x18ec31c88c31386 0x1954345803b1a82 0x6a011c007001e) (w 0x19540a38bf917f6 0x9ac0b281c08037 0xd441e28af30542 0x6c4618e7d06de)) (q (w 0xeec2ca800b0046 0x3c00386b50b06 0xb7470d84ab121a 0x12ac37e80091162) (w 0x230a005c009121a 0x64a00dc0030042 0xe2c00d821f1b8a 0x14ec00188c3121a))) (q (q (w 0xeec07a8be90a72 0xe2c62488870b06 0x3c00580031186 0x6e004890d000e) (w 0xc4618b6b1219 0x1c004800b0036 0x1741974003801e 0xa427c83270ada)) (q (w 0x2630f86b50b12 0xd9c08f834d0bc5 0x144c187837907ee 0xb7406480c10136) (w 0x22cc27c8bcb0ada 0x1ad4004880311c6 0x1c0078e1b0c3e 0xac19740098006)))))) (q (q (q (q (q (w 0x15b42c484f900ba 0x3ec695821c8017 0x267400888d70782 0x224459c84af1322) (w 0x17ac0e987a902f2 0x461c1861f0d6a 0xde400282c51015 0x1d340c682e31896)) (q (w 0x2e5c2cc81170dc2 0x261c17f801111b6 0x58c2c486f9007a 0x187c00588b70fce) (w 0x15bc2b88a810d6a 0x406c82b8800b 0x1524062814f031a 0x15bc00286df0a96))) (q (q (w 0x2c3f385890ae2 0x1635a861f1502 0x462a883fb0dc1 0x171c00886df0cbd) (w 0x6ac1df875f0e9a 0x2a942df82b902f2 0x2a0400580051852 0x261c30f86b502c6)) (q (w 0xcd42c486f9007a 0xc003800f0caa 0xb444f40058012 0x161c044803f1202) (w 0x3044018583057a 0x2e47183351796 0xfbc68383b50049 0x2c007c4f90a26)))) (q (q (q (w 0xc4c1f78a1b118a 0x424401851d03fe 0x144c5e580c105aa 0x345c44484f90ada) (w 0xc003800511c6 0x30ac00740058012 0x15b42c48163000f 0x2a0446140098696)) (q (w 0x238448687ff0012 0x9f2001c003000a 0x6dc4118353025e 0x9dc0b0400585ca) (w 0x27dc54a827b14da 0x144c28a85850bfa 0x2e08480098ada 0x234a007c5870529))) (q (q (w 0x772008c00d17ea 0x14570401b8e2a 0x22da002c36f070a 0x8e5cb8021974e) (w 0x960eb83790115 0xa646e82571149 0x1b8416e800b114d 0x49c2f5800d0017)) (q (w 0xda015c0030dea 0x240c456822b02b6 0x6d416a85c903fe 0xc14116402d866a) (w 0xd140278101194e 0x184429e81e1041a 0xebc04b81bb0bfe 0x35f457c838303be))))) (q (q (q (q (w 0xac36e8c21005a 0xcd437a81270052 0x3082015c003001a 0xac00a800b005a) (w 0x3437a81270052 0x237a005c5eb0006 0xbc45b801b002e 0x2374452802905ba)) (q (w 0xcd4001800d0fce 0xb7401388ac802b 0x71c5e5401b836a 0x17342e581ff018a) (w 0xb5400d84f90dc2 0x2c00ac015066a 0x9a005c003001a 0x1f6c4568159182e))) (q (q (w 0x1c6c370833505ba 0x2c00a81270052 0x2e001800d0dea 0x362c16880a5006d) (w 0x177422240158b0a 0xb7454789c5008e 0x784694809c8037 0x27c1c18341169e)) (q (w 0xd34398801b011e 0x31408f823100fa 0x9cc129401b85ba 0x2d4463801b0c9e) (w 0x5446b85eb0c3e 0xa646f82dd018a 0xae01c807718ad 0xa400d858b17b9)))) (q (q (q (w 0xb74062801511ae 0x6e46380b511be 0x6c0d585710b89 0x1bd44a5802b016a) (w 0x31400a88d70d3a 0x3404388df05ba 0x5400288b6802b 0x343708d070b96)) (q (w 0xb7404388df0bd6 0x1619a81b5114a 0x172c0e3806105f5 0x1b740ff80c51a0e) (w 0x15b40ad828e802b 0x5437082dd115e 0x2d4c1ce401b9a0e 0xcd40da801a8053))) (q (q (w 0xaac0f681be8057 0x194c31d8271047e 0x12016c61f0c86 0x16043800d0056) (w 0x73c3c4807d0519 0x19840a782310002 0x1b6c2a3854b0a92 0xae012850509f2)) (q (w 0x73c06b802d0119 0xc3405687b70002 0x47c0c680590562 0x162c0144001804a) (w 0x42728c0d0b7a 0x1b6c30f802b04e2 0x141428384f90dbe 0x2bf404885be8003))))))))) (q (q (q (q (q (q (w 0x237c00081ab0ae2 0x1a7400284f9114a 0x6d400686f50bd6 0x46a000c335010e) (w 0x59c370825b09fe 0x236c46f82dd004a 0x6a002c8a5172e 0x6d4000800509f2)) (q (w 0x2c0438335001a 0x81457540018006 0x80c46b80f1017a 0x22dc59c80730756) (w 0x23742e48ba715de 0x78410181e4800b 0xa141f38b368017 0x1f9420285fd11ae))) (q (q (w 0x1600680050016 0x369446e8207116d 0x237c38a80870d26 0x1619a8003000a) (w 0x2e37a8073024d 0x160018001000a 0x424039800911d5 0x6e2f582ff001a)) (q (w 0x4c4748c451105 0xc4c004834d15de 0x2f2c0848c2b0a26 0x56c08f856d1a2e) (w 0x25a42f582ff0036 0x2c00682d503fe 0x240a688ea8027 0x3405781090506)))) (q (q (q (w 0x5fa004c5eb05fe 0x341c37082e3038a 0x56c00ac2d5002a 0x1a7400683350012) (w 0x1072004c00b0026 0x25a416a87bb004e 0x1a4c1238da5003e 0x2438a80870272)) (q (w 0xc0008335001a 0x97409e4005800a 0x2646f87e711ba 0x3034118819b1731) (w 0x17f416881ef082a 0x2e5c3f3800d0b0a 0xf2a005c15b11b6 0xd8415581050546))) (q (q (w 0x2c944da841307b2 0x1d74158822f0262 0x4aa009c11f031a 0x4c327827303f6) (w 0xf4c19140139a0e 0x47c1b682b1078e 0x8cc10c8c8d0266 0x1bc038858b034a)) (q (w 0x2e9c171801302ee 0x2e5c68380230dc2 0x59c00588d70012 0x343f388db02b6) (w 0x84c025400991be 0x21ec1a481ad021a 0x1e418e80d101ea 0x1cbc1178b2503c2))))) (q (q (q (q (w 0x1994099400b8756 0x4e2468c0d17f2 0xcd400080050011 0x2e9c1d240098006) (w 0x16fc138882d0b16 0x6ac2b88afd06f6 0x3437a88df0012 0xcd400082ff0006)) (q (w 0x2600288db172e 0x21c09c80430041 0x2e5c00080030012 0x6340054009800a) (w 0x4e446f87e70026 0x9cc156400b8006 0xe1c0e7840b03ce 0x2c45b8a1b0102))) (q (q (w 0x237436f80c50a0a 0x49c09c88df002e 0xc00687e70dea 0x4cc12082b08017) (w 0x4b41198065116e 0x340bb858b034a 0x1db412440138fce 0x153400783a5039e)) (q (w 0x16fc138882d05ee 0x6ac2b88afd06f6 0x59c46e80130016 0x31409c88df002e) (w 0x1b7c09385070a0a 0x1f9c5cb88db0012 0xbfc001800d0dea 0x619a80050002)))) (q (q (q (w 0x1616a8969004d 0x1d843cc85870309 0xb544b4819b000e 0x15b428983ef03fe) (w 0x31400a400789f2 0xc3c50d8005000e 0x2f2c0848c2b0a26 0x3416a84f90ada)) (q (w 0x600083350006 0x78c30386131139 0x18ec11f81bf03c2 0x178c32180190d3a) (w 0xb7401281c50b9a 0x205a002c30f1162 0x227416483290e5e 0xc3c1f78005009a))) (q (q (w 0x30ac289888711a6 0xb540ff8d1717ea 0x342b684f90ffe 0x234a002c8e11212) (w 0x89c0068bf50a82 0x1438a8d7d0d26 0x16001800111c2 0x221c123804d0021)) (q (w 0x386c1988333188e 0xc00088e1000a 0x1d940f881c8800b 0xdbc07e81c5061e) (w 0xe8c50e8c2b0a26 0x171c3ff840f0136 0x13e416e8c13003a 0x15b44588e1b11c2)))))) (q (q (q (w 0x852003c8ff11c2 0x26b4685808500ce 0xbdc1b6836f1186 0xfbc0cd86430032) (w 0x144c11883a3061e 0x287416a81ff1856 0x23842b684f90ffe 0x14484800711fe)) (q (w 0x1e001800d0002 0x13e428a82ef0dc1 0x23fc2e388e10ada 0xc003800d000a) (w 0xb7420740078002 0x103a004c8ff1162 0x2409c80430516 0x241400288ff001a))) (w 0x40018007010e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready4 : (runProg 6 (evenMask 217) (yy_bank3,get4 yy_bank3 0) yy_prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h44 h48 h50 h52 h58 h59 h61 h64 h114 h122 h123 h125 h126 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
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
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  let occ := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  by_cases h26 : occ 26
  · have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
    have u90 := (R u26 Z1269 26)
    have u145 := (R Z3477 u205 205)
    have u154 := (R Z3564 u207 207)
    have good : Claims4 f yy_s2108728 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3934 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,Z931,(R (R Z1744 u106 106) u114 114),Z2630⟩,⟨⟨(R u71 Z310 71),Z4026,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1091 70),Z1889,Z2821⟩,⟨⟨Z526,Z4157,Z526,Z526⟩,Z1336,(R u57 Z2078 57),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨(R u7 Z697 7),(R (R Z1528 u90 90) u96 96),(R (R Z2377 u106 106) u112 112),Z3611⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3957 u106 106),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R Z976 u52 52) u148 148),Z1774,Z2703⟩,⟨⟨(R u1 Z373 1),Z4063,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1126 7),(R u70 Z1938 70),Z2845⟩,⟨Z578,(R u32 (R u26 Z1376 26) 32),Z2185,Z3321⟩,⟨Z739,Z1552,Z2408,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3980,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1005,(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u26 Z431 26),Z4086,(R u26 Z431 26),(R u26 Z431 26)⟩,Z1170,(R u7 Z1978 7),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z616,Z1395,(R (R Z2274 u112 112) u124 124),Z3384⟩,⟨(R u65 Z824 65),(R u32 Z1595 32),(R (R (R u48 Z2459 48) u64 64) u176 176),Z3854⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4004,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1053 u69 69),Z1848,(R u126 Z2794 126)⟩,⟨⟨Z490,(R (R Z4120 u106 106) u124 124),Z490,Z490⟩,(R u57 (R u26 Z1225 26) 57),(R u48 Z2022 48),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R Z656 u142 142),Z1468,(R (R Z2323 u105 105) u125 125),Z3445⟩,⟨Z898,(R u65 Z1673 65),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3912⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3941,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z939,Z1749,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4031,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1099 70),(R Z1900 u69 69),Z2832⟩,⟨⟨Z530,(R Z4162 u124 124),Z530,Z530⟩,(R (R Z1346 u59 59) u155 155),Z2086,Z3257⟩,⟨(R u7 Z704 7),(R u32 Z1537 32),(R u48 Z2385 48),Z3635⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3962,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z986,Z1780,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u1 Z382 1),Z4068,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1139 71),(R u70 Z1947 70),Z2850⟩,⟨Z586,(R u32 Z1381 32),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3327⟩,⟨(R u48 Z752 48),Z1572,Z2422,Z3743⟩⟩,⟨⟨⟨Z163,Z3986,Z163,Z163⟩,(R Z1027 u5 5),Z1829,Z2757⟩,⟨⟨(R u26 Z440 26),Z4103,(R u26 Z440 26),(R u26 Z440 26)⟩,(R u32 Z1181 32),(R u71 Z1997 71),Z2890⟩,⟨Z625,(R (R (R Z1427 u90 90) u96 96) u124 124),Z2281,Z3390⟩,⟨(R u26 Z847 26),(R (R (R u32 Z1611 32) u64 64) u160 160),(R u57 (R u50 Z2493 50) 57),Z3897⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4008,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1057,Z1852,Z2808⟩,⟨⟨Z499,Z4127,Z499,Z499⟩,(R u57 Z1232 57),Z2034,(R u126 Z3198 126)⟩,⟨(R u70 Z668 70),(R (R Z1479 u89 89) u125 125),(R (R Z2328 u105 105) u125 125),Z3501⟩,⟨Z905,(R u50 Z1696 50),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),(R Z3918 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3945,(R u65 Z25 65),(R u65 Z25 65)⟩,Z950,Z1757,Z2680⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4037 u106 106),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1105,(R u6 Z1915 6),Z2836⟩,⟨Z557,Z1356,Z2135,(R Z3261 u125 125)⟩,⟨(R u71 Z721 71),(R u32 Z1541 32),(R u48 Z2389 48),Z3645⟩⟩,⟨⟨⟨Z88,Z3970,Z88,Z88⟩,Z996,Z1789,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u65 Z396 65),(R Z4074 u124 124),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1150 71),(R u7 Z1962 7),Z2857⟩,⟨(R Z601 u5 5),(R u32 (R u26 Z1386 26) 32),(R (R Z2217 u105 105) u123 123),Z3353⟩,⟨(R (R Z790 u96 96) u112 112),Z1578,(R Z2430 u112 112),Z3810⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3992,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1035,Z1833,(R u50 Z2766 50)⟩,⟨⟨Z474,Z4109,Z474,Z474⟩,Z1196,(R u71 Z2003 71),Z2907⟩,⟨(R u6 Z638 6),(R (R Z1450 u61 61) u157 157),(R (R Z2299 u61 61) u173 173),Z3417⟩,⟨(R u26 Z856 26),(R u1 Z1644 1),(R u57 Z2502 57),Z3902⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4014,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1069 6),(R Z1874 u5 5),Z2812⟩,⟨⟨Z506,Z4134,Z506,Z506⟩,(R u26 Z1274 26),(R Z2059 u112 112),(R u126 (R u122 Z3203 122) 126)⟩,⟨(R u70 Z676 70),(R u32 Z1483 32),(R u48 Z2333 48),Z3521⟩,⟨Z913,Z1704,Z2613,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3951,(R u65 Z32 65),(R u65 Z32 65)⟩,Z957,Z1768,(R (R Z2695 u114 114) u124 124)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4043,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1118 7),(R u6 Z1923 6),Z2840⟩,⟨Z569,(R (R Z1372 u89 89) u123 123),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3317⟩,⟨(R u71 Z729 71),Z1546,Z2396,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3974 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1001,Z1799,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z421,Z4080,Z421,Z421⟩,(R u71 Z1156 71),(R u7 Z1971 7),Z2863⟩,⟨Z609,(R u26 Z1391 26),(R (R Z2222 u105 105) u123 123),Z3376⟩,⟨(R u1 Z804 1),(R Z1583 u96 96),(R u48 Z2444 48),Z3820⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3996,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1043,Z1841,Z2783⟩,⟨⟨Z481,(R Z4114 u106 106),Z481,Z481⟩,(R Z1214 u96 96),(R u48 Z2013 48),Z2911⟩,⟨(R u6 Z648 6),(R (R Z1454 u61 61) u157 157),Z2304,Z3427⟩,⟨Z872,(R u1 Z1653 1),(R u50 Z2547 50),Z3906⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4020,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1076 6),Z1881,Z2817⟩,⟨⟨Z516,Z4139,Z516,Z516⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),(R u57 Z2070 57),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u7 Z688 7),(R u32 (R u26 Z1492 26) 32),(R u48 Z2342 48),Z3546⟩,⟨Z925,Z1715,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3937,(R u1 Z15 1),(R u1 Z15 1)⟩,Z933,(R (R Z1745 u106 106) u114 114),Z2639⟩,⟨⟨(R u71 Z311 71),Z4027,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1093 70),Z1890,Z2823⟩,⟨⟨Z527,Z4158,Z527,Z527⟩,Z1339,(R u57 Z2080 57),Z3245⟩,⟨(R u7 Z700 7),Z1534,Z2382,Z3613⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3958 u106 106),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z977 u52 52) u148 148),Z1775,Z2704⟩,⟨⟨(R u1 Z376 1),Z4065,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1127 7),(R u70 Z1940 70),Z2846⟩,⟨Z579,(R u26 Z1378 26),Z2188,Z3322⟩,⟨(R u48 Z746 48),Z1553,Z2419,Z3699⟩⟩,⟨⟨⟨Z141,Z3981,Z141,Z141⟩,Z1019,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2753⟩,⟨⟨(R u26 Z433 26),(R Z4087 u124 124),(R u26 Z433 26),(R u26 Z433 26)⟩,(R u32 Z1172 32),(R u71 Z1988 71),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z618,Z1409,(R (R (R Z2275 u106 106) u112 112) u124 124),Z3385⟩,⟨(R u65 Z830 65),(R u32 Z1601 32),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3866⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4005,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1054 u69 69),Z1849,(R Z2802 u114 114)⟩,⟨⟨Z493,(R Z4122 u106 106),Z493,Z493⟩,(R u57 (R u26 Z1226 26) 57),Z2023,(R u126 (R u122 Z3195 122) 126)⟩,⟨(R u70 Z661 70),(R (R Z1476 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),Z3446⟩,⟨Z900,(R u65 Z1679 65),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3942,(R u65 Z21 65),(R u65 Z21 65)⟩,Z942,Z1751,(R Z2645 u123 123)⟩,⟨⟨Z315,Z4033,Z315,Z315⟩,(R u70 Z1100 70),(R Z1901 u69 69),Z2833⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4164,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R Z1348 u59 59) u155 155),Z2122,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u7 Z706 7),(R u32 Z1538 32),(R u48 Z2386 48),Z3641⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3967,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z987,Z1783,(R Z2723 u181 181)⟩,⟨⟨(R u1 Z383 1),Z4071,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1142 71),(R u70 Z1949 70),Z2853⟩,⟨Z590,(R u32 Z1382 32),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3328⟩,⟨(R u48 (R u32 Z755 32) 48),Z1573,Z2424,Z3746⟩⟩,⟨⟨⟨Z164,Z3987,Z164,Z164⟩,(R Z1028 u5 5),Z1830,(R u50 Z2759 50)⟩,⟨⟨Z443,Z4104,Z443,Z443⟩,Z1186,(R u71 Z1999 71),Z2892⟩,⟨(R Z627 u69 69),Z1428,Z2283,Z3412⟩,⟨(R u50 Z849 50),(R (R (R u32 Z1612 32) u64 64) u160 160),(R u57 (R u50 Z2496 50) 57),Z3898⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4009 u124 124),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1060 6),Z1860,Z2809⟩,⟨⟨Z500,Z4128,Z500,Z500⟩,(R u57 Z1234 57),Z2038,(R u126 Z3200 126)⟩,⟨(R u70 Z670 70),(R (R Z1480 u89 89) u125 125),Z2329,Z3505⟩,⟨Z907,Z1698,Z2594,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3946,(R u65 Z26 65),(R u65 Z26 65)⟩,Z951,Z1758,Z2683⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4038,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1110,(R u6 Z1918 6),Z2837⟩,⟨Z560,Z1365,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z723 71),(R u32 Z1543 32),(R u48 Z2390 48),Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3971,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z998,Z1794,Z2729⟩,⟨⟨(R u65 Z399 65),Z4076,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1152 71),(R u7 Z1965 7),Z2858⟩,⟨(R Z602 u5 5),(R u32 (R u26 Z1387 26) 32),(R (R Z2219 u105 105) u123 123),Z3372⟩,⟨Z792,Z1579,(R Z2433 u112 112),Z3811⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3993 u106 106),(R u6 Z261 6),(R u6 Z261 6)⟩,Z1037,Z1835,(R Z2777 u62 62)⟩,⟨⟨Z477,(R Z4110 u124 124),Z477,Z477⟩,Z1202,(R u71 Z2004 71),Z2908⟩,⟨(R u6 Z642 6),(R (R Z1451 u61 61) u157 157),(R (R Z2300 u61 61) u173 173),Z3422⟩,⟨(R u50 Z858 50),(R u1 Z1647 1),(R u57 Z2503 57),Z3903⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4015,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1071 6),(R Z1875 u5 5),Z2813⟩,⟨⟨Z507,Z4135,Z507,Z507⟩,(R u26 Z1277 26),(R Z2061 u112 112),(R u126 (R Z3208 u125 125) 126)⟩,⟨(R u70 Z679 70),(R u32 Z1484 32),Z2334,Z3522⟩,⟨Z916,(R u50 Z1705 50),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3952,(R u65 Z33 65),(R u65 Z33 65)⟩,Z963,Z1769,(R (R Z2697 u114 114) u124 124)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4044,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1120 7),(R u6 Z1924 6),Z2841⟩,⟨Z574,(R Z1373 u123 123),Z2170,Z3318⟩,⟨(R u71 Z730 71),Z1547,Z2398,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3977,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1002,Z1800,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u26 Z424 26),Z4081,(R u26 Z424 26),(R u26 Z424 26)⟩,Z1158,(R u7 Z1974 7),Z2869⟩,⟨Z610,(R u32 Z1392 32),Z2258,Z3378⟩,⟨(R u1 Z806 1),(R Z1584 u96 96),(R u48 Z2450 48),Z3823⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3997,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1045,Z1845,(R u126 Z2787 126)⟩,⟨⟨Z484,(R Z4117 u106 106),Z484,Z484⟩,(R Z1215 u96 96),Z2014,(R u57 Z2926 57)⟩,⟨(R u6 Z650 6),Z1456,Z2306,Z3430⟩,⟨(R (R Z895 u90 90) u114 114),(R u1 Z1655 1),(R u50 Z2548 50),Z3909⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4021 u106 106),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1077 6),Z1883,Z2818⟩,⟨⟨Z519,Z4153,Z519,Z519⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R u57 Z2072 57),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u7 Z691 7),(R u32 (R u26 Z1493 26) 32),(R Z2354 u62 62),Z3547⟩,⟨Z926,Z1720,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3938,(R u1 Z16 1),(R u1 Z16 1)⟩,Z935,Z1746,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z312 71),Z4028,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1095 70),Z1892,Z2824⟩,⟨⟨Z528,(R Z4159 u124 124),Z528,Z528⟩,(R (R Z1344 u59 59) u155 155),(R u57 Z2081 57),Z3246⟩,⟨(R u7 Z701 7),(R u32 Z1535 32),(R u48 Z2383 48),Z3632⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3959,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z981,Z1777,Z2713⟩,⟨⟨(R u1 Z377 1),(R Z4066 u106 106),(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1129 7),(R u70 Z1941 70),Z2847⟩,⟨Z580,(R u26 Z1379 26),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3323⟩,⟨(R u48 (R u32 Z749 32) 48),Z1560,Z2420,Z3703⟩⟩,⟨⟨⟨Z161,Z3982,Z161,Z161⟩,Z1022,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u50 Z2754 50)⟩,⟨⟨Z434,Z4089,Z434,Z434⟩,(R u32 Z1174 32),(R u71 Z1993 71),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z619,(R (R (R Z1423 u90 90) u96 96) u124 124),Z2276,Z3386⟩,⟨(R (R Z840 u89 89) u113 113),(R (R (R u32 Z1609 32) u64 64) u160 160),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3868⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4006,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1055 u69 69),Z1850,Z2806⟩,⟨⟨Z495,Z4123,Z495,Z495⟩,(R u57 Z1229 57),(R u48 Z2025 48),(R u126 (R u122 Z3196 122) 126)⟩,⟨(R u70 Z664 70),(R (R Z1477 u89 89) u125 125),(R Z2326 u125 125),Z3498⟩,⟨Z902,(R (R Z1687 u105 105) u113 113),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3943,(R u65 Z22 65),(R u65 Z22 65)⟩,Z945,Z1752,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4034,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1102 70),Z1905,Z2834⟩,⟨⟨(R (R Z552 u44 44) u140 140),(R Z4166 u124 124),(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1353,Z2124,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u71 Z714 71),(R u32 Z1539 32),(R u48 Z2387 48),Z3642⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3968,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z992,Z1784,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u1 Z386 1),Z4072,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1144 71),Z1952,Z2854⟩,⟨Z596,Z1384,Z2205,Z3351⟩,⟨(R u48 (R u32 Z758 32) 48),Z1575,Z2425,Z3754⟩⟩,⟨⟨⟨Z187,Z3988,Z187,Z187⟩,Z1032,Z1831,(R u50 Z2760 50)⟩,⟨⟨Z448,Z4107,Z448,Z448⟩,Z1190,(R u71 Z2000 71),Z2903⟩,⟨(R Z628 u69 69),Z1439,Z2289,Z3413⟩,⟨(R u50 Z852 50),(R (R (R u32 Z1613 32) u64 64) u160 160),(R u57 (R u50 Z2497 50) 57),Z3900⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4010 u124 124),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1063 6),Z1866,Z2810⟩,⟨⟨Z503,(R Z4129 u124 124),Z503,Z503⟩,(R u57 Z1235 57),Z2043,(R u126 (R u122 Z3201 122) 126)⟩,⟨(R u70 Z673 70),Z1481,(R u48 Z2330 48),Z3517⟩,⟨Z909,(R u50 Z1699 50),Z2607,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3949,(R u65 Z27 65),(R u65 Z27 65)⟩,Z952,Z1760,Z2692⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4039,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1113 7),(R u6 Z1920 6),Z2838⟩,⟨Z561,(R (R Z1370 u89 89) u123 123),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u126 Z3292 126)⟩,⟨(R u71 Z726 71),(R u32 Z1544 32),(R u48 Z2392 48),Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3972,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z999,Z1795,Z2736⟩,⟨⟨(R u65 Z405 65),Z4078,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1153 71),(R u7 Z1967 7),Z2859⟩,⟨(R Z604 u5 5),(R u32 (R u26 Z1388 26) 32),(R (R Z2220 u105 105) u123 123),Z3373⟩,⟨(R u1 Z795 1),(R Z1581 u96 96),(R u48 Z2437 48),Z3816⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3994 u106 106),(R u6 Z262 6),(R u6 Z262 6)⟩,Z1039,Z1837,(R u126 Z2781 126)⟩,⟨⟨Z478,Z4112,Z478,Z478⟩,(R Z1210 u96 96),Z2005,Z2909⟩,⟨(R u6 Z644 6),(R (R Z1452 u61 61) u157 157),(R (R Z2301 u61 61) u173 173),Z3424⟩,⟨(R u50 (R u26 Z860 26) 50),(R u1 Z1649 1),(R u57 Z2505 57),Z3904⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4017,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1073 6),(R Z1876 u5 5),Z2814⟩,⟨⟨Z510,Z4136,Z510,Z510⟩,(R u26 Z1286 26),(R Z2062 u112 112),Z3211⟩,⟨Z682,(R u26 Z1486 26),Z2336,Z3524⟩,⟨Z919,(R u50 Z1707 50),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3928⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3955,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z973 u52 52) u148 148),Z1772,(R (R Z2699 u114 114) u124 124)⟩,⟨⟨Z368,(R Z4045 u124 124),Z368,Z368⟩,(R u7 Z1122 7),(R u6 Z1925 6),Z2843⟩,⟨Z575,(R (R Z1374 u89 89) u123 123),Z2181,Z3319⟩,⟨(R u71 Z732 71),Z1549,Z2399,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3978,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1003,Z1812,(R Z2750 u125 125)⟩,⟨⟨Z425,Z4084,Z425,Z425⟩,Z1163,(R u7 Z1976 7),Z2875⟩,⟨Z612,(R u32 Z1393 32),(R (R (R Z2270 u106 106) u112 112) u124 124),Z3380⟩,⟨(R u1 Z811 1),(R Z1585 u96 96),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3824⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3998,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1048,Z1846,(R u126 Z2788 126)⟩,⟨⟨Z486,(R Z4118 u106 106),Z486,Z486⟩,(R u57 (R u26 Z1220 26) 57),(R u48 Z2016 48),(R u57 Z2927 57)⟩,⟨(R u6 Z651 6),Z1457,Z2311,Z3441⟩,⟨(R (R Z896 u90 90) u114 114),(R Z1661 u161 161),(R u50 Z2551 50),Z3910⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4022,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1086 70),Z1884,Z2819⟩,⟨⟨Z521,Z4154,Z521,Z521⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),(R u57 Z2074 57),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u7 Z694 7),(R u126 Z1516 126),(R u126 Z2363 126),Z3548⟩,⟨Z928,(R Z1742 u114 114),Z2626,Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3940,(R u1 Z17 1),(R u1 Z17 1)⟩,Z937,Z1748,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z313 71),(R Z4029 u124 124),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1097 70),Z1895,Z2829⟩,⟨⟨Z529,Z4161,Z529,Z529⟩,(R (R Z1345 u59 59) u155 155),(R u57 Z2083 57),Z3247⟩,⟨(R u7 Z703 7),(R u32 Z1536 32),(R u48 Z2384 48),Z3633⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3960,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z984,Z1778,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u1 Z379 1),Z4067,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1130 7),(R u70 Z1944 70),Z2849⟩,⟨Z583,(R u32 Z1380 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3325⟩,⟨(R u32 Z751 32),Z1571,Z2421,Z3706⟩⟩,⟨⟨⟨Z162,Z3985,Z162,Z162⟩,(R Z1025 u5 5),Z1828,Z2756⟩,⟨⟨(R u26 Z437 26),(R Z4102 u106 106),(R u26 Z437 26),(R u26 Z437 26)⟩,(R u32 Z1178 32),(R u71 Z1994 71),Z2886⟩,⟨Z622,(R (R (R Z1424 u90 90) u96 96) u124 124),Z2277,Z3388⟩,⟨Z845,(R (R (R u32 Z1610 32) u64 64) u160 160),(R u57 (R u50 Z2490 50) 57),Z3896⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4007,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1056 u69 69),Z1851,Z2807⟩,⟨⟨Z496,Z4126,Z496,Z496⟩,(R u57 Z1231 57),(R u48 Z2028 48),(R u126 (R u122 Z3197 122) 126)⟩,⟨(R u70 Z667 70),(R Z1478 u125 125),(R (R Z2327 u105 105) u125 125),Z3500⟩,⟨Z903,Z1693,(R (R (R u50 Z2566 50) u58 58) u178 178),(R Z3917 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3944,(R u65 Z23 65),(R u65 Z23 65)⟩,Z947,Z1754,Z2679⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4036,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1103 70),(R u6 Z1912 6),Z2835⟩,⟨(R (R Z553 u44 44) u140 140),Z1354,Z2126,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u71 Z720 71),(R u32 Z1540 32),(R u48 Z2388 48),Z3644⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3969,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z995,Z1786,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R Z391 u137 137),Z4073,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u71 Z1148 71),Z1958,Z2855⟩,⟨Z599,Z1385,Z2214,Z3352⟩,⟨(R (R Z789 u96 96) u112 112),Z1576,Z2427,Z3756⟩⟩,⟨⟨⟨Z190,Z3991,Z190,Z190⟩,Z1034,Z1832,(R u50 Z2765 50)⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z4108,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,Z1193,(R u71 Z2002 71),Z2906⟩,⟨Z633,(R Z1449 u157 157),(R (R Z2297 u61 61) u173 173),Z3415⟩,⟨(R u50 (R u26 Z854 26) 50),Z1640,(R u57 Z2499 57),Z3901⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4013,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1065 6),Z1869,Z2811⟩,⟨⟨Z504,Z4131,Z504,Z504⟩,(R u26 Z1272 26),Z2049,(R u126 (R u122 Z3202 122) 126)⟩,⟨(R u70 Z674 70),(R u32 (R u26 Z1482 26) 32),(R u48 Z2331 48),Z3519⟩,⟨Z911,(R u50 Z1701 50),Z2610,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3950,(R u65 Z31 65),(R u65 Z31 65)⟩,Z954,Z1763,(R (R Z2694 u114 114) u124 124)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4042,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1116 7),(R u6 Z1921 6),Z2839⟩,⟨Z563,(R (R Z1371 u89 89) u123 123),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨(R u71 Z727 71),Z1545,Z2394,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3973 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1000,Z1798,Z2742⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z4079 u106 106),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1155 71),(R u7 Z1968 7),Z2862⟩,⟨Z607,(R u26 Z1390 26),(R Z2221 u123 123),Z3375⟩,⟨(R u1 Z798 1),(R Z1582 u96 96),(R u48 Z2439 48),Z3817⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3995,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1041,Z1839,Z2782⟩,⟨⟨Z480,(R Z4113 u106 106),Z480,Z480⟩,(R Z1213 u96 96),Z2011,Z2910⟩,⟨(R u6 Z647 6),(R (R Z1453 u61 61) u157 157),(R (R Z2302 u61 61) u173 173),Z3425⟩,⟨(R u50 (R u26 Z863 26) 50),(R u1 Z1650 1),(R u57 Z2506 57),Z3905⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4018,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1074 6),Z1880,Z2815⟩,⟨⟨Z512,(R Z4137 u124 124),Z512,Z512⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),(R u57 Z2067 57),Z3231⟩,⟨Z686,(R u26 Z1487 26),(R u48 Z2340 48),Z3545⟩,⟨Z921,(R u50 Z1710 50),(R (R Z2617 u52 52) u179 179),Z3929⟩⟩⟩,⟨⟨⟨⟨Z35,Z3956,Z35,Z35⟩,(R (R Z975 u52 52) u148 148),Z1773,Z2700⟩,⟨⟨(R u1 Z370 1),Z4047,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1124 7),(R u70 Z1935 70),Z2844⟩,⟨Z577,Z1375,Z2183,Z3320⟩,⟨Z735,Z1550,Z2401,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3979,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1004,(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z428,Z4085,Z428,Z428⟩,(R u32 Z1168 32),(R u7 Z1977 7),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z613,(R u32 Z1394 32),(R (R (R Z2272 u106 106) u112 112) u124 124),Z3382⟩,⟨(R Z814 u145 145),(R u32 Z1590 32),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3825⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4003,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1051 u69 69),Z1847,(R u126 Z2793 126)⟩,⟨⟨Z487,(R Z4119 u106 106),Z487,Z487⟩,(R u57 (R u26 Z1223 26) 57),(R u48 Z2019 48),(R u57 Z2928 57)⟩,⟨(R u6 Z653 6),Z1462,Z2317,Z3443⟩,⟨(R (R Z897 u90 90) u114 114),(R u65 Z1670 65),(R u50 Z2560 50),Z3911⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4023,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1089 70),Z1886,Z2820⟩,⟨⟨Z522,(R Z4155 u124 124),Z522,Z522⟩,Z1322,(R u57 Z2076 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z695 7),(R u126 Z1517 126),(R u126 Z2365 126),Z3550⟩,⟨Z929,(R (R Z1743 u106 106) u114 114),Z2627,(R Z3933 u124 124)⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f yy_bank0 := spliceBase (depth:=6) (n:=217) (p:=yy_prog0) (a:=yy_delta0) baseGood baseGood yy_ready0
    have checked1 : Good4 f yy_bank1 := spliceBase (depth:=6) (n:=217) (p:=yy_prog1) (a:=yy_delta1) baseGood checked0 yy_ready1
    have checked2 : Good4 f yy_bank2 := spliceBase (depth:=6) (n:=217) (p:=yy_prog2) (a:=yy_delta2) baseGood checked1 yy_ready2
    have checked3 : Good4 f yy_bank3 := spliceBase (depth:=6) (n:=217) (p:=yy_prog3) (a:=yy_delta3) baseGood checked2 yy_ready3
    exact refute (finish_target 6 217 checked3 yy_prog4 yy_ready4)
  · have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
    have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
    have u2 := (R (R Z3907 u26 26) u90 90)
    have u66 := (R (R Z3908 u26 26) u90 90)
    have u3 := (R (R Z3947 u26 26) u90 90)
    have u67 := (R (R Z3948 u26 26) u90 90)
    have u8 := (R (R Z3983 u26 26) u90 90)
    have u72 := (R (R Z3984 u26 26) u90 90)
    have u42 := (R (R (R Z4052 u26 26) u90 90) u106 106)
    have u60 := (R (R (R Z4060 u26 26) u90 90) u124 124)
    have u150 := (R Z3528 u207 207)
    have good : Claims4 f s2107561 := ⟨⟨⟨⟨⟨(R u1 Z16 1),Z1433,(R u57 (R u50 Z2496 50) 57),(R u1 Z16 1)⟩,⟨Z563,(R u50 (R u42 Z1701 42) 50),Z2812,Z563⟩,⟨Z845,(R Z1900 u69 69),Z3246,Z845⟩,⟨(R u70 Z1095 70),(R (R Z2217 u105 105) u123 123),Z3689,(R u70 Z1095 70)⟩⟩,⟨⟨(R u70 Z279 70),(R u32 Z1484 32),(R (R (R Z2616 u52 52) u59 59) u179 179),(R u70 Z279 70)⟩,⟨Z613,(R Z1768 u3 3),Z2837,Z613⟩,⟨Z931,(R u7 Z1967 7),Z3328,Z931⟩,⟨(R u71 Z1152 71),Z2317,Z4033,(R u71 Z1152 71)⟩⟩,⟨⟨(R u42 Z425 42),Z1547,(R (R Z2699 u114 114) u124 124),(R u42 Z425 42)⟩,⟨(R u70 Z668 70),Z1800,Z2859,(R u70 Z668 70)⟩,⟨Z1001,(R u48 Z2016 48),Z3412,Z1001⟩,⟨(R (R Z1213 u72 72) u96 96),(R u48 Z2383 48),Z4071,(R (R Z1213 u72 72) u96 96)⟩⟩,⟨⟨Z507,(R (R (R u32 Z1610 32) u64 64) u160 160),(R u50 Z2759 50),Z507⟩,⟨(R u71 Z732 71),Z1852,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u71 Z732 71)⟩,⟨(R Z1051 u69 69),(R u57 Z2080 57),Z3517,(R Z1051 u69 69)⟩,⟨(R (R Z1371 u89 89) u123 123),Z2422,Z4131,(R (R Z1371 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1451 u61 61) u157 157),(R u57 Z2503 57),(R u65 Z32 65)⟩,⟨Z577,(R (R Z1742 u66 66) u114 114),Z2817,Z577⟩,⟨Z872,(R u6 Z1918 6),(R (R Z3259 u123 123) u125 125),Z872⟩,⟨(R u7 Z1116 7),(R (R Z2222 u105 105) u123 123),Z3817,(R u7 Z1116 7)⟩⟩,⟨⟨(R u71 Z312 71),Z1534,(R (R Z2641 u113 113) u123 123),(R u71 Z312 71)⟩,⟨Z622,Z1775,Z2841,Z622⟩,⟨Z939,(R u7 Z1977 7),Z3372,Z939⟩,⟨Z1158,(R (R Z2327 u105 105) u125 125),Z4047,Z1158⟩⟩,⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),Z1553,(R (R Z2725 u61 61) u181 181),(R (R (R Z472 u66 66) u90 90) u106 106)⟩,⟨Z686,Z1828,Z2875,Z686⟩,⟨Z1019,(R u48 Z2028 48),Z3427,Z1019⟩,⟨(R u57 Z1232 57),(R u48 Z2387 48),Z4078,(R u57 Z1232 57)⟩⟩,⟨⟨Z519,(R u1 Z1644 1),(R Z2777 u62 62),Z519⟩,⟨(R u48 (R u32 Z755 32) 48),(R Z1874 u5 5),(R u126 Z3198 126),(R u48 (R u32 Z755 32) 48)⟩,⟨(R u6 Z1063 6),(R u42 Z2126 42),Z3555,(R u6 Z1063 6)⟩,⟨Z1375,(R Z2430 u112 112),Z4157,Z1375⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1468,(R u50 Z2551 50),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z583,Z1746,Z2821,Z583⟩,⟨Z905,(R u70 Z1935 70),(R (R (R Z3315 u96 96) u112 112) u124 124),Z905⟩,⟨(R u7 Z1127 7),Z2276,Z3866,(R u7 Z1127 7)⟩⟩,⟨⟨(R u1 Z370 1),(R u32 Z1538 32),(R (R Z2646 u113 113) u123 123),(R u1 Z370 1)⟩,⟨(R u6 Z644 6),Z1783,Z2846,(R u6 Z644 6)⟩,⟨Z951,(R u71 Z1997 71),Z3378,Z951⟩,⟨(R u32 Z1174 32),(R u48 Z2331 48),(R (R Z4053 u26 26) u90 90),(R u32 Z1174 32)⟩⟩,⟨⟨Z484,Z1575,(R (R Z2747 u113 113) u125 125),Z484⟩,⟨(R u7 Z704 7),Z1837,(R (R (R Z2885 u52 52) u64 64) u184 184),(R u7 Z704 7)⟩,⟨Z1034,(R (R Z2059 u72 72) u112 112),Z3488,Z1034⟩,⟨Z1322,(R u48 Z2392 48),Z4086,Z1322⟩⟩,⟨⟨Z528,(R u1 Z1656 1),(R u126 Z2787 126),Z528⟩,⟨Z792,Z1881,(R u126 (R Z3208 u125 125) 126),Z792⟩,⟨(R u6 Z1074 6),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3642,(R u6 Z1074 6)⟩,⟨(R u60 Z1384 60),(R u48 Z2444 48),(R u60 Z1384 60),(R u60 Z1384 60)⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z1479 u89 89) u125 125),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),(R u6 Z263 6)⟩,⟨(R Z602 u5 5),Z1752,Z2833,(R Z602 u5 5)⟩,⟨(R Z919 u3 3),(R u70 Z1944 70),Z3320,(R Z919 u3 3)⟩,⟨(R u71 Z1142 71),(R (R Z2301 u61 61) u173 173),Z4018,(R u71 Z1142 71)⟩⟩,⟨⟨(R Z391 u137 137),(R u32 Z1543 32),Z2692,(R Z391 u137 137)⟩,⟨(R u6 Z651 6),(R Z1794 u67 67),Z2853,(R u6 Z651 6)⟩,⟨(R (R Z977 u52 52) u148 148),(R u71 Z2003 71),Z3385,(R (R Z977 u52 52) u148 148)⟩,⟨Z1190,(R u48 (R u42 Z2342 42) 48),(R (R Z4059 u26 26) u90 90),Z1190⟩⟩,⟨⟨Z493,(R Z1581 u96 96),(R (R Z2752 u113 113) u125 125),Z493⟩,⟨(R u71 Z726 71),Z1847,Z2909,(R u71 Z726 71)⟩,⟨Z1041,(R u57 (R u42 Z2072 42) 57),Z3498,Z1041⟩,⟨(R (R Z1347 u59 59) u155 155),Z2401,Z4123,(R (R Z1347 u59 59) u155 155)⟩⟩,⟨⟨(R (R Z553 u44 44) u140 140),(R u65 Z1679 65),Z2808,(R (R Z553 u44 44) u140 140)⟩,⟨(R u1 Z806 1),Z1889,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u1 Z806 1)⟩,⟨(R u70 Z1086 70),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3651,(R u70 Z1086 70)⟩,⟨Z1409,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z1409,Z1409⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1434,(R u57 (R u50 Z2497 50) 57),(R u1 Z17 1)⟩,⟨Z569,(R u50 (R u42 Z1707 42) 50),Z2813,Z569⟩,⟨(R u50 Z849 50),(R Z1901 u69 69),Z3247,(R u50 Z849 50)⟩,⟨(R u70 Z1103 70),(R (R Z2219 u105 105) u123 123),Z3690,(R u70 Z1103 70)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z1506 u26 26) u62 62),(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z616,(R Z1769 u3 3),Z2838,Z616⟩,⟨Z933,(R u7 Z1968 7),Z3351,Z933⟩,⟨(R u71 Z1153 71),(R (R Z2323 u105 105) u125 125),Z4034,(R u71 Z1153 71)⟩⟩,⟨⟨(R u42 Z428 42),Z1549,Z2700,(R u42 Z428 42)⟩,⟨(R u70 Z670 70),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2862,(R u70 Z670 70)⟩,⟨Z1002,(R u48 Z2019 48),Z3415,Z1002⟩,⟨(R (R Z1214 u72 72) u96 96),(R u48 Z2384 48),Z4072,(R (R Z1214 u72 72) u96 96)⟩⟩,⟨⟨Z510,(R (R (R u32 Z1612 32) u64 64) u160 160),(R u50 Z2760 50),Z510⟩,⟨Z739,Z1860,(R u126 (R u122 Z3195 122) 126),Z739⟩,⟨(R Z1053 u69 69),(R u57 Z2081 57),Z3519,(R Z1053 u69 69)⟩,⟨(R (R Z1372 u89 89) u123 123),Z2424,Z4134,(R (R Z1372 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1452 u61 61) u157 157),(R u57 Z2505 57),(R u65 Z33 65)⟩,⟨Z578,(R (R (R Z1743 u66 66) u106 106) u114 114),Z2818,Z578⟩,⟨Z898,(R u6 Z1921 6),(R (R Z3260 u123 123) u125 125),Z898⟩,⟨(R u7 Z1118 7),Z2258,Z3823,(R u7 Z1118 7)⟩⟩,⟨⟨(R u71 Z313 71),(R u32 Z1535 32),(R (R Z2642 u113 113) u123 123),(R u71 Z313 71)⟩,⟨Z625,Z1777,Z2843,Z625⟩,⟨Z942,(R u7 Z1978 7),Z3373,Z942⟩,⟨Z1163,(R (R Z2328 u105 105) u125 125),(R (R Z4048 u26 26) u90 90),Z1163⟩⟩,⟨⟨Z474,Z1571,(R (R Z2726 u61 61) u181 181),Z474⟩,⟨(R u7 Z694 7),Z1830,(R (R (R Z2880 u52 52) u64 64) u184 184),(R u7 Z694 7)⟩,⟨Z1022,(R Z2034 u8 8),Z3441,Z1022⟩,⟨(R u57 Z1234 57),(R u48 Z2388 48),Z4080,(R u57 Z1234 57)⟩⟩,⟨⟨(R Z521 u67 67),(R u1 Z1647 1),(R u126 Z2781 126),(R Z521 u67 67)⟩,⟨(R u48 (R u32 Z758 32) 48),(R Z1875 u5 5),(R u126 Z3200 126),(R u48 (R u32 Z758 32) 48)⟩,⟨(R u6 Z1069 6),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3602,(R u6 Z1069 6)⟩,⟨(R u32 Z1380 32),(R Z2433 u112 112),Z4158,(R u32 Z1380 32)⟩⟩⟩,⟨⟨⟨Z187,(R (R Z1476 u89 89) u125 125),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z187⟩,⟨Z590,Z1748,Z2823,Z590⟩,⟨Z907,(R u70 Z1938 70),Z3317,Z907⟩,⟨(R u7 Z1129 7),(R (R Z2297 u61 61) u173 173),Z3868,(R u7 Z1129 7)⟩⟩,⟨⟨(R u1 Z376 1),(R u32 Z1539 32),Z2679,(R u1 Z376 1)⟩,⟨(R u6 Z647 6),Z1784,Z2847,(R u6 Z647 6)⟩,⟨Z952,(R u71 Z1999 71),Z3380,Z952⟩,⟨(R u32 Z1178 32),(R u48 Z2333 48),(R (R Z4054 u26 26) u90 90),(R u32 Z1178 32)⟩⟩,⟨⟨Z486,Z1576,(R (R Z2748 u113 113) u125 125),Z486⟩,⟨(R u7 Z706 7),Z1839,Z2890,(R u7 Z706 7)⟩,⟨Z1035,(R (R Z2061 u72 72) u112 112),Z3489,Z1035⟩,⟨(R (R Z1344 u59 59) u155 155),Z2396,Z4089,(R (R Z1344 u59 59) u155 155)⟩⟩,⟨⟨Z538,(R Z1661 u161 161),(R u126 Z2788 126),Z538⟩,⟨(R u1 Z795 1),Z1883,Z3211,(R u1 Z795 1)⟩,⟨(R u6 Z1076 6),Z2170,Z3644,(R u6 Z1076 6)⟩,⟨(R u32 Z1392 32),(R u48 Z2450 48),(R u32 Z1392 32),(R u32 Z1392 32)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z1480 u89 89) u125 125),Z2594,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z609,Z1754,Z2834,Z609⟩,⟨(R Z921 u3 3),(R u70 Z1949 70),Z3321,(R Z921 u3 3)⟩,⟨(R u71 Z1144 71),(R (R Z2302 u61 61) u173 173),Z4028,(R u71 Z1144 71)⟩⟩,⟨⟨(R u65 Z405 65),(R u32 Z1544 32),(R (R Z2694 u114 114) u124 124),(R u65 Z405 65)⟩,⟨(R u6 Z653 6),(R Z1795 u67 67),Z2854,(R u6 Z653 6)⟩,⟨Z981,(R u71 Z2004 71),Z3386,Z981⟩,⟨Z1193,(R u126 Z2363 126),(R (R Z4062 u26 26) u90 90),Z1193⟩⟩,⟨⟨(R Z495 u3 3),(R Z1585 u96 96),Z2753,(R Z495 u3 3)⟩,⟨(R u71 Z727 71),Z1848,(R u57 Z2926 57),(R u71 Z727 71)⟩,⟨Z1043,(R u57 (R u42 Z2074 42) 57),Z3500,Z1043⟩,⟨Z1356,Z2419,Z4126,Z1356⟩⟩,⟨⟨Z558,(R (R Z1687 u105 105) u113 113),Z2809,Z558⟩,⟨(R u65 Z824 65),Z1890,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u65 Z824 65)⟩,⟨(R u70 Z1089 70),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3663,(R u70 Z1089 70)⟩,⟨(R (R (R Z1427 u90 90) u96 96) u124 124),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),(R (R (R Z1427 u90 90) u96 96) u124 124),(R (R (R Z1427 u90 90) u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z1449 u157 157),(R u57 Z2499 57),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z574,(R u50 (R u42 Z1710 42) 50),Z2814,Z574⟩,⟨(R u50 Z858 50),(R u6 Z1912 6),Z3257,(R u50 Z858 50)⟩,⟨Z1105,(R (R Z2220 u105 105) u123 123),Z3696,Z1105⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u126 Z1516 126),(R (R (R Z2619 u52 52) u59 59) u179 179),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z618,(R Z1772 u3 3),Z2839,Z618⟩,⟨Z935,(R u7 Z1974 7),Z3352,Z935⟩,⟨(R u71 Z1155 71),(R (R Z2325 u105 105) u125 125),Z4036,(R u71 Z1155 71)⟩⟩,⟨⟨(R u42 Z434 42),Z1550,(R (R Z2721 u61 61) u181 181),(R u42 Z434 42)⟩,⟨(R u70 Z679 70),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2863,(R u70 Z679 70)⟩,⟨Z1004,(R u48 Z2022 48),Z3417,Z1004⟩,⟨(R u57 Z1229 57),(R u48 Z2385 48),Z4073,(R u57 Z1229 57)⟩⟩,⟨⟨Z513,(R (R (R u32 Z1613 32) u64 64) u160 160),(R u50 Z2765 50),Z513⟩,⟨(R u32 Z742 32),Z1866,(R u126 (R u122 Z3196 122) 126),(R u32 Z742 32)⟩,⟨Z1057,(R u57 Z2083 57),Z3524,Z1057⟩,⟨(R Z1373 u123 123),Z2425,Z4153,(R Z1373 u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z1454 u61 61) u157 157),(R u57 Z2506 57),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z580,(R (R (R Z1744 u66 66) u106 106) u114 114),Z2819,Z580⟩,⟨Z900,(R u6 Z1923 6),(R (R Z3263 u123 123) u125 125),Z900⟩,⟨(R u7 Z1120 7),(R (R (R Z2272 u106 106) u112 112) u124 124),Z3824,(R u7 Z1120 7)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u32 Z1536 32),(R (R Z2644 u113 113) u123 123),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z627 u69 69),Z1778,Z2844,(R Z627 u69 69)⟩,⟨(R Z945 u67 67),(R u71 Z1988 71),Z3375,(R Z945 u67 67)⟩,⟨(R u32 Z1168 32),Z2329,(R (R Z4049 u26 26) u90 90),(R u32 Z1168 32)⟩⟩,⟨⟨Z480,Z1572,Z2729,Z480⟩,⟨(R u7 Z695 7),Z1831,(R (R (R Z2881 u52 52) u64 64) u184 184),(R u7 Z695 7)⟩,⟨(R Z1025 u5 5),Z2038,Z3445,(R Z1025 u5 5)⟩,⟨(R u57 Z1235 57),(R u48 Z2389 48),Z4084,(R u57 Z1235 57)⟩⟩,⟨⟨(R Z522 u67 67),(R u1 Z1653 1),Z2782,(R Z522 u67 67)⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R Z1876 u5 5),(R u126 (R u122 Z3201 122) 126),(R (R (R Z789 u72 72) u96 96) u112 112)⟩,⟨(R u6 Z1071 6),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3603,(R u6 Z1071 6)⟩,⟨(R u32 Z1381 32),(R u48 Z2437 48),Z4161,(R u32 Z1381 32)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z1477 u89 89) u125 125),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),(R u6 Z261 6)⟩,⟨Z596,Z1749,Z2824,Z596⟩,⟨Z913,(R u70 Z1940 70),Z3318,Z913⟩,⟨(R u7 Z1130 7),(R (R Z2299 u61 61) u173 173),(R (R Z4016 u26 26) u90 90),(R u7 Z1130 7)⟩⟩,⟨⟨(R u1 Z379 1),(R u32 Z1540 32),Z2680,(R u1 Z379 1)⟩,⟨(R u6 Z648 6),Z1786,Z2849,(R u6 Z648 6)⟩,⟨(R (R Z973 u52 52) u148 148),(R u71 Z2000 71),Z3382,(R (R Z973 u52 52) u148 148)⟩,⟨(R u32 Z1181 32),(R u42 Z2334 42),(R (R Z4057 u26 26) u90 90),(R u32 Z1181 32)⟩⟩,⟨⟨Z487,Z1578,(R Z2750 u125 125),Z487⟩,⟨(R u71 Z721 71),Z1841,Z2904,(R u71 Z721 71)⟩,⟨Z1037,(R u57 (R u42 Z2067 42) 57),Z3491,Z1037⟩,⟨(R (R Z1345 u59 59) u155 155),Z2398,Z4108,(R (R Z1345 u59 59) u155 155)⟩⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R u65 Z1670 65),Z2806,(R (R Z550 u44 44) u140 140)⟩,⟨(R u1 Z800 1),Z1884,Z3231,(R u1 Z800 1)⟩,⟨(R u6 Z1077 6),Z2181,Z3645,(R u6 Z1077 6)⟩,⟨(R u60 (R u32 Z1393 32) 60),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),(R u60 (R u32 Z1393 32) 60),(R u60 (R u32 Z1393 32) 60)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1481,Z2613,(R u70 Z277 70)⟩,⟨Z610,Z1760,Z2835,Z610⟩,⟨Z928,Z1952,Z3323,Z928⟩,⟨(R u71 Z1148 71),Z2304,Z4031,(R u71 Z1148 71)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1545,(R (R Z2695 u114 114) u124 124),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z656 u142 142),(R Z1798 u67 67),Z2855,(R Z656 u142 142)⟩,⟨Z984,Z2005,Z3388,Z984⟩,⟨Z1196,(R u126 Z2365 126),Z4063,Z1196⟩⟩,⟨⟨Z504,(R u32 Z1595 32),(R u50 Z2754 50),Z504⟩,⟨(R u71 Z729 71),Z1849,(R u57 Z2927 57),(R u71 Z729 71)⟩,⟨Z1045,(R u57 Z2076 57),Z3501,Z1045⟩,⟨Z1365,Z2420,Z4127,Z1365⟩⟩,⟨⟨Z560,Z1693,Z2810,Z560⟩,⟨(R u65 Z830 65),Z1892,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z830 65)⟩,⟨(R u70 Z1091 70),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3665,(R u70 Z1091 70)⟩,⟨Z1428,(R u57 (R u50 Z2490 50) 57),Z1428,Z1428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z1450 u61 61) u157 157),(R u57 Z2502 57),(R u65 Z31 65)⟩,⟨Z575,Z1720,Z2815,Z575⟩,⟨(R (R Z866 u2 2) u26 26),(R u6 Z1915 6),(R (R Z3258 u123 123) u125 125),(R (R Z866 u2 2) u26 26)⟩,⟨Z1110,(R Z2221 u123 123),Z3756,Z1110⟩⟩,⟨⟨(R u71 Z311 71),(R u126 Z1517 126),Z2639,(R u71 Z311 71)⟩,⟨Z619,Z1773,Z2840,Z619⟩,⟨Z937,(R u7 Z1976 7),Z3353,Z937⟩,⟨(R u71 Z1156 71),(R Z2326 u125 125),Z4042,(R u71 Z1156 71)⟩⟩,⟨⟨(R (R Z442 u2 2) u26 26),Z1552,(R (R Z2722 u61 61) u181 181),(R (R Z442 u2 2) u26 26)⟩,⟨Z682,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2869,Z682⟩,⟨Z1013,(R u48 Z2025 48),Z3420,Z1013⟩,⟨(R u57 Z1231 57),(R u48 Z2386 48),Z4076,(R u57 Z1231 57)⟩⟩,⟨⟨Z516,Z1640,(R u50 Z2766 50),Z516⟩,⟨(R u48 (R u32 Z749 32) 48),Z1869,(R u126 (R u122 Z3197 122) 126),(R u48 (R u32 Z749 32) 48)⟩,⟨(R u6 Z1060 6),(R u42 Z2122 42),Z3545,(R u6 Z1060 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z2427,Z4154,(R (R Z1374 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨Z161,Z1462,(R u50 Z2547 50),Z161⟩,⟨Z581,(R (R (R Z1745 u66 66) u106 106) u114 114),Z2820,Z581⟩,⟨Z902,(R u6 Z1925 6),(R u126 Z3292 126),Z902⟩,⟨(R u7 Z1122 7),(R (R (R Z2275 u106 106) u112 112) u124 124),Z3854,(R u7 Z1122 7)⟩⟩,⟨⟨Z368,(R u32 Z1537 32),(R Z2645 u123 123),Z368⟩,⟨Z633,Z1780,Z2845,Z633⟩,⟨(R Z947 u67 67),(R u71 Z1993 71),Z3376,(R Z947 u67 67)⟩,⟨(R u32 Z1172 32),(R u48 (R u42 Z2330 42) 48),(R (R Z4051 u26 26) u90 90),(R u32 Z1172 32)⟩⟩,⟨⟨Z481,Z1573,Z2742,Z481⟩,⟨(R u7 Z700 7),Z1833,(R (R (R Z2884 u52 52) u64 64) u184 184),(R u7 Z700 7)⟩,⟨Z1032,Z2049,Z3446,Z1032⟩,⟨(R Z1237 u26 26),(R u48 Z2390 48),Z4085,(R Z1237 u26 26)⟩⟩,⟨⟨Z527,(R u1 Z1655 1),Z2783,Z527⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z1880,(R u126 (R u122 Z3203 122) 126),(R (R (R Z790 u72 72) u96 96) u112 112)⟩,⟨(R u6 Z1073 6),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3613,(R u6 Z1073 6)⟩,⟨(R u60 (R u32 Z1382 32) 60),(R u48 Z2439 48),Z4164,(R u60 (R u32 Z1382 32) 60)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z1478 u125 125),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),(R u6 Z262 6)⟩,⟨(R Z601 u5 5),Z1751,Z2829,(R Z601 u5 5)⟩,⟨Z916,(R u70 Z1941 70),Z3319,Z916⟩,⟨(R u71 Z1139 71),(R (R Z2300 u61 61) u173 173),Z4017,(R u71 Z1139 71)⟩⟩,⟨⟨(R u1 Z382 1),(R u32 Z1541 32),Z2683,(R u1 Z382 1)⟩,⟨(R u6 Z650 6),Z1789,Z2850,(R u6 Z650 6)⟩,⟨(R (R Z976 u52 52) u148 148),(R u71 Z2002 71),Z3384,(R (R Z976 u52 52) u148 148)⟩,⟨(R Z1186 u8 8),(R u48 (R u42 Z2340 42) 48),(R (R Z4058 u26 26) u90 90),(R Z1186 u8 8)⟩⟩,⟨⟨Z490,Z1579,(R (R Z2751 u113 113) u125 125),Z490⟩,⟨(R u71 Z723 71),Z1846,Z2908,(R u71 Z723 71)⟩,⟨Z1039,(R u57 (R u42 Z2070 42) 57),Z3495,Z1039⟩,⟨(R (R Z1346 u59 59) u155 155),Z2399,Z4109,(R (R Z1346 u59 59) u155 155)⟩⟩,⟨⟨(R (R Z552 u44 44) u140 140),(R u65 Z1673 65),Z2807,(R (R Z552 u44 44) u140 140)⟩,⟨(R u1 Z804 1),Z1886,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u1 Z804 1)⟩,⟨(R Z1079 u150 150),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3649,(R Z1079 u150 150)⟩,⟨(R u60 (R u32 Z1394 32) 60),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),(R u60 (R u32 Z1394 32) 60),(R u60 (R u32 Z1394 32) 60)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u32 Z1483 32),(R (R (R Z2615 u52 52) u59 59) u179 179),(R u70 Z278 70)⟩,⟨Z612,Z1763,Z2836,Z612⟩,⟨Z929,Z1958,Z3327,Z929⟩,⟨(R u71 Z1150 71),Z2306,(R (R Z4032 u26 26) u90 90),(R u71 Z1150 71)⟩⟩,⟨⟨Z421,Z1546,(R (R Z2697 u114 114) u124 124),Z421⟩,⟨(R u70 Z667 70),Z1799,Z2857,(R u70 Z667 70)⟩,⟨Z998,Z2011,Z3390,Z998⟩,⟨(R (R Z1210 u72 72) u96 96),Z2382,Z4067,(R (R Z1210 u72 72) u96 96)⟩⟩,⟨⟨Z506,(R (R (R u32 Z1609 32) u64 64) u160 160),Z2757,Z506⟩,⟨(R u71 Z730 71),Z1850,(R u57 Z2928 57),(R u71 Z730 71)⟩,⟨Z1048,(R u57 Z2078 57),Z3505,Z1048⟩,⟨(R (R Z1370 u89 89) u123 123),Z2421,Z4128,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨Z561,(R u42 Z1698 42),Z2811,Z561⟩,⟨(R (R Z840 u89 89) u113 113),Z1895,Z3245,(R (R Z840 u89 89) u113 113)⟩,⟨(R u70 Z1093 70),Z2214,Z3670,(R u70 Z1093 70)⟩,⟨Z1429,(R u57 (R u50 Z2493 50) 57),Z1429,Z1429⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
    exact refute (finish_target 6 217 checked0 prog1 ready1)
