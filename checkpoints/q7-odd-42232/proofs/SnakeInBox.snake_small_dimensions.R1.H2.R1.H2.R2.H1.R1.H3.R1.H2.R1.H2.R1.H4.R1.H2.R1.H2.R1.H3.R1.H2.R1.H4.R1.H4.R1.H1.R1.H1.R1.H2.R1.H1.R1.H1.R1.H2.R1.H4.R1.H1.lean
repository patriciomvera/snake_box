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
private def s2441123 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3449251) (lf 548871) (lf 548871)) (lf 10994520702001000833058) (lf 8560262142083443769540) (lf 1135039063399170220)) (node (node (lf 1812111379) (lf 2031761) (lf 1812111379) (lf 1812111379)) (lf 91882494582086001678942224) (lf 5436465225) (lf 2072825)) (node (node (lf 102815008792731) (lf 15436775526) (lf 102815008792731) (lf 102815008792731)) (lf 11584834534455804051498) (lf 122060556427418) (lf 3178765)) (node (lf 2886000675) (lf 4228325409) (lf 1612349146651181094) (lf 3473729))) (node (node (node (lf 303109) (lf 3539327) (lf 303109) (lf 303109)) (lf 1053944579064422562) (lf 129206375243971) (lf 69826438291535)) (node (node (lf 117108525670547) (lf 119858042454056) (lf 117108525670547) (lf 117108525670547)) (lf 3959840787) (lf 6107586579) (lf 1153058409375531192)) (node (node (lf 6241394717) (lf 138553095848026) (lf 6241394717) (lf 6241394717)) (lf 68723570860085) (lf 1135028616763703452) (lf 3211543)) (node (lf 774711505958748292) (lf 42336097181763) (lf 128108608430249) (lf 3342667))) (node (node (node (lf 79790579942186610048679940) (lf 2031749) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906250925) (lf 14027432139) (lf 140203773485231)) (node (node (lf 118209782161559) (lf 16644472884) (lf 118209782161559) (lf 118209782161559)) (lf 11437260579116744491030) (lf 1540282755446358086) (lf 1720444884026638398)) (node (node (lf 2214846491) (lf 139654889193596) (lf 2214846491) (lf 2214846491)) (lf 1135011022429913244) (lf 140202699612375) (lf 3375401)) (node (lf 127005875314855) (lf 56630687899719) (lf 13355938164705535475786) (lf 3408225))) (node (node (node (lf 1433735) (lf 16107233392) (lf 1433735) (lf 1433735)) (lf 11879702699) (lf 5302214727) (lf 141303419363561)) (node (node (lf 119307817394327) (lf 117660227125306) (lf 119307817394327) (lf 119307817394327)) (lf 31339638497305) (lf 119311441666201) (lf 141304157634800)) (node (lf 14966579351) (lf 69823216705567) (lf 876643) (lf 3522869)) (node (lf 128104447402149) (lf 8486430125394151096454) (lf 8389501035) (lf 3441003)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (lf 129204361732267) (lf 8560262142083443769480) (lf 62129856929871)) (node (node (lf 3422773267) (lf 102264782405656) (lf 3422773267) (lf 3422773267)) (lf 132503030833321) (lf 7583965261) (lf 2072757)) (node (node (lf 120409073885339) (lf 16913170556) (lf 120409073885339) (lf 120409073885339)) (lf 103916399583387) (lf 1810525) (lf 3293453)) (node (lf 93469629776035) (lf 1441184869865881632) (lf 128108608413863) (lf 3178821))) (node (node (node (lf 1351813) (lf 12214902838) (lf 1351813) (lf 1351813)) (lf 7315234859) (lf 129207314800843) (lf 140203907735787)) (node (node (lf 7822230220957885309060) (lf 16644374568) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11363464596172608782356) (lf 121510599237781) (lf 208915598639164)) (node (node (lf 10805813403) (lf 16644882534) (lf 10805813403) (lf 10805813403)) (lf 4094074909) (lf 6376087639) (lf 3424537)) (node (lf 1368103) (lf 11953832472922519257092) (lf 136904835670185) (lf 3227987))) (node (node (node (lf 7379454313395251101828) (lf 11275395112) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8707709976289488486564) (lf 14027432133) (lf 9372026984762366017710)) (node (node (lf 118209782210711) (lf 109963377180726) (lf 118209782210711) (lf 118209782210711)) (lf 104465954168982) (lf 122610110881991) (lf 141304358756543)) (node (lf 2080595991) (lf 4228341807) (lf 140202699579599) (lf 3195179)) (node (lf 127005875364007) (lf 98531217785703672605851654) (lf 131407546245323) (lf 3514795))) (node (node (node (lf 1695919) (lf 17046757502) (lf 1695919) (lf 1695919)) (lf 11745452199) (lf 7449862223) (lf 141303419347153)) (node (node (lf 7969822186296669536392) (lf 16644522042) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614297269) (lf 1117012018962530456) (lf 3219847)) (node (lf 270367) (lf 105015911309471) (lf 6913024067) (lf 3473719)) (node (lf 128104447402121) (lf 44535120453701) (lf 7584194637) (lf 3309935)))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 1335431) (lf 1335431)) (lf 102816082649251) (lf 58829979623499) (lf 62129856897071)) (node (node (lf 10403111059) (lf 16644243480) (lf 10403111059) (lf 10403111059)) (lf 3691421747) (lf 132505178579145) (lf 17249018073)) (node (node (lf 120409073868947) (lf 128657222615126) (lf 120409073868947) (lf 120409073868947)) (lf 855787295844155546) (lf 8389369933) (lf 3244303)) (node (lf 29140078370853) (lf 6644342851) (lf 127558852591782) (lf 3342663))) (node (node (node (lf 319495) (lf 1736709) (lf 319495) (lf 319495)) (lf 4094009381) (lf 1053962173398212802) (lf 132507192058063)) (node (node (lf 47832447049751) (lf 102266661453876) (lf 47832447049751) (lf 47832447049751)) (lf 12685090997) (lf 121510330671253) (lf 17249050845)) (node (node (lf 10805813397) (lf 16644915306) (lf 10805813397) (lf 10805813397)) (lf 68723570810925) (lf 6376054863) (lf 3277083)) (node (lf 56628540203047) (lf 117111747322053) (lf 1117020816129196200) (lf 3408215))) (node (node (node (lf 1417373) (lf 13422878792) (lf 1417373) (lf 1417373)) (lf 4228259887) (lf 15906480325) (lf 1974385)) (node (node (lf 7896026205551489900678) (lf 126456051843126) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1515577) (lf 122060287959190) (lf 140754602934462)) (node (lf 10805829787) (lf 4228309023) (lf 1144036915261587614) (lf 3326251)) (node (lf 8486322024707295297670) (lf 118211393167559) (lf 130857723322538) (lf 3457381))) (node (node (node (lf 401425) (lf 12214255633) (lf 401425) (lf 401425)) (lf 16040452263) (lf 13893198023) (lf 9445818464107210014896)) (node (node (lf 32437673631771) (lf 126457259802696) (lf 32437673631771) (lf 32437673631771)) (lf 136901614280857) (lf 12765570287955625001034) (lf 3350935)) (node (lf 270361) (lf 140200551833775) (lf 7315431461) (lf 3440955)) (node (lf 8560118009301034123428) (lf 128106595147973) (lf 139104396091627) (lf 3457393)))) (node (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (lf 837765199746654370) (lf 12175328513094859710530) (lf 61030076833871)) (node (node (lf 29139004497941) (lf 102265856147496) (lf 29139004497941) (lf 29139004497941)) (lf 3959873587) (lf 6107619411) (lf 16711884985)) (node (node (lf 2214830107) (lf 139652339056726) (lf 2214830107) (lf 2214830107)) (lf 4094124085) (lf 121510733455517) (lf 3178773)) (node (lf 95119098552483) (lf 13624713411) (lf 132506789404873) (lf 3162443))) (node (node (node (lf 1368199) (lf 15436128358) (lf 1368199) (lf 1368199)) (lf 12684992683) (lf 6241755205) (lf 140203773485287)) (node (node (lf 100615582834835) (lf 119858847760436) (lf 100615582834835) (lf 100615582834835)) (lf 34638307680295) (lf 1761367) (lf 69826438225983)) (node (node (lf 14832345237) (lf 138554572243056) (lf 14832345237) (lf 14832345237)) (lf 139100906021037) (lf 8523603999) (lf 3309861)) (node (lf 100616656707747) (lf 954875284611965060) (lf 59930565173323) (lf 3391835))) (node (node (node (lf 385055) (lf 14630469639) (lf 385055) (lf 385055)) (lf 7449468971) (lf 5436465227) (lf 1657386792661942320)) (node (node (lf 10330428900450345598996) (lf 138550679928886) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3825655849) (lf 119311441764553) (lf 141304358969585)) (node (lf 10671579287) (lf 34638576148527) (lf 1585318752055590944) (lf 3375413)) (node (lf 10920724715757726105608) (lf 127007486173379) (lf 1941613) (lf 3424615))) (node (node (node (lf 1450129) (lf 14362001425) (lf 1450129) (lf 1450129)) (lf 7583703087) (lf 16040714439) (lf 811091)) (node (node (lf 50031738707987) (lf 138551887888456) (lf 50031738707987) (lf 50031738707987)) (lf 1116994424494424216) (lf 122610379350171) (lf 3547567)) (node (lf 1335331) (lf 1144019321196298398) (lf 195720318058532) (lf 3350935)) (node (lf 8560118009301034107016) (lf 114912455598217) (lf 139104127639725) (lf 3424627))))) (node (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (lf 10994736874783114616866) (lf 7969930299079227113608) (lf 1957999)) (node (node (lf 3422724115) (lf 92369177608216) (lf 3422724115) (lf 3422724115)) (lf 97318524526761) (lf 7583965263) (lf 2040021)) (node (node (lf 120407194837147) (lf 15705210986) (lf 120407194837147) (lf 120407194837147)) (lf 11584834534455804051482) (lf 999920078253801626) (lf 3195149)) (node (lf 11208532131) (lf 1441185969646010416) (lf 1612345298024710182) (lf 3506497))) (node (node (node (lf 565253) (lf 11274616837) (lf 565253) (lf 565253)) (lf 1417261) (lf 129207314784459) (lf 69826438291503)) (node (node (lf 117108525703317) (lf 126455112319016) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 12470404365078690807826) (lf 2072701)) (node (node (lf 6241361941) (lf 139652607492186) (lf 6241361941) (lf 6241361941)) (lf 68723570860077) (lf 1135028616763637916) (lf 3227927)) (node (lf 810740302977712260) (lf 4899512387) (lf 136905372803273) (lf 3457357))) (node (node (node (lf 110512261243017) (lf 16912523388) (lf 110512261243017) (lf 110512261243017)) (lf 12684992677) (lf 13758980293) (lf 140203773452495)) (node (node (lf 100615985488019) (lf 138550545711156) (lf 100615985488019) (lf 100615985488019)) (lf 105015777091735) (lf 1540282755446358038) (lf 1720444884026638398)) (node (lf 2214846487) (lf 1135011022027194524) (lf 122610245099679) (lf 3424553)) (node (lf 100617059360931) (lf 56630687883331) (lf 13355938164705535475754) (lf 3440993))) (node (node (node (lf 1695879) (lf 2031623) (lf 1695879) (lf 1695879)) (lf 11879702695) (lf 6375989323) (lf 141303419363537)) (node (node (lf 6789122479188201341064) (lf 126456320278586) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825541145) (lf 136903762043033) (lf 3162371)) (node (lf 14966841503) (lf 69823216672799) (lf 811075) (lf 3359031)) (node (lf 101716705222823) (lf 8486466154191170060422) (lf 7315742765) (lf 3457387)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (lf 102815948431523) (lf 8560262142083443753096) (lf 62129856929839)) (node (node (lf 5570256915) (lf 14228324376) (lf 5570256915) (lf 5570256915)) (lf 797232803100295312) (lf 7583965257) (lf 1745077)) (node (node (lf 102815008776339) (lf 17047388286) (lf 102815008776339) (lf 102815008776339)) (lf 105015911211163) (lf 6241869901) (lf 3326221)) (node (lf 1351717) (lf 4765294659) (lf 131407143297191) (lf 3195205))) (node (node (node (lf 1613957) (lf 12483338298) (lf 1613957) (lf 1613957)) (lf 3288703013) (lf 129207314768067) (lf 132507192090831)) (node (node (lf 1237015) (lf 138549740404776) (lf 1237015) (lf 1237015)) (lf 11363446580124630417428) (lf 14564368581) (lf 1711436585126035516)) (node (node (lf 10537361557) (lf 138553901154406) (lf 10537361557) (lf 10537361557)) (lf 8389107765) (lf 6376087631) (lf 3162395)) (node (lf 56628003282983) (lf 112713432342723) (lf 1117024664621465800) (lf 3277139))) (node (node (node (lf 9887797121271134814212) (lf 12080701492) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1433647) (lf 14832771277) (lf 8855513644349823500462)) (node (node (lf 6715326495144419672198) (lf 14228570166) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101167352037526) (lf 122610110881943) (lf 140203773386943)) (node (lf 4228112411) (lf 4228341791) (lf 140202699579551) (lf 3244331)) (node (lf 6715398561535624495238) (lf 113812943986883) (lf 131407546245291) (lf 3375461))) (node (node (node (lf 927837191354318982) (lf 11274616849) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226795) (lf 14027448523) (lf 141303419314385)) (node (node (lf 7969822190145161576584) (lf 138550948364346) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107875993) (lf 1117012018962432152) (lf 3227907)) (node (lf 2214830105) (lf 140200551866551) (lf 7181459523) (lf 3506487)) (node (lf 128104984289445) (lf 1477224663142154308) (lf 68727060930605) (lf 3375473)))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 1597575) (lf 1597575)) (lf 129204361715875) (lf 58829979639883) (lf 69826572574799)) (node (node (lf 84672462880915) (lf 138548666662936) (lf 84672462880915) (lf 84672462880915)) (lf 3959857203) (lf 941365585509941392) (lf 17249018041)) (node (node (lf 837756402579759250) (lf 131955757547606) (lf 837756402579759250) (lf 837756402579759250)) (lf 103366643761306) (lf 8389369885) (lf 3260687)) (node (lf 3557105701) (lf 5033746499) (lf 1071984270166769830) (lf 3375433))) (node (node (node (lf 581639) (lf 1736837) (lf 581639) (lf 581639)) (lf 7315234853) (lf 1679437) (lf 132507192058031)) (node (node (lf 84022336846697872777953286) (lf 109963242962996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 846777897163456660) (lf 14832803989) (lf 141304224653533)) (node (node (lf 12684894365) (lf 138554169589866) (lf 12684894365) (lf 12684894365)) (lf 68723570810909) (lf 8523604055) (lf 3490077)) (node (lf 88858040197222780681601030) (lf 918844288368394372) (lf 1117024664621220008) (lf 3424599))) (node (node (node (lf 1679517) (lf 1736711) (lf 1679517) (lf 1679517)) (lf 7449485359) (lf 15906611405) (lf 62129856716849)) (node (node (lf 7896026205551422750854) (lf 128655075131446) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3825655861) (lf 118761685827734) (lf 140203706269886)) (node (lf 10805829783) (lf 8523341879) (lf 6376104017) (lf 3178801)) (node (lf 1384489) (lf 127007486189767) (lf 1071986469458493610) (lf 3539301))) (node (node (node (lf 663569) (lf 12215001142) (lf 663569) (lf 663569)) (lf 16040583343) (lf 14966972619) (lf 8892402629997261095088)) (node (node (lf 50029725442067) (lf 128656283091016) (lf 50029725442067) (lf 50029725442067)) (lf 136901614182553) (lf 12765570287955625000986) (lf 3416479)) (node (lf 88521290514576) (lf 140200551833759) (lf 195720318304324) (lf 3522875)) (node (lf 8560081976655523119240) (lf 110514274869385) (lf 132507057873101) (lf 3482023)))) (node (node (node (node (lf 873787397950718084) (lf 3441023) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053937981860438178) (lf 120410416455883) (lf 61030076833839)) (node (node (lf 10182728842672787832836) (lf 109962437656616) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3691405347) (lf 5839151171) (lf 141303956185305)) (node (node (lf 1946378261) (lf 126458467762266) (lf 1946378261) (lf 1946378261)) (lf 8389107771) (lf 139103053766861) (lf 3195157)) (node (lf 99517145063587) (lf 13624729795) (lf 132506789404841) (lf 3195211))) (node (node (node (lf 1630343) (lf 15704563818) (lf 1630343) (lf 1630343)) (lf 15906218155) (lf 7315497029) (lf 131407411994831)) (node (node (lf 118207768879251) (lf 126455917625396) (lf 118207768879251) (lf 118207768879251)) (lf 11437260579666835947558) (lf 52232641470535) (lf 210015244632158)) (node (node (lf 14832607389) (lf 139654083887216) (lf 14832607389) (lf 14832607389)) (lf 139100906021021) (lf 69825364451415) (lf 3326245)) (node (lf 127004935774371) (lf 1630279) (lf 61030076801099) (lf 3490139))) (node (node (node (lf 647199) (lf 15435874311) (lf 647199) (lf 647199)) (lf 4228243495) (lf 5436465223) (lf 1657386792527724592)) (node (node (lf 10330428900450345598984) (lf 139650191573046) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3825655833) (lf 136903762043093) (lf 141304291885304)) (node (lf 12819095707) (lf 34638576148511) (lf 193520355377184) (lf 3391797)) (node (lf 10920724719606218129416) (lf 127008023044291) (lf 7584194667) (lf 3457383))) (node (node (node (lf 1712273) (lf 14630469649) (lf 1712273) (lf 1712273)) (lf 3288703017) (lf 16040845519) (lf 811059)) (node (node (lf 10404224882845128286226) (lf 139651399532616) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1531963) (lf 121510733373595) (lf 3383707)) (node (lf 2617548835) (lf 1144019321196232862) (lf 1892455) (lf 3375425)) (node (lf 1400875) (lf 128107668906181) (lf 1135039063399416012) (lf 3473779))))) (node (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (lf 96218878664867) (lf 8560226109437932765320) (lf 62129856929895)) (node (node (lf 5570207763) (lf 98966247473176) (lf 5570207763) (lf 5570207763)) (lf 132503030849709) (lf 5436448841) (lf 2039989)) (node (node (lf 102814874558611) (lf 16107864176) (lf 102814874558611) (lf 102814874558611)) (lf 11584825526706189451290) (lf 120960977551514) (lf 3244301)) (node (lf 11476967587) (lf 1441185969646010400) (lf 131407277777095) (lf 3522881))) (node (node (node (lf 1122437) (lf 11275378728) (lf 1122437) (lf 1122437)) (lf 3288703019) (lf 120410416439491) (lf 110620845065368920025317422)) (node (node (lf 6641530511650192507012) (lf 128654135607336) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33538661834789) (lf 121510599237829) (lf 208915598770268)) (node (node (lf 6241624093) (lf 128658296356966) (lf 6241624093) (lf 6241624093)) (lf 68723570860061) (lf 1135028616360984732) (lf 3277079)) (node (lf 810742502000967812) (lf 5167947843) (lf 136905372803241) (lf 3178833))) (node (node (node (lf 6198790635083801870468) (lf 17046741118) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906218149) (lf 14832738507) (lf 140203773452463)) (node (node (lf 118208171532435) (lf 139650057355316) (lf 118208171532435) (lf 118208171532435)) (lf 105015642742935) (lf 1540278906820018198) (lf 141304358887647)) (node (lf 4228128799) (lf 1564735) (lf 140202699612367) (lf 3522857)) (node (lf 127005338427555) (lf 56630687948871) (lf 13355938164705535279146) (lf 3473761))) (node (node (node (lf 1433759) (lf 2031751) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 7449731147) (lf 141303419363505)) (node (node (lf 7969714099905612644488) (lf 128655343566906) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107974313) (lf 119311307448473) (lf 3187075)) (node (lf 8191210140627843104918) (lf 96114251522628260181950494) (lf 811043) (lf 3408183)) (node (lf 97318121824393) (lf 8486466157489704943750) (lf 68726792478765) (lf 3539307)))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 1597573) (lf 1597573)) (lf 129204227498147) (lf 1663051) (lf 69826572574823)) (node (node (lf 10134659219) (lf 117657945423896) (lf 10134659219) (lf 10134659219)) (lf 1080961229026328720) (lf 101553901283135817486237712) (lf 138555109834932)) (node (node (lf 120407194820755) (lf 119861129461846) (lf 120407194820755) (lf 120407194820755)) (lf 104466222637226) (lf 8389369947) (lf 3162383)) (node (lf 29139809902627) (lf 5033730115) (lf 130857454854342) (lf 3342661))) (node (node (node (lf 73735) (lf 13422362629) (lf 73735) (lf 73735)) (lf 4094042157) (lf 981897982156300482) (lf 132507192090799)) (node (node (lf 47832447000599) (lf 139649252048936) (lf 47832447000599) (lf 47832447000599)) (lf 11363464594523139899412) (lf 14564368533) (lf 1711436585126035516)) (node (node (lf 12684861595) (lf 139653412798566) (lf 12684861595) (lf 12684861595)) (lf 8389107757) (lf 8523604059) (lf 3195163)) (node (lf 56628540153895) (lf 117111478853827) (lf 1117024664621465768) (lf 3342675))) (node (node (node (lf 1286289) (lf 12214919222) (lf 1286289) (lf 1286289)) (lf 3288719403) (lf 15906513101) (lf 9372026984762365821102)) (node (node (lf 7895918115861830975622) (lf 117659958689846) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 855785096552431766) (lf 122609976533143) (lf 140754603065566)) (node (lf 6375596055) (lf 8523341883) (lf 1004422578034032798) (lf 3260715)) (node (lf 8486285992611741450374) (lf 118210990497987) (lf 131407411765419) (lf 3391845))) (node (node (node (lf 139273) (lf 12080021521) (lf 139273) (lf 139273)) (lf 16040452267) (lf 14027448519) (lf 141303419314353)) (node (node (lf 7969822190145161560200) (lf 139650460008506) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614297257) (lf 1794139) (lf 3260675)) (node (lf 2214830105) (lf 140200551866543) (lf 7181459491) (lf 3359035)) (node (lf 128104447385737) (lf 1477224663142154248) (lf 8389501005) (lf 3408241)))) (node (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (lf 129205167055019) (lf 58829979607107) (lf 69826572574767)) (node (node (lf 1220629) (lf 98967321215016) (lf 1220629) (lf 1220629)) (lf 3557187619) (lf 1080978823360118928) (lf 16712016089)) (node (node (lf 981871590655615122) (lf 16644751446) (lf 981871590655615122) (lf 981871590655615122)) (lf 104466155389082) (lf 121510733455565) (lf 3293455)) (node (lf 3557138469) (lf 6644392003) (lf 130857387475110) (lf 3424585))) (node (node (node (lf 1122439) (lf 14362386518) (lf 1122439) (lf 1122439)) (lf 11879686315) (lf 5167996997) (lf 140203907735759)) (node (node (lf 84023517438318590189256710) (lf 14228553780) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1499191) (lf 14295802005) (lf 1153060608667254972)) (node (node (lf 14832378013) (lf 139653681234026) (lf 14832378013) (lf 14832378013)) (lf 103916399665325) (lf 6376054815) (lf 3195173)) (node (lf 88859811084653856798556166) (lf 954873085387358340) (lf 1925227) (lf 3490135))) (node (node (node (lf 1679533) (lf 1736839) (lf 1679533) (lf 1679533)) (lf 3154468903) (lf 8707854109071898132676) (lf 1657386792662171728)) (node (node (lf 1253401) (lf 131953610063926) (lf 1253401) (lf 1253401)) (lf 31339772813353) (lf 999917878962077846) (lf 141304359002361)) (node (lf 12819112095) (lf 8523341871) (lf 193520355475536) (lf 3244337)) (node (lf 26940786663461) (lf 127008023060679) (lf 129758144315562) (lf 3359079))) (node (node (node (lf 1187977) (lf 1736721) (lf 1187977) (lf 1187977)) (lf 8781505959783715651750) (lf 16040714443) (lf 9445818464107209818288)) (node (node (lf 50031738724379) (lf 131954818023496) (lf 50031738724379) (lf 50031738724379)) (lf 1116994424628740264) (lf 12765561280206010400794) (lf 3449251)) (node (lf 88521290481808) (lf 860289795624386718) (lf 195720318304292) (lf 3277119)) (node (lf 8560118005452542083208) (lf 128107668906183) (lf 132507057873069) (lf 3359091)))) (node (node (node (node (lf 73733) (lf 3473791) (lf 73733) (lf 73733)) (lf 1053944579064430763) (lf 129206509478091) (lf 69826438324303)) (node (node (lf 99516071190675) (lf 14228455464) (lf 99516071190675) (lf 99516071190675)) (lf 3691405331) (lf 5839151123) (lf 141303956185273)) (node (node (lf 6241361947) (lf 128657491050586) (lf 6241361947) (lf 6241361947)) (lf 33539064504365) (lf 139103053766813) (lf 3227925)) (node (lf 99517413499043) (lf 111063963566275) (lf 136904835915977) (lf 3260747))) (node (node (node (lf 1122313) (lf 16107217008) (lf 1122313) (lf 1122313)) (lf 11879686309) (lf 7315628109) (lf 131407411994799)) (node (node (lf 100615985504407) (lf 128654940913716) (lf 100615985504407) (lf 100615985504407)) (lf 11437260579666835947542) (lf 52232641470487) (lf 210015244632126)) (node (node (lf 8117414157133615939732) (lf 16913465468) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 851282596235411612) (lf 69825364451359) (lf 3211559)) (node (lf 100617059377319) (lf 47833655337027) (lf 61030076801067) (lf 3318163))) (node (node (node (lf 9961593105864873607174) (lf 15436144742) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468967) (lf 6376005711) (lf 132507192107241)) (node (node (lf 101715094462613) (lf 109963645616186) (lf 101715094462613) (lf 101715094462613)) (lf 3825639465) (lf 119311441764505) (lf 141304291885296)) (node (lf 14966579355) (lf 69823216705591) (lf 193520221159456) (lf 3424565)) (node (lf 97318121824421) (lf 127008023109831) (lf 68727060930667) (lf 3359083))) (node (node (node (lf 1204243) (lf 15435874321) (lf 1204243) (lf 1204243)) (lf 7583703085) (lf 8781650092566125297862) (lf 679987)) (node (node (lf 10404368998033204142098) (lf 14363033686) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638710399019) (lf 122610245001371) (lf 3211529)) (node (lf 2885984291) (lf 1144019320927797406) (lf 56631493189671) (lf 3408193)) (node (lf 58827831894059) (lf 128106595131529) (lf 1135039063399415980) (lf 3506547))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375485) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082665643) (lf 8560262138234951729288) (lf 69826572574827)) (node (node (lf 1812127763) (lf 100065759117336) (lf 1812127763) (lf 1812127763)) (lf 132503030849705) (lf 62127843418185) (lf 2072789)) (node (node (lf 120407060603027) (lf 2031828) (lf 120407060603027) (lf 120407060603027)) (lf 105016045559963) (lf 122060489179290) (lf 3260685)) (node (lf 11476983971) (lf 1441185969377509408) (lf 131407277777063) (lf 3547567))) (node (node (node (lf 1220741) (lf 12080685108) (lf 1220741) (lf 1220741)) (lf 3020251173) (lf 129206509461699) (lf 132507192090855)) (node (node (lf 7822230220957683957892) (lf 131952670539816) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464596172608782372) (lf 14832836821) (lf 208915598770236)) (node (node (lf 85837127663781805736280084) (lf 131956831289446) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4094074925) (lf 1826911) (lf 3408153)) (node (lf 810742502202318980) (lf 5167980613) (lf 132506789159081) (lf 3211601))) (node (node (node (lf 7379382255801213173892) (lf 11274616839) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906349229) (lf 15906480331) (lf 9372026984762366017742)) (node (node (lf 118209782145171) (lf 102266795671606) (lf 118209782145171) (lf 118209782145171)) (lf 104465954168998) (lf 1540282755446259734) (lf 141304358887615)) (node (lf 6375612447) (lf 4228341815) (lf 140202699612319) (lf 3162411)) (node (lf 127005875298467) (lf 98530627489893313900199942) (lf 13355929156955920744490) (lf 3490145))) (node (node (node (lf 1695903) (lf 16912539772) (lf 1695903) (lf 1695903)) (lf 16040468655) (lf 6375989319) (lf 141303419347177)) (node (node (lf 7969822190145161576596) (lf 131953878499386) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107974297) (lf 136903761928345) (lf 3195139)) (node (lf 1318945) (lf 105015911309487) (lf 7181492323) (lf 3424567)) (node (lf 128105521160359) (lf 1646665) (lf 8389533805) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 1204359) (lf 1204359)) (lf 129205167038635) (lf 50032947060803) (lf 62129856897103)) (node (node (lf 10403094675) (lf 128653061865496) (lf 10403094675) (lf 10403094675)) (lf 1080961229026295952) (lf 132505178595529) (lf 17249018089)) (node (node (lf 120409073901723) (lf 126458199326806) (lf 120409073901723) (lf 120409073901723)) (lf 104466222637210) (lf 6241869853) (lf 3211535)) (node (lf 3557072931) (lf 5570601027) (lf 130857454854310) (lf 3211591))) (node (node (node (lf 188423) (lf 13422862408) (lf 188423) (lf 188423)) (lf 7315267629) (lf 1053955576194228418) (lf 140203907735783)) (node (node (lf 47832446984211) (lf 100067638165556) (lf 47832446984211) (lf 47832446984211)) (lf 11363464596172608667668) (lf 14832804037) (lf 17249050861)) (node (node (lf 14832345243) (lf 131957099724906) (lf 14832345243) (lf 14832345243)) (lf 8389107741) (lf 6376087583) (lf 3244315)) (node (lf 56628540137507) (lf 117111747289283) (lf 1080992019110232232) (lf 3359063))) (node (node (node (lf 1679505) (lf 12483354682) (lf 1679505) (lf 1679505)) (lf 3288719399) (lf 14832738501) (lf 9372026984762097385646)) (node (node (lf 7896026202252887867526) (lf 119858981978166) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 104465886920854) (lf 122060287959238) (lf 140754603065534)) (node (lf 6375858207) (lf 4228309039) (lf 1144036915530023070) (lf 3309867)) (node (lf 8486322024707362447494) (lf 127007083520195) (lf 130857723322570) (lf 3424613))) (node (node (node (lf 270353) (lf 12080783412) (lf 270353) (lf 270353)) (lf 12819226791) (lf 14966989007) (lf 9445818464107210014928)) (node (node (lf 1269787) (lf 14228717640) (lf 1269787) (lf 1269787)) (lf 136901614297241) (lf 51133398278171) (lf 3326211)) (node (lf 270365) (lf 140200551866527) (lf 7315677221) (lf 3391803)) (node (lf 6789194545579406164104) (lf 1477224663142137864) (lf 8389500973) (lf 3441009)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (lf 129205167022243) (lf 12175256455500821782594) (lf 69826438324327)) (node (node (lf 29138736029715) (lf 100066832859176) (lf 29138736029715) (lf 29138736029715)) (lf 3557187603) (lf 1080978823225868432) (lf 16712016057)) (node (node (lf 1286173) (lf 138552827412566) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 139103053766869) (lf 3326223)) (node (lf 88253503491431971867082756) (lf 13356277955) (lf 136905372803303) (lf 3457353))) (node (node (node (lf 1237127) (lf 14630469637) (lf 1237127) (lf 1237127)) (lf 11611234469) (lf 5436448837) (lf 140203907735727)) (node (node (lf 87421443301523) (lf 117659824472116) (lf 87421443301523) (lf 87421443301523)) (lf 31339772698647) (lf 990910679573102740) (lf 2089087)) (node (node (lf 12684861589) (lf 16644964464) (lf 12684861589) (lf 12684861589)) (lf 103916399665309) (lf 8523604047) (lf 3227941)) (node (lf 96218610196643) (lf 954875284410613892) (lf 61030211084363) (lf 3359067))) (node (node (node (lf 918828892453732484) (lf 14362402902) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228243499) (lf 1695823) (lf 1657386792662171696)) (node (node (lf 18143619768341) (lf 16644489270) (lf 18143619768341) (lf 18143619768341)) (lf 31339772813337) (lf 122060220711062) (lf 141304359002353)) (node (lf 14966595743) (lf 8523341855) (lf 193520355475488) (lf 3309873)) (node (lf 10920724719606218145828) (lf 118211393151171) (lf 130857655943338) (lf 3408231))) (node (node (node (lf 1319057) (lf 1736849) (lf 1319057) (lf 1319057)) (lf 1450033) (lf 14966972615) (lf 9445818464106941382832)) (node (node (lf 50031738740763) (lf 16644636744) (lf 50031738740763) (lf 50031738740763)) (lf 1116994424628740248) (lf 122610379350219) (lf 3482023)) (node (lf 88521156264080) (lf 1144019321196298414) (lf 195719646969892) (lf 3309887)) (node (lf 8560118009301034123400) (lf 128107132035269) (lf 139104127639757) (lf 3391859)))) (node (node (node (node (lf 172037) (lf 3506559) (lf 172037) (lf 172037)) (lf 1053944578930204834) (lf 120410282221763) (lf 69826438324271)) (node (node (lf 117108257235091) (lf 117659019165736) (lf 117108257235091) (lf 117108257235091)) (lf 3959840803) (lf 6107586627) (lf 141303956054201)) (node (node (lf 4093911069) (lf 16644784218) (lf 4093911069) (lf 4093911069)) (lf 33539064504349) (lf 1135028616763703500) (lf 3277077)) (node (lf 6641602578041397330052) (lf 1613893) (lf 136904835915945) (lf 3293515))) (node (node (node (lf 40134926082057) (lf 2031621) (lf 40134926082057) (lf 40134926082057)) (lf 12685025453) (lf 100344827939109294114947140) (lf 140203773485263)) (node (node (lf 118208171548823) (lf 131953475846196) (lf 118208171548823) (lf 118208171548823)) (lf 11437233557518980268054) (lf 47834326425623) (lf 210015244501054)) (node (node (lf 1302559) (lf 17047683198) (lf 1302559) (lf 1302559)) (lf 1135011022429913260) (lf 122610245099727) (lf 3227943)) (node (lf 127005338443943) (lf 56630151028807) (lf 61030076604459) (lf 3375457))) (node (node (node (lf 1302663) (lf 15704580202) (lf 1302663) (lf 1302663)) (lf 7449600047) (lf 7449747535) (lf 141303419363565)) (node (node (lf 101715631349911) (lf 14228602938) (lf 101715631349911) (lf 101715631349911)) (lf 3825639449) (lf 136903762043081) (lf 141304291852528)) (node (lf 12819095703) (lf 69823216705583) (lf 843875) (lf 3473717)) (node (lf 101716168335525) (lf 7896134315035445444742) (lf 62129722712109) (lf 3391851))) (node (node (node (lf 1543675923) (lf 2031633) (lf 1543675923) (lf 1543675923)) (lf 7583703081) (lf 1712209) (lf 203416228479026)) (node (node (lf 87421711769747) (lf 14631469146) (lf 87421711769747) (lf 87421711769747)) (lf 34638576050203) (lf 122060556427466) (lf 3227913)) (node (lf 6644080675) (lf 4228358193) (lf 1612349146651181126) (lf 3440961)) (node (lf 58827831861283) (lf 119311039013001) (lf 1135037413930401964) (lf 3252619))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x173a4a1c0c109a5 0x1bd440649458732 0x1724a4c6a5128f 0x2014387494b8e1e) (w 0x2536003805d0dce 0xe724a7c1af0362 0xf2e1e58951884a 0x1a9a4a9c3d5099d)) (q (w 0x255e2f389558656 0x13fa4acc35d0d79 0x2576214895b8a8a 0x17de2fc85f700ad) (w 0x1d8a2fcc7d50afd 0x200c380495f902e 0x1c4b0c04b0dc6 0x259621585d492c7))) (q (q (w 0x1602371c6e3000d 0x1ba438149678c0a 0x25a638787038096 0x175c123844700ad) (w 0x146c02b496b8ba2 0x1c0ca896092db 0x17e637d85f892c3 0x1f424b7c0ad0579)) (q (w 0x44428046f78dee 0xdbc2a586d28fa3 0x25ce3f987da92e3 0x2bc4a747698ed2) (w 0x1b5c36649758162 0x25e6103831092ef 0x1b324bdc4470a09 0x9cc035497d8db2)))) (q (q (q (w 0x1f7640b87dc92ff 0x25542e08981900e 0x17024c1c5610bc2 0x175a4c2c5610bc2) (w 0x167c2c849878c4e 0x176c2e149898376 0x85c2eb498b8ac2 0x191423c806a931b)) (q (w 0x25fe23c897e931f 0x26463cc88030f11 0xaf2126c24d0401 0x1d9c154838501ae) (w 0x1bec37a87590ef6 0x35e14888151036 0x1ba43738563000d 0x264e2af85748dd3))) (q (q (w 0xa9a4cac8170fa9 0x1d324cbc2930642 0x1364269474d8fce 0x266e400881a9333) (w 0x26624cec7cd0aed 0x7c155499f87aa 0x1bec3b642ab8042 0x1cfa4d0c3010edb)) (q (w 0x157c2bb473f8ffe 0x269628686a89347 0x20524d3c54109ad 0x1bdc3af49a9902e) (w 0x2676379899c9357 0x1d824d6c2e50595 0x10ac28347618df2 0x1bec40a86bc935f))))) (q (q (q (q (w 0x26ce29384d09363 0x1d624dac52d0d7d 0x1d040ec49b792be 0x1aa20ecc7630df6) (w 0x1d0628686f31012 0x1b3a4dcc80b1011 0x10a428349bb8c5e 0xc6c35449bd8a7e)) (q (w 0x1bec40a86be937f 0x179c4c949c18eb2 0x1cb6402872c9387 0x1c3e02e80fd0e1e) (w 0x271635f84690d79 0x1dea395c8030e55 0x1af23b1c763102e 0x202c3e6477b9336))) (q (q (w 0x1d6e405875a8f9b 0x1aa22fc45f0d75 0x26a43df499b84de 0x26b60e089ac938f) (w 0x1b324e4c3d50b19 0x27362a489cb8c86 0xc3a4e7c5330d7d 0x7042c749d186d6)) (q (w 0x157c306858093a7 0x275e2af858293ab 0x18344ecc55f0afd 0x27764a3875c93b7) (w 0x277e01180211345 0x205437d87cb0aed 0x277435449e18d7a 0x27964d487ca93c7)))) (q (q (q (w 0x1aea3a1c8010e85 0x1be43a249e78c42 0x27a608883148e8b 0x20c24f5c5e70d49) (w 0x205c3c949ed8d06 0xc8418149ef8faa 0x174378871693e3 0x117e22e845e8de3)) (q (w 0x1a9a38bc9ed107d 0x27ce18d89ed8bce 0x159c4fac3c10afd 0x27e64ca87ca93ef) (w 0x1eca4fdc8170f5d 0xd4c35f47b39002 0x1a924ffc53313fb 0x18a44be4a01901a))) (q (q (w 0x28164d488069407 0x20543614a078d4a 0x1b0e3e5860d0df6 0x1632504c3530d79) (w 0x1fcc3cb4a0b8c62 0x28360dc82ca8f2f 0x1aea507c1c10595 0x16642c74a118c06)) (q (w 0x285626e84d29427 0x25b250bc3d30b19 0x113c1db496d8a3a 0x282e1ee8a0a9433) (w 0x18cc50dc1c50b1d 0x287e0e081f6943b 0x201c37d881512b1 0x14419f4a218d52)))))) (q (q (q (q (q (w 0x110c1db433f8682 0x200c3cc43418732 0x288e4d585748f33 0x189438a87bd0fd1) (w 0x25243e7462580ba 0xcac35447e98ae6 0x28962f086a49293 0x1b8a513c3c10981)) (q (w 0x20244aa46e38dca 0x1a0c44046e58de6 0x1c06380804a9453 0xaa2515c3190709) (w 0xa4415e4a2d8132 0x19542fc87ea945f 0x1722fcc3c10916 0x5b406c496992d2))) (q (q (w 0x201437340d98132 0x28c6003873d0dcf 0x1584519c5db0ae5 0xaec3bd8766946b) (w 0x28e62f086a6946f 0xaf251dc1ad0b05 0x28fe0568a3d868e 0x15ca520c49b0dc5)) (q (w 0x185c2c04a43874e 0x291e245865a948b 0x1f3a524c48b0ca9 0x1aae3558947928e) (w 0x28e20eac1d50cad 0x14cc35d4a4b928e 0x15fa527c607149b 0x10bc2824a518c2e)))) (q (q (q (w 0x1be637c878494a7 0xe123c2c821070a 0xd344da4a5582e2 0x295e2178506936b) (w 0x15d252cc42f09fd 0x71c2c84a5b8ac2 0x297e0e3859494bb 0x1aea530c2ed0595)) (q (w 0x180c2bf4a638c0e 0x122c294855494cb 0x29a613f865694cf 0x155a535c0ad0985) (w 0x1efc2ab4a6d82e2 0x5c426187af0df6 0x64c15747af815a 0x29be18b86a88f7f))) (q (q (w 0x134538c6810a49 0x1fda026c881009e 0x19fa027c7b11016 0x1daa37dc6fb0fea) (w 0xc0a3fac7b50f92 0x6bc2c04a738632 0x3040754a758abe 0x29e640087d894ef)) (q (w 0x20043b34a7b9036 0x27f415d881b0ecf 0x122c2aa4a7d86a6 0x2a062ec857294ff) (w 0x1bd4541c81b0d75 0x183435d46f58fb2 0x2a1e0c98992950b 0x299250ac0c11429))))) (q (q (q (q (w 0xa441534a658776 0x18142b3857e9513 0x2a360c982a69517 0x1aa4547c9b90f81) (w 0x1b6c33a4a918aae 0x2a5650286ba9527 0x1faa54bca050d51 0x205640a8a99902e)) (q (w 0x1d841534a9b8caa 0x2a7635481931026 0x2a5a54fc995100d 0x20243524aa18656) (w 0x20244a44aa38de6 0x29bc18746f38de6 0x29be19086a89013 0xa9a552c5e70d59))) (q (q (w 0x2ac26349e393c6 0x28a40264aa78776 0x28a64c085c2809b 0x295a554c6290da5) (w 0x1a92555c0170222 0x1f243e34aad8bba 0x2abe4e385568f8f 0x2ac624581710ab9)) (q (w 0x1f6e3f987db0afd 0x296a388c71100b9 0xf044ec4ab38bb6 0x2ade1a686bc956b) (w 0xfae1e0848b07d5 0x13023f8c7f30fe1 0x180c2e74ab98776 0x276e37a89da9577)))) (q (q (q (w 0x1b323c0c7f10f01 0x1b3255ec6d70c5e 0x24452b4abf8c72 0x1d9c15e4ac1802e) (w 0x47c2ab4ac3901a 0x2b1626c8952823f 0x2b0a3cac8010f29 0x2b0e148894905a6)) (q (w 0x1ca23edc7db1039 0x207c35d47299002 0x1f3a563c7b50f92 0x2a8c3f647cf9002) (w 0x9fc32d4aa38caa 0x2b2636a86cc8cb7 0xa9a565c36b059d 0xd143694acd8526))) (q (q (w 0x1c4c3f38724959f 0x1b32568c05d0166 0x1b843664ad38d62 0x19fc02784c095ab) (w 0x15fc4fc8572809f 0x2b5e1cc842e93f3 0x1c3256cc9ab054d 0x1584492470d9006)) (q (w 0x57c26b4adb8abe 0x2b7e432806a95bb 0x2b660c98ad9150d 0x2b861b9854b0da1) (w 0x231a571c2d315b1 0x19da572c2930522 0x1b3a573c2870c6e 0x2bae31b8ae986da))))))) (q (q (q (q (q (q (w 0x19fa4cdc0391335 0xd1c15d47f78fee 0x2bbe16c829915db 0x2392578c44d0925) (w 0x177432a4af38636 0xcf257ac48b0c0a 0x19ca19ec05300aa 0x2bde1ef846d08f2)) (q (w 0x25623bdc77b0fb1 0x47c35447d99536 0x47e40687c30a26 0xdde1bc806506ed) (w 0xc0a1bcc1c7059d 0xb1a57cc29906ba 0x1542fe4afb8382 0x4b44b545fb8bf6))) (q (q (w 0x1fb22fec315061a 0x2bf6353896b9372 0x157c2c04aff8cae 0x2c0e24c88fe9603) (w 0x19543eaca990fa9 0x2c162f38afe9533 0x2c1e13b81a903dd 0xc32584c5410da5)) (q (w 0x185c35d4b0b842e 0x16a426f86a0961b 0x2c4630186d2961f 0x1a9a589c6390da5) (w 0x6a40f84b15940a 0x1a9258bc2bf0316 0x139c0754b198a1a 0x61c1864b1b8086)))) (q (q (q (w 0x2c7e02180e2963b 0x29a590c1850349 0x1a82591c08f0256 0x240a592c5a909ce) (w 0x20143c54b278bb6 0x2ca618b830c8f17 0x1a595c50d1559 0x2bf432a46e78dce)) (q (w 0x2cb64dc87b095fb 0xb5c15f87f5098d 0x2932597c291015a 0x23fa54dc48b1536) (w 0x17743534b318a1a 0x2cd624c84c09667 0x1ef43844b378a76 0xccc15447098096))) (q (q (w 0x14e435f4b398132 0x97c12e82ba9677 0x144c19986a8967b 0x2d0611d821a967f) (w 0x15a386c70d00b9 0xc3a5a1c5f30bea 0x81c13a4b4582ba 0x1f7e40587de968f)) (q (w 0x1d725a4c53b11fd 0x2d2e153875d9002 0x1f8a5a6c04301d9 0xb5c4b747e38fe6) (w 0x2d3e214847c92df 0x2d46214863b0b9d 0x1af25a9c3e90ca9 0xf742ca4815902a))))) (q (q (q (q (w 0x2d5e21484fe96ab 0x14945acc0550685 0xb7c1c24b5b8276 0x8d41464b5d82e2) (w 0xd06015834096bf 0x2c8a56bc44315ad 0xa40cf4b23804e 0x68e01481a2833f)) (q (w 0x6920d0c0290341 0xac1dc41a58052 0xece01583b28773 0x7321dbc02b076d) (w 0xe40e841cd8072 0x5ce03b817283a3 0xa320d3c029034d 0x9c054428d80f2))) (q (q (w 0x34e01b80d28153 0x73a0e5c0390395 0xdc06741cf8072 0x34601b80d0819f) (w 0x32a066c0370199 0xec4bf40cb806e 0x896112824c92ff 0x5da023c035008d)) (q (w 0xd4022417780ee 0x1de03b8174808b 0xa2a0bac079051d 0x9c053424d80f2) (w 0x9e01380a4814f 0x124a052c07b0929 0x1ec24b428b80f6 0x12601a8048851f)))) (q (q (q (w 0xf821dac02b0769 0xec1f143e18076 0xf7e01d83de87c7 0x28621f2c03b07c9) (w 0x1ec578402b8056 0x1e603c8b5e80f7 0x1232249c2371641 0x74020448d80e6)) (q (w 0xea601183a88083 0xf1a1e4c0330791 0xc40d943c78066 0x6d601881b48367) (w 0x65a059c02f0165 0x7c04d41978042 0xa0603882808137 0x263a05ac02f0169))) (q (q (w 0xbcc58d44958076 0x263e1798b24892f 0x36250cc60513ed 0xec57b40d985be) (w 0xc6018894e95e3 0x27e2017c02f12e9 0xb5c06b494f8abe 0x1bae375800681af)) (q (w 0x1a376c6ed000d 0x1c1c02540078dde 0x1c16382804a8ddf 0x172025c70b0095) (w 0x1c5402e47078e26 0x49e399812680bb 0x128a21fc7a3087d 0x1eb4251470b8f52)))))) (q (q (q (q (q (w 0x128e3d584a28e27 0x19fa38ac7fb0cfd 0x1ff433f47338ff2 0x10fe3f9843e8cff) (w 0x1eea3d1c7c90f69 0x1f2409347a98f92 0x1dce3c38772824f 0x1dba3c3c8170f6d)) (q (w 0x202c3dc476f9016 0x1eb640587f68f57 0x1d1a399c8010e65 0x201438d47479006) (w 0x1cd640287348e37 0x1e6a3a4c8050e91 0x1ffc37f479b900a 0x1c763ff871c8dff))) (q (q (w 0x1cda391c7ff0e45 0x1ffc37547378ffe 0x1c2e3ff870a8dd7 0x1bb23cec7e70f39) (w 0x1f9c37746ed8fce 0x1c1e3f387068ddf 0x1723cfc7bd0f3d 0x1de439d405d8f7a)) (q (w 0x1d463bc87508e77 0x12a003c779000d 0xdc00d404b8ef2 0x18e031801a806f) (w 0x6a01ac0350035 0xec00d40398072 0x17e02f801a8077 0x6a030c0610035)))) (q (q (q (w 0x212400d4779909e 0x1ede42e801a8f6b 0x6a3dcc84b0035 0x217c00d47bb90a2) (w 0x1f26434801a8f7b 0x6a3f3c8650035 0x213400d47f390ce 0x1fe642a801a8fef)) (q (w 0x6a3fdc8570035 0x3c035401b90c2 0x46008806a801f 0x102009c01300d5) (w 0x11a016c06d005a 0x940224041804a 0x11e0128048808b 0x124a024c26100f1))) (q (q (w 0x9401a40298052 0xd64158778804b 0x1eda035c8250f69 0x209c3dc406d9072) (w 0x124e41787ba80f3 0x1f223bcc83b0f79 0x21043f347b5908a 0x1ee642187f28f6f)) (q (w 0x1fe23ddc8290fed 0x20d43fd47bd9066 0x6e41e801a8f93 0x6b415d87630705) (w 0x1f9e14c834705b2 0xe220cfc237033d 0x175a11bc17105c6 0xe723f9c5cf0476))))) (q (q (q (q (w 0xb641c147f78856 0xb7454647f9868e 0x1fcc02b47fb8526 0x265a3fec4f70a32) (w 0x6140cf47ff8326 0x173c3f98600833f 0x12fe25f82be9003 0x200e01d80390b29)) (q (w 0x1a9a402c0530225 0x179c3ff880b93ba 0xfd42d948178642 0xb22412c58f0b2a) (w 0x14543fe4827818e 0xb64443404d809a 0xb6c44147fd85c6 0x11a3fec7fd112e))) (q (q (w 0x584069404780ea 0x20a61d8840280eb 0x173a415c1610199 0x1542417c6610cce) (w 0x1542419c06300be 0x11ec327883580ca 0x20ee1ae86be9073 0x20f62f385e1125d)) (q (w 0x1de4420c5610ae5 0x21164fe88c69087 0x15ca424c31b1471 0x213656d884b8bc2) (w 0x44a427c8411269 0x18142e0485182ba 0x215e2f0893490ab 0xd3435f484f909e)))) (q (q (q (w 0x2472422c84510bb 0x159c522485f8a1a 0x219623b83e490c3 0x342433c1710ab1) (w 0xdc269486982c2 0x16642c649758076 0x175c3f9821893f3 0x173a522c06908e6)) (q (w 0x2d0c2e84a8d9686 0x7142ca4af7842e 0x9b413881889637 0x2c9605684c69643) (w 0x2d7e47283470605 0x2d86244848312d1 0xe0a5b1c2170bf9 0x10225b2c3470636))) (q (q (w 0x4a5b3c46f08ee 0x247a5b4c5490a96 0x8242e94b6b8a1a 0x2dbe14c82ba96db) (w 0x248e48c85291245 0x248c29685331219 0x1fee18c87fa9247 0x1fea5b8c4990985)) (q (w 0x23f24e0c34d1382 0x24025b9c8ff0a52 0x1c3c84b758abe 0xf2601984610792) (w 0x1c425bbc81910b9 0x1a0448b47238e46 0x1f9e13f87e696f3 0x1c7a5bdc34711b5)))))))) (q (q (q (q (q (q (q (w 0x25a25bec09b0dda 0x1cba5bfc36106be 0x50407e809b0e3a 0x2d741c281190102) (w 0xe0a08cc2a90606 0x25a25c0c27f05ba 0x1be44104b838902 0x2e1e3cc8700970b)) (q (w 0x2e26497848b11e5 0x128424f80f71299 0x8de13f823681ef 0x64618e8191054d) (w 0x153a18ec0c10591 0x267c4e4847b02c2 0x12142aa4b8b958a 0x2e3e06084d0971b))) (q (q (w 0x18145344b9189ba 0x122c30386549727 0x2e5e25086ea972b 0x6424dbc9b70ff5) (w 0x189c2c641918526 0x2e6e2398ad69733 0x462387c2590e1d 0x1d74149834d0632)) (q (w 0x1be440c876f1036 0x1a0c48441199042 0x15e25cfc681173b 0x122432a4ba18326) (w 0x1a1c48345e98bd2 0xfbe01f83ee9747 0xc0a5d2c7491295 0xe25d3c2a90236)))) (q (q (q (w 0x24f25d4c013001e 0xe125d5cb9f1746 0x17425d6c31902d2 0x1c8c05a4baf841a) (w 0x24c2391c2bd167a 0x181c4984b3d8ac2 0x1afc05589b29763 0x26ce3b28819057a)) (q (w 0x2a125d9c1870431 0x15943744a858a66 0x2ed62cc89c88dd3 0x20345dbc75d0ffd) (w 0x25cc38a4bb994de 0x2ef62718b8e9777 0x64411489a10eb1 0xc045db87709343))) (q (q (w 0x2efe149832104b2 0x3f25dbcbb71035 0xaa437780810e62 0x130a5e0c2930322) (w 0x23f25e1c49d010e 0x2f16465888b177a 0x149c2998b911229 0x2f26240855a978f)) (q (w 0x2e325e5c6171251 0x1f1c2ab4b8d8a22 0x46435f4bcd9022 0xad42768bc50a4e) (w 0x268614989a08233 0x1d743b78bc10605 0x2efc35e881b1032 0x14444d087031296))))) (q (q (q (q (w 0xa4c1908a6f0d4e 0x1c3a5dfc5370a72 0xc0c18086bd012e 0x1d743b689a90552) (w 0xc845df880d100e 0x1c3e29b85390526 0x1c3c59f89dd1671 0x2edc4e786bf0232)) (q (w 0x21d441884ed0526 0x138c4d9411990a6 0x1c3c47e89b91116 0x13b41498533177e) (w 0x2ede42988751062 0xc0c0a485111781 0x26e43b782bd14de 0x206c40c875d0ece))) (q (q (w 0xa4c1908bb70d7e 0x2ede43a883109da 0x201c3ae876d174d 0x2edc5d3cb3f101a) (w 0xa4c19081191196 0x2efa08cc90705ba 0xfc2464bb790c6 0x2eda5e7c55b01b6)) (q (w 0x17745e74bb7907e 0x5240a0809b0406 0x1c743a7805900b6 0x6340408bc10f4e) (w 0xc0438187050e12 0xaac56682a90606 0x1ca43ae876f0f8e 0x1afc40d8819103e)))) (q (q (q (w 0x14444d0887f176e 0xa4c1908a6f0d4e 0x21fc387405b89da 0x16f4399870b0002) (w 0x1c743a6809b0406 0x14e407e872f0e62 0x1afc0c6808104b2 0xc0c18089cf0d7a)) (q (w 0xaac56681910552 0x201c3ae876d1352 0xa4c190805b101a 0xc845d3400189da) (w 0x1a0c000405b8526 0x2242000c11900b6 0x1eda08cc8d7178e 0xb7400042598022))) (q (q (w 0xaae34188a88003 0x2272385c01100d5 0xd3400082ab8556 0x14c44a540019756) (w 0x1a0c485470f829e 0x242c341893e8e5f 0x1afa000c0010e9b 0x14b453787a7940a)) (q (w 0x2efc35f481f8a1a 0x1d643b089a91026 0x20dc42c887b0ffe 0x2eac1a6805b103e) (w 0xd3440f405b8002 0x2eac02d87599142 0x2eac3ac82dd0002 0x1e2000c74d0002)))))) (q (q (q (q (q (w 0x21bc00780130022 0x1d6618d8a5480b7 0x1a9a40fc4410515 0x21ee191886f8bde) (w 0x23024d0c0a10279 0x1a0c45a4a558002 0x60008a55174f 0xd7e1b0835f1295)) (q (w 0xc8c35382290601 0x29560fd85d08453 0xc7e149831f1459 0x1df2516c43d0e05) (w 0x1a1c49e4bb78ede 0x4ac0478026977f 0x2f1e0e182c69783 0x14125e7c1c90b29))) (q (q (w 0x3d42794bd182ba 0x2f5618c8b5c97a7 0x208437c8bd7869a 0x2f4e2878bd297b3) (w 0xeca5e8cbd109fd 0x14125edc39707e2 0x157c3994bdd90a2 0x2f8655c859097bf)) (q (w 0x254a5c0c3191701 0x1acc27f4be389be 0x1e3c1e346b38b9e 0x2f9e2ce89c897cb) (w 0x27b25f4c13102e5 0x1cc5b049ed8642 0x2fae2868a6e96c3 0x2fb65378a8f0aa9)))) (q (q (q (w 0x13025f7c9b91365 0x1f6c4f34bf18936 0xaa21dfc621077e 0x277453747db93ba) (w 0x2fd64dc876497e7 0xaa25fbc09501d1 0xef45f84bf98eba 0x15ae2b586ea877b)) (q (w 0x10ee244843b0ca9 0x1c125f8c1710135 0x2f3453746ff8dfe 0x2ff6547855897f7) (w 0x2ffe1cc84430765 0x264a600ca8f0d49 0x7564ea85e703aa 0xc8e19185eb0d4d))) (q (q (w 0xc9628983250d51 0x17ae2bf86790981 0x181c35e4c038782 0x1cc0388658980b) (w 0x196637b871480e3 0x28d4603c9e514c5 0x298c30689249813 0x64c5594c0b8d76)) (q (w 0xe6c23883de9567 0x1d7c37b8ab2981b 0x303e3b988128ebf 0x3046403878709e1) (w 0x201a609c2dd102d 0x89c10149b19362 0xb7c04d422782fa 0x305e313858e982b))))) (q (q (q (q (w 0x30660088013006d 0x101a4b3c56712cd 0xe8c4b14c1b8086 0x15d42bb85ed0bde) (w 0x26404b867b052a 0x1d743e782af054e 0xaa260ec32b05be 0x252a60fc097052e)) (q (w 0x32a610c467029e 0x1f5432b4c2382b2 0x179c12d825113aa 0x8b438147d58c1a) (w 0x1a9c3ea8c21024a 0x26a440786bd0d4a 0xfa42b987cb0dee 0x179c32a8657090e))) (q (q (w 0xfa6019860d0abe 0x1f54243c7031841 0x1af411883a7024a 0x15cc4ef86a50d4e) (w 0x1f3c4dc89a91326 0x179c3f787ed0fd6 0x3086019860d0abe 0x203c35e837f0d4d)) (q (w 0x277c3e586f71352 0x179c610865707d2 0x136c26743e98c1a 0xfa443c887510fe) (w 0xfa61e083bb0a4e 0x1f3c3f88b530ae5 0xfa435d881b103a 0xfa6306855f0bce)))) (q (q (q (w 0x1c2439c8955032d 0x8c40bd8439024a 0x75435286a700e2 0x264c2b989df13aa) (w 0x1f3c53c89b90fe2 0x179c40d8819103a 0xf1a0eac60d0abe 0x136e233838b0a66)) (q (w 0x1bdc40785530d49 0x1bc43c884db0ae6 0x157c2f380710caa 0xcc35e87d5029e) (w 0x75435d846707d2 0xcc24340718c1a 0x136e17482c6890f 0xae4152887110da))) (q (q (w 0xea215cc73310fe 0xae22a9c4390f16 0x154c3c783c70976 0x10e40928231090e) (w 0x1a94353838b0352 0x264c2b989df13aa 0x1fb43e78a791372 0xfa423380710fde)) (q (w 0xd1435d855f0bce 0x18340ea86bd0faa 0x1a9c1bf865680e3 0x1f5c53c89b90fde) (w 0x75435e80710afe 0x1c62f3855f0c1a 0x25820eac33110dd 0x111402b42b9831e))))))) (q (q (q (q (q (q (w 0xf1e28085070276 0xea21f4c6590ae5 0xdac18644bb886a 0x196633d82a68aa7) (w 0x1ce63e7875d0aea 0x29a43c5c7cd0fd9 0x158430385730f1f 0xb740c987388f23)) (q (w 0x60410047d58656 0xc6c3f3425584aa 0xa441958ad88fcf 0xc3c11c83148fdf) (w 0xc5411c834290db 0x21c624c873290df 0x21e640687cf0ae5 0x14124b0c39707c9))) (q (q (w 0xf144a649d58212 0x1442ff49df8786 0x65452d45ff80a6 0x2d4e0ab817294b7) (w 0x1412610c15b06e9 0x1bec4034c2588e6 0x30a62f3801a984f 0x29b2600cc0114fd)) (q (w 0x1ab2615c8110f8e 0x30b6195855d151e 0x18e43674c2f82e2 0x1fe613f87f89863) (w 0xaa2619c80d0d4d 0x1594371480b9016 0x189c5da4c358ac6 0x30de10a85d0976b)))) (q (q (q (w 0x2cea61cc31b0d4d 0xd2c5d6436186c2 0x2eb626e80ca9677 0x119461dc38d082d) (w 0x1dac3d18a6a987b 0x3bc187476b8a76 0x14b435f84f3068a 0xaf40a686be8f47)) (q (w 0x11c42ca414d86c6 0x30fe30e870c86c7 0x1ef2620c1cb0b29 0x14c45e44c438d06) (w 0x1d7440689488a63 0x246214bc98552 0x243db800d0016 0x28aa004c00d0016))) (q (q (w 0xaf2005c2d3068e 0xa4416983510162 0x2c610d8312801b 0x29f2515c32b0705) (w 0xdb418a4a7d8a76 0x9cc1be4c45842a 0x312613485d0988f 0x15fa379c6f30ef9)) (q (w 0x1bfc0164c4b88ce 0x313610a83148dff 0x1342627c59b0b1d 0x1b82628c0e516a6) (w 0x1a0c3db4c538c52 0x1a1c3704c558f7a 0x31660df859298af 0x316e12d824f0705))))) (q (q (q (q (w 0xb3a39ec73d0365 0x26e43be4c5d839a 0x9fc1958afe98bf 0x318613781cc95ff) (w 0x1b42631c36b0da5 0xa32632c6d30cc2 0xb1426b4c6784ca 0x5140a386be98d3)) (q (w 0x18fc2a286d2828f 0x13fc23d85ce98d7 0x10a431585ce98db 0x126429484c298df) (w 0x31ce1ab896898e3 0x121a63ac36b0d9d 0x14ec261448786aa 0x31de30b86bc8987))) (q (q (w 0x3122261c4990985 0x44c2804c4984e2 0x312662481cc98f3 0xb3a63dc0710035) (w 0xa4c56c4c7d8192 0xf8426b4c7f8632 0x320e2a184d09903 0xf0424c85290981)) (q (w 0x321e2cd89d2990b 0x1b3a644c1590199 0x18f461b4c8b8dae 0x265e5f98996986f) (w 0xa4c3dd8acb0069 0x2401c80370522 0x1ab619586ac97e7 0x922646c6390b29)))) (q (q (q (w 0x110c2164c8f8442 0x324e27280e49923 0x1fba64ac447085d 0x4bc18847ef85aa) (w 0x242fb4c978276 0x15e00480568bef 0x2d0a4b6c00912d9 0x242fe4b438012)) (q (w 0x200e00488028bfb 0x25d201dc0090075 0x2401c49758012 0x18e00480628073) (w 0x17a01bc009006d 0x24026405f8012 0x2a360048a8c809b 0x182419c0091065))) (q (q (w 0x245b140618012 0x2bde0048af696c7 0x30625d4c0091751 0x241e34c198012) (w 0xf1e13e89688013 0x9a64cc6051179 0xb4c15d4c9b826e 0x1cc264fc291193b)) (q (w 0x14023cec4190f3a 0x15bc32c4c25984a 0x328e1e7803a9943 0x329601180210af1) (w 0x2bb64758aed11b1 0x27140a382531295 0x4c3dd41478d7a 0x94e4398011001e)))))) (q (q (q (q (q (w 0x163a439c5ed1485 0x329e2cd8a43837e 0x1f3c3ae86590aed 0x2e5e24f8b968cb3) (w 0x32a62a1810d0a01 0x17ae4ca89fb0bd5 0xcde19a833700ad 0xb22655c2170ba9)) (q (w 0x12fa630c2cb18c2 0x176c2e044bf8cfa 0x64c51187fa995b 0xf941cd85ce9447) (w 0x10244b0840a995f 0x3ac04680d29963 0x203c4aa4cb381da 0x26e45564cb58dee))) (q (q (w 0x32e60888504996f 0x255a65dcc5f0709 0x1bd265ec6f7101e 0x29e42bf4cbf8a66) (w 0x330e2f387e89983 0x15d2662c5ed0d49 0x4441894cc78bc2 0xb3c0f382c89993)) (q (w 0x332e21584fe83cf 0x117622e84690ca9 0x2032666c32d0705 0xc52667c9550faa) (w 0x9e41e34cd1830e 0x334e14882a8878f 0x335640c89b912ad 0x134243bc68310ed)))) (q (q (q (w 0x21dc4404cd789ba 0x22061cd83e090ef 0x281c66cc52d13f9 0x20545344a078a1a) (w 0x1dec2c048158c0e 0x1dee1a9855f035a 0x1afa66dc1a70311 0x337e29c8cdd86ae)) (q (w 0x291a116c22d0501 0x1fc40ed83ef0ae2 0x1f0c3e287430f2a 0x5c413f848b0ab6) (w 0x25ba0edc03f05c6 0x76415f43ef8522 0x1af412d8b0083b3 0x18bc50942bf8c46))) (q (q (w 0x1d0e51881b28ae3 0x1f0e2b2817b0ae9 0xe141c482510501 0x25be27e830e84a3) (w 0x1742509c5e70fdd 0x26ac5664a31842e 0x26ae16a81931742 0x327a25fc4bf14d5)) (q (w 0xc843534a6b86a6 0x338e29b89e699c3 0x44a672c3211015 0xb9c1654ce7802e) (w 0xdac1634ce98182 0x14b4286855499d7 0x2a261698a8899db 0x445d44cef8656))))) (q (q (q (q (w 0x266e43b899a9753 0x24a2678c09f0125 0x235a679c8a90382 0x200a67ac8d90d02) (w 0x21dc00780130022 0x32260488c8899ef 0x241250bca1719ed 0x1a0c44e88df1826)) (q (w 0x3c009806c99f3 0x308a67dc8770022 0x11c44404c238122 0x2ece1348bb29103) (w 0x329a25dc38d0975 0x159c5284ca78c66 0x291623d8a4494a3 0x31fa1c9c3930791))) (q (q (w 0x158465643c985ba 0x32b635b800098ff 0x1482019c03313bd 0x192228fc51f00a6) (w 0x296a290c64700d2 0x16d442645e38bc6 0x19261518cac8c8f 0x2ea23c8c5db0f21)) (q (w 0x324465484d90ee 0x13424efc8fd09a2 0x9c44264a5b8192 0x32b602181f69753) (w 0x25d460c86990595 0x266c0088013001e 0x33f643b837306e2 0x7da67fc15f12fd)))) (q (q (q (w 0x173c41e4d0184ca 0x11241db4d038bb2 0x1ee2682c4070812 0x21dc0088013001e) (w 0x34261e884ce9a0f 0x1b3a685c2730c95 0x18fc3664d0d8c82 0xdc46864d0f8a92)) (q (w 0xc540c381cc9a1b 0x4dc1a14d1185da 0x17f268ac20f1a27 0x3a268bc877042a) (w 0x5cc03b81310086 0x346e0de82c69a33 0x14925ddcbbb1515 0x141c27f812f089e))) (q (q (w 0x11040524d1d8682 0x112c2924d1f88d6 0x347c28384ff025e 0x348e108830c9a43) (w 0x2422692c02506da 0x2aec4794d278d02 0x203453c8a8b0afe 0x7c255dc8b30d5a)) (q (w 0x291c0c581a904ee 0x1fc44e18583113a 0x203c3e78a790faa 0x2aec45a86ad101a) (w 0x241448085e70abe 0xeec5cf86830d0a 0x306255dc6930d1e 0x102c1e883cd1a4a))))))))) (q (q (q (q (q (q (q (q (w 0x149408984531576 0x244097850916b6 0x348428384ff02b2 0x1a0c34086851a3a) (w 0x2aee43b84d10d1e 0x25d40658cfd178d 0x22ea692c8771832 0x15ca64cc8bf1932)) (q (w 0x173c4814d298abe 0x157c2bf8a8b0c06 0x29e41dd8901120a 0x1a0c59886a5101a) (w 0x175a545cb9f1576 0x34ae32086d304d6 0x34b643b800f1831 0x277c561834711bd))) (q (q (w 0x276445d4d2f9662 0x180c2e583151a5e 0x12e40af81590da6 0x172e53c84d10156) (w 0x160c0d481f11139 0x22d44808a870abe 0x11e42eb80290092 0x17ec69585cb1a5a)) (q (w 0x20343e78a791516 0xeec34086850d4a 0x2cc426886930d1e 0x1263418b9f1576) (w 0x2e7c34185e71209 0x179c4a488be8b97 0x9ac6964a8b8d4a 0x34ae36985d102be)))) (q (q (q (w 0x34c616d83470eb1 0x34ce45788851162 0x34b406480bf1a5e 0x1b1c2e68641061a) (w 0x15422383431a56 0xe6c218842d00a6 0x2ac26784b908e2 0x2a2c40986f909a2)) (q (w 0x172c02444319662 0x133c34086850862 0x1b32024c683173e 0x10c643b86d119fe) (w 0xc342e5c0910225 0x15422283430a02 0x1904136842f00a6 0x2c5c5444a8b9a5a))) (q (q (w 0x1d9c3ae832b05a6 0x34be57289df162f 0x22140b882db01b5 0x28043948d2f115e) (w 0x1ca62f388e681b7 0x277c5378b171019 0x1ca6394868315ca 0x36c39485e7117d)) (q (w 0x149418a8051051a 0x140421185cd0a12 0x2fc0ac864b008a 0x1b1c54580650192) (w 0x2ac25c8b9f0d0a 0xf41cd84710d26 0x348455d88810816 0x10c40248d1d0d1e))))) (q (q (q (q (w 0x1a0434184cf09a2 0x14429240db90ee 0x14040d284450b9b 0x114611801503e2) (w 0x1a0c34086851a4a 0x134421886930d1e 0x21dc267839b08e2 0x914695842e8e53)) (q (w 0x25d40c481a700aa 0x99439480bb0086 0x266c67e8d2d04d6 0x102c06d86d302be) (w 0x2aec23888810736 0x1a3c0248d1d1a42 0x1a1426784d10862 0xf92024c6830d02))) (q (q (w 0x44a06dc4010736 0x1ca628384ff025e 0x231a4efc15f06e9 0x239c44c88e31426) (w 0x2a2e61386a49403 0x12251ec2d31479 0x1114217495392a6 0x22c414c88ae9577)) (q (w 0x33f621583de962f 0x622425c5611095 0x11943124d25838a 0x1afc35d84f104be) (w 0x1302312c9a90f0e 0x185c3bd4d2b8f66 0x34d6502885c9a5f 0x185c4a74d379872)))) (q (q (q (w 0xc3269dc3c11a73 0xd0c1864d3d8486 0x2e9e3428ba69a7f 0x163c2c684771335) (w 0x137c4a94d4182c6 0x350e206898492a7 0x163a6a2ca951449 0x4340494d478392)) (q (w 0x281461c4d49818a 0x137c4404d4b956e 0x353e2cb8d409a9b 0xb226a8c2350499) (w 0x17a6a9c16102c6 0x2bea6aac10d06f2 0x2dc02f4d5785da 0x2ae655c858c816f))) (q (q (w 0x207a4acc81912b1 0x356e3378d5988d6 0x17a6aec15f0125 0x18d43664d5f818a) (w 0x358e5d388c09ac3 0xcb6196827d0705 0x35960d681af032d 0x39a6b3c15b0a01)) (q (w 0x32b26b4c09f0176 0x14e44b44d6b8b4e 0x35b6084831292d3 0x21cc092823112d1) (w 0x1784512861f0aea 0x14024b4c5611472 0x58c6b34d6f894e 0x172e0ac85ca9acf)))))) (q (q (q (q (q (w 0xb3a6b8c6450da5 0x167c2c74d73818e 0x64213821a9aeb 0x11c41cd842c9aef) (w 0x25cc40e8a849af3 0x1c8638d8720950b 0x4400780130069 0x9b410c403590ee)) (q (w 0x14126bdc5d50b9e 0x29ec5804d7d8a2a 0xdfc1534d7f8d82 0x1d143b082bb03ae) (w 0x15dc3e587d312be 0xb540d6855f0326 0xdfe0b18b4483af 0xdb4186826d0da5))) (q (q (w 0x257e09785ca8e8b 0x2d1628389a709fe 0x33fc2c74d8188ea 0x33fe43b82cb0b22) (w 0x1c2e43b80130e15 0x101420084e70089 0x30e26c1c8770b3a 0x21dc19b4d8598be)) (q (w 0x361e1a9893a866f 0x36263678ba9059d 0x15240088b690f6d 0x3a5b4c8770a96) (w 0x21dc5b4854b0a92 0x15142a38ade96d3 0x4c12c4adf90ee 0xb7c60f425990ee)))) (q (q (q (w 0x3636175831c9b17 0x1c42663c561198d 0xb3a6c7c70501e2 0x15a06fc2c701be) (w 0x364643b85190a2a 0x266a53bc2eb14ed 0x18bc2b8858d07a6 0x4401d85929b27)) (q (w 0x21dc426800f0026 0x365e1e985929b2b 0xc3c107810900ad 0x17da6ccc877061a) (w 0x21dc02b45f790ee 0x25fe43b897e80af 0x112020c8770081 0x21dc24a404590ee))) (q (q (w 0x25b643b896c892b 0x17f25a1c8771685 0x21dc00945fd90ee 0x3e43b800e8027) (w 0x2a32008c8770021 0x21dc5b14a8d90ee 0x2bde43b8af696c7 0x2260cc8771831)) (q (w 0x18b4007400990ee 0x11ec00748778c56 0x366e36786d104da 0x28a26cec20b0619) (w 0x367e2b08a390bc2 0xdf26d0c5e71631 0xd4c4664da3838e 0xcec19c80569b4b))))) (q (q (q (q (w 0x369e1a38c9e8677 0x426d4c6450d9d 0x1bd44304dab8426 0x48451646f58c2e) (w 0x25544a4822f028e 0x203440d8a2b070a 0x15a090c32b0efe 0x140427f81090846)) (q (w 0x19b43338248828f 0x1b3c31a8d2c845f 0x187c61f4a2d95d6 0x190c3228d2c987f) (w 0x7241b882c69b5b 0x36c62d085929b5f 0xa326d9c9b91631 0x36d60fb81f5047a))) (q (q (w 0x306631b86351831 0xc6c3ac87410ef9 0x36de37086d08e83 0xf6c1ee800f0075) (w 0x36ee2158d7a9b73 0x1ed26dec0c709ad 0x16526dfc00f0026 0x18cc0084dc187b6)) (q (w 0x16426e1c5950c62 0xcac1c24dc59752 0x31f61b98c7c9b8f 0x35cc6d68dc1006d) (w 0xea63ecc7d059e 0x10ac2e74dc187b6 0x313e3178c4e9b93 0x365a6e5c0bd0599)))) (q (q (q (w 0x6f41664d978c86 0xdc41b980129b9b 0x37460de82ce9b9f 0x2cca6e9c4d91a11) (w 0x18dc6454dd58642 0x375e60783029917 0x35ca6ecc32119c2 0x2c6a6b9c00f0392)) (q (w 0x7241678c7d099a 0x2e0662f8b8098fb 0xc541bf82390435 0x176c3c7423982ba) (w 0x177457f478f9566 0x377605c82f89bb7 0xd926d8c3d51b61 0x5c437f47778eee))) (q (q (w 0x31426b46ff82de 0x377e0878500818b 0x3786315862d1a59 0x378e6128ad70a09) (w 0x12fe3d88765097d 0x36fa5ddc5671775 0xd6c4a54dbf8022 0x244069435986b2)) (q (w 0x9bc1be435b82b2 0x57c0ac83149bcb 0x15c2118a8c9bcf 0x37ae22985ce9bd3) (w 0x37b608481370625 0x24526f7c687076d 0x1d9446b889107de 0x1b9641e86e49be3))))))) (q (q (q (q (q (q (w 0x151427f84750d99 0x106c6f74df38dc2 0xd0427f4df589fe 0x37cc34185451bef) (w 0x37ce00c85451bea 0x37d64898a351221 0x24ca6fccab31139 0x37ee49c89411812)) (q (w 0x37f60c481c71bc9 0x37f66fe81830b29 0x19c0c481b91bc9 0x37fc0cd868c9bff) (w 0x1b7c35a419b8b5a 0xc1c6fe819b1bff 0x13fc282847b0616 0x20f42bc419b80ce))) (q (q (w 0xed41f8819a9bfb 0x66e6f980190682 0x26a44988c05127d 0x181c54d4e018f96) (w 0x24dc7008dfc9537 0x6ec0c4818b127a 0x15ca6fec5ab0b66 0x381635f8e0393ca)) (q (w 0x381e49d892f0ac2 0x20743f88bb10cad 0x9dc700884f0d7e 0x38042bc481d8492) (w 0x15e240ec81d0316 0x20722bcc81b0f9e 0x381c41e8527068a 0x37ec1a28527107a)))) (q (q (q (w 0x149c6fe83b100ae 0xd141cf8cab09fe 0x1a1c084830b1be6 0x2ec60cd8c25060e) (w 0x380442785331be9 0xd1440e8937068a 0x245240ec83d126e 0x207449e4df58a66)) (q (w 0x133c2148687073e 0xecc084805707f6 0x11c427e80190836 0x309418583071762) (w 0x11f20cdcdf30336 0x242a290ccab0a42 0x241440c881d9816 0x1bd44954bb18dca))) (q (q (w 0x2e9c5d889411266 0x149c0c481a90d02 0x2ec434281a69763 0x2ec665585050616) (w 0x176c2b989e5149d 0x24e44a089171266 0x16a45d88520949f 0x15422483f10b3a)) (q (w 0x641db8341076a 0x23d2290c19b1be6 0x286247ac9270782 0x245c499892b150a) (w 0x14cc4874bb19282 0x14cc48b490f80e2 0xa440eb4df39282 0x24ac45588d91186))))) (q (q (q (q (w 0x244c47a8d3883af 0x20f449d8927125e 0x213c3c58af491eb 0x23ee47d8935125a) (w 0x23d447d8e031815 0x24e2489cadb107a 0x1bd25d8c8f91762 0x1a0c2904c0b835a)) (q (w 0x934549419b8336 0x1f3c32389308a43 0x37f635f881b1a73 0x24a46bf86171261) (w 0x38061a281a9127e 0x1a2449f8dfd1279 0x15147008189034e 0x141427f830b0a4e))) (q (q (w 0x16642d38cab068a 0xedc1a083b500aa 0x37f60cd8019073e 0x646fe85a30769) (w 0x26746f84dfd8336 0x624649899d8316 0x5cc34584b51ac6 0xecc1858345073e)) (q (w 0x541b580d30032 0x169c2678adb039e 0xecc1fd83fd0b32 0x256c4ae841b08e2) (w 0x19c00c836b0a8a 0x73e612810900d2 0x27845e5cbcb1261 0x279432349e195b6)))) (q (q (q (w 0x24c4494893d18ee 0x380e49f83451c03 0xecc2cc8687073e 0x6427f841b0852) (w 0x381e0cd8dfd039e 0x212e498884b1279 0x1f3c343839f1956 0x149c1a286bf1036)) (q (w 0x11cc0cd81cf127e 0x22920cdcdfd1c0e 0x15dc32388bd0326 0x66a703cadb039f) (w 0x140a0cdcdfd0d06 0x14c089837b0a8a 0x6400a83b70682 0x37f60cd806900ce))) (q (q (w 0x382648185671201 0x3a40758131014d 0x383600c83b29c17 0x23542f083211355) (w 0x24bc4738939114e 0x33845d08898914f 0x28d44994899907a 0x26e445388991743)) (q (w 0x34c6498df10f9a 0x542cc85a114be 0x229e14989f09133 0x1d62703c7cd1c0d) (w 0x22a4474889105ba 0x324c49e8e070efa 0x69c1ba8189058a 0x87610e83450b4e)))))) (q (q (q (q (q (w 0x24e2703c83d0ae5 0x1b825d0ce071742 0x358c3668899043a 0xff4267868b0d06) (w 0x4a43438e0d07f6 0x11d408980510256 0x13fc612841b08e2 0xd141cf854512ba)) (q (w 0x66c0348067002a 0x4474421d9bfa 0x309600088ea9133 0x239a095c12b0225) (w 0x447688e300e2 0xdea612cc251bfb 0x66c10e806700d2 0xdcc1b880108337))) (q (q (w 0x540898504843b 0x58c0ad85029c0f 0x24fa703ce071c1b 0x383e3e589a90d7e) (w 0x15de56d85270aee 0x2c12700ce01127d 0x24ec13f86050636 0x250449688ed126a)) (q (w 0x14c7034e11915a 0x381e00c83b70682 0x1742709c76f13e1 0x259a70ac27304d6) (w 0x213c0d687cb132a 0x24b449a893b11b6 0x24c270bc8ad1282 0x386649b88a90f22)))) (q (q (q (w 0x16742d08e1b927e 0x32ac7014e1d8b32 0x387e18385049c07 0x141436f83070d69) (w 0x1a240c481a70b4e 0xdb4108899b1c06 0x24e236fc1630022 0x380e41e89330bb6)) (q (w 0x1afc40d87cf1741 0x388656d8e171743 0x38823c8c7911271 0x1a2466d4e238a4e) (w 0x1b7c2d485a31c46 0x8441b683671c3a 0x13fc0b180111336 0xd041da80551956))) (q (q (w 0x641a2839f076e 0x4236fce070336 0x622703c36d06de 0x38961378e1d8422) (w 0x358c56d899d0311 0x39458d868b0d06 0xecc1fd83fd07e2 0x4a42a0805301a6)) (q (w 0x378c27f81130256 0x541a2839f15ae 0x9cc03286df0032 0x66c10e826b04de) (w 0x9cc549499d9c2a 0x302449c4e2784ca 0x44c6f14e299266 0x6400a83b300a6))))) (q (q (q (q (w 0xfc458d4e2b80ca 0x15da715c2731c56 0x38ac4ce8345073e 0x540cd8ad70e52) (w 0x9bc13581890316 0x385436f868300ca 0x267626483de8aef 0x66c6b385770021)) (q (w 0x1afc4f28cc68aef 0x15e2715c93f1262 0x24fc71486bf1a06 0xecc2248e270316) (w 0x9cc00c8345073e 0x1a1c56b84ff0a4e 0x359c0088e2506da 0x15e62bb819b0dbe))) (q (q (w 0x166449f8e2b1c51 0xe7c712818b0af2 0x2b5c27f8527068a 0x359c008836d0d0e) (w 0x15e62bb819b0dbe 0xd142bc839f1c01 0x66c6b3801106da 0x15de2bb86df0d0e)) (q (w 0x22b449688570fdd 0x213a2bcc8c511b6 0x1fbe462893b197a 0x15da42bc83d1c0a) (w 0x4470a86df0d06 0xed20cdc19b1ace 0x19d22bbc3f1072e 0x11241dc46df8892)))) (q (q (q (w 0x5c4024cbd87ee 0x22aa681c3b50772 0x381647588c30ff6 0x1a9a712c071126d) (w 0x28cc49c4e27907a 0x2e844854e299266 0x1b2436d4ba195b6 0x9cc65e86750b46)) (q (w 0x38ae0328d0304ca 0x30e2716c5770b29 0x1bdc46f8e2f901e 0x2b946ec4e318ae6) (w 0x3bc41e8ba71402 0x241c2ce85a91212 0x194681834506e2 0xe7c2ca8e009403))) (q (q (w 0x23aa719c577068a 0x1a145d38dfd0c92 0x38cc2ce85a91c22 0x194681826f04e6) (w 0x28061a085051402 0x3882047c08f0255 0x2802095c59d0b52 0xd0428284ff1c56)) (q (w 0x4b467383b69403 0x1b2435a8689067a 0xacc44c433d80ca 0x172c028812d0342) (w 0x169c2a884d30586 0x28d449d41a1811e 0xace7078e19126a 0x1f3c4988a33126d)))))))) (q (q (q (q (q (q (q (w 0x2b6c49f86bf1036 0xd141cf81a11c5a 0x9bc13980690aee 0xddc68183fb0a4e) (w 0x141450084ff067a 0x1a0403283410336 0x158452741a19402 0x446f433d9266)) (q (w 0x3c40283b69403 0x256c402c5050026 0xd04706837b0682 0x1a3c36d41a18342) (w 0x16545d04a338cea 0x15dc1cf8a330a4e 0x28bc46b4a33997a 0xb4c46b4a358ece))) (q (q (w 0x383e340890699cf 0xdb413284ff1466 0xd041a2827304de 0x6b44b34a338342) (w 0x16a400d870b19f6 0x265412c85a30b3a 0x1de42f088430f96 0x4c0078d07076a)) (q (w 0xe7c1b5895b04a6 0x19d270cc3411c1a 0x13fc23d868f049a 0xed41dc801300aa) (w 0x383465e85a30b4a 0x388651989070682 0x44434b803718c1 0x16742d48e2b8a0a)))) (q (q (q (w 0x1afa716c341076a 0xcf437287ef1032 0x4c29f8685174e 0x38341a2839f1c5a) (w 0x241c6fb85270682 0x4ac1da46e59c32 0x3102095c527073e 0x11ec5d087ef8b3e)) (q (w 0x149c372812b0026 0x38644838e211bee 0x15dc0cd8345073e 0x28cc0d083411c1a) (w 0x1ad670f86b48257 0x922372c9751065 0x1a3c4834a338346 0xd040d0812b0d6a))) (q (q (w 0x68c19f82488257 0x1b3456a866d0b4e 0x41c02b868b0d06 0x1a41d980630442) (w 0x2b5c22184750732 0x4ac6f1819b09fe 0xfdc224828a8343 0x24f441e8dd88d6b)) (q (w 0x1a2c4608ae511d2 0x16aa6fbc68301de 0x19d46fb4e198d06 0x37de1a2826506e2) (w 0x1a2c6b18bf313e1 0x15842b987cb0eda 0xd468387790bc2 0x1ad46fb8013001e))))) (q (q (q (q (w 0x6842a286cb0d92 0xe7c6f180ef02b6 0xd6095819b068a 0x68649986171255) (w 0x210433d8dd91179 0x23a471786f70ae6 0x2444d6893d107a 0x16cc2ca83970076)) (q (w 0x19ee077839f0b56 0xf7a4d6c0910199 0x2b5c27f4bf3872e 0x1a0c36d4df780d2) (w 0x9cc03486b50cea 0x359c01a837b04ca 0xfc433d4e1f8256 0x239233dcde30b2a))) (q (q (w 0x215e42b80010ac2 0x24cc4a087911155 0x19ec342859f10ae 0x18233dc527073e) (w 0xfc41d68999018e 0x1a42a8867b1c32 0x1e461f88bf28cf7 0x9bc6fb8e1f0cf5)) (q (w 0xd141bd837704e6 0xd40958d670336 0xf5e1eb803a806b 0x1afc40d87cf1095) (w 0x3c4ba467b927e 0x34ea425c53f0026 0x23dc48a89290bc2 0x230242bc931127a)))) (q (q (q (w 0x24c449e89371baa 0x14cc604499991d2 0x2fce47288e111ce 0x23ee4a088fb1275) (w 0xd609586870069 0x34ee56b839900c5 0x149c1a2839f0cf5 0x16a6eac36b0d06)) (q (w 0x203c4aa8df78d16 0x15842f085730dee 0x256c0098d070ef2 0x19d42d54e1986da) (w 0x1ad43418e1f8db6 0x1841cb83ad0b2a 0x311c6f2806904ca 0xe7c6ea8e1906fa))) (q (q (w 0x34ec27f86871ace 0xd40cd8de30222 0x1a41ba40358256 0x39416180ec8257) (w 0x29ce1498a728587 0x311e4708649116d 0x23a446082930605 0xa4c2ee8dd89bab)) (q (w 0x23a449889371182 0x38663268cf69bcb 0x135c26784e31845 0x38b61498dd89c43) (w 0x38ce4818b331209 0x38d600784731971 0x34ee3e88d3b09fd 0x201271bc2730b9d)))))) (q (q (q (q (q (w 0x291427f4e398682 0xd047068e371c72 0x37c63e68df09c73 0x24fc49e8e251251) (w 0x38ee70a80349c4b 0x38f6007868304b1 0xd471c8d6712ba 0x359c1bd8e3b0336)) (q (w 0x2d5c0074e399c76 0x38fe00787b696af 0x3906139894500c1 0x390e2d1859d0c9d) (w 0x4c1da80630f6e 0x39042e786cb08f6 0xd047068cb909fe 0x383671c80350336))) (q (q (w 0x358c6498df10ae5 0x179c3458683096a 0x1744314801b02e6 0x13540128345073e) (w 0x323467d855f006e 0x359c03180390076 0x1441b58ccb00c2 0x341c1fd8147041e)) (q (w 0x1840318d670d0e 0xd471c87d11996 0x390c12c4df18336 0x37c42e8806100c6) (w 0x51c27f820f17fe 0xd40cd8ccb0fa2 0x37c67068d671c72 0x6c0358a131bed)))) (q (q (q (w 0x341c3db85a30b52 0x2ffc6468cfb0d0e 0x25142e787911336 0x1b2c2a0854504a6) (w 0x38d401a819b06d6 0x359c71c8df11c76 0xc2c2ea4a139c1a 0x9626fbcbff0a0a)) (q (w 0x1c467d4e4180c6 0x39042d1859d0036 0xeb403187b50f72 0x38d401a819b1bee) (w 0x359c71c8df11c76 0x38343438a131c1a 0x4bc0ad8112806b 0x284e67c8ba68337))) (q (q (w 0x19d448385a91212 0x1b2c2a2801304ca 0x66c28381630d92 0x2b6c3f44cf9802e) (w 0x141a6f8ce030fd3 0xac00b819b8336 0x383601a8df78682 0x16543f48a931079)) (q (w 0x99413782730a12 0x1b0c49547e9927a 0x2b6c6f889391c52 0x168c2d4859d1c22) (w 0x149c28483450fd2 0x16746f8833c8d87 0x4c483853f0b46 0x33e470681630d86))))) (q (q (q (q (w 0x15dc1a08509073e 0x113c1dc802b197a 0x141a361ce0f006a 0x1fa6033815b15ae) (w 0x1b0e01a84af0d85 0xc845378c0f0601 0xd42578df6907b 0x645228012981f)) (q (w 0x1b2c0264cbd8056 0x38dc0b18cbd06f6 0x1b0c01a8c0f09ee 0x1b2e23d80128d87) (w 0x22a449b8ddb1181 0x24ac50c8938981f 0x32f649988f9122e 0x24fa57ac96b15e9))) (q (q (w 0x33e640389a90d7a 0x66a6edc00111d9 0x23020cdc0170856 0x23826f8c8e914de) (w 0x11ec3274df7949a 0x34b2327c4f70b9e 0xc2c2834e0d82be 0x384601580349c1f)) (q (w 0x2b0a71bc541099d 0x18fc5a74e39815a 0x12bc7084b4f8a8a 0xfbc4494e11806a) (w 0x38ee48b88c311b2 0x150471b897f0d99 0x390e008884a9c83 0x34b23f4c1630fd1)))) (q (q (q (w 0x3916562899f0a7e 0x1752723c5a70765 0x12bc01a4e49841e 0x15140094e4b920e) (w 0x58c3654e4d86da 0x38544a2830b0a0e 0x2c2365c3990baa 0x168c1d940b186ce)) (q (w 0x113c25783b6928b 0x92434281a29c9f 0x4bc185830700ae 0xdb472681750a0e) (w 0x2c47114e518032 0x15c084813b0a0e 0x29c2711c34512da 0x16747288e2300a2))) (q (q (w 0xe7c1dc85a30b52 0x647258035089e 0x384436587e90732 0xd601a84af0d86) (w 0x1b0e4938617125d 0x1b0c30686071249 0x1aa45128af28d87 0x249e42488e88d97)) (q (w 0x249c4698af316bd 0x1dfc4068d3315ca 0x1ffc46047718ee2 0x1dc43ae88e91152) (w 0x12ac659893d0ffa 0x9d40e4868b05ea 0x44c00a800f043e 0x151c5a9854501de))))))) (q (q (q (q (q (q (w 0x1546be86d70cda 0x1b3c58486d300a6 0x2ffc1d983b5008e 0x1dc62cc859b0c5e) (w 0x191c37b8e2f11d1 0xe7c49e89310bc2 0xb3a3b8c0350ee2 0x3c08947ff9a5a)) (q (w 0x29c628b802a924f 0xd042a385451009 0x29c43438c651916 0x38023b8c0350ee2) (w 0x201647488d706ba 0x13fa5afc34d11c9 0x38065ff83b3089e 0x1dc4708c68b1131))) (q (q (w 0x388e7008d1d0b4e 0x288a725c10d001d 0x24f446085610bc2 0x394647489311152) (w 0x14fc4938dd11009 0x574708859b10ae 0x24fc0298d7d0b96 0xe7c5ff83b3076a)) (q (w 0x1a423d8520900b 0x172c0ae84d30aa2 0xd04282805300aa 0x169c708802b076e) (w 0x20141fd83f107ee 0x1dc67118771006a 0x2102402c1c9059d 0x235c2f0883b13ca)))) (q (q (q (w 0x27964748931127a 0x23a711c6870769 0x2e8c3b84e5382ba 0x24445af89ce8ee3) (w 0x30c45ff882e96bf 0x2b9458b4e558b32 0x395e1a388d8962f 0x1dc43148bff0b9d)) (q (w 0x2ecc06f80769cb3 0x1ffa06fc051027a 0x37a45d782091892 0x1a2c25a833f01be) (w 0x20bc2e8834109fa 0x18a463286cf0a8e 0x395472c85a712ba 0x17a06fc0350ee2))) (q (q (w 0x28d43bf47ff975e 0x23041a382d90016 0x2ac47488a911ae 0xbd40b3807701d2) (w 0x24c5d787b68017 0x32cc09e88691bd2 0x12d419f82f50016 0xd042a384fd0d16)) (q (w 0xff431485cf18ca 0xfec1f88e370b4e 0x37c01a87711cb2 0x37e00782588017) (w 0x173a005ce4f0015 0x31265ff85b10c4e 0x38de27f8e530a09 0xb3c1638ddd006d))))) (q (q (q (q (w 0x37c1308a929bbb 0x2a4e2e785d10852 0x33ec167877b04a5 0x2ea46f08dbf0e16) (w 0x180c31688770c56 0x1ffc02b4a939526 0xd023ffc103021a 0x16645498bd11c22)) (q (w 0x1dc401a8c4907ee 0x546bd400b8016 0x110c700850510a2 0x391c2d3805300aa) (w 0x2e72787710016 0xc121fbcdab0ba1 0xd4c4634a938642 0x173c43b88509893))) (q (q (w 0x14c27f850517a2 0x1dc434383b70682 0x388a005c00b14e2 0x1b8436747718b4e) (w 0x24fc0008bf294e3 0x394e23a8ad69c47 0x13fa72acce71181 0x230272cc6d31ca6)) (q (w 0x23a445488d71356 0x41c02b8249062e 0x98c0e480610346 0x19142ca8b1b04d2) (w 0x378c72c8e0315be 0xe7c483868b0762 0x380c69b8bf29357 0x396e269893f1bf6)))) (q (q (q (w 0x13fc28285cb0a4e 0xe7c1db834100a6 0xe7c2678e229cbb 0x397e2d983f107f6) (w 0xdc0d38b211635 0x39142e5809100a2 0x574711868b133e 0x39743458de31cbe)) (q (w 0x16b401a839f1356 0x2c2d983f107f6 0x19140df8594933f 0xb3c17589ac9357) (w 0x20324d6c1bd058e 0x388e49e89991a72 0x150456f87911356 0x241c72c868b0a8a))) (q (q (w 0x388a722ce4f073e 0x13fc2d083410d16 0x3976727839f1c02 0xfec28285cb1cb5) (w 0xed41a0857700a6 0x396e727839f076e 0x149c29f8d7313c9 0x19ec1a68bf293cb)) (q (w 0x24fc029885113ca 0xe7c29383b30b56 0x251c670467b82ba 0x19ec2d08e2293cb) (w 0x393c72d868b1bc6 0xe7c7228e5d0a4e 0x2c01a8e4f133e 0x2f446d58d7a8cf7)))))) (q (q (q (q (q (w 0xedc1a080550baa 0x2262015cb510056 0xac01a868b1626 0x226633d800b0b5a) (w 0x32342e8826919ed 0x2d4461885470d8a 0xac01a88991c22 0x2c2d985ad07e2)) (q (w 0x57449348998cf6 0x173c6be80530c7a 0xac5ff83b31c02 0x36da015c5a116a2) (w 0x17a4cfc00b006a 0x8242e84bf3821a 0x5cc6494d738c82 0x35f60cc81889af7))) (q (q (w 0x2264015899f1c49 0x366a4cfc00b0cf6 0xfdc0304e118dc2 0x39160db81889c47) (w 0x29c2727c64116d9 0x19ec01a8adf0c82 0x1824cfc99f0016 0x36fa722c2091c8a)) (q (w 0x341c67d801118f6 0x20ec4684c7b801e 0x20ec47348e391c6 0x20ee471860d11aa) (w 0x2264015899f1c49 0x1652005c00b0cf6 0x9b42ea402b84d2 0x2e8c005467b8b9e)))) (q (q (q (w 0x226604680368017 0x33dc471cb1b1005 0x33ee14c88d6933f 0x235a72dc3471195) (w 0x22a449489370fce 0x18410c47e791d2 0x23ba10cc051020e 0x397648088fd144e)) (q (w 0x15a72fc1c3059d 0x3c0838e619ae6 0xc0c12b82029cc7 0x8dc44e4305860a) (w 0xbdc0f742379116 0x151456b4e658082 0x622733c5010a0a 0x10a46364e699b56))) (q (q (w 0x37de55b8df698db 0x140a41dc83b0d75 0x56426b4e6b82b2 0x39be6fa893e9cdb) (w 0x23b2735c1611cd5 0x24401b48ed96f6 0x239432488bc96f7 0x239c32488be9ce3)) (q (w 0x39ce2ee86568c93 0xb364268d2d0599 0x37616380dd059d 0x2bcc2ee89bf11cd) (w 0x22c2473c6a90d4a 0x23e2579c31b0656 0x24ac48b893907d6 0xc6c4a488b087d7))))) (q (q (q (q (w 0x6b45774e758d52 0x34d669a89be95df 0x227445a85e70791 0x242448089051cef) (w 0x168c2d488df0d0a 0x26fa73cc00b076a 0x1fec45d4e7b97ea 0x1a0c73c48bb9146)) (q (w 0x1a040054e798016 0x39fe34183b49cfb 0x39f473c8e818b3a 0x19c047400b8016) (w 0x39e671b8de315ae 0x184031805f18f5 0x23d4487891298f7 0x20d247dc8fb1762))) (q (q (w 0x39ac066483580d2 0x244e3148de8921f 0x235a5d8ce1d0021 0x34bc4654e1d86a6) (w 0x34be480889d1206 0x24f469c880d1471 0x39ae18b8d399262 0x70c5d84e7d861a)) (q (w 0x292c3234e838022 0x24e45c989329497 0x1fb471388ab1256 0x15cc37b87cd101e) (w 0x241a5c9cadb1c06 0x14842d94e858d0a 0x3a163458e849d0f 0x2cca744c2170629)))) (q (q (q (w 0xd4c4684e8b8656 0x23566c388d491a3 0x38622b5c56b0e21 0x361e030806300be) (w 0x24c4746c32b1495 0x9d2747c93d1182 0x196454141e183c2 0x2a0e0c982dd0c2e)) (q (w 0x230449489311cde 0x192a748c93f1152 0x1b4436785451642 0xfac4f78cbc9d27) (w 0x17745148b3287d7 0x2ec42c3899e93df 0x1ed22c3c5450f6e 0x28a600d87791812))) (q (q (w 0x2cce5d881c50021 0x24fc1598c0911a9 0x149c23d8a5f1262 0x149c2c38a291666) (w 0x32e45e884ff034e 0xd042bb80550b42 0x3a141cf83b7076a 0x19144cf42b38016)) (q (w 0x15143c887b70022 0x28a22bbce590a82 0x161e1cf8d3b0a4e 0x389a514c39f1c35) (w 0x11ec2ca4a95952a 0x180c54a4c0988ee 0x7ac1868275062e 0x30240088b330422)))))))))) (q (q (q (q (q (w 0x6ec343893f1bf6 0x28a42d08e010a4e 0x43c08885770b0e 0xd41cf82b31bc6) (w 0x238c56f41eb8016 0x256c31785410f22 0xace2cc8bff1972 0xb5401f80ad03b1)) (q (w 0x23dc44882910326 0xfe48a88c11152 0x18c403484491d0d 0xecc02a81a71666) (w 0x166c65c82b30f6e 0x38045ff8bd11d0a 0x1a1c00581eb0b32 0x7660f58599076a))) (q (q (w 0x24a0f5c7d10f6d 0x38d41a08161096a 0x7ac3db81111972 0x7ae0ec800b186e) (w 0xc52159ccb90f6d 0x85c00883b3821e 0x7645a88c3703d6 0x15a0ecc00b006a)) (q (w 0x13fc28084430212 0x34ec5cd82b283d7 0xe7c69c45778016 0x8441868587862e) (w 0x43c72c85450022 0xec448347919cce 0x28a619c88e380ae 0x44108830d0f22)))) (q (q (q (w 0xd42d58e590a8a 0x424087857703b2 0x39623c8c00b1cce 0x292c4984a95806a) (w 0xa1413a81c303ae 0x84418683170686 0x4241cf8adf0c6e 0x322c0084cbd9cce)) (q (w 0xd454a8545197a 0x43c2bb81d91d0a 0x2a563c8800b1cce 0x8440db828704e9) (w 0x2ffc4ad80110c6e 0x43c3c88a950b4e 0x15dc00580351cce 0xc3419c8e248f23))) (q (q (w 0x1aea54ac1eb0416 0x26a44278cbd8d86 0x213e40688070f9e 0x238e186820b11c5) (w 0x37ec4278e27062e 0x28a4427c527073e 0x2e6c28281090b56 0x7642bb8791152a)) (q (w 0x213c6ff800b006a 0x2a545cd85050212 0x1e440058577006a 0x260a427c1d90b56) (w 0x24c449e89290c2e 0xc3419c893f1182 0x13fc0f5840d0416 0x2c2bb8e85006a))))) (q (q (q (q (w 0x238a514c1d90f22 0x15dc01a85b10b0e 0x2e6c282810903b2 0x25022c3c00b1452) (w 0xd0a471c9351496 0x2e6c2828a958212 0x154742800b1452 0x37ee42785871c8e)) (q (w 0x4429f8857127d 0x169c6fd830d0422 0x15dc01a839f0b0e 0x2f4442781d90f22) (w 0x161e0058a291736 0x24c44548a831251 0xe7c18b893f1182 0x31cc4f048578a4e))) (q (q (w 0x64c0d58329064e 0x22a44948e910dea 0x218c43f88c11262 0x2ec422b853f107e) (w 0x2c74219893f033e 0xe7c42b8def061a 0x1e442bb8e85006a 0x2e6c5e8852703b2)) (q (w 0x67e2c3800b1452 0x67a0d5c1b704e9 0x67e42785870ee2 0x1edc5b18b210021) (w 0xd418687d10486 0x140408784ff0852 0x67c0058147041e 0x4446228e3483b3)))) (q (q (w 0x58404944338a8e 0x141418485d48aef 0x1edc2bb8e348613 0x83c10a8057026e) (w 0xc2427e8e89062a 0xd44b782b28aef 0x36fa159c1d90016 0x161e4898de91422)) (q (w 0x2c01a8b0b0565 0x13f474442b3833e 0x110c2bb46f59956 0xd40ec82b30612) (w 0xcfc19f0016 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139650057699387),(3,15089733908562725355524),(4,999919526484476058),(5,8707912661913830965434),(6,1396163716932083743),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(18,106663500726409),(19,810733705035423890),(20,12080996517),(21,1071983718196175019),(22,145138219417609),(23,2089303614319446410256819423412228),(24,2089281327771555914135819929124868),(25,2089303612203088261587729672962052),(26,1062977619862528191),(27,106663500767378),(28,106663836401810),(29,109414427410578),(31,614082944396406368796737462310),(32,13423018121),(34,11275534473),(35,13423149193),(36,77078208559971686550274263),(37,15089778950057228369924),(38,8781708647608557986005),(39,3615985224646304251954),(43,13691617436),(45,927840490963058740),(46,14942214005766452543494),(47,106663500832914),(48,106664373272722),(49,113812473921682),(53,873790697559441448),(54,1035934577795940454),(56,69827377897575),(58,1004420376862843026),(59,10805821592),(60,873797294629208116),(61,130306155331784),(71,102265185853589),(77,1243008891927830546),(82,131955422773452),(83,954862087519248530),(84,954862087519273109),(88,579413671530262612657850040474),(89,10256632915856673923090),(90,10256777031044749778962),(91,873787398823288983),(98,999917328065093779),(101,819742003801809042),(102,963857191877664914),(103,963870386017198226),(104,963870386419859607),(105,963870386419851410),(107,14130485216627453763609),(108,1261037034668236822),(109,4706088545755149215797724833194180),(110,855784545655660693),(111,136353267695774),(123,15121652085187000624538223610226065412),(140,9150544397105931665432),(143,230905831211037),(144,8518926508084899576100688876322820),(147,129660688624812113319378964),(149,932350138709885086),(163,8670969634721742938284),(166,115463853326510728799469599),(185,10805821596),(186,131953275027624),(187,10805805208),(200,11363460092572981370921),(203,10773132750418941878306),(205,71032583252144118314819770),(207,74962108728769473894981826),(208,9298212981914779746415),(209,98967322140834),(210,98967590576290),(211,98967590600869),(213,71938096822548198619160739),(217,10846928735012546469922),(218,10847144907794660253730),(229,819750800968704162),(230,1035923583082487970),(231,881484038617951225741583335492),(232,1035927981531652258),(234,208915598319661),(235,76170812957749643903467588),(237,508958439838654489),(240,589329885639389040764133908645),(243,1049443179064270998),(245,8191345281054807646380),(268,66195846798365096429199515),(270,1148531167496429731),(274,1342104578082299938),(275,1342130966160039973),(276,114859537981652103437107245),(278,11216124833512066236456),(279,77682376290325531360313508),(283,11806871062664293785660),(284,70730388551099426396192927),(294,97318457409704),(296,792373507637275007030577659936),(297,927841590474686518),(298,1342104577746755623),(300,1117005968963780754),(320,11216124826914795126824),(325,114912791199944),(326,131953275027628),(327,131955422757064),(341,1376296),(348,1541626553982344917482255098626052),(351,1720571878760570927),(353,65289041739672835490742408),(358,7600914343464887763102),(386,6369414459848786694579663816376346),(388,71335294317890092899213499),(398,968378385838825625),(399,11363460092572981239833),(401,1711436585461309485),(402,208915598368797),(406,11806479219254102523949),(411,112162871140533),(413,139101912670395),(414,76776087785534669999538244),(415,138551150198964),(416,14228742341),(428,118477608298068373619736582),(429,117659959255191),(431,118479416146543790858043398),(432,210015244214303),(433,1071983718800384166),(443,139650796044470),(444,1040435979809480854),(447,122608164495519),(457,30830375736082308503060484),(468,1459208065542299714),(473,986392784549527711),(474,116561655931074),(475,116561924366530),(476,116561924391109),(478,1540282755446284355),(479,4685936919366223913033),(483,2292105426830165765949484571869188),(484,486445388564701225),(485,986402131338100931),(491,968387732694122642),(495,963883583378350274),(496,1035941177416278210),(497,1035945575462789314),(498,1035945575865442498),(500,486442641329258546),(501,623994323983120708371173310532),(503,11437373172956055117849),(507,8781713157804248031390),(536,1153061707239186583),(537,77077691974570931257827475),(541,1657386792661917765),(543,128452353245149422426865732),(558,1657386792527847503),(559,210015244394575),(579,2576101251243436660180920482004996),(582,12396716465226540220488),(585,900826588974825544),(586,1148549312122773662),(587,9187383865151929393302),(593,14757800630218675208210),(605,178125917454405),(607,1029994525652250587690699112473),(609,1540300897656692758),(621,1121500773102297254),(655,138553297944788),(656,42208100647482305233536249587660325032),(664,1585314902892421152),(681,1148521271623344298),(693,17780432595306561345418996226648489988),(696,1148550411634417830),(700,628944270603742663461372412029),(707,63475525441342227737323867837952131166),(741,102265051635863),(742,1135028616360984749),(753,195720250826797),(756,202317723713613),(757,15237506057474258165830),(763,139104127639708),(764,34156213174254881469030473),(765,138554573168874),(766,1071985916682657962),(767,138554371817629),(786,4605276765550311644441555680910001317462802438),(803,1603407919570575428),(804,8855274923878597517424),(807,5152326321881675633142842877763758),(812,15532464787827211018276),(813,1657386792527724585),(829,129758144315567),(831,235302065684530),(853,1607853793696514108),(854,1711436585126035509),(857,77682819034727140338393290),(858,128107132076229),(865,1080992568865448047),(869,1711496513744511068),(879,77380144857966262630260912),(881,14351864145614343290884),(882,9371950410921632088210),(883,14499438098204019703812),(884,1769969080590188548),(885,14647012050793696116740),(886,14794586003383372529668),(887,14794631044877875544068),(888,15089787958356128956422),(889,176480005619765),(890,71335294331400890976002211),(891,3481957),(892,3547457),(893,227055728476210),(895,22971214066318568870453252),(896,14315015698961427202052),(897,14499483139698522718212),(898,14610163604140780027908),(899,14794640053176776130566),(900,14942204997467551956996),(901,7600842277073078861864),(902,14351918195407746891782),(903,118478235595455469220659206),(904,14610172612439680614406),(905,15052948535398028034066),(906,233103042428978),(907,5),(909,3219733),(910,3252501),(912,2285845),(913,28317832031714857941190544562782150670487830790150),(916,8191340768108593004690),(917,3186971),(918,3219739),(919,17047691390),(921,231453774987314),(922,3219749),(923,3252517),(924,15532644931812305838116),(925,3350821),(926,14462490573459618586658),(927,3252519),(928,4612095880082298961945),(929,1338772745269375909803418336673796),(930,1148539963388158127),(931,3186987),(932,3219755),(934,2080894),(936,3350827),(940,11806479191216354689049),(941,3416373),(942,3449141),(943,1391674414445535273),(944,3547445),(945,2629943),(947,3449143),(948,2941239),(949,93998668357907540909416473),(950,3383611),(951,3416379),(953,3547451),(955,122106156644342787438133278),(956,1053948976305422442),(957,572017632728244265),(960,3023169),(962,1724912746170351648),(963,3383643),(965,3023205),(967,508967238213476393),(970,3449161),(971,3481929),(972,3187019),(973,3219787),(974,10441334570166161858626),(975,3318091),(977,945890769034245210116815806546),(979,209465488687166),(980,3514715),(981,3416411),(982,229254751731762),(983,3468402264857372975129),(985,3449175),(986,1144020968852832382),(987,136352462291090),(988,1135013769598091388),(989,873798394140835894),(990,116561252991122),(991,11363464596172608708628),(993,195720317820963),(995,3514721),(996,963876983758012502),(998,3416421),(999,3449189),(1000,999920078253678739),(1002,1896084169847906345),(1004,38387564232380472663433271),(1005,14056689230934203318292),(1006,3383659),(1007,3416427),(1009,3481963),(1011,74962256289192570508345469),(1012,1053962722549948575),(1015,616566079247609626062098907298),(1016,3481969),(1017,130857655943341),(1018,2810167),(1019,1058466322244468931),(1020,11806425146921314607145),(1021,169328750534697),(1022,100066833662009),(1023,589330793994154389098380648603),(1024,9298240007917838893258),(1025,1071983717927633042),(1026,1040435979809579158),(1028,14020381282763132608604),(1029,37782916629923850497703956),(1034,4685981960860928032809),(1035,4612194957624632320041),(1038,115461787773155301506555998),(1039,114912791191752),(1042,74962256325246108887744678),(1043,968378385838825619),(1044,65289853509026811628535944),(1045,1004420374849577106),(1047,1157557611157856458),(1049,9371950409822120460434),(1050,139652943757487),(1052,9372026984762097524950),(1053,115461271246282647860666462),(1054,37782326343122340314234922),(1056,195720318378052),(1057,107603031895715890569510980),(1058,1720477324451766366),(1060,208915598762043),(1061,67405695090315589963759774),(1062,113261375971486),(1064,1004404981955256466),(1066,109411956125732189210689610),(1070,210015244501051),(1071,1053962167961600093),(1072,1612358492768493606),(1074,1035950524204638402),(1075,1585318752055590937),(1076,1004420376862851223),(1078,104466155413658),(1079,76169337249752793627197594),(1080,1896069325300359218),(1081,1603350193397932105),(1083,1085498917607686291),(1084,209464213651524),(1085,208915598368813),(1088,126457461932231),(1100,106663500767381),(1107,11585118262331840045082),(1117,11364230276286700634171),(1128,1035927978377003071),(1130,1144046258962169919),(1137,76776087758510867306020924),(1139,14020606488585171869788),(1142,1144016572148334655),(1146,5152326321277028183824546329919556),(1149,628949711139100025438351196228),(1159,66499000716590270525923474),(1161,9408924974309382127772),(1169,139652608213087),(1171,7600896323567142273179),(1185,972895730301067417),(1186,9187564044324349452482),(1187,3121509),(1188,208915598639157),(1189,14462598659850004201478),(1190,1582191371073917402547305542893572),(1191,495455339551440964),(1192,986402131136774339),(1193,9408961005855381840073),(1194,208915598770229),(1195,208915598811189),(1196,1873567271356948535),(1197,1148538865957069002),(1198,1148547112361484495),(1199,121508518387863),(1200,1035945575865442501),(1201,1541626551262151142884897198227460),(1202,1062978719374139562),(1203,1612350796187099174),(1204,4237626170915343822404785250656909279457492996),(1205,3121521),(1206,139103053766828),(1207,8228234256806036603067),(1208,1148548761293119647),(1209,3481959),(1210,972895730032459922),(1211,1148557009375576286),(1212,7010609527555657932954),(1213,1067474072664383642),(1214,1148554810352320734),(1215,131404995747998),(1216,3121515),(1217,563010433742094389),(1218,1630371791967707210),(1219,1085496718316355754),(1220,1121523314097201315),(1221,1630365194897940522),(1222,1071985917487964323),(1223,1153058407294771353),(1224,2711877),(1225,195720318345252),(1226,3383655),(1227,4612100382032457539620),(1228,114857251139427585899315380),(1229,113262516822174),(1230,8228225251256720482498),(1231,71939609590682877617750162),(1232,66498779238544706291056787),(1233,195719982514212),(1234,208915598630972),(1235,1148538315932745878),(1236,3383679),(1237,1148544911861473449),(1238,64684541936385620895318171),(1239,1058467972921188506),(1240,209465488818238),(1241,1030031402612367521627907743794),(1242,210015244476475),(1243,170978017976361),(1244,3416445),(1245,1153061708514517182),(1246,1058466323385409690),(1247,208915598639163),(1248,572008833682415657),(1249,1603350194404778020),(1250,210015244378174),(1251,3137889),(1252,1071984270166909129),(1253,1153061707843354831),(1254,1153061707843297487),(1255,210015244443710),(1256,1148521271623344282),(1257,1071984270166646953),(1258,990912328102273181),(1259,196819494158374),(1260,196819964190790),(1261,4685981961960171487302),(1262,3121461),(1263,860289795624386711),(1265,37782326334113491792052260),(1266,1607853793696243765),(1267,1720444883556876367),(1268,986392784549527699),(1269,208915598811228),(1270,1711436585461309493),(1271,37783101322572609528234026),(1272,94905288805022433649508378),(1273,208915598811195),(1274,13208364209366475923529),(1275,13208364211565834723401),(1276,1085498367583789254),(1277,3383639),(1278,210015244501047),(1279,210015244443703),(1280,1144030866068373672),(1281,1148554810352296158),(1282,3137917),(1283,572025879401291831),(1284,210015244632119),(1285,1085495069049020623),(1286,828762948092846230),(1287,1040432681274646678),(1289,1121528261094211709),(1290,968391031162069145),(1291,8781695141206379839646),(1292,13208377722364716834889),(1293,1071984270166581411),(1294,1085495069048692899),(1295,70126220762173494508462216),(1296,38388006954229444257472567),(1297,486442639785631785),(1298,208915598762076),(1299,12618036868861838114889),(1301,11806479191216153337904),(1302,77380661380285835404099735),(1303,11437260579666835972118),(1304,1071986469458370723),(1305,584364524697841972512619298978),(1306,127248592919189501375848470),(1307,38387453335714659312222246),(1308,208915598762044),(1309,13208332681418425950249),(1310,11437247068318063804438),(1311,93694961019345754533543961),(1312,117571246064808974679588868),(1313,1071984270166581417),(1314,1058468521871622306),(1315,1657386792527667248),(1316,1657386792662171721),(1317,1035896640953155644),(1318,210015244632151),(1319,628949711139100016636217540676),(1320,1612358492768493638),(1321,70730278001249820706619546),(1322,130857723322411),(1323,70730351788226115544826010),(1324,70730351792736862132076738),(1325,999917878961954975),(1326,1044962120432017571),(1327,1071983718196240547),(1328,1121496923871953046),(1329,1720444884228071518),(1330,1612420071593664610),(1331,12987016785233059700809),(1332,1657386792662171689),(1333,1396185707164639270),(1334,193520355475481),(1335,1711436584052023349),(1336,9408974521053518610622),(1337,1414164371814653978),(1338,1612349146650828835),(1339,65289927183393321821347976),(1340,3449191),(1341,3137895),(1342,38386752472029849033523238),(1343,1585329197550370889),(1344,195728975347780),(1346,1616862092798517335),(1347,1603340847884443689),(1348,1387141674270367780),(1349,4612172461069388365874),(1350,1085498367852232860),(1351,3121505),(1352,563001636642324512),(1353,94905288791508336031121434),(1354,76170407160909068781322395),(1355,210564866080828),(1356,1616854396015837264),(1357,4685981960860928237641),(1358,37782326334113491792052265),(1359,3121511),(1360,210564866080821),(1361,4612194985665668808784),(1362,1711436585461579836),(1363,1540340484101881943),(1364,1148550411903025342),(1365,70730351788226115544768659),(1366,1711436585461702748),(1367,210562785706016),(1368,1585329197415997465),(1369,1603343596931948585),(1370,1612349146651091017),(1371,210015244632123),(1372,103371939272191993635856466),(1373,1053963822665654466),(1374,1148557009375518942),(1375,1153061708111864030),(1376,70730351788226115544473747),(1377,4612100383681657872406),(1378,1040453574143418569),(1379,188574767890526),(1380,1148557009912447198),(1381,1148520721598955670),(1382,11363464597822077575204),(1383,140203706269759),(1384,1582161660512826952449269436645382),(1385,1148557009174118621),(1386,9408974521053518610654),(1387,128656686538949),(1388,32644797429120939409686569),(1389,15705358435),(1390,999917328065355935),(1391,1148554259388391598),(1392,1153061706769293471),(1393,32644797429120389653872681),(1394,102266795630643),(1395,77380661380308926557708457),(1396,1153061708312830127),(1397,1153061708514156719),(1398,767598993546580010801077567526),(1399,1396172513293557801),(1400,596758434119163686108693807280),(1401,102266662002749),(1402,14056981996249688105033),(1403,8892402629444485013660),(1404,11585127268431583174682),(1405,1040435979876753577),(1406,4612194985665668710460),(1407,4612194985665668489257),(1408,196819964190758),(1409,119860995219539),(1410,563012083210747952),(1411,6789163017631221293095),(1412,1148548761561784510),(1413,1058450378654703779),(1414,1720444883825385566),(1415,9445854480257496055977),(1416,140202632265839),(1417,1148547113099706558),(1418,210564866211900),(1419,102266796671027),(1420,208915598770267),(1421,1071983718196175011),(1422,855787295844130979),(1423,60755311598650549368701076),(1425,116560313409685),(1426,12617996332615760011289),(1427,128657088454765),(1428,104466155388989),(1429,1711436585461702747),(1430,3121495),(1431,28412966809694825110355993),(1432,119860995530845),(1433,8523323606392395554974),(1434,1540282755714834502),(1435,1540300897656692806),(1436,93091900048575593386844185),(1437,1441184320110108703),(1438,16644915299),(1439,208915598319645),(1440,1067481766225600674),(1441,132507057873052),(1442,77077212341207866380173498),(1443,71938096872088344611627174),(1444,981901275522916439),(1445,15532428756830967447588),(1446,65289410679062857581273236),(1447,9408897943914786971846),(1448,1062978720179642575),(1449,14966595740),(1450,1071983719337287846),(1451,71032583247640517277892755),(1452,1135019818724262044),(1453,1135028616360861876),(1454,1441185969645985817),(1455,14094366432287129591914),(1456,279798931323641768027426439172),(1457,1071985916682657955),(1458,11806479189566885912624),(1459,8560293671679284551816),(1460,1148554259388358830),(1461,136354072600669),(1462,8781713157803979694253),(1463,11437260581316170539046),(1464,1540282755714834454),(1465,119861130461279),(1466,15436775523),(1467,228706942173243),(1468,136903559970902),(1469,106663500800151),(1470,163418362088262686699541282820),(1471,21103076649220553042591711637287256068),(1472,14056927925013391515689),(1473,13459975101205300746142956716715720708),(1474,3137857),(1475,12212086874558538317828),(1476,1080992566852010065),(1477,76775349875230528945955017),(1478,1585335794620014665),(1479,999917878961954969),(1480,999917329071923353),(1481,76171182126845786508001340),(1482,13577375657532561645641),(1483,14647124667723489001476),(1484,1085496718383702214),(1485,128657827389637),(1486,16913473660),(1487,2039932),(1488,5152356033651507408389866374332478),(1489,2072824),(1490,11031504262140027600902),(1491,2039860),(1492,131405465313438),(1493,124),(1494,65592158773412114627485842),(1495,1071986469458256035),(1496,7600900822769125843102),(1497,102266125508775),(1498,1085496718316462281),(1499,2629947),(1500,4612100382032457539625),(1501,4169446102448839639090),(1502,1121518367435841689),(1503,16644743292),(1504,98966449619093),(1505,1540282755445907475),(1506,9187478464378637303832),(1507,855785096552505507),(1508,37782326334113491792052244),(1509,1117021365884412015),(1510,209463274078240),(1511,1071983718196240559),(1512,120960977551519),(1513,12765570287405265018909),(1514,1441185969578876953),(1515,1441221703706779673),(1516,1724948480231120921),(1517,128106796474565),(1518,67405731997307390244651154),(1519,231454110531634),(1520,103371717906723775365963858),(1521,1121523315708190921),(1522,14462634706242028232770),(1523,1121527164602867913),(1524,10805821589),(1525,1711436583984914485),(1526,4612109407375264800821),(1527,943375599862390902384969048114),(1528,1243011640975335442),(1529,986394981894971547),(1530,3121463),(1531,7969822186296669437973),(1532,15532428756830967447572),(1533,4612109407373855465504),(1534,1715923141249335328),(1535,13624737989),(1536,4612194984565217656905),(1537,108211478923908318638039113),(1538,1720444884228071486),(1539,1607854893543809118),(1540,127008559980710),(1541,4685954936513512267817),(1542,117661368910023),(1543,74962256064002689709490283),(1544,14056842373115293614154),(1545,563012079788138537),(1546,10182859463005369966610),(1547,1085496718383702182),(1548,9408924976504311570578),(1549,70125667436420724566597785),(1550,8539203950212026318532644777803780),(1551,11363464596172608577555),(1552,860289795624386715),(1553,100065961246871),(1554,76776087785532469097693352),(1555,209463542431794),(1556,8855310942778535420013),(1557,209463274078233),(1558,4612172457770047938592),(1559,4612172457770047938585),(1560,1153061708111863998),(1561,230905831325756),(1562,1751954682080706564),(1563,1062978720179380399),(1564,208915598770235),(1565,12175256455500821782597),(1566,12175351037690066329669),(1567,117572721930475793989894150),(1568,71939609554645283163668642),(1569,136902218104978),(1570,1148547110146531482),(1571,7896044232045700833366),(1572,837769594772381754),(1573,13208364209366475989071),(1574,1058450378587496602),(1575,1148550411634155686),(1576,65289927061787335118192776),(1577,9482775010346799063275),(1578,13020446866),(1579,141303889133781),(1580,8781695141206178521257),(1581,1441184869865873447),(1582,69520245214843587771252886),(1583,3121473),(1584,8486331036854419472534),(1585,1148548761762881719),(1586,1148550411768807614),(1587,131954214576300),(1588,8191322751511396016295),(1589,1148547112294277310),(1590,1062978719441445071),(1591,1085497268340744399),(1592,188022595969046),(1594,1153061708312830135),(1595,1720444883825385534),(1596,67103500542394934978904210),(1597,76776087785532469634416786),(1598,631421359645211193615417008303),(1599,1630365194897940554),(1600,69521425950597087592202390),(1601,986407080079646870),(1602,1540287703517159497),(1603,1085498367583641769),(1604,117658147291287),(1605,1148557009375183023),(1606,1148547113099509926),(1607,4787228079226556281432398798028962),(1608,981897982089142466),(1609,64382716206256697879199880),(1610,1067481768373346498),(1611,995399983804268701),(1612,8855491124149307170868),(1613,851279295821291666),(1614,11437260579116945915942),(1615,1396149973036736550),(1616,11363685296194319745077),(1617,1040442028197167250),(1618,23891640325),(1619,132506654728361),(1620,990912328974459027),(1621,1062978718233223331),(1622,70125113957525223174881433),(1623,71939794188745597435625671),(1624,574473699433001613256558190728),(1625,534854781291855223646099546248),(1626,196271215050805),(1627,1878069771674411100),(1628,990912328102273171),(1629,1715905546915610656),(1630,14094393464882962882654),(1631,197370860912727),(1632,1896075923175522374),(1633,563012082405703748),(1634,208915598639181),(1635,195721459228708),(1636,986391685037899923),(1637,1058467972988494019),(1638,11806479191216153296941),(1639,68726724927529),(1640,855786744746107034),(1641,11363464596172743024660),(1642,210564866252853),(1643,999917329071677590),(1644,210015244476471),(1645,6641602579141110317219),(1646,210015244501023),(1647,25636626463),(1648,1711436585125765173),(1649,210015244574799),(1650,37782916625420250870333460),(1651,136351656124469),(1652,968374537346662553),(1653,1148520721666203814),(1654,1585336896212131920),(1655,1387177408398270500),(1656,959351393294139539),(1657,1116993324109840424),(1658,12214829110),(1659,1071983718733037726),(1660,1716011112648785982),(1661,136351656140851),(1662,71032472540147332377280711),(1663,8560329686730864517286),(1664,70124745022643199228035208),(1665,7822320315492702863515),(1666,70125667485961969869537416),(1667,1135020367473262716),(1668,999917878962151625),(1669,8855513644349823500479),(1670,1153061708111470767),(1671,1153061708111732943),(1672,5050889501158213557734320394002586),(1673,1135011022027194517),(1674,76170997456719427486965909),(1675,1071985916682657967),(1676,65289410679062857648423062),(1677,855785096552505513),(1678,1135029166586626245),(1679,16107839691),(1680,9298239999120672194769),(1681,855787295844196515),(1682,1040427732599865507),(1683,16711843964),(1684,195720318345284),(1685,1896067126008627270),(1686,113261375897751),(1687,8634112170970813104255),(1688,1441220604195168281),(1689,96720928577719852359196724),(1690,572025878461775931),(1691,572025879401316411),(1692,9298276034515497943100),(1693,70730351792736861527957666),(1694,855786745148817573),(1695,76169337240741745545003164),(1696,1071984270166974655),(1697,1630414673927848043),(1698,4686036005155968368732),(1699,1071984270166646959),(1700,986406526565646483),(1701,572025879535648827),(1702,9187514495933093601479),(1703,9187564047074940674239),(1704,97318457401512),(1705,122607896027295),(1706,571994493996662073095202496662),(1707,1121523313560445097),(1708,14027415752),(1709,77380144857966264442249416),(1710,860274950338150547),(1711,968380583385489559),(1712,1153061708514443471),(1713,1474612),(1714,88255385108873683681992741),(1715,120960977461407),(1716,65289927318509556979671187),(1717,72845197051658138817970329),(1718,986391685037899933),(1719,999919528363860122),(1720,1148544913472209071),(1721,1148547663123570861),(1722,1121527164602491046),(1723,7637866384454172639403),(1724,119860459299015),(1725,527423211087881405179851079816),(1726,779216205366214819),(1727,4685968447312394436646),(1728,631421661544606689548570247354),(1729,75264155603631956639121576),(1730,176480005750843),(1731,76775645036653652596768914),(1732,77380661222659848177696918),(1733,1387141674135920659),(1734,968378385771602073),(1735,65798368007487139863547262943834980356),(1736,121510733455532),(1737,77077913376038258524807326),(1738,8781695141206715383966),(1739,9408884439712907468966),(1740,8670956115124821655739),(1741,9445881488109351452819),(1742,855787295844180131),(1743,563010433741979690),(1744,208915598811227),(1745,76775312801574203954585758),(1746,963870384338944063),(1747,1396148323769294886),(1748,1153061707843092655),(1749,1058459173606678686),(1750,1148549312122437783),(1751,1148544910922014895),(1752,8781690628810659405990),(1753,229256563884123),(1754,72544109294885952004866184),(1755,9408974521053518479550),(1756,8523364145386782736542),(1757,71335294313373298058428578),(1758,999917328065290387),(1759,1144027566728003710),(1760,1040449724778561682),(1761,8892371083904719020190),(1762,8818588629354134683806),(1763,11806479191216153337888),(1764,1071986469458632899),(1765,7010591510957521100953),(1766,7010591510958125162646),(1767,1148531167764930743),(1768,855784546259771542),(1769,999917329072120009),(1770,94909827262577441050689562),(1771,14056698240332883968026),(1772,37782916638932699019886618),(1773,1144016572014461054),(1774,614076899398386931573699428514),(1775,999920078253678751),(1776,1085498917607686295),(1777,1053963273782206618),(1778,614090803668639489091644669978),(1779,102815747006615),(1780,8892402629446632571036),(1781,1071985918763180234),(1782,986391134141128853),(1784,14020642490993509113948),(1785,1144052858179518559),(1786,136353804181599),(1787,1720492717882990702),(1788,13135036635968764207157),(1790,76775645018614514136187005),(1792,999919527222878402),(1793,138554573144173),(1794,11364329358777843515516),(1795,1148531167496462499),(1796,128658297225315),(1797,534854176828936405283429826696),(1798,113262516879511),(1799,8191340768108928786603),(1800,631425591512845690772147912851),(1801,126035128660099134898192410),(1802,129758144225455),(1803,5152356033651507408373378666446916),(1804,76775645036653653402173598),(1806,136351656697919),(1807,42208100647481398465371063618968813744),(1808,9187478466035421986971),(1809,589330793994095836804391616658),(1810,1144052860462170342),(1811,1711499815500619836),(1812,107603696185707707914534980),(1813,338959955884130913937631179519365517476002),(1814,4612172441275964235802),(1815,233104854581307),(1816,7822257225510266093636),(1817,14020606488586916700220),(1818,67405731997299143102152851),(1819,990912328102264981),(1820,37782326455713980400181273),(1821,767598994579597709721581092926),(1822,117111814209694),(1823,9150512908747482087582),(1824,77380661281220939132428446),(1825,67405695090315592111341726),(1826,71031550027285117208395922),(1828,1062978718233223341),(1829,986401579770011795),(1830,77077249234685017944711326),(1831,9408902456310104449197),(1832,9298276034512546070696),(1833,131407344656581),(1834,136351657132089),(1835,1135007169977507899),(1836,77077655076579184211435710),(1837,116560446873659),(1838,103371644043211582743494738),(1839,855784546259722390),(1840,9408902456310238666908),(1841,5172598827662191161713734290989203),(1842,5030532812734094830307495147503768),(1843,9408893440865653530778),(1844,8670897547437199876254),(1845,9298276034515498934340),(1846,999917328065093787),(1847,139654621479007),(1848,8633913994994082898026),(1849,13577366650333441122352),(1850,1711470125062791260),(1851,64079710024115346157133883),(1852,8634067138823836876949),(1853,170982447480891),(1854,623996741834759924434511151172),(1855,136902621044930),(1856,1121524415823651010),(1857,7600900832114974679198),(1858,181),(1860,1058450378587398298),(1861,1711436585461702709),(1862,1035896640953155637),(1863,9298276034515498860612),(1865,5192928280499046461523265005584547)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2441123,get4 s2441123 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2441123 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x251402a80530b0d 0x184700852717a2 0x268c3e589a900c6 0xe7c74280790326) (w 0x1694035859700da 0x2c2d18bff1972 0xd40058b0b033e 0x32e47408c7a83b3)) (q (w 0x2c585819f12de 0x310a0ecc1d9006a 0x2c2c0cf81d90866 0x36620ecc0350016) (w 0x1a040ec84ff0886 0x7660cf800b006a 0xd02159c5a31cfd 0xc240cf83418d06))) (q (q (w 0x1eea0ecc1d90016 0x1b40358e2b1816 0x169465c87790f6a 0x1fb45ca406b8b2e) (w 0x210c2ce87cd0926 0x6c3da85dd18f6 0x32e41cf87790f72 0x26a440e43099736)) (q (w 0x293c48281cf0f96 0x23ec56d85a90762 0x11dc23d853f0b2a 0x82c10880570022) (w 0xacc1848b1d061a 0x4245e88527073e 0x253a0e7cb9b0a0a 0x1b3c2f083c10c06)))) (q (q (q (w 0x165c36c849300da 0x32d4421406d8b46 0x1f24036801b0bba 0x1e63bc80790f72) (w 0x150403c8d230021 0x32e45e881cf0a8a 0x7aa03cc39f1736 0x1a0403c8d3b1b3a)) (q (w 0x67c0058e85006a 0x1ac184407983b2 0x210a035cb9b0a4e 0x6c71385dd128e) (w 0x1ac2a087c900da 0x32e41cf87790f72 0x2d644a2406b9736 0x1e45cd85050212))) (q (q (w 0x7640058e85033e 0x26e47138e2880db 0x1aec40d88190f9e 0x73e56d88e30d86) (w 0x3a04293839f00da 0x67c03c81d9062e 0x7ae36c8aea80db 0x90c1da85a9034d)) (q (w 0x3a043478e930d06 0x1b42a2801103d6 0x67c742803500d6 0x7645cd8bd1062e) (w 0x27d2005c00b00f2 0x244449786c3150a 0x1ae492893511e6 0x2e0cf86810015))))) (q (q (q (q (w 0x67c005834109fd 0x31b433d80128017 0x1b7c02b406d97a2 0x234a03cc20704da) (w 0x11ec33a419f93fa 0x81c18641d988de 0xace14481d90026 0xc2602b83af0d19)) (q (w 0x16c408480350566 0xebc14480568567 0xaca1a0c90703b2 0x2f44036839f1cd6) (w 0xace00583990a0a 0xed60ec82350619 0x4c10382850491 0x39ac00c81a3076a))) (q (q (w 0xacc1d585a700ae 0x1b40848035073e 0x2c1cc850517a2 0xa1c03c8e7c8567) (w 0xe7c2d883410026 0x7640094341806a 0xcdc1868207046a 0xacc1a083ab00ae)) (q (w 0x2f440368109006a 0xace00583990a0a 0x9221a0c3b50025 0xed61a0828500f2) (w 0x18cc33a82630b29 0x68c1da83088887 0x8fc18443b58032 0xfc46b430983b2)))) (q (q (q (w 0x8fc35a8674807f 0xc24009863300ae 0x4242cd8035076a 0x2c1cc8bd10a0a) (w 0xd41da8b590566 0xe642828bd10212 0xc26159859b0016 0xd0600c83410435)) (q (w 0xd0403cc26100f1 0x9340ec4341861a 0x112422183b58026 0xc241a08337066a) (w 0xe5c01a82b30b36 0x1b4282810917a2 0x922159c00b0732 0x9d2184c20703c2))) (q (q (w 0x1b6c1594335837a 0x67c53188d48567 0x301c42043418d7e 0x380c49f8931126e) (w 0x1b4293839f0566 0x922159c00b0732 0x39ac184444384c6 0xebc2d880570506)) (q (w 0x241c31b839f075a 0x12ac076803e8613 0xc3419b82f5096a 0x16642cd8047075e) (w 0x6a413481c9120e 0x18dc5a983090b2a 0x15140098397006a 0x1b4159854117a2)))))) (q (q (q (q (q (w 0x2c1cc85050212 0xc264d585b2807f 0xfc48383ad0b56 0xe5c15985450026) (w 0xfe005839917a2 0xace45a81931139 0xcde134826d0b29 0x2e8c01f43af8436)) (q (w 0x38bc37b8840807f 0x23a449e89310bc2 0xe64036803f073e 0xb2201fcba30016) (w 0x1584499449385f2 0xe6401f84fe8aef 0x185c0cf403f8016 0xa4456c419f8d76))) (q (q (w 0x16ae68185048b0f 0x1ad62a281eb0025 0xed236fc683007d 0x16942a880690d1e) (w 0x1a1403c8d3e876b 0xed429f80130d1e 0x1ad42828109006a 0x154005839917a2)) (q (w 0xfc2d186df0772 0x2f7203cc03f0d02 0x1b7c1dc83b580a6 0x1e401f85a3002e) (w 0x15ca03cc00b0732 0x206c3e78e0315b6 0x1fbc70b839f197a 0x1ad61cb8019073e)))) (q (q (q (w 0x1b7e2d4859f11f5 0x734076859d008d 0xb2416380a7121e 0x1ad434a86970d0a) (w 0x1a0c5a98019002e 0x11ec29f85050212 0x149c1cc8bd10026 0xe7c009853f0dbe)) (q (w 0xb1a36fc39917a2 0x3b418680cb04d2 0x1a1426980a70686 0x11c02a86950d2e) (w 0x81c59447718772 0xeac2ce80571726 0x5c1cf87710757 0x1a42a88b53072e))) (q (q (w 0x1de603889088ee3 0x242c5d088d511a2 0x1e441768d1a8f23 0x1b7c34187710b3e) (w 0x1b401f8035073e 0x4245e880790a4e 0x1b7e00583990a0a 0x16bc3b8c68f1b51)) (q (w 0x25521d5c39f0756 0xfac56d8e0310f2 0xeac2d4859f174e 0x1b7c2a285410026) (w 0x1b401f8035073e 0x14140848bd100f2 0x19321d5c00b0732 0x2a6c46e43eb88f6))))) (q (q (q (q (w 0x46238e710c92 0x4a324ce031bb6 0x192236fc53f0a86 0x136c6fe46498d0a) (w 0x1ad4324859d039a 0x136e1cf833d0032 0x206417e87df1315 0x73c46f806b1742)) (q (w 0x2b6c3618cbd11ea 0x136c2d4859f1216 0xfac34186df067a 0x16aa035c527073e) (w 0x1a1461241cf80ca 0x73c2d4859d05fb 0xfc01a806b0d06 0x1e4005839900da))) (q (q (w 0x1a0c1dc406b8756 0x399c4288053039f 0x22741e488b4867b 0x1f4c3b088df1176) (w 0x1a1456d8e030ae6 0xcf41d685a90b3a 0x5c1cf83ab00d6 0x2c1cc806d007e)) (q (w 0xfc34084ff00f2 0xc52005c00b0732 0x21b46c8403f8416 0x12bc005406b89f2) (w 0x34e219ec90700f3 0x230449e88e90642 0xce619c89788757 0x73a1f5c2690885)))) (q (q (q (w 0xcf4005844f0b46 0x86c64b84da839f 0x167402888390c9e 0xee429280190b52) (w 0xd441a8079076e 0xcf40058527089e 0x110e19e8681039e 0x203c18788e71211)) (q (w 0x2b6c70185730dee 0xedc2ce80130cf6 0x1e4292813b0772 0x13dc2278509073e) (w 0xcf40e7800b09f2 0x110c2a38545006a 0x240c3c788b4876f 0x1a041db4443913a))) (q (q (w 0x113c1dc43b7867a 0xc3a1dcc0790016 0x25b226dc5250276 0xbf219cc4db0672) (w 0x134c69683390d02 0xfec1f885a90b3a 0x14fc2a180790772 0xd40e783b70a82)) (q (w 0xcf400584f9089e 0xec01b84d48017 0x73e72b88ea806b 0x23b217ec48b11dd) (w 0xfac0e64339869a 0xee619588c0876f 0x2e03c800b1a39 0x2e00586810679))))))) (q (q (q (q (q (q (w 0x1e6009810f0a0d 0xcf64948a511261 0x1d2a1f5c2430685 0x1542e643fb8dd6) (w 0x13562128012889f 0x1c3226dc42500c5 0x34b464045ab8c46 0x18b468b45cd8026)) (q (w 0x193e44084d68c93 0x18a35ace150c91 0x2418743cb8796 0x1114292400990da) (w 0xc3c2838d910276 0x1d8608887d110da 0x13fc084841f00ad 0x58c06f478f8a02))) (q (q (w 0x43c00847919c2a 0x423dac31504ea 0x35823dcc36906ce 0x136c4ad47bb8a8a) (w 0x1f2671a87d089b7 0x32e23e5cb2d1291 0x364428047d3885e 0x20e670e893e903b)) (q (w 0xd7a421c0ef1ba9 0xa4c180435f8f36 0x4bc283479b8642 0x135c1fa84d0909f) (w 0x1c4e003871290af 0xc22b4c5690afd 0x29cc51e8149010e 0xf3401d40878532)))) (q (q (q (w 0x350c27f48bb818e 0x1f7c4dc8a250a12 0x235626c84ce91a3 0x235246ec193198d) (w 0x294435d83bb0a4e 0x235630b87d71032 0x30ea471c3290709 0x8c40928461170e)) (q (w 0x191c51c89850872 0x206c3e78d45198e 0x1aec40c87df1372 0x23d62318c3a88c3) (w 0x23ee1cf8a810015 0x3332487c5111989 0x108c22a427b84f6 0x253e1078056928b))) (q (q (w 0xf3406383f70069 0x25be26784d107a2 0x2dfa246c7a50919 0x116c2bf47a5864a) (w 0x1c2e007870a88b7 0x12441d8851508a9 0x51a4bcc5f30846 0x4443db49a39b22)) (q (w 0xf142bf49e19956 0x1a2c48343c58c42 0x2a243ae81209423 0x218c41f88d71072) (w 0x8540074a2990fe 0x1d844de83150a86 0x28443464a4f8222 0x3246f0896e9503))))) (q (q (q (q (w 0xee4514496f90ae 0x25bc46b82d51182 0x22a42938e6f09b2 0x37a541c8c1127a) (w 0x25bc2a1853f0d6a 0x383c2e9496f89b2 0xd9c06f84290c56 0x37243db4a8586d2)) (q (w 0x21b440e4a9b96c6 0x18b406f8b0b821e 0x2a143b08a9b0c56 0x174c11a8520950b) (w 0x10a4315848f03b2 0x1bd462e41d98db6 0x7642a8816302c2 0x23a44b78a85106a))) (q (q (w 0xee416e89c11452 0x64c5408a83127a 0x16c450888a91182 0x148665a8a8683b3) (w 0x118435d8a7b0679 0x24c430b887f107e 0x23546fa44619252 0x24c4494861711a2)) (q (w 0x241c27684610a4e 0x7662d8893d03b2 0x762344c6891181 0x148446041d99746) (w 0x22a449489070d16 0x2e8c49e81d90bb2 0x1486084850683b3 0x10ac63786b500f1)))) (q (q (q (w 0x1d846ae800e8deb 0x25be21587f291ab 0x9260cc820d0491 0x10ac1ce8a651519) (w 0x28a631683f69383 0x42532c0191b75 0x1c02514cc6f1452 0x18c2174a7b83aa)) (q (w 0x216c4b488f09503 0x329430b861d10fa 0x1f3429385e111a2 0x2784283485b9372) (w 0x332412487b690fb 0x16ac35e4249841e 0x14e419287a50e02 0x188c67c45ab8a6e))) (q (q (w 0x23c63808b7f0e1a 0x24540d48cd71cc9 0x1ccc05584bd193e 0x339c0908a350ece) (w 0x235c12182911072 0xa2454286f50492 0x149c2d389a30bea 0x24f443f8863107e)) (q (w 0x384c40c44bd9182 0x14043d285ab01de 0x149c6f885090a22 0xa4c43f8863107e) (w 0x25a629b88c111d2 0x174156874f044d 0x2be43cd86230236 0xa4c190835d1442)))))) (q (q (q (q (q (w 0x220406287b693c3 0x26f40de81b9109a 0x62c07781ef0a0e 0x10416882ad024e) (w 0x2e4459c809902da 0x23c44f088d70232 0x21fc431883f0a4e 0xa4c19085b51252)) (q (w 0x14e429b8e6f0446 0x1db4406875d1022 0x144c47840c5900e 0x29e443989c1018a) (w 0x14e44b4880d0f9e 0x17d4144800b0a6e 0x218c41f822300a2 0x7642d388f710fe))) (q (q (w 0x23a446089290abe 0xd142ec8dd8818b 0xa1c10981ab1452 0x41c06f87b70c5a) (w 0x108c21480570206 0x207466584ff01de 0x23a414980c51b22 0x241c50888c1097a)) (q (w 0x24a42af852703b2 0x1f3c43940c5927a 0x170c19987e10e02 0x49e2f082551b3e) (w 0x5b62f1894703a9 0x174386874f024d 0x1af4233825b029e 0x1f5c40c833d10c2)))) (q (q (q (w 0x218c41f82fb10b6 0x185c2af88f710fe 0x49e498816d1252 0x1af4233835f082d) (w 0x1f8c4d4833d0b82 0x2034407880714f2 0xeac67083a70746 0x1a2c460812711d2)) (q (w 0x24c42f08617120e 0x23dc49e855f018a 0x13b4431887f1252 0x1e92062c1d90b4e) (w 0x63c182412790f6 0x366468a85fc8357 0x27545a141ef896e 0x1412109c00b17fe))) (q (q (w 0x10ac4e081090a32 0x62c4cd8bb084b7 0x17644d189930a86 0x2bdc2e8842900a2) (w 0x28a2199c217131a 0xcf6744865d021e 0x2d0c2158d9113a9 0x2d8c54d87b70bea)) (q (w 0x33c427581ee86bf 0x32e40b0868b0846 0x20d46c887c90426 0x4443b08a4f10da) (w 0x1afc301834506be 0x3140ec85a70d76 0xc5c12441ef920e 0x364435485f50512))))) (q (q (q (q (w 0x17644aa42138a12 0xa1c3458e1f1182 0x26f471f84230516 0x1edc0888ca91972) (w 0x96c10985a70666 0x206c53c87cf11f6 0x20644dc89290abe 0x764483893d03de)) (q (w 0x37c0b18dde8493 0x84c124862b0c5a 0x29e43e788fb04b6 0x26e4494855f1036) (w 0x241c49e81ef1032 0xcf41af424983b2 0x96c1248a4f0f6e 0x206c53c87cf11f6))) (q (q (w 0x241c494855f03de 0x1f2441a87d08493 0x1c340bc813f0f6e 0x75438287010dd6) (w 0x2304311849d167e 0x1a2c6018a27077a 0x96c1098249122a 0x29e44dc88fb10e6)) (q (w 0x206c40c87cf0f66 0x218c41f890703de 0x24a42af83bf10fe 0x169c47b80c5127a) (w 0x21cc09341ef83b2 0x80a093c7cd1372 0x3f42518059000a 0x229c3cd87330116)))) (q (q (q (w 0x2302002c7310526 0x1d3c00282138d16 0x21ec19287090dde 0x26e43b7812710e6) (w 0x217440d88190f9e 0x241c2da84ed0972 0xefc43f8863107e 0x31449e89290abe)) (q (w 0x23a40ec85a711ee 0x524453400583de 0x188c38188c11296 0x131c43d83250d16) (w 0x1dbc09388731806 0x1f3c3d98a791372 0xf0442e881b1032 0x7bc4748005122a))) (q (q (w 0x23dc49e855f077e 0x20fc431887f1252 0x3140ec85a7120e 0x14230893c800b) (w 0x1572002c4ed018a 0x12039c07300de 0x18b45b640059746 0xa4c37d40c59686)) (q (w 0x526135830e824f 0x24fa0eccd6d0212 0x6741174005800a 0x207c2e9419d8416) (w 0x21404d41ef8cea 0x9263bc89048417 0x268a002c0051c49 0x294201425b8fe6)))))))) (q (q (q (q (q (q (q (w 0x2adc50488c6864b 0x165d180048667 0x31da19ec11100c5 0x93c32b43ab8f0a) (w 0x25cc3f886111602 0xefe00787bc849f 0x87220bc5410d99 0x1b2230c6cf0f76)) (q (w 0x18a4366406d8856 0x86610c811288cf 0x364427b8e4f01bd 0x8ba251c5470a8a) (w 0x139403b44bd8412 0x41c05084b7027a 0x25e403084bd00ae 0x12f410481e08bc7))) (q (q (w 0x38404941e18cda 0x28425b813d09d6 0x1840f08057020e 0xdb45b1806081c3) (w 0x12f61a28c6483c3 0x240a2fec8570c9d 0x141a32ec8df1092 0x15040af815b0bfa)) (q (w 0x1eec63286370b9a 0x295a382c541082e 0x38323bcc9270026 0x215c3dd8c650c6e) (w 0x1fec44e4785882e 0x133c6318bac8f4b 0x30f42e345fd8bfa 0x1c040fd87990b86)))) (q (q (q (w 0xc5c0928231061a 0x178466380230872 0x8e51286471472 0x4962a087850e09) (w 0x362221cc36b18c9 0x210a382c36b145a 0x2c24280868b068a 0x12f46ea47858a82)) (q (w 0x12f6280868b01de 0x169c345833f01c1 0x19ac333800b128a 0x22a43fd821281c3) (w 0x2b7c51480e10f33 0x1e1425e85470d92 0x1dbc4df850900da 0x24f418d89b90eb6))) (q (q (w 0x12f6333862911d2 0x134446b80ab1479 0xa4c44884dd1722 0x84c3be876517aa) (w 0x23a458483450f0b 0xfea3f0c0050c52 0x1f439982030936 0x2ebc3db880d0302)) (q (w 0x66c6f8883d0446 0x218c41f85091b22 0x230414983451262 0x385406f407d91d2) (w 0x25144ae85010ffe 0x1a2c03e418180da 0xf0455a89d704ba 0x24542af85a711ee))))) (q (q (q (q (w 0xdcc1b880de80fb 0x22a46378aef11ae 0x23a4494818100fa 0x1d94005866b0c52) (w 0x1425e87e10fae 0x2aa449e89310cce 0x38203ec0051262 0x9d41048d9114ca)) (q (w 0x23dc1e089d70352 0x245433686670b4e 0x128c03685e281c3 0x28a4005833f0346) (w 0x16c434586670a8e 0x1b2456f8a2901c2 0x1f5c03e85470a82 0x18a44948667097a))) (q (q (w 0x1e4203ec0051262 0x24f44dc8c390bb2 0x1c02070c0050a8a 0x1b8c5b289930456) (w 0x45c0d782b70dee 0x275c263849d1c5e 0xef42ec8b43171a 0x23dc0f783c1144e)) (q (w 0x1f5c57788a90b4e 0x1d943be87b10f82 0x99413588d701c2 0x21fc431883f06e2) (w 0x2454314893d1252 0x2b7c2a28527024a 0x176452a40e1800a 0x26e43b78c390602)))) (q (q (q (w 0x38436741818636 0x24c4314807d08ce 0x23a203ec8e9000a 0x1436483450f0a) (w 0x1cfc6c78dd481c3 0x20fc15a81b30d16 0xd14474887f10c6 0x1cdc6c741af83a6)) (q (w 0xa6404383031aca 0x364411181af11ae 0xc6c43f8863107e 0x6be1a288e9127a) (w 0x6bc280868b1085 0x275c30d86190f86 0xf044fb83a70746 0x23a418d85a711ee))) (q (q (w 0xd1449e8cc70bc2 0x3843cc81af922a 0x292c49480050d92 0x29e43b3875d1372) (w 0x20343e788070eda 0x24f4474831b1472 0xbc3a140e180fa 0x186424e87c303df)) (q (w 0xe8c51389d7098e 0x169c47b83c113ee 0x21fc431883f03a6 0x92c3cc8203922a) (w 0x2c24632852715be 0x24a4002866101c2 0x1ecc3ae8a4b0bc2 0x28e440687cf14f2)))))) (q (q (q (q (q (w 0x1f449e88e90636 0x1d9c3e781ae81c3 0x1eec06f41af94f2 0xade1b983710457) (w 0x7f40d785270405 0xa6457783011152 0xc6c1a282b711ae 0x1f3c49e85e111d2)) (q (w 0x6be53c87b30ece 0x1b3a15bcaef11ad 0x319456f84a38c6e 0x1db40708125035e) (w 0x292c51c880d100e 0xc6c494800500fa 0x1f648388e9127a 0x2b8a070cb4318dd))) (q (q (w 0x119a0d7c2990642 0x2e8c03e44678dae 0x10a437a887c80fb 0x13fc44085fc897b) (w 0x50c01845e38fa2 0x327c1c282a900fe 0x23041dc8ce71586 0x17f646b887f107e)) (q (w 0xe8c34588c10522 0x1d743b386f90c8e 0x289440688130f9e 0x374c47b85e30a12) (w 0x115c46b8929000a 0x1be434585fc8bc7 0x204c24d875d0ece 0x14245128a8b101a)))) (q (q (q (w 0x2b622fec5e10abe 0x23041dc88a919ce 0x15c117819d0332 0x424183830b0836) (w 0x1f4428084ff09b6 0x115c1a284390bfa 0x199c25e89310bc2 0x6761b6836f01be)) (q (w 0x24540ce82910425 0x24a425e89310bc6 0xd1421c88d7127a 0xdb41b780df0c6a) (w 0x241c333800500fa 0x84e214825a833b 0x10a4070884f12b9 0x37c0ce87ba84b7))) (q (q (w 0x1403e836d06de 0x10e6660880c833b 0x1f344dc87df0045 0x140ce8c648047) (w 0xd7c0358432833b 0xd7e56f863706da 0x10ce35a866715d5 0x29e43ea82031151)) (q (w 0x34e440687cf0f66 0x24a446083b912aa 0x284449e89310bc2 0x10cc12585410a4e) (w 0x1403e819d15be 0xdb41b7822a833b 0x322a101c6d70da2 0x6741018adf06da))))) (q (q (q (q (w 0x141a03ec00500fa 0x4a4493419d888a 0x18dc166420382a2 0xdbc3b0805e8457) (w 0x2bbc3b48a3a8867 0xadc49444bd8782 0x178e22984fe856f 0x1b4a2fec07d0dc1)) (q (w 0x108c6f5466182b6 0x3c0088c288deb 0x1da621488008e6f 0x17f62fe86cd0009) (w 0x1823c2c56710a9 0x36da3c8c3f71cc6 0x1114280479986e6 0x1f860488ac10a0e))) (q (q (w 0x192a3f9c4791b01 0x192a421c06700ca 0xfdc10c464b88ea 0x359c2e884231cc6) (w 0x1acc2808ccb12ba 0x1b3436986b10d5e 0x181463f4219800a 0x109408985068d5f)) (q (w 0x1b4a212c067002e 0x19c09546b186e2 0x1abe35789008257 0x10ba359c171111d) (w 0x1844582484988ea 0x22c1fd461184f2 0x1ccc0be8227071e 0xa641a383030602)))) (q (q (q (w 0xc0e431883f11ae 0xc6c61c83471bad 0x213e46b83fb8532 0x17f242acad30009) (w 0xa5c6ec42198432 0x1c0cb834b01e2 0x1e8439d804b0de2 0x10dc1c684591876)) (q (w 0x7fc4e186550f0a 0x9f43e787f10fc6 0x203c69c89ef0c22 0x30e418d8b05101a) (w 0x21fc431883f127a 0x176c49486050abe 0x1f743f540f19262 0x86442a80f0832f))) (q (q (w 0x24dc47485ad03a6 0x1a221a5c4ed00fa 0x1e143f2877314e6 0x140427f80ef081a) (w 0x24c42ed89290696 0x74c10c80f1159e 0x23a427689370b5a 0xc0a10cc00500fa)) (q (w 0x1db44e185730f32 0x203440386110f9e 0x24f42f38c390636 0x157c03e88e9126e) (w 0x18fc06f85b51252 0x2e8c10c80050c82 0x74c5d180f0800b 0x13b449b88e90b5a))))))) (q (q (q (q (q (q (w 0x141a002c07d000a 0x342a078c4ff12be 0x86636686d10fe6 0x23bc46584bd1139) (w 0x240456d88df0607 0x373c1df434b91fa 0xd2c1b9821d077f 0x1eec09285a50b46)) (q (w 0x1b6436686370da2 0x4960028683000a 0xd2e48186171215 0x10de267888101e1) (w 0x242c1a585e11a95 0x49448488df1206 0x32fc4fa41259202 0x143418124897b))) (q (q (w 0x2d7c30b8df6824b 0x10de21b84d08bfb 0x280c2d286851401 0x12092c005024a) (w 0x60c01c46898d0a 0x1434181248de3 0x62c01e8b06824b 0x270c1f689d7148e)) (q (w 0x1f3c3ca8a790fe2 0xf0461c880d101e 0x2414477848b0bce 0x10dc34d8218807b) (w 0x18c192473b800a 0x1843bc43258076 0x242a3cac05f00c6 0x114c30042498492)))) (q (q (q (w 0x1f7616a88168f43 0x237a3f2c1250491 0x242401ec8fd007a 0x237a2d7c5af05da) (w 0x16a43f5c9051cee 0x16be2d789090fe7 0x343468783730b99 0x1cec21b869b0da2)) (q (w 0xdc45e3473b800a 0x10c469680350d3a 0x32426783d1079a 0x1cec42b84df018e) (w 0x1a2409285af000a 0xae201ac7e5000a 0x20408d83a3074e 0x2034718873919ca))) (q (q (w 0x23bc4ab82d307f6 0x21d442988b51196 0xc6c2f38b171062 0x49448288df0abe) (w 0xae648480350d12 0x22d444e81af1195 0x24142f381af91be 0x2bb22d7c0050b52)) (q (w 0x230c16a81ad136e 0x16bc47588ab11b2 0x49400282b90b52 0xd63448035162e) (w 0x1c4a043c347010d 0x1a0c01a4125831e 0x3c7054035800a 0xd448041ad9a5a))))) (q (q (q (q (w 0x205201ac0050d06 0x212428342b98bb6 0x1be45ea42d5802e 0x1434080348b5f) (w 0x23f42af8302800b 0x14cc69a403591be 0xc0e484890b11fa 0x22d473a8c5f17ad)) (q (w 0x1a26484890b1116 0xc0e284830311bd 0xc0c271868911bd 0x1a22389c6850a12) (w 0x142446f8a0105e6 0x1a1438980050d42 0x45a686888e27 0x149409c813511be))) (q (q (w 0x10dc26880f1088a 0xc0c34286910d26 0x2172181c7130a12 0x17bc40c88130b56) (w 0x37643b787730bda 0xd3428080ef13e2 0x21d442988b50526 0x1a1418188df1062)) (q (w 0x26ca181c9091216 0xc0c48045ab85a6 0x1a265fc81208607 0x10c68e8d210815) (w 0x138c21b871389ce 0x924480473b800a 0x14c2228c788493 0x3c00987291092)))) (q (q (q (w 0x1f8c4c289028ee7 0x141c206865d101e 0x1b445cf877302b6 0x180c50186d90f76) (w 0xc0e181897d0c6e 0x56c0af864f0a0d 0x156a327c4df0b9a 0x1b9c59d8b610e1e)) (q (w 0xc7c0b88195031e 0x126c24e82df16ba 0x1f1c37c888b1386 0x1c4c3e7875d0e66) (w 0xf440688111026 0x157c4ab82930c22 0x22d448287eb0636 0x20c443a885311fa))) (q (q (w 0x2404181800511be 0x4961c781248e27 0xb7c60f89c30ae6 0x222c3e7875d0e66) (w 0x255c149873b101a 0x1fac18d85e70abe 0x20c442988b5120a 0x12e418184ed11be)) (q (w 0x222a1c7c9010e26 0xbcc4098e5b0b5e 0x24143f5895705da 0x24042d7c8df116a) (w 0x2e7c3428303071e 0xa6416d8a3e8607 0x222c3ac8763071f 0x222c16d88fd1196)))))) (q (q (q (q (q (w 0x221a389ce5b1196 0x4d40b2473b868e 0x1d6609586d2826b 0x38247198127100d) (w 0x273a3f2c8b50636 0x222c1a68bd7170a 0x205647e890b116a 0x201c4d485fd1215)) (q (w 0x205e2b38c268bfb 0x212616982db1109 0x290242ac2f30d41 0x2bd4719485b893a) (w 0x193a43dc9051206 0x1b3436887bb0c6e 0x23c60b883aa90fb 0x23ee5ea876307dd))) (q (q (w 0x137c26888bb099d 0x222c1c788ca9177 0x353426b494591fa 0x1a04181495f89a2) (w 0x25a66138e748607 0x2c324b9c0810609 0x188c36049b38a66 0x5a42ab46c186aa)) (q (w 0xe6464849b78a6a 0x26f621a8c3a8733 0x26724e0c0691aed 0x10d447a499d88ee) (w 0xce617d833891eb 0x39324eac4dd1ad1 0x66c66549e182c6 0x27c61498a928337)))) (q (q (q (w 0x3120f0c64103c1 0xa4c67240c580a2 0x280e2cc8d9293ef 0x39e2504c5411689) (w 0x151412d4a218962 0x1cde009873684b7 0x31f211cc0650471 0x7437f4a2d8c8a)) (q (w 0x1bfe03289ac803b 0xc9241ec2931079 0x44446a4325804a 0xd0635b834091ab) (w 0x175c70a84471af1 0x266c2ca8cf704d6 0x30c44e686cd0a96 0x8e24d6c639082e))) (q (q (w 0xdc4516423982c6 0x76037801c945b 0x35ea037c5431095 0xc0c483484b8086) (w 0xd1411586ce946b 0x251444582ed16ba 0x5ec3a1422b8db2 0x331c30c825d010e)) (q (w 0x23bc1e08ab513ae 0x127444e822b131e 0x214c48187fb0936 0xc6c43a88fd1062) (w 0x1ccc37c876d0db2 0x1f3c3ae876714f2 0x197440688071026 0x21e2a285470526))))) (q (q (q (q (w 0x21e04385fd0cb9 0x18a46868461077d 0x1ec4c781ae8457 0x6be33886770bb2) (w 0x6bc2d285a30069 0x8ac389837504ca 0xa8c36c86290d9e 0xd604385450a8e)) (q (w 0x11cc07e813f0aa1 0x3bc38085050e56 0x1dbc24e88a70452 0x206c40c87331372) (w 0xd34284843d0a26 0x20c469a885d1a6e 0x13b4485887511fa 0xd4043c2930a4e))) (q (q (w 0x2d842ad403591be 0xb7c0b8831f1676 0x6be42988311116 0x216c3c484bb0ae5) (w 0x1f8c3c289ef03fe 0x203c2ee86050f9e 0x38cc43d8903101a 0x2414151831b0fca)) (q (w 0x8a6429883111fa 0x1f1c37c8195035d 0x204440987390eba 0x255c2f38611101a) (w 0xc6c293888b05be 0x32bc22680a4835f 0xe7c36284070816 0x1fcc273898f0086)))) (q (q (q (w 0x1fac2f3803d1c62 0x8a40d789050b5e 0x151401a82a3120a 0x28d469388df010e) (w 0xf63028902806b 0x2a24154818f16f9 0x443de408785a6 0x8a616f8886835f)) (q (w 0x15440b08157092d 0x139c02185a916ce 0xc7e36c84a28457 0x6be0078013035d) (w 0x19c201ac0351201 0xd203dc67700f6 0x169442a403596ea 0xd601a8906877f))) (q (q (w 0xc7a226c2eb1b99 0x30ac4df446186e2 0x16965478a7e8947 0xd64838035174d) (w 0x7e40fa826303a1 0x1b441b781ae83a3 0x6ba2d7c6d903d6 0x1b643dd85af0a8e)) (q (w 0x27fa2d7c03503d6 0x2424465890b1542 0x85c02f45fd91fa 0x6410d46778856) (w 0x235433bc677085e 0x113c29283130272 0x1404283844516b6 0x1ad2362c065021e))))))))) (q (q (q (q (q (q (q (q (w 0x22b42bc8ad90bb2 0xb4c148832b125a 0x4cc0ec472b91b6 0x2d6c0ec474382e6) (w 0x1ad42fa8b43028e 0x29344688818828f 0x766480834b1206 0x6bc0a3890911fa)) (q (w 0x16bc01a86c51216 0x24c33b47e58d02 0x14141a18053026e 0x58c5ad831510da) (w 0x20d41bf815d02c2 0x1a0401a87e50aa2 0xa4454546778b5e 0x10a429080e08fcb))) (q (q (w 0x185c20689828a43 0x1fae284890309fe 0x148448581d91211 0x1a042d78677006a) (w 0x281451c41d991fa 0x240c1958a4d0fe7 0x215648489010696 0x24243d3c7a712a9)) (q (w 0x14145ad830f068a 0x38463781090bb2 0x11cc293803510aa 0x16bc0ec86771216) (w 0x38647e8681174e 0x1aec1a2860316c5 0x1d7404341d98d7e 0xb2468882ce8b5f)))) (q (q (q (w 0x21b468980928cef 0x183c388485586fe 0x127401986eb0afe 0xa4400687330936) (w 0x1b1243dca790ece 0x240a4ffcd2d0a8e 0x6f44b389ff18d6 0xbb467582c90352)) (q (w 0x63c43d88cb06d6 0x29e43ea89c3113a 0x18444ab880d0f9e 0x157c42988751062) (w 0x1e8243dc5e70656 0x21ec48249ff889e 0x38401a88fd1202 0xd648480e10492))) (q (q (w 0x8540f0842b0bad 0x10ac03c40e18c82 0x1942a3843303c3 0x311243dc10f1d12) (w 0x21ea070c0e10222 0xd445a4a0586de 0x28d613c8656806b 0x286201ac6810069)) (q (w 0x2866302848b1532 0x28ee2898511078d 0xf1c0b485350ab5 0x20c447782fd148e) (w 0x1b4251ec85310ea 0x29062a38a3f86de 0x15fa52ac1090629 0x15a21c8c3c30722))))) (q (q (q (q (w 0x9e41c345698786 0x21b410d4279869e 0x2be05784c494af 0x21346968acb04a5) (w 0x299627d831084a7 0x1e8630087a112f5 0x3840088e0710f5 0x22ac3bd88d892f7)) (q (w 0x22723bdc92b1282 0x241448589030572 0x25040d0877a9507 0xd634280348343) (w 0xb2a3bdca651c91 0xb2a532c0370072 0x1ee46304a859336 0x304177831d0a7e))) (q (q (w 0xd9c0374a8f977a 0x1be2718bbd063a 0x1e82506c0c11419 0x91c1a14a93848e) (w 0x32a54dc30d1533 0x2a862688d090d8a 0x2aa6267888109fd 0x69a560c245034d)) (q (w 0x1a0412442438486 0x2b2e61185069587 0x2b3e26784d10736 0x2a2478c35311e1) (w 0xd9c049830f026e 0x2b4e0888a8f018e 0x271e2ad89c71619 0x2252517c2d3145d)))) (q (q (q (w 0x346a571c2d305b2 0x150c7214aed86ce 0x110c4824aef8a7e 0x132c4268a608887) (w 0x156a265c53f0a86 0x271a359c6b31712 0xbb4587484d82e2 0x34243f08aa0938f)) (q (w 0x2aec28047e189a2 0x2aee6118aa18a0e 0x232a517ca2f1169 0x1b7257ac88b05b6) (w 0x2924c7c98f0d02 0x112620484070892 0x134456783d11575 0x62c0f94abb899e))) (q (q (w 0x22d419580d6959f 0x1ba06bc88b1212 0x132a037c2ed141a 0x1732265c2ed15da) (w 0x2bba290c5210d8a 0x132e1768aed0996 0xda44cd811107ad 0x257c16481b90a0e)) (q (w 0x132c1768a6109ae 0x3642438a5087af 0xeac0b68d45090a 0x1fac61687270fae) (w 0x178446882df0656 0x222c477890902e2 0x20c443a89030696 0x132c2908ba700de)))))) (q (q (q (q (q (w 0xbb457686810d0a 0xd41eb80ab1586 0x6940e8406f9202 0x6960a3852081b3) (w 0x1ad40e8c5d90f4d 0x232c48481af06a6 0x149c29f85430757 0xd45d381a5090b)) (q (w 0xcac47844878d02 0x232c48488b515ea 0x148648089031116 0xd4c14882d317dd) (w 0x232c484832b1472 0x14842718ba71206 0x2b0c3408035090e 0x3884283406f80de))) (q (q (w 0x14862f08902890f 0x1a1403745cd8d4e 0x324696406f9216 0x132c1eb8aed1a12) (w 0x34b21ebc4df05da 0x51c68484d10d8a 0x2e9c1eb8485028f 0x1bc26f86850d02)) (q (w 0x35a265c0351586 0x2404465819f06a6 0xa1c0db8d6a81af 0xf3405d8d2d12ea) (w 0x133c26882f30d8a 0x137c34287e11a12 0x37b4053419f8d02 0x125c07682690176)))) (q (q (q (w 0x6b414387431ad6 0x137c34282f30086 0x149c29f854301ae 0x132c34083d7033e) (w 0xd4561806f0d0a 0xd9c324406f9216 0x3c34c8a64814f 0x29c57786df0022)) (q (w 0xd40d2853f0a86 0x307205dc6850d02 0x21d4429888b0566 0x20343428ba71062) (w 0x2e9c19588ef0b9a 0x2a3c05d86811212 0x2ee0378ac3006a 0xeac06bc72b1b7d))) (q (q (w 0x694293853f0a86 0x34bc48540ed9212 0x2e9c34280bb01da 0x1bc56180350d02) (w 0x3b60a483128177 0x29e0538aef028d 0x3a0c0148d3d034d 0x22ec68486c50f72)) (q (w 0xa6342868109be 0x34144ba84cd1cbd 0x24cc42688928293 0x2c34481419f9256) (w 0x69640389a91202 0x67c0d2832b0b99 0x25047468934833f 0x10241cf847f033e))))) (q (q (q (q (w 0x2b4c0a483cd080e 0xa42938aef06ce 0x1bc5478045014e 0x2ec2d1803509be) (w 0x1a043428ba71586 0x68469785788053 0x137c0378ac3028e 0x1a0434280350176)) (q (w 0x35c4a040a78052 0x2ec2428d2e8177 0xa4053853f0a86 0x1bc3408ba70d0a) (w 0xc72014cac3006a 0x6f40fb406f950a 0xdec16640a7850e 0x24240e88e148177))) (q (q (w 0x35e1a280bb1216 0x242c48481a50cb9 0x2ec0de82c701ae 0x150c29f852705da) (w 0x2e9c01a80290606 0xbbc03740bb8d02 0x2ec500406f8182 0x174205dc6850052)) (q (w 0x1e6c3de81fb10ee 0x237c514806d0672 0x255473a85d90a12 0x242a036c9b90ede) (w 0x1b440c80d7908a 0x26a406b406d9212 0x197448440d7900e 0x2b0c03680d7028f)))) (q (q (q (w 0x1a0405d8ba70a86 0xa418185270d0a 0xdc26b4029806a 0xd2c480406d8076) (w 0x35e23a84868177 0x210a0a4c0670d89 0x19c4b8836f10f6 0x25fc06b864e833f)) (q (w 0x105c368836d06d6 0x1a04024819f0d22 0x390436840498a82 0x1240a486d910fa) (w 0x150418186810d0a 0x782014c0350052 0x17a01ac06500ce 0xd408787611d12))) (q (q (w 0xa441698bc8806b 0x81c3c780608093 0xc4a06bc7d10422 0xc320d0c23b1532) (w 0x6961268235047e 0xfaa0d6cb150d7d 0xae449941d194aa 0x7864a089391156)) (q (w 0x3322103c5670b85 0x8fc54a42cd8476 0xc0e3da830d062a 0x2bb2189c4710801) (w 0xbcc656434b85da 0x2124114437b8b52 0x163c23c85908453 0x11d4238858c8757))))))) (q (q (q (q (q (q (w 0x16445d4858c879b 0x17dc107877a87af 0x146c19d896d0a3a 0x2414303890a8677) (w 0x365220bc4431206 0x163c0e281870766 0x11e630389028767 0xf7c4cf863d035d)) (q (w 0x121e6e2899e890b 0xec5b1863d0021 0x332c242859d090e 0x125e3b08029006a) (w 0x132e2cf81bf0b21 0x16442c682710c99 0x30dc00984848a37 0x14763b08029006a))) (q (q (w 0x121a2bcc5fd1169 0x30dc00980110076 0x105a243c761006a 0x2ccc6c3839b0996) (w 0x386406b830d07d6 0x1d84014849709fe 0x1a1436280090212 0x35d420b44978d02)) (q (w 0xc3470c826904da 0x125c4ff8b5b0a3a 0x1a0434286c50052 0x146c1088ca28997) (w 0x2d6c243830d1c32 0x132c2ce849713fe 0x1a0434287610d8a 0x2d8c03144978052)))) (q (q (q (w 0x132e3e8863b1996 0x1a403384d509fd 0x1ccc2b089028a3b 0x2d4419d89fe8b47) (w 0x11c44c484168677 0x132c28e84ff00c6 0x1a1434087610052 0x167c20b44cb892e)) (q (w 0xc3410d81870756 0x132c19d844f16b6 0x1a401486810d0a 0xf3427f433b892e) (w 0x36641f58b32892f 0x1f44665842300da 0x1404084810f09fe 0x133c34a851a8997))) (q (q (w 0xc341f58b331b82 0x43c2658e1901ae 0x140434286810212 0x297c03640d78fa2) (w 0xf7428e84751c42 0x1f4427f850101ae 0x4c008806c81af 0xd63b08035186e)) (q (w 0x111429283af192d 0x113c6c38dc1073a 0x2d6c6918e18875f 0xd41d786850d8a) (w 0x1d8468e80d713fe 0xd6014833b0d02 0x138c065869514b9 0x2d4426784d7075e))))) (q (q (q (q (w 0x347401a806707ba 0x35c340876113fe 0x254201ac0290676 0x361c68e80d787b2) (w 0x2d6c188433b8052 0x86c08786850623 0x16442c686331752 0x1a0422780290b2e)) (q (w 0x200c08489ae875f 0x1d8424386271686 0xf5c1cd803a890f 0x132e27f8501021e) (w 0x147601c803b0b21 0x98c229844b0ce5 0x18cc084858f0a4a 0xebc1cd80790a0e))) (q (q (w 0x165c243851d0996 0x1e634087610052 0x33e067817702c9 0x44004c10f0011) (w 0x165c03cc079143a 0x1a1454c41778052 0x4242cb81a515e2 0x6ec0c38b1d062a)) (q (w 0x285c2c683d900c6 0x19c03486310756 0x1d84014859702ee 0x1e20bbc0350d02) (w 0xd42cb81771416 0x9bc2ca40358052 0x5de139864c80f3 0xf5c4cd897f0b1d)))) (q (q (q (w 0x9cc342814884e7 0x1a0401a80290293 0x112e0368484875f 0x385409c88d500be) (w 0x111421589ff0a4a 0x1a0401a85070a02 0x259209cc0290b3a 0xc2c2258ccb13fe)) (q (w 0xd409c810f0222 0x4e6014859d0d02 0x4e42cf8685082d 0x1b1209cc029075e) (w 0x2b0461b44178d0a 0x1a1420b80111666 0x167c09c86810052 0x2962222c029075e))) (q (q (w 0x2ccc0d38055089e 0x640148685082e 0xebc2cf8139088a 0x2aaa09cc6810052) (w 0x27fc27f419d833a 0x2c20d3cb510852 0x4443e8844f16b6 0x19c1be81a70676)) (q (w 0x4e4340868500d2 0x297a058c029006a 0x336a0d3c47508e2 0x13fc283844f0616) (w 0x18ec4c6433b8d0a 0xeac2cf833a875f 0xa41be81c7034e 0x4e40348067006a)))))) (q (q (q (q (q (w 0xeba058c6810162 0x4ec66441398852 0xcee22785250436 0xd401485970291) (w 0xcf20a4c0b10d02 0xf342c6850707b2 0x2c42cb81490c62 0x14c5ac433d8052)) (q (w 0x19c6d183aa875f 0xd419e8a1d0292 0xd601480b10b2e 0x2c6088819d0fa1) (w 0x526401842b1001 0xd020cec35303c1 0x23620f0c90b0d72 0xc320cec941033a))) (q (q (w 0x60c0c2858f02ee 0x83c2fa85d0830b 0x105e23c8904867b 0x201c4d481e10885) (w 0x380c0ce8a830d4e 0x33220f0cb1d062e 0x1f242278b5b0436 0x17ec00580d71066)) (q (w 0x110e29f806900ce 0x11443e480d70dc9 0x110c5a8880113fe 0x11cc03480670d2a) (w 0xd423b847b0b1a 0x782221c0290d0a 0x110c09c81c706fa 0x302403480670d0a)))) (q (q (q (w 0x11ec23b858d0b3e 0x7863408029006a 0xdf6134826d0b1d 0x201c4d483411215) (w 0x99c131858e8683 0x27a4215803a84c7 0x99e31e82150bae 0x58c221ca570629)) (q (w 0x78401a8e19021e 0x27a46e044458052 0x19441a837d04e6 0xd4014851b088a) (w 0x58c42a444583c2 0x2d6c187444b82c2 0x112c28e842b17a2 0xd4087845182c6))) (q (q (w 0x114e22280290d0a 0xf5c1398a4f1b81 0xa422284530aa2 0xf5a222c1e1006a) (w 0x1e2229c5511b82 0x380c4aa407982ee 0xae20bbc19d0682 0x22f4457889506a6)) (q (w 0x6760bb88bf118a 0x6c301873715fd 0x16c67b8d070e16 0x13f454980ec8037) (w 0x30dc31e82150bae 0xe7427e831480b7 0xcdc03c89e900c2 0x1e601481e1006a))))) (q (q (q (q (w 0x3b409b80eb0151 0x44404986970e86 0x1e42648dc1099a 0x78401a85511c32) (w 0x16742cf80470d0a 0x17ec00582390052 0x6a03cc445006a 0x1fda00dc00f0026)) (q (w 0x27fc2e7800b0b0a 0x112c02f842b17a2 0x1e402d801b021e 0x78401a84450b3e) (w 0x61200dc0290d0a 0x2ccc108805b03a2 0xeca03cc2730022 0x43c0b18e890c9a))) (q (q (w 0x5da03cc07900ca 0x16c121830d0f72 0x149c0088b330422 0x6c03c859f174e) (w 0xa401a81e10d0a 0x354c744819c80b7 0x1a5c02d810f02c6 0x1a1400d80790b3e)) (q (w 0x78401a85270052 0x11ec2c6401b8d02 0x5c229405b88ee 0x27a203cc59700b6) (w 0x1474007813786fa 0x165c02d827300f2 0xa401a801b0472 0x9cc1338d9480f3)))) (q (q (q (w 0x6161a988d882ef 0x37a4084845102ed 0x1e43138b99067a 0x165c02d86810d0a) (w 0x1e601480350036 0x1a145ad83af14a5 0x43c0b1837f1d12 0x1e400c8a1d0022)) (q (w 0x6c2cb868100b6 0x2a8a00dc0350052 0x2a5c35d40358916 0x5de032844280f3) (w 0x6761d78b5b0fa5 0x74632183d90b19 0x7441398d710025 0x78600d80290a3a))) (q (q (w 0x1a9440687cf1bf1 0x142448489051206 0x90e7018ba709fe 0x424591817301c9) (w 0x99e34f80e281cb 0x2b2409c83cd0485 0x6c32183ab0376 0x4e60f080110052)) (q (w 0x35c2121c96b0cb5 0x2b2419d42b986da 0x141c32184290836 0x5408887d1001e) (w 0xcde014801b0572 0x18c06b8ac91a39 0x6bc00d80290c86 0xcdc014801b0572)))))))) (q (q (q (q (q (q (w 0x4434789ca8677 0xae419b81390676 0x163209cc01b0052 0xd063228061079e) (w 0xd041bfc0130a39 0x6c09c85450052 0x3945a982668757 0x1412072c1091646)) (q (w 0x2cbc44542678622 0x3945d388fd1196 0x6a40df804704ce 0xe6c2c7837d0d0a) (w 0x1842c686cf0776 0xa41bf864506da 0xeac06985450a4e 0x39600d81390a82))) (q (q (w 0x1b541bf836d1b51 0x4e42a2802901ca 0x19141d940e58036 0x4da133c0111c0e) (w 0x99c072800f06da 0x6c09c85450052 0x23bc0ed888a81cb 0x1a147058905113a)) (q (w 0xdb46d4869b0d3a 0x11c2a28527035e 0xa4072859d0b3e 0x6c09c854101a6) (w 0xf7c3228b1a826f 0x1dc20edc0190022 0x39409b800f06da 0x6c01481390a8a)))) (q (q (q (w 0x94c3228d4681cb 0x6c01481e10a8a 0x36a209bc0e5056a 0x15141298daf0d3a) (w 0xad401481370676 0x4de00d80e506d6 0x33ac2c7869d0d9d 0xdac1bc81c71b5a)) (q (w 0x384174819c8273 0x366c12986d51b5e 0xcdc4f4830f0a8a 0x4e409b80170222) (w 0xa407282b506d6 0x18bc6ca40e58036 0x165c36c81eb0f76 0x39600d802901ca))) (q (q (w 0x2209bc36f02ed 0x6c072854706de 0x13fc09784248013 0x18f42eb40e58a0e) (w 0xf341cd83d6825f 0x67667f8afa8273 0xf5a0f0c1c105da 0x18ec3b4431187be)) (q (w 0xcee31e8a42866f 0xdfe02d83cd0a0d 0xa9a1d5c5451395 0x1d8c6e343b38656) (w 0x23ec48b43d9857a 0x23ac46c88931186 0x11165158d32884b 0x1d7437c83b31a65))))) (q (q (q (q (w 0xece58b880d1026 0xf62225cbf5071d 0x2b40b88451868e 0x11e605683d888a7) (w 0x26e43d984bf1649 0x46c2d74485901a 0x338440583fb101a 0x9d2243c2d30636)) (q (w 0x3402104c2090506 0xa0e09583751336 0x22c4056817107b1 0x2c5c47088c71112) (w 0x132e0c7885a897f 0x181457e451b8e02 0x291c29a8a3a8a3b 0x1fb4298855b0aba))) (q (q (w 0x1ab2298c48b0f82 0x4c01245358fb6 0x18fc109455d801e 0xb4c3ed45af8a8a) (w 0x170e19586ad0522 0x4a2e6c32b0091 0x220a2fbc5450a8e 0x322416745fd85ba)) (q (w 0x19364b084488c93 0x1ca426a81a71501 0x8861108a328c9f 0x14d234ac3711009) (w 0x33a29ac2910656 0x24a067c36f021e 0x10cc06887d10952 0x25f2068c0170222)))) (q (q (q (w 0xb5c4fb44338c5e 0x12a6321875885af 0x141c00c839b0fdd 0x194369815b1542) (w 0x141c1cd858c8d2f 0x1a66369815b1542 0xe1234ecae91b29 0x151c188469f82de)) (q (w 0x14c2e543118a8a 0x1ab6078842f1542 0x222235ac75f0ff5 0x64c46046b98e76) (w 0x38fa362c7cf0aea 0x1b8434e86450bee 0x1a0c2a2854704ce 0xee440542678d0e))) (q (q (w 0x235c49e88c115c6 0x24c42f0893c8dbf 0x1c2e14586728dcb 0xc340848a99075e) (w 0x1a2c1be8263062a 0x1a746ca86d70d92 0x15142a382670c5e 0x1b8452080de84c7)) (q (w 0x1a0c56a86430572 0x24dc01a893c84cf 0x1a76701803591ee 0x99e343826304cd) (w 0xdac3218b0b04a5 0x1c9e15c82b518c6 0xa2433982470599 0x11ac23885930396)))))) (q (q (q (q (q (w 0x91e03181110a0e 0x158451286c51019 0x24c449e88a90dca 0x163c34581bb059b) (w 0x36542848d91048e 0xdbc6ca81d1092e 0x99c3178abd0da6 0x1a0c13182b90e4e)) (q (w 0x98e28b86e0848f 0x36a2133ca471165 0x2b7c341836d18ae 0x190c06f44978d06) (w 0x1404087868715aa 0x1b1634184970572 0x2b54395c6030d39 0x125c36285090a2e))) (q (q (w 0x136c06f44978d06 0x6ec32183628d8b 0x15a362c6c503b6 0x11542c48109168e) (w 0x1156005839d0a0a 0x13f41cd802b0629 0x19b4333866b08aa 0x18bc4f085f71376)) (q (w 0xeba015c497048e 0x32e4076842f0d16 0x33dc34380610222 0x76c24b862f0056) (w 0x1aa015c5470a8a 0xac56f806b86da 0x1bc4117402b8d06 0x11c420d8dc300ae)))) (q (q (q (w 0xc2c26a8cf71006 0x14043e88109060e 0x35c009422f89fe 0x166c34582cc81af) (w 0x1a0c55e822f0a12 0x91c632836f0d9a 0x125c317802b0572 0x15142a38cf68057)) (q (w 0x2c4c1b78cf6845f 0x18e4070822f0426 0x29cc475402b8056 0xd146f2893c848f) (w 0x1a2c28280ef14e2 0x16cc4d583df0736 0x1a1c34186450a8a 0x1a0c56f42cd8056))) (q (q (w 0x24f2166c2cd060f 0x380c47b89371802 0x149c16685090a2e 0x315c36742cd8d06) (w 0x15141eb8273092a 0xb3616686830a8e 0x23a446b87dd1181 0x290a22ac93d1152)) (q (w 0x17fc08944958c8a 0x39422c4c00b1bc6 0x166c01585f78d16 0x19b634182cd0d0e) (w 0x1d6c4dc86cb1c09 0x26dc0b78b828de3 0x1f1c43985570aaa 0x1b2c40688110f9e))))) (q (q (w 0x2454498893d0ac2 0x20fc431887f11ee 0x4a407145578496 0xd6c34582f509d6) (w 0xe5c0e484b70226 0x16342c78e370a0a 0xc4402380170272 0x1a0c24a802b01c7)) (w 0x1514317866d1b2a 0x94c2cd0a8e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139650057699387),(2,1049465171914481850),(3,15089733908562725355524),(4,136903896236219),(5,129758010237125),(6,1396163716932083743),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1144051209248342203),(14,342297763620593673),(17,8458334314571693918699694425063440),(18,106663500726409),(19,810733705035423890),(20,136904634491092),(21,77077544382600644134502587),(22,145138219417609),(23,2089303614319446410256819423412228),(24,2089281327771555914135819929124868),(25,2089303612203088261587729672962052),(26,76171477301756067058647132),(27,106663500767378),(28,106663836401810),(29,109414427410578),(30,1053958868621451367),(31,855786745148760218),(32,13423018121),(34,11275534473),(35,13423149193),(36,4612100382582146244628),(37,15089778950057228369924),(38,8781708647608557986005),(39,3615985224646304251954),(43,13691617436),(45,127558852796623),(46,14942214005766452543494),(47,106663500832914),(48,106664373272722),(49,113812473921682),(53,77077249243705412815380655),(54,999917327796682898),(55,9187446935889221238937),(56,69827377897575),(57,23623073809),(58,1004420376862843026),(59,10805821592),(60,4686036005155095937084),(61,77380144857964063674138800),(62,1117025214377279707),(67,419238843394642178186362500446452164116484),(71,102265185853589),(77,1243008891927830546),(82,131955422773452),(83,72846340749794557503545480),(84,954862087519273109),(87,12617964804669589348371),(88,8634076146023695605907),(89,10256632915856673923090),(90,10256777031044749778962),(91,873787398823288983),(93,1144042963649331311),(98,1085496716369977517),(101,819742003801809042),(102,963857191877664914),(103,42373645602858625757890935524083040402),(104,2843688054329030024582252790630118249265823891),(105,963870386419851410),(107,8523382158137434161310),(108,4706088536082561941140490478174344),(109,4706088545755149215797724833194180),(110,855784545655660693),(111,136353267695774),(112,1148547112294113455),(113,1563331049057532420452629987344904376098538761447699447966),(114,8191340770858446119098),(118,103366643802266),(120,999919527357005975),(123,15121652085187000624538223610226065412),(140,9150544397105931665432),(143,230905831211037),(144,8518926508084899576100688876322820),(146,1825629815103164069959384982142980),(147,1860040527677186101),(148,5172593874693255837589240075165896),(149,113812272791734),(151,1058472919582498986),(154,67103537305263849730162838),(155,9408893422719886155930),(163,1711506412571099322),(164,5111761503278835206603662425342098),(166,115463853326510728799469599),(182,68726657818669),(185,10805821596),(186,131953275027624),(187,8633932013240480686234),(192,126039298403418813279723570),(194,1135007170179334207),(200,11363460092572981370921),(203,3023211),(205,8670969634170376544442),(206,8560329682882506596518),(207,631425591217652765542393012383),(208,76171071234684674309849242),(209,98967322140834),(210,855786745417285800),(211,1040445327000658083),(213,52178243255081260602010120081843200026),(214,4686036004055584063548),(215,116562058395806),(217,10846928735012546469922),(218,10847144907794660253730),(229,819750800968704162),(230,1035923583082487970),(231,1135009372893577279),(232,1148545463832142019),(234,208915598319661),(235,76170812957749643903467588),(236,14094370921041806483550),(237,77077544360078247078420638),(240,1121523866067722409),(243,1049443179064270998),(245,1148554810351902895),(247,9409386978912889161430792830281159425619870662660),(257,927843789497966747),(259,13355938164705535516714),(260,71939757092565227463319718),(261,1243039128766054421),(265,71939757236704607479652539),(268,5192928280499046461524916219601082),(270,1148531167496429731),(272,39216972425023949205077171292744253602),(274,1342104578082299938),(275,1342130966160039973),(276,819754098428944437),(277,76775977028498038088605849),(278,11216124833512066236456),(279,9408911461311745581230),(283,11806871062664293785660),(284,1053964920901877919),(289,1715933587683541033),(291,94909974836499244401467418),(292,1144052859925217492),(294,97318457409704),(295,1914091971288031279),(296,792373507637275007030577659936),(297,9408767321931125080118),(298,1342104577746755623),(300,1117005968963780754),(301,1148550411903000783),(305,9482743478550525599957),(307,111228554912885430475456560),(313,1044962120968954014),(316,11806425144722022850592),(317,11806479191216153272361),(320,11216124826914795126824),(321,574461911299320603914576052360),(325,114912791199944),(326,131953275027628),(327,131955422757064),(341,1376296),(345,116560313516069),(347,11438098344863561375785),(348,1148544913472184495),(351,1720571878760570927),(353,65289041739672835490742408),(358,5172608730880716788279488980623560),(362,72241951798120116749811859),(363,37782916625419701114314772),(382,116561655242833),(385,41875509622990522991342555760354967715),(386,6369414459848786694579663816376346),(387,1148540515224559790),(388,631424382291846668308163641519),(393,70125667467950870230540484),(398,968378385838825625),(399,1148554810351927471),(401,1711436585461309485),(402,594276508378418635290772258962),(406,11806479219254102523949),(409,1720477324451766382),(410,71938096854073946102120617),(411,76171182131349939314876620),(412,139650191056955),(413,1058473471284469929),(414,1085498367852109997),(415,138551150198964),(416,77077581330124837706023058),(421,1121499123834806441),(428,118477608298068373619736582),(429,117659959255191),(431,631424382328749159258066165947),(432,210015244214303),(433,1071983718800384166),(443,139650796044470),(444,1040435979809480854),(445,9187383869000824176793),(446,127558852403371),(447,1044962121841500314),(455,1396163717200535577),(456,13208364209365737578563),(457,30830375736082308503060484),(460,119860593516741),(468,1459208065542299714),(469,1153061707843330255),(471,138552223965364),(473,943366531701497424064232751140),(474,67405731997309040586080402),(475,584377218714082317750443999394),(476,136351522463805),(478,1540282755446284355),(479,9445854494552153727129),(482,13208440770560141221967),(483,2292105426830165765949484571869188),(484,486445388564701225),(485,8080606259921722556562),(486,127558852665547),(491,1044962120969011358),(492,309503750237832158852378001430),(495,963883583378350274),(496,1035941177416278210),(497,1035945575462789314),(498,1035945575865442498),(500,486442641329258546),(501,1135011022027137180),(503,11437373172956055117849),(507,8781713157804248031390),(509,563009331009085466),(523,1080992567657488495),(530,623986464194189590728388083774),(536,1153061707239186583),(537,1148554810352263390),(539,69521425968616984666505402),(540,1715931938080702534),(541,1657386792661917765),(543,128452353245149422426865732),(545,8633932013241286017178),(546,6490831641875915002073412771708976),(548,72544109439018734414512264),(549,1715919290743840793),(550,7010587002960048496790),(551,138553297895597),(552,309502843543467447880496971798),(553,309511306134889719426317697049),(554,76171477058551796274102385),(557,13208364209366475874383),(558,1657386792527847503),(559,210015244394575),(560,1148554810351870127),(563,1148557009375551710),(572,2535516620763710946251366455312409),(578,115153652698023243884576793),(579,170159129377197455486303027730295652663300),(582,14315177848892333588552),(585,74960411403112717592232086),(586,1148545463831879849),(587,631421964218837496369847533755),(593,563001636642316313),(596,9408879931165477650614),(605,178125917454405),(606,4685968447312663076937),(607,4340896223888837937135004135407672),(609,1540300897656692758),(613,117571246064819421315121156),(618,986399931912011934),(621,9408830389920308936850),(653,14457038082340969068441912090527055876),(654,37783101313565410609201212),(655,138553297944788),(656,128657088553069),(664,69122391361823174935488746847427674116),(666,37782916774039038707802132),(681,1148521271623344298),(683,41875712484227178907177807858874679340),(686,927837191622869129),(692,1612349146651091011),(693,17780432595306561345418996226648489988),(696,1148550411634417830),(699,138554169589859),(700,76776087668428982912974940),(707,32644797429120939543928873),(708,5111746646486653051144574516576402),(721,1896144100211179570),(722,1715933586744115273),(725,1030031402612367521627840618546),(727,9408897943915122516155),(737,4612172457768370216980),(741,102265051635863),(742,563000534647611412),(753,1067475172176011466),(756,202317723713613),(757,15237506057474258165830),(763,9298276034514358059176),(764,34156213174254881469030473),(765,138554573168874),(766,756688304107593752),(767,138554371817629),(776,563012082740985903),(786,4605276765550311644441555680910001317462802438),(803,1603407919570575428),(804,7896062248093343768728),(805,8855513644349823475886),(806,4868352778575833903359497019629704),(807,318542681399613903564864835070977213972626),(812,15532464787827211018276),(813,1657386792527724585),(814,1711496515489841277),(816,1148548761762652315),(822,5172593875298013908812532897456328),(827,616563659809352239834249511062),(829,129758144315567),(831,235302065684530),(836,172884212840928843907943289145971823394820),(842,1148544910854840470),(843,347129391308518950275121737676984262508703),(844,5172603779120596576276983425122463),(846,76171477301774764796133468),(847,1441185969646010397),(853,1607853793696514108),(854,70730351788226114873671831),(855,13356478653835827306570),(856,1148548761762848943),(857,106394327617195022127808606),(858,508965585724809257),(860,837769596450103320),(864,1720444883556876335),(865,1080992568865448047),(866,2843682611306561072186231173588788254025695378),(869,1711496513744511068),(879,623996739916073348687418769428),(881,14351864145614343290884),(882,138555110015085),(883,14499438098204019703812),(884,1769969080590188548),(885,14647012050793696116740),(886,14794586003383372529668),(887,14794631044877875544068),(888,126039814907782820544184412),(889,176480005619765),(890,1071985918763294925),(891,3481957),(892,3547457),(893,227055728476210),(895,7896062248093947863195),(896,14315015698961427202052),(897,14499483139698522718212),(898,77380661380294631497326750),(899,14794640053176776130566),(900,14942204997467551956996),(901,596759038729728514105120719024),(902,14351918195407746891782),(903,118478235595455469220659206),(904,14610172612439680614406),(905,7896161326734450335803),(906,233103042428978),(907,5),(909,3219733),(910,3252501),(912,2285845),(913,28317832031714857941190544562782150670487830790150),(915,77077544396114191795577015),(916,8191340768108593004690),(917,76171477301777515857641564),(918,3219739),(919,17047691390),(921,231453774987314),(922,3219749),(924,15532644931812305838116),(926,14462490573459618586658),(927,3252519),(928,4612095880082298961945),(930,1148539963388158127),(931,3186987),(932,3219755),(934,2080894),(936,3350827),(941,3416373),(942,3449141),(944,9298158932676165722259),(947,3449143),(949,93998668357907540909416473),(950,3383611),(951,3416379),(953,591806069130199997516118081694),(955,122106156644342787438133278),(956,4746633558828223189341617905713308),(960,3023169),(962,13355951675504417628234),(963,3383643),(965,3023205),(968,347127563579462398456408937921504815071387),(970,4746633558828149357329325988479122),(971,3481929),(972,77078319276470423384416415),(973,11585118262331840045098),(974,10441334570166161858626),(975,3318091),(976,9298240007367009075354),(977,945890769034245210116815806546),(978,1387225244737429557),(980,3514715),(981,3416411),(982,229254751731762),(983,3468402264857372975129),(985,3449175),(987,136352462291090),(991,11363464596172608708628),(993,195720317820963),(995,3514721),(997,188574633525301),(998,3416421),(999,3449189),(1000,999920078253678739),(1002,1896084169847906345),(1004,38387564232380472663433271),(1007,3416427),(1009,3481963),(1010,37782916801080429493280821),(1011,74962256289192570508345469),(1012,1053962722549948575),(1016,3481969),(1017,210564866203708),(1018,2810167),(1019,1058466322244468931),(1020,11806425146921314607145),(1021,169328750534697),(1022,100066833662009),(1023,589330793994154389098380648603),(1024,9298240007917838893258),(1025,1071983717927633042),(1028,14020381282763132608604),(1029,37782916629923850497703956),(1034,9371909876325022892091),(1035,1715930288813129778),(1038,999919528095088794),(1039,114912791191752),(1042,74962256325246108887744678),(1043,968378385838825619),(1044,65289853509026811628535944),(1045,1004420374849577106),(1047,1157557611157856458),(1052,139654621216831),(1053,115461271246282647860666462),(1054,4612100383681926307882),(1056,195720318378052),(1058,1720477324451766366),(1060,98966247514167),(1061,527423211493718783650184741012),(1063,9150404784418844008474),(1064,1004404981955256466),(1067,1049460773398061206),(1069,14351958748145626693636),(1070,210015244501051),(1071,1053962167961600093),(1072,1612358492768493606),(1074,1035950524204638402),(1075,1585318752055590937),(1076,1004420376862851223),(1078,104466155413658),(1079,76169337249752793627197594),(1080,1896069325300359218),(1081,1603350193397932105),(1084,209464213651524),(1088,126457461932231),(1100,106663500767381),(1107,11585118262331840045082),(1128,15385584476995955048555),(1134,1603350194001715241),(1137,11806195461140892614685),(1139,14020606488585171869788),(1142,1144016572148334655),(1146,1486240109874995269),(1159,25502392397),(1161,9408924974309382127772),(1169,139652608213087),(1171,7600896323567142273179),(1185,972895730301067417),(1186,11437945212580626890811),(1187,3121509),(1188,208915598639157),(1189,14462598659850004201478),(1190,1582191371073917402547305542893572),(1191,1058458075168858268),(1193,9408961005855381840073),(1194,208915598770229),(1195,208915598811189),(1196,1873567271356948535),(1197,1148538865957069002),(1198,1148547112361484495),(1201,1541626551262151142884897198227460),(1203,1612350796187099174),(1204,56221692002950627728179250),(1205,3121521),(1207,1071985918628880557),(1208,1148548761293119647),(1209,52178243255081260601996605983754985491),(1211,1148557009375576286),(1212,8892389109851255054537),(1213,77078319217912082282799267),(1215,131404995747998),(1216,3121515),(1217,563010433742094389),(1218,1630371791967707210),(1219,1085496718316355754),(1221,1630365194897940522),(1223,9372067517706553073817),(1224,2711877),(1225,195720318345252),(1226,3383655),(1227,4612100382032457539620),(1228,114857251139427585899315380),(1229,113262516822174),(1230,1004422027338637506),(1231,71939609590682877617750162),(1232,66498779238544706291056787),(1233,8670969634171584471212),(1234,208915598630972),(1235,1148538315932745878),(1236,3383679),(1238,1153061708111864023),(1240,209465488818238),(1241,1720444883825385559),(1242,210015244476475),(1243,193520221216799),(1244,3416445),(1245,1153061708514517182),(1246,1486237360290619461),(1247,208915598639163),(1248,932356736383549611),(1249,1603350194404778020),(1250,210015244378174),(1251,9445854480257496047785),(1252,1071984270166909129),(1253,1153061707843354831),(1254,1153061707843297487),(1255,210015244443710),(1256,1148521271623344282),(1257,1071984270166646953),(1258,7933059319581545537683),(1259,196819494158374),(1260,196819964190790),(1261,4685981961960171487302),(1262,3121461),(1263,860289795624386711),(1265,37782326334113491792052260),(1266,1607853793696243765),(1267,1720444883556876367),(1269,208915598811228),(1270,1711436585461309493),(1271,37783101322572609528234026),(1272,11585118260682169860122),(1273,208915598811195),(1274,13208364209366475923529),(1275,4612172439626495467540),(1276,1085498367583789254),(1277,3383639),(1278,210015244501047),(1279,1135039063399309524),(1281,9408924972109151068318),(1282,77078319217912082282799263),(1283,572025879401291831),(1284,9408825884121323061434),(1285,1085495069049020623),(1287,1040432681274646678),(1288,2031797),(1289,1121528261094211709),(1290,968391031162069145),(1291,8781695141206379839646),(1292,4169450608248899690569),(1293,1071984270166581411),(1295,70126220762173494508462216),(1296,8634062631925674623125),(1297,486442639785631785),(1298,208915598762076),(1299,12618036868861838114889),(1300,8892393622247377756318),(1301,11806479191216153337904),(1302,9408879931715770310831),(1303,11437936187781132247062),(1304,1071986469458370723),(1306,1657386792662171695),(1307,38387453335714659312222246),(1308,208915598762044),(1310,61151627739233642658996919473418108956),(1311,1153061707239088287),(1313,1071984270166581417),(1314,1058468521871622306),(1315,1657386792527667248),(1316,1657386792662171721),(1317,1035896640953155644),(1318,210015244632151),(1325,999917878961954975),(1327,1071983718196240547),(1329,1720444884228071518),(1331,12987016785233059700809),(1332,1657386792662171689),(1333,1396185707164639270),(1334,193520355475481),(1335,1711436584052023349),(1336,9408974521053518610622),(1338,1612349146650828835),(1339,65289927183393321821347976),(1340,3449191),(1341,960756323050346804231322861572),(1342,38386752472029849033523238),(1343,1585329197550370889),(1344,8633995072433504403602),(1347,1603340847884443689),(1348,1387141674270367780),(1349,4612172461069388365874),(1350,1085498367852232860),(1352,563001636642324512),(1356,1135037410910306460),(1357,76171071248199321952534684),(1358,37782326334113491792052265),(1359,3121511),(1360,8634076146023695663258),(1361,4612194985665668808784),(1362,1711436585461579836),(1363,1540340484101881943),(1364,69521425973122233628549320),(1366,1711436585461702748),(1367,210562785706016),(1368,1585329197415997465),(1369,1603343596931948585),(1370,1612349146651091017),(1371,210015244632123),(1372,103371939272191993635856466),(1373,579423041849193380587272323224),(1375,1153061708111864030),(1378,1040453574143418569),(1379,188574767890526),(1380,1148557009912447198),(1381,8191340768108324520087),(1382,11363464597822077575204),(1383,8560081976655522889765),(1384,1582161660512826952449269436645382),(1386,9408974521053518610654),(1387,128656686538949),(1388,32644797429120939409686569),(1389,15705358435),(1390,999917328065355935),(1391,1148554259388391598),(1392,1153061706769293471),(1394,102266795630643),(1395,77380661380308926557708457),(1397,1153061708514156719),(1401,102266662002749),(1402,116560447602745),(1403,8892402629444485013660),(1405,1040435979876753577),(1406,4612194985665668710460),(1408,196819964190758),(1409,119860995219539),(1412,1148548761561784510),(1414,1720444883825385566),(1416,140202632265839),(1417,1148547113099706558),(1419,102266796671027),(1420,208915598770267),(1422,855787295844130979),(1423,60755311598650549368701076),(1425,116560313409685),(1426,12617996332615760011289),(1427,128657088454765),(1429,1711436585461702747),(1432,119860995530845),(1433,8523323606392395554974),(1434,1540282755714834502),(1435,1540300897656692806),(1437,1441184320110108703),(1438,16644915299),(1439,208915598319645),(1440,1067481766225600674),(1441,132507057873052),(1444,981901275522916439),(1445,15532428756830967447588),(1446,65289410679062857581273236),(1447,9408897943914786971846),(1448,1062978720179642575),(1449,14966595740),(1450,1071983719337287846),(1451,71032583247640517277892755),(1454,1441185969645985817),(1458,11806479189566885912624),(1459,8560293671679284551816),(1460,1148554259388358830),(1461,136354072600669),(1463,11437260581316170539046),(1464,1540282755714834454),(1465,119861130461279),(1466,15436775523),(1467,228706942173243),(1468,136903559970902),(1469,106663500800151),(1472,14056927925013391515689),(1477,76775349875230528945955017),(1478,1585335794620014665),(1479,999917878961954969),(1480,999917329071923353),(1483,14647124667723489001476),(1484,1085496718383702214),(1485,128657827389637),(1486,16913473660),(1487,2039932),(1490,11031504262140027600902),(1491,2039860),(1493,124),(1495,1071986469458256035),(1497,102266125508775),(1498,1085496718316462281),(1499,2629947),(1500,4612100382032457539625),(1501,4169446102448839639090),(1503,16644743292),(1504,98966449619093),(1505,1540282755445907475),(1506,9187478464378637303832),(1508,37782326334113491792052244),(1509,1117021365884412015),(1510,209463274078240),(1511,1071983718196240559),(1512,120960977551519),(1513,12765570287405265018909),(1514,1441185969578876953),(1515,1441221703706779673),(1516,1724948480231120921),(1517,128106796474565),(1519,231454110531634),(1520,103371717906723775365963858),(1521,1121523315708190921),(1522,14462634706242028232770),(1523,1121527164602867913),(1524,10805821589),(1525,1711436583984914485),(1526,4612109407375264800821),(1528,1243011640975335442),(1529,986394981894971547),(1531,7969822186296669437973),(1533,4612109407373855465504),(1534,1715923141249335328),(1538,1720444884228071486),(1540,127008559980710),(1542,117661368910023),(1543,74962256064002689709490283),(1544,14056842373115293614154),(1545,563012079788138537),(1546,10182859463005369966610),(1547,1085496718383702182),(1548,9408924976504311570578),(1549,70125667436420724566597785),(1550,8539203950212026318532644777803780),(1552,860289795624386715),(1553,100065961246871),(1555,209463542431794),(1558,4612172457770047938592),(1559,4612172457770047938585),(1560,1153061708111863998),(1561,230905831325756),(1562,1751954682080706564),(1563,1062978720179380399),(1564,208915598770235),(1567,117572721930475793989894150),(1568,71939609554645283163668642),(1572,837769594772381754),(1573,13208364209366475989071),(1574,1058450378587496602),(1575,1148550411634155686),(1576,65289927061787335118192776),(1577,9482775010346799063275),(1578,13020446866),(1579,141303889133781),(1580,8781695141206178521257),(1581,1441184869865873447),(1583,3121473),(1585,1148548761762881719),(1587,131954214576300),(1588,8191322751511396016295),(1589,1148547112294277310),(1592,188022595969046),(1594,1153061708312830135),(1599,1630365194897940554),(1601,986407080079646870),(1602,1540287703517159497),(1603,1085498367583641769),(1604,117658147291287),(1606,1148547113099509926),(1607,4787228079226556281432398798028962),(1609,64382716206256697879199880),(1610,1067481768373346498),(1612,8855491124149307170868),(1613,851279295821291666),(1614,11437260579116945915942),(1615,1396149973036736550),(1616,11363685296194319745077),(1618,23891640325),(1619,132506654728361),(1624,574473699433001613256558190728),(1625,534854781291855223646099546248),(1627,1878069771674411100),(1628,990912328102273171),(1629,1715905546915610656),(1633,563012082405703748),(1635,195721459228708),(1636,986391685037899923),(1637,1058467972988494019),(1639,68726724927529),(1640,855786744746107034),(1641,11363464596172743024660),(1642,210564866252853),(1644,210015244476471),(1646,210015244501023),(1647,25636626463),(1648,1711436585125765173),(1649,210015244574799),(1651,136351656124469),(1652,968374537346662553),(1653,1148520721666203814),(1654,1585336896212131920),(1655,1387177408398270500),(1656,959351393294139539),(1657,1116993324109840424),(1658,12214829110),(1659,1071983718733037726),(1661,136351656140851),(1662,71032472540147332377280711),(1669,8855513644349823500479),(1670,1153061708111470767),(1671,1153061708111732943),(1673,1135011022027194517),(1675,1071985916682657967),(1676,65289410679062857648423062),(1677,855785096552505513),(1678,1135029166586626245),(1679,16107839691),(1680,9298239999120672194769),(1682,1040427732599865507),(1684,195720318345284),(1685,1896067126008627270),(1686,113261375897751),(1688,1441220604195168281),(1689,96720928577719852359196724),(1690,572025878461775931),(1692,9298276034515497943100),(1696,1071984270166974655),(1699,1071984270166646959),(1700,986406526565646483),(1701,572025879535648827),(1703,9187564047074940674239),(1704,97318457401512),(1705,122607896027295),(1706,571994493996662073095202496662),(1707,1121523313560445097),(1708,14027415752),(1709,77380144857966264442249416),(1711,968380583385489559),(1712,1153061708514443471),(1713,1474612),(1714,88255385108873683681992741),(1715,120960977461407),(1719,999919528363860122),(1720,1148544913472209071),(1721,1148547663123570861),(1722,1121527164602491046),(1724,119860459299015),(1726,779216205366214819),(1727,4685968447312394436646),(1729,75264155603631956639121576),(1730,176480005750843),(1732,77380661222659848177696918),(1733,1387141674135920659),(1734,968378385771602073),(1736,121510733455532),(1738,8781695141206715383966),(1739,9408884439712907468966),(1743,563010433741979690),(1744,208915598811227),(1746,963870384338944063),(1747,1396148323769294886),(1748,1153061707843092655),(1749,1058459173606678686),(1751,1148544910922014895),(1752,8781690628810659405990),(1753,229256563884123),(1754,72544109294885952004866184),(1755,9408974521053518479550),(1756,8523364145386782736542),(1758,999917328065290387),(1760,1040449724778561682),(1763,11806479191216153337888),(1765,7010591510957521100953),(1768,855784546259771542),(1769,999917329072120009),(1770,94909827262577441050689562),(1774,614076899398386931573699428514),(1777,1053963273782206618),(1778,614090803668639489091644669978),(1779,102815747006615),(1784,14020642490993509113948),(1785,1144052858179518559),(1793,138554573144173),(1795,1148531167496462499),(1800,631425591512845690772147912851),(1802,129758144225455),(1809,589330793994095836804391616658),(1810,1144052860462170342),(1811,1711499815500619836),(1814,4612172441275964235802),(1815,233104854581307),(1819,990912328102264981),(1820,37782326455713980400181273),(1821,767598994579597709721581092926),(1822,117111814209694),(1824,77380661281220939132428446),(1826,71031550027285117208395922),(1829,986401579770011795),(1833,131407344656581),(1834,136351657132089),(1836,77077655076579184211435710),(1837,116560446873659),(1838,103371644043211582743494738),(1839,855784546259722390),(1840,9408902456310238666908),(1844,8670897547437199876254),(1846,999917328065093787),(1847,139654621479007),(1849,13577366650333441122352),(1850,1711470125062791260),(1853,170982447480891),(1858,181),(1861,1711436585461702709),(1863,9298276034515498860612)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2441123 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14246c882230aad 0xac3368d950252 0x1a0c2a385450a4e 0x4a616686870c5e) (w 0x191409ccc570d99 0x3c36242cd8d06 0x16cc1d586d102b6 0x122c1908afc8623)) (q (w 0x24dc49e88e91182 0xc421cbce0311ee 0x1a0c16686870dc2 0xc4609484ff0a02) (w 0xdd40e0836319ed 0x140427f86d302b6 0xeae3228ad486c7 0x4a4188851715a9))) (q (q (w 0x142428b872b0d06 0x17da188c6830622 0x3102275c6830d0e 0x2a8428380190736) (w 0x155e033815b06e6 0xac188859b09d5 0x14040ad82728623 0xe5a275c4ff079a)) (q (w 0x13ac36986030c5e 0x4a4015868b0d0e 0x1b82336c6830622 0xdd2362c6cd0d06) (w 0x56c4e9872b892a 0x1b4c188802b0a0e 0x11c42c947378252 0x1cac1b881c11b2a)))) (q (q (q (w 0x19c34c472b8da6 0xac39587368e77 0x4a609483110e76 0xc4636984a904e5) (w 0x1a0c01581290bed 0x1a72094c66d0a2e 0x4a4301862f0d06 0x4a633685170a12)) (q (w 0x522184c30907ad 0x1a1c00b842b076a 0xac341830907be 0x4a431c804d045e) (w 0x5262a2854703b6 0x4bc417826b1861 0x30c433385d083b7 0xf7c646899b04d2))) (q (q (w 0x38c31c81db0856 0x8bc0268149194e 0xac34185450a8e 0x33da071c1290c72) (w 0x257428082cd02b6 0x98a0a4cb130c72 0x76e31c86cd0d06 0x8340e541498292)) (q (w 0x56c1b985d1103a 0x266c137859b0cce 0x96c1ef8c8d0b1a 0x2c4c366819b0292) (w 0x4a431c802b01c6 0x443218ad48057 0x43c26a806d0d0e 0x13fc34182b90fa2))))) (q (q (q (q (w 0xd8a071c5410a02 0x39b43b941298a82 0xb3409486430b0a 0xac2a0850101c6) (w 0xd2071c6830b66 0x380c2848ad50c06 0x38c28b802b0a82 0x9cc58440358d06)) (q (w 0x1632071c5410e76 0xac01a80e307ba 0x1a1c3458396806b 0xd430184970d06) (w 0x38e0868aa0806b 0x133c26e8c231add 0x25c467b83dd09ae 0x18bc2a082b90e4e))) (q (q (w 0x17da094c0350056 0x150434184eb0b36 0x4a4015862f1612 0x1342131c0350d0e) (w 0x16541ed86ad094e 0xb36584899b0a82 0xf742548dbd0c9d 0xb34184c54100d2)) (q (w 0xd431782630a2a 0x155a094c02b0252 0x4a4032873b0b36 0x150401a862f1612) (w 0x65c32a40358056 0x84c4b88cf68253 0x65e31c85410572 0xd401585410291)))) (q (q (q (w 0x199c3c88cf68427 0x1404275842302b6 0x2c4c0cd863909fe 0x2ee4460426384b6) (w 0x1ff449e88a911d2 0x5542cd82f513aa 0x33dc339868b06e6 0x2ebc70a823500da)) (q (w 0x14545a1828b0ba2 0x98c28485191b22 0x65c0cd86390d06 0x96c2a084671626) (w 0xac01a89ad0426 0x24dc50c89288057 0x380c47b89151262 0x1b61b8844c806b))) (q (q (w 0x441088e070619 0x5ec24e81ee832f 0x289c26385830c32 0x29e43ea85eb198e) (w 0x201c1d187cf0f66 0xee44aa8d39101a 0x21fc431883f1182 0xf044988567127a)) (q (w 0x1a2c0f7c9290dca 0x37c125891511ee 0x1504293802b0d06 0x84e34385470a8a) (w 0x1b4a12dc2850e15 0x1eda131c63706da 0x91c46142cd8022 0x18d40878252848f)))))) (q (q (q (q (q (w 0xad4631886d0c6e 0x8d411f8cc884a7 0xb54283846b0ce6 0x2b2a11fc1110162) (w 0x390423a84d709ba 0x1b441b58d0b12fe 0x1a0c3708ad5033e 0x94e1b58252833f)) (q (w 0x2e9210cc6e10431 0x235c30d8201001a 0x318c0bc89f50b8e 0x136c3b38a790fc6) (w 0x203440784570c6a 0x98c4aa80df02da 0x43c34586e51182 0x13fc28087d1081a))) (q (q (w 0x23dc43f88630426 0x24c449e89290ace 0xac3438035122a 0xc216ac2fb0d06) (w 0xf0455a89d70c32 0x1d9c53c849b001a 0x1244068733010a 0x23041dc89490522)) (q (w 0x24f42b3887f107e 0x1cd44a543639262 0x26dc30d86191aca 0x1f1c6638ab513ae) (w 0x203440887cf14f2 0xd8c15183c1144a 0x3644111825311ae 0x218c10982d50a12)))) (q (q (q (w 0x24a449888f710fe 0x1a1c01a8915127a 0x155201ac6830056 0x1b9c387894b0902) (w 0x37544db81fd03fe 0x12743b687c713e2 0x25a440388110936 0x21fc431883f1be2)) (q (w 0x23a446082930636 0x1c0c38781ee85ab 0x1b94716816d0692 0x24c443f8863107e) (w 0x144428988c1127a 0x84c28080ef05aa 0x24c4494856711ee 0x1a1c49e802b122a))) (q (q (w 0x7be341803511d2 0x63c30d86191299 0x1f1c4db8cc7156a 0x126c24e87cf14f2) (w 0x37c44b4880d1022 0x230414981ef0a12 0x23dc43f8863107e 0x24c449e89290ace)) (q (w 0x23a40158687122a 0xd63458683006a 0x135c6118c1918c5 0x2aa4440810f09ba) (w 0xac27f85010fa2 0x191c042812483df 0xa4402482a71516 0x203467387cf0eba))))) (q (q (q (q (w 0x20fc46083b91292 0x24f4494856710c6 0x94c372868b11ae 0x67c0f785091b22) (w 0xac498821309da 0xd425c86830d0e 0x37545db8b5c8093 0xd1434581259182)) (q (w 0x5640488c191612 0x140444080ef09ae 0x10dc26e889109fe 0xc6c25386830056) (w 0x12421b88e90432 0x1a1c49e82130056 0x192a01ac0350d06 0xbc56840498e8a))) (q (q (w 0x12740a181710b06 0x131c307855b0cf2 0x17ac3e28a27077a 0x1e4c3cb899513f6) (w 0xcb2017c48b0782 0xb20cfc32318be 0x7437e83d9015a 0x1444289819f0e06)) (q (w 0x20fc4608bed19ce 0xa641a3893d10fe 0x1f9c0e9868b11ae 0x1a1c370893d1a1a) (w 0x122c474802f07da 0x24dc12580e10782 0x23dc56f8929122a 0xd441f886310fe)))) (q (q (q (w 0x1a0c2a0802b0a4e 0x207c1308672803b 0x19ca016c67b0ba2 0x146a017c5d3046a) (w 0x45c37b8575032a 0x67e2ec8b431c5e 0x67c71786f710e5 0x157c027802d0bb2)) (q (w 0xf0443f8863107e 0x230414988f7122a 0x1a2c03e892911d2 0x1a1c49e85410a4e) (w 0x18a40158adf06be 0x1a0c01a8545003a 0x4e63208138803b 0x2d3a0cfc6870d89))) (q (q (w 0x39428a83e3051e 0xd4015895d0852 0x5644d340e5803a 0x7be665850107c2) (w 0x268a109c60315a9 0x1ffa10cc629067a 0x140421181031686 0x37a130cccb09fe)) (q (w 0x3842d78687140a 0x37a147c0350d06 0x1a0c00e80350272 0xc8e2f38e2c85ab) (w 0x24f407788c1068a 0x145c283868b1612 0x257431f842901ca 0x23a400e803505aa))))))) (q (q (q (q (q (q (w 0x3963418937051e 0xb5600e86610a01 0x180c2fc85e7177d 0xd40f7891505aa) (w 0x19c47b8937003a 0x1a0c494855f01ca 0x84c55140e58056 0x142428b893d0bce)) (q (w 0x24dc245801d01ca 0x38b2072c68311ee 0x1b4c46085d9068a 0x37c077868b005a) (w 0xac002895d0a02 0x24f4314828f11d2 0xd400e80e508ce 0x96c06f402d8d06))) (q (q (w 0x31ac1a2883c83df 0x1a2c2e988c103f6 0x14545a181ef0852 0xb428485191b22) (w 0xa3c474802b000a 0x394233893d0c52 0xb63418035003a 0xa240f7c7fb1151)) (q (w 0xa2c40686730eba 0x14544608df11686 0x1a2c28485191b22 0x14016806704c2) (w 0x18a414788e90056 0x740728467127a 0x29c200ec683006a 0x139425b402b86da)))) (q (q (q (w 0x114202402d813e 0x10c2d640358b5a 0x39643284010806 0x163a109c3cf0739) (w 0x267c0e2825b87ea 0x12dc109828f80c2 0x168452142d59c6e 0xd261cd8864865b)) (q (w 0x49e2b084cb024d 0xd8e25d89911379 0xae341802b15bd 0xea412a87510f19) (w 0x2c042f48a4b1b3e 0x1f5c3f683170ad2 0x24a40b68023061a 0xac301864504da))) (q (q (w 0xbec1b68687127a 0x21fc00e83e709da 0x15842a0891515be 0x1a0c4608931126e) (w 0x2b7c196801c8047 0x49c3c4402b8d06 0x181421d83910752 0x20fc4948a4b0aea)) (q (w 0x176c2b0891510c6 0xaa12ac321126e 0x2acc45482550c8a 0x201c3e78a790fe2) (w 0x24f44cc880d101e 0xf9c01188e90d0e 0x24dc56f8541003a 0x1a2c34188c11262))))) (q (q (q (q (w 0xae0b88bfa8047 0x9562e089811c4d 0x2612196c36b1b6d 0x14242068aad1302) (w 0x37c08785010a0e 0xae456a86030c86 0xe46341893d126e 0x203c3f183631309)) (q (w 0xd8e2b08aad1986 0x95418b804915a9 0xd8c28484ff081a 0x23443f686550906) (w 0x24f41c889290c0a 0x24dc2b085db0d0e 0xf9c34184ed1262 0x342024c023003a))) (q (q (w 0x7426c84e5002a 0xe46009832481a3 0x14c20f805f0225 0x2a040818012872f) (w 0xed61e5839700ae 0xc841a28b1104a9 0x24f44748de50ac2 0x1a1c70189311182)) (q (w 0x13fc280840d01de 0x95602480230d06 0xef6238839b1541 0x22421e5c3fb11d1) (w 0x171c27282ff07de 0xef42068d1f0802 0x235c1e580ef0a0e 0x1584474893d1c06)))) (q (q (q (w 0x168440787e30ece 0x20343e78ab31152 0x95428b80491332 0x24544608931126e) (w 0x1a0c00e8023158a 0x190c3cc80de85ff 0x8c1d582ff15aa 0x8e34182550a2e)) (q (w 0x1e1428e845906c5 0x1f8c01189290c0a 0x23a44cc8321101e 0x24c449b88c1127a) (w 0x95428485171c06 0x741f3868309da 0x21e44cc40238092 0x24dc2b085db0d0e))) (q (q (w 0x1a0c011839f1262 0x2b7a011c68b0092 0x8c341804981c2 0xfdc1228d2484ab) (w 0x108c40180571b56 0x12dc16a80a30856 0x84a16ac4e5005a 0x168441242ff8856)) (q (w 0x175c25b826906fa 0x72412d43639c6e 0xa3c0498869179e 0x1e841fb425b895a) (w 0x9e013880300a2 0x24f446b82d71121 0x176434a88c111d2 0x28404680571ae6)))))) (q (q (q (q (q (w 0x96c25b8095004e 0xb541b184fd0846 0x151c2a285410d06 0x8bc17f82550d0e) (w 0x1a2c00e80230c72 0x2361b88dd0804f 0x38dc2158d1f01c9 0x12fa072c4e5096e)) (q (w 0x358c2128ce713ee 0x35cc10485d9068a 0x18404680a100ae 0x7b40f48e691132) (w 0xd242018401006a 0x38dc21584231a3e 0x151c2a28095095a 0x95401380e50d0e))) (q (q (w 0x19043418541003a 0x6dc73441e98046 0x108c03080570332 0x7b642885050856) (w 0x2004300842b1c45 0x1012104c05300a2 0x16b40228d1f0692 0x82442881ed0a0a)) (q (w 0x175c1358e1085ab 0x151c434809309fa 0x8c32086830a82 0xb5c3708d0c85af) (w 0x151432081e905aa 0x9c07286870a8e 0x74011854104aa 0x1a2c3418adf0d06)))) (q (q (q (w 0x2b7c320804c804f 0x9e34180270046 0x134400283e50801 0x28c4bd85cb0292) (w 0x139401684b7064a 0x8c2118ccb12ba 0x140434384ff1a3e 0x43c06f404d803a)) (q (w 0x1a0c011813912ba 0x3382072c0270a02 0x24a42f38b01153e 0x24dc46088e9127a) (w 0x83430181890352 0x56c02b86d30332 0xd401280110206 0x52400283e5080a))) (q (q (w 0x108c665895d01ca 0x4e434384ff1a3e 0x12dc26c86830046 0x9c280804d1782) (w 0x4345ab4035803a 0x8c3418139006a 0xd634580270a02 0x145c341864115a9)) (q (w 0x28141c8404d8046 0x8c00e85af12f6 0x40e22a893681cb 0x52603384290e51) (w 0x24a46f8855f0871 0x28140074189927a 0x180c0c441e98b5e 0x29420083bb15aa))))) (q (q (q (q (w 0x7407280050292 0x13428b85150a12 0x9c01a81db094e 0xf92072c6830046) (w 0x29400784011a92 0x7a4002819f0c7e 0x129c25980e5002e 0x145c28a801d009a)) (q (w 0x8c013803503b6 0xfc450d40058d16 0x18e44cf822f1006 0x34a2013c5470a8a) (w 0x23a449e892913ca 0x34b442540359182 0x180412280511c8a 0xec41d6800b0b5a))) (q (q (w 0x17442ec8034809b 0x940088dab0c82 0x15142a0804d0c9a 0x12425a84ab0a8e) (w 0x741d680270d0e 0x1a0c0118005073e 0x16b4022864c804b 0x2b7c320820903da)) (q (w 0x12bc2558049004a 0x15142a380270d0e 0xeb401186830a82 0xd2012c01d000a) (w 0xd649b893d0bce 0x36da024c5af0291 0x12bc09c82cd1ace 0x1a0c01280490d0e)))) (q (q (q (w 0x7400283ad0046 0x9cc5ed8594804b 0xdf42e840499336 0x724081404d8016) (w 0x90411d8275037e 0x126024804d0c02 0xd2026c0431961 0x1a1c0248687073e)) (q (w 0x151c00780e10c82 0xec401186830a8a 0xd6012801d000a 0x4e44ae8e4b0a01) (w 0x1a0c0128035095e 0x1634580050046 0x182011c2870669 0x961098571038a))) (q (q (w 0x235c67382911015 0x1f3c54388a90dfe 0xee44948a39101a 0x24c4460893d0dca) (w 0x7434184fd004a 0xdb42a080050d0e 0x21bc0764035812a 0xdb434380a3006a)) (q (w 0x2f0464d80ec806b 0xe6c0124035806a 0x12631b828f13f2 0x34592818f0065) (w 0x22a404688d71512 0x1d9c3d98a871b16 0x28e440687cf0eba 0x1b941dc89291122)))))))) (q (q (q (q (q (q (q (w 0x24c4460893d122a 0x20ac024883f10fe 0x7401a84b709ca 0x151c2a285410a4e) (w 0x92c34180050d0e 0x16640e28340806b 0x6dc0fb40498ae2 0x17fc33983ff01b2)) (q (w 0x15a052c28700a2 0x68c20f8669076e 0x70c01c81bd0802 0x38dc05180dd0692) (w 0x124a01cc4e5096e 0xe441580d9811a 0x7434183710d9e 0x1a1c19f86370a82))) (q (q (w 0xe3c4484039800a 0x12dc3b384e501bb 0x27dc6708095101a 0x245437288d719ce) (w 0xe446088e9127a 0x1f42a08687006a 0x14341801d0092 0x39a01cc06b006b)) (q (w 0x29a024c84b05ea 0x121a053c2eb0086 0x2242072c293071e 0x39446b80a70056) (w 0xf2440688a90ece 0xa4c4b4849b093a 0x24543728929144a 0x24c446088e9127a)))) (q (q (q (w 0x149c01c883f10c6 0x1f42a085090d0e 0x13dc0128adb0d06 0x2b7c00e8005006a) (w 0xfe465940258d06 0x70c0db867305ea 0x2d4c181800b050a 0x4241088a990686)) (q (w 0x1a1c341836d032e 0x18dc2a385450a82 0x2e00e84e5000a 0x39c649804305e9) (w 0xd627280750057 0x2c2c48a1b1d1d 0xe7c34186870a8e 0xeb403080050c6e))) (q (q (w 0x2e0128de3003a 0x235c44884851471 0x1ff40eb8931122a 0x2ccc0d481c3036e) (w 0x84418b83eb0606 0x1a1c1b681970212 0xe7c2a385450a4e 0x1a0c2a080050c6e)) (q (w 0xdc472f40399bc6 0x24f4372884e80eb 0xe403a80e591d2 0x1a1c2a0800b1056) (w 0x741d680610d06 0x2e0128de301de 0xe61b881c304e9 0x7c201fc36d007d))))) (q (q (q (q (w 0xa142d381b70332 0x245406e88d681db 0x3b4378876511d2 0xfc5a9803505ee) (w 0x12c414282050072 0x142428c8d9109f2 0x150431b80610016 0xeb434180050d0e)) (q (w 0x1a0c56f801d004a 0x224422586ca8017 0x23a449e891511ae 0x2e345800a804b) (w 0xdb418783af085d 0x5c34381111972 0x22446738452806b 0x23a449e891511ae))) (q (q (w 0x1a0c01ccb171182 0x7401685410d0e 0x2c2a3800f006a 0xdc406c403f8a8a) (w 0x1014011804481b3 0x124403e8865043e 0x12dc217825b00aa 0x36464488990a0a)) (q (w 0x1504341803f06e2 0x1431b8017002a 0x3c01a801d005a 0xb62a2800b0a8e) (w 0x1bc43d884c71229 0xfe4fc8ca70776 0x1d9447482b71151 0x219420380430de2)))) (q (q (q (w 0x7405c803f00fa 0x1a0c31b85410a4e 0x1ac00286870a12 0x15142a3800f002e) (w 0x12cc04980ab094e 0xfe005802d09f2 0x24f206ec1c90ae1 0x11fc46088e917da)) (q (w 0x37403e88650802 0x12cc049803f10d2 0x1504293801d094e 0x13e428486830d0e) (w 0x3c016801700d6 0x142a285470016 0xf24454402d8d16 0xfe46088e91252))) (q (q (w 0xbd45e786730bb2 0x212c1fe83f307f2 0x15c1428c9301ce 0x166403e406b8762) (w 0x1ac06c80e480fb 0x1a0c31b8b530956 0x2440778b9b1c6e 0x378c0838687006a)) (q (w 0x2c007801d005a 0x2e00285450a8e 0x1a2c00584af0059 0xb6372803e8017) (w 0xffc00b8c950ce5 0xb405282830226 0x23c25b84e505ee 0x9941b8836d1406)))))) (q (q (q (q (q (w 0x1a1c27f85010da6 0x1a4341801d00fa 0x2c002863700ca 0x235c6738534806b) (w 0x1ae460893d0dca 0x246002800b04c5 0x92052c4e51835 0xb405280cb134e)) (q (w 0x163435885090d0e 0x1ca428c8113077a 0xd4032800b0122 0x74002807d0c6e) (w 0x139402440358d06 0x136455d404982e6 0x3bc07240cb803a 0x1ac401a80171542))) (q (q (w 0x2c03486370122 0xd634180050d0e 0x20a2048c48f0625 0x10bc01d855d0922) (w 0x43c26a80910022 0xee27f85010fa2 0xbd404a80d301cd 0x102c021806b1ba6)) (q (w 0x13940b98259091e 0x3761b786d280d7 0x1464284868700d5 0x139401d8d9104a6) (w 0x74341807d006a 0x141a035c00b000a 0x3b605881110122 0x1b441de86630801)))) (q (q (q (w 0x43c1b780dd0a0e 0x1f427280ed00d6 0x2c341801d000a 0x224471c88d680d7) (w 0x11e2081c93d122a 0x224446b81710522 0x358c673893d122a 0x318c3698113868a)) (q (w 0xec26c806b0d0e 0x1a0c03e800b006a 0x96201dc01d000a 0x1f44087803b08ea) (w 0x2c34184ff0a02 0x161c454403b806a 0x1b941dc88d71252 0xf4c3fe88c1127a))) (q (q (w 0x358a09cc045080a 0xc34081c3450206 0xa243398a990476 0x1f412c848f0272) (w 0x4e66c885190a12 0x1a1c00e80d101d9 0x37409c40d1800a 0x1ac06580350d0e)) (q (w 0xec6c8825301a2 0x74002807d0016 0x33c12c40ed8d06 0x32c06880ed0c6a) (w 0xec28c8d9104a6 0x74002807d00d6 0xee01a800b0d06 0x1b4c331862f01b5))))) (q (q (q (q (w 0x172c0ad84d10da2 0x12dc04880a3011e 0x1a1c072406b89ca 0x1404341803b01de) (w 0x494448408f8016 0x2461a2893d0772 0x1ac07786870da6 0x1a0c03e803b09fe)) (q (w 0x2c280801d000a 0x77c64783b4819f 0x197c33282f90372 0x56c36882cf0592) (w 0x33c31a8773021a 0x12dc26c8c89011e 0x13fc280806b1782 0x2c341801d00fa))) (q (q (w 0x14343833f006a 0xdd4369406b8076 0x33e00586d2811f 0x56c068c3bd0a0d) (w 0x1cec01680a5019e 0x1403e8687011e 0xec01a800b0d06 0x12cc649408f803a)) (q (w 0x198c368843102aa 0x1de405280430816 0x23c3178635005a 0x1a0c002807d0d0e) (w 0x146401d80350016 0x74272806b0a2a 0x10c1e9802c811f 0x296247840b0802)))) (q (q (q (w 0x18bc331804d0059 0x1de41b986d30da2 0x1a1c0478b91014a 0x2c341800500fa) (w 0x145428c803b006a 0x23e00e84e500d6 0x1a0c00580cb0049 0x7046cb40258d0e)) (q (w 0x37c462f8bd4814b 0x2304474893d1122 0x1a1c06dc345019f 0x1ac284808f0d06) (w 0x49c3a940e58076 0x201c3be899704a2 0x37c446882df02e2 0x24f448a83b91122))) (q (q (w 0x218c49888c111d2 0x3b601681d3107e 0x1de407684d914b5 0x1b4c301862f0c6a) (w 0x74341802501ca 0x2c00286870ca2 0x1464284803b006a 0x1ac6c882230a2a)) (q (w 0x38c3bc4035811e 0x235c14886de8077 0x25402188c10dca 0x1ae27280490812) (w 0xd6c03581131cb1 0x43c084848f1ba6 0x13fc2808ad708e2 0x1a0c002868700fa))))))) (q (q (q (q (q (q (w 0x2c631801d006a 0x1d8458480d280d7 0x68411f408f98c6 0x34b46e9835b01a6) (w 0x1a1c00e808f06da 0x1b4a047cc63000a 0x23c02480cb0206 0x14646c884b101ba)) (q (w 0x1f4631806b0a12 0x1a0c00286870016 0x1ae00e80350762 0x141c058810f0599) (w 0x1ac72986370c6a 0xeb400580050d06 0xb2035c01d006a 0x13942048043142e))) (q (q (w 0x1ac343868300fa 0x123c034806708e2 0xd427f8ad7000a 0x3962047c01d0016) (w 0x1404077808f0122 0x1ac34386830016 0x1ab4024408f806a 0xb1467840498256)) (q (w 0xb427d8d970c9e 0xfcc1fc804308fa 0x1241b882c30ef2 0x1a1c36987e902e6) (w 0x2c341800500fa 0x288400e83b1075a 0x23c252851900d6 0x36c3694049806a)))) (q (q (q (w 0x2c04785090092 0x12603586830d0e 0xb3a047c0431925 0x1e5404780250372) (w 0x249c016803b0fd2 0x3c410185090a32 0x18dc31a84ff0a0e 0x2884024862f1ca6)) (q (w 0x14343868300d6 0xd41d883ad0016 0xd7c005c68b003a 0x244a012c683000a) (w 0x12dc0518b431ae6 0xb6002801d09ca 0xe201ac1071341 0x1a0c01a80cd01b2))) (q (q (w 0x1a1c012833f0a82 0x151c005802d00ee 0xe65a18e60805b 0x740058979005a) (w 0xb63418adf000a 0x364427b80c515bd 0x1a0c002800b005a 0x22a419d804c805b)) (q (w 0x30e4406875d0ff6 0x235a01dc5d90cd2 0x2ac05c8ce708a2 0x18409e8cf102ce) (w 0xa4c01d8a290f22 0x18a446088e9127a 0x151c2a2854100fa 0x9419f83ad0d06))))) (q (q (q (q (w 0xb425a84ab0d0e 0x2c00e89790072 0x36ac2eb403b800a 0xd409e806109fa) (w 0x12d401c803b00ee 0x151400589790c52 0x7401683ad0a8e 0x143438025067e)) (q (w 0x15c14286708077 0xfe40fb40499686 0xfc5738287036e 0x9c0308a290bb2) (w 0x151c03b82f7006a 0x9419f802d075a 0xec0248d0d0d0e 0x744bc868300fa))) (q (q (w 0x9e002800b0c52 0x24f40c0877d1b8d 0x13f409e816711d2 0x9ac6b185d719ce) (w 0x9c05186cf068a 0xec6868b170092 0x1f400589790c52 0x9419f801d0d06)) (q (w 0x312012c0050d0e 0xc1c0128d9109ee 0x96345800b000a 0xd1c71685d90f21) (w 0x2304474893d11ae 0x744bc86870d06 0x1ac4070806500d2 0x2c66580050c52)))) (q (q (q (w 0x1a2c012850101de 0x9c28c8038804f 0x74002800b12f2 0x18a41308e3c804f) (w 0x25740138025000a 0x864002402d8016 0x123c214802e806b 0x364428c8b4301be)) (q (w 0x1f4013802d0c52 0x2c341801d000a 0x139404f802a805f 0x5541b989df019e) (w 0xbc02f86d3068a 0x1a0c00e8687006a 0x25bc2848027004a 0x18a428c8b43175e))) (q (q (w 0xb46c880050016 0x2e48380058d16 0x316200ec2fd1209 0x167c24a40258b42) (w 0x35d2013ca23113a 0x176c013402b837e 0x36ba013c8b50ac2 0x1a14013402d85d2)) (q (w 0x24014890311be 0x291a013c0050016 0x9c482402f8f16 0x1c4c4844027800a) (w 0x353c18f403591be 0x9c31b800b0052 0x167467e4027800a 0x9ac1398c8d0bae)))))) (q (q (q (q (q (w 0x151c2a2854104de 0xe600280290c82 0x1df201dc59f0675 0x396c14c87f90302) (w 0x242418d86411196 0x227407088df0daa 0x30c418f89050076 0x2c01480270072)) (q (w 0x304c45a403f800a 0x242444e803f005a 0xc7c07088df120a 0xec01c8c310daa) (w 0x9c00580050052 0x142a28547035e 0xdc43478310804f 0x1943228d710d9a))) (q (q (w 0x2c01480270012 0x190c0d7402d800a 0x23941a388d28073 0x9f42ef8656807f) (w 0xdcc395895a8093 0xdcc67b404d8da6 0x222a02fcb130c72 0x1b42030c8b517aa)) (q (w 0x232a035c6d318a6 0x106c504407d945e 0x23e03383dd0612 0x26e43b7865d048d) (w 0x28e340800a8123 0x241400e812918fd 0xe436940b19206 0x14014802d004e)))) (q (q (q (w 0x5bc51e40398016 0x1fc43e38531074e 0x203c40889b91986 0x23bc47385610c12) (w 0x23f44848903120a 0x380c418887510a6 0x3c1cb842e8173 0x32e0ba8220818b)) (q (w 0x24014859f0099 0xcfc065404d800a 0x41c02b804d0d0a 0x13fc06280630836) (w 0x17ec00280090a02 0x2a840628728809b 0x2e4551400f801e 0x244848905003a))) (q (q (w 0x2c36c8e03000a 0x69c10e40638146 0x18c28484ff009a 0xa40138d1d01ae) (w 0xdd436386d90146 0x2c004802d0072 0x167450b404d800a 0xb4363804d00c7)) (q (w 0xe400580050052 0x4c008800e809b 0xa401680271396 0x3e00580050012) (w 0x1b1c026808f19ed 0xa40168039001e 0x3e002800b0012 0x1401486970d31))))) (q (q (q (q (w 0x46369837300ce 0x4e005800f004e 0x2424482801d1545 0x4c026c6030073) (w 0x2c36c80a31c06 0x1034058408f800a 0x23c058c50917a2 0x1b64701800f000a)) (q (w 0x4c30180a30016 0x2e62cf81e0811f 0x1002062c39b07bd 0x32e2ce83cf0d22) (w 0x1a4459180e70069 0x2a840a886850d26 0x2401480cb0d5a 0x3474047800f00ce))) (q (q (w 0x9c00280a31a42 0x360a065c00b0db2 0x33e2ce83cf03c2 0x33c3568d551541) (w 0x347469080cb00ce 0x140048029004e 0x28c00586d9001e 0x4e00986c7011e)) (q (w 0x18bc0518e030099 0xa401380130d9a 0x1402047c0050016 0x1b440ad808f0a12) (w 0x23e00780270026 0x10146c180430069 0x56c3f48d2101a2 0x1b441b986cd0c5e)))) (q (q (q (w 0x28c00780270026 0xa4047859d0012 0x132009c00b000a 0x18bc0518e0317c6) (w 0x9c00780130022 0x2c4002800b0052 0x18bc701860317c6 0x9c00780130022)) (q (w 0x28c002800b0052 0x242548028801f 0x1a3c2c64011800a 0x2c4c0cd801107be) (w 0x3c31c86cd0012 0x1400580270052 0x2d442f183368023 0x1742009c05f0852))) (q (q (w 0x13622789ff1766 0x442ce858f0a02 0x28c21980131842 0xa40078b130c72) (w 0x2c004802d004e 0x1a6c2c74011800a 0x4428084d1009a 0xb40098c2113be)) (q (w 0x2c4c21980a30012 0xa400786390d9a 0x160058027000a 0x1ac2005c36b0da1) (w 0xb6c448400f8c82 0x5140a182bc8023 0x23a44fb88c08027 0x231c67088ae804f))))))))) (q (q (q (q (q (q (q (q (w 0x1363b38120805b 0xcac13f86f30705 0x23e340894080bf 0x24c2051cb310d51) (w 0x2c649b892912ce 0x32e2a680050aa1 0x32a067cbcd1631 0xfec47040d182c2)) (q (w 0xcac34440d3919a 0x366598890881af 0x36e0c985e70e71 0x37628685a51631) (w 0x22bc4438bd7118d 0x21b4689830e81c3 0x39e1a988ce81cb 0x3b647683391891))) (q (q (w 0x14078cb0311f9 0x2abc66c41039216 0x250449081710a5a 0x34a083c89311b2) (w 0x33a069c9110bc2 0x7f418040cf82e2 0x44e2968d34821b 0x233a092c7391865)) (q (w 0x14cc29488db000a 0x104c30c85c0824f 0x4e66c28b648253 0x16c1eb816109a5) (w 0x137c1ea859d099e 0x13340b083d68287 0x41e06c8106828b 0x2b1a0a4c683035d)))) (q (q (q (w 0x37a0a8c4c30a76 0x8d40f940df8292 0x59e0b5825082b7 0x13ca0b5cb670891) (w 0x11ec36841738932 0x2412095c12b0d9e 0xacc153403d807a 0x37a0bac2a30632)) (q (w 0x1434551418186e6 0x97c35f41898916 0x152406f41978d76 0x55c68c419b8a96) (w 0x10c5c780c114ee 0x6863c38806833f 0xdc41b980a501bd 0x16440d48a36814b))) (q (q (w 0xb9c18e41a38c06 0xf5401280de834f 0x72a012c5490a96 0xf4c4fc41af8b36) (w 0x18cc31880de836f 0x7042cd8c16837b 0x19cc22085ce8387 0x16320e2c6270be6)) (q (w 0x181c49b41d78b92 0x77e0b18adc83b7 0x78631d863d01bd 0x75e2238d7903ad) (w 0x133a02dc05b07ad 0x35f20f4c4d3028a 0x2c620adc19902b6 0x33b20ccc50d1822))))) (q (q (q (q (w 0x7b648588ff003a 0x31520f8cb2301c9 0x2ac445940a18142 0x37a0fec8bf110a) (w 0x27343688da90a96 0xdbc1b680de8407 0x80e4e68203040b 0x155407d84590f39)) (q (w 0xd9c6264209936e 0x86631d8b54841b 0x87637383a50e05 0x87e307845b0ca9) (w 0x54e0aa8153059d 0x556315862d01bd 0x672110c2eb1b95 0x37a0cec1c10b36))) (q (q (w 0x32a111c47702c2 0x934339422f88f6 0x8fe0b180ca8477 0x343c6868ae101bd) (w 0x91631a8c628483 0x1e7c02e853d11e9 0x91e23182010e9e 0x7a2129c27f04cd)) (q (w 0x16741ea8be308f6 0x30c01b425589be 0x24e0498c54806f 0x297a061c52d11fd) (w 0x32c0958a4508ee 0x30c431c8abf02c6 0x80e36a82028257 0x96631f864101bd)))) (q (q (q (w 0x22ba12dc5491ac1 0x2252114c8490452 0x221212fc2df05c6 0x203212fc25f0bfa) (w 0xb744ab832b01b6 0x176c0178ab281b7 0xdbc06f402f84fe 0x9961ed858c84c7)) (q (w 0x7446584170fb1 0x2c9c46f89051216 0x99e62f8a2a803b 0x38e00b806701c5) (w 0x23bc24584170ca9 0x50c32e880f0fe2 0x6c482890b1212 0x1a047018029000a))) (q (q (w 0x9ac05c803484d7 0xa4002801b0d02 0x9ae002890a806b 0x1400d881511bd) (w 0x26c432e426f8d0a 0x35d4301890b1212 0x2e4076868103ba 0x776002801b0052)) (q (w 0x1be40708c9d1a65 0x197440688130ece 0x3860d4890b1212 0x167c34081dd03ea) (w 0x1a1405c80ed162e 0x776002801b0052 0x3b458b868101c1 0x6c01486850172)))))) (q (q (q (q (q (w 0xecc32e40e1800a 0x7cc168818b1212 0x2e42cf868103ee 0x1400d86850052) (w 0x11120c5c04101c2 0x242432e88130df2 0x62c13b81dd05a2 0x2e407686810082)) (q (w 0x1400d80290d0a 0x36c42a181bc8317 0x9bc070818b17c6 0x241201ac0350052) (w 0x9544e4401d803a 0x1400d801c81c3 0x62e01480b9003b 0x77617980bd141d))) (q (q (w 0x51e40c89b9028d 0x320a0f9c90b0666 0x7ca05fc4e3017e 0x180c0c581bd03ba) (w 0xa4002801b0d02 0x34c6f9418b806a 0x24440c8845139e 0x15e2048c90b01da)) (q (w 0x24407785030a12 0x142c683df0736 0x51c422406780ce 0x1a1448580670a4e) (w 0x62c2cf801b0d02 0x140148035017e 0xdfc077809080cf 0x1a1434080051416)))) (q (q (q (w 0x167c03380df003a 0x274c002801b0052 0xa42cf818b0056 0x315411580e2803b) (w 0x163c2c681bb079e 0x167c0708005142e 0x6c34081f280cf 0x6e01480050172)) (q (w 0x6c301802b00cd 0x6e0148035003a 0x49c466401d8d06 0x19e0de8592806b) (w 0x89429784a117a5 0x1d1c38686e30096 0x9ca025c7890f1a 0x13341bc409182c6))) (q (q (w 0x58c03740bf9b82 0x138c4a183dd171e 0x1bc41380be80df 0xbbc2718b8f1286) (w 0xf540d189c880df 0xcac5a540bf8b3a 0x1a0c48240d38242 0xcac1488a9c81c7)) (q (w 0x34e0c980d28243 0x13c408d838d12c5 0xa44069412789e6 0x1b7435040d385b2) (w 0x1360268c9e828f 0x942090c2d90241 0x25245d3418b8eaa 0x37c31d8a168347))))) (q (q (q (q (w 0x14ec6d241dd8676 0x237c3a0888a83e7 0x291a112c90911fe 0x28fc0a4422b92d6) (w 0x6144a041498336 0x224c3b58916830b 0x3c449088d91c76 0x2484294891684ab)) (q (w 0x194065800e84df 0xdcc4cd400f80d2 0x33600a80cc84eb 0x45200ac0150229) (w 0x44462a4017802e 0x27604e8c548223 0x315204fc09f18a9 0x42c62a40c7818e))) (q (q (w 0x3fe07f8c548217 0x173a082c10518a9 0xa8c5d341158c72 0x5de085817684fb) (w 0x4a2141c639142d 0xb7402f41298ace 0x87e2af821e80bf 0x49a026c2d30099)) (q (w 0x1b543674127803e 0xdc07f8092850b 0x1c441ac810c806f 0x43614c86eb0dce) (w 0x171c30586090ad5 0x63c10e42898b8a 0x87637485750ae6 0x67e17584e1033d)))) (q (q (q (w 0x2e3c23b81630a9d 0x30418e802909a6 0x1a0c177806f09c6 0x23a434188de851f) (w 0x18541aa86bc8533 0x8fe239823e8547 0x1a9a095c9ad0255 0x26e43d689c3054a)) (q (w 0x3372152c55f0f9a 0x188462542a78a7a 0x2145f842c393ce 0x2dec0ac8016858b) (w 0xb340ac8014859b 0x1664247866e859b 0xb5e000829885ab 0x37a16cc6830a41))) (q (q (w 0x130216dc5430a7e 0xba624c850d0f96 0xb6635182d90dc9 0xbd62cd81c10b25) (w 0x2fa217bc6830011 0xbfe07580e902ae 0x1b640f5825b0291 0x7ae65d86a88293)) (q (w 0x9762c1825d0afd 0xc061c482770ce9 0xc0e44d8ccf1165 0x2a2a131c2630da1) (w 0x143424c81990b76 0xc262cf89d2860f 0x22b2188cb811d15 0x23144a0893b01b6))))))) (q (q (q (q (q (q (w 0xc7e00482988627 0x1b34367836d0335 0xcd62d089d2864b 0xcde04d800312e5) (w 0x174219cc5a1143d 0x6c598433b8c4e 0x2e9c0778322867f 0xcfc01d82db0a02)) (q (w 0x2e4465835d120a 0x2414c890b0052 0x37a191c5091662 0x189c50582db04c2) (w 0x74130c59f0076 0x2cc401485090646 0x20443e381ec803b 0xb6e4c8841883db))) (q (q (w 0x24ac49c86051265 0x1f3c46e8ba68647 0x1448d8da1101a 0x16a4302892d1146) (w 0xcfe2ce83230d86 0x20343e78a87174d 0x2294002891d1b42 0x16a419f8935124a)) (q (w 0x380c2ce83230d86 0x1a0c480432381c6 0xcfc341803c867f 0x90e2458242807b) (w 0x8ac55643419b42 0x230a1a4c3030457 0xd241acc8f9005e 0xbc45c434984fe)))) (q (q (q (w 0xd64181c3030a1a 0x1a0c44e43598692 0x38c13e835986b2 0xf4701859f0646) (w 0x22941a0891c86b7 0xd6c497893311e6 0xf4701859f0646 0xd0634189028647)) (q (w 0xd061a0860701c5 0xc8c002835b8e5e 0x36c5d343238d02 0xd7e5ec89b486bb) (w 0x194c36985270ab1 0x5c46e38389068a 0x1f1c37c86030656 0xd8e16f88111026))) (q (q (w 0x2ab21bec8bd1292 0x38c286837d06c6 0x7f64e481fc86ff 0x32640fe8cb70f81) (w 0x180c06a837d06fe 0x7f628680e30646 0x11c0748359111d 0x1a4c0df81f11c06)) (q (w 0x180c071858f0d06 0xdb426484cd0646 0xf741ea80df0572 0x25c40fe8325000a) (w 0x180c191858d0c06 0x2524745885e81d3 0x50c29386b283fb 0x24d401e86031592))))) (q (q (q (q (w 0x3684499436d8682 0x1e0c4dc87c706da 0x1448e80e30efa 0xdf21b6c341126a) (w 0xdf6447800510be 0xdb41a28bd50531 0xdf449982850406 0x180c4478685117a)) (q (w 0x38c1a08935007a 0x3a401f805e8407 0x22f4340893310be 0x1bc17982f1114a) (w 0x24d4002891d0406 0xfe01e80e30682 0x225c01682431191 0xd22016c299068e))) (q (q (w 0x2f9c07488a10606 0xbc41798603007a 0xfc07185dd000a 0xe0c3c0825281d3) (w 0x80e2ee827f0622 0x1db408683a1087d 0x50407c80f5078e 0x203c40385bf03fe)) (q (w 0x20f471681eb0272 0x2254286848b1d16 0x211c450889b112e 0xb4101882310d6) (w 0xb44074829915e6 0xf45f3806f0c12 0x1417882f30c06 0xb601f80e30bba)))) (q (q (q (w 0x23e4461802f1155 0xbc401f80e3005a 0x180c01e8be705e6 0xbc417983410626) (w 0x5ac5f1402d8d02 0x1141ac83d509be 0xfc01e80e30646 0xd6c002827d1c06)) (q (w 0x2f8a017c02d0d02 0xbf46174025804a 0x22d401fc9091116 0x180c701802f004a) (w 0x364016803d01c6 0xd6c34080050d06 0x1b34485402584fa 0x9941a0899d0d22))) (q (q (w 0x2f9c191858d0d06 0x9ca016c03d0c06 0xf7426886d302be 0x380c01f402f8b1a) (w 0x6fc02382ff01b2 0x14017819b028a 0x2f9c2c7868301c6 0x1a04301858d07ba)) (q (w 0xc8c016803d174e 0x1a0c1a0890b004a 0xb623b8ac8804b 0xfe3678d410d99) (w 0x196a022c5dd0455 0x1eac3f884f10b6e 0x9bc53387c10f8a 0x9fc02289171242)))))) (q (q (q (q (q (w 0x240c06c889d0916 0xd6c00280e311de 0x1a0c05c83410206 0x116340803d004a) (w 0xa6c3d983930981 0xc1c0cc880d053a 0x2ba023c5291632 0x342c682890776)) (q (w 0x1f8c2b685bb0b7a 0x203c39987670f66 0x180c0fe8291101a 0x216448e88cf0bba) (w 0x11c46440af906e 0x2bc53388f3105a 0x1a9440887c700e6 0x380c47e8b9d0af6))) (q (q (w 0x1a0c5d3810301b2 0xd6c00280450d02 0xf407183410646 0x9bc0274045804a) (w 0x15dc14883bb000a 0x33d42c681031282 0x11e3418681174e 0x13e56480910509)) (q (w 0xd0401e8025008d 0x23a023c6030646 0x5dc14c40738682 0x1ad41e781c706e6) (w 0x163c6a38a171156 0x24cc5d380b90b1a 0x180c02380730d02 0x11401e80e30646)))) (q (q (q (w 0xdcc6a986d2808f 0xfc6a38a170d26 0x19406582b880e7 0xd74071408f80d2) (w 0xa441834091808e 0x14a42ee8685112a 0x2bc0398896815f 0x229445680051142)) (q (w 0xd0419186030122 0x11c022803d01c6 0x2960528d568123 0x203446582910b45) (w 0x1a0c08180a503fa 0x38c1a08ba7000a 0x1140488047004a 0xd043978323007a))) (q (q (w 0x22dc1b181fc808f 0x1a14002890d0a1a 0x2fda048c919111a 0x17340dd83cf016e) (w 0x2e9c6da858d142e 0x139c17980430056 0xf419186030122 0x243428680e3008a)) (q (w 0x11c1a08919000a 0x36c45b402b804a 0x11c015889f01c6 0x2332015c685004a) (w 0xc8c301802b00e6 0xd0448c8045007a 0x11c5bc8047004a 0xd9c06f4025804a))))) (q (q (q (q (w 0xf6186802b86d2 0x17442ea84750859 0xa641908bc8808b 0x1ce5a488fc808f) (w 0xc7a048c1f301cd 0x5443b38921071e 0x245c35e80ad1036 0x296449818511b2)) (q (w 0x24635d80910d79 0x2b62b2829f0df5 0x2be241852b0aa9 0x1eb205bc2eb1911) (w 0x1d2c18240e789de 0x21d4341887e81d3 0x1a0c4ab890481eb 0x39c47f40f99372))) (q (q (w 0x1a0c48080290abe 0x7ec07c82d90676 0x25242ec879b114e 0x26e41498955069a) (w 0x36453740e78ede 0x39c341826a81f3 0x26e435180f881cf 0x2faa073c68301ce)) (q (w 0x14073891f1372 0x436113879a81f3 0x1c2438f874f066d 0x1dbc14981d50dde) (w 0x338421e801f01ea 0x26e419086a90246 0x16d43ad8321055a 0xa4c4dc8ce105b2)))) (q (q (q (w 0x218c61a8a7a8273 0x3d43d68139012e 0x338421e801f01ce 0xab44dc86a90246) (w 0x4e63ad82930642 0x3d438f81d50ddd 0xc843548ce1087a 0x4e40428c151372)) (q (w 0x1aa4091801f159a 0xa4c19082ad1372 0x52c086401f8eb6 0xc1404580fd00b2) (w 0x1cc43b782931472 0x84384874f0dde 0xc84354843d01ea 0x7c4dc8ce10466))) (q (q (w 0x4742b787ad09de 0xd343cd88a702fa 0x1aa400f876f0526 0x7e4dc8ce10642) (w 0x3e400f80e7127d 0x248459b8916803f 0xb1c05b82ce8043 0x216082805680b3)) (q (w 0xba045c62f007d 0x18e40cd89ad0d22 0x1634016804e805f 0xfe36c803e805b) (w 0x1ec44dc832b1549 0x1fd4160404f8982 0x25404980ab098a 0x7442eb830b0b86)))))))) (q (q (q (q (q (w 0xd141b780df079a 0xd458982910bce 0x16341dd804f0a4e 0x36431c858f0352) (w 0x23f435b8103000a 0x6ec0178ba71212 0xb401d83090b1e 0x18e401f80e30d06)) (q (w 0x369c01a40b78b3e 0x39c47e8765009e 0x40c00280d91212 0x2dc5d382990d6e) (w 0xb4341803f01c6 0x163c1dd81a9005e 0x167c31c83090b1a 0x138c0a3402d8076))) (q (q (w 0x24199402f8d02 0x255c01040358122 0xa6407389088043 0x1ecc4dc80210012) (w 0xbc01a881b1032 0x1cbc3018627120a 0xeec3408683174e 0xa441698a7c8043)) (q (w 0x255c49088d9122e 0xa644f68908805f 0x1a0c5d3802f0012 0x29ac465403f8d02) (w 0x2464068767009f 0x252414c82f71661 0x1a0c5d389b901ce 0x2dc3b2804e816f)))) (q (q (q (w 0x1cbc4848683174e 0x163c0d486810d06 0xb42cf82f30042 0x2b9402340218172) (w 0x574049809503e2 0x1a145d386811a82 0x99c4aa40478d06 0x59433783450bb2)) (q (w 0x2a402981310516 0x13e03d82770126 0x3fc5468b431ab5 0x11c2688691009e) (w 0x1a0c5d380d9020e 0x189c07086850452 0x1492023c6811abe 0x2fcc1bb86f5026a))) (q (q (w 0x11c004854304c2 0x189c60b81bb1abe 0x1a0c340802d0b3e 0x11e01d80df0172) (w 0x24c00e80951791 0x2fcc572890915e6 0x13e6af82290012 0x36408381ed13d5)) (q (w 0x278c1468ace80a7 0x2bcc0dd815b003a 0x240278ae51212 0x8a45d3803b00a6) (w 0x24142cf80e10082 0xb434086850d06 0x37c023801d8172 0x8401d83db07ba))))) (q (q (q (q (w 0x29466a80348083 0x1d944a24047920a 0x13e14c890901ce 0x13c17b8091005d) (w 0x11c301858f0352 0x1a9a017c72f120a 0x26e43ad87ad1942 0x8a41958a6b0eca)) (q (w 0x11e07888cb0522 0xbdc023818504a9 0xbc60b81a9009e 0x1cbc2cf80210082) (w 0x1a0c05c8685174e 0xfa010c681005a 0x1cbc01a88191372 0xb43418b99120a))) (q (q (w 0x180c2c881a90172 0xbe2cf80210b1a 0x742a18d1d0fed 0x3840f484e300a6) (w 0x241431d80df005e 0x167c0108b990b1a 0xb434180b90076 0x179c01c401d8d02)) (q (w 0x8634186811212 0x42c080842100ad 0x214a017c217041e 0x66a01ac8630d06) (w 0xe636786cd1c2a 0x23a201dc5a103b9 0x1aac663403f99f6 0x10649e89310dca)))) (w 0x11e40d8a791569 0x1c02018c0f50061 0x3d4381404f81ea 0x24607a86ee80a7)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139650057699387),(2,2089179),(3,15089733908562725355524),(4,136903896236219),(5,1153061707239088311),(6,1396163716932083743),(7,1148547111958536367),(8,136349642858551),(9,11437233557518980227103),(10,981874339568910491),(11,981891931754954907),(13,1121524964774281385),(14,136904970133673),(15,229256563482677),(16,9187559522576672604252),(17,72846562137745039782396073),(18,136905305702511),(19,74960263815619088436625428),(20,136904634491092),(21,113262516986039),(22,1148554809949610153),(23,8670884048183659585691),(24,255039224581488759049782706180),(25,2089303612203088261587729672962052),(26,7),(27,7158160948402228273300),(28,9445881514501993226455),(29,1058472919515340958),(30,927844889882189994),(31,136351925583923),(32,9298276034506236854308),(34,8707921668563799654570),(35,1724939137335353417),(36,1657386792662163501),(37,258937625823242484991772593896565196514078413247528964),(38,2576175523413963073496557998358532),(39,1747438439814627332),(41,1769956437951479812),(43,13691617436),(44,7896062248093545185435),(45,1044962122109862046),(46,14942214005766452543494),(47,4612194975766976831529),(48,11806871069261363134523),(49,9187550532425754198174),(51,8892375605648435757214),(53,9408974521053182935230),(54,9408663732542290206870),(55,1121523315238166681),(56,69827377897575),(57,981902380739059807),(58,1148518522038804630),(59,10805821592),(60,4686036005155095937084),(61,77380144857964063674138800),(62,11437936188888562778134),(66,7527145383217088184475),(67,419238843394642178186362500446452164116484),(69,1153061708514525415),(70,1148518522038853782),(71,1148544912935313583),(72,1805985234970443780),(73,873787398487720084),(77,1243008891927830546),(78,873797844385079445),(79,959373384130699413),(80,959373384130732181),(81,1711487719396319292),(83,72846340826355751168843929),(86,227054654545955),(87,1585329197416144975),(88,13208985781440727531558),(89,10256632915856673923090),(90,10256777031044749778962),(92,136904701305001),(93,1144042963649331311),(95,5050891984594594748645059640877106),(97,119860995547231),(98,963883583579685063),(99,968380584794800279),(101,122609909481630),(102,963859941059395735),(103,4612172458870365184025),(104,122609909481623),(105,2576175523413963073498207265800196),(107,21104029887807487729592752175069577220),(108,138553096568925),(109,68727060471849),(110,4612194984565217648713),(111,13825851550),(112,1121523866067984585),(113,16712073328),(114,9298014799895232462997),(116,8032611661429480801512135193804826),(118,139650460467263),(120,119861130461267),(122,17),(123,15121652085187000624538223610226065412),(133,873801142920011931),(136,986394983572717723),(137,572025878327550011),(138,1148547663124029642),(140,9150544397105931665432),(143,230905831211037),(144,563000534647611433),(146,4612172440176251281444),(147,31606021167544139204145519899826778643484100395014),(148,13355929156956256428111),(149,1153061708111863994),(151,1058472919582498986),(155,9408893422719886155930),(161,136904701567177),(164,1148554810352132283),(166,115463853326510728799469599),(169,100616455331999),(170,132507192090782),(179,6491123774564556857594492190171161),(182,68726657818669),(185,12765570287955625041946),(186,93095110286450876052054066),(192,1148531167496429742),(196,4612194985665668800585),(197,980545229311931267331943366688),(200,11363460092572981370921),(203,210015244501039),(205,140202699579566),(206,1085494516138827945),(207,968384433085554841),(208,3121499),(209,208923920408668),(210,855786745417285800),(211,968378385771700377),(213,52178243255081260602010120081843200026),(214,4686036004055584063548),(215,72846377854951337586122914),(217,10846928735012546469922),(218,10847144907794660253730),(219,1085498367583838409),(222,132507192058014),(225,1085496718316200105),(226,8892389116999288594608),(229,819750800968704162),(230,1035923583082487970),(231,1135009372893577279),(234,208915598319661),(235,8744815164409612288203),(236,14094370921041806483550),(237,1117024657506951275),(239,118210789105823),(240,131407411994782),(243,1049443179064270998),(245,4612100383681993441312),(247,1387245035946729525),(248,9298113880736772030613),(258,140201558532283),(259,13355938164705535516714),(260,3925075450285259298399631540656125106509275154),(261,1243039128766054421),(262,1058448729051619482),(265,1040442578087477443),(268,1058472920455176358),(270,65305546098163960627262069445190795268),(271,13578415989046484197455),(272,7010586999661312336025),(273,122608902586519),(274,76170370371003161155977272),(275,1342130966160039973),(276,100067638968377),(278,11216124833512066236456),(279,131406606549150),(283,11806871062664293785660),(284,1053964920901877919),(285,596759038729728515202618851496),(287,122609909457087),(288,1153061708111732919),(290,9408924967161751363767),(291,172879228499638258845803380607088704225286),(292,1144052859925217492),(294,97318457409704),(295,1914091971288031279),(296,792373507637275007030577659936),(300,140203773485214),(301,1153061708514386127),(302,1612345298024710191),(303,98967322034233),(305,9445881505703886545070),(314,1148531167496429735),(316,11806425144722022850592),(317,11806479191216153272361),(320,11216124826914795126824),(321,77077692015109374010048670),(327,1144051208979669145),(332,1523770),(337,210015244656687),(338,126035128889809657284673589),(339,210015244476447),(341,1376296),(345,116560313516069),(347,11438098344863561375785),(351,1720571878760570927),(353,14094924830806597451855),(354,1243039129101631509),(358,119857237680279),(362,77380144857966264375173321),(363,139650460450984),(364,15704498285),(365,11990861072357764194370),(372,4612109406825978839093),(378,8892402627246200119465),(384,6491004971315210995288227581460512),(398,968378385838825625),(402,1153061708313059515),(406,77078319276470423384449207),(410,1071983718397567145),(412,69822882502625414641688712),(414,1085498367852109997),(415,16711991398),(421,1121499123834806441),(431,572007184414973977),(432,210015244214303),(444,1040435979809480854),(445,9187383869000824176793),(460,119860593516741),(468,1459208065542299714),(471,138552223965364),(476,136351522463805),(479,9445854494552153727129),(482,13208440770560141221967),(483,2292105426830165765949484571869188),(484,486445388564701225),(486,127558852665547),(496,1035941177416278210),(500,486442641329258546),(545,8633932013241286017178),(558,1657386792527847503),(559,210015244394575),(560,1148554810351870127),(582,14315177848892333588552),(593,563001636642316313),(605,178125917454405),(606,4685968447312663076937),(655,138553297944788),(681,1148521271623344298),(692,1612349146651091011),(696,1148550411634417830),(725,1030031402612367521627840618546),(742,563000534647611412),(756,202317723713613),(767,138554371817629),(776,563012082740985903),(786,4605276765550311644441555680910001317462802438),(804,7896062248093343768728),(812,15532464787827211018276),(827,616563659809352239834249511062),(831,235302065684530),(847,1441185969646010397),(855,13356478653835827306570),(860,837769596450103320),(864,1720444883556876335),(881,14351864145614343290884),(882,138555110015085),(883,14499438098204019703812),(885,14647012050793696116740),(886,14794586003383372529668),(892,3547457),(893,227055728476210),(898,77380661380294631497326750),(899,14794640053176776130566),(902,14351918195407746891782),(904,14610172612439680614406),(906,233103042428978),(907,5),(909,3219733),(910,3252501),(912,2285845),(913,28317832031714857941190544562782150670487830790150),(918,3219739),(919,17047691390),(921,231453774987314),(924,15532644931812305838116),(926,14462490573459618586658),(927,3252519),(928,4612095880082298961945),(932,3219755),(934,2080894),(942,3449141),(947,3449143),(950,3383611),(955,122106156644342787438133278),(962,13355951675504417628234),(963,3383643),(977,945890769034245210116815806546),(978,1387225244737429557),(980,3514715),(981,3416411),(982,229254751731762),(983,3468402264857372975129),(985,3449175),(991,11363464596172608708628),(993,195720317820963),(995,3514721),(998,3416421),(999,3449189),(1007,3416427),(1009,3481963),(1010,37782916801080429493280821),(1016,3481969),(1017,210564866203708),(1021,169328750534697),(1022,100066833662009),(1028,14020381282763132608604),(1029,37782916629923850497703956),(1035,1715930288813129778),(1052,139654621216831),(1053,115461271246282647860666462),(1056,195720318378052),(1067,1049460773398061206),(1069,14351958748145626693636),(1070,210015244501051),(1072,1612358492768493606),(1075,1585318752055590937),(1078,104466155413658),(1080,1896069325300359218),(1081,1603350193397932105),(1100,106663500767381),(1134,1603350194001715241),(1137,11806195461140892614685),(1159,25502392397),(1169,139652608213087),(1185,972895730301067417),(1187,3121509),(1188,208915598639157),(1189,14462598659850004201478),(1191,1058458075168858268),(1193,9408961005855381840073),(1194,208915598770229),(1195,208915598811189),(1196,1873567271356948535),(1208,1148548761293119647),(1211,1148557009375576286),(1217,563010433742094389),(1219,1085496718316355754),(1221,1630365194897940522),(1223,9372067517706553073817),(1225,195720318345252),(1227,4612100382032457539620),(1228,114857251139427585899315380),(1229,113262516822174),(1234,208915598630972),(1236,3383679),(1238,1153061708111864023),(1241,1720444883825385559),(1244,3416445),(1245,1153061708514517182),(1247,208915598639163),(1248,932356736383549611),(1250,210015244378174),(1251,9445854480257496047785),(1255,210015244443710),(1256,1148521271623344282),(1259,196819494158374),(1260,196819964190790),(1261,4685981961960171487302),(1262,3121461),(1265,37782326334113491792052260),(1267,1720444883556876367),(1271,37783101322572609528234026),(1272,11585118260682169860122),(1273,208915598811195),(1276,1085498367583789254),(1278,210015244501047),(1283,572025879401291831),(1285,1085495069049020623),(1287,1040432681274646678),(1288,2031797),(1289,1121528261094211709),(1290,968391031162069145),(1299,12618036868861838114889),(1301,11806479191216153337904),(1302,9408879931715770310831),(1304,1071986469458370723),(1306,1657386792662171695),(1308,208915598762044),(1316,1657386792662171721),(1318,210015244632151),(1329,1720444884228071518),(1332,1657386792662171689),(1334,193520355475481),(1336,9408974521053518610622),(1338,1612349146650828835),(1340,3449191),(1343,1585329197550370889),(1347,1603340847884443689),(1348,1387141674270367780),(1349,4612172461069388365874),(1352,563001636642324512),(1357,76171071248199321952534684),(1361,4612194985665668808784),(1363,1540340484101881943),(1368,1585329197415997465),(1371,210015244632123),(1372,103371939272191993635856466),(1378,1040453574143418569),(1388,32644797429120939409686569),(1389,15705358435),(1397,1153061708514156719),(1401,102266662002749),(1402,116560447602745),(1403,8892402629444485013660),(1405,1040435979876753577),(1414,1720444883825385566),(1419,102266796671027),(1420,208915598770267),(1422,855787295844130979),(1423,60755311598650549368701076),(1427,128657088454765),(1429,1711436585461702747),(1432,119860995530845),(1434,1540282755714834502),(1437,1441184320110108703),(1438,16644915299),(1439,208915598319645),(1440,1067481766225600674),(1441,132507057873052),(1446,65289410679062857581273236),(1454,1441185969645985817),(1459,8560293671679284551816),(1460,1148554259388358830),(1461,136354072600669),(1463,11437260581316170539046),(1464,1540282755714834454),(1465,119861130461279),(1466,15436775523),(1467,228706942173243),(1469,106663500800151),(1477,76775349875230528945955017),(1478,1585335794620014665),(1479,999917878961954969),(1480,999917329071923353),(1483,14647124667723489001476),(1484,1085496718383702214),(1486,16913473660),(1487,2039932),(1491,2039860),(1493,124),(1497,102266125508775),(1498,1085496718316462281),(1501,4169446102448839639090),(1505,1540282755445907475),(1506,9187478464378637303832),(1508,37782326334113491792052244),(1509,1117021365884412015),(1514,1441185969578876953),(1515,1441221703706779673),(1519,231454110531634),(1520,103371717906723775365963858),(1522,14462634706242028232770),(1534,1715923141249335328),(1538,1720444884228071486),(1540,127008559980710),(1542,117661368910023),(1543,74962256064002689709490283),(1547,1085496718383702182),(1550,8539203950212026318532644777803780),(1555,209463542431794),(1558,4612172457770047938592),(1560,1153061708111863998),(1563,1062978720179380399),(1567,117572721930475793989894150),(1575,1148550411634155686),(1576,65289927061787335118192776),(1581,1441184869865873447),(1585,1148548761762881719),(1587,131954214576300),(1588,8191322751511396016295),(1592,188022595969046),(1594,1153061708312830135),(1602,1540287703517159497),(1603,1085498367583641769),(1606,1148547113099509926),(1618,23891640325),(1639,68726724927529),(1640,855786744746107034),(1641,11363464596172743024660),(1647,25636626463),(1649,210015244574799),(1651,136351656124469),(1652,968374537346662553),(1653,1148520721666203814),(1655,1387177408398270500),(1657,1116993324109840424),(1671,1153061708111732943),(1675,1071985916682657967),(1677,855785096552505513),(1684,195720318345284),(1685,1896067126008627270),(1688,1441220604195168281),(1701,572025879535648827),(1704,97318457401512),(1707,1121523313560445097),(1708,14027415752),(1712,1153061708514443471),(1713,1474612),(1724,119860459299015),(1727,4685968447312394436646),(1732,77380661222659848177696918),(1733,1387141674135920659),(1734,968378385771602073),(1743,563010433741979690),(1744,208915598811227),(1753,229256563884123),(1756,8523364145386782736542),(1774,614076899398386931573699428514),(1779,102815747006615),(1793,138554573144173),(1802,129758144225455),(1810,1144052860462170342),(1811,1711499815500619836),(1834,136351657132089),(1837,116560446873659),(1838,103371644043211582743494738),(1847,139654621479007),(1849,13577366650333441122352),(1850,1711470125062791260),(1853,170982447480891),(1858,181),(1863,9298276034515498860612)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2441123 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17601a80f500b9 0x25601a80f50e0d 0x29607a80350e19 0x2a601a80f50e21) (w 0x2de01a80f51295 0x1baa073c0350dc5 0x3d407b40f9806a 0xd437340f7806a)) (q (w 0x3fe01a86ec81fb 0x1c8a003c035000d 0xca080c03501ea 0x3d460e403381ea) (w 0xd45cb4103806a 0xd407a8624820b 0xd407a8c3e820f 0xd407a83c6821b))) (q (q (w 0x21e01a8086823b 0x35a091c03510b5 0x91a06bc03501ea 0x132098c03501ea) (w 0x34a026c03501ea 0x49a069c0f5006a 0x872093c03501ea 0x12a09ac0f5006a)) (q (w 0x13a01ac03501ea 0x39c027404b814a 0x4e6194869e81eb 0x5061ca80ff0e61) (w 0x39bc2948005123d 0xfc37d4145922a 0x3040368b68828f 0x52e51c893c80db)))) (q (q (q (w 0x1a920a8c1db1261 0x940a8415b85b2 0x5ae1b8818082a3 0x5de1b5864913a1) (w 0x5f603486350475 0x606054873f0365 0x61603480650195 0x666367823f0b9d)) (q (w 0x1c140b0815d0ced 0xdac367847b08c2 0x6ee0b88a908367 0x8320dfc68311fd) (w 0x55c07541c7825a 0x3ae5b380d10196 0x7460fa823d03ed 0x17a432b80350975))) (q (q (w 0xd63028785040e 0x63c25d80070f19 0x169c248840a800f 0xf542a1805a83b7) (w 0x140df405b958a 0x77629985290e5e 0x7740f4c68311f9 0x35840b586d083db)) (q (w 0x7ce09682cc82d7 0x26ea0fac749016d 0x165c04541f78db2 0x12401a408b8db2) (w 0xe2c3d48a75043e 0x1f5c3f687e3049e 0x1c545dd867f07d2 0x2f9201ac55f0f5a))))) (q (q (q (q (w 0x276453a821f01fa 0x13ca024c7d70fda 0x58c4cd41fd8102 0x149c1dd89da82c7) (w 0x12320ffcb8f1286 0x2da101c45f014a 0xc3a103c2a7032e 0x26e40d1410b8216)) (q (w 0x46c07d41a39032 0x6cc00542178102 0x152413a400b8db2 0x3045c7831d0596) (w 0x66a0d9c2ef09c6 0x66c131421d945a 0x16aa115caeb04b6 0x6a119c29106a6))) (q (q (w 0x19d200dc029003a 0xaf200ec5d11aa2 0xf34062407f80fe 0x1d4c0b3804e818b) (w 0xe8c0ca818f01ce 0x1be42b9810310e6 0x1f3c543855f1026 0x20343ae8d8b05be)) (q (w 0xd4c02641678656 0x2cc406181ba809b 0xcac341801b1116 0x2f2414b80fa8037) (w 0x1cb408284f3042e 0x65c19582070152 0x201c3c386bf06ae 0x29b404d40fb9292)))) (q (q (q (w 0x3ec00182950552 0x1f1c406875d0656 0x81c38d89491022 0x8f60b78a908007) (w 0xaea11fc6410335 0x4120d8c1b1069e 0x334416742439062 0x119407d42478472)) (q (w 0x13cc27880790236 0x265c157867d052a 0x25244ee832b13c6 0x93e34188ca81f7) (w 0x157c4eb825d0301 0x95602e877684a7 0x8bc068815d048d 0xc320aec36b0c6a))) (q (q (w 0x3439e424783e6 0x15fc0bd803301fa 0x96e2b4855f0b02 0x30c20dac7c30369) (w 0x17b4029425d8dc2 0x10744e0808484c3 0x854107802f01be 0x1164a78044805f)) (q (w 0xf4042c1f30629 0x7ce06c8948807b 0x66a00ac12d0029 0x83e2a98c63042a) (w 0x3e2033c3dd00cd 0x20c03f4263852e 0x20e0df891e80ff 0x7433885991ab1)))))) (q (q (q (q (q (w 0x30dc19e85cf049a 0x182c51a41bf8386 0x105420880f4849b 0x9e4193804a81eb) (w 0x99608e82d30712 0xe12133c09b0559 0x7fa135c16906ae 0x31c447e41ff89c6)) (q (w 0x16043018c630336 0x6a41a580090106 0x2ac6ab890119d6 0x157c176836b0592) (w 0x9be1b58d571202 0x29e413780b90491 0x364352880d0f66 0x2e7448285e70012))) (q (q (w 0x4cc0f88b4c84df 0x1e8c27383450686 0x3c472e833d0d7e 0x2ec3d989a90f0e) (w 0x2034403828f0c06 0xcac4a4801b00f2 0x20c1768685174e 0x2c39780c301b2)) (q (w 0x6e0048b9d04de 0x26a400183810d7d 0x2a44403862102de 0x2ee195894900f2) (w 0xbb4137819d0035 0x63407e401b8d02 0x3ec10380f3082a 0x187400184f309e2)))) (q (q (q (w 0x201c03c89a90f0e 0xe4a4832b05ba 0x1e61b581f70015 0x20c404180d90175) (w 0x2ee5ce890100e6 0x241405d800b0e99 0x245d382fb01b6 0x1a045ce801b113a)) (q (w 0x1cbc06180fa8177 0x222c17080bb0292 0x241434282b31062 0x26a400d889d01b6) (w 0x3644a488070f0e 0x2e740048083174e 0x248c09340bb8d02 0xa3c33e8297052a))) (q (q (w 0x278c00586590f7e 0x1d743c380bb05ba 0x203440385ed0bde 0x3644828949199e) (w 0x20c5d3832b01b6 0x2e74159889d0012 0x2e342801b0d02 0x201c4d482a7020d)) (q (w 0x20c06c89490006 0xe07880731062 0x1cbc5ce857b00de 0x15ec17d800280e7) (w 0x1cbc004889d01b6 0x20340f94003973a 0xc07088ef0206 0x1e42cb80731116))))) (q (q (q (q (w 0x2e9c17d80db120a 0xacc44e88310012 0x1a1400d8681173a 0x21458e40038016) (w 0x4ec1a1400b830e 0xe34180028037 0x1ce1c684350411 0x1cbc06181a313f9)) (q (w 0x2406c8003049e 0x1a045ce868300f3 0x2040a08216810b 0x340bf84f309e2) (w 0x278c3b387330f0e 0xb4c2e6880d100e 0x22d414889490656 0x3c40f688fd0d0a))) (q (q (w 0x364001824f05f6 0x1a0c41880090106 0xaca006c681173a 0xd440f54081805a) (w 0x1c8405a40138026 0x4e403f8b5d0136 0x1f645a82d300fa 0x2be38c80af0149)) (q (w 0x19e424f80310b01 0xe2427984830ca6 0xc60b7811b0ab2 0x992057c0af0135) (w 0x219c0b884890906 0xc61698031015e 0xc601884a103f9 0x2be14884a117bd)))) (q (q (q (w 0x13d40bf839501f1 0x29d412140b58e66 0x1cb410b80af016a 0x1b4c05480b70c06) (w 0xd1401885270a56 0x24040d8801300fa 0x1e1c3e386f90102 0x204c4f1876714f2)) (q (w 0x173440688071022 0xa444a4832b05a6 0xc12782fb116a 0x20c4004808301b2) (w 0x340a489050972 0x1a0c3408b9d010a 0x75c097400d8d0a 0x1e2018c215186e))) (q (q (w 0x4dc03140798d46 0x7e420481830b16 0xbcc273804306f6 0x13cc3d780ef1116) (w 0x3c447e81ed011e 0x29a413b889d0286 0x1fc43c3859d1ce6 0x203c40388ef08fe)) (q (w 0x177459581891546 0x3640458025120a 0xc12786a300f2 0x3448180090106) (w 0x281a031c683173e 0x5245ce872f05b2 0x34001824f0d02 0x23bc0c48b9e80f3))))))) (q (q (q (q (q (q (w 0x2c9c01280090106 0x1aba040c00d120a 0x1f7c6948993000e 0x127c25080490f9a) (w 0x1a1445a8291006a 0x2414593808107ce 0xc1278079004a 0x20c400480830972)) (q (w 0x18c480800d1206 0x7d410040078d06 0x3643f288b4806b 0x3c4001824f0d0a) (w 0x2b6c5ce80070012 0x2e7416c868300c6 0x27ca001c681001a 0xb5a003c55f184e))) (q (q (w 0x396c11240098006 0x3657a80030532 0x23ba024c0050105 0x945ce8e030312) (w 0xa641df87a480c7 0x397203cc6d90006 0x138c27380f116e6 0x7c3d8802900f2)) (q (w 0xc14c8681173a 0x2a44293816a80f3 0x5c400686d915e6 0x44c3a680791116) (w 0x26fc406875d0106 0xa406c80030532 0x1a045ce8685116a 0x1a14004400d8d06)))) (q (q (q (w 0x1e600f8b768013 0x7b45e284e30465 0x2f5c42e89cf0a4e 0xd343be881900c2) (w 0x1a1434188b5003e 0x1a045ce80030532 0x34045872f0103 0x2163ae8174801b)) (q (w 0x2e43408a131739 0x2e72045c00d0006 0x1ccc406868112ae 0xa407880e316ea) (w 0x1a0c5d382930116 0x22e00680030532 0x271c3648d1b0335 0x924509895305da))) (q (q (w 0x1a0c34088ef173a 0x15ec045800d0006 0xd7c0ff888a811f 0x22d4014860d0106) (w 0xa643978683120a 0x1a142bd800d0006 0x179c61640af8116 0x143408b9d01b2)) (q (w 0x6cc44581710916 0x22d4045808f015e 0x3407186850d06 0x2be00680e2811f) (w 0x97c11b80850efd 0xa4c18c806f0172 0x2bc34188b51202 0x1a140018299011e))))) (q (q (q (q (w 0x1be4030406f8116 0x20c296883b1042 0x1cbc14c80ed0052 0x34001868500de) (w 0x3b458b80be80c3 0x1cbc000898f0452 0x340018299049e 0x263c030806f0d0a)) (q (w 0x3434282990002 0x1f2000c6830006 0x22d416982a90026 0x1d9c37c86831cb6) (w 0x269440688130eba 0x1a045ce8af30a1a 0x1a140378b17049e 0x400280830972))) (q (q (w 0x2272000c0030532 0x143448288b500be 0xa641a3800d0d0a 0x4e037824f0006) (w 0x1a0406c802101c5 0x34002802d004a 0x1f2010c6830002 0x1d943be8819029a)) (q (w 0x20c4169801f01ae 0x1a1458b8af3116a 0xa6407686830972 0x1bc127872f0006) (w 0x18a010c021173e 0x1a0c000800d0d02 0x2e72000c0050106 0x26b436a80138026)))) (q (q (q (w 0x1a0c00280830002 0x8407180090042 0x63418901001a 0x1d9c37c8b3b00f9) (w 0x203440982d30b9a 0x2bcc0518e5b116a 0x12e43428b9d01b2 0x15ec014806f049e)) (q (w 0xc14c86830002 0x4c04140018d02 0x1a0c3408009000a 0x20344d28b9e8013) (w 0x140418ba70632 0xc14c80810e9a 0x242cf8be0801b 0x20c24c81dd0f66))) (q (q (w 0x6a4040874d000a 0xb4c006876716de 0x1bc1278347174e 0x34aa004c0030532) (w 0x15f419f401383ba 0x1a1458b80130e66 0x1d3400280830932 0x343b38b6f0102)) (q (w 0x93c1a38ba705a6 0x24001829900de 0x1d02000c00103d2 0x2244460893d05be) (w 0xd9c01140038002 0x412e4009842a 0x4e0008a70801b 0x862e8802f0b9d)))))) (q (q (q (q (q (w 0xc52011c0011279 0x3d200ac30d002a 0x16e43d6811f0112 0x36cc27984f10bca) (w 0x2dc43d887b30f56 0x24545b581450932 0x14041883f1262 0x960bc80ab0002)) (q (w 0xb3200acde70029 0xa6221821b00a2 0xb60008c0f1261 0x19ca017c46f0ce5) (w 0x4a412a4051834a 0x203c0f587e304ae 0x22443538d9f02e2 0x24c4372892916d6))) (q (q (w 0x1404186b7127a 0x4fc01183b90002 0x318c301863501be 0x70416882fb056a) (w 0xb2417582e5059e 0x2a6a02fc00106d6 0x32a030c5ff1682 0x8e40cd815d005e)) (q (w 0x1840f181e700be 0xb2417282cf0372 0xa4123402f86d6 0x474740298886) (w 0x3624136803c80bf 0x1a41b5800518ea 0xfcc25b406180ca 0x13741f08c510a46)))) (q (q (q (w 0x27c0c28005142a 0xbe41d7868d002e 0xc3418a82b1025a 0x234138826918c6) (w 0x14034806500ea 0x41b582c9059e 0x453c80b0802f 0x20341dc8e2680c7)) (q (w 0xbc172802300c6 0xb2416781a9039a 0x5e000801706d6 0x22a446081930081) (w 0xc5c158802316d6 0x1400b8b1d0372 0x41b582c9059e 0x24543c38172802f))) (q (q (w 0x2c64293819b100e 0x20c3178b6b18c6 0x4a017c001000a 0xbc11c819b045e) (w 0x110c077893d0dca 0xdac16781c906f2 0x1b82020c001002e 0x284401640638002)) (q (w 0xbc0208c630c06 0x7241bc844301de 0x5c0e086e5127a 0x5e000836b059e) (w 0x3022016c2d91631 0x61406580290016 0x18bc6318161043a 0xe72017c36b000a))))) (q (q (q (q (w 0x59c20688f7075a 0x24a446088910b8e 0x13343f1883f1262 0x61440780c70182) (w 0x318c0fd8211005a 0x20c0348637007a 0x2b6c328836b000a 0xf600082d9005e)) (q (w 0x22a446087cf150d 0x33440682eb1252 0x318c0b0819b005a 0x33ac16c802f0106) (w 0x8c01e80290016 0x141b580170d1a 0x324012402f8002 0xa4017863501be))) (q (q (w 0x143468023007a 0x96000801706d6 0x5640cd824501bd 0xb9c15889d102ee) (w 0x14014800b19d6 0x33c448402f86d6 0x614060893d0dca 0xbc31b8c630a4e)) (q (w 0x20c012868b01b2 0x960008017000a 0xbe00080610dc2 0xac40bb819b0659) (w 0x2c675802505ce 0xdac00b802f0052 0x27ba005c001000a 0x24dc00983b90c06)))) (q (q (q (w 0x944988b3d0002 0xbc014801503f6 0x2c002836b002e 0x2e000893d0002) (w 0x318c1a2800311d1 0x400280830da6 0x26e45b586a88007 0x29b200ac001000a)) (q (w 0x1f0444880030a4e 0xee40028b6b002a 0x436b8629127a 0x169c02180ea8007) (w 0xd9413d401785d6 0x25402787750322 0x2e342aa8481014a 0x5a43be87c10eba))) (q (q (w 0xb7400a880d02de 0x23041dc86a91522 0x1b412581a71152 0x20fc293819b0d92) (w 0x1b5c49e82b50d6e 0x241a012c0010482 0x24f45b580251722 0x1447b82410dae)) (q (w 0x2dac27840258002 0x245424c8145127a 0xa600080050106 0x235a017c13d0089) (w 0x662008c0010022 0x1b5c31489770072 0x1cc2b940398be2 0x16d40008915028a)))))))) (q (q (q (q (q (q (q (w 0x1f3c17d8b43022e 0xa440887c7101a 0x1e1c0a284f30112 0x2a2c0418b19100e) (w 0x24f42ec800516d6 0x66a01ec0010072 0x106631820f038e 0xa44022ca111181)) (q (w 0x2a2c01e804111ae 0x17645b58b430c52 0x401c893d000a 0x5c4082818a807b) (w 0x33bc043818f032a 0xee44608e550242 0x127c250867d107e 0x1a2c030c00111ae))) (q (q (w 0x126448389150082 0x408b80050106 0xc450580de8083 0x25c411586670063) (w 0x10401e855f1252 0x20343ae88130df2 0x2dac04185d91632 0xe45a1893d000a)) (q (w 0x19600086510c52 0x18a40a28ab91229 0x2e3410440698002 0x1a42cc88f71786) (w 0x24540a2802909e6 0x157c2b1892900ca 0x1f1c37c8041007a 0x204c3ae87b30f0e)))) (q (q (q (w 0x2dac40688071022 0x16d4328893d1632 0xe431480050106 0xbec5a181170bb2) (w 0x1d04448403d8002 0x106000893d11d2 0x34c446b40118022 0x73c6d9877d11d2)) (q (w 0x1404180110d72 0x284400140118002 0x176401e80110482 0x135a008c0010072) (w 0x1b245d985d71af2 0x90400281a719d2 0x67c45440658182 0x19446080250792))) (q (q (w 0x17d42f985d90c52 0x96000803d11d2 0x940a38a1100c1 0x201c409875d0df2) (w 0x2dac58c855f101a 0x1944008893d1252 0x176401c80050106 0x401e8b43022e)) (q (w 0x157c24c8a8a8023 0x24a45b58915007e 0x1c92012c001127a 0x2dc405983c301fe) (w 0x1ec40b482a1166a 0x20344038733015a 0x157c24c8db31522 0x24540a28b190636))))) (q (q (q (q (w 0x24f4474892916d6 0x9415a80d5107e 0xe42ec803d0022 0x9600080050106) (w 0x2dac44881450945 0x94000893d11d2 0xf401c80050022 0x305c5d989868023)) (q (w 0x44095866703ae 0x4600285f5007a 0x20343ae87fb0089 0x23a45b588a9137e) (w 0xe40028c4f127a 0x31a436940258002 0x6844df403d8336 0x24f44748b6b0052))) (q (q (w 0xf401fc001000a 0x35e45cc859b0396 0x2ecc134818700aa 0x174401c8005004a) (w 0x4408a840d0c52 0xf6062858c804b 0x76c274809d163d 0x55c0f281e30d16)) (q (w 0xebc22080510446 0x35e408586d3038a 0xa0c1e782050732 0x6dc2b8859913f2) (w 0x28c408a8039000a 0x440128c370c52 0x68435440458002 0xc5c49e8b6b0052)))) (q (q (q (w 0x166c64681cb13a2 0x14022803d181a 0x30dc08a840d0072 0x18a40128a310042) (w 0x323201ec0010022 0x36e40188c63035e 0x30dc01e89710336 0x18a400280251462)) (q (w 0xc5c01740258022 0x24f4448817103d6 0x43fe8427083a 0x31c5bd889906ea) (w 0x36428f847d084e 0x138426c807701be 0x1442b84cf03be 0x16c40cd86d3068a))) (q (q (w 0x77c1ba402f8002 0xf60cd86d30063 0x22a444882e30081 0x215c020c0c10002) (w 0x16c40178a31007a 0xe400280830cd6 0xd1436680250022 0x4314819b0da6)) (q (w 0xf61a28040805f 0x135a020c46b02f9 0xe40028083007a 0x1b4c01886290da6) (w 0x102018c6290336 0x4431485cf067a 0x1b4c0178031040a 0x5f2017c6290336)))))) (q (q (q (q (q (w 0x16c42e98673046a 0x18a41e8847108da 0xc600080250022 0xf631480110b9d) (w 0x35e402a84410475 0xbc0088005007a 0x215c2d8403d8c52 0xc406f815f007a)) (q (w 0x18a40cd86d3005e 0x3852017c001004a 0xada018c02f0022 0x447488a91cf6) (w 0xf6000893d0a1a 0x20c01c850d1279 0x23a2020c001000a 0x39d4406875d03de))) (q (q (w 0x446080010046 0x23a42518890808b 0x10402281a7127a 0x943698527007a) (w 0x1404186290072 0xc468b80010062 0x241a017c629005e 0xd1c09c40318002)) (q (w 0x51c46b8e5500c2 0x201c46089290abe 0xee4354880d0eba 0x2e4201ec00111d2) (w 0xf4120800300da 0xbc01280830ca2 0x543be800516d6 0xe449e8e850772)))) (q (q (q (w 0x240cd40038002 0xf6017862918c6 0x184082816f0315 0x2a24399818f032a) (w 0x20fc46b8e550522 0x1d7446089290abe 0x41dc86a9101a 0xf400180308083)) (q (w 0xee400a877d0082 0x194449e8b6b1d0a 0x9401c80050106 0xe000802f03a6) (w 0x8f200ac0011251 0x3ac631402f865e 0xbac2d3804309ca 0xa4c02088f70532))) (q (q (w 0x1ecc39986f9190a 0x1264354880d1026 0xee44608b6b0abe 0x18a4328893d122a) (w 0xe40128003002a 0x74c34580050106 0x2dac0dd403d8002 0x24f40a283b91122)) (q (w 0xe4001803d0002 0x377201ec68b000a 0x28c4007836b039a 0x2dac090804511ae) (w 0xf449e88a91182 0xe431480050d16 0x400180250022 0x8144088808801f))))) (q (q (q (q (w 0xfc5b587a90042 0x64002893d0052 0x42e78427081a 0x4401c8629001e) (w 0x292001c0310006 0x2242002ccdf032e 0x448a400f8002 0x6600088f68023)) (q (w 0x1b6a012c0010d19 0x449b40398002 0xfe00088d6807b 0x462020c0011261) (w 0x467940458002 0x156000899880a3 0x339a030c0011c49 0x41dc40658002))) (q (q (w 0x1be000883880d3 0x1aa039c0010dc9 0x4013406b8002 0x1d60008b3c804f) (w 0x52a036c00100d9 0x40a240778002 0x2060008e5480fb 0xb2a000c0011795)) (q (w 0x2bea042c0c105d6 0x70419c81d118ce 0x2262838082810f 0x212045c4ff0105) (w 0x21a042cd8d02c6 0x283a021c0430b42 0x29a043c2eb0182 0x18c416a408d8b4e)))) (q (q (q (w 0x16e02d8b8a811f 0x20a04acca50269 0x10ac041409d8846 0x28e29f8082813f) (w 0x20a053c4290105 0x43c04140ab8a86 0x2be0848082815b 0x20a058c5190105)) (q (w 0x44404140b38a2a 0x2e62808082816b 0x82041c5050105 0x144c01740219462) (w 0x2ee29482e8805f 0x19e2cd81c100cd 0x2fe285850f0239 0xaaa060c6870061))) (q (q (w 0x358c03282dd190e 0x5bc0b4804a8187 0x402389b28097 0x334a023c041002a) (w 0x3166b1803f0102 0x37a039c0c100e5 0x1af2051c0ab0146 0x238a063ccdf021a)) (q (w 0x187c025804f0186 0x1af44e280c70c06 0xfa063cd630e2e 0x33614882990016) (w 0x2e4201ac2570069 0x1f406e406d80da 0x33e0118019007a 0x173c19e809d00ad))))))) (q (q (q (q (q (q (w 0x2cfc2898bfc81b3 0x38600f895881bb 0x38e487894710e5 0x2d2075c09f0b9d) (w 0x2d605780eb15ee 0x84a045c0a70115 0x14bc05b40eb875a 0x26e03f809a81db)) (q (w 0x3be240852b0ab5 0x10a01ac0351315 0x2b40aa404385d6 0x27404180b5816a) (w 0x3ae04f80ea813b 0x20416e805119d5 0xb12078cd6305a2 0xa1c03d40f382de))) (q (q (w 0x2ac405f838880f7 0x1c5c00c80ef02e2 0x98a05fc00f02e2 0x53c01a40ef852a) (w 0x298c602860708ba 0x3c02182aa806b 0x10e16f806505ba 0x1961c3822d0709)) (q (w 0x19200ec59b0039 0x14e402e804b0eae 0xdc06540658a6e 0x32e29580ec806f) (w 0x37a02dc5a100b5 0x22e04580b9015a 0x122c1d440a38146 0x1c5c03780d281db)))) (q (q (q (w 0x30401f874d0046 0x2bc5a180b481a7 0x2d616f800e815f 0x33606082930199) (w 0x1ce2012c0c10049 0x1bea07ac331032a 0x173a07cc075019a 0x54c0b240fb9ab2)) (q (w 0x2b406480ab06d2 0x28406880928157 0x8451880b10172 0x3ac313808f01b2) (w 0x19c03d80de8043 0x166c0e080ab037a 0x1ee07d866e80cf 0x78406f83671a2d))) (q (q (w 0x23e0e080ab0432 0x30401d836f0019 0x1a9c1188574801b 0x17cc04e403b8bde) (w 0x2645e440938166 0x26619082930a26 0x25204ec5ef04c1 0x203404b81950f9e)) (q (w 0x2743538027024a 0xa6419087170132 0x25606080231ac6 0x278c3b6811b0355) (w 0x2cfc28988071792 0xc8414985ef013a 0x27c408d820a812f 0x201c11387330eda))))) (q (q (q (q (w 0x1a9c0138125101a 0x1c743a78095012e 0xd84054805d016e 0x1f5c40c82c3057e) (w 0xa64149801f0642 0x157c6b180230e2e 0x63c0c040238182 0xb0c43082bf06c2)) (q (w 0x2b643eb8819024a 0xa4c00f832101c2 0x30403140278abe 0xe6060803880bb) (w 0x18202ac0c100a9 0x30403540618182 0x1ae06080e480c7 0x6a03bc0c100ed))) (q (q (w 0x304009401b8182 0x17e060805e8027 0xa2005c0c10015 0x30406740298182) (w 0x178430b8026812b 0x358c5d582990046 0x243c59f80528047 0x1be4180402783aa)) (q (w 0x9c06e881308fe 0x12c05b8603009e 0x338c36086bb000a 0x17b42f785d919be) (w 0xafc069806480a7 0x29e437c83450056 0x15c406881310da 0x142405880a71292)))) (q (q (q (w 0x24c05780b90112 0x17b402985270a5a 0x1d345d587170bde 0x3634007402b8ca2) (w 0x28ac0b8834500de 0x2943a9828104a2 0x65453c86f9057e 0x494155880d1026)) (q (w 0x337c0158ccf12aa 0x19443a68bab19c6 0x3145ae809a8057 0x2bc106803f00de) (w 0x1424286871f0146 0x243c59f89490122 0x1d9c4dc86f903aa 0x206c40c88210eba))) (q (q (w 0x1a46b187170056 0x4c4586402b9756 0x63c53c89a9057e 0x260c6cf880d100e) (w 0x17c4aa812502da 0xac03980410002 0x9400a802305f6 0x2eac034874d1ac6)) (q (w 0x11403f81008003 0x1df42348bd501ae 0x2adc1a6885d0eca 0x2eac38b8293003e) (w 0x356400e402399be 0x189c61b85cf00f6 0xfc0d4804c803b 0xaac2cd81c3182e)))))) (q (q (q (q (q (w 0x2ed400e85d9199e 0x321a015cbab0e2e 0x27f435d803f0c06 0x38c03780c6808b) (w 0x14b4562801900ce 0x204c37c80450a4e 0x333c4aa816d0556 0xac039804100ea)) (q (w 0x2eac01280230532 0x425c874d1ac6 0xac02040458072 0x26e400f80770532) (w 0x2064022402b9756 0x1d346b180010056 0x601c8bab00d2 0x3bc24e85111515))) (q (q (w 0xe241e180330096 0xa0453c86f904a6 0x20344098195031e 0x333c4aa81250ea6) (w 0x65c02980050152 0x19446718cdf13fa 0x316c6bf40058abe 0x9ac05b83550c46)) (q (w 0x26e437c83c5004e 0x206c40c882114f2 0x1ca002c55f000a 0x2a9a015c5d9037e) (w 0x203417a82cf0f66 0x333c4aa82ab00a2 0xd1403782990056 0x29344e7885d0c06)))) (q (q (q (w 0x1f401c874d1756 0x72015c0150022 0x1042ec850d0042 0x1dc35389490532) (w 0xac40c89b9003e 0x1f40088005002a 0x358c38b80250002 0xe45d580690e9a)) (q (w 0x27c05380368003 0x15c09d808b0106 0x2bc035886d061e 0x2fc04740058126) (w 0x6d4026803f010e 0x292430980a90e7e 0xd4020805b0032 0x1c5c25c80230532))) (q (q (w 0x1f3c06d82ab00e2 0x1f1c40787e30fe2 0x204c37c826b1022 0x3d440389a90546) (w 0x4940c78957101a 0x765d5874d0bce 0x88c05f801b0115 0xcd4106886d061e)) (q (w 0x1642ca82cf05d6 0x180c0a8805115f6 0x1aec01f8299068a 0x1f44fe885d0d7e) (w 0x36c1558071003a 0x20443e388071352 0x255c40986f904d6 0x2eac0348d63007a))))) (q (q (q (q (w 0x403080250e9a 0x202c07982508003 0x39c3aa871900d2 0x15d446e818f020a) (w 0x104328871701ea 0x334545849f0942 0x143400180731ac6 0x1be43e780491756)) (q (w 0x1d40ad880d1026 0x4024850d0006 0x3dc074401b9756 0x761498a8b020a) (w 0xc94102823f00c5 0xb6c25d401f9a1e 0xa453f8435071a 0x7414c801f00fa))) (q (q (w 0x157c3088d29043e 0x1f3c2f3850d0e2e 0x203c3f8880d14f2 0x1f1c40387870eda) (w 0x1245d58da11022 0x3404a401d8b6a 0x7400a812b135a 0x2eac01e85e70092)) (q (w 0x1224076400d80ba 0x1e2406580f30ab2 0x127c07380fd0e32 0x2104126880b0942) (w 0x3402080cd01f2 0x333c39c82ab031e 0x358c38b80f500d2 0x1f3c40385e70a1a)))) (q (q (q (w 0x1f1c40787f1101a 0x6c01e8da11022 0x600080491756 0x11dc16e80850555) (w 0x9405a8b91142a 0x366b180010102 0x13c42ac840f0405 0x1ccc3c387c701de)) (q (w 0x126440688071022 0xe0400280270a1a 0x76405b80a9068a 0x337c36086bf13ce) (w 0x157c00080810ca2 0x1424286808a8037 0x6c40c89b91292 0x1043f989b28037))) (q (q (w 0x5c03c82990036 0xb7403482ab011a 0x404083e709ca 0x1d346b187171756) (w 0x5e012807d0022 0x1afc0ec83450009 0x99a002c0010102 0x1274091817b0e3e)) (q (w 0x275c048804f0cfa 0x29e44dc803b144e 0x20643e7875d0f66 0xa6400480051036) (w 0xaac05d8079005e 0x12f430182dd00d2 0x641e080e3008e 0x204012855f002e))))))))) (q (q (q (q (w 0x358c38b8bab0002 0x1f400880150e9a 0x2002c0d5001a 0x140078d6305be) (w 0x1b44388010800b 0xaac16f880d001e 0x2eac16e802d019a 0x4040802515b6)) (q (w 0x146b180030092 0xda46a582988007 0x3c039874d0442 0x18bc0de82ab00a2) (w 0xb7416f86030c4e 0x15ec5d58d630186 0xe00080810006 0x1b4007400580c2))) (q (q (w 0x416e82df0556 0x2601280051ac6 0xa646b18293000d 0x1402480110932) (w 0xc01e80150012 0x180c12d40079756 0x1ccc39c8013052e 0xa9440687650fae)) (q (w 0x179c06d89570c22 0x358c003836b0abe 0xf45d580690e2e 0x4424c80150006) (w 0x3600280490012 0x334005881700a9 0x546b180030082 0x12400480110932)))) (q (q (q (w 0x2f412c4009800a 0xc1b582c90026 0xb4416f800f000e 0x146b18009001a) (w 0x140408000800b 0x1d3403e8078800b 0x1416f800f010e 0x416e82ab0102)) (q (w 0x252003cd631756 0x21c5d5803d0bce 0xaac04082df001e 0x10c003804905ba) (w 0xc0028d630002 0x1f40d640078532 0x2bec3a683450bce 0x3c043800701e2))) (q (w 0x20416e82df0556 0x1a401e800105a2 0x142bd8bab1ac6 0x18868b0006) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h42 h44 h48 h50 h52 h58 h59 h61 h64 h114 h122 h123 h125 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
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
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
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
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2441123 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3861,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1025 u5 5),Z1846,(R Z2805 u114 114)⟩,⟨⟨(R u1 Z373 1),(R Z4010 u60 60),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1186,(R u48 Z2016 48),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z609,(R Z4117 u42 42),Z609,Z609⟩,(R Z1450 u61 61),(R (R Z2325 u105 105) u125 125),Z3372⟩,⟨(R u1 Z804 1),(R u32 Z1593 32),(R (R Z2616 u52 52) u59 59),Z3617⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3886,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1056 u69 69),Z1884,Z2823⟩,⟨⟨Z454,Z4039,Z454,Z454⟩,(R u57 Z1235 57),(R u57 Z2083 57),(R Z3103 u123 123)⟩,⟨⟨(R u6 Z648 6),Z4138,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1488,(R Z2378 u112 112),Z3424⟩,⟨(R Z894 u114 114),Z1694,Z2683,Z3670⟩⟩,⟨⟨⟨Z162,(R Z3934 u60 60),Z162,Z162⟩,(R u70 Z1099 70),(R u70 Z1935 70),Z2847⟩,⟨⟨Z510,(R Z4060 u60 60),Z510,Z510⟩,(R Z1348 u59 59),(R (R Z2191 u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 Z688 7),Z4167,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1530 u96 96),Z2420,Z3508⟩,⟨Z933,Z1754,(R Z2721 u61 61),Z3759⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3972,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1139 71),(R u7 Z1971 7),Z2890⟩,⟨⟨Z560,Z4080,Z560,Z560⟩,Z1389,Z2258,(R (R Z3316 u96 96) u112 112)⟩,⟨(R u71 Z730 71),Z1550,(R u57 (R u50 Z2493 50) 57),Z3570⟩,⟨Z981,Z1795,(R u50 Z2758 50),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1034,Z1850,Z2809⟩,⟨⟨(R u1 Z385 1),Z4018,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1202,(R u48 Z2025 48),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z616,(R Z4121 u42 42),Z616,Z616⟩,Z1462,Z2329,Z3378⟩,⟨(R (R Z840 u89 89) u113 113),(R (R u32 Z1613 32) u64 64),Z2630,Z3632⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3910,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1067 6),Z1892,Z2834⟩,⟨⟨Z473,(R Z4045 u60 60),Z473,Z473⟩,(R Z1292 u58 58),Z2156,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z661 70),(R Z4155 u60 60),(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1493 32),(R u48 Z2383 48),Z3434⟩,⟨Z898,(R Z1715 u42 42),Z2693,Z3701⟩⟩,⟨⟨⟨Z190,Z3946,Z190,Z190⟩,Z1105,(R u70 Z1944 70),Z2854⟩,⟨⟨Z519,Z4065,Z519,Z519⟩,(R (R Z1371 u89 89) u123 123),Z2201,Z3247⟩,⟨(R u7 Z697 7),(R u32 Z1536 32),Z2425,Z3519⟩,⟨Z942,Z1769,Z2729,Z3763⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3978,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1148 71),(R u7 Z1978 7),Z2899⟩,⟨⟨Z577,(R Z4087 u60 60),Z577,Z577⟩,Z1405,(R Z2272 u112 112),Z3320⟩,⟨(R u48 (R u32 Z749 32) 48),Z1572,(R u57 Z2502 57),Z3577⟩,⟨Z987,Z1800,(R u50 Z2765 50),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1041,Z1860,Z2813⟩,⟨⟨(R u65 Z405 65),(R Z4029 u60 60),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1220 57),Z2049,(R u122 Z3090 122)⟩,⟨⟨Z625,Z4127,Z625,Z625⟩,(R Z1478 u125 125),(R u48 Z2343 48),Z3385⟩,⟨Z856,(R u1 Z1650 1),(R (R Z2644 u113 113) u123 123),Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3917 u42 42),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1074 6),(R Z1904 u69 69),Z2838⟩,⟨⟨Z493,Z4049,Z493,Z493⟩,(R u122 Z1308 122),Z2161,(R u122 Z3196 122)⟩,⟨⟨(R u70 Z670 70),(R Z4159 u60 60),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1499,(R u48 Z2387 48),Z3446⟩,⟨Z916,Z1730,(R Z2697 u114 114),Z3718⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3956,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1118 7),(R u70 Z1950 70),Z2859⟩,⟨⟨Z525,Z4071,Z525,Z525⟩,Z1375,(R (R Z2219 u105 105) u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u71 Z714 71),(R u32 Z1540 32),(R Z2433 u112 112),Z3525⟩,⟨Z950,Z1777,(R (R Z2748 u113 113) u125 125),Z3780⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3985,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1155 71),(R u71 Z1997 71),Z2907⟩,⟨⟨Z583,Z4107,Z583,Z583⟩,Z1417,(R Z2297 u61 61),Z3328⟩,⟨(R u48 (R u32 Z758 32) 48),Z1578,(R u50 Z2560 50),Z3593⟩,⟨Z999,Z1828,Z2781,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1051 u69 69),(R Z1875 u5 5),Z2818⟩,⟨⟨Z433,Z4034,Z433,Z433⟩,(R u57 Z1229 57),(R u57 Z2076 57),(R u122 Z3094 122)⟩,⟨⟨(R u6 Z635 6),Z4131,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1482 32),Z2362,Z3412⟩,⟨Z872,(R u65 Z1673 65),Z2679,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3928,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1091 70),(R u6 Z1923 6),Z2843⟩,⟨⟨Z503,Z4054,Z503,Z503⟩,Z1333,Z2170,Z3231⟩,⟨⟨(R u70 Z677 70),Z4163,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1516,(R u48 Z2392 48),Z3495⟩,⟨Z926,(R Z1745 u114 114),Z2706,Z3735⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3961,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1126 7),(R u7 Z1962 7),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z550 u44 44),Z4075,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u32 Z1380 32),Z2251,Z3295⟩,⟨(R u71 Z723 71),Z1545,(R (R u48 Z2459 48) u64 64),Z3563⟩,⟨(R Z975 u52 52),Z1784,Z2753,Z3787⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3995,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1172 32),(R u71 Z2003 71),(R u57 Z2926 57)⟩,⟨⟨Z599,Z4111,Z599,Z599⟩,(R Z1427 u96 96),Z2306,Z3339⟩,⟨Z792,(R Z1583 u96 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3613⟩,⟨Z1003,Z1838,Z2788,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1027 u5 5),Z1847,Z2806⟩,⟨⟨(R u1 Z376 1),Z4015,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1190,(R u48 Z2019 48),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z610,(R Z4118 u42 42),Z610,Z610⟩,(R Z1451 u61 61),(R Z2326 u125 125),Z3373⟩,⟨(R u65 Z821 65),(R (R u32 Z1609 32) u64 64),(R (R Z2618 u52 52) u59 59),Z3618⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3905,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1057,Z1886,Z2824⟩,⟨⟨Z460,Z4042,Z460,Z460⟩,Z1269,(R Z2086 u42 42),Z3158⟩,⟨⟨(R u6 Z651 6),Z4139,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1490,(R Z2379 u112 112),Z3425⟩,⟨(R Z895 u114 114),(R u50 Z1696 50),Z2690,Z3675⟩⟩,⟨⟨⟨Z187,Z3936,Z187,Z187⟩,(R u70 Z1100 70),(R u70 Z1938 70),Z2849⟩,⟨⟨Z512,Z4061,Z512,Z512⟩,Z1354,(R (R Z2193 u44 44) u59 59),(R (R Z3237 u59 59) u61 61)⟩,⟨(R u7 Z691 7),(R Z1533 u96 96),Z2421,Z3510⟩,⟨Z935,Z1760,(R Z2722 u61 61),Z3760⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3973 u60 60),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1142 71),(R u7 Z1973 7),Z2893⟩,⟨⟨Z574,Z4084,Z574,Z574⟩,(R u32 Z1392 32),Z2259,Z3317⟩,⟨(R u71 Z732 71),Z1553,(R u57 (R u50 Z2496 50) 57),Z3572⟩,⟨Z982,Z1796,(R u50 Z2760 50),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1035,Z1851,Z2810⟩,⟨⟨(R u1 Z386 1),(R Z4021 u42 42),(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1210 u96 96),(R u48 Z2028 48),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z618,(R Z4122 u42 42),Z618,Z618⟩,Z1468,(R u48 Z2331 48),Z3380⟩,⟨Z845,(R u1 Z1644 1),Z2639,Z3633⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3912,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1069 6),Z1895,Z2835⟩,⟨⟨Z474,Z4046,Z474,Z474⟩,(R Z1293 u58 58),(R u122 Z2157 122),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u70 Z664 70),Z4156,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1494 32),(R u48 Z2384 48),Z3441⟩,⟨Z905,Z1720,(R Z2694 u114 114),Z3703⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3948,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1110,(R u70 Z1946 70),Z2855⟩,⟨⟨Z521,(R Z4066 u42 42),Z521,Z521⟩,(R (R Z1372 u89 89) u123 123),Z2203,Z3257⟩,⟨(R u7 Z700 7),(R u32 Z1537 32),Z2427,Z3521⟩,⟨Z945,Z1773,Z2730,Z3775⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3981,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1150 71),(R u71 Z1988 71),Z2902⟩,⟨⟨Z578,Z4088,Z578,Z578⟩,Z1409,(R Z2274 u112 112),Z3321⟩,⟨(R u32 Z751 32),Z1573,(R u57 Z2505 57),Z3578⟩,⟨Z990,(R (R Z1820 u44 44) u52 52),Z2768,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1043,Z1866,Z2814⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4030,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1223 57),(R Z2059 u112 112),(R u122 Z3091 122)⟩,⟨⟨(R Z627 u69 69),Z4128,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1479 u89 89) u125 125),(R u48 Z2345 48),Z3386⟩,⟨(R u50 Z860 50),(R u1 Z1653 1),(R Z2645 u123 123),Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3918 u42 42),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1076 6),Z1905,Z2839⟩,⟨⟨Z495,Z4051,Z495,Z495⟩,(R Z1316 u89 89),(R u122 Z2162 122),Z3198⟩,⟨⟨(R u70 Z673 70),Z4160,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1500,(R u48 Z2388 48),Z3456⟩,⟨Z919,(R Z1742 u114 114),(R Z2699 u114 114),Z3719⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3957 u42 42),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1120 7),(R u70 Z1951 70),Z2869⟩,⟨⟨Z526,Z4072,Z526,Z526⟩,(R u32 Z1376 32),(R (R Z2220 u105 105) u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z717 71),(R u32 Z1541 32),(R u48 Z2437 48),Z3545⟩,⟨Z951,Z1778,(R Z2750 u125 125),Z3783⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3986,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1156 71),(R u71 Z1999 71),Z2908⟩,⟨⟨Z587,Z4108,Z587,Z587⟩,Z1421,(R Z2299 u61 61),Z3331⟩,⟨(R (R Z789 u96 96) u112 112),Z1579,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3596⟩,⟨Z1000,Z1829,Z2782,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3883,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1053 u69 69),Z1880,Z2819⟩,⟨⟨(R Z443 u42 42),Z4036,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u57 Z1231 57),(R u57 Z2078 57),Z3095⟩,⟨⟨(R u6 Z638 6),Z4134,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1485 32),Z2363,Z3413⟩,⟨Z873,(R u65 Z1679 65),Z2680,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3930,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1093 70),(R u6 Z1924 6),Z2844⟩,⟨⟨Z504,Z4057,Z504,Z504⟩,(R Z1344 u59 59),Z2181,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4164,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1517,Z2394,Z3496⟩,⟨Z928,Z1746,Z2712,Z3739⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3967,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1127 7),(R u7 Z1965 7),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z552 u44 44),Z4076,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u32 Z1381 32),Z2252,(R (R Z3313 u96 96) u112 112)⟩,⟨(R u71 Z726 71),Z1546,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3564⟩,⟨(R Z977 u52 52),Z1786,(R u50 Z2754 50),Z3789⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3997,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 Z1174 32),(R u71 Z2004 71),(R u57 Z2927 57)⟩,⟨⟨(R Z601 u5 5),Z4112,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1428,Z2311,Z3341⟩,⟨(R u1 Z795 1),(R Z1584 u96 96),Z2594,Z3614⟩,⟨Z1004,Z1839,(R Z2800 u114 114),Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1031,Z1848,Z2807⟩,⟨⟨(R u1 Z377 1),Z4016,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1193,(R u48 Z2022 48),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z612,(R Z4119 u42 42),Z612,Z612⟩,(R Z1453 u61 61),(R (R Z2327 u105 105) u125 125),Z3375⟩,⟨(R u65 Z824 65),(R (R u32 Z1610 32) u64 64),Z2626,Z3619⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3906,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1060 6),Z1889,Z2829⟩,⟨⟨Z468,Z4043,Z468,Z468⟩,Z1274,Z2154,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z653 6),Z4153,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1491,(R Z2381 u112 112),Z3427⟩,⟨(R Z896 u114 114),(R u50 Z1699 50),Z2691,Z3689⟩⟩,⟨⟨⟨Z188,Z3938,Z188,Z188⟩,(R u70 Z1102 70),(R u70 Z1940 70),Z2850⟩,⟨⟨Z513,Z4062,Z513,Z513⟩,Z1365,(R (R Z2194 u44 44) u59 59),Z3245⟩,⟨(R u7 Z694 7),Z1534,Z2422,Z3515⟩,⟨Z937,Z1763,(R Z2724 u61 61),Z3761⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3974 u60 60),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1144 71),(R u7 Z1974 7),Z2894⟩,⟨⟨Z575,Z4085,Z575,Z575⟩,Z1403,Z2264,Z3318⟩,⟨Z735,Z1560,(R u57 (R u50 Z2497 50) 57),Z3574⟩,⟨Z983,Z1798,Z2762,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1037,Z1852,Z2811⟩,⟨⟨(R u65 Z396 65),Z4022,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1213 u96 96),Z2034,(R u122 (R Z2998 u114 114) 122)⟩,⟨⟨Z619,Z4123,Z619,Z619⟩,(R (R Z1476 u89 89) u125 125),(R u48 Z2332 48),Z3382⟩,⟨Z847,(R u1 Z1647 1),(R (R Z2641 u113 113) u123 123),Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3915,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1071 6),(R Z1900 u69 69),Z2836⟩,⟨⟨Z484,Z4047,Z484,Z484⟩,(R Z1294 u58 58),(R u122 Z2159 122),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u70 Z667 70),Z4157,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1496 32),(R u48 Z2385 48),Z3443⟩,⟨Z907,Z1721,(R Z2695 u114 114),Z3706⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3950,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1113 7),(R u70 Z1947 70),Z2856⟩,⟨⟨Z522,Z4067,Z522,Z522⟩,(R Z1373 u123 123),Z2214,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u7 Z704 7),(R u32 Z1538 32),(R Z2430 u112 112),Z3522⟩,⟨Z947,Z1774,Z2742,Z3776⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3983,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1152 71),(R u71 Z1991 71),Z2903⟩,⟨⟨Z579,Z4089,Z579,Z579⟩,Z1410,Z2276,Z3323⟩,⟨(R u48 Z752 48),Z1575,(R u57 Z2506 57),Z3589⟩,⟨Z993,(R (R Z1824 u44 44) u52 52),(R u50 Z2770 50),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1045,Z1869,Z2815⟩,⟨⟨Z421,Z4032,Z421,Z421⟩,(R u57 Z1225 57),(R Z2061 u112 112),(R u122 Z3092 122)⟩,⟨⟨(R Z628 u69 69),(R Z4129 u60 60),(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1480 u89 89) u125 125),Z2360,Z3388⟩,⟨(R u50 Z863 50),(R u1 Z1659 1),(R (R Z2646 u113 113) u123 123),Z3654⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3920,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1086 70),(R u6 Z1912 6),Z2840⟩,⟨⟨Z496,(R Z4052 u42 42),Z496,Z496⟩,Z1322,(R u122 Z2163 122),(R Z3208 u125 125)⟩,⟨⟨(R u70 Z674 70),Z4161,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1512,(R u48 Z2389 48),Z3489⟩,⟨Z921,(R Z1743 u114 114),Z2700,Z3722⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3958 u42 42),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1122 7),Z1952,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z527,Z4073,Z527,Z527⟩,Z1377,(R Z2221 u123 123),Z3291⟩,⟨(R u71 Z720 71),(R u32 Z1543 32),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3547⟩,⟨Z952,Z1780,(R (R Z2751 u113 113) u125 125),Z3784⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3993 u42 42),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1158,(R u71 Z2000 71),Z2909⟩,⟨⟨Z590,Z4109,Z590,Z590⟩,(R Z1423 u96 96),(R Z2301 u61 61),Z3333⟩,⟨(R (R Z790 u96 96) u112 112),(R Z1581 u96 96),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3610⟩,⟨Z1001,Z1833,Z2783,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3884,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1054 u69 69),Z1881,Z2820⟩,⟨⟨Z450,(R Z4037 u42 42),Z450,Z450⟩,(R u57 Z1232 57),(R u57 Z2080 57),Z3096⟩,⟨⟨(R u6 Z642 6),Z4135,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1486,Z2365,Z3415⟩,⟨Z876,(R (R Z1687 u105 105) u113 113),Z2681,Z3666⟩⟩,⟨⟨⟨Z141,Z3932,Z141,Z141⟩,(R u70 Z1095 70),(R u6 Z1925 6),Z2845⟩,⟨⟨Z506,Z4058,Z506,Z506⟩,(R Z1345 u59 59),Z2183,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z682,(R Z4165 u60 60),Z682,Z682⟩,(R Z1528 u96 96),Z2398,Z3500⟩,⟨Z929,Z1748,Z2713,Z3756⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3968,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1129 7),(R u7 Z1967 7),Z2886⟩,⟨⟨Z556,Z4078,Z556,Z556⟩,(R u32 Z1386 32),Z2253,(R (R Z3314 u96 96) u112 112)⟩,⟨(R u71 Z727 71),Z1547,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3566⟩,⟨Z978,Z1789,Z2755,Z3801⟩⟩,⟨⟨⟨Z368,Z4003,Z368,Z368⟩,(R u32 Z1178 32),Z2005,(R u57 Z2928 57)⟩,⟨⟨(R Z602 u5 5),(R Z4113 u42 42),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1430,Z2317,Z3352⟩,⟨(R u1 Z798 1),(R Z1585 u96 96),Z2610,Z3615⟩,⟨Z1019,Z1841,(R Z2801 u114 114),Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3873,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1032,Z1849,Z2808⟩,⟨⟨(R u1 Z379 1),Z4017,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1196,Z2023,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z613,(R (R Z4120 u42 42) u60 60),Z613,Z613⟩,Z1457,(R (R Z2328 u105 105) u125 125),Z3376⟩,⟨(R u65 Z830 65),(R (R u32 Z1612 32) u64 64),Z2627,Z3620⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3908,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1063 6),Z1890,Z2833⟩,⟨⟨Z472,Z4044,Z472,Z472⟩,(R Z1291 u58 58),(R u122 Z2155 122),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z656,Z4154,Z656,Z656⟩,(R u32 Z1492 32),Z2382,Z3433⟩,⟨(R Z897 u114 114),(R u50 Z1705 50),Z2692,Z3690⟩⟩,⟨⟨⟨Z189,Z3945,Z189,Z189⟩,(R u70 Z1103 70),(R u70 Z1941 70),Z2853⟩,⟨⟨Z516,Z4063,Z516,Z516⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2195 u44 44) u59 59),Z3246⟩,⟨(R u7 Z695 7),(R u32 Z1535 32),Z2424,Z3517⟩,⟨Z939,Z1768,(R Z2725 u61 61),Z3762⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3976,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1146 71),(R u7 Z1976 7),Z2896⟩,⟨⟨Z576,Z4086,Z576,Z576⟩,Z1404,Z2269,Z3319⟩,⟨Z739,Z1571,(R u57 Z2499 57),Z3575⟩,⟨Z986,Z1799,(R u50 Z2764 50),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,Z1857,Z2812⟩,⟨⟨(R u65 Z399 65),Z4027,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1214 u96 96),Z2043,(R u122 Z3089 122)⟩,⟨⟨Z622,Z4126,Z622,Z622⟩,(R (R Z1477 u89 89) u125 125),(R u48 Z2333 48),Z3384⟩,⟨(R u50 Z854 50),(R u1 Z1649 1),(R (R Z2642 u113 113) u123 123),Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3916,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1073 6),(R Z1901 u69 69),Z2837⟩,⟨⟨Z490,Z4048,Z490,Z490⟩,(R Z1295 u58 58),(R u122 Z2160 122),(R u122 Z3195 122)⟩,⟨⟨(R u70 Z668 70),Z4158,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1497 32),(R u48 Z2386 48),Z3445⟩,⟨Z913,Z1724,(R Z2696 u114 114),Z3716⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3952,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1116 7),(R u70 Z1949 70),Z2857⟩,⟨⟨Z524,Z4068,Z524,Z524⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2217 u105 105) u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u7 Z706 7),(R u32 Z1539 32),(R Z2432 u112 112),Z3524⟩,⟨Z949,Z1775,(R (R Z2747 u113 113) u125 125),Z3778⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3984,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1153 71),(R u71 Z1993 71),Z2906⟩,⟨⟨Z580,(R Z4102 u42 42),Z580,Z580⟩,Z1411,Z2283,Z3327⟩,⟨(R u48 (R u32 Z755 32) 48),Z1576,(R u50 Z2548 50),Z3591⟩,⟨Z998,(R (R Z1825 u44 44) u52 52),(R u50 Z2771 50),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1048,(R Z1874 u5 5),Z2817⟩,⟨⟨Z424,Z4033,Z424,Z424⟩,(R u57 Z1226 57),(R Z2063 u112 112),(R u122 Z3093 122)⟩,⟨⟨Z633,Z4130,Z633,Z633⟩,Z1481,Z2361,Z3390⟩,⟨Z866,(R u65 Z1670 65),Z2678,Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3921,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1089 70),(R u6 Z1918 6),Z2841⟩,⟨⟨Z501,Z4053,Z501,Z501⟩,Z1330,(R Z2165 u105 105),Z3211⟩,⟨⟨(R u70 Z676 70),(R Z4162 u60 60),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1513,(R u48 Z2390 48),Z3491⟩,⟨Z925,(R Z1744 u114 114),Z2703,Z3733⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3960,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1124 7),Z1958,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z528,(R Z4074 u60 60),Z528,Z528⟩,Z1378,(R (R Z2222 u105 105) u123 123),Z3292⟩,⟨(R u71 Z721 71),(R u32 Z1544 32),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3550⟩,⟨(R Z973 u52 52),Z1783,(R (R Z2752 u113 113) u125 125),Z3786⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3994 u42 42),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1163,(R u71 Z2002 71),Z2910⟩,⟨⟨Z596,(R Z4110 u60 60),Z596,Z596⟩,(R Z1424 u96 96),Z2304,Z3335⟩,⟨(R (R Z791 u96 96) u112 112),(R Z1582 u96 96),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3611⟩,⟨Z1002,Z1837,Z2787,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3885,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1055 u69 69),Z1883,Z2821⟩,⟨⟨Z451,Z4038,Z451,Z451⟩,(R u57 Z1234 57),(R u57 Z2081 57),Z3097⟩,⟨⟨(R u6 Z647 6),(R Z4137 u60 60),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1487,(R Z2376 u112 112),Z3417⟩,⟨Z892,Z1693,Z2682,Z3668⟩⟩,⟨⟨⟨Z161,(R Z3933 u60 60),Z161,Z161⟩,(R u70 Z1097 70),Z1926,Z2846⟩,⟨⟨Z507,Z4059,Z507,Z507⟩,(R Z1346 u59 59),Z2185,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z686,(R Z4166 u60 60),Z686,Z686⟩,(R Z1529 u96 96),Z2419,Z3501⟩,⟨Z931,Z1752,Z2716,Z3758⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3970,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1130 7),(R u7 Z1968 7),Z2887⟩,⟨⟨Z559,(R Z4079 u42 42),Z559,Z559⟩,(R u32 Z1387 32),Z2257,(R (R Z3315 u96 96) u112 112)⟩,⟨(R u71 Z729 71),Z1549,(R u57 (R u50 Z2490 50) 57),Z3568⟩,⟨Z979,Z1794,Z2757,Z3803⟩⟩,⟨⟨⟨(R u1 Z370 1),(R Z4009 u60 60),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 Z1181 32),Z2011,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z607,(R Z4114 u42 42),Z607,Z607⟩,Z1442,(R (R Z2323 u105 105) u125 125),Z3353⟩,⟨(R u1 Z802 1),(R u32 Z1589 32),(R (R Z2615 u52 52) u59 59),Z3616⟩,⟨Z1022,Z1843,(R Z2804 u114 114),Z3854⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
