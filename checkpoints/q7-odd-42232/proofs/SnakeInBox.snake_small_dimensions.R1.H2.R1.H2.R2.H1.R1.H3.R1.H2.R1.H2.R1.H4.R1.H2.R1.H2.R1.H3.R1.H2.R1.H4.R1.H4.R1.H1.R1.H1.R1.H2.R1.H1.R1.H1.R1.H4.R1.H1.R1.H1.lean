import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2440891 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3211543) (lf 286739) (lf 286739)) (lf 8560118009301034123428) (lf 105015911309471) (lf 123710025195679)) (node (node (lf 117110136348821) (lf 3219847) (lf 117110136348821) (lf 117110136348821)) (lf 8781505959783715651750) (lf 1468216364308684866) (lf 128108608430249)) (node (node (lf 6241361947) (lf 131953878499386) (lf 6241361947) (lf 6241361947)) (lf 35737953558581) (lf 15906513101) (lf 131407411994799)) (node (node (lf 11208532131) (lf 136355548954736) (lf 11208532131) (lf 11208532131)) (lf 68723839311931) (lf 118761551593620) (lf 8523726910))) (node (node (node (lf 630813) (lf 3195179) (lf 630813) (lf 630813)) (lf 129205167038635) (lf 106115691389089) (lf 53332622835744)) (node (node (lf 1253401) (lf 98967321215016) (lf 1253401) (lf 1253401)) (lf 132504104607919) (lf 114912455614661) (lf 131407546245291)) (node (node (lf 2214846487) (lf 1638472) (lf 2214846487) (lf 2214846487)) (lf 35737953443865) (lf 16040730831) (lf 132507192074449)) (node (lf 99517413531813) (lf 106115557187757) (lf 1117015867454554264) (lf 141304359002305))) (node (node (node (lf 1812111379) (lf 3309885) (lf 1812111379) (lf 1812111379)) (lf 11879686315) (lf 4765294659) (lf 1153045214162190496)) (node (node (lf 101715631349897) (lf 102266661453876) (lf 101715631349897) (lf 101715631349897)) (lf 3959840803) (lf 8560262142083443769480) (lf 1135039063399415980)) (node (node (lf 8191210140627843104918) (lf 138552693194836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614280857) (lf 12396644407632502292552) (lf 811091)) (node (lf 96218610196643) (lf 9298023808194401697964) (lf 14899962010) (lf 9482770506747171569856))) (node (node (node (lf 29139004497941) (lf 3293515) (lf 29139004497941) (lf 29139004497941)) (lf 3154468903) (lf 46734412161093) (lf 1892455)) (node (node (lf 120407194837147) (lf 1490998) (lf 120407194837147) (lf 120407194837147)) (lf 103366442524820) (lf 129207314800843) (lf 61030076833839)) (node (node (lf 106113677893785) (lf 139652607492186) (lf 106113677893785) (lf 106113677893785)) (lf 279256166205636634) (lf 6107603027) (lf 16711884985)) (node (lf 252227970163589156) (lf 34638576148511) (lf 68725987057741) (lf 3178765)))) (node (node (node (node (lf 1335443) (lf 3277083) (lf 1335443) (lf 1335443)) (lf 8560118009301034107016) (lf 7084410014100092207262) (lf 140202699612319)) (node (node (lf 1237015) (lf 102264782405656) (lf 1237015) (lf 1237015)) (lf 62125695672361) (lf 127007486189767) (lf 136904835670185)) (node (node (lf 4093878293) (lf 109964048269376) (lf 4093878293) (lf 4093878293)) (lf 35737953558569) (lf 5436465227) (lf 9372026984762366017710)) (node (node (lf 1351717) (lf 139654620758136) (lf 1351717) (lf 1351717)) (lf 68723570860077) (lf 123709622493385) (lf 69826371108926))) (node (node (node (lf 1679517) (lf 3178801) (lf 1679517) (lf 1679517)) (lf 129205167022243) (lf 106115557171377) (lf 123710025179297)) (node (node (lf 252215324504653832) (lf 109962437656616) (lf 252215324504653832) (lf 252215324504653832)) (lf 132504104607913) (lf 128107668906183) (lf 130857723322538)) (node (node (lf 6375596059) (lf 128656283091016) (lf 6375596059) (lf 6375596059)) (lf 94298575369917379513745432) (lf 14966972615) (lf 132507057856721)) (node (lf 98967590600869) (lf 103916399665309) (lf 52233044189259) (lf 141304224751857))) (node (node (node (lf 5570224147) (lf 3178821) (lf 5570224147) (lf 5570224147)) (lf 11879686309) (lf 5033746499) (lf 811043)) (node (node (lf 7969822190145161576596) (lf 1474612) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33538661834789) (lf 58829979639883) (lf 1957999)) (node (node (lf 53330676293663) (lf 1884262) (lf 53330676293663) (lf 53330676293663)) (lf 136901614182553) (lf 132505178595533) (lf 2089209)) (node (lf 127005338443943) (lf 9298023808193998979228) (lf 53332555817045) (lf 3162371))) (node (node (node (lf 10182836931263069331474) (lf 3244369) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 7449468967) (lf 11953868503918762827842) (lf 56631426072614)) (node (node (lf 102815008776339) (lf 128655075131446) (lf 102815008776339) (lf 102815008776339)) (lf 1499191) (lf 1053962173398212802) (lf 69826438291503)) (node (node (lf 864779649745649816) (lf 136354475212896) (lf 864779649745649816) (lf 864779649745649816)) (lf 105016045559963) (lf 6107586579) (lf 1024060)) (node (lf 97318121824421) (lf 69823216672815) (lf 105180088500219139439820828) (lf 3293453)))) (node (node (node (node (lf 1122313) (lf 3178789) (lf 1122313) (lf 1122313)) (lf 58827831861283) (lf 1581121) (lf 1144037465621381278)) (node (node (lf 87421443301523) (lf 1245208) (lf 87421443301523) (lf 87421443301523)) (lf 11216124826914795126824) (lf 126457663258823) (lf 1117024664621220008)) (node (node (lf 10537361557) (lf 123158187999296) (lf 10537361557) (lf 10537361557)) (lf 66524279136297) (lf 6375989323) (lf 1974385)) (node (lf 29140078370853) (lf 68723839311925) (lf 119311307448473) (lf 141304358756543))) (node (node (node (lf 647199) (lf 3162419) (lf 647199) (lf 647199)) (lf 1053944579064422562) (lf 141300197728417) (lf 141302345441489)) (node (node (lf 119307280507029) (lf 123156577386536) (lf 119307280507029) (lf 119307280507029)) (lf 1080969475564880040) (lf 128107668906181) (lf 139104396091627)) (node (node (lf 12819112095) (lf 139651399532616) (lf 12819112095) (lf 12819112095)) (lf 136901614297269) (lf 1712209) (lf 132506789224625)) (node (lf 56628003282983) (lf 106115557138605) (lf 52232909905947) (lf 141304224686273))) (node (node (node (lf 10403111059) (lf 3342661) (lf 10403111059) (lf 10403111059)) (lf 15906218149) (lf 13624713411) (lf 7181459523)) (node (node (lf 1269787) (lf 131953475846196) (lf 1269787) (lf 1269787)) (lf 270246767524986916) (lf 113813212455107) (lf 62129856929839)) (node (node (lf 53330676293657) (lf 2064508) (lf 53330676293657) (lf 53330676293657)) (lf 9150418326558640242840) (lf 123709085556937) (lf 2089143)) (node (lf 819750800968704162) (lf 35738356244511) (lf 51133398294605) (lf 3227907))) (node (node (node (lf 99516071190675) (lf 3277151) (lf 99516071190675) (lf 99516071190675)) (lf 12819243183) (lf 117111747322053) (lf 16040911047)) (node (node (lf 837756402579759250) (lf 139650191573046) (lf 837756402579759250) (lf 837756402579759250)) (lf 279253966913945622) (lf 6241755211) (lf 132507192090831)) (node (node (lf 1008911880453062808) (lf 131956831289446) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 104466222637210) (lf 51132995510293) (lf 17181941996)) (node (lf 128104984289447) (lf 106115691405487) (lf 53332690034719) (lf 3244303)))) (node (node (node (node (lf 110512261243017) (lf 3211559) (lf 110512261243017) (lf 110512261243017)) (lf 102816082665643) (lf 292766964886405152) (lf 53332690051105)) (node (node (lf 86871620378770) (lf 131951596797976) (lf 86871620378770) (lf 86871620378770)) (lf 106114751783085) (lf 44535120437257) (lf 60480320978986)) (node (node (lf 12684861589) (lf 136352327729216) (lf 12684861589) (lf 12684861589)) (lf 66524816023605) (lf 7449862223) (lf 7583957040)) (node (lf 10773132750418941878306) (lf 68723570810909) (lf 136904298930329) (lf 1153061708313116862))) (node (node (node (lf 1695919) (lf 3309881) (lf 1695919) (lf 1695919)) (lf 4094009387) (lf 9445602264933595480224) (lf 1013431976446263456)) (node (node (lf 119307817394325) (lf 136350717116456) (lf 119307817394325) (lf 119307817394325)) (lf 3557187603) (lf 8560262142083443769540) (lf 139104127639725)) (node (node (lf 14966579355) (lf 126458065109076) (lf 14966579355) (lf 14966579355)) (lf 106115288703129) (lf 53331750395977) (lf 8892402629997261095088)) (node (lf 56628540203047) (lf 139101174472861) (lf 414381199000682522) (lf 141303956119745))) (node (node (node (lf 46730922074131) (lf 3342663) (lf 46730922074131) (lf 46730922074131)) (lf 3288719403) (lf 4899512387) (lf 802852)) (node (node (lf 10404224882845128286226) (lf 102266795671606) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 270246767524872212) (lf 129206375243971) (lf 69826572574799)) (node (node (lf 123705863954589) (lf 128657491050586) (lf 123705863954589) (lf 123705863954589)) (lf 34638710399019) (lf 1008921229322191048) (lf 17249018089)) (node (lf 1035927981531652258) (lf 69823350956087) (lf 68725718605853) (lf 3350935))) (node (node (node (lf 117110136283283) (lf 3309935) (lf 117110136283283) (lf 117110136283283)) (lf 16040452267) (lf 116561924391109) (lf 136905372803303)) (node (node (lf 1286173) (lf 1523770) (lf 1286173) (lf 1286173)) (lf 105015642742935) (lf 14027432139) (lf 132507192058031)) (node (node (lf 3422855203) (lf 131957099724906) (lf 3422855203) (lf 3422855203)) (lf 1548349) (lf 414377900465750036) (lf 16980476092)) (node (lf 128105521160357) (lf 106115691372703) (lf 69825364451359) (lf 3178773))))) (node (node (node (node (node (lf 548883) (lf 3227927) (lf 548883) (lf 548883)) (lf 8560081976655523119240) (lf 140200551866551) (lf 140202833862863)) (node (node (lf 810733705035423890) (lf 92369177608216) (lf 810733705035423890) (lf 810733705035423890)) (lf 1450033) (lf 1468229558850879559) (lf 136905372803273)) (node (node (lf 2214830101) (lf 136351925076026) (lf 2214830101) (lf 2214830101)) (lf 31339772813353) (lf 15906480325) (lf 140203773485263)) (node (node (lf 11476967587) (lf 138554572243056) (lf 11476967587) (lf 11476967587)) (lf 33539064504365) (lf 14497259668) (lf 8523595838))) (node (node (node (lf 630829) (lf 3244331) (lf 630829) (lf 630829)) (lf 102816082649251) (lf 141300197744825) (lf 53332488618016)) (node (node (lf 18143619768341) (lf 100066832859176) (lf 18143619768341) (lf 18143619768341)) (lf 106114751766697) (lf 119310502125765) (lf 130307900137643)) (node (node (lf 4228128799) (lf 119860189937736) (lf 4228128799) (lf 4228128799)) (lf 66524816023593) (lf 13893198023) (lf 132507192074417)) (node (lf 94569275629730) (lf 106115557187741) (lf 1117012018828214424) (lf 141304358904033))) (node (node (node (lf 3422724115) (lf 3277119) (lf 3422724115) (lf 3422724115)) (lf 11611234469) (lf 5033730115) (lf 843875)) (node (node (lf 119309428072601) (lf 105565196386356) (lf 119309428072601) (lf 119309428072601)) (lf 3959840787) (lf 8560262142083443753096) (lf 1080994218401956012)) (node (node (lf 1318945) (lf 139652204838996) (lf 1318945) (lf 1318945)) (lf 106115288604825) (lf 12396716465226540220488) (lf 811059)) (node (lf 100616656707747) (lf 9298023808194401697948) (lf 122060489179290) (lf 9482770506746634698944))) (node (node (node (lf 46731190542357) (lf 3342667) (lf 46731190542357) (lf 46731190542357)) (lf 4228243499) (lf 5167980613) (lf 61029808136231)) (node (node (lf 102814874558611) (lf 119858981978166) (lf 102814874558611) (lf 102814874558611)) (lf 101167217803412) (lf 129207314768067) (lf 69826438324303)) (node (node (lf 123705863938201) (lf 126458870415456) (lf 123705863938201) (lf 123705863938201)) (lf 279256166205571098) (lf 5704933443) (lf 1153058409375531192)) (node (lf 252224121671548936) (lf 69823216705591) (lf 68725987057693) (lf 3195149)))) (node (node (node (node (lf 1597587) (lf 3178785) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 9371810785588751483038) (lf 1144037465621479630)) (node (node (lf 30238247673875) (lf 105563317338136) (lf 30238247673875) (lf 30238247673875)) (lf 62126769446957) (lf 127007486173379) (lf 1117024664621465800)) (node (node (lf 6241361941) (lf 116561118134336) (lf 6241361941) (lf 6241361941)) (lf 35737953558553) (lf 5436465223) (lf 8855513644349823500462)) (node (node (lf 29139809902627) (lf 139654889193596) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860061) (lf 136904298930389) (lf 17249067247))) (node (node (node (lf 1679533) (lf 3211569) (lf 1679533) (lf 1679533)) (lf 837765199746654370) (lf 106115557171361) (lf 141302345490641)) (node (node (lf 252219172996694024) (lf 116559507521576) (lf 252219172996694024) (lf 252219172996694024)) (lf 864788446912544936) (lf 119311039013061) (lf 1071986469458493610)) (node (node (lf 6375596055) (lf 131954818023496) (lf 6375596055) (lf 6375596055)) (lf 106115288719541) (lf 16040714439) (lf 132507057856689)) (node (lf 1368103) (lf 139100906021045) (lf 51133398278219) (lf 141304224751841))) (node (node (node (lf 3025491222364862709779) (lf 3195205) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12685025453) (lf 5570617411) (lf 7181492323)) (node (node (lf 7969822186296669536392) (lf 123157382692916) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 29140480991253) (lf 58829979607107) (lf 62129856929895)) (node (node (lf 35736342732825) (lf 1917034) (lf 35736342732825) (lf 35736342732825)) (lf 7084382990303170461848) (lf 123709085573321) (lf 2040039)) (node (lf 127005875314855) (lf 1564735) (lf 53332555817037) (lf 3187075))) (node (node (node (lf 10182981046451145187346) (lf 3342673) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 7449600047) (lf 112713432342723) (lf 16040927463)) (node (node (lf 120407194820755) (lf 131953610063926) (lf 120407194820755) (lf 120407194820755)) (lf 34638307680295) (lf 1679437) (lf 110620845065368920025317422)) (node (node (lf 1008894837821505688) (lf 138553498501216) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 103916399583387) (lf 1744981) (lf 8389361724)) (node (lf 101716168335525) (lf 69823216672799) (lf 1826911) (lf 3326221)))) (node (node (node (node (lf 40134926082057) (lf 3195173) (lf 40134926082057) (lf 40134926082057)) (lf 10994520702001000833058) (lf 292768064666533936) (lf 1144036915530023070)) (node (node (lf 100615582834835) (lf 123155503644696) (lf 100615582834835) (lf 100615582834835)) (lf 11216124835161333678124) (lf 126457663250626) (lf 1925227)) (node (node (lf 12684861595) (lf 126456722931776) (lf 12684861595) (lf 12684861595)) (lf 66524279136281) (lf 7449731147) (lf 7584202832)) (node (lf 3020234789) (lf 68723839311917) (lf 136903762026649) (lf 17114718431))) (node (node (node (lf 148439304618014) (lf 3195187) (lf 148439304618014) (lf 148439304618014)) (lf 1417261) (lf 7121298999747529801888) (lf 123709622460577)) (node (node (lf 119307817394327) (lf 126455112319016) (lf 119307817394327) (lf 119307817394327)) (lf 3691421747) (lf 119310502109321) (lf 132507057873101)) (node (node (lf 14966595743) (lf 1736788) (lf 14966595743) (lf 14966595743)) (lf 106115288719529) (lf 53331750412361) (lf 141303419117745)) (node (lf 56628540153895) (lf 106115557138589) (lf 423388948615282762) (lf 141304224555201))) (node (node (node (lf 84672462880915) (lf 3162439) (lf 84672462880915) (lf 84672462880915)) (lf 15906349229) (lf 13624729795) (lf 7181459491)) (node (node (lf 50031738724379) (lf 136351522422836) (lf 50031738724379) (lf 50031738724379)) (lf 270246767524986900) (lf 120410416455883) (lf 69826572574823)) (node (node (lf 10625612834976808796184) (lf 2080894) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 9150449853405433495704) (lf 132505178579145) (lf 1892535)) (node (lf 1035923583082487970) (lf 69823350956091) (lf 68725718605909) (lf 3260675))) (node (node (node (lf 117108257235091) (lf 3318163) (lf 117108257235091) (lf 117108257235091)) (lf 16040468655) (lf 112163609419970) (lf 16040911015)) (node (node (lf 981871590655615122) (lf 105565599039546) (lf 981871590655615122) (lf 981871590655615122)) (lf 252231819058266134) (lf 5436448837) (lf 132507192090799)) (node (node (lf 1335331) (lf 136354877866086) (lf 1335331) (lf 1335331)) (lf 855787295844155546) (lf 50583239802948) (lf 140754468831420)) (node (lf 101716168335497) (lf 106115691405471) (lf 69825498701903) (lf 3260687)))) (node (node (node (node (lf 11275534473) (lf 3227943) (lf 11275534473) (lf 11275534473)) (lf 129204361732267) (lf 106115691421873) (lf 53332622934096)) (node (node (lf 100065759912082) (lf 136349643374616) (lf 100065759912082) (lf 100065759912082)) (lf 132503030849709) (lf 43985364631620) (lf 58830449360938)) (node (node (lf 846764701413228692) (lf 138551351017536) (lf 846764701413228692) (lf 846764701413228692)) (lf 31339638497305) (lf 14027448523) (lf 132507192107241)) (node (lf 95119098552483) (lf 95507501207548606221221916) (lf 136903761928345) (lf 141304359002361))) (node (node (node (lf 13825851550) (lf 3178813) (lf 13825851550) (lf 13825851550)) (lf 3288703013) (lf 9445602264933327044768) (lf 1153045214564909216)) (node (node (lf 101715094446217) (lf 138549740404776) (lf 101715094446217) (lf 101715094446217)) (lf 3959873587) (lf 7969930299079227113608) (lf 139104396091597)) (node (node (lf 12819095703) (lf 128657088397396) (lf 12819095703) (lf 12819095703)) (lf 136902151184565) (lf 62127843418185) (lf 9445818464107209818288)) (node (lf 10846928735012546469922) (lf 139100905971885) (lf 423388398255423514) (lf 141303419248833))) (node (node (node (lf 29139004465171) (lf 3162443) (lf 29139004465171) (lf 29139004465171)) (lf 3288719399) (lf 46734412128323) (lf 6577225764)) (node (node (lf 10404368998033204142098) (lf 105565330604086) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916265447573) (lf 129207314784459) (lf 69826572574767)) (node (node (lf 106113677910169) (lf 131956025983066) (lf 106113677910169) (lf 106113677910169)) (lf 34638576115755) (lf 1080978823360118984) (lf 17249018073)) (node (lf 1384489) (lf 69823350956079) (lf 53332555767885) (lf 3178761))) (node (node (node (lf 99516339658901) (lf 3342703) (lf 99516339658901) (lf 99516339658901)) (lf 12819226791) (lf 1630279) (lf 132506789404873)) (node (node (lf 2214830107) (lf 123157785346106) (lf 2214830107) (lf 2214830107)) (lf 12282290327) (lf 13758980293) (lf 140203907735759)) (node (node (lf 2886000675) (lf 136355146301546) (lf 2886000675) (lf 2886000675)) (lf 35738222026805) (lf 50583239688212) (lf 2089087)) (node (lf 101716705222793) (lf 140200686117039) (lf 12913153249393756454942) (lf 3195157))))) (node (node (node (node (node (lf 548899) (lf 3162395) (lf 548899) (lf 548899)) (lf 8560118005452542083208) (lf 140200551866543) (lf 140202833862815)) (node (node (lf 954848893111279762) (lf 98966247473176) (lf 954848893111279762) (lf 954848893111279762)) (lf 35737416622121) (lf 113812943986883) (lf 136905372803241)) (node (node (lf 4093911069) (lf 138550948364346) (lf 4093911069) (lf 4093911069)) (lf 31339772813337) (lf 1062963875027697860) (lf 140203773485231)) (node (node (lf 11476983971) (lf 139654083887216) (lf 11476983971) (lf 11476983971)) (lf 33539064504349) (lf 118761551593620) (lf 69826371108926))) (node (node (node (lf 147339658756124) (lf 3260715) (lf 147339658756124) (lf 147339658756124)) (lf 129204361715875) (lf 106115691323553) (lf 123710025179345)) (node (node (lf 18143619751945) (lf 102265856147496) (lf 18143619751945) (lf 18143619751945)) (lf 132503030833321) (lf 128106595147973) (lf 131407411765419)) (node (node (lf 6375612447) (lf 123158724870216) (lf 6375612447) (lf 6375612447)) (lf 66524816023577) (lf 14966972619) (lf 132507191877809)) (node (lf 98967322140834) (lf 139101174472891) (lf 1117015867454455960) (lf 141304358904001))) (node (node (node (lf 1812127763) (lf 3309887) (lf 1812127763) (lf 1812127763)) (lf 12684992683) (lf 5570601027) (lf 876643)) (node (node (lf 6789122479188201341064) (lf 109963242962996) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 92484965266054652776169490) (lf 1663051) (lf 1135037413930401964)) (node (node (lf 35736342749209) (lf 1785946) (lf 35736342749209) (lf 35736342749209)) (lf 136902151184553) (lf 12396716473473078771788) (lf 679987)) (node (lf 127004935774371) (lf 9298023808194401632412) (lf 14698496154) (lf 9482770504547611443392))) (node (node (node (lf 46732801155093) (lf 3178833) (lf 46732801155093) (lf 46732801155093)) (lf 7449468971) (lf 5704851525) (lf 60480052543558)) (node (node (lf 120407060603027) (lf 123157516910646) (lf 120407060603027) (lf 120407060603027)) (lf 103366241058964) (lf 981897982156300482) (lf 69826438324271)) (node (node (lf 123708011454621) (lf 128657893703776) (lf 123708011454621) (lf 123708011454621)) (lf 270248416591036442) (lf 5704933395) (lf 2072701)) (node (lf 252227970163589128) (lf 69823216705583) (lf 68725718556749) (lf 3244301)))) (node (node (node (node (lf 1597603) (lf 3211553) (lf 1597603) (lf 1597603)) (lf 58827831877675) (lf 9371810785588483047582) (lf 1008928926708908190)) (node (node (lf 30238650343447) (lf 109961363914776) (lf 30238650343447) (lf 30238650343447)) (lf 62126769446953) (lf 113263121064130) (lf 1117024664621465768)) (node (node (lf 6241624093) (lf 1572928) (lf 6241624093) (lf 6241624093)) (lf 66524816023607) (lf 6376005711) (lf 9372026984762097385646)) (node (lf 2751766563) (lf 35738221977645) (lf 123709622493337) (lf 17249067231))) (node (node (node (lf 13691617436) (lf 3244337) (lf 13691617436) (lf 13691617436)) (lf 1053937981860438178) (lf 106115557105825) (lf 123710025113761)) (node (node (lf 252219172996677640) (lf 1376296) (lf 252219172996677640) (lf 252219172996677640)) (lf 1080961229026328744) (lf 128107132035269) (lf 129758144315562)) (node (node (lf 6375858207) (lf 136352864600136) (lf 6375858207) (lf 6375858207)) (lf 101717107974313) (lf 16040845519) (lf 141303419314385)) (node (lf 30239321546787) (lf 139100906021037) (lf 51133398278171) (lf 141304224751809))) (node (node (node (lf 10134659219) (lf 3227973) (lf 10134659219) (lf 10134659219)) (lf 15906250925) (lf 3615931174303144902723) (lf 6913024067)) (node (node (lf 7969822190145161576584) (lf 126455917625396) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538930286629) (lf 12175256455500821782594) (lf 69826572574827)) (node (node (lf 53328528777241) (lf 1966192) (lf 53328528777241) (lf 53328528777241)) (lf 9150449853405433594024) (lf 132505178595529) (lf 2039991)) (node (lf 127005338427555) (lf 35738356244535) (lf 68725987057755) (lf 3195139))) (node (node (node (lf 10182981059645553156114) (lf 3195229) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 11879702699) (lf 117111478853827) (lf 15638257863)) (node (node (lf 120409073901723) (lf 136351656640566) (lf 120409073901723) (lf 120409073901723)) (lf 34638307581975) (lf 5436448843) (lf 132507192090855)) (node (node (lf 1008911880453079196) (lf 139653010145376) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 105015911211163) (lf 51132995625029) (lf 8389361724)) (node (lf 92919941079177) (lf 96111964126363120197550110) (lf 53332690034767) (lf 3162383)))) (node (node (node (node (lf 145138219417609) (lf 3227941) (lf 145138219417609) (lf 145138219417609)) (lf 10994736874783114616866) (lf 292768064666533920) (lf 1843297)) (node (node (lf 100615985504407) (lf 126454038577176) (lf 100615985504407) (lf 100615985504407)) (lf 11216124835161333661736) (lf 1646665) (lf 61030076801067)) (node (node (lf 10805813397) (lf 128655746220096) (lf 10805813397) (lf 10805813397)) (lf 35737953542185) (lf 6375989319) (lf 7584202800)) (node (lf 3557105701) (lf 68723839311901) (lf 136904298930377) (lf 17114718399))) (node (node (node (lf 1433759) (lf 3309875) (lf 1433759) (lf 1433759)) (lf 3288703019) (lf 9445602264933595545776) (lf 141302345441441)) (node (node (lf 88520954912905) (lf 128654135607336) (lf 88520954912905) (lf 88520954912905)) (lf 3959857203) (lf 128106595131529) (lf 132507057873069)) (node (node (lf 10671579287) (lf 119860995244116) (lf 10671579287) (lf 10671579287)) (lf 136902151184567) (lf 62127843434569) (lf 9445818464107210014928)) (node (lf 56628003266595) (lf 139101174472885) (lf 423388948615282714) (lf 141303956250849))) (node (node (node (lf 1220629) (lf 3211591) (lf 1220629) (lf 1220629)) (lf 8707709976289488486564) (lf 111063963566275) (lf 6644342821)) (node (node (lf 50031738740763) (lf 138550545711156) (lf 50031738740763) (lf 50031738740763)) (lf 252230719546621972) (lf 129206509478091) (lf 62129856897103)) (node (node (lf 10625756950164884652056) (lf 123159932829786) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1531963) (lf 132506252353741) (lf 139654621610166)) (node (lf 1035927981128999074) (lf 35738356211759) (lf 51133398294557) (lf 3293443))) (node (node (node (lf 99516339626131) (lf 3162479) (lf 99516339626131) (lf 99516339626131)) (lf 11745452199) (lf 116561655931074) (lf 15503777959)) (node (node (lf 981886983952629915) (lf 109963645616186) (lf 981886983952629915) (lf 981886983952629915)) (lf 279253966913847318) (lf 6241787981) (lf 140203907735783)) (node (node (lf 2617548835) (lf 138553901154406) (lf 2617548835) (lf 2617548835)) (lf 103366643761306) (lf 50583239802900) (lf 17181941948)) (node (lf 128105521160359) (lf 140200686117051) (lf 69825498701855) (lf 3293455)))) (node (node (node (node (lf 13423018121) (lf 3309863) (lf 13423018121) (lf 13423018121)) (lf 102815948431523) (lf 106115691421857) (lf 53332622934048)) (node (node (lf 100066162573463) (lf 138548666662936) (lf 100066162573463) (lf 100066162573463)) (lf 106114751783081) (lf 40136872591368) (lf 495454789460115498)) (node (node (lf 1302559) (lf 139650862661696) (lf 1302559) (lf 1302559)) (lf 66524279119913) (lf 14027448519) (lf 141303419363565)) (node (lf 99517145063587) (lf 95509714830349899919622172) (lf 1117015867454554312) (lf 141304359002353))) (node (node (node (lf 1204243) (lf 3195197) (lf 1204243) (lf 1204243)) (lf 4094042157) (lf 9445602263833815416992) (lf 1153045214564843680)) (node (node (lf 119307280490633) (lf 139649252048936) (lf 119307280490633) (lf 119307280490633)) (lf 3691405347) (lf 8560226109437932765320) (lf 139104396091565)) (node (node (lf 14966579351) (lf 131955623329876) (lf 14966579351) (lf 14966579351)) (lf 101716973658265) (lf 62128917192781) (lf 9445818464106941382832)) (node (lf 10847144907794660253730) (lf 139100905971869) (lf 122610245001371) (lf 9482770506747171700960))) (node (node (node (lf 46731190509587) (lf 3195211) (lf 46731190509587) (lf 46731190509587)) (lf 4228259887) (lf 5167947843) (lf 6577225764)) (node (node (lf 87421711769747) (lf 109963377180726) (lf 87421711769747) (lf 87421711769747)) (lf 103915996881045) (lf 120410416439491) (lf 69826438324327)) (node (node (lf 123705863954585) (lf 136354072559706) (lf 123705863954585) (lf 123705863954585)) (lf 2287666513556575436826) (lf 1080987069898670284) (lf 17249018041)) (node (lf 26940786663461) (lf 69823350956063) (lf 68725987057749) (lf 3211529))) (node (node (node (lf 117108525703317) (lf 3252619) (lf 117108525703317) (lf 117108525703317)) (lf 16040452263) (lf 56629748359235) (lf 132506789404841)) (node (node (lf 1946378261) (lf 126456320278586) (lf 1946378261) (lf 1946378261)) (lf 855785096552431766) (lf 15906480331) (lf 140203907735727)) (node (node (lf 3422871587) (lf 138554169589866) (lf 3422871587) (lf 3422871587)) (lf 35738222026797) (lf 119311307415701) (lf 69826438225983)) (node (lf 128105521160329) (lf 140200686117023) (lf 123710025195727) (lf 3227925))))) (node (node (node (node (node (lf 141841429446674) (lf 3195163) (lf 141841429446674) (lf 141841429446674)) (lf 8560118009301034123400) (lf 140200551866527) (lf 140202699612367)) (node (node (lf 954862087519248530) (lf 100065759117336) (lf 954862087519248530) (lf 954862087519248530)) (lf 62126769446959) (lf 127007083520195) (lf 132506789159081)) (node (node (lf 6241394717) (lf 139650460008506) (lf 6241394717) (lf 6241394717)) (lf 66524279136309) (lf 1695823) (lf 9372026984762366017742)) (node (node (lf 93469629776035) (lf 138555109113976) (lf 93469629776035) (lf 93469629776035)) (lf 68723570860085) (lf 14295793812) (lf 69826371108926))) (node (node (node (lf 1417373) (lf 3309867) (lf 1417373) (lf 1417373)) (lf 129205167055019) (lf 141300197744801) (lf 141302345490649)) (node (node (lf 252219172996694036) (lf 105564391079976) (lf 252219172996694036) (lf 252219172996694036)) (lf 132504104607917) (lf 128107132035271) (lf 130857723322570)) (node (node (lf 2080595991) (lf 126457259802696) (lf 2080595991) (lf 2080595991)) (lf 66524279021593) (lf 16040714443) (lf 141303419347177)) (node (lf 98967590576290) (lf 103916399665325) (lf 1794139) (lf 141304358772929))) (node (node (node (lf 3422740499) (lf 3350935) (lf 3422740499) (lf 3422740499)) (lf 15906218155) (lf 6644342851) (lf 811075)) (node (node (lf 7969714099905612644488) (lf 116560312827956) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1482805) (lf 58829979623499) (lf 1135039063399170220)) (node (node (lf 53328528793625) (lf 1835104) (lf 53328528793625) (lf 53328528793625)) (lf 136902151184537) (lf 114912858317001) (lf 6577340466)) (node (lf 100617059377319) (lf 9298010295745849426076) (lf 122060489179290) (lf 9482761497348356702400))) (node (node (node (lf 46732801187861) (lf 3211601) (lf 46732801187861) (lf 46732801187861)) (lf 4228243495) (lf 5704884293) (lf 60480052543526)) (node (node (lf 120409073885339) (lf 126456051843126) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163456660) (lf 1053955576194228418) (lf 69826438291535)) (node (node (lf 123708011454617) (lf 131956428636256) (lf 123708011454617) (lf 123708011454617)) (lf 279255615845777434) (lf 6107586627) (lf 1024092)) (node (lf 252227970163572744) (lf 69823216705567) (lf 68725718556701) (lf 3260685)))) (node (node (node (node (lf 13020446866) (lf 3277089) (lf 13020446866) (lf 13020446866)) (lf 58827831894059) (lf 9371806279240076607646) (lf 1144037465621479582)) (node (node (lf 1252017190694215698) (lf 116558433779736) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 11215908654132681343016) (lf 126457260597442) (lf 1117020816129196200)) (node (node (lf 10805813403) (lf 119859653066816) (lf 10805813403) (lf 10805813403)) (lf 31339772715033) (lf 7449747535) (lf 9372022478413690945710)) (node (lf 3557072931) (lf 35738221977629) (lf 136903762026697) (lf 17249067199))) (node (node (node (lf 385055) (lf 3309873) (lf 385055) (lf 385055)) (lf 1053944578930204834) (lf 141300197728433) (lf 141302345490593)) (node (node (lf 88520954929301) (lf 119858042454056) (lf 88520954929301) (lf 88520954929301)) (lf 1080969475564880044) (lf 114912455598217) (lf 130857655943338)) (node (node (lf 10805829787) (lf 138551887888456) (lf 10805829787) (lf 10805829787)) (lf 101717107974297) (lf 8781650092566125297862) (lf 141303419314353)) (node (lf 56627600613411) (lf 139100906021021) (lf 52232909905995) (lf 141304224686305))) (node (node (node (lf 10403094675) (lf 3293509) (lf 10403094675) (lf 10403094675)) (lf 12684992677) (lf 13356277955) (lf 6913024035)) (node (node (lf 7969822190145161560200) (lf 128654940913716) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661720085) (lf 12175328513094859710530) (lf 62129856929871)) (node (node (lf 53330676293661) (lf 2031736) (lf 53330676293661) (lf 53330676293661)) (lf 9150449853405433594008) (lf 132506252353743) (lf 2089191)) (node (lf 127005875298467) (lf 35738356244527) (lf 53332555816989) (lf 3219847))) (node (node (node (lf 86321931657363) (lf 3277149) (lf 86321931657363) (lf 86321931657363)) (lf 11879702695) (lf 117111747289283) (lf 15638257831)) (node (node (lf 120409073868947) (lf 138550679928886) (lf 120409073868947) (lf 120409073868947)) (lf 279253966913945638) (lf 5167996997) (lf 140203907735787)) (node (node (lf 1008911880453079192) (lf 128658296356966) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 104466222637226) (lf 46734814781461) (lf 141304224653501)) (node (lf 128104447402149) (lf 106115691405495) (lf 69825498701915) (lf 3211535)))) (node (node (node (node (lf 145140366901257) (lf 3309861) (lf 145140366901257) (lf 145140366901257)) (lf 10994736881380318609451) (lf 292768064398032928) (lf 53332690051153)) (node (node (lf 100615985488019) (lf 128653061865496) (lf 100615985488019) (lf 100615985488019)) (lf 97318524526761) (lf 44535120453701) (lf 60480320979018)) (node (node (lf 12684894365) (lf 131954281152576) (lf 12684894365) (lf 12684894365)) (lf 35737953542169) (lf 7449731143) (lf 62129789599792)) (node (lf 3557138469) (lf 68723570810925) (lf 123709622395033) (lf 17114587327))) (node (node (node (lf 1695903) (lf 3211577) (lf 1695903) (lf 1695903)) (lf 3020251173) (lf 9445602264933595545760) (lf 1153045214564909264)) (node (node (lf 101715631349909) (lf 131952670539816) (lf 101715631349909) (lf 101715631349909)) (lf 3557187619) (lf 128107668971721) (lf 139104127639757)) (node (node (lf 12819095707) (lf 123159530176596) (lf 12819095707) (lf 12819095707)) (lf 106115288703145) (lf 62128917192783) (lf 9445818464107210014896)) (node (lf 56628540137507) (lf 139101174472877) (lf 423388948615217178) (lf 141303956250817))) (node (node (node (lf 29138736029715) (lf 3227975) (lf 29138736029715) (lf 29138736029715)) (lf 1433647) (lf 1613893) (lf 802884)) (node (node (lf 50031738707987) (lf 139650057355316) (lf 50031738707987) (lf 50031738707987)) (lf 270245118056103956) (lf 120410282221763) (lf 62129856897071)) (node (node (lf 10625756967207516225564) (lf 126458467762266) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 34638710399027) (lf 132506252353737) (lf 2039929)) (node (lf 1035927981531660455) (lf 35738356211743) (lf 68725718605901) (lf 3326211))) (node (node (node (lf 117108525670547) (lf 3285391) (lf 117108525670547) (lf 117108525670547)) (lf 12819226795) (lf 116561924366530) (lf 1071984270166769830)) (node (node (lf 981886983952621714) (lf 116560715481146) (lf 981886983952621714) (lf 981886983952621714)) (lf 12819308727) (lf 6241755205) (lf 132507192058063)) (node (node (lf 2885984291) (lf 139653412798566) (lf 2885984291) (lf 2885984291)) (lf 104466155389082) (lf 46734747664404) (lf 140754468831420)) (node (lf 128104984289445) (lf 106115691372719) (lf 69825364451407) (lf 3326223)))) (node (node (node (node (lf 13423149193) (lf 3162411) (lf 13423149193) (lf 13423149193)) (lf 129204227498147) (lf 106115691389105) (lf 436900847076114464)) (node (node (lf 100066162565266) (lf 139648178307096) (lf 100066162565266) (lf 100066162565266)) (lf 132503030849705) (lf 43985364615176) (lf 131407546245323)) (node (node (lf 2214846491) (lf 116561655005256) (lf 2214846491) (lf 2214846491)) (lf 66524279119897) (lf 14966989007) (lf 141303419363561)) (node (lf 99517413499043) (lf 106115557187765) (lf 1008925627771322520) (lf 141304359002337))) (node (node (node (lf 1543675923) (lf 3277117) (lf 1543675923) (lf 1543675923)) (lf 4094009381) (lf 1597507) (lf 9445746397715736690848)) (node (node (lf 119309428007061) (lf 100067638165556) (lf 119309428007061) (lf 119309428007061)) (lf 3691405331) (lf 8560262138234951729288) (lf 1135039063399416012)) (node (node (lf 14966841503) (lf 136353669906516) (lf 14966841503) (lf 14966841503)) (lf 136901614280873) (lf 62128917192777) (lf 9445818463007429755056)) (node (lf 10847144912193109418018) (lf 7084401006900703232156) (lf 14899962058) (lf 9482770506747171700928))) (node (node (node (lf 46732801122323) (lf 3244363) (lf 46732801122323) (lf 46732801122323)) (lf 7449485359) (lf 5704818755) (lf 557092)) (node (node (lf 102815008792731) (lf 116560447045686) (lf 102815008792731) (lf 102815008792731)) (lf 103366442524836) (lf 129206509461699) (lf 61030076833871)) (node (node (lf 123708011454623) (lf 138553095848026) (lf 123708011454623) (lf 123708011454623)) (lf 279256166205636650) (lf 1080987069898653896) (lf 16712016089)) (node (lf 2066251531580122365960) (lf 34638576148527) (lf 53332555767837) (lf 3227913))) (node (node (node (lf 117110136316053) (lf 3187075) (lf 117110136316053) (lf 117110136316053)) (lf 16040583343) (lf 56630151028807) (lf 136904835915977)) (node (node (lf 4093878299) (lf 128655343566906) (lf 4093878299) (lf 4093878299)) (lf 1515577) (lf 14027432133) (lf 131407411994831)) (node (node (lf 3615787041520735256611) (lf 139653681234026) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 35738222026781) (lf 14497259716) (lf 8523726942)) (node (lf 6789194545579406164104) (lf 105015911309487) (lf 140202833862875) (lf 3277077))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2636183830d1185 0x263446d8319117d 0x236c19188a2931b 0x264603f8584931f) (w 0xca4c9c4510d4d 0x22043f749958fde 0x265e00380330f9a 0x11524ccc1b70372)) (q (w 0x1194492499b89ba 0x267e1c88768933b 0xdc24d0c3e30f01 0x181c2df49a3873e) (w 0xb24d3c4e1134b 0x19624d4c6b90d6e 0x21fc3f049ab8312 0x1c4d6c0250f92))) (q (q (w 0x1ab24d8c067135f 0x1f2400349b389c6 0x26d636586668f93 0x944dbc7cf0fc5) (w 0x61a4ddc7ef1373 0x13f401649bd84f6 0x26fe35486af04a6 0x26b24e0c3af1351)) (q (w 0x24da4d6c007032e 0x6cc177499d933a 0x271623d852e9387 0x17024e3c0ef0b81) (w 0x232a4e4c371027e 0x196a4e5c89300ca 0x13f43b849cd88ae 0x274627e85c4939f)))) (q (q (q (w 0x274e27e82470059 0xea34ec6450d39 0x191434b49d589a6 0x27660c482e493af) (w 0x1a624edc6f70075 0x8a435749dd8c8a 0x216c43f884893bf 0x1f34323800693c3)) (q (w 0x15843a347cf8f9e 0x27961d8802c93c7 0x196a4f3c6430cb1 0xc0c16a49e988ca) (w 0xe1c16849eb8566 0x21dc41249ed856a 0x192c3a348099012 0x215e43e8856904b))) (q (q (w 0x206a4f7c7a10ee1 0x190c32d481b90fa 0x27ce23f866493e3 0x1e024fac5cd0ed5) (w 0xedc01649f78da6 0x27e6154843c876f 0x268a4fdc5ef0f05 0x17ac3c149fd87ea)) (q (w 0x2806237857e93ff 0x1cea501c3810ed5 0xdc2502c6fb0a9e 0xaa421d4a078756) (w 0x282e1d283709413 0x201a268c4d108a9 0x36c3f788079102 0x14643c04a0d8066))))) (q (q (q (q (w 0x4fc2064a0f8f06 0x201643f88049423 0xb2509c4710afd 0x17ac3bf4a158d7a) (w 0x2866287877e942f 0xea50dc5f30c42 0x100c1b84a1d84f6 0x190c3698666943f)) (q (w 0x288e32186689443 0x289636986430cc9 0x1dfa50ac6bb1429 0xed43ba4a278dce) (w 0x28ae15982d49453 0x1fda516c53f0c41 0x10ca3ecc0330fb2 0xb7a3fbc3370552))) (q (q (w 0xcdc4fc4a2f873e 0x28c619b8a0893f3 0x1da250cc50d1431 0x220441e4a338702) (w 0x1fcc43b8842907b 0x79a421c03307da 0xf643c14a35851a 0x28e61ec8780946f)) (q (w 0x10d251dc6c90efd 0x1be44ed4a3d8552 0x276e1da82e08df3 0x33251fc5970c7d) (w 0x1cf2520c34302ce 0x1dd2521c6fb0a9a 0x1af435d802d0772 0xee41db4a458ee2)))) (q (q (q (w 0x29163d88a44876f 0xf061e180270781 0xf0e22884fb08ed 0x1e1242dc87f10b5) (w 0x21cc43c478587a6 0x21e601986eb0fea 0xb4a523c4650cad 0xe443b54a4980ca)) (q (w 0xf2c1bc84389497 0x1f263e587c8949b 0x1d9a3e5c2650425 0x1942ba4a4f8bba) (w 0x1f863f0802494a3 0xc6415a837b05a1 0x29561bd841494a7 0x28e252bc06105a5))) (q (q (w 0xacc1784a598dba 0x297629f871294b7 0x53c4ddc9bb0065 0x1f3644087cc94bf) (w 0x1860a58061014d 0xbba053c6450cad 0x1ea43b84a6187b2 0x2996233865694c7)) (q (w 0x15944d74a678c8a 0x29ae2ef8a698ac6 0x1d1a536c4570b0d 0x1ebc3b84a6f8586) (w 0x29ce1e682f094e3 0xb9253ac4630cad 0xcac21e4a7780fe 0x29ee36e866694f3)))))) (q (q (q (q (q (w 0xbc253ec53f0e31 0x1b743324a7f8576 0x2a0e32286589503 0x1dca542c79d0ee1) (w 0x1b343bf4a878f3a 0x2a2e0a386209513 0x27a2546c3790ef1 0xf2c3c14a8f8c8a)) (q (w 0x2a4e36486649523 0x1c5254ac4650ae5 0x19145234a97851a 0x2a6e0a8861c9533) (w 0x27c254ec19505a9 0xde43b54a9f832a 0x2a8e1bd83609543 0x2a9632181b70ccd))) (q (q (w 0x186a553c19505a1 0x6cc3334aa98a7e 0xb52556c6431557 0x1b4c3bf4aaf80ca) (w 0x28ee51d873a9563 0x1612559c19513cd 0x1fc1a94ab588ae 0x1e41724ab7869a)) (q (w 0x2ad602a8ab49573 0xb42549c47b1525 0x192c3324abb8566 0xe1c3b54abd8d96) (w 0x2b0638686a6957f 0x1a9a550caa105c1 0x115c32b4ac38f26 0x2b1e1f18782958b)))) (q (q (q (w 0x1d1a564c6dd0efd 0x1fc401946538ca6 0x2b2e1e987808fe3 0x1e02566c49903cd) (w 0x190c3a34acf8d92 0x2b4e1e5878095a3 0x14fc56ac4650935 0x2b661a1843295af)) (q (w 0x10e256dc6c90d51 0xc1c1784add8796 0x41430e4adf8566 0x27ae0ca89ea95c3) (w 0x279a571c28d0e31 0xad41684ae58312 0x21d643f887495cf 0x139a574c1191429))) (q (q (w 0x21fc3f64aeb88a2 0x2bb615a87468fdb 0x25ba577c1130b89 0x253a578c6430c8a) (w 0xacc46c4af38e92 0x92c1df4af5856a 0xa7c37e873c95ef 0x248e232892295f3)) (q (w 0xaec57dc3cd05dd 0x2bfe3218a4695fb 0x2452580c5010ab1 0x212581c8ff0702) (w 0x2c1617182df0232 0xefa583c13f0815 0x1daa584c0290056 0xb2570c5e315c2))))) (q (q (q (q (w 0x94c585c113139e 0x1dd4586c5c10b7e 0xa401386c2961f 0x2c4e1e988da9623) (w 0xd8258ac9a10f02 0x11a258bc2bb07c6 0x2c6632c865f0c8e 0x20a2429c87f10a5)) (q (w 0x1b0258dc0330fda 0x26fa35fc6bf0056 0x1b061bb836f0226 0x1cf258ec6430ccd) (w 0x1da258fc7bb0aae 0x82c4ee4b2186f2 0x57c07681409647 0x4bc087816a964b))) (q (q (w 0x2ca6114836e964f 0x16fa595c5ef0efd 0x17343b34b2d89b6 0x2cc60c2836e965f) (w 0x1d8a599c0190189 0x212a59ac6890b36 0xde41b7484b9102 0x2ce6113836e966f)) (q (w 0x2cee12e825b05dd 0x20aa426c87d1099 0xa3c4dbc025136e 0x213e439884e967b) (w 0x1d9a3e6c7cd000d 0x140439e4b3f8bc2 0x18cc39f4b418e6e 0x2d162e689349687)))) (q (q (q (w 0x1fa25a3c7410cad 0xb4a3f4c02510e6 0x17d43c14b498216 0xbba5a6c3eb1697) (w 0x925a7c26b04d2 0x1d9c1cc83970bc2 0xe643b54b518ed2 0x24e25aac5e316a7)) (q (w 0x91c1164b578e9e 0xb426a86a696b3 0x1fb63f6803296b7 0xdba5aec10b0ed5) (w 0x26a43b94b5f8442 0x1acc35a802c8ee7 0x2d8e110802c96c3 0xea5b2c3a50ee9))) (q (q (w 0xdc25b3c6f30de2 0x1f8c5a84b698272 0x1b8c01987ef1102 0x1fbe08784368fc7) (w 0x33a5a8c6a30b89 0x13842974b6b8032 0x2dbe00c84c096db 0x2dc627086ff0d4d)) (q (w 0x168a5b9c4e10d4d 0x2dd631e863702ce 0x1e025bbc4e10b7d 0x640664b798d9a) (w 0x2df601583c896f7 0x2dfe0a883170829 0x2e060ce81a10459 0x28ba575c4fb15d5))))))) (q (q (q (q (q (q (w 0xd2459a4b838676 0x18618b8060966b 0x1a3e8c7d1000d 0x1f5400347d38fa6) (w 0x1e3eb80068fab 0x923ebc7e70049 0x1fac01247e58fca 0x1f9e3f98032804b)) (q (w 0xb12019c7f50065 0x20c416247eb906a 0xb1641982c48fe7 0x1fca3fac87f103d) (w 0x22043fd47f390fe 0x204e44088128ff7 0x217240fc8811041 0x220443648219102))) (q (q (w 0xb1644082c49063 0x1ff23efc87d0fbd 0x21f440147fd90fa 0x205643e88149007) (w 0x1f4a3e8c87d0fa1 0x21dc3eb47d390ee 0x1f9e43b87e68faf 0x1f52419c87310c1)) (q (w 0x21cc01947d590e6 0x1e42380068067 0x282a012c8470049 0x64c4f3483587de) (w 0xf3418489c2908f 0x91c357485d8576 0x138c22a48618d4e 0xf34184841290db)))) (q (q (q (w 0xad418a8aa690e7 0x136c239857e90ef 0x93c0d1487d89c6 0x1e443fc2e305c2) (w 0x27b60ca89ec9103 0x282e35388610d8d 0x282a440c0091101 0x1aa25c2c45108de)) (q (w 0xab41268b878482 0x2e2e09e80989713 0x182e30780370c15 0x1c34307c0350c21) (w 0x28dc46c4b8d8a5a 0x2bc432b4b8f91e6 0x2e4e053897e9723 0x1a5a5cac13901e1))) (q (q (w 0x2a244744b978d96 0x2c4a5cccac711d6 0x236a589c783158e 0x2e3a5cdc3d307c6) (w 0x192c53d4b8f9626 0x2e76294849294f7 0x8aa5cfc13d0139 0xe429286af10c2)) (q (w 0x2e8e5b086a69743 0x2e961148b610d51 0x23b44818ac71311 0x9e413e8186974f) (w 0x2eae099816a9753 0x2eb6193801303cd 0x2ebe18983111105 0x2ebc4518327110d))))) (q (q (q (q (w 0x2041d982e0975f 0x12ac25887389763 0x252436586989767 0xd825dac94b129a) (w 0x14dc4dd4bb7879a 0x2eee0a38bb98a7a 0x226c30e861b029a 0x1b025dec9691302)) (q (w 0xe042094bbf8452 0x14a42604bc1879a 0xaec1774bc38a3e 0x251c2f78944978b) (w 0xdec43b4bc792a6 0x2f2e56388e09793 0x2f3645083071145 0x2f34188831d117d))) (q (q (w 0x2f3e1e9890c979b 0xc744614bd18f06 0xc644504bd3914e 0x26ea5e9cbd30646) (w 0x286e30e8a1b0bb6 0x203c0a980fb0b69 0x186c30e8a190fce 0x54a5eac5610b92)) (q (w 0x190c4a44bd79016 0x24e25edc74717b3 0x2f7e3a38bdd8c86 0x176c5f0c4670ae5) (w 0xe0c3e487e117c7 0x191c324806700be 0xad43a382d515ce 0x2f9e3a5894897cb)))) (q (q (q (w 0x2fa60a987d7101d 0x26a2401c8030fe1 0x2fae3b887750772 0x1d1a5f6c78312a5) (w 0x1142dd4bef8c8a 0x2fce3fe87e497e3 0x1ffa5fac0d7135d 0x23825fbc06b0fa6)) (q (w 0xf944dd4bf98e9a 0x2a0c4a54bfb87ce 0x2f244868beb17fb 0x254445688c9032a) (w 0x30061f182f097ff 0x104a601c3470ec5 0x15d2602c28d062a 0x2a2449e4c078b92))) (q (q (w 0x14fc4944c099276 0x6cc53d4c0b92f2 0xe0c0c882d0981b 0x30461468412981f) (w 0x186a609c1430871 0x305e2e58c158a72 0x265a60cc37b05a5 0x188a60dc1b1035e)) (q (w 0x159c3a34c1d82a6 0xb52610c651183f 0x2ad60ca865b156a 0x160a611c3d30f05) (w 0x15a43e84c2580aa 0x30a661188c2984f 0x3052615c5c91529 0x15943e44c2d8bb6)))))) (q (q (q (q (q (w 0x15845284c2f8ac6 0x1b4c4d04c318b92 0x30d62e589b89867 0xb543a0856f0cb5) (w 0x303e15a8c0e8adf 0x176c4dc4c37863a 0x1b4c4b34c398bbe 0x1b344d04c3b92c6)) (q (w 0x30fe2e88be0987b 0x2312620c6c9142d 0x11445774c4388ca 0x163c2818473005a) (w 0x2bbe12985830b0e 0x1714622c04f1729 0x2bbc08c802d139e 0x1dd43b88253161e))) (q (q (w 0x2c3e2928aea95df 0x2c363ba8b0d0ee1 0xa1403587fd0fe1 0x2dfc20a804101f6) (w 0x2dfe16983610826 0x161a623c2651419 0x273c28185c5188a 0x2b9a622c3b9076e)) (q (w 0x65432f4c49832a 0x1dd41bc8c489897 0xf4c1bd8b7e989b 0x14f43894b7f856a) (w 0x313618e8c4c989f 0xb4a628c013093d 0xad41c28c5380ce 0xdec0a4841498ab)))) (q (q (q (w 0x316610f86a898af 0x245a62dc6451295 0x85262ec9150d9a 0x244a404c0db1012) (w 0x119432f4c5f8da6 0xd8406885c098c3 0x186a632c37918c7 0x1fb461c8c679432)) (q (w 0xd7a634c80b101a 0x23a623c361188e 0x200e1788b4f1006 0x31ae15a82d300be) (w 0x116e2b1845b0ae5 0x31b62b2805f0ae9 0xad40ca856f17c9 0x116c63687d097cb))) (q (q (w 0x1fc44ca87e11872 0x119c2bd4c6f8fda 0x1fb44ca87e11872 0x3196632877698e3) (w 0x15ec61784670fc1 0xb3c6234c738aea 0x315415a8c6d18e6 0x111c3a34c47831e)) (q (w 0x97c13481e0888f 0x5c14981de98e7 0xd9c29c853d02f6 0x30e40a980db0c46) (w 0x202c41487e1100e 0x31bc3f689950fb6 0x1e0c2fa85f318e6 0x17c6078c550f02))))) (q (q (q (q (w 0x77e15a82d500ca 0x14e663481531435 0x25ca50dc4650aed 0x1d344784c698ea6) (w 0x24741e688f098eb 0x31e65e4891c98ef 0x8aa63dc19514a5 0xad416a4c7d830a)) (q (w 0x31fe0ca831b00ca 0x32062b185650f99 0x320e4b386cd12c9 0x2592642ca8312c9) (w 0x19243e74c878dba 0x322641089948f9f 0x1643f0845b0f99 0x32042ba405980c6))) (q (q (w 0x1fb44ca8c3900b2 0x1f8402e87cc80b3 0x15d42b9846708be 0x1fb44ca8c391902) (w 0x233c36688d080bb 0x234436988cc88b7 0x323632288ce9917 0x2c32647cbb90c35)) (q (w 0x31163b88775188a 0x36a633c5f318cd 0x1a5410a4c9180be 0x324e18e8c488d2b) (w 0x265450c81530c41 0x26e44ca85f3101a 0xf4c1f283e7181e 0x325e26d8558992b)))) (q (q (q (w 0x32663a6874b11cd 0x28642f08be90c41 0x26e44ca85f318ce 0x326e1c3876897d3) (w 0x1aa60ac5e11829 0x2fe44a74bf397e6 0x22b44f68303063a 0x1f5c4374bff97fe)) (q (w 0x27b445e4c9d8bd2 0x49c02280da993f 0x24e4369893c824f 0x1fb40818bd69943) (w 0x2d125ebcc670c3a 0x54420a4b458bba 0x1562652c3811947 0xe243b44ca789f2))) (q (q (w 0x46a655c9b91953 0x2ffc4644cad80ee 0x300615d8c0097ff 0x32be1f383e51329) (w 0x32c65dc880b1839 0x2532659cbb91839 0x24343d887ed1962 0xf942f985f512a2)) (q (w 0xc7464a4cb587a6 0x32d665a8023129e 0x253c65bc31d18a9 0x77a65accb51973) (w 0x253c0efc31d032a 0x31b45064cbb8b4e 0x104c1b082850b4e 0xad465d837b062a)))))))) (q (q (q (q (q (q (q (w 0x32d465c85f30bea 0x14e2506c93317fe 0xf941f38c37196e 0x1aa265ac78307a6) (w 0x3ec4d483650416 0x18740a980f9070a 0x1b4c63440fb856a 0x31a648c87b11302)) (q (w 0x1e0c1e98cb5130e 0x202c07d4cb98efe 0x24f460486d90fda 0x32e44a0890b0f62) (w 0xf9c1f283d30d92 0x2ffc50687830efe 0x1b4c3a988b281f7 0x283645387b1116e))) (q (q (w 0x16207dc0fb1159 0xad461b82d50316 0x1f8202cc0650636 0xe1452b4c09989e) (w 0x1fb46044a57856a 0x17cc2fa83e50efa 0x8540bd81e29813 0x36c1b08367059e)) (q (w 0xc6c15a8057014a 0x201c40f8623153a 0x1b3436d89951772 0x24f452b8c090f02) (w 0x30dc5bf890b0f62 0xc6c63f8941127e 0x17cc2fa85a7056a 0x20a41478716814b)))) (q (q (q (w 0xf943be87ed1772 0x1e02167c5f30bea 0x1ec445b82cf188e 0xb541bd8383114e) (w 0xc7c0328c5505a6 0x29445d88b91156 0x169c15a85f50be6 0x1666338058814b)) (q (w 0x1ec460780a11779 0xf9c02c89871232 0xc6c3c183d307ca 0x24f452b8c8e80b3) (w 0x24fc4858c370f62 0xf9c18d80591282 0x1663c183d307ca 0xb4c30d83831771))) (q (q (w 0x1943d888b718aa 0x22e445588a7063e 0xf941e980591176 0x3ec052878307ce) (w 0x3072052c2b517fe 0x3254475880b0a7a 0x2e6c47787b10fda 0x17d41f183e507a6)) (q (w 0x77a07dc31d0be6 0x32dc07d81df98f6 0x1b6c3f68cb081f7 0xe0c48c87b11302) (w 0x2684635837b070a 0x261c47683e30606 0x17cc2fa85a701f6 0xbc401f8a9c81f7))))) (q (q (q (q (w 0xc741f189a11006 0xad407d893f11be 0xd9a07dc5f30bea 0x207c36680db042a) (w 0x6b44ca893d100e 0x2f145a787b10116 0x2dfc4858a5705e2 0x237c61b83e31342)) (q (w 0xc6c63f8941127e 0x17d42d382b501f6 0x5d464040fb8be6 0x194528899505aa) (w 0x31b44018bc5169e 0x228c5e683e31342 0x17cc07d88b91156 0x32d207dc2b50bea))) (q (q (w 0x2e9c45188df00b2 0xd5405280fb158e 0x32bc0ef405997fe 0x17cc2d38c371872) (w 0x1c4a052c933129e 0x29445640fb8efa 0xf9c61b8538814b 0xb3e3c183d307ca)) (q (w 0xb3c4c38c6911d9 0x1e0c1e98ac70bbe 0x2ee431042cf8efe 0xe145a4453982a6) (w 0x203c61b85390e2f 0x1ec449e86d90fce 0x250449f890b063a 0xf9c3bf82b5059e)))) (q (q (q (w 0xb3e3c183d307ca 0x22e64dc84f71895 0x24f436c8a57132a 0x24fc4858c370f62) (w 0xb3c18d8c7f1282 0xf4c1f283e70efe 0x1d4c45142cf8f06 0x1dfc36988b3158e)) (q (w 0x22ec45387b1116e 0x2943c183d3059e 0x188a02ccbff00b2 0x1ec40a9895b1772) (w 0x1f9c4878c39101e 0x77c1f283d3195e 0x257463f8c37196e 0x17cc457895f126a))) (q (q (w 0x2572052c5ef0bea 0xf941f38cb517aa 0xb4a0efc78307a6 0xad429c8bd7070a) (w 0x1b643f3880f07a6 0x1e0c1f283e70efe 0xb3c2e78c34859f 0x24f436c8caf186e)) (q (w 0x24d4485831d0f62 0x1dfc0ef8941127e 0x186a0efc78307a6 0x32bc4dc8bb90b96) (w 0x30dc49e86d914ae 0x24fc49a890b0f62 0x77c18d8c7f1282 0xf4c1f283e70efe)))))) (q (q (q (q (q (w 0x29445ea41df8f06 0x22bc45585610b92 0xf9c1f283d303be 0x2ffc02c80a50f06) (w 0x1f9c43885fa80b3 0x77e3a98962814b 0x1a5a02cc059128d 0x16c10a87cd0ca2)) (q (w 0x2b9c16983650316 0x1ec44a68cb3070a 0x243440f84c5056a 0x1df465787e7101e) (w 0x16e2f985f507ca 0x24542fdc1951505 0x2534438c7b10d62 0x1de43f3880f1966))) (q (q (w 0xd9c1bc838504ca 0x2dfc02d878106c2 0x17cc2fa856b056a 0x344456831d186e) (w 0x25442f585c10b7e 0x1c5a02dcbff178e 0x1ec44864385856a 0x22be07d8717929a)) (q (w 0x40c5806b05a9 0x21c44a686cd042a 0x1de44ca87fb103e 0xd841b3837904ca) (w 0xad45bf88af0f02 0x185c2f985f50ad6 0x30dc2f585c101a2 0x2f1c456831d070a)))) (q (q (q (w 0x1644a8805b17fe 0x16e4d4877880b3 0x24aa0c5c1b31789 0x2532457c9090f62) (w 0x32bc3d889b9189e 0x1df41e985f3121a 0x30dc5ff831f14ae 0x24d6072800e921f)) (q (w 0x85427189a902e6 0x207c4a686cd1296 0x17cc2fa899510e2 0x9942f585bf0b82) (w 0xd841bc837b0ef2 0xad42e080d106ce 0x243c3c08bc70bd6 0x22b402c8bff186e))) (q (q (w 0x14e202cc94f12a2 0xb3c3f38385101e 0x1e0c1e983e507ce 0x20a167c77f0db2) (w 0x1c5a1c2c111009e 0x186a29cc78307a6 0xf9c5dc8caf1172 0x30dc167471787ca)) (q (w 0x1b6438b42cf863a 0x295c61b877f0f06 0x203a38bc539063a 0x14e20a9c1530fce) (w 0x1c5c1678bff00b2 0x1712167c05917fe 0x283445145398272 0xf4c5638bff059e))))) (q (q (q (q (w 0x254402c877f0f06 0x261c6348ba6859f 0x1e0c3bf83d3059e 0x1665ff835500b2) (w 0xb3e2c384571895 0x16664d8059128d 0x1aa238bc31d1159 0x14e42df47e7848a)) (q (w 0x21c629184e68a73 0x26ea45cc37905a5 0xdec6024147828e 0x243e4a6890d07a6) (w 0x2ffc4a887ad0f52 0x27b202cc8ad00b2 0x326c02c495b8636 0x25763a9893880b3))) (q (q (w 0x27b6323884d08d1 0xb3a506c64312ed 0xad40ca82d500aa 0x16445e8989063a) (w 0x2d2602a8586859f 0x250a5bfc37b1891 0x262418e82cf17ca 0xb3e02c88bd12da)) (q (w 0xb3c45e87ad18f1 0xb3e02c8bff1316 0x31d25d3c3871925 0x2e9c4c48c9f0606) (w 0xb3e02c88bd059e 0x17045d3c3850b0d 0x26e40c98b18977b 0x13ec2394bcd9096)))) (q (q (q (w 0x15fc5ebc45117ab 0x193c0d7866697cb 0xb3e16788c897ff 0xc84602c151082d) (w 0x97c13481e49813 0x2b8460a87e0981f 0x18842f18146983b 0x51e29f8aa9182a)) (q (w 0x178c61ac38b0ed5 0x30dc59f87e0986f 0x1b6c3c04c479952 0x31a602b87ce9893) (w 0x245a635c7b312a1 0x2dfe4c0831d16fe 0x2f3c486837b1821 0xc5448c4b7f96fe))) (q (q (w 0xb3c6358b7f063a 0x11842e88572862b 0x2f3e22b80a696ff 0x21aa608c379086d) (w 0x31d62a08c6b804a 0x79c0f1825b0525 0x253c626895098f3 0x257446f4315862a)) (q (w 0x3136544894a92bb 0x150263dc3e51891 0xc544564c7f90ca 0x2a24369896e862b) (w 0x148c2464c8f8efe 0x1b743c04c9388a6 0xf8c3a58971192b 0x2fac4bc874d11d6))))))) (q (q (q (q (q (q (w 0x17ec4744c9f8f72 0x2fac4a54cb197d6 0x32c44d086cd0f72 0x254464f87b90e9a) (w 0x32c612983be993f 0xc541678c9f121d 0x243e18b8a48862b 0x22b264fc2870825)) (q (w 0x17645fd4315862a 0x326c18a4cb38bae 0x5dc11b8214862b 0x160265bc35f196b) (w 0x1ebc3ba49cd939a 0x32ee0b384369973 0x20a65ec2a70e75 0x15842da4cbf809a))) (q (q (w 0x330e15384389983 0x1dfa662c5550c81 0x115c2bf4cc78bee 0x332e2fb8a269993) (w 0x27924dac64b1369 0x99c1794ccd9762 0x4b44ca4ccf85e2 0x28ba669c51519a3)) (q (w 0xe1c1694cd58672 0x33661338a2099af 0x190c38984970cad 0x26e466944978da6) (w 0x1454220848099b7 0x190c3ec88590cae 0x125c3c08cd9025a 0x1994369877f0a2a)))) (q (q (q (w 0x1d1a24bc6430da6 0x1da266cc649056e 0x63c4d64cdd872e 0x337e2778468935b) (w 0x1712670c13302d1 0x338e2c1838510fa 0x339632c874305a1 0xe541c984f518e9)) (q (w 0x219a63ac7690ece 0x2d625e6c541179a 0x339e1b8837504ee 0x986130817b0425) (w 0xdda674c12f0c71 0xdd2675c371048a 0x155c3204ced848e 0x33c6227849299df))) (q (q (w 0x1712679c5570981 0x140c0164cf581ce 0x33de3b883ad075e 0x33ee5778cf98eea) (w 0xb267ec5030ee1 0x130a67fc3bb077a 0xde41724d018d06 0x9c3624d038312)) (q (w 0x1fc1704d058052 0x34260cb8a829a0f 0x10223b6c3930ed9 0x14942e24d0b826e) (w 0x343e2ee876a9a1b 0x3446233845f135d 0x15da439c28d10e5 0x19243e44d138e82))))) (q (q (q (q (w 0x20440cc4d158c8e 0x196268ccc2f1a2f 0x15c416a4d1b832a 0x347e32a85769a3b) (w 0x89c3544d218e8e 0xfa45a787809a47 0x65c1c682d09a4b 0x71c1fb82fc9a4f)) (q (w 0x34ae3d987749a53 0x34b60e4829d0501 0x34be1438b4f0e29 0x1dfa698c3431755) (w 0x34d636c8d338be6 0x34de20b81050825 0x2d2a69cc31f1491 0xf4462b4b4b87ce))) (q (q (w 0x315e1cf836e87a3 0x170269dc3a506dd 0x18242df4d3d81da 0x1f5c41f839a9a7f) (w 0x350e22184cc9a83 0x17943b34d458a26 0x28f63d88a3c9a8f 0x20fe1ce87d7107d)) (q (w 0x16d41e580d106e1 0xbc22dac5ef0f06 0x352e1f58d49811a 0x312c6a6c4f70ecd) (w 0xbc409587829a9f 0x144c2dd4d5187d6 0x1b8c3f64d538efe 0x27ae03289ea9aab)))) (q (q (q (w 0x355e3db86830ec5 0x35663c18a0f0149 0x295618083cd14a9 0xdd2629c38f18a5) (w 0x10141bb4d5b845a 0x9fc2064d5d844e 0x358628a86649abf 0x10526b1c22706ed)) (q (w 0x104a1c7c38f029e 0xe341688d658476 0x35a6202836e9acf 0x35ae2b085d30ae9) (w 0x15ca6b6c5d30ed5 0xeac1724d6f88be 0x11946898a469ae3 0x188c28685429a27))) (q (q (w 0x151628585449ae7 0xafc6bac5650e8d 0x35e612d84129aef 0x35ee0be817505a1) (w 0x1d1a6bcc2671af1 0x4943c14d7d8572 0x14b435341258246 0x1bc43534d7f8b7e)) (q (w 0xf744dd4d8189c2 0x36162a787349b07 0x196a6c3c4990e31 0x27a222cc4590c8e) (w 0x36260ca8a9d0e86 0x10dc219872f0f79 0x36362e985729b17 0x1daa6c7c5f90f05)))))) (q (q (q (q (q (w 0x364e1ca8d918bb2 0x1da26cac1350131 0x151424e4d978726 0x348a6ccc01318a2) (w 0x1a143b14d9b8e02 0x367e2ca8d569b3b 0xbf26d0c0651b11 0xadc16a4da38666)) (q (w 0x6344d74da5831e 0x2faa6d4c1931b4f 0x211c6d34dab8f66 0x19ec25e4da793ce) (w 0x117c4d64dad8aae 0x1e7c3b849ad88ce 0x36c60bd81bc9b5f 0x2aea668c50d19a1))) (q (q (w 0x45421c4db3860e 0x36de121822a9b6b 0x328a6dcc11301e1 0x92c1574dbb864a) (w 0x36fe27d84e49b7b 0x20a6e0c591018d 0x140c2394dc38b22 0x371e14589ba9b8b)) (q (w 0x37264a4818b11f1 0x20a6e5c6cb119d 0x177c30e4dcd8232 0xc041774dcf829e) (w 0xacc5684dd18566 0x343668685c09ba7 0x375603c808101e5 0x375e2ab87bb0c81)))) (q (q (q (w 0x187429981051375 0x18da299cc150c36 0x1dd26ecc5570b12 0x28526edc9a9077a) (w 0x37763ba8771075e 0x309a6efc2c10e8d 0xd0400d4c278ace 0x9746244de1867e)) (q (w 0x9444de86c09893 0x94c01649bd8d3e 0xe9c1d4802c9bc7 0x378a6f3c2df1bcb) (w 0x378e17182df0232 0x2f526f4c2290d59 0xeac1b74bd59326 0x37b615487369bd7))) (q (q (w 0x6ea6f7c38111b1 0x130a6f8c033103a 0x160a6f9c4c119e2 0x13404f4df580fe) (w 0x80a6fbc0cf019a 0x3bc2e24df983b2 0x37f62e987669bf7 0xb62635cc6b0a85)) (q (w 0x1d9a5aec39916ba 0x3bc1ba4dff8bae 0x380e3cf87749c03 0x16fa702c4c50b7d) (w 0x1b345654e0789c6 0x143428c87129c13 0x4c1908a349c17 0x28d637487808643))))) (q (q (q (q (w 0x8f438a4e0d87b6 0xfa43c04e0f8ed2 0xf2c5674e118db6 0x371e1438dc6959f) (w 0x11862f284610ae5 0xe54709c5e70ed5 0x385e00480f09c2b 0x38662ec85d71371)) (q (w 0xb4a70dcb4905a5 0x41c20a4e1d8566 0x388635887709c3f 0x68a711c5ef146d) (w 0x62416f4e258302 0x389e3b4865906f2 0xf743c14e298c8a 0xa42716c5f51c57))) (q (q (w 0x113c23b4e2f847a 0x2d1e5a385729c63 0x195a719c00b0105 0xce46834e358c86) (w 0x38e61da87789c6f 0x1ba43c082671639 0x19240ba86589c77 0x240c08b049c7b)) (q (w 0x390642984809c7f 0xad470d4e439022 0x391e3d08a289c8b 0x105420c825d0521) (w 0x164403f8b6a8523 0xf3453f4419867a 0x39262c8858294ff 0x1de2725c2290d51)))) (q (q (q (w 0x60c0d14e4d8756 0x39463db8c029c9f 0xb8a729c3d91ba1 0x395e03f8e55867a) (w 0xb4a72cc5f3144d 0x3c272dc065060a 0x240414e5d8016 0x297e0a48a5e9cbf)) (q (w 0xb8255dc3011575 0x2f12730c37900aa 0xaec4124e6387c6 0x399e03980529ccb) (w 0x36da6cac0511b29 0x9d463e4db78306 0x39a63a4895298fb 0x34a266fc44319bd))) (q (q (w 0x192c5404d298666 0x2e862968ba09503 0xc5202cc77b00b1 0x1dec18a4e6b858e) (w 0x1c1c01c8708862b 0x1c26088802c8e0f 0x162736c6931721 0x1dec7354059858e)) (q (w 0xc560ed83149cd7 0x81a737c27d0075 0x641044e718032 0x39d61fd803a9ce7) (w 0x12fc26084ff08ed 0x4641e44e778926 0x39ee1e185be9cf3 0x39f628d84f90ab9))))))))) (q (q (q (q (q (q (q (q (w 0x39fe2b1818f1361 0x2d1449b85d312a9 0x23446e588cc92ab 0xc2c1e68ca4968b) (w 0x372e02880f0994b 0x23f2740c1951149 0x29ca741c8a51566 0xaec45f4e858602)) (q (w 0x165431b4e879182 0x144c43c4e898aae 0x1e0c3bf85b304d6 0xb44de800e8a27) (w 0x138c26d80e701de 0x1f843fa8212937b 0x3a36127836e9d17 0x275a747c5291439))) (q (q (w 0x7141024e91898a 0x5945b0873a9d27 0x9041554e958c5a 0x3a6624b88d09d2f) (w 0x3a74dc15f0075 0x146c6534e9d8122 0x3a7e1a48b6a994f 0x39d2750c1fb0035)) (q (w 0x1a1c39f4ea387fa 0x3a9e03b80529d4b 0x104a2d0c0190b41 0x662754c3930516) (w 0x2fba755c1b3036e 0x4dc2e04ead8576 0x39c63438e709d5f 0xdd2758c6dd119d)))) (q (q (q (w 0x17e42f44eb381ce 0x26e443789950bea 0x29d4086823f0fae 0x1da43b386e50cb2) (w 0x4fc757486f8c8a 0x3ade08a81689d6b 0x17026e5c1351b95 0x136c0168eb981c2)) (q (w 0x3426f822c9d77 0xd143db8d9c9d7b 0x3afe3d68bea9b3b 0x8aa6edcddb0ee1) (w 0x1e543534ec184ee 0x1a9c13c822a9d87 0x16242394ec58d5a 0x2da2763c5830b0e))) (q (q (w 0x135c2df4b69827e 0x26a43544ec9805a 0x1fee3fd880c9d97 0x3b3603d833905c1) (w 0x3b3e129825105cd 0x3b464c283d9122d 0x3b4e30386090075 0x1aaa76ac24f034d)) (q (w 0x122433b4ed78d62 0x279a76cc67b0dee 0x15944cc4edb832e 0x1bcc01d4edd8ac6) (w 0x3b8610e836e9dbf 0x21e26b2c23f1ac9 0x2432771c781141e 0x3b9e4568ee58646))))) (q (q (q (q (w 0xb92774c7af1bb9 0x3772775c2df156e 0x131c4dd4eed8f3a 0x3bc61d6802c9ddf) (w 0xe840164ef3875e 0x4dc0794ef58746 0x1cb431d4ef786ea 0x896112803a9df3)) (q (w 0x1d9a77dc01b0975 0x283c2fc89951c32 0x386663d8ca90f06 0x32ce6548cb30ecd) (w 0x32cc77ec6d9198d 0x1aec67f4cb39c32 0x3bfe3ba87711c33 0x2522780c19d05bd))) (q (q (w 0x3c164a68f038da6 0xb0c1c58389135d 0xd8e1b383630582 0x33863208ce10c6d) (w 0x3c1e44b83251229 0x3c26192831311b5 0x3c24445830d110d 0x3c2e1d68b5e9e13)) (q (w 0x39c786c4db0059 0x301a787c5c10b7e 0xecc4f24c078ac2 0x1cbc393825493cb) (w 0xac435f82549e23 0xb407984e11e22 0xb82789c039006e 0x1b946aa4f1580f6)))) (q (q (q (w 0x3c5e123836e9aab 0x3aea78cc29f0e71 0x68c1734ebb8c02 0x3c762c685829e37) (w 0xab228ec51d0919 0x4c0544f1f8492 0x9c0d140a9864e 0x127a582cb05010a)) (q (w 0x133a24ec49d0a8a 0x45c0b4443f887e 0x3c862718ec48a8b 0x3c8e37a87a50f31) (w 0x1f924fac37913e9 0x9341554f25902a 0x32e2793c73d0e6a 0x1cea794c7711c32))) (q (q (w 0xedc3bb4f2b84e2 0x3cbe1f783709e5b 0x25b2798c8570fc9 0x138c3534f3382a2) (w 0x3cde14e81fe9e6b 0x15fa79cc6270afd 0x1f2279dc5870162 0x20bc1484f3d831e)) (q (w 0x3d06076803a9e7f 0x12f27a1c79d1dfd 0x34c5fa4f458786 0x3d1e0d082e697eb) (w 0x3a4a51fc557147d 0x279478a4e93833a 0x13e422a4f15805a 0x25127a4c46b097a)))))) (q (q (q (q (q (w 0x2d845ea4f4b8ac2 0x2bac2e24f4d9746 0x39fc2b94f4f9a1a 0x39fe4f48c6d0af6) (w 0x3d46154867d040d 0x33127a9c3f70875 0x1b843334cc58f76 0xf844ca4f558362)) (q (w 0x2c744bb43df87be 0x27a0e7c1ab039e 0x1032028c13500a2 0x379475943e184f6) (w 0x1aa43598b611d67 0x3d6626d8ba29eaf 0x4641ba4f5b805a 0x13d464e4f5d81ce))) (q (q (w 0x3d861d7802c9ebf 0x25f27b1c0a7119d 0x17744884f65814e 0x3d9e4cf87671216) (w 0x66c12a81f1030d 0xdb4073802d1ed3 0x1a2c73d8d0d08e2 0x3dae303874f0d1a)) (q (w 0x3dae7b583691a19 0x1de27b6c2b31385 0x1d247b54f6f9de6 0x3dc6053894a9ed7) (w 0x196a7b9c7831725 0xcf40424f758c8a 0x196a7bbc2df05ca 0x3dee0c48f7995e2)))) (q (q (q (w 0x1f127beca8312f9 0x3dfe3bc8771074a 0x3dca7c0c1890cbd 0x3e162f58f838796) (w 0x16fa647cc8f1725 0x3dac22b8de91f0a 0x19bc7c081869f0f 0x19bc7b4868c8cdf)) (q (w 0x134c073802d08ae 0x34341b683691f0e 0x37a4383852e8cdf 0x17ac1e58bec8e0f) (w 0x13fc252867f0e0e 0x3423b83c308ea 0x61a383c66f1ed6 0x37dc0414bed83ae))) (q (q (w 0x107c21283ef1706 0xe401b82550562 0x25dc55988d68563 0x125c4a4441f917a) (w 0x107e4a6841f1ed3 0x25d445d8a9f11a9 0xac40cf841e953f 0x12c425a86890b06)) (q (w 0x16fc2698473005a 0xdb47b5800d0012 0x1d2c686836901ce 0x2532158c66f0e0e) (w 0xcfc780441f991e 0x14946f4841e8e0f 0x3dac22b82b10bd6 0x1cea158c66f0e96))))) (q (q (q (q (w 0x1d5220fc2ab0f82 0x1de420f866f87de 0x17f4303852d0072 0x1a1c2e285bf06d2) (w 0x11d401584ff0cf6 0xac400684770786 0x323c3418474991f 0x379a647c2b1001a)) (q (w 0x2adc6fb8385033e 0xb41fa816d0b06 0x1e8c31b44038806 0x12d43438403156f) (w 0x134c28d84730962 0xdc0068607134a 0x225a201cd0d01ce 0x301648a8965180a))) (q (q (w 0x30147b5cc951291 0x301603f8de705fe 0x39b448a899f119d 0x25f464a89749f0f) (w 0x9245c98c051f0e 0x19bc3e0873b0506 0x115c3bc83cb0b06 0x3dec789466f805a)) (q (w 0x1a1c33786370f76 0x146c23984b10cf6 0x16fc26984e10a4e 0xdb4006800908ae) (w 0xda43bc840301ce 0x19be1588c8f1a1a 0x115c15884031f09 0x323c33785251bd2)))) (q (q (q (w 0x233c0ca88b48807 0x19be578865b1cda 0x17ac3c18e6d12fd 0x13ec6f489a50b7e) (w 0x100c341867908e6 0xac400683cb08ae 0x100e07885c48563 0x2400684770052)) (q (w 0x301615880370786 0x2794647c32b05bd 0x3e161db87789e27 0x24e27c3c64b1555) (w 0x199a7c4c93b0c96 0x1d440eb4f8b8c96 0x12c42c14f8d830e 0x3e460ce81869f1f))) (q (q (w 0x11cc01480f11a19 0xdc158800d0012 0x3e5616789049f27 0xb27cbc11101e1) (w 0x3c4e7898081033e 0x241c47e84971201 0x22927cdc2cf1f33 0x3e7e02c8f9d9a36)) (q (w 0x246868f970b05 0x30147c984b1006e 0x2420142b18562 0x4fc09b85c28807) (w 0x1cea201c403180b 0x293c4b64f938f76 0x3e8e4c58fa19286 0x11dc1e180290805))))))) (q (q (q (q (q (q (w 0x9dc3544403801a 0x3c143c04fa584fe 0x1e0c7ba897e9f4f 0x17ac0c381891f53) (w 0x17ac7b94fab8446 0x28742028faa9f5b 0x37a42df813f0076 0xac41e584570786)) (q (w 0x101c01d44038806 0x88c0c34fab880a 0x3ea27d8c27b1f5f 0x3d3a7d4c1890796) (w 0x24239802901e2 0x3d3a7d9c035001a 0x3ecc25885831f2e 0x3e9401a84030012))) (q (q (w 0x100e1588eb50076 0x16fc2f584571f51 0xec7d8840515d6 0x100e20182b11d6a) (w 0x100a7d4c19f04a9 0xac475a803b1f4a 0xa401583c48563 0x12b427f84788807)) (q (w 0x260624b89809f67 0x3e5a7dacaff12ed 0x115c7c14fb7809e 0x3e0e2df87970bd6) (w 0x10743204fb98786 0x3ef605388fe9f77 0x13ec2288f8f08e5 0x3d3c09b8fb70b7e)))) (q (q (q (w 0xb827e0cfb91f7f 0x11cc2018fc3867a 0x3f063cb8fc09f8b 0x3f1e4be86dd12e9) (w 0x23fc45285fb1181 0x113c2464fc9859e 0x1894313873a9f97 0x3d3c7db85829f9b)) (q (w 0x115c7d68fbe9f9f 0x3ee67e08fb90796 0x2302758ceb11199 0x11440074e819d02) (w 0x3d3c0778f831f7f 0x2a8a7c1cfb90562 0x1d40294aa3856a 0x3f064f282e49f73))) (q (q (w 0x3f464708dc91159 0x3f4e47e86d31201 0x22ea22dc45b11ad 0x25f44778975181a) (w 0xcac66682de9fab 0xec2928dfa999b 0x271c7df85be9faf 0x3f6e13f86a69fb3)) (q (w 0x3f6c01d8ba10b7d 0x25ca7edc3c3180a 0xb4a4c0c9891302 0x262648388d7056a) (w 0x3e0a7ddc7b91f75 0x3edc7c74fdd9f4a 0x3f7e2df85c117ae 0x3a5eacbd50d4d))))) (q (q (q (q (w 0x3e3c5ea4fe188da 0xec686852d1f6e 0x3e0c7ed8eb51fbe 0xea5eacfdd0562) (w 0x264c0074fdb96ee 0x14b401d4fe384fe 0x37ec2df8fe30d4e 0x3e0c15883c3180a)) (q (w 0x271c0074c0597aa 0x3e0c1588e071fc7 0xdb43564fe597aa 0xac47f08bd70b8a) (w 0x3f947ee8fd71f06 0xac66028eb517aa 0x2bc25eacde505c9 0xe42074c058e9e))) (q (q (w 0x3f763db8cbc9f07 0x3caa7f0c9e505c1 0x62c45d4f2b84fe 0x3f9648288ef12ea) (w 0x4dc7f3c053001d 0xe1c1c088c29fd3 0x3fa609d8fe89fd7 0xb8a7f6c2cf11f1)) (q (w 0xcb41714fef865e 0x3e0e01b8f829fe3 0xb9416f832f0109 0x250c73588c69fe7) (w 0x280c4864ff591ee 0x3fde18889c29407 0x1aa435684e10e19 0x1aa27fccfa50442)))) (q (q (q (w 0x2db27fdc2210dde 0x23a25b6c6070e06 0x3ff64b788b51eda 0x356a7ffc68708e5) (w 0x9c412a4d5b87fe 0x17f4297500184ee 0x401619d82e0a007 0x401e4b886dd12f1)) (q (w 0x401c36986cd12dd 0x40267f58768a00f 0x40364a8900b91f2 0x1bf414f878d0e75) (w 0x269469f85bf0076 0x2f5c239868f09fe 0x343c4b24d3f8e9e 0x343e7368b031276))) (q (q (w 0x16fc7ef803715d5 0xc441e68fe4a01f 0x261c45d88ef1236 0x403c73d4fe5920a) (w 0x3f9422b8d0ea01f 0x1d3c80786091f9e 0x2ade2ff8ab69a1f 0x1bf47e7c2a10e75)) (q (w 0x343c3d2900f1da6 0x12b455b87510d0e 0x343e5428d3f0962 0x404647f83d31229) (w 0x404e48283d31235 0x23a280acbd70b7d 0x12b431b5017814e 0xf8c7de50198962)))))) (q (q (q (q (q (w 0xf8c477501ba02e 0x406c7b9501d920a 0x39b4808501b9726 0x406c3a9868ea03f) (w 0x408433e8b90a043 0x3f22810c5eb08ae 0x74c20f82fd0656 0x2430880390a5a)) (q (w 0xac5ca8dcb0272 0x11dc1e185c50052 0x408e22b8b9283a7 0x1dfc758832b203d) (w 0x2e547a750259ee6 0xbf40c082e30102 0x3f24440800f1716 0x2bc47cf90249717))) (q (q (w 0x2e2c6fa8fc89f3f 0x115c0e990231f3e 0x19ec343901b0bd6 0x115c81084b1095a) (w 0x403c2f58d0f0562 0x1b243bf895283a7 0xa7c0e3822f0502 0x17145ca803b0012)) (q (w 0x18042f587530d1e 0x406a5c5c5fd15d6 0xa40158b8b0bd6 0x74c158845708e6) (w 0x3dca5c5cd0f201e 0xa8451d4f73a03e 0x17ac01d8f730f76 0x115c30085fd1726)))) (q (q (q (w 0x74c5c584ad0cf6 0xbf20e9cd0f201e 0x1a3c1968ff103de 0xaec5db4a3b8ea6) (w 0x2e3c48388f1123a 0xde4584804f1476 0x29140688b951b96 0x11cc2e280290ef2)) (q (w 0x17ac68782b117ae 0x2fea51dc1d3201e 0x258c48981931b9e 0x3dd449c88b311fa) (w 0x1dfc52290110dba 0x4e430885070f06 0x11dc1e184eb0b8a 0x3eda5c5c5eb08ae))) (q (q (w 0x3d3c2c18bb78272 0x3dcc5c589529ee7 0x12c433d8d0f0d0e 0x28ee0e9900f1476) (w 0x28ea5c5c3e311bd 0x3a1a0e9c1d314e2 0x3edc1724a3b95ea 0x343e62c800e95eb)) (q (w 0x3a1e2e08709009e 0x1e3439d826d1d2d 0x136c1e185831d0e 0x74c37786a70d52) (w 0x34fc34384ad0962 0x3a044f888fc9d2f 0x3e7e150803a9ee7 0x1e943cc873b0c12))))) (q (q (q (q (w 0x269c69f84ad1d2e 0x34fe0e986ef0562 0x2e5474bc0091d89 0xac2df8fc98b8a) (w 0x403e23b83c30052 0x2f5c34786ed0d4d 0x16fc5db85c4a037 0x343e687802ca03f)) (q (w 0x3a810c08100f2 0xea812c02d00ee 0x1aa411290250436 0x407c27084711dbe) (w 0x406c258900f0b06 0xb3c7b94edf83a6 0x408630090211ee7 0x73a813c4571d0e))) (q (q (w 0x2c7447e41cf9596 0x61c0d5890d039e 0x3c7f681cf833e 0x170480c8709009e) (w 0x73c016502988e2 0x1dfc48341cf8102 0x73c007502b859e 0x17ac300902b00f2)) (q (w 0x1b24352871f2052 0x160c80f8edf204e 0x19ec258900f08e2 0x1d5469f81d32036) (w 0x34fc0e9901b0cf6 0x3840758d0e839f 0x13ec7e49014a037 0x3ffc34380290056)))) (q (q (q (w 0x73e0e981cf204f 0x1aa2029c13d00a5 0x409c76f5029844a 0x40842c14edf83a6) (w 0x34fc22b901b0b82 0x12c426d8fff0786 0x3b7c29c8bd70cf6 0x3ea4007502183a6)) (q (w 0x20403c89e5005a 0x409e0af8dd69f53 0x409c7b98fa90b05 0x19ec81087230d4a) (w 0xf0c5eb8fff0962 0x115c76f853909b6 0x73e0e78d3f03a6 0x74e47983d911b1))) (q (q (w 0x1c8e30085fd0075 0x3dc269fc52715d5 0x401c3bf4edf88ae 0xb840fc82e49ee7) (w 0x3ffe64d88ca9f53 0x40864898497122d 0xb7a815c49711d5 0x894762502d8342)) (q (w 0xf0c01586ad0a72 0x197a817cb7108ee 0x343a818c2cf1d02 0x160c03c80810cd6) (w 0x11c422b874f2062 0x1a4434684b1205e 0xea335cedf039e 0x1a9c2e287010272)))))))) (q (q (q (q (q (q (q (w 0x1a045b88bd7202a 0x1da458e89749a1f 0x6ac0f8825506f2 0x1a94007819b030e) (w 0x3a1c384804f0d92 0x12c473d84710b06 0x19ac68781cf0d16 0x7c676f85c10b7e)) (q (w 0x39ee47e8c9b1199 0x1c14818c21b0d51 0x40d601a870ca067 0x13842c18fdf1d0e) (w 0xd0c0b650378b7e 0x61a6e0cdc10196 0xac7e450398336 0x3f2623b83c30052))) (q (q (w 0x1c1481dd029001d 0xea81ec0770076 0x40f4016903fa066 0x18247e484710b06) (w 0x12942568b6d03e2 0x19ac687868b0962 0x195a252c1cf1dbe 0x1b243bf8a0d941a)) (q (w 0x23f456388e6a07b 0x23ac5638900a083 0x1842821d0410da6 0x7c42528b8d16e6) (w 0x73c76f866b1a1e 0x41164cf88c096e7 0x411e50690211846 0x160c04087551b46)))) (q (q (q (w 0x1aa40168c7d12a2 0x11c42f5845718b2 0xd411586a8a093 0x160c03c9046a097) (w 0x1aa412282410872 0x412c4a887bd0bd6 0x4cc3869049001e 0x2dcc01b8035027a)) (q (w 0x12c40f884a51f92 0x115c3358d0f0d16 0x4ce76f81cf0562 0xf0c31c812f1fbd) (w 0x16fc2e084b1095a 0xf0a0f8c5ff202a 0x160a252c5bf1fbe 0x40a4354821b204a))) (q (q (w 0x11c4335c03b0e02 0x40bc68786910962 0x4cc25285fd039e 0x9e435646919dbe) (w 0x86c8124b738d4e 0x2dcc26d90290d52 0xf0c01d8583207a 0x12c401d845716e6)) (q (w 0x17ac2fe86910d16 0x3b7c09981f1094a 0x12b467444a5839e 0x180480a85c10962) (w 0x258a099c133094a 0x2e647de44a58bba 0x1e343b846919726 0x3ef61a9887e9a1f))))) (q (q (q (q (w 0x40bc7ef874f0c21 0x3a5b8cedf16e2 0x1e343e24fc9809a 0x11c43b88fdf1f0a) (w 0x73c5b8868b201e 0x254a5b8cedf0266 0x3c2589c8f91626 0xa401585c51d2e)) (q (w 0x3a5e76f84770786 0x407c26d85fd0cd5 0x3f7c3b886270b06 0x4cc74b8edf16e2) (w 0xbfc3bf89888cd7 0x3b2c3648e6f03fe 0x93c122866b0d1a 0xb467f84b50496))) (q (q (w 0x407c08c84db17ae 0x17ac2fe858300aa 0x1dc47ef83790c4e 0x2dc40f88e970ef2) (w 0x7c609981cf1dbe 0x136c304878b1d0d 0x160c3b8803715d6 0x14e41e18bd70962)) (q (w 0x170225ac13303e2 0x12d43e2860119d2 0xedc25884ad0ee2 0x2bac26d8bd70ef2) (w 0x73c0f880370a72 0x42c2b941338266 0x3c940cc41cf8aee 0x34fc303879883e3)))) (q (q (q (w 0xd0c59344b595d6 0x16fa335c4350872 0x177449949899586 0x1d47e04ac3928e) (w 0x33a608c8db496e3 0x238448683cd1fa1 0xd340624db591f2 0x1fbe08987ee869b)) (q (w 0x23ca743c6ef0f31 0x40cc0164e978722 0x2afa792c03b01ca 0x8527c2c8f91586) (w 0xd961b2836104c6 0x23941e682bb06b9 0x26621aec8fb1222 0x403e01f847f08fa))) (q (q (w 0x40be27085fd0b7d 0xf1a81ecb8d0b7d 0xcb416f43c78496 0x317e62f8916a08f) (w 0x952824c3d311f1 0x35fa825c21b0532 0x1f42c14d7f89c2 0x413e56388bea09b)) (q (w 0x1c7c828c7210c79 0x18042e0901b025e 0x243456588f8a0a7 0x415e3168438a0ab) (w 0x1dfa82cca891201 0x4d42e15043a086 0xf4c4894135827a 0x177447b505b91fa)))))) (q (q (q (q (q (w 0x241a82ec90511f6 0x416447f4c7798ee 0xcdc16f4b999732 0xb9282fc9e520b3) (w 0x416a214c2e30852 0x41863c190110dba 0x1dfc4a586dd1291 0x41962c68df4a0c7)) (q (w 0x419e47a83d31211 0x230a834c7310875 0x317c3bf506b9596 0x3a5c4604c5f9846) (w 0xd040424e979fd6 0x25d2836c2e505be 0x2b0c4a844a5894a 0x3a0e74188c0a0df))) (q (q (w 0xb92838c7490265 0x21744785073a03e 0x241c4bb88bd123a 0x2dcc6bf8ac0a0eb) (w 0x41de01b8fb69583 0x41e680f8f4f15d6 0x23444668c33117d 0x1ab47bc507b9cd6)) (q (w 0x41cc0c481a30306 0x3f52839c02b0806 0x3f561bc8ac10ed2 0x28347ea901f05c1) (w 0xf0c839874d0676 0x1a0c23b907108ae 0x4cc23a867f0d12 0x283483d8e8288ef)))) (q (q (q (w 0x41c422b8e838e9a 0x11d433f86890d06 0x338223ac4770266 0x2046fa84ad0eb2) (w 0x4cc23a858b0b06 0x10d412482de88ef 0x11dc19d89e50f72 0x160c1588081005a)) (q (w 0x11d423881330b16 0x41c422b86891d06 0x2f5c80f44778266 0x162c2c184771d07) (w 0x3a0a23bc13308ea 0x162c2c184770d06 0x3a0a23bc13308ea 0x162c2c184770cfe))) (q (q (w 0x316223bc13308ea 0x41c481b800f171a 0x204016807908ee 0x11d423884b10b06) (w 0x12c423a858320f2 0x1a2483884771f36 0x407c2c144778266 0x2532741c75f0cff)) (q (w 0x2f5c7414f699ed2 0x4cc23a84771d07 0x183e01c860e88ef 0x11d423b86831d05) (w 0x11d6099874b0266 0x4cc23a87590ee1 0x1a9c5b9870c8267 0x11de3778f5a88eb))))) (q (q (q (q (w 0x2a5a741cfaf0075 0x303446f4f9b8d96 0x3ebe49c88ab1276 0x22b44a58c0d11c1) (w 0x38ec4dd4fd59292 0x41c62ee893aa06f 0x41ce17280bf05bd 0x38da83dcb2112a1)) (q (w 0x8a41bb507d873e 0xb41d08ee0a0ff 0x244c1ec88e69dc3 0x2dd63dd8b74a103) (w 0xa02768ced111d5 0xacc41241ef83de 0x42162fd88a2a107 0xea843c21d030d))) (q (q (w 0x1c4a844ce83039a 0x3a845c53f0d9a 0xeb43bc508d9bf6 0x23a41ec8914a11f) (w 0x13ec073802ca123 0x34e2849c5bf0b82 0x2bc456250958566 0x1bf43d28fcea12f)) (q (w 0x22cc36e88b4a133 0x42760e08280a137 0x3c5df8ba90075 0xac41b789c7049e) (w 0x170407685bf09c2 0x3b7c0998f0f0442 0x3bc6ae8fd6a13f 0xdac35650a18c12)))) (q (q (q (w 0x3f5a852c5c52147 0xb408c800f00a6 0x41fc1bb8221044e 0xdc2029d0a50b7a) (w 0x4cc158908d0b7a 0x4cc1588b29213e 0x13ec029508d9dbe 0xac484f908d214a)) (q (w 0xea029cedf0266 0x4ce29c8d7f16e6 0xac648a8a3711d1 0x14b439d4d7f8dba) (w 0x8641b7508d8a3e 0x4296120836ea13f 0x229a853c26d06dd 0x263c854c30d0622))) (q (q (w 0x11440998ede931f 0x2a24768405380a6 0x3bc2768c7830562 0x22aa778c77908de) (w 0x1dfa855c8c7032a 0xc4446f5061a0c2 0x3c44398863ca15b 0x3be431c50af84aa)) (q (w 0x2bd66dc8af49df3 0xdba6bfcd7f0efd 0x1fbc5ca50b19dea 0x42d61508438a167) (w 0x3d8c0538c4b1169 0x41c68388964a16f 0x42e647285dd11bd 0x3be285dcc9b1191))))))) (q (q (q (q (q (q (w 0x1d9c4a850bd8b16 0x10e46988434a17f 0x430677a83729a63 0xa02861c1c12071) (w 0x153c80150c58496 0x431e525890ca007 0x432645581b311bd 0x23e2865cde520d9)) (q (w 0x3e1c4704a039406 0x3e1e45689491296 0xd32661ccc30059 0x2e6c63b434d803e) (w 0x1d7c3ac863a9737 0x433637e87988ebf 0x1d443cc86c91f0d 0xec07685c69f0f))) (q (q (w 0x434612783c8a19f 0x23bc46a83231ed9 0x25d445d89871236 0x434e65e802c9edb) (w 0xdc41ba82770459 0x435e26e803aa1ab 0x169286cc4dd001d 0x436e2bf858700fe)) (q (w 0x1dfc86ec6dd1295 0x42d61f890b4a1bf 0x348a870cfa51671 0xce478a4d238de6) (w 0x18f425b863a9e2b 0x161c6e1857ea1c7 0x39c26b802c9b87 0x1a5a872c5c10b7e)))) (q (q (q (w 0x3ff44674e059c0a 0xddc1408f409ffb 0x252464a894aa1cf 0x43ae37d873aa1d3) (w 0xa024d2d0d91349 0x271a86cc6fd0542 0x17744924fd79fae 0x39c1e450ed923e)) (q (w 0x43c6876892ea1df 0x10d421c816106a1 0x3c5e1d08f16a1e7 0xdd287ad0070f01) (w 0x3bd487bc5c50d46 0x43ee77a8f2ea1f3 0x43f618e83271109 0xd7c3c0820b15b5))) (q (q (w 0x43fe07285c095b7 0xb2880c0810b0d 0x24c0075103a1fe 0x26462c88990a20b) (w 0x441e2f385e50fc1 0x23aa884c6010b81 0x2302885c9011342 0x302c389506ba0d6)) (q (w 0x242a886c97912ca 0x161a887c8f71596 0xc94441511180f2 0x135c00751138646) (w 0x445e2aa802ca22b 0x17ac748ce910b7d 0x446e36e877f2233 0x4476466899f1225))))) (q (q (q (q (w 0x22ec88fcd1b11a9 0x22cc2fd88cca243 0xfbc1b7511ba236 0x449602e80a4a247) (w 0x214288dd11b1295 0x212c2345127804a 0x19943c08cd30882 0x133434b51298efe)) (q (w 0xe12162c2c50006 0x44ae2bf85870b22 0x44b6097810f02d1 0x44be4678d1b1169) (w 0x28fe3dd8167147d 0x1a72162c8210589 0xb0c1ad8c1b0892 0x145422584808893))) (q (q (w 0x8c10989dc8897 0x11243a342c5858a 0x211442b83ed0896 0x6cc0d880330fe2) (w 0x1d1a224c12d0a2a 0x215c565844b058a 0x334c3f88449103e 0x6bc0d981b10dba)) (q (w 0x2a0464a812d0a2a 0x2bc424a85a714f6 0x336a162cac9058e 0x325411f84f7021a) (w 0x1d9c3b48a811c76 0x22ec224ca831cda 0x112c0be87468d3b 0x1fc440e88570376)))) (q (q (q (w 0x14541ed812d0066 0x2c745408c9514b2 0x1a7452288a70dba 0x125436e82c50efe) (w 0xb1688d8af10d1e 0x393234ec5111a85 0x416c50380e7142a 0x3ca260dca450796)) (q (w 0xb144a44cdb8f5e 0xbd40959124858b 0x6bc24086688257 0xaf409542f5800a) (w 0x172095c9c30366 0xb144a5405d8bea 0x360e70a8d82858b 0x187a794c2431c9d))) (q (q (w 0x26e42a185e3029e 0x446e2c4857e8c3f 0x26542a181250c41 0x449601289b910d6) (w 0x384a898c85705e9 0x136c2824e138732 0x44d63d78e20a267 0x44de3218d1b118d)) (q (w 0x4b433285150149 0x44e63218e3b0efa 0xbd46178d7d0fa1 0x1f843f2845f10aa) (w 0x654709865b1372 0x35f63218a65108e 0x44e450784951192 0x254489b85a70c2a)))))) (q (q (q (q (q (w 0x35366a68e34a26f 0x387e1ca8e1f0ed5 0x3a89dc6b32265 0x88462c913d9366) (w 0x19a40ee8658a27f 0x1d1c3f980030902 0xe0442a82f5185e 0x105c20a89b90fc2)) (q (w 0x211c32184951c2a 0xb40b290e285eb 0x1fcc35a8cbc8fe7 0x24323f9c5570f76) (w 0x211c2d3812b05ea 0x1fcc77285eb0fe6 0x283c36480a5024a 0x17ac2d391390f02))) (q (q (w 0x24cc6a68e3b0c2a 0xb92095c5572276 0xdc411081a30e12 0x404c6f2836f1652) (w 0x1ba458e42f58796 0x4ac4a841b18362 0xb145629137058e 0x1daa095c68f0c86)) (q (w 0x26e4772c5e3072a 0x44de2f985f5132a 0x17d402e91310fe1 0x251c0d886430be6) (w 0x44c6423805d892a 0x150c3b581050c45 0x1fb44dc88650bc6 0x4162f985f5132a)))) (q (q (q (w 0x6c424a9131126e 0x1c444a888471a9a 0x4ae456812b0d1e 0x44c635980532275) (w 0x1bcc01d815f0c79 0x1eec3f986f12273 0x7828a0c5572262 0x31cc3c0825d04ce)) (q (w 0x4ae095894884bb 0x1728a1ca451221 0x105a02ec847226a 0x1994334877d03ba) (w 0x279c0a784690882 0x265442589b91c6a 0x17d40d886430be6 0x188c2798e348cd3))) (q (q (w 0x33fc3bc514582a2 0x13ac55988c7228f 0x452e7858f0ea293 0x45361e583d311ee) (w 0x125442391490cd1 0x242a334c9370d62 0x1743349149948a 0x2914486405da26a)) (q (w 0x22b402e86698646 0x30bc5f089b880bb 0x186400b87db0fba 0x105c604818d03ca) (w 0xa1463982691a6e 0x7962fa8ee30f02 0x9a61e5914b20b5 0x36048708f4106e9))))) (q (q (q (q (w 0x1ac47878221075a 0x3b8c0c98c72850b 0x10441348acb03ca 0x7962fa85eb0d26) (w 0x794134ca451225 0x258c334828511fa 0x44d402e88b31272 0x125438885eb0256)) (q (w 0x360a02ec2c50d1e 0xbd488f412b9a9a 0x190c51387830256 0x44c40f2c4110362) (w 0x44f2142c8470aae 0x3164675822101de 0x26e407c8b61005a 0x1b241e583dd132a))) (q (q (w 0x211c3bf8a270f06 0xa144a088f71a9a 0x308c0d885572262 0xdbc0738b62850b) (w 0x37945b1c3710cd3 0x1b243f9890c9813 0xa142ab91310efe 0xa16162868f00ba)) (q (w 0x24cc0f2c84703c9 0x35f44f288c898e7 0xa8474a843912a2 0xf2c486803b0f76) (w 0x1dfc51387830d92 0x279433489a29a6f 0x434e5b090d28cd3 0x39c1f590fb11bd)))) (q (q (q (w 0x2fec4dc88f7132a 0x211c3dd90d301f2 0x1b244a0890b1a9a 0x1dfc51387831a6e) (w 0xa1430085fd18e6 0x44c402e84950362 0xa16162868f0aae 0x107c39d826d0d55)) (q (w 0xac35984db0aa6 0x1f043bf81e50d92 0x219430f41e58822 0x1e0c1ee89950fda) (w 0x24dc6cb8d4d144e 0x1c440d881e51282 0x174162868f092a 0x293c48841e5850a))) (q (q (w 0x30d2639c91b083f 0x23ec5fd8c358bce 0x35f452788cb0cd2 0x1e0c1e58d4d108e) (w 0x1dfc37382c512a2 0x17414281e518e6 0x3d620f2c68f092a 0xb140f28c738052)) (q (w 0x79602e877f0d92 0x1e0a69bcc3717f5 0x44926beca2717f6 0x2b8442381b1144e) (w 0x250449b8f599a9a 0x1a3c24a871103ca 0x796456828500ba 0xa165b18f0b1ec1)))))))))) (q (q (q (q (q (w 0x14127b0d1471182 0x3d848a5c4db0aa6 0x190c3588c231a36 0x150a7b0c7830796) (w 0x4943f6886514ca 0x3cb28a7c61d0c36 0x211c8924f2d8f62 0x450c8a785db0bbe)) (q (w 0x450e51386430e22 0x450a8a8c6b12295 0x12547b0877f0dd2 0x1e0c1e582849ec3) (w 0x3d848a48c2311ee 0x142c3324f61a2a2 0x1ac40298f608a17 0xebc3bc4f61a26a))) (q (q (w 0xb3c11988a5005a 0x176c2ef9147224a 0x1dfc51386e9229e 0x3d8445588b10c86) (w 0x454424a8711226a 0x1a3c0f286b100a6 0x2d8a0f2c05d058a 0x1e0c1e58f619642)) (q (w 0x3f3a8a1cc2311fa 0x17f43bf803b0d92 0x1eec2ab91410c02 0x1da474a8a4c9f9f) (w 0x3f3c395871b0f06 0x258a526c7bb2282 0x450c4898a4d149e 0x1412526c9751272)))) (q (q (q (w 0x1acc26d855300a6 0xa1447e4a4d949a 0x1e0c1e58c1b059e 0x1ac40299151226a) (w 0x1a3c02e81e5149a 0x1cc007405d858a 0x5a4814858100e7 0x1eec087812f00a6)) (q (w 0x40bc70387270e3e 0x16242e08dd91df2 0x271c89f8f0e83cb 0x1e043648a4d8bd6) (w 0x6544654c1b858a 0x3534894913713e2 0x2d8c6f28951108e 0x125460d83cb0efa))) (q (q (w 0x1742f581e50ad6 0x6c4321868f058a 0x306e1e58b6293e3 0x44442c3901b1f2d) (w 0x17ac7cbc5c11c0e 0xb3c8228f949f9f 0x41163c086c91f9e 0x27c4822877d20a9)) (q (w 0xb1402e85eb03ca 0x4124f8c0530d1e 0x246c48888471a9a 0x79424a871113e2) (w 0x1a3c162805d0bd6 0x306c3c041058362 0x27c677a8a4d0d92 0x29363c086c91f9d))))) (q (q (q (q (w 0x29341678ab31181 0xfb469b80a4949b 0x14540968033108a 0x2aac4a888471a9a) (w 0x27c4526877d0cca 0x169c0d881050822 0xb1402e85eb03ca 0x41602986430d1e)) (q (w 0x35346cb8e3b226d 0x41608288ac83cb 0xfb63218ac50b0d 0x41435a85c10e12) (w 0x416162805d0bd6 0x136c2a984710a09 0x4144a448458d66 0x1a3c162805d108a))) (q (q (w 0x14c88d868e820b 0x1ba46cb912493e3 0x1dfc2f185e10dce 0x23ec4448a4d9536) (w 0x34dc4794c1b9846 0x35344238c1b1222 0x1e0c1e582f51812 0xbd624a8991144e)) (q (w 0x1dac0ca810b05b1 0x26e430f83951196 0x219488f8d4d108e 0x190c1ee89950fda) (w 0x3374892461f8f06 0x230c48d8b551a9e 0x1b9c374861f1222 0x125417a8bd30efe)))) (q (q (q (w 0x26444cf88a085eb 0x22c44538a4d1106 0xbd624a82f51176 0x2204121819f2279) (w 0x3e41958ccd005a 0x23ec5638bfb11ca 0x449230fc3cb0cd2 0x211c6a68a2715c2)) (q (w 0x289c6a688470c3e 0x2b94666461f8f06 0xf2c334861f203a 0xbd424a81b10f06) (w 0x3bd45b1461f80a6 0x220a526c8fb1107 0x5c0f34ae5908a 0x2b947ac8f949837))) (q (w 0x12543c183cb149a 0xb3c388884505ea 0x41402989f10c3e 0x1a3c162805d108a) (w 0x61f8e22 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,224854557343762),(18,224855228514332),(25,222656339492894),(40,12215083159),(41,129758010237125),(44,1008898684031033397),(45,139103993036956),(46,42208019500510311929995536517320138873),(48,292763114783580182),(57,959373384130699413),(82,3542202753600092225566),(83,876612),(84,4464440851152175808532),(125,572019281459019839),(130,345768760504175042961750370711236745568351),(146,8523096095),(147,1270064574820999191),(149,2576175535806559641795766857875500),(153,129758144454858),(154,120410080534679),(163,2535581004225256763797054691835929),(169,23576414872910430543773720),(197,3800308534800416170025),(216,69825900961833),(231,46734747664413),(233,7084387493899240202298),(239,123157584068704),(242,4686036001307006591041),(247,589329885639389040764133908645),(248,22971509232241996432949276),(274,1058459173606678686),(302,571987942156083236),(304,1342104577746755623),(308,1139543212311756864),(322,9335110967619680190651),(328,752701396206807393104721936416),(344,8633941017688607113310),(354,614091105900306089425524555903),(359,1144037462735388731),(378,1544931373533284767650688036593916989017287735441674264670),(394,8855247873136459685929),(400,4169292959168036372505),(422,41210124826677110246065858751696650388),(430,554655172902200368687913189402),(433,37781736065328029788094490),(434,737844302162181460226912567322),(450,98966449619093),(455,3578961118364051087389),(475,139101912703165),(480,1135012671898730676),(481,14228742341),(483,9298010295745849467036),(488,3578961116714783645727),(495,1765453939111059511),(496,9371810785588482990238),(502,14295400551),(513,1135019818925662394),(524,7859218298442515480729),(527,1008911878036561984),(532,869294245764432020),(543,12175729348854992699467),(547,45084607799346),(548,8486074299785728024671),(549,1468225710895726663),(556,4899495972),(557,9372026982009962094644),(560,562996688169050185),(570,76775645045663053291045066),(571,9408924974309382127772),(587,8523751527),(590,101553901350688712183808008),(594,9298194964216057405525),(602,77380661348776582005170366),(616,932357836096700611),(645,495452590436917327),(649,2576143350272859847990536810676254),(654,114912388505794),(665,2535541389237231457416395994005534),(668,14698496159),(674,864795043109781656),(695,3136320322089578283044),(720,74961665934849711573115017),(730,56826413176181623748255826),(765,7181082665),(773,139653010940122),(775,139653010940079),(783,23204148724123254451168922607628450070273826021417),(809,58829375422499),(820,71032472495104188405473461),(821,633893007081312119729128022171),(823,1053968768722862148),(831,986407079945781434),(840,76775645036628912779280452),(842,90069069184355891866329122),(846,12175278980096028401733),(863,138554573168874),(864,1071985916682657962),(892,132507192058014),(899,1121499673456353443),(900,112161730027669),(907,92367097372725),(913,123710025195694),(943,1121524415421202592),(950,68725651284013),(953,1153060608599883932),(962,572017632124346427),(996,213859441066002),(997,10994759399378321236002),(998,216058464321554),(999,26374594578),(1000,218257487577106),(1001,220456510832658),(1002,222655534088210),(1003,220457182003228),(1004,224855362748446),(1007,3252489),(1008,213310356422684),(1009,314474553006008669839607316510),(1010,217708402933788),(1011,1071986469458387117),(1012,222656205258780),(1013,122103647846613067556470802),(1014,213860246470686),(1015,9445602264933326889115),(1016,217708537167902),(1017,4888650044971741511711927849001153),(1018,3186987),(1019,72844901930781155104465056),(1021,2367765),(1022,3252501),(1025,2251540603391880423469506143387666),(1026,3186971),(1027,3219739),(1028,17614096474918247351157474233877225490),(1033,3219749),(1034,3252517),(1037,3252519),(1039,3219755),(1040,3219787),(1042,58830784970802),(1048,3219805),(1049,3318091),(1050,1139516821147672730),(1054,3219773),(1055,37479504601416623416770588),(1057,23576414949485369715179550),(1058,8892389109851255054537),(1059,6912581673),(1061,3219781),(1062,3252549),(1063,3318085),(1065,3187015),(1067,3252551),(1069,3187019),(1070,463906499706937385),(1072,130857655943341),(1078,1058466322244468931),(1079,314474553006008668742176325705),(1080,1053954476615459010),(1081,4169256927623446454313),(1082,3187055),(1083,292766965087772713),(1084,33854018603831621241389086),(1086,8670956121723435049160),(1087,828761848514101396),(1088,959367887847751827),(1089,8670956115125022998715),(1111,9482765974551113826368),(1116,851211119455780884),(1159,3136239259495308869657),(1169,981894675970039877),(1178,986394981894955163),(1194,1008926177526521949),(1197,562982392571437081),(1198,116555078336566),(1216,1144050660901961848),(1220,1148547663123931338),(1222,864791196093849657),(1223,864791195288543289),(1224,959377234703327385),(1225,1071986469458452675),(1226,215509513912350),(1227,2877989338365145890834),(1228,31132717844420014532444178),(1229,986402131136774339),(1230,1008922878186094661),(1231,8389140533),(1232,69826370822199),(1233,869299194237984922),(1234,1148538315395580050),(1235,140203504918735),(1236,139104127639708),(1237,1351778),(1238,3136257270044453732370),(1239,2804202360970796040210),(1240,210472778704296257388619669522),(1241,1062978719374139562),(1242,62129588461606),(1243,167680623869980),(1244,216059135492124),(1245,2878034374362090684444),(1246,586854611093760847591421329563),(1247,1071985916615409820),(1248,1139541013624758459),(1249,3800308533151081578537),(1250,8781650092566125297735),(1251,122060489056403),(1252,986391685037809818),(1253,8264952076524132671509),(1254,972894627433300004),(1255,140754468577483),(1256,130306826412186),(1257,130305752391836),(1258,986401031960510622),(1259,7382851658),(1260,103366240927781),(1261,1139516820946329748),(1262,7382851626),(1263,1071985917487964323),(1264,2711877),(1265,53882177364018),(1266,112163139592373),(1267,843812),(1268,53881774612516),(1269,382836208453361689),(1270,14647160697073082892357),(1271,140204713017537),(1272,614089594706124569443976257704),(1273,495452590436900937),(1274,103912238227547),(1275,69826572509246),(1276,77380144655277889508679840),(1277,69825498669118),(1278,1148524020402397338),(1279,14966317118),(1280,118761551667395),(1281,105565599539292),(1282,77380661380311126722076848),(1283,1139515171880214682),(1284,77380144655278989221634208),(1285,9298240007917838893258),(1286,139653412798532),(1287,8523472958),(1288,9371950397727291392174),(1289,118761551667401),(1290,139104396091548),(1291,14966317166),(1292,8523489359),(1293,46734747705364),(1294,113262516822174),(1295,1148521271623344282),(1296,69826572509222),(1297,6912786470),(1298,69826572509254),(1299,69825901346895),(1300,140754468479157),(1301,252231819259576340),(1302,508960090515644448),(1303,869297544769216676),(1304,77380144655278989020307616),(1305,8389140539),(1306,69825901084719),(1307,69825297129527),(1308,69826370871351),(1309,102266796671027),(1310,76473450290568017609162921),(1311,8892344075503443386521),(1312,68010047216050380687458440),(1313,77380661380308926490812592),(1314,16980517057),(1315,6577365065),(1316,3136216739298148761625),(1317,68725651284021),(1319,8389402709),(1320,414377900465627161),(1321,544971292999589924),(1322,292766415063523360),(1323,265743167897444377),(1324,572015983460884535),(1325,279253966913970198),(1326,62129789739081),(1327,29319329160039565072105505),(1328,4685765759488022167590),(1329,139104932995308),(1330,6577365069),(1331,7181344845),(1332,3136320333084090449948),(1333,29319882602904070622904354),(1334,14295400517),(1335,53881573171219),(1336,139104396083425),(1337,2398342472750273544214),(1338,6577299529),(1339,959370086870974617),(1340,77378373745326066475860128),(1341,69826169856038),(1342,62128917127216),(1343,292766415130648598),(1344,69826169856070),(1345,876580),(1346,140204713058540),(1347,1148557009375559868),(1348,69826572542046),(1349,436900846270406681),(1350,16980475965),(1351,58829576937508),(1352,12818833502),(1353,131404995027042),(1354,50583239802953),(1355,62129789476905),(1356,7181344841),(1357,436900847075991577),(1358,252230719546662932),(1359,9298194940031231033412),(1360,828761847171620956),(1361,292768064599400474),(1362,60480052191267),(1363,270246767524986921),(1364,508960090515800137),(1365,495452590436704297),(1366,60480052191273),(1367,3136198723250170396697),(1368,69826572509278),(1369,6912647209),(1370,65289853013548929068187689),(1371,9408924968811824349392),(1372,959370086870974611),(1373,292766964819337252),(1374,62129588461638),(1375,68725651234869),(1376,76775645045663053291151562),(1377,123159530414173),(1378,1613922),(1379,69825297080375),(1380,69826169856094),(1381,69826370871355),(1382,24483441382610166218039332),(1383,16040583295),(1384,6912884786),(1385,12818833518),(1386,46734613487686),(1387,508960089911664710),(1388,58337681405927365620793497),(1389,71335293898969006360453170),(1390,9445602263833278414911),(1391,544969643463712790),(1392,68725987065885),(1393,62127776210985),(1394,596758131408088933484677546171),(1395,270248416993779748),(1396,1139543212782231701),(1397,128656686538949),(1398,53881573171253),(1399,9445872513348911407290),(1400,15705358435),(1401,2089080),(1402,6863004037123065208978),(1403,7084401006900703273116),(1404,77380661380308926557708457),(1405,2398342472750273544230),(1406,292766415130648614),(1407,6912909385),(1408,1067476271016558792),(1409,8633941019887496151101),(1410,524942193923181557990164701330),(1411,9371950397727291424942),(1412,923343489412317364),(1413,9445872488058130366619),(1414,140754468716763),(1415,128657827389637),(1416,131957302050973),(1417,1144019870952112222),(1418,864791192536989755),(1419,571990141984759834),(1420,1459212463857270820),(1421,167680758104094),(1422,7382818854),(1423,72846562326919315621159088),(1424,1548413),(1425,11476516971),(1426,557140121141952939102823506070),(1427,123156108107928),(1428,1058450378654703779),(1429,69826371133531),(1430,129207516225741),(1431,8389402715),(1432,855787295844130979),(1433,60755311598650549368701076),(1434,1153058407294771353),(1435,104466155388989),(1436,1058450378654703791),(1437,252231819058356271),(1438,22971951976621062603735068),(1439,8389402701),(1440,9445818464106941358256),(1441,633898146602654643770208157857),(1442,8855491124149307170868),(1443,6174711876),(1444,14295793685),(1445,69825498406943),(1446,69825498374175),(1447,499930348655099951),(1448,1067482319001313434),(1449,68725651185693),(1450,68725986730013),(1451,140201960456276),(1452,1067481766225600674),(1453,8781713157804315213980),(1454,562980743303954461),(1455,1058450378654703789),(1456,132507057873052),(1457,8670956115124821655739),(1458,140754468479163),(1459,132507192090782),(1460,122608164495519),(1461,65289410679062857581273236),(1462,9408897943914786971846),(1463,70125667467947571359850649),(1464,7527140876318389018771),(1465,129758144315567),(1466,614091105568215146606508966081),(1467,129207516225743),(1468,69826572542014),(1469,65289410679062857581273238),(1470,9298082356639026282652),(1471,409874300838453321),(1472,8633891473697612832933),(1473,1121502422638174372),(1474,76171182144862936817508547),(1475,1071986469458288813),(1476,8855509141296394911912),(1477,7822239212209657339963),(1478,9372026984762097533151),(1479,864793395251372126),(1480,15705358404),(1481,139653681233988),(1482,1004404981955256466),(1483,508965588677967946),(1484,8855491099960185708638),(1485,9371810782839703068731),(1486,126458804101314),(1487,122607761555607),(1488,1058468521871622306),(1489,1085498367852232860),(1490,8892402629444485013660),(1491,959374484850303128),(1492,131403384914083),(1493,1008928922883293336),(1494,4464440855001540362265),(1495,819747501359702073),(1496,959372835851509917),(1497,72846562344929316084162736),(1498,1080992568865210410),(1499,122608030015637),(1500,34155733437280435375947804),(1501,279803768318201326599965736985),(1502,8191340774156578226328),(1503,1071985916682657955),(1504,4611978784842518552624),(1505,8560293671679284551816),(1506,279255616248537126),(1507,139653010899039),(1508,35738087759913),(1509,100064081723451),(1510,237709877973728782491456970780),(1511,1613931),(1512,105561639862331),(1513,864790095776915513),(1514,918837140468826260),(1515,13624737989),(1516,1884259),(1517,15435710514),(1518,126458065084500),(1519,1035944468165574706),(1520,50583239802957),(1521,53332018872397),(1522,118761551651016),(1523,2039910),(1524,21104029974469335514477812982061695000),(1525,140754468823233),(1526,69519950026403812748853411),(1527,7181320242),(1528,3468397758508429402131),(1529,25390246315180194898550802),(1530,27505866598602031528951835),(1531,25389877335262724433813522),(1532,2039862),(1533,38386272807148185243189276),(1534,1916964),(1535,60480052076579),(1536,571989592027619350),(1537,9445854489604351598745),(1538,17114677347),(1539,53332421550100),(1540,8670956115124821647541),(1541,8855491107651666583633),(1542,572015983460802601),(1543,499930348118155272),(1544,9445602264933326913597),(1545,9445602264933595480097),(1546,563003286044123209),(1547,436900847008981065),(1548,2398342472750139326484),(1549,79791760677940109869613080),(1550,14315236404484656144428),(1551,53882177216562),(1552,58829979541554),(1553,69825297129531),(1554,14497259541),(1555,218259165700130),(1556,7084360442062691590196),(1557,436899197338927177),(1558,436900846606327881),(1559,213860716535842),(1560,436899197338689561),(1561,572019281995718711),(1562,68725181472797),(1563,68725986779165),(1564,1769967986112372780),(1565,8855473106448706035808),(1566,572019282264154167),(1567,50033483989069),(1568,16040845439),(1569,900818887225417780),(1570,9445872496855834173626),(1571,213313645191227),(1572,69826572066863),(1573,4563836969),(1574,128651384201310),(1575,62129789739085),(1576,360328106927792153),(1577,3136239257296285614109),(1578,382838407678042141),(1579,869299194237984938),(1580,1071986469458256035),(1581,1917027),(1582,8855491103255029473344),(1583,8855473088856519852091),(1584,5704851492),(1585,8191340691134322532402),(1586,633901773380068448352520855602),(1587,69825498677327),(1588,1769969082939154453),(1589,33852911673072115048087580),(1590,50583239565331),(1591,1967604204936899590316472741904412),(1592,240186060172929849473211006996),(1593,1085498367852372173),(1594,4612118408527071477825),(1595,9371810782839703584831),(1596,752701396169895883961522225160),(1597,69826572148783),(1598,102266125508775),(1599,14315105791298295660616),(1600,216059739791394),(1601,8855491120847215517792),(1602,128657893621796),(1603,8634085102639039438944),(1604,181974409265182),(1605,8855473082259450224692),(1606,128654940856372),(1607,869298094457921700),(1608,698225386124081004004965048341),(1609,13624737991),(1610,69826169856062),(1611,71032657030107717078442184),(1612,16710942774),(1613,8389091381),(1614,29017651170518961221894172),(1615,4169256928723025199151),(1616,8855473099851636269140),(1617,3578961118364319547417),(1618,4612122903329330618393),(1619,123159329726664),(1620,8389091373),(1621,1769983378134097948),(1622,7859159740101682217107),(1623,1765480878152605755),(1624,8744621485983115149468),(1625,572025879736836155),(1626,1342130966160039973),(1627,737844302235972945069583220773),(1628,139104395993276),(1629,77379554359468630784540825),(1630,77380144857966262831554733),(1631,810733705035440277),(1632,423388948615307290),(1633,633898145421887363423929630876),(1634,8892344072205176938656),(1635,69826371084367),(1636,14497259589),(1637,69825901322319),(1639,252231819058339862),(1640,1765463286167887918),(1641,1765463285496799278),(1642,869297544567750809),(1643,4611951761595285520404),(1644,5503361059),(1645,139104395993269),(1646,8389042221),(1647,1459212463790161989),(1648,77379554463061318086918296),(1649,71032472549158379721228440),(1650,32989107363876),(1651,8744810636617775857818),(1652,9445602264932790018197),(1653,104466155413658),(1654,1067456478330593434),(1655,9445818456959042003104),(1656,126457663250629),(1657,72846340934460285912662152),(1658,120410080764061),(1659,1153060606049755323),(1660,140754468511931),(1661,9445872513348911407301),(1662,140754468577477),(1663,139101912670389),(1664,75264524574546076341141640),(1665,99515734925349),(1666,138554371817629),(1667,959370087072440473),(1668,7181082669),(1669,7084410014100092207259),(1670,14698537114),(1671,140204713017567),(1672,3136257265096450080786),(1673,5704851476),(1674,26106159122),(1675,14314907612571175788578),(1676,25692736060538478311809058),(1677,6577102889),(1678,28110661563311823107014692),(1679,445903097857089556),(1680,382851051658977300),(1681,1085497268340482223),(1682,571987942693027887),(1683,292764765661839405),(1684,869295345141883030),(1685,139103321989308),(1686,71939609532131683140452521),(1687,4169256925424154722351),(1688,5192851523077163221408974619615388),(1689,69826371133519),(1690,69826572460111),(1691,314474552489369219842345230380),(1692,4464494904794943995929),(1693,1139516821349032106),(1694,122060489056415),(1695,131407344656581),(1696,22971952030670855738851356),(1697,12175256455500821782597),(1698,12175351037690066329669),(1699,8389304397),(1700,2287648496959042609177),(1701,4685725226541284319257),(1702,8389451853),(1703,68724644552745),(1704,571987942693027871),(1705,4685896383120481574938),(1706,1751970081485447198),(1707,9187564034978299257016),(1708,4685905389768638054430),(1709,579413671530262612657850040474),(1710,1148547110146531482),(1711,9372022455321329320094),(1712,495452590437032015),(1713,1058450378587496602),(1714,292768064398008357),(1715,2398355983549021437997),(1716,1148521271623278762),(1717,68725584338964),(1718,68725584339004),(1719,50583239802947),(1720,1139513522209980564),(1721,831929559901820997195992203296),(1722,53881774424083),(1723,53881774465043),(1724,292766964886396967),(1725,270246767524896803),(1726,38387195225423810839019548),(1727,8633941017688607088734),(1728,1085497268340744399),(1729,2576175530366135190105704383234092),(1730,77380144857966264442429647),(1731,508946894698184713),(1732,3136275286093304504340),(1733,42208100647479886865194521586801508512),(1734,562999986905301060),(1735,69825095778335),(1736,68725584134173),(1737,68725584175133),(1738,10403119255),(1739,8389140525),(1740,831929559864841930209755471897),(1741,1062978720179380399),(1742,1121528812863496361),(1743,9187564039926101582008),(1744,3136275286093304504345),(1745,7121298996997744017558),(1746,30789882634260),(1747,3800371589042483200018),(1748,2804202359321729925138),(1749,139103993340097),(1750,72846304040963891955007624),(1751,140204713017569),(1752,10847144907794861588519),(1753,544968543952085028),(1754,8486367067301645451320),(1755,102266259726501),(1756,851282594758877330),(1757,4464548950739855573017),(1758,1080969476370210990),(1759,981897982089142466),(1760,304928894237698004548296326711805285138568),(1761,7859218306689590853778),(1762,130305551278274),(1763,34155032438498081972142108),(1764,8486339977525703663657),(1765,102265051635863),(1766,851279295821291666),(1767,436900846606229533),(1768,292768064330965030),(1769,56630352207925),(1770,8043739782374401204373),(1771,8892344072204908503200),(1772,9445818456959444754633),(1773,140754468823221),(1774,140754468872379),(1775,53881573171235),(1776,136901614280841),(1777,1067465274222354596),(1778,112162871140533),(1779,918837140670292132),(1780,1062978718233223331),(1781,1139515171880214698),(1782,77380144857966264442167465),(1783,6863008519275973943350),(1784,23576045938032805247467550),(1785,70126184012814281074090120),(1786,118761551470745),(1787,65288783480752204265234568),(1788,4706088535477877643381044008992904),(1789,120410080764051),(1790,8389353557),(1791,8389353549),(1792,986391685037899923),(1793,140204712927420),(1794,999919521182343266),(1795,129207516225731),(1796,572019282264203323),(1797,7584079951),(1798,69825901109295),(1799,68727060938797),(1800,69826572116015),(1801,68725181423645),(1802,68725181521949),(1803,837759151493054619),(1804,1139543212782231733),(1805,7859195713916340969522),(1806,270246767659229204),(1807,562985691710423069),(1808,140754468872427),(1809,572010485097439287),(1810,94569275646117),(1811,101167217483874),(1812,101167217483883),(1813,69825297129503),(1814,69825498456095),(1815,11216124833512066236456),(1816,116561924382917),(1817,878300893853974677),(1818,843844),(1819,959372836119945369),(1820,139104060186805),(1821,8523669551),(1822,319523),(1823,7822248249101296885912),(1824,1751943140833026114),(1825,1319597576605458498),(1826,7859195713916542320693),(1827,140204712665269),(1828,117111478493332),(1829,1071986469458370723),(1830,139104060137653),(1831,94569476980901),(1832,9187564043775398912153),(1833,571992890495377446),(1834,815244452293714068),(1835,959366237774971033),(1836,69825901371471),(1837,3136216738748392947737),(1838,878304192523108507),(1839,810737553594581141),(1840,101167216959509),(1841,571989592027619366),(1842,481941790480883767),(1843,959351393294139539),(1844,2039934),(1845,1080956278068961333),(1846,15435915332),(1847,131405465313438),(1848,72845197051658138817970329),(1849,70125113957525223174865049),(1850,1148531167630712990),(1851,574473699432992604957456220296),(1852,9298023808193998979221),(1853,1035930180957216870),(1854,131956429430987),(1855,242664056130074476590288773164),(1856,837768498012176421),(1857,7600900822769125843102),(1858,2398342472200383512598),(1859,9445881516151193452734),(1860,9445854494552758141129),(1861,22971730602180279628218396),(1862,855786745148817573),(1863,1004412131129745566),(1864,122060488425579),(1865,70126220762172394527023240),(1866,5192893617573520432040601749684385),(1867,864793395117137981),(1868,1080962875139088436),(1869,1013423178809458849),(1870,873787398823288983),(1871,75263602169766953224446100),(1872,101716705083529),(1873,140201558548671),(1874,77380144848943669944123561),(1875,959353042628690067),(1876,4612194960923569881133),(1877,88255385108873683681992741),(1878,58829375496247),(1879,122060489089183),(1880,8634112153374935605300),(1881,8080592741425252483229),(1882,14698406047),(1883,864779649745617045),(1884,122060488827037),(1885,8670983144969795371167),(1886,7637866384454172639403),(1887,139104932946113),(1888,860289794953273506),(1889,1148547663123792063),(1890,8707921659766498492578),(1891,1013427027838517396),(1892,999919526887129244),(1893,1139541563380416668),(1894,869298094323507353),(1895,1067454278904684692),(1896,76775645036632211314434142),(1897,140202699612334),(1898,103915929772194),(1899,9335137999664885350570),(1900,1085494517682479270),(1901,6912647213),(1902,31132976175410885589000222),(1903,1917125),(1904,7527140881267734896796),(1905,38387527320874626991898654),(1906,68725986828317),(1907,105564391546937),(1908,139104395993275),(1909,614082641869839596455638401188),(1910,140204713058491),(1911,264946674347497482404600463388),(1912,76473265913203121821540508),(1913,139101912670395),(1914,112163139592379),(1915,65893504672012992762839186),(1916,8892380105951139266720),(1917,65289669010057028514939032),(1918,69826572410959),(1919,140754468872373),(1920,846777897163497635),(1921,126452360945775),(1922,131956831412335),(1923,8633941001195530043449),(1924,864791194214801465),(1925,1139539911093215405),(1926,1058466322579816604),(1927,1058467972921122988),(1928,77682376290325531360313508),(1929,64382827035356422594650261),(1930,918840439003775129),(1931,1067459227311104173),(1932,72846562344937562890952873),(1933,56826302738952798155849876),(1934,123709353566356),(1935,1080961229026295973),(1936,71335294313373298058428578),(1937,9408924972110560370878),(1938,5172598827662191161713734290989203),(1939,633898146676441610717519790248),(1940,11476992165),(1941,9445818463005819003055),(1942,1139543212715245761),(1943,869298094726373530),(1944,179775251775516),(1945,9371954865034578108441),(1946,1071986469458632899),(1947,58337459986447837458366600),(1948,1157548814259364036),(1949,117111142949015),(1950,1751936542487912466),(1951,1000289404063883448084546781216),(1952,986401580642582683),(1953,140204713058485),(1954,70125519893996081396629640),(1955,6936804533563641110676),(1956,8560212598639050645640),(1957,14630428755),(1958,8892402629445357707420),(1959,128657558904986),(1960,72846303896839356083912840),(1961,77378373727311667630825632),(1962,481941791554527273),(1963,72846562340426815028764842),(1965,8892402629446632571036),(1966,986391134141128853),(1967,29017651170518961557438492),(1968,8670956115124821647485),(1969,128654940602420),(1970,138554169589828),(1971,1008922877649461301),(1972,16108011647),(1973,126452360896574),(1974,5111781307900025492770638806351934),(1975,139104060276923),(1976,1916996),(1977,1080992568865448030),(1978,7181205540),(1979,64080005230591513344573586),(1980,128658296045604),(1981,128658296840260),(1982,138554169589796),(1983,76776124715054914449703099),(1984,1351748),(1985,1144028117624897718),(1986,1008922877246808117),(1987,77380661348782630594134184),(1988,1053968770869780564),(1989,60480321019942),(1990,77077507286426321207722147),(1991,1049455824656179348),(1992,815245002385178787),(1993,72846562344933714600403120),(1995,39549320105166630940858935885182746805),(1996,1144046262184001594),(1997,508965588677697577),(1998,837761896244789301),(1999,1085480772847411358),(2000,1144037464882528381),(2001,1144052858851328126),(2002,129758144225455),(2003,131956831412286),(2004,1049442079418425492),(2005,140201558532283),(2006,1144042963178389566),(2007,70730646904592900950057044),(2008,860290344910356643),(2009,128107333427397),(2010,1144040757645713481),(2011,102265185853589),(2012,815237854552834195),(2013,75263934278735717098578109),(2014,614076294640320205283031974036),(2015,111613651992722),(2016,918840439003709588),(2017,846776247090618516),(2018,41874738836952595795633343026619949204),(2019,9298212981914779746415),(2020,106663500767381),(2021,113263121064133),(2022,72846562344933715607232688),(2024,8486340043503917580344),(2025,8855473085557985108026),(2026,1053968768857079935),(2027,986391134409572499),(2028,999919527021469858),(2029,1058467972921016478),(2030,75264524673640661775818925),(2031,70428120333326306072019102),(2032,918840439205175444),(2033,999919526820143266),(2034,623996741687014832859635843196),(2035,873787398487720084),(2036,873803341943267476),(2037,864790092890742843),(2038,1144037463138140328),(2039,824258248618221716),(2040,824258248953856148),(2041,64080005239605309669081234),(2042,76775644937549720843518036),(2043,4464575970687882510377),(2044,5152326321881675633140641840980141),(2045,9408924974860211806381),(2046,579425458335611392959630000184),(2047,1008905280966885435),(2048,8707723493685574607012),(2049,72846562295390820097409222),(2050,1121502422705283220),(2051,1080992568865448047),(2052,105565196886075),(2053,105565599989885),(2054,138551351525556),(2055,255037713608681681500409880597),(2056,8633941019887630368831),(2057,9298023806541174374463),(2058,122060489162949),(2059,128655074820150),(2060,9445782428162425692357),(2061,589330793994154389098380648603),(2062,9297996782744386895935),(2063,120410080755861),(2064,1080990367292055616),(2065,139653681815678),(2066,7859231816388424515733),(2067,8892344072204908503199),(2068,8781713157804248031390),(2069,1080963974650716214),(2070,846777897163530409),(2071,129207717552335),(2072,1071986469458272429),(2073,1148547663123570861),(2074,9372026984762097385631),(2075,38387195153366215794343964),(2076,779216205366214819),(2077,71939794188732401953521810),(2078,76775645059171102991540426),(2079,9408902456310372868254),(2080,8486340043501166444638),(2081,8855473085561676226654),(2083,846777347407683748),(2084,102263104741439),(2085,71335294196275858717909156),(2086,118761551274137),(2087,6715425560588500557876),(2088,77380144862468214332571808),(2089,4888645093211584370189178985005215),(2090,105565599555694),(2091,633893310419657238951633584304),(2092,869298094323605668),(2093,8486367067297953923135),(2094,9298167936026860560442),(2095,918840439003750564),(2096,8634112159975964926046),(2097,128658296528990),(2098,123709353795737),(2099,7379562422875380580415),(2100,633898146491870578942523408544),(2101,7084387492799728959540),(2102,75263454537274165730443410),(2103,138553499222109),(2104,8634085149369223168093),(2105,977384485380456601),(2106,76775275912596254239293566),(2107,113811936993429),(2108,1053962722549907605),(2109,2064573),(2110,959372836052836505),(2111,1058450378587398298),(2112,8486367065098930667583),(2113,481941790480850997),(2114,819747498339254325),(2115,842268249215500451),(2116,8523323606392395554974),(2117,572019282264465481),(2118,9445818463006825767088),(2119,139104060137645),(2120,8633941017688607113279),(2121,999919527021469868),(2122,4464494904795078238233),(2123,15705358533),(2124,9408924974858399916207),(2125,8634112146777865838632),(2126,71938096822548198619160739),(2127,855787295844196525),(2128,9408897946114548261011),(2129,8707921659766699942043),(2130,855787295844212909),(2131,855787295844212911),(2132,864783495552507959),(2133,954862088324022309),(2134,7822239208911122407465),(2135,40047780598635121040988910812470214816),(2136,918840439607877802),(2137,633892704849857214972859474066),(2138,77380144655277889911382176),(2139,128654941421636),(2140,8265096208206829166646),(2141,12080619579),(2142,75264524651116617264701600),(2143,2064476),(2144,7527140881267734954138),(2145,788225053955530915),(2146,71938096881094993976311974),(2147,105561505628213),(2148,7822239234750920949799),(2149,616558220159672806966648078482),(2150,9445881516150320775343),(2151,8191340770308690239662),(2152,9298023808193998921884),(2153,633898146676455121517207363740),(2154,8633923006041897058458),(2155,986399931912011934),(2156,77077913200375331323986086),(2157,9150593983987880329397),(2158,128651384184935),(2159,128651384119390),(2160,1062978717293699247),(2161,9445782428162425692320),(2162,999919526887252140),(2163,589325654989379256912983703718),(2164,128658296528958),(2165,77380661380311125581226160),(2166,8265096218102433816648),(2167,623987975572856566946932818075),(2168,9298167936027800084552),(2169,42540326380601299624570971658982326429),(2170,1080992568865447998),(2171,8744815157259900772506),(2172,71637525768281903624315034),(2173,918840439406518426),(2174,810731503931039785),(2175,122060488810643),(2176,117111143178397),(2177,999919527491109011),(2178,873798943896707223),(2179,1747465381138309164),(2180,123709756268698),(2181,8855274924975357558894),(2182,8855491120852114456682),(2183,7822284280644410130516),(2184,117111143178387),(2185,756688308402659385),(2186,986401031960412306),(2187,1085491219281576092),(2188,120403906093151),(2189,123709353959620),(2190,1035933479492100198),(2191,1135006070466166825),(2192,1135006073419169890),(2193,869298094726373546),(2194,21103766303149928725594524946006376476),(2195,178675740147740),(2197,959377234703319195),(2198,105563922063512),(2199,1053941280126353506),(2200,8892389117548239126733),(2201,8707921669113823994052),(2202,139104396075233),(2203,314474552489445781036144640044),(2204,5192893617875751886943710294425793),(2205,8892389109850919510212),(2210,3800466178930725363737),(2211,139104060276917),(2213,72846488553450521398681796),(2214,5132031528645800363337006772133951),(2215,21103766305626716088897871569402527790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2440891,get4 s2440891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2440891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x449411991010059 0x2b846a68e3b144e 0xf2c5724a4d892a 0xb3c4528ae18f06) (w 0x187c45d88b1149a 0x41402989f105ea 0x1a3c162805d108a 0x2eac7cb461f8e22)) (q (w 0xcac4f28d8b1762 0xf2c604904120b6 0x26443bf86c90f06 0x2d2416c4a4d80a6) (w 0xc7457089130722 0xb3c46688fd032a 0x187c4598975149a 0x174422805313e2))) (q (q (w 0x187e082868f058a 0x19044f8c1150b05 0x2047c74a4d8b12 0x39c87c4ae1a202) (w 0x2d267ce88c095cb 0x2d245728ac505e9 0x1a3c57082cf0c86 0x267c572891285eb)) (q (w 0xbd44ba88cd11fa 0x2d845268ae1059e 0x41430f87270e52 0xb1402e88450e22) (w 0xeb47f641058d1e 0x161c3d78119005a 0x38840298779228e 0x17442281050d62)))) (q (q (q (w 0x3a02ec68f058a 0xfcc01d410581de 0x150c54542c587e2 0x944dc886b132a) (w 0x17602e894e85eb 0x438a30fc3db1b05 0x3a435c03b02be 0xea526cbbf1e6a)) (q (w 0x379487b4a8b9a7a 0x2d2667f877495cb 0x884666c1a104a9 0x44ea6c1c3a7054a) (w 0x348c01d4d8b8aaa 0x3ace759802c9e6b 0x3d6675984db0d59 0x433a7c7c0291eb5))) (q (q (w 0x3e562718d811a46 0x16fc07684e11e69 0x37a279ac5eb0b82 0x45c31e4f9d89b6) (w 0x24bc57f89409f9f 0x1ad4787504592ea 0x3cd62f58f3521ef 0x27e287cc04f05c9)) (q (w 0x10f2894c7bb02be 0x40c289dc34302ce 0x40bc075803b16ce 0x2c7482d513d8b82) (w 0x40e436481ab0f02 0x44f4007821f18b2 0x3f6a89fc5eb1c0e 0xac4f291292096))))) (q (q (q (q (w 0x412e2f5913f0342 0x44fe0cd821f04a9 0x450e1e09141801e 0x31646c087212271) (w 0xa948a187bb001e 0x17ac89e85eb1c0e 0x412e79a805d2096 0x268485c81c32071)) (q (w 0x1b241bc876b20ba 0xa9410f8c59227e 0x2d9c8188fdaa273 0x44e400785c101d6) (w 0x412c4a8805d1c0e 0x3b1a7edcf350bd6 0x170470390531f6e 0x2afc46550318056))) (q (q (w 0x7d40c3504b91f6 0x44fc38f83c10876 0x4dc097819b043e 0xac078800f2036) (w 0x170470382a5004e 0x414c0278586a0a7 0x17434385c121b6 0x3cd47ed903100a6)) (q (w 0x2a4c5d14fdb8bd6 0x27e2549c4e308aa 0x1bcc81450318f76 0x168c03d8e54a0a7) (w 0x1a1c81481591df2 0x168a0accd81033a 0x1c8431b863d02c6 0x1a1c00781590e3e)))) (q (q (q (w 0x381c0298d8b005a 0x362c01690ff0bd6 0x3dda0acc0530bd6 0x347904e55833a) (w 0x23dc57f88fc9e43 0x2bfc49b513991ea 0x44fe4b18925227b 0x414e6c090530075)) (q (w 0x3c72a8eb99d72 0x450e790876b06f2 0x4bc26d89e50fed 0x17042df890b026e) (w 0x3c49c905303ca 0x17ac89f91430bba 0x3c320f2c6871e42 0x3c362e085bf01ca))) (q (q (w 0x17ac02e815903ca 0x3a0accfdb1e6a 0xb487f85eb1d72 0x3c8402985eb1b16) (w 0x1fb466e87e083cb 0x178449c88c71c76 0x44fc2f98c370bba 0x3c340079053023a)) (q (w 0x5640f2876720ba 0x3c842f5805d0d0e 0x161a0accf351fb6 0x17042df84db0e12) (w 0x7940ac904483cb 0x14c2f5805d0d0e 0x43c2e041599fb6 0x40dc49c41e58c7a)))))) (q (q (q (q (q (w 0x17cc2fa85dd0bc2 0x362c89e89629b17 0x1da43b3838921e2 0x17ac0f290452272) (w 0x2f5c2c34d8b81f2 0x16fc786c1111d73 0x1743438d8b0b82 0x1ca43938f350bd6)) (q (w 0x12720acc15916c2 0x26e43ee8867002a 0x362e0d08f76893b 0x291c49384491251) (w 0x24e4224893a9e6b 0x439400744499e6a 0x1a1c22490449e6b 0x11260ac8af100ba))) (q (q (w 0x1b74371886f124d 0x252c2b585eb1d22 0xe9c816486f8d0e 0x564437805c874f) (w 0x8dc32c44498892 0x5ec0dd83e304c2 0x1fc440f881b0d32 0x99c28a8cd3025a)) (q (w 0x21be53d8a81192a 0x11244ba897d1f8e 0x564578805d03b6 0x884700914082b3) (w 0x2a0635a8d828893 0x2d826c1c4651cfd 0x39b20f2c72903ca 0x453c4924e7f88ca)))) (q (q (q (w 0x3e3c6044fc7a1e2 0x1dfc3c186c90796 0x3f6e0ac805d1502 0x43c648f8a4f1249) (w 0x10d287fc5552261 0xaa419b87bb13ca 0x1e0c48483cb2263 0x23d487890ff1846)) (q (w 0x3f6c0ac805d0d0e 0x23dc611890aa273 0x1e0c1e5913115fe 0x3f6c0ac805d21fe) (w 0x32a469b513da272 0x2bfc49b88f7227f 0x289c89e8d4d0f06 0x44e67ed81592272))) (q (q (w 0x1daa89ed0ff2261 0x44f425289630a66 0xf2c135905b07ce 0x23f4654877f0f06) (w 0x1a1c89c89271272 0x41147ed815900ba 0x24227edc05d0d0e 0xf2c66e812b1106)) (q (w 0x3cfa095c91f118a 0xf7464e8033020e 0xe4418c8a4b9496 0x44e657f89329e7f) (w 0x38ec51387830256 0x247a095c68721fe 0x38ec51391391f8e 0x190c34387110256))))) (q (q (q (q (w 0x1182095c687208a 0x2b52230ca750e82 0x21d437585170a1e 0x1e0c13584610fc2) (w 0x233466e8e130efe 0x2b56493893912ea 0x35346548e131af9 0x35f647a891f118a)) (q (w 0x40416b818f06c9 0x32bc5fd881f0216 0x353455f8ca90f06 0x231c080c2b5070e) (w 0x35f45138aff11ee 0x1a4c56a90450d26 0x1c447ed8ad50256 0x1a4c0ac805d0d0e))) (q (q (w 0x7fc0e3803a8257 0x434c00e824f0a9e 0x5940af8167005a 0x43fc3dd843b086a) (w 0xb5e19982a90d0e 0xdb48808ae500a5 0x2b566048eb3005a 0x1acc87f805321b5)) (q (w 0x2b563438a8115aa 0x434a525c3911495 0x3bd421c863302ca 0x292c48482a90f76) (w 0x15fc2c6888d063e 0x1e0c36486e90796 0x1c442d38a270efe 0x2314497856b03b6)))) (q (q (q (w 0x35345628cdd0c2a 0x24bc493864321fe 0x4492525c687118a 0x2494513877f0dd2) (w 0x24946a68cdd16aa 0x1c4456a88c51496 0x24bc493812b02b2 0x34da525c05d0d0e)) (q (w 0x419c89e8925167e 0x32a451387830796 0x2b5634388f5124e 0x249c3498a270201) (w 0x292c56a88c511ea 0x56402e8687125e 0x2f5c67a8b609497 0x43fc7b04ad580a6))) (q (q (w 0x5644a887830796 0x1a1c56a90da95cb 0x2a4a69bc12b00ba 0x19aa549c4e319ea) (w 0x1414355836b0e5a 0x19ae35984db0b8a 0x2432355cf3f1221 0x1aac60e87ed07ba)) (q (w 0x10cc05c85868d57 0x15fc2d283431dea 0x19ae34382a90cd6 0x35344648cdd0d55) (w 0x15ac38885a7144e 0x25243bf878304d6 0x1b241e58ad50cd6 0x1a1c0ed877f0f06))))))) (q (q (q (q (q (q (w 0x292c095815900ba 0xf22355cae51a6e 0x3f5c335813d1d4e 0x271c67583710c1e) (w 0xf2c5df800f01de 0x2a4c3bf87830d92 0x1aac4ba8643158a 0x34dc095815900ba)) (q (w 0xa947e6466b95ca 0x2045b0802d1f2e 0x2302355c57f0b0e 0x3cfc4794a4b9852) (w 0x9ac525810119ba 0x3534513877f0f06 0x2a4e82788c09497 0xb5c549810111f1))) (q (q (w 0x289c56286ab1496 0x76c38885a70c86 0x1dfc364856b0d26 0x43fc30a87830796) (w 0x410416b905a9497 0xb5c80e4a938796 0x1745498a4b2026 0xf2c3bf86c90256)) (q (w 0x292e33581590f06 0x40647d81011195 0x3534080913f11f1 0x436c4a88a270f06) (w 0x292c4a48643158a 0x1a4c0ac805d0d0e 0x23b2080c66b0256 0x1b241e5891905ae)))) (q (q (q (w 0x1dfc3c18c23158e 0x4040ac8ae51206 0x138c67a42d780ba 0x2efc526800f16c2) (w 0x399c2d2857e8cd7 0x183c7eb8ad5027a 0xf2c33580ef138e 0x1a1c3bf87830d92)) (q (w 0xb5c095815900ba 0x1e0c53a913e8257 0x4ac4818643144e 0x24b44c382d712d2) (w 0x174343810112e6 0x8fc3b4410182b2 0x41c148412b8cb2 0x5640809062820f))) (q (q (w 0xeb415284488203 0x5663588f951e1e 0xb5e1db83331479 0x2a8c457444991ba) (w 0xad42e080d118ca 0x1f6442c844a8cd7 0x19ac3be83e50cca 0x451c46282b50e8e)) (q (w 0x17cc2fa85bf09b6 0x1ac4388892511ea 0x19ae2f5864302b2 0x268448582d711bd) (w 0xb5e1e588f7229a 0x2a8c63287b11215 0x34447b88c7056a 0x5643be8a470b82))))) (q (q (q (q (w 0x1ac48a3866b0c86 0x22be2f585bf09b6 0x136c3c08aff05ad 0x5642df88af0cd6) (w 0xad446441598bd6 0x1a1c0ac42d791f2 0x3eda0acc949226a 0x1c7c384901b075a)) (q (w 0x381c3b8858709b6 0x14c2e085bf0ef2 0x5662f581590d62 0x172335c0d11545) (w 0x23d20acc10102b2 0x112448448af948e 0x22bc6118ac715fe 0x11263c183cb0c86))) (q (q (w 0x9a647e8c2304d1 0xf2c1428f0b1f1d 0xa163bf87830d92 0x23dc6118f2d1215) (w 0x1b2463986b10892 0x112634382850efe 0x46489987e70059 0x1dc42c3872d0e3e)) (q (w 0x1ac402984490ef2 0x112414282688893 0x4060ac810100ba 0x21bc56441599296) (w 0x2bc40ed81590dba 0x1d1a02ec10100ba 0xad40c78d8314d6 0x17602e89488203)))) (q (q (q (w 0x56619b81a103fd 0x1d1a134c0090109 0xfc421c42858ade 0x165c0b444499dea) (w 0x155c8718637025e 0x18a40b38efa8adf 0x44c7a785868c53 0x38843b88a1515d2)) (q (w 0x564016486f8eea 0x40c48948a1d02ca 0x22be15490ff227a 0x3a5238dc71b0a5d) (w 0x1412492c2a10de6 0xdc238dc4d30e36 0x3f3c50a492d84ee 0x8841ba4a4b8e52))) (q (q (w 0x17602e8952949b 0x29ae72687271bb9 0x1de2549c2b90fa1 0x1f2256ac7750e4e) (w 0x15b43a382c30582 0x60c7ac4ae588be 0x26ac16f4c1d8346 0x31963598f9c9853)) (q (w 0x1f22639c6e11d15 0x1202537cc2f14de 0x6bc5ff8a230a2e 0x2ffe2c88df4835f) (w 0x1ddc21e81611429 0x143c28547778f62 0x18844dc88670a86 0x2a6c0a885e10bc6)))))) (q (q (q (q (q (w 0x34de1c88e1a99eb 0x1dc26bec56500d1 0x65c0804d8395d2 0x125c4a6410193d2) (w 0x3a5624b893c9ccf 0x3a9e08a811705c1 0x25d449c84a50ecd 0x3cb611481869df7)) (q (w 0x3cda79fc4712235 0x125c4b34f378382 0x3d66816802c892f 0x1c4a7b0c2cb0cb5) (w 0x1747b44f8f8c2e 0x350457287e080bb 0x1da43b3823f0bce 0x3e5640a819895cb))) (q (q (w 0x1d1c1c987e502f2 0x254a7cec7691c2a 0x2184787405d80ba 0x3f3e0d0802c9f8f) (w 0x1de47e1807b1351 0x1ec0b18b6a9fb7 0x124a809c597067a 0x3aca80ec4d309ae)) (q (w 0x3a5a8c0e716a2 0x1d480f904f89c6 0x44f65788c28a24b 0xf4c1bd82b515b5) (w 0x23cc51c88d895b7 0x89c1ba513f962a 0x70c0ff51418076 0x45262c8857ea287)))) (q (q (q (w 0x33428a6c3851e9d 0x28646248d431042 0x275c544878109e6 0x334632b87130e2a) (w 0x453e4f389ad0cad 0x453a8a8c9c10ee9 0x1d14629514f8c86 0x294463689ad22a7)) (q (w 0x294618b8b4713ce 0x161a5a3c833105d 0x140c27e9155a03e 0x1dd43b883ab19fe) (w 0x45660908154a2af 0x35d68a782b91ae9 0x1b5c58e825b0e29 0x35d63218d74a2b7))) (q (q (w 0x15fa724c07d1c91 0xdb42045023a046 0x138c8aec5c12036 0x1e647618fa50d52) (w 0x1bbc2ff915f8ea2 0x7f445751618f46 0x1fcc6db868f05be 0x1aa48b083f513ca)) (q (w 0x1e640f28d811f4a 0x1bbc2ff87a321fe 0x1e746ed41e580ba 0x11dc1108f5683fb) (w 0x413a3f9c05d0dde 0x101c35382291fae 0x39c6048eb31aba 0x1bbc3f98029004e))))) (q (q (q (q (w 0x1d448ae47f380ba 0x18242e048af8f2e 0x43e687c904f8076 0x40cc12284e3001e) (w 0x6846c086a90d4e 0x457623b86ef18b2 0x45864a8906f1405 0x79402e81fd0fe6)) (q (w 0x19a426d89888fe7 0x56c73a466987ea 0x458e19c843d086a 0x90c87c80851f81) (w 0x279437786a92066 0x1cc42a69163005a 0x1743d286ef21a6 0x14c347914b13ca))) (q (q (w 0x2dc400750d38fe6 0x19a40138f210346 0x14c347914b21a6 0x1e62334c05d0fe6) (w 0x3c861fe8b718c12 0x457401489a70ab1 0x19a434382a90e76 0x1fcc3d28f2120a6)) (q (w 0x19a60f2805d0dde 0x378c172807b06a5 0x39c7598a1f1c9e 0x1acc35a8b610752) (w 0x1e5c140803a8753 0x45823f9c5c10c12 0x7f40f286690752 0x1e5c78741e580ba)))) (q (q (q (w 0x1ec7e143a99812 0x30268928fa8943f 0x4440fa86a30fe5 0x6741728de3203e) (w 0x3024006848f16da 0xea4822876906f2 0x1ca439581e50d0e 0x19a435986b516c2)) (q (w 0x79602e81fd0dde 0x44467487970b81 0xfec86c41fd9f82 0x393c35784e10076) (w 0x1bbc79081fd1c4a 0x27e408a82e083fb 0x7941d981fd066e 0x1cac5b086b50d66))) (q (q (w 0x79602e86690e4e 0x1d4435482431dd5 0x1740f286ef0fce 0xea6570802c83fb) (w 0x5ac2a68e750871 0x3c844f282a7197a 0xea401381fd0f4a 0x1a3c422911b1322)) (q (w 0x14c0f2805d0dde 0x2a0435590da83fb 0x11da1d4c6ef005a 0x1741d486698056) (w 0x7f4880868700a6 0x16920fec1e500a6 0x16fc08985ff143e 0x160c5eb868f0b8a)))))))) (q (q (q (q (q (q (q (w 0x2d84040910115c2 0x79602e81e503fa 0xea0fecffb00b9 0x360470385c12036) (w 0x3c4410d86ef0f1a 0x1bbc62c81a50056 0xea602e81fd0782 0x138c4578b710075)) (q (w 0x26246c086a92066 0xea4355c6ef0056 0x91454343a980ba 0xea401386ef1d96) (w 0x348c82743a980ba 0x17423b80e71b02 0x36d21d4c1e50752 0xea402e8bd30ea2))) (q (q (w 0xe8c5b143a983ca 0x7f4353847709b6 0x7f602e86ef07ea 0x3c8465e854d207d) (w 0x412a3f3c6ef0f4a 0x14c44a8906f0c36 0x1e6484c85eb0bfe 0x414c3548ec10456)) (q (w 0x1f9c3d286ef1e42 0x1a3c1d481fd148a 0x3c3a1d4c1e500ba 0x3fec35482271da6) (w 0x1fce02e86ef0fcf 0x4582099c4e30265 0x1fcc02e879d0f46 0x17fc87f915e915f)))) (q (q (q (w 0x458402e86ef115e 0x22be02e8a850fe6 0x17fc5028ea30f31 0x325a4c4c6ef0f4a) (w 0x1bbc3cc8ec31b02 0x19a60148668940b 0x281650286070ab1 0xaa439d86691312)) (q (w 0xea434388af0f4a 0x161a1d4c05d0dde 0x262680d88af9f6e 0x1743778e070b82) (w 0xea442287f300a6 0x2b8610d8f10950f 0x160408d859102dd 0xb45b6c0e500ee))) (q (q (w 0xec422800f15c2 0x182482981a50266 0x14c3438a870c0e 0x1fcc1e087a30752) (w 0x69602e879d03ca 0x381c2e091331311 0xea4029805d0dde 0x7ba4c4c7f30e5a)) (q (w 0x7be3978ae10436 0x7bc01680770b0d 0x4cc899803b001e 0x181c304879120a6) (w 0xf040d2868f1312 0x1bbc3ce872d0fe6 0xea402981e500ba 0x19a4377915e834b))))) (q (q (q (q (w 0xea0f7c05d034a 0x1a3c2ac873b053e 0x1aac5b684768e5b 0x414c1e08133001e) (w 0x19a437780530e5a 0x7bc30485ff0c0e 0x1740f283a9034a 0x1bbc0d2886f0fce)) (q (w 0x17020d2c3a900ba 0xaa439d41ef915e 0x1e94377868f140a 0x12dc2bf447780ba) (w 0x17fc23b803b2132 0x14c33489a703de 0x6943d28f210752 0x6940fe805d0dde))) (q (q (w 0x7f67ef81ee834b 0x69435881e52019 0x10145df800e8753 0x4284271803b08ef) (w 0x3c3c4d385c50c12 0x39c02e86ef0d6a 0xea60d28b610752 0xfec25bc9a70075)) (q (w 0x10ea334cf210f32 0x1a3c0b086ab8686 0x161c2c184b10b4a 0x1a8c140472d99d2) (w 0x43cc08781f50b8a 0x1d4483d84350872 0x19a4303803b07f6 0x18f2334c05d1e42)))) (q (q (q (w 0x19a41d4472f82ca 0x1c9c39586b116c2 0x17437781e5034a 0xdec18c8e44834b) (w 0x246c48288d503cb 0x4172334d00b0753 0x24ba395c7672012 0x299c08088bb0d0e)) (q (w 0x25ac4be89411792 0x1cac48d890511aa 0x1e8c0d28af10cd2 0x1743ce872700a6) (w 0x1d445d78db48e57 0x15fc03f85a50d0e 0x1c9c02987a30b0e 0x1e8c8b0872b00ba))) (q (q (w 0x33d2393c05d0f3a 0x2294444872b908e 0x1e4647e88f311f6 0x259445a872b112d) (w 0xbd2395c96f122a 0x2444445820f0dbe 0x13dc11f838b1226 0x1da44eb8a330d36)) (q (w 0x1e443958e6d1506 0x2f5c86d866885eb 0x4dc7c346df8b7e 0x170456285871f6e) (w 0x69436f868715e2 0x436a36fc05d0e4e 0x2bc4805872b958a 0x131480f4791834a)))))) (q (q (q (q (q (w 0x2ffc56282f50b0e 0x2bc438887672016 0x125436f85eb034a 0x45844a887910d0e) (w 0x4bc828879885eb 0x2f5c2c38fb7026e 0x1c9c2e08dd90b7e 0x1b7e02e82f50bfe)) (q (w 0x1e4647a8a4711ed 0x2c0c47482bb06c1 0x2a0c68187688fcf 0xf2c09b8fb70fce) (w 0x1e460688af10f22 0x18f42d1815d0075 0x1c8437e86fb156e 0x402c3a887910f32))) (q (q (w 0x1c9c17a85ff0dbe 0x17fc2e0805d034a 0x1b7e4a8805d05ea 0x438c2e0810f0add) (w 0xbd436f856f8bfe 0x139a17ac72700ba 0x10243cc46dfa1ae 0x1e4601b80390df6)) (q (w 0x1f9e3938b0d05e9 0x4023f9c6fd0075 0x24cc4a388c9185a 0x2a1470c8ad48203) (w 0x22bc0808920915f 0x2bc43f385eb11f2 0x1c9c17a886f034a 0x2f4c6da410180ba)))) (q (q (q (w 0x4043438751115e 0x2c32080c05d05ea 0xbd408087e78bfe 0x4112080c05d0e4e) (w 0x63c74542f58ece 0x13dc1cc869b0dc2 0x39b43b489d71506 0x42fc4a88d09223a)) (q (w 0x16fc262894b1192 0x4041aa81a515e2 0x22be838897c8e4f 0x232a4c4d06f217d) (w 0x2a0c7b390ab149e 0x2a1e7148950940b 0x1a6c0bb82651d15 0xd5474885bf098a))) (q (q (w 0x1da4541823f021a 0x39b43b384f70ece 0x252c02e879d12a2 0x99608081a515e2) (w 0x1a6a17ad06f05e9 0x82c42d86991a8a 0x43411f836f0fc2 0x1da454184f706f2)) (q (w 0x992570c7671cda 0x386a132c05d0f1a 0x21bc3934b6d8566 0x1014570472784ca) (w 0x182430385a70076 0x2bc4393894b12a2 0x9944378101034a 0x3bb417a872780ba))))) (q (q (q (q (w 0x327217ac05d0202 0x11940868b71847e 0x29d473687691506 0x23125e9d0bf12a2) (w 0x2f4c4978909133e 0xbd430a894b1dda 0x4040d28af10b4e 0x28144a842f580ba)) (q (w 0x2f4e776805c940b 0x1c9c0d28a051295 0x40417a868717a6 0x17413282f50ade) (w 0x1c9e0d2894a85eb 0x2b144c88353150d 0x2bc439586870ea2 0x99443782f5034a))) (q (q (w 0x42ba395c72700ba 0x3794016836d0342 0x1ca439084f90f32 0x39c34781690c7a) (w 0x376483285bf01da 0x17439585ff0b82 0x1cae17a82650202 0x404502ceed1311)) (q (w 0x2542395c05d0e56 0x15b47ce4a87949e 0x8fc0868d41193a 0x2a0c7368bd389ee) (w 0x76c85f89510ed2 0xd540d28af10b4e 0x40417a8a6b058e 0x406393872b0c2a)))) (q (q (q (w 0x994080856f0d1d 0x7ba080c05d0e56 0x3a4436482659e42 0xfec3968d3085eb) (w 0xbd430386090076 0xaa4393876906f2 0x1e940d28af1158a 0x21bc4a8805d0202)) (q (w 0x15be02e81010f4a 0x15bc1fa8ae112a1 0x21bc0d28af10b4e 0x1c9c02e81010f4a) (w 0x2eac05b85868adf 0xa8439684350872 0x1cae02e87a507f6 0x1cb630386090076))) (q (q (w 0x1c9c3b482f506f2 0x1e940d28af1158a 0x21bc4a8805d0202 0x29ae02e81010f4a) (w 0x302674886c90f31 0x1e943b483790e5a 0x2aaa396c05d07ea 0x1d443cc88ef0d92)) (q (w 0x1cac1cf911e985b 0x30b430386090076 0x2b1439689751176 0x1e9443781a515e2) (w 0x29ac1fa856f0e4e 0xbd22b7c10100ba 0x1fca17ac05d0f4a 0x1cb63cc872b8df6))))))) (q (q (q (q (q (q (w 0xbd43f9c3f501da 0x17046ec85bf17ae 0x4043d2856f0bfe 0x262417ac72700ba) (w 0x30222b7c101148a 0xfec36f47278f4a 0x153c79087990b7e 0x1e945ba87210aaa)) (q (w 0x2ebc7e846df8bfe 0x17fc3a886370b2e 0x1e942ff87270796 0x252c36f85570d0e) (w 0x4042b782f5034a 0x1c9c4a542f580ba 0x15bc2ff82f507ea 0x40602e8101034a))) (q (q (w 0x253a0d2c13703dd 0x1ac454241018202 0x15be2708fc685eb 0x17042c381371f6d) (w 0x1c9e18888e08dbf 0x2a167e88a6b915a 0x3eda616c4d30059 0x4bc01d4c97825e)) (q (w 0x340e2e0863d19eb 0x348e37e83fb0f31 0x17042c48fb70b01 0x14c01b81ee9a63) (w 0x35160808b770d7e 0x26226c0d06f0ecd 0x28cc48b4d459a8a 0x2c0c34b86cb1202)))) (q (q (q (w 0xe0447e4e198ed2 0x3864712c7691226 0x13144e24e45898a 0x25f436589d7157a) (w 0x16fa4e2c98312ea 0x2ddc57889c51c8a 0x1a2c6a2854b0f4e 0x1743c5805d0202)) (q (w 0x351675187c6938b 0xa8c12981f50865 0xb480d821f2072 0x3ac07084db001e) (w 0x381c2e08539025e 0x10ca722c78b03fa 0x35147224e4f8546 0x40434689c50f8e))) (q (q (w 0x12b488d49c580ba 0x17040fe812f0c72 0x40434589c50b12 0x10cc0fb82de895b) (w 0x4bc2c88385066e 0xde42e085870afe 0x1740fe83fd0ed2 0x1afc029868b0d1a)) (q (w 0x271608087c7095a 0x25f46a2c6cb1d21 0x12b44e2898312ea 0x1afc029911b0202) (w 0x12b6080868b095a 0x36024e2c33705c1 0xcdc7f04e45895a 0x391672289509d17))))) (q (q (q (q (w 0x38d25a3cb47051d 0x190c4f3876917a6 0x3b0e3b388f3133e 0x326c27b8ae51215) (w 0x3b0c4f38e351466 0x4c409d80cc95cb 0x190c57287669d87 0x26fc12283c495cb)) (q (w 0x76c2d38ae4878b 0x185425681010d1a 0x389402e8e450f4e 0x254402e8e450f4e) (w 0x39162708a0a895b 0x7f2788c03703f9 0x17425687991d5e 0x6ac58e8e249d5f))) (q (q (w 0x1a94007802d2072 0x16fc07580e109b6 0x4043468e070b82 0x7d421d4f678d92) (w 0x3c01682a32072 0x38409784db0d4a 0x381c2e085bf01d6 0x1e54256868d1ece)) (q (w 0x1740808eaf03fa 0x1c2c01a81fc83eb 0x4047888eaf03ea 0x34c20fac9511b02) (w 0x170480c90e3025e 0x2d1464d88f89a63 0x3edc26282e10d2e 0x438c2e085bf0842)))) (q (q (q (w 0x252c578876906f2 0xdc01c8409134e 0x1e64080868b03ea 0x102602e84ad0ea2) (w 0x2b946c0cf211ce9 0x36047124e758b4e 0x76c3cc84091cea 0x7d469886150d1a)) (q (w 0x174080868b095a 0x360629385be8813 0x18542d38ae51c49 0x2bc4702894a95cb) (w 0x3814382886a9c0b 0x1b2469881db15ca 0x7d434684091b02 0x174080868b095a))) (q (q (w 0x192c5cb41f592a2 0x40a4792800e8813 0x21ae75d85be895b 0x2b9601b80350e15) (w 0x38426d89a92035 0x17040fe8e070b7e 0x2e5e0d0904683fb 0xec698c1c11f21)) (q (w 0x1a8c07080e5001e 0x16fc26d91471352 0x38162e08e07134e 0x243273ac75100b9) (w 0x23e44708eaf879a 0x244c6ba890a9d77 0x26a407c88c91546 0x3441b083790ef2)))))) (q (q (q (q (q (w 0x28ec47c8ebb0b82 0x38140fa81fd1cea 0x23320fec05d03ea 0x13dc32b4d758c86) (w 0x39d63d08bea9c0b 0x7f60fa805d03fa 0x105412c811f1011 0x1e2c58642598826)) (q (w 0x7d602e81fd03ea 0xb20fec79f1619 0x1a32404c24f0226 0x1de20fac10103ea) (w 0x1b2c4a64ebb9622 0x3c964eb8f119292 0xc344744f679296 0x13147b34f87922a))) (q (q (w 0x7d608081f50b7e 0x225a7c8c7a11619 0x3c827cec96502a2 0x15544f24ae595ca) (w 0x3f1e36f87989f53 0x22ec48d885d11dd 0x1d240fa4fdf920a 0x3fee26985be9fc3)) (q (w 0x402649d86dd1285 0x406649486dd1261 0x254a758ceb111ad 0x303446e5039a1ba) (w 0x23da81fc8a91252 0x325c2c14b8b9716 0x325e2e0858b217a 0x24844a58e7f1265)))) (q (q (q (w 0x325e0fa8683192e 0x62a337c4650cdd 0x38a20c5c3e3061e 0x325c47c82cf0676) (w 0x41540fa86851fc2 0x3f844a9894b0dba 0x26ea64bc94912a2 0x26ea73fc6650dce)) (q (w 0x190c0d88e7f08fe 0x30dc6548b4b115a 0x1a14321894714ea 0x7d447c86831242) (w 0x3f860c0800e9cff 0x411616f818913d1 0x3346fb813b086d 0x2242825c1670b32))) (q (q (w 0x413e45688e10316 0xcec4f2874d2096 0x3be2828c7b5003e 0x2a9a77cc1670b32) (w 0x256c46450538636 0x1a1477c88ad1122 0x37dc09d906892b7 0x59c2cc80cd0c7e)) (q (w 0x1a0c342801f068e 0x41444ad4ef98f6a 0x7d434190ff0d0a 0x2174470495b91f2) (w 0x1d344ad88ad121a 0x7d43428c971cfe 0x21dc464495b91f2 0x254243bc8ad121a))))) (q (q (q (q (w 0x7d43a4895312b6 0xc3c6e4495b9292 0x1d340fa4c97912a 0x24c42328b929b93) (w 0x11944984e7f9286 0x13e42ad50519286 0x162c2bf50698a36 0x401c365897ea143)) (q (w 0x42f67338952a15f 0x256e0fa874912b6 0x76281ac0372069 0x119449550d384f6) (w 0x252286cc657127a 0x1ea477f495b92b6 0x43ce3d68a28a1bb 0x2c5287cd0dd1299))) (q (q (w 0x447e4a988f90da6 0x43e60fa90f912b5 0x43e44a490f3223d 0x43ce4ad81f51b92) (w 0x29744a350f99fda 0x1eb45f590af1242 0x25244a6911f0e22 0x7d487c86890d0a)) (q (w 0x16fa6e4cdc912b6 0x42be3ba83b7139e 0x18f427090e30ab5 0x1b0c08981170b86) (w 0x94c8578b09077e 0x1eac3ba87711496 0x7d44ad90f31b92 0x12f20fac1f50e92)))) (q (q (q (w 0xe1c553495b8926 0x3edc09b84369497 0x2126e4c2e10172 0x1c3a042c04f0222) (w 0x134c39a873f04e6 0x136c27e8553215f 0x167c04282e113ca 0x13f427c90ae8b3f)) (q (w 0x167c6e489e509b6 0xcec3b185c10b7e 0x23e22cfc7b703ea 0x41bc4a888c9157e) (w 0x25448378a030b3e 0xb8c20188088b3f 0x3e82404c08505c2 0x3bec4a8859f1cce))) (q (q (w 0x258c24b896c8b3f 0x167e3a4859e892f 0x3fac524899f1115 0xc04182888a9407) (w 0xc144cf88da860b 0x166451d88c91406 0x1702501c7b50ec6 0x1d8c2cc8a031012)) (q (w 0x167c0fa89330f6a 0x18cc21d48098e9a 0x76413e827b0e7a 0xaa410382090302) (w 0x23840c588ac8c67 0x1d2482789528317 0x16642ca801d0c66 0x7d42cf87b50ec6))))))))) (q (q (q (q (q (q (q (q (w 0x25dc1f18c969407 0x18cc50188b311ce 0x1d242cc8595003a 0x167c0fa87b50ec6) (w 0x10f41288b429407 0x8240c08ed5034e 0x22b2524c2a9040e 0x1d345014abfa0a6)) (q (w 0xc6c6d048099012 0x202640488f88637 0x62c4cf833f1191 0x2244486874912a6) (w 0x1ed42ab86368317 0xd041a488769407 0x202448683810316 0x62e3a688f91292))) (q (q (w 0x292e4648a4b1159 0x2294444831b11e9 0xd1c51d8a4b1182 0xcd4744833b068a) (w 0x202417f89330316 0x124a0c5c59f0f6a 0xf0c25c84530a46 0x62c7338e688637)) (q (w 0x1ee42cc8c028317 0x62e0c58948866b 0x280a2cfce951285 0x62c4a848098b2a) (w 0x46c098816e8317 0x2dcc6db86ac9497 0xc1418588849687 0x22161a48762860b)))) (q (q (q (w 0x300e2cc83410ec5 0x3a7a442c5991109 0x201406d4c978b36 0x62c3d48b0c81b7) (w 0x36de586818a9b43 0x1d3447c90071629 0x36843a487ad12a6 0x1b0a58acdb70316)) (q (w 0x39f418d4db789fa 0x1d1a18dc59b0b7e 0x2e6c7d34dc995e2 0x36843a68e9591f2) (w 0x2c5473487491d7e 0x1b544ca418b8316 0x1b5c0da8666962b 0x36860a4861c836b))) (q (q (w 0xb4c033805f229d 0x3a7e18c82b506f6 0x1f22739c3431ce5 0x26e43f08995036a) (w 0x11462288dbe9dab 0x3af26a1c4ef1a85 0x14a42464dbf8072 0x3af619589da891b)) (q (w 0x7f2277c4ef0d39 0x1e94691469d8bfe 0xc1620883049a47 0x5625cdc3551735) (w 0x1c1423b41598546 0x3a161598e8488ef 0x3d5266bc2b519ad 0x18bc4924efb8c96))))) (q (q (q (q (w 0x6d632781b48c5f 0x3a2218ac2c70629 0x1a8c4de464f8f6e 0x26f677c8334924b) (w 0x3702314c62d0c51 0x1dec768462d8b22 0x2d465a8802c9b83 0x3b32524c7bb1491)) (q (w 0x643164e898766 0x1f8e37287e28c5b 0x30e4766c0670ae9 0x3b465f18edb1372) (w 0x19e03385df0ae9 0x2dba77cc18b129d 0x1cda5b7c5970aae 0x14042ae4f558d0a))) (q (q (w 0x3fae636914e9f43 0x2c4a43bc37b10ed 0x3be42f587490e9a 0x413e365893a9627) (w 0x2aec169818f17ed 0xc5c4434bf78602 0x42be3658a5ca0a7 0x3e165228f8512a1)) (q (w 0x438e1a3859b1aad 0x1d244a98ab11299 0x3be42f58b131f0a 0x2c0439b4b139292) (w 0xa7c7aa4b018e7a 0x2f465e889529eab 0x29261a28a491b39 0x16546ce8ab31159)))) (q (q (q (w 0x745248abe9f0b 0xad416388911f0a 0x2afc4484f85870e 0xe1c15a8f850d0a) (w 0xa841fb8ce8957f 0x334049803b010e 0x1a1400f8df7019e 0x59c1a3859921c6)) (q (w 0x37ca043c7b9066a 0x155c6ce80cf8036 0x21c55f4f858b2a 0x17ac85e82c717a2) (w 0x254430085fd0bfe 0x33ba043cef91626 0x40e43c24abf8b2a 0x1dc43588953121a))) (q (q (w 0x1b4c3c447858f56 0x1d341a54cef87a6 0x33bc486434b8ec6 0x1e163c28953129a) (w 0x40243a68b8b0f11 0x2c8594cef9286 0x1a2431485c50926 0x19047dd842b0ec6)) (q (w 0x252a215c5fd0b2a 0x33bc21589211532 0xedc6db85030a02 0x94c3c28ebf148a) (w 0x21c3d587710eea 0x3be458985ff0bd6 0x1d8a043c94911f2 0x253a215c3450d12)))))) (q (q (q (q (q (w 0x299c2664629810e 0x28cc20f478593ae 0x17ac5c58782883f 0x17ac5e589529627) (w 0x23e43a6818b0e92 0x5440a780689797 0x2f2e5e5894e99df 0x824102826f03b1)) (q (w 0x17fc2f58bd084df 0x37846f94bd18316 0x1ed42ca85570ec6 0x23e277cc6831bc3) (w 0x16646fb4bd197a2 0x3e4e5b08f929f77 0x10f44f290ff1681 0x437c15086f30c5e))) (q (q (w 0x18042f589530076 0x17f42ff833b0f72 0x41044bb50b38316 0x17fc2f590b32083) (w 0x40aa859c18b0e9a 0x42cc8208953158e 0x62c3a685ff0bd6 0xf2c3648bbea057)) (q (w 0x431a820c7830efe 0x42ce464895120de 0x42cc85ec7a91bb9 0x1aba863c7571796) (w 0x1c14113847709c6 0x433e27190ce88ef 0x41fc01a86091fc6 0x3bc6ae4fe381da)))) (q (q (q (w 0x101c7f1447788ee 0xa1e1438714880f 0x2946389861714a1 0x25344a48ab112a5) (w 0x3f8e6e387149abb 0x224218dc6890635 0x2524369831b14a2 0x24846ae85eb129a)) (q (w 0x2fe218dc94712a6 0x24cc18d88ad155a 0x25243a489530da6 0x1b4c52e90c7129a) (w 0x25244a38953129a 0x187218dd0c70e92 0x24320a6c5df029a 0xdda18dc8c90636))) (q (q (w 0x6440f34a5181ce 0x6463ed87e1002e 0x2d423edcceb0459 0x2d460d08e4d0d6e) (w 0x68c1288ff91e15 0x1d7416f4b5196a2 0x2d461d58ddb16a2 0x30724e8c9d10d8d)) (q (w 0x39c4d4906d1ff2 0xeac6f5870706ea 0x24e260ec2290012 0x101c01d459f8b3e) (w 0x3d5a7fcc4771abb 0x3792863c6f3044e 0xec076837518ca 0x8a48638f570de2))))) (q (q (q (q (w 0x3d5e803878698cb 0x3cd286fc2bf0fa1 0x437460e50f3938e 0x251a5a8d0dd16a2) (w 0x262260ec933149e 0xc6c3ab8bcb16a2 0x192c1988c2896a3 0x296447043318756)) (q (w 0x1d5c5e5831b0662 0x2d444a58953121a 0x251c4998a871292 0x190c822431b8e92) (w 0x29665c08f288663 0x24ca543cf6912a5 0x2a1c5228951149e 0xc6e3a489470636))) (q (q (w 0x11e25a8d1510ee1 0x94c1e444798a06 0x6a612781a88793 0x244c4538c0d1229) (w 0x3d5c56490909703 0x296a614cf572102 0x14147794a5b8602 0xc244504f578ef2)) (q (w 0x34643a343018602 0xc264ee89e7041a 0x130425f84ff0ab9 0x6ac0c482029a33) (w 0x35fc84087829ed3 0x41160d3826e9aff 0x25044978465153d 0x2a9e1598aa6a123)))) (q (q (q (w 0x40644548aad11b9 0x9cc1555019924e 0xdd286ec73f0e6a 0x71c103492d925a) (w 0x40268048938a1f3 0x447e01480270d8d 0x3a664668e9911ad 0x433e01a8037219d)) (q (w 0x3b44e3907f001d 0x3b4884507fa19e 0x44264cf88c8a19f 0x396a892ce07001d) (w 0xd1c8254e5b8566 0x59c7dd504b8f72 0xa642244fbb868e 0x3e668158f988893))) (q (q (w 0x271c11182191e69 0x18f489685c09e6b 0x452e138873ca267 0x22fa884d1091219) (w 0x454647788db133e 0xdba8aed0cf0635 0x153c899515f8792 0x1a14442915d0076)) (q (w 0x457618d8a870f6a 0xdbc10180e721a1 0xe413c8e6f06ee 0xf2484f5163806a) (w 0x2d042e080e7005a 0xa7c34291631eaa 0x1a14442801d1dd2 0x2a1c8ae831b0f6a))))))) (q (q (q (q (q (q (w 0x94478786c4a2c7 0xf847aa8b410406 0x1d3477491631abe 0x1ed43428885003a) (w 0x457414f80350636 0x68487943e1950e 0xcfc10382090382 0x748ae829f07c2)) (q (w 0x2a1c3da8685110a 0x9440d343e18636 0x442688489509eab 0x4576543831b1dd2) (w 0x81c312827d0e79 0xa7c8ae833f0ec6 0xf842fe86010076 0x1ed43428885003a))) (q (q (w 0x1c3a1f0ca870636 0xdba387c03720fe 0xaae15582410496 0xec801c48f2005) (w 0x2d665ac89d3001a 0x44ce89985990c6d 0x2a9a8aec54f0075 0x235c45e83910602)) (q (w 0x432a180c91d11e2 0x1ed48994aa784a2 0x153c867803aa197 0xc6c54387232196) (w 0x2efc436800ea2c7 0xf2459881d490db 0xb414d87370502 0x1ed479a85c101ce)))) (q (q (q (w 0x432c2aa874d1dd2 0x3ac43c043c98636 0x2e065c08b31933e 0x9c439b915121ee) (w 0x424418083c90796 0xc6c77487b50e9a 0xf268b183e1150e 0x229c48a8c0d11b5)) (q (w 0x139c2df4eb19226 0x3cd414081d5001a 0x3ecc436874d0072 0x271c86587310aaa) (w 0x12441f08a870636 0x7561e491630072 0x3cac87b8b311d61 0x1cc61ff83010796))) (q (q (w 0x1ca48a886a91701 0x9dc84883010e62 0xf240ea83cb07fe 0x2a1c18d8ee90f6a) (w 0x2d820ead16307c2 0x34148af43c994a2 0x89c1e486a88e63 0x42446bf83008793)) (q (w 0xc6c77483c90e9a 0x17ac8b183e1150e 0x89c360486d83aa 0x42444ff830094a3) (w 0x75443683cb07fe 0xf84543831b1dd2 0x3f5418041d5a2c6 0x754379874d2122))))) (q (q (q (q (w 0xf84543831b1dd2 0x3ca483641d5a2c6 0xdc41b780e701de 0x250c7da89308603) (w 0x17ac1e4886d9afe 0xc046f285552196 0x9c55343018636 0x1cdc6f28eb31c02)) (q (w 0x13f42e14aa79682 0x44b2598cde506d2 0x24b431b863d0b32 0x17ac4364b319662) (w 0x431c7958b3110db 0xf843da874d0602 0x2a1c18d916303aa 0x40644f489329663))) (q (q (w 0x3acc800818915e2 0x2cc42aa87291bca 0x9c413b8aa7218e 0x7543a691630602) (w 0xc6c54387b507c2 0x155443691328603 0x9e413f836f1bca 0x7543a683010de6)) (q (w 0x2a1c18d87b522c6 0xd143198d9c83ab 0x221400e43018f6a 0xf863da86851492) (w 0xec2a790f70e69 0x400a319c72320fe 0x1b14394d0e509a6 0x153c39e8735054e)))) (q (q (q (w 0x18cc04d8b250076 0xcd43a68723138e 0x18ce18d8ee90f6a 0x3eea436d0ff1105) (w 0xb24dec9bd0c02 0x18f424781650e36 0x1ed47ee805321ca 0xac394471b8a9e)) (q (w 0x292681f89268e53 0x34145ac87292161 0x26c592803b0e36 0x21b44de8723138e) (w 0xf8400f86330e9a 0x2a1c18d8ee903aa 0x1c3c6c0803a8c67 0x18ce18d86330e46))) (q (q (w 0xa02337c66f1491 0x19bc4a9470f8416 0x1d3449983c90cdf 0x754319831b07c2) (w 0x1bcc33743c9950e 0xf843a689330792 0x2a1c18d81d50c66 0x1cf4212863c8793)) (q (w 0x1c6c319c54f0bfa 0x24cc33786f121ee 0xfc41f0803b0e46 0x1ed41e483f307de) (w 0xf260ea8a870636 0x268c21b81670109 0x1a1400f43e1873e 0xc02337c3352096)))))) (q (q (q (q (q (w 0x2141ba8f290d0a 0xf841f7866f003a 0x2e0c1cf833b05c2 0x2a1c3da81d50792) (w 0x40ac47c41d58636 0x7540438bd11192 0x41fa0eac31b0eae 0x1d9c4c543018c02)) (q (w 0xf8632586988793 0x7ec01d86f30e79 0x30455f466f8d06 0x37cc337834b8696) (w 0x155c18088090bfa 0x2a1c34187b50ec6 0xc0618d81d50b2a 0x19be6af914b0819))) (q (q (w 0x155c18088090c02 0x2a1c34187b50e9a 0x1cc2180c31b03aa 0xec39e873f04f2) (w 0x37cc1a5868303f6 0x155c40485fd0c02 0x1a0c3da87631dd2 0xc6c0ea8595150e)) (q (w 0x4c431f41fb8602 0x280a180c66f0c02 0xc040fd8de10bfa 0x1ed434185570e9a) (w 0xc6c0ea8595150e 0x10ac19a80ce83f7 0x18da067c7b90b2a 0x193a180c5fd0a96)))) (q (q (q (w 0x438c3418f850bfa 0xc6c0ea81fb150e 0x17f477c8f9883f7 0x21c0c58bd11192) (w 0xc6c3ab81d503f6 0xddc12590ee810f 0x22120c5d0e706de 0x414a0eac7b50d0a)) (q (w 0x1d2404341fb860a 0xc16641896c8497 0x16fa1a5c6cd1275 0x193e01c803721ae) (w 0x266a337cc611251 0x1b344eb471b8916 0x1cc610e83748e53 0x23123abc02916f9))) (q (q (w 0x202646388cf1532 0x1aa2337ca830cdd 0x22a2436c2210d6a 0x26f623288c5832a) (w 0x92a1a5c34b1279 0x1f6c1bb4a038e96 0x29264e78dfa8fb7 0x2a9e4808bc511d5)) (q (w 0x21fa592c7010d5d 0x33a40414b05960a 0x33ec6e685869663 0x15fa5acd1570eea) (w 0x2f5c3574b7d99f6 0x259c65289009703 0xa025c1c89911d6 0x5b214bc21b052e))))) (q (q (q (q (w 0x1c0c2b749f193e2 0x27c46fb4bd18c0e 0x260c5c1891693e3 0x320e1c882d29707) (w 0x10ca56cc15b15b1 0xea14cc3a10532 0x2a8c48d471b8e36 0x3ffc47d4aa3920a)) (q (w 0x239457e8910994b 0x21be3ce886e99f7 0x9526f0c9d72219 0x956151843303d6) (w 0x181c700c4050075 0x38744644eb18c12 0x38764a788e1131a 0x3be65b2877506f2))) (q (q (w 0x320c70d8c111219 0x254446482b3060e 0x2fc77c894f11c2 0x15fc02a85a50172) (w 0x1d4456290db0b0e 0x3ac457885ff0f1a 0x3112608c7490e9e 0x7944864c458f42)) (q (w 0x7964a788f91192 0x1d246228c83a1b6 0x2542758cc110bfe 0x3ac477cc8f92176) (w 0x30443a485ff21b6 0x32c65888cb09823 0x30463a790971821 0x232448682b31a6d)))) (q (q (q (w 0x10ea69bc98d12a2 0x25d21e3c437078e 0xdba758c9131466 0x3e1601d82231f56) (w 0x1ce27cccae11295 0x3ece152820904a2 0x3e665788f9912a1 0x1bf43d282a11601)) (q (w 0x2cdc70e4fb58076 0x3cd46f584050ea2 0x161c0f78055080a 0x16fc57580350e92) (w 0x238259bc0391822 0x436c8844d379a6e 0x30442df803915d6 0x3e1259bc749166e))) (q (q (w 0xa64872800f1642 0x15fc1c280bf0172 0x271c1fd80350b0e 0x436c7c889510b82) (w 0x16fc01c8aeb0e92 0xd40f78c11166e 0x30442df803915d6 0xdac4e987788533)) (q (w 0xdbc4ea8ef2966f 0x39c0768b370f1e 0x2c3414c85c10b7e 0x2f5c64149d59822) (w 0x1d2460885bf13aa 0x2f5c86d8d3693ab 0x1d2460885bf0ea2 0x134c77049d593aa)))))))) (q (q (q (q (q (q (w 0x3b486b800f0076 0x2cde1fa89c701ce 0x37845a28c9b12a1 0x13143a490db11f2) (w 0xa644ea8f91166e 0x1d3c60885bf0b82 0x2cde60885bf17ae 0x3ecc1b781a91f19)) (q (w 0x146c4d2802d043a 0x2fc05e803b09a6 0x4042c3857f070a 0x3b407389c70e9e) (w 0x1d2460885bf0b82 0x1a6c0868c728353 0x44747fe876913ae 0x2bc47b690bf1c0a))) (q (q (w 0x1e3c39e4b45931a 0x5cc1198b45054a 0x134c28d89a5005a 0x1d440d483cb0076) (w 0x1d3c08084c50e56 0x3b407389c706aa 0x30442df82990b82 0x1d2459b886f21b6)) (q (w 0x1e941fa872c8353 0x16fc0768bd70352 0x6a659b8c110b82 0x235448283cd1545) (w 0xf1a395c91b11de 0x15fc0708385017e 0x1bec67a81ef0b0e 0x1e9443785c10f32)))) (q (q (q (w 0x1d2486d81a5078f 0x27545eb8c110b82 0xa6460885bf0352 0x68410441a5966e) (w 0x6944a741a9854a 0x163489641a58e92 0x1e8c2e08ab70c7a 0x435c20290cc8533)) (q (w 0xa642aa854f09ce 0x170407685bf0f46 0x16fc2628f248e5b 0x1d3c60881a50e5a) (w 0x28cc489472d9296 0x27543258e1893ab 0x1da24eac95111f2 0x25444ea8aa39606))) (q (q (w 0x1b244eb894a93ab 0xa642a78aeb1f8e 0x1d3c39689d50f46 0x6942df84c503fa) (w 0xe7c59842999822 0x3cd4139858d06de 0x149c385857f0b0e 0xfd40778799096a)) (q (w 0x9ce3d385bf0b82 0x18f2385d0bb11f1 0x279428d82e10842 0x7bc27d84b515d6) (w 0x2b941398fb71df2 0x16fc0fe85c10e9e 0x69460882990f4e 0x10863d387f284e7))))) (q (q (q (q (w 0x3f1c3cc863315d5 0xf1a25ac7a70b7e 0xff401684390762 0x7bc2aa872501c2) (w 0x1bec69f8cf51a06 0x4046918421096a 0x17043a7874904e6 0xa643d38c110b7e)) (q (w 0x403c16941a5834a 0xf341bd849b1ba2 0x2324742853f07a2 0x251c486894d11f2) (w 0x9ce4c68a3b11c2 0x44c08c8eb90b89 0x1e343b887751352 0x11dc01d4299834a))) (q (q (w 0x10863048607078f 0x19a225aceb111f9 0x1cb60d282990842 0x24bc4848a3311e9) (w 0x115c3a882728fe7 0x69421084b50fe6 0x1cb414c85ff0e9e 0x181c1e381a484e7)) (q (w 0x42a46da472d8c12 0x275603f8fc48fe7 0x27542d2887d0cfd 0x1e4c4708b850fe6) (w 0x69414c872d0ea2 0x1d2413990db0e9e 0x9ce3a4894f0bfe 0x182486d83c72019)))) (q (q (q (w 0x17fc139874910de 0x1cf214cc1a50c0e 0x1084712472d8f1a 0x21bc3a78975034a) (w 0xa6422b8e3504e6 0xa663a7894884e7 0x9cc2108c451df1 0x5cc8824421834a)) (q (w 0x76c10a80c5150a 0x541b1807f0672 0x51c091811f1122 0x11fc00887dd132a) (w 0x26e43fa814308fa 0x311c310849b093e 0x305461b853f1952 0x115c5c28947129a))) (q (q (w 0x23e486d89510d26 0x311438284210e9e 0xa6412b81a508ee 0x17ac2ff874904e6) (w 0x1824303803b1242 0x440808fb48023 0x17fc3a786090c0e 0x1d244a782730e92)) (q (w 0x5680a81ee8023 0x23e408fca331219 0x136c6e284ac828f 0x381c2df85c103de) (w 0x1c1423b80350072 0x423a139c011034a 0x15bc7d543638d72 0x3c3c1b187c70f32)))))) (q (q (q (q (q (w 0x10863a481a50022 0x9cc21087031ab9 0xe845b14273834a 0x3c3c015827307ea) (w 0x406a139c011034a 0x136c07089a90f16 0x170470385bf002a 0x3be400881a5161a)) (q (w 0x405486d427384e6 0x9ce3a4801104e6 0x3c3a210c8151d55 0x44377849b90da) (w 0x4400a449f834a 0x406a24fc273093e 0x170426d80e116c2 0x127c256ce070b7e))) (q (q (w 0x69413986ef0022 0x6944d383c684e7 0x2ef224fc011002a 0x4bc31c858d202a) (w 0x136c2ad85c1093e 0x9cc0d289a70b7e 0x9ac553456f8022 0x145c40887ed0dae)) (q (w 0x196458e8a230332 0x3c240d581db0c86 0x1d440c38f8d096a 0x16342b782c7033e) (w 0x18e43d38173043e 0x4bc6818233001e 0x474203886b01d6 0x17043a7849f006a)))) (q (q (q (w 0x136c2ad8e0703fa 0x9cc4d380110b7e 0x126c00a40eb834a 0x69407586ef095a) (w 0x463a4894f0022 0x561fd87050f31 0x3ae005846d1b85 0x11c427e912b0b89)) (q (w 0x37ec7c2800e834b 0x3ac0d284e71de6 0x3ae30486070022 0x26d438a823b1d55) (w 0x1e348ab41a58d96 0x1afc58880eb04e7 0x16442c040eb9a1e 0x127e3a78f988937))) (q (q (w 0xec07584050b4e 0x370a075c6090c0e 0x12f228bc02908e2 0xea22b7c68d0036) (w 0x2cc21d4c4b51c32 0x1e343cb83a9053a 0x1de43a78af10ade 0x2c4426284e708a6)) (q (w 0x370c2c8901f0232 0x3ac3a4857f0b0e 0x181c00885170aba 0x115c3a78b908753) (w 0x1de21d4c3a90a2f 0x23522aecc451612 0x2302381cf7d1e7a 0x178c3f28389072e))))) (q (q (q (q (w 0x1c0c3b38769194a 0x11142348849109a 0x15ac51d86570e8e 0x15743a78af10ea2) (w 0x407c27384eb09fa 0x2c30384950b0e 0xea476f8011007a 0x1a6c4a543a981d6)) (q (w 0x1c0e24384548abb 0x13ce27b84f30c35 0xea23c9c4531739 0x10244a5427384e6) (w 0x10ea3e3cb83096a 0x15bc19b829d0f1a 0x1d3c3e383fb0f26 0x407c0b584c51cfa))) (q (q (w 0x3ac30485872202 0x1d2400883a917fe 0x30144d5427384e6 0x41e47a78db905ca) (w 0x3ac1d4860904e6 0x145c88840eb8ea2 0x181c01d83a901d6 0x37947c240eb8c12)) (q (w 0x337c4f08d4284e7 0x1d24075894e8753 0x1f1e79a8d6881d7 0x25223eec405213d) (w 0x45245de47f39c6a 0x21f61a18b7a9093 0x3d9a4eac8490021 0x3ac2df84c50e9e)))) (q (q (w 0x2786593843281d7 0x2a16075911b0021 0x43c0b480b50b05 0x18dc31c84c10f4e) (w 0x14c01b854b0a46 0x16fc35f8a8515d6 0x17fc2c485c103fa 0x2d42075c01101d6)) (q (w 0x39d40f24a858f1a 0x44044d49146954f 0x2a1480f84db154e 0x2a1607587490b0e) (w 0x182430383c701d5 0x154f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,224854557343762),(8,140202431127752),(10,9445881512851785916591),(18,224855228514332),(25,222656339492894),(40,12215083159),(41,129758010237125),(44,1008898684031033397),(45,139103993036956),(46,1144050660432199899),(48,292763114783580182),(51,436895898602479645),(57,959373384130699413),(66,116558635663509),(67,1144051209986597076),(82,3542202753600092225566),(83,876612),(84,4464440851152175808532),(103,616564265748172723577484288193),(109,14351972229807048187922),(117,1148549862080078037),(125,572019281459019839),(128,1117025214377279707),(130,986394983572717723),(131,6166129846188831387078019269328925),(143,12885925947),(146,8523096095),(147,1270064574820999191),(149,8389410861),(153,129758144454851),(154,120410080534679),(163,12886425725),(166,436900846605934617),(169,23576414872910430543773720),(172,7121258459103539544200),(197,41875509622990523065143046703037104294),(200,7869763114865550529410070061744152),(210,88255754277970376781103141),(212,72846340749793457857699976),(215,12027741046407094935587),(216,69825900961833),(218,62129319567395),(231,46734747664413),(233,7084387493899240202298),(234,1121528813467279513),(239,123157584068704),(242,9150544435045593465012),(247,8191340774156578275486),(248,22971509232241996432949276),(250,1049465171914481850),(253,6715425574330449731637),(254,1148557008301703387),(274,1058459173606678686),(293,136904634491092),(298,4787126568747871563520468321624224),(300,1182062007975449688065839053446145451065827346),(302,571987942156083236),(304,1342104577746755623),(306,5192928279894140780315287355924666),(308,954852741670437013),(311,574473698252265855907775398024),(313,77076621977828118691602590),(322,3615944675205281366052),(323,62129789476911),(328,752701396206807393104721936416),(331,71939757092565227463319718),(332,2089062),(341,7084405511049885106344),(344,8633941017688607113310),(354,113262651236539),(359,1144037462735388731),(363,12483723315),(378,140204713058539),(384,9445746396066469241033),(386,9372026982012914884704),(388,18279055414915453892743837978038960162),(394,1080933733517140009),(397,1121522766086627540),(400,4169292959168036372505),(408,6936804533558942801993),(410,1121523865665151129),(421,8855491114250145751124),(422,41210124826677110246065858751696650388),(430,554655172902200368687913189402),(433,139103993028781),(434,737844302162181460226912567322),(450,98966449619093),(455,3578961118364051087389),(467,842274297536159913),(468,3320792278522405650501),(475,139101912703165),(480,1135012671898730676),(481,14228742341),(482,76171108344352201986490524),(483,9408897943914652590238),(484,139654889193564),(488,3578961116714783645727),(495,1765453939111059511),(496,60480321019946),(502,14295400551),(513,1135019818925662394),(515,9408897943914652590239),(516,62129588461642),(524,7859218298442515480729),(527,1008911878036561979),(528,119989687873757699518029861),(532,869294245764432020),(533,9445854480807251943593),(543,12175729348854992699467),(547,45084607799346),(548,77378779596215884843425952),(549,1468225710895726663),(552,119860593516741),(556,4899495972),(557,9372026982009962094644),(560,68725181620297),(570,76775645045663053291045066),(571,1148547112294113455),(572,130306356609221),(582,122608969900226),(587,1144046262184312928),(589,959377234703098004),(590,2271867583068813984076555291426840),(591,9408974513353581355098),(594,9298194964216057405525),(598,8892402629446834282655),(602,1135033562820984934),(603,1148547112294006942),(616,932357836096700611),(631,1486240109874995269),(633,53332622811205),(645,495452590436917327),(649,2576143350272859847990536810676254),(651,17114677445),(654,114912388505794),(665,2535541389237231457416395994005534),(668,14698496159),(674,864795043109781656),(686,128649437724714),(695,5030631862445380626379100524970136),(719,1144046262184214612),(720,74961665934849711573115017),(730,56826413176181623748255826),(765,7181082665),(773,139653010940122),(775,139653010940079),(783,314474552046647362073450242092),(788,8486488678785503658037),(790,4543787174429467893747834472808596),(791,72846451614928575923609761),(793,5192893617573409751573961408782527),(807,122060489220291),(809,58829375422499),(820,76170185831508130840084601),(821,698093680531562549),(823,128656282918948),(831,986407079945781434),(840,76775645036628912779280452),(842,90069069184355891866329122),(846,140204712927451),(853,77378373754329416634466457),(863,138554573168874),(864,1071985916682657962),(879,8191340774156578316474),(892,132507192058014),(897,1040442578087477443),(899,1121499673456353443),(900,112161730027669),(901,12483723389),(903,8781505959783715618859),(907,92367097372725),(909,8523382158137434161310),(913,123710025195694),(915,100063678767145),(916,69826572542026),(917,76169411023215540803960858),(918,77077913403060407521378480),(919,9445746397715199697053),(920,846779545894019226),(939,1135019818925662388),(943,1121524415421202592),(950,68725651284013),(953,1153060608599883932),(955,76473450290566917829034137),(962,99740438883837766871400514),(968,633902378027445689815859151030),(969,126458804134087),(995,9408839397118288814255),(996,213859441066002),(997,10994759399378321236002),(998,216058464321554),(999,26374594578),(1000,218257487577106),(1001,220456510832658),(1002,222655534088210),(1003,220457182003228),(1004,224855362748446),(1005,8633932013241286017178),(1006,1148521271623278765),(1007,3252489),(1008,213310356422684),(1009,38388006958741292705030174),(1010,217708402933788),(1011,1153061709319774427),(1012,222656205258780),(1013,122103647846613067556470802),(1014,213860246470686),(1015,9445602264933326889115),(1016,217708537167902),(1017,1884228),(1018,3186987),(1019,72844901930781155104465056),(1021,2367765),(1022,3252501),(1025,2251540603391880423469506143387666),(1026,3186971),(1027,3219739),(1028,1053958874460487732),(1033,3219749),(1034,3252517),(1037,3252519),(1039,3219755),(1040,3219787),(1042,58830784970802),(1048,3219805),(1049,3318091),(1050,1139516821147672730),(1054,3219773),(1055,37479504601416623416770588),(1057,23576414949485369715179550),(1058,8892389109851255054537),(1059,6912581673),(1060,8191340774156913901748),(1061,3219781),(1062,3252549),(1063,3318085),(1065,3187015),(1067,3252551),(1069,3187019),(1070,463906499706937385),(1072,130857655943341),(1077,8670983146620136554655),(1078,1085498367852109997),(1079,1148557009375420629),(1080,1053954476615459010),(1081,4169256927623446454313),(1082,3187055),(1083,7084360464600733802549),(1084,33854018603831621241389086),(1086,65289410719595254227607702),(1087,828761848514101396),(1088,959367887847751827),(1089,8670956115125022998715),(1090,9445854489604955381913),(1111,9298212978621948969053),(1116,851211119455780884),(1122,900812289283104805),(1159,3136239259495308869657),(1169,981894675970039877),(1170,71637525768281353465749659),(1174,103366643802266),(1178,986394981894955163),(1194,1008926177526521949),(1197,574473699137817675431224557704),(1198,116555078336566),(1216,1144050660901961848),(1220,16913268948),(1222,864791196093849657),(1223,864791195288543289),(1224,959377234703327385),(1225,1071986469458452675),(1226,215509513912350),(1227,2877989338365145890834),(1228,31132717844420014532444178),(1229,986402131136774339),(1230,1008922878186094661),(1231,8389140533),(1232,69826370822199),(1233,869299194237984922),(1234,1148538315395580050),(1235,140203504918735),(1236,139104127639708),(1237,1351778),(1238,3136257270044453732370),(1239,2804202360970796040210),(1240,210472778704296257388619669522),(1241,1062978719374139562),(1242,62129588461606),(1243,167680623869980),(1244,216059135492124),(1245,2878034374362090684444),(1246,7379454280955094016037),(1247,1071985916615409820),(1248,1139541013624758459),(1249,3800308533151081578537),(1250,869298094323605652),(1251,122060489056403),(1252,986391685037809818),(1253,8264952076524132671509),(1254,972894627433300004),(1255,140754468577483),(1256,9298240007367009075354),(1257,130305752391836),(1258,9408839397119966609588),(1259,7382851658),(1260,103366240927781),(1261,1139516820946329748),(1262,7382851626),(1263,1071985917487964323),(1264,554655475281256294918944678040),(1265,53882177364018),(1266,112163139592373),(1267,843812),(1268,53881774612516),(1269,382836208453361689),(1270,14647160697073082892357),(1271,140204713017537),(1272,4543794605697329732208646329409672),(1273,495452590436900937),(1274,103912238227547),(1275,69826572509246),(1276,77380144655277889508679840),(1277,69825498669118),(1278,1148524020402397338),(1279,14966317118),(1280,118761551667395),(1281,16711901396),(1282,1148550411164745915),(1283,1139515171880214682),(1284,77380144655278989221634208),(1285,9298240007917838893258),(1286,139653412798532),(1287,8523472958),(1288,9371950397727291392174),(1289,118761551667401),(1290,139104396091548),(1291,14966317166),(1292,8523489359),(1293,46734747705364),(1294,113262516822174),(1295,846776247090651289),(1296,69826572509222),(1297,6912786470),(1298,69826572509254),(1299,69825901346895),(1300,140754468479157),(1301,252231819259576340),(1302,508960090515644448),(1303,869297544769216676),(1304,77380144655278989020307616),(1305,8389140539),(1306,69825901084719),(1307,69825297129527),(1308,69826370871351),(1309,102266796671027),(1310,76473450290568017609162921),(1311,8892344075503443386521),(1312,68010047216050380687458440),(1313,77380661380308926490812592),(1314,16980517057),(1315,6577365065),(1316,9445872496855297253523),(1317,554655173086694864564186710164),(1318,1058449279075852442),(1319,8389402709),(1320,1071985916682657967),(1321,544971292999589924),(1322,292766415063523360),(1323,265743167897444377),(1324,1053941830285353125),(1325,292768064330965014),(1326,62129789739081),(1327,29319329160039565072105505),(1328,4685765759488022167590),(1329,139104932995308),(1330,6577365069),(1331,7181344845),(1332,3136320333084090449948),(1333,100066833408057),(1334,14295400517),(1335,14352008288843187314722),(1336,139104396083425),(1337,2398342472750273544214),(1338,6577299529),(1339,959370086870974617),(1340,77378373745326066475860128),(1341,69826169856038),(1342,62128917127216),(1343,292766415130648598),(1344,8892389092256921264297),(1345,876580),(1346,77078356133920427734638788),(1347,17047617766),(1348,69826572542046),(1349,999919527625449646),(1350,16980475965),(1351,58829576937508),(1352,12818833502),(1353,1787965339506991138),(1354,50583239802953),(1355,62129789476905),(1356,7181344841),(1357,436900847075991577),(1358,252230719546662932),(1359,9298194940031231033412),(1360,828761847171620956),(1361,1053947878404235370),(1362,60480052191267),(1363,9408920464112685326523),(1364,508960090515800137),(1365,495452590436704297),(1366,60480052191273),(1367,3136198723250170396697),(1368,69826572509278),(1369,6912647209),(1370,65289853013548929068187689),(1372,959370086870974611),(1373,292766964819337252),(1374,62129588461638),(1375,9445854494552757969056),(1376,76775645045663053291151562),(1377,123159530414173),(1378,1613922),(1379,69825297080375),(1380,69826169856094),(1381,69826370871355),(1382,24483441382610166218039332),(1383,16040583295),(1384,6912884786),(1385,12818833518),(1386,139104396058812),(1387,508960089911664710),(1388,58337681405927365620785305),(1389,8707921618526691352629),(1390,9445602263833278414911),(1391,544969643463712790),(1392,69520245232831044151689306),(1393,62127776210985),(1394,633902377990606257510164209823),(1395,270248416993779748),(1396,1139543212782231701),(1397,128656686538949),(1398,53881573171253),(1399,9445872513348911407290),(1400,15705358435),(1401,2089080),(1402,6863004037123065208978),(1403,7084401006900703273116),(1404,77380661380308926557708457),(1405,2398342472750273544230),(1406,292766415130648614),(1407,6912909385),(1408,633898146676441619514552549552),(1409,8633941019887496151101),(1410,64079857656638373778096274),(1411,9371950397727291424942),(1412,923343489412317364),(1413,9445872488058130366619),(1414,140754468716763),(1415,128657827389637),(1416,131957302050973),(1417,8228202722262258802772),(1418,14462756321575989264414),(1419,571990141984759834),(1420,1459212463857270820),(1421,167680758104094),(1422,7382818854),(1423,72846562326919315621159088),(1424,1548413),(1425,11476516971),(1426,1058472919582498986),(1427,123156108107928),(1428,1058450378654703779),(1429,69826371133531),(1430,129207516225741),(1431,8389402715),(1433,60755311598650549368701076),(1434,1153058407294771353),(1436,1058450378654703791),(1437,252231819058356271),(1438,22971951976621062603735068),(1439,8389402701),(1440,9445818464106941358256),(1441,1062978718233215141),(1443,12212032834112997130280),(1444,140754468569269),(1445,69825498406943),(1446,69825498374175),(1447,499930348655099951),(1448,140754468823227),(1449,68725651185693),(1450,68725986730013),(1451,140201960456276),(1452,77380587629354282248241298),(1453,8781713157804315213980),(1454,562980743303954461),(1455,1058450378654703789),(1456,132507057873052),(1457,8670956115124821655739),(1458,140754468479163),(1459,132507192090782),(1460,122608164495519),(1461,65289410679062857581273236),(1462,7859195713916340985909),(1463,72846340934452039373889689),(1464,237712598388891330330897981468),(1465,129758144315567),(1466,614091105568215146606508966081),(1467,129207516225743),(1468,69826572542014),(1470,9445872513348911431893),(1471,409874300838453321),(1472,1071985917353828522),(1474,76171182144862936817508547),(1475,1071986469458288813),(1476,8855509141296394911912),(1477,7822257256847622438975),(1478,9372026984762097533151),(1479,864793395251372126),(1480,15705358404),(1481,139653681233988),(1482,1004404981955256466),(1483,846777347407716521),(1484,8855491099960185708638),(1485,1144019870682701883),(1487,122607761555607),(1488,1058468521871622306),(1489,1085498367852232860),(1490,8892402629444485013660),(1491,959374484850303128),(1492,131403384914083),(1493,1008928922883293336),(1494,4464440855001540362265),(1495,819747501359702073),(1496,959372835851509917),(1497,72846562344929316084162736),(1498,1080992568865210410),(1499,122608030015637),(1500,34155733437280435375947804),(1501,279803768318201326599965736985),(1502,8191340774156578226328),(1503,1071985916682657955),(1504,4611978784842518552624),(1505,8560293671679284551816),(1506,279255616248537126),(1507,139653010899039),(1508,35738087759913),(1509,1035948325047058552),(1510,237709877973728782491456970780),(1511,1613931),(1512,1148547112294277307),(1513,170157468450759202952374683545234846318629),(1514,918837140468826260),(1515,13624737989),(1516,1884259),(1517,15435710514),(1518,126458065084500),(1519,1035944468165574706),(1520,50583239802957),(1521,53332018872397),(1522,118761551651016),(1523,2039910),(1524,21104029974469335514477812982061695000),(1525,140754468823233),(1526,69519950026403812748853411),(1527,7181320242),(1528,3468397758508429402131),(1529,25390246315180194898550802),(1530,27505866598602031528951835),(1531,13958232755725798699512176204006490130),(1532,2039862),(1533,38386272807148185243189276),(1534,1916964),(1535,117111478722713),(1536,571989592027619350),(1537,9445854489604955480217),(1538,17114677347),(1539,53332421550100),(1540,9445881505704758984811),(1541,8855491107651666583633),(1542,572015983460802601),(1543,499930348118155272),(1545,9445602264933595480097),(1547,436900847008981065),(1548,2398342472750139326484),(1549,79791760677940109869613080),(1550,15034122365),(1551,53882177216562),(1552,58829979541554),(1553,69825297129531),(1554,14497259541),(1555,218259165700130),(1556,72544183289037726178861150),(1557,436899197338927177),(1558,986402131472122012),(1559,213860716535842),(1560,436899197338689561),(1561,572019281995718711),(1562,68725181472797),(1563,68725986779165),(1564,1769967986112372780),(1565,8855473106448706035808),(1566,572019282264154167),(1567,50033483989069),(1568,16040845439),(1569,900818887225417780),(1572,69826572066863),(1573,4563836969),(1574,128651384201310),(1575,62129789739085),(1576,360328106927792153),(1577,3136239257296285614109),(1578,382838407678042141),(1579,869299194237984938),(1580,1071986469458256035),(1581,1917027),(1582,8855491103255029473344),(1583,8855473088856519852091),(1584,5704851492),(1585,8191340691134322532402),(1586,8892389109849510027427),(1587,69825498677327),(1588,1769969082939154453),(1589,33852911673072115048087580),(1590,50583239565331),(1591,1967604204936899590316472741904412),(1592,240186060172929849473211006996),(1594,4612118408527071477825),(1595,9371810782839703584831),(1596,752701396169895883961522225160),(1597,69826572148783),(1598,102266125508775),(1599,14315105791298295660616),(1600,216059739791394),(1602,128657893621796),(1603,8634085102639039438944),(1604,181974409265182),(1605,8855473082259450224692),(1606,128654940856372),(1607,869298094457921700),(1608,698225386124081004004965048341),(1609,13624737991),(1610,69826169856062),(1611,9187383865151929393300),(1612,16710942774),(1613,8389091381),(1614,29017651170518961221894172),(1615,4169256928723025199151),(1616,8855473099851636269140),(1617,3578961118364319547417),(1619,123159329726664),(1620,8389091373),(1621,1769983378134097948),(1622,7859159740101682217107),(1623,1765480878152605755),(1624,72544293987516567415898292),(1625,572025879736836155),(1626,1342130966160039973),(1627,737844302235972945069583220773),(1628,139104395993276),(1629,77379554359468630784540825),(1630,77380144857966262831554733),(1631,810733705035440277),(1632,423388948615307290),(1633,633898145421887363423929630876),(1634,8892344072205176938656),(1635,69826371084367),(1636,14497259589),(1637,69825901322319),(1638,71333560148283137287602345),(1639,252231819058339862),(1640,4685981961960439955546),(1641,1765463285496799278),(1642,869297544567750809),(1643,562982392772861972),(1644,5503361059),(1645,139104395993269),(1646,8389042221),(1647,1459212463790161989),(1648,77379554463061318086918296),(1649,71032472549158379721228440),(1650,32989107363876),(1651,8744810636617775857818),(1652,9445602264932790018197),(1653,104466155413658),(1654,1067456478330593434),(1655,83419460514522278003908626),(1656,126457663250629),(1657,72846340934460285912662152),(1659,1153060606049755323),(1660,140754468511931),(1661,67706930267851450950811686),(1662,140754468577477),(1663,139101912670389),(1664,75264524574546076341141640),(1666,138554371817629),(1667,959370087072440473),(1668,7181082669),(1669,7084410014100092207259),(1670,14698537114),(1672,3136257265096450080786),(1673,5704851476),(1674,26106159122),(1675,14314907612571175788578),(1676,594281344819634416248291901576),(1677,6577102889),(1678,28110661563311823107014692),(1679,445903097857089556),(1680,382851051658977300),(1681,1148550411030372527),(1682,571987942693027887),(1683,292764765661839405),(1684,869295345141883030),(1685,139103321989308),(1686,71939609532131683140452521),(1687,4169256925424154722351),(1688,815247751231381667),(1689,69826371133519),(1690,69826572460111),(1692,4464494904794943995929),(1693,1139516821349032106),(1694,122060489056415),(1695,131407344656581),(1696,22971952030670855738851356),(1697,1486237360290619461),(1698,999919521383669863),(1699,8389304397),(1700,2287648496959042609177),(1701,4685725226541284319257),(1702,8389451853),(1703,68724644552745),(1704,571987942693027871),(1705,4685896383120481574938),(1706,1751970081485447198),(1707,9187564034978299257016),(1708,4685905389768638054430),(1709,579413671530262612657850040474),(1710,9408897943914652590254),(1711,9372022455321329320094),(1712,495452590437032015),(1713,1058450378587496602),(1714,292768064398008357),(1715,2398355983549021437997),(1717,68725584338964),(1718,68725584339004),(1719,50583239802947),(1720,1139513522209980564),(1721,831929559901820997195992203296),(1722,126455917600820),(1723,53881774465043),(1724,292766964886396967),(1725,270246767524896803),(1726,83419017873729301931819029),(1727,8634112159975696490590),(1728,131406539481295),(1729,1153060609002545301),(1730,77380144857966264442429647),(1731,508946894698184713),(1732,3136275286093304504340),(1733,64080005230593712703373458),(1734,562999986905301060),(1735,69825095778335),(1736,68725584134173),(1737,68725584175133),(1738,10403119255),(1739,8389140525),(1740,831929559864841930209755471897),(1741,1062978720179380399),(1742,1121528812863496361),(1743,9187564039926101582008),(1744,436900847075991583),(1745,7121298996997744017558),(1746,30789882634260),(1747,3800371589042483200018),(1748,2804202359321729925138),(1749,139103993340097),(1750,72846304040963891955007624),(1751,140204713017569),(1752,10847144907794861588519),(1753,544968543952085028),(1754,8486367067301645451320),(1755,1080994218401947820),(1756,851282594758877330),(1757,4464548950739855573017),(1758,1080969476370210990),(1759,932356736383549611),(1760,8855491103258720591966),(1761,7859218306689590853778),(1762,130305551278274),(1763,34155032438498081972142108),(1764,128658296160306),(1765,102265051635863),(1766,851279295821291666),(1767,436900846606229533),(1768,292768064330965030),(1769,56630352207925),(1770,8043739782374401204373),(1771,8892344072204908503200),(1772,9445818456959444754633),(1773,140754468823221),(1774,140754468872379),(1775,53881573171235),(1777,1067465274222354596),(1778,112162871140533),(1779,918837140670292132),(1780,1062978718233223331),(1781,1139515171880214698),(1782,77380144857966264442167465),(1783,6863008519275973943350),(1784,23576045938032805247467550),(1785,70126184012814281074090120),(1786,118761551470745),(1787,65288783480752204265234568),(1788,4706088535477877643381044008992904),(1789,120410080764051),(1790,8389353557),(1791,8389353549),(1792,1148531167496462494),(1793,140204712927420),(1794,6577430605),(1795,129207516225731),(1796,572019282264203323),(1797,7584079951),(1798,69825901109295),(1799,68727060938797),(1800,69826572116015),(1801,68725181423645),(1802,68725181521949),(1803,837759151493054619),(1805,7859195713916340969522),(1807,562985691710423069),(1808,140754468872427),(1809,572010485097439287),(1811,101167217483874),(1812,101167217483883),(1813,69825297129503),(1814,69825498456095),(1815,11216124833512066236456),(1816,116561924382917),(1817,878300893853974677),(1818,843844),(1819,959372836119945369),(1820,139104060186805),(1821,8523669551),(1822,319523),(1823,7822248249101296885912),(1824,1751943140833026114),(1825,1319597576605458498),(1826,76171182144862937220243660),(1827,140204712665269),(1828,117111478526105),(1829,1071986469458370723),(1830,139104060137653),(1831,58337681405931763935813792),(1832,9187564043775398912153),(1833,571992890495377446),(1834,64080005230591513277464722),(1835,959366237774971033),(1836,69825901371471),(1837,382838957366747161),(1838,878304192523108507),(1839,810737553594581141),(1840,101167216959509),(1841,571989592027619366),(1842,481941790480883767),(1843,16107167847),(1844,2039934),(1845,1080956278068961333),(1846,15435915332),(1847,131405465313438),(1848,72845197051658138817970329),(1849,70125113998057619821199513),(1850,140204713009345),(1851,574473699432992604957456220296),(1852,9298023808193998979221),(1853,1035930180957216870),(1854,131956429430987),(1855,1144042962441273470),(1856,837768498012176421),(1857,7600900822769125843102),(1859,9445881516151193452734),(1860,106115020071065),(1861,918840439003750548),(1862,855786745148817573),(1863,1004412131129745566),(1864,122060488425579),(1865,70126220762172394527023240),(1866,76775645018617813073838207),(1867,864793395117137981),(1868,1144046262183952436),(1869,1013423178809458849),(1870,873787398823288983),(1871,4464575983332937392181),(1872,101716705083529),(1873,140201558548671),(1874,77380144848943669944123561),(1875,101167217778845),(1876,4612194960923569881133),(1877,88255385108873683681992741),(1878,58829375496247),(1879,105557344608311),(1881,8080592741425252499626),(1882,14698406047),(1883,864779649745617045),(1884,117111613096084),(1885,1139542662825083037),(1886,1139516820879220884),(1887,139104932946113),(1888,860289794953273506),(1889,7969853728537095381128),(1890,8707921659766498492578),(1891,1013427027838517396),(1892,999919526887129244),(1893,1139541563380416668),(1894,414377900465627165),(1895,1067454278904684692),(1896,14499604766029345603637),(1897,140202699612334),(1898,18777434771310937384439321413005049874),(1899,9335137999664885350570),(1900,1085494517682479270),(1901,6912647213),(1902,31132976175410885589000222),(1903,1917125),(1905,38387527320874626991898654),(1906,68725986828317),(1907,105564391546937),(1908,139104395993275),(1909,614082641869839596455638401188),(1910,140204713058491),(1911,264946674347497482404600463388),(1912,76473265913203121821540508),(1913,139101912670395),(1914,112163139592379),(1915,65893504672012992762839186),(1917,58830784684073),(1918,69826572410959),(1919,140754468872373),(1920,846777897163497635),(1921,126452360945775),(1922,131956831412335),(1923,8633941001195530043449),(1924,864791194214801465),(1925,1139539911093215405),(1926,959378334483194011),(1927,1058467972921122988),(1928,131956831281259),(1929,64382827035356422594650261),(1930,918840439003775129),(1931,1067459227311104173),(1932,72846562344937562890952873),(1933,56826302738952798155849876),(1934,123709353566356),(1935,1080961229026295973),(1936,9445881514500852031647),(1937,9408924972110560370878),(1938,131956831248458),(1939,633898146676441610717519790248),(1940,11476992165),(1941,9445818463005819003055),(1942,1058448727910678691),(1943,869298094726373530),(1944,179775251775516),(1945,9371954865034578108441),(1946,999919526350282923),(1947,58337459986447837324140680),(1948,1157548814259364036),(1949,117111142949015),(1951,123709353992393),(1952,986401580642582683),(1953,140204713058485),(1954,70125519893996081396629640),(1955,6936804533563641110676),(1956,8560212598639050645640),(1957,14630428755),(1958,8892402629445357707420),(1959,128657558904986),(1960,72846303896839356083912840),(1961,77378373727311667630825632),(1962,130304208838818),(1963,9335115465171859439803),(1964,7527118359970660556956),(1965,8892402629446632571036),(1966,986391134141128853),(1967,29017651170518961557438492),(1968,441390150434840597),(1969,128654940602420),(1970,138554169589828),(1972,8560081976653508829221),(1973,126452360896574),(1975,139104060276923),(1976,1916996),(1977,1080992568865448030),(1978,7181205540),(1979,64080005230591513344573586),(1980,128658296045604),(1981,128658296840260),(1982,138554169589796),(1983,76776124715054914449703099),(1984,1351748),(1985,1144028117624897718),(1986,9408767322481753350302),(1987,8633941017688204460089),(1988,1053968770869780564),(1989,60480321019942),(1990,77077507286426321207722147),(1991,508967237542731869),(1993,596759038692803501859083255964),(1994,14646949005897947717666),(1995,39549320105166630940858935885182746805),(1997,508965588677697577),(1998,8634085116382598930465),(1999,1085480772847411358),(2000,1080994217730908366),(2001,1144052858851328126),(2002,129758144225455),(2003,131956831412286),(2004,8892344068356080902325),(2005,140201558532283),(2006,1144042963178389566),(2007,70730646904592900950057044),(2008,860290344910356643),(2011,102265185853589),(2012,815237854552834195),(2013,75263934175138629668774024),(2014,614076294640320205283031974036),(2015,111613651992722),(2016,918840439003709588),(2017,846776247090618516),(2020,106663500767381),(2021,113263121064133),(2022,72846562344933715607232688),(2023,918833841128644764),(2024,8486340043503917580344),(2025,8855473085557985108026),(2026,1053968768857079935),(2027,986391134409572499),(2028,999919527021469858),(2029,9335110950575706284185),(2031,76169411023215539998654567),(2032,106663836426386),(2033,34156213039132047025881116),(2034,623996741687014832859635843196),(2035,873787398487720084),(2036,873803341943267476),(2037,463921344858726428),(2038,1144037463138140328),(2039,824258248618221716),(2040,824258248953856148),(2041,64080005239605309669081234),(2042,76775644937549720843518036),(2043,4464575970687882510377),(2044,1148547112294269115),(2045,122060489220301),(2050,1121502422705283220),(2051,1080992568865448047),(2052,9371999958215322099796),(2053,105565599989885),(2056,8633941019887630368831),(2057,8301940156211544694937),(2059,128655074820150),(2062,1035948324577435847),(2063,120410080755861),(2064,1080990367292055616),(2065,1144042962709815422),(2066,7859231816388424515733),(2067,8892344072204908503199),(2068,8781713157804248031390),(2070,846777897163530409),(2071,129207717552335),(2072,72846082535912671397879968),(2073,1148547663123570861),(2074,1144046262788341919),(2075,38387195153366215794343964),(2076,139653681111143),(2077,71939794188732401953521810),(2078,76775645059171102991540426),(2080,1058448727709048926),(2081,8855473085561676226654),(2082,4706088536082561941140490478174344),(2083,846777347407683748),(2084,102263104741439),(2086,118761551274137),(2087,8634031051746929598548),(2088,1144030867007455301),(2090,105565599555694),(2091,633893310419657238951633584304),(2092,869298094323605668),(2093,8486367067297953923135),(2094,9298167936026860560442),(2095,918840439003750564),(2096,8634112159975964926046),(2097,128658296528990),(2098,123709353795737),(2099,7379562422875380580415),(2100,131955422748872),(2101,7084387492799728959540),(2103,138553499222109),(2104,8634085149369223168093),(2105,977384485380456601),(2106,76775275912596254239293566),(2107,113811936993429),(2108,1053962722549907605),(2109,2064573),(2110,959372836052836505),(2112,8486367065098930667583),(2113,481941790480850997),(2114,819747498339254325),(2115,842268249215500451),(2116,8523323606392395554974),(2117,572019282264465481),(2118,9445818463006825767088),(2121,999919527021469868),(2122,4464494904795078238233),(2124,9408924974858399916207),(2125,8634112146777865838632),(2126,71938096822548198619160739),(2128,136904298897604),(2129,8707921659766699942043),(2130,855787295844212909),(2131,855787295844212911),(2133,954862088324022309),(2134,7822239208911122407465),(2135,508965588677959753),(2137,1135030265628328116),(2138,77380144655277889911382176),(2139,128654941421636),(2140,8265096208206829166646),(2142,139104932995259),(2143,2064476),(2144,7527140881267734954138),(2145,788225053955530915),(2146,71938096881094993976311974),(2148,7822239234750920949799),(2151,123709756498079),(2152,9298023808193998921884),(2153,1035932929870848162),(2154,8633923006041897058458),(2155,986399931912011934),(2156,1080980472224153698),(2157,9150593983987880329397),(2158,633898146602654634422681567400),(2159,1787965339641208866),(2160,1062978717293699247),(2161,1121528811856863385),(2162,999919526887252140),(2164,128658296528958),(2165,77380661380311125581226160),(2166,8265096218102433816648),(2168,1008922878186332232),(2169,999919526350258338),(2170,1080992568865447998),(2172,70124486763723117825433736),(2173,918840439406518426),(2174,810731503931039785),(2176,117111143178397),(2177,999919527491109011),(2178,873798943896707223),(2179,1747465381138309164),(2180,16913006772),(2181,8855274924975357558894),(2182,8855491120852114456682),(2183,7822284280644410130516),(2184,117111143178387),(2185,756688308402659385),(2186,986401031960412306),(2187,1085491219281576092),(2188,120403906093151),(2189,123709353959620),(2190,1035933479492100198),(2191,138554573168797),(2192,1135006073419169890),(2193,869298094726373546),(2194,1058467972920918162),(2195,178675740147740),(2196,72846082535912671397879967),(2198,105563922063512),(2199,1053941280126353506),(2200,72846082585455016682102953),(2202,139104396075233),(2203,314474552489445781036144640044),(2204,14227923017),(2205,77379554359467530467483801),(2206,1053968769259864245),(2207,864793395251372142),(2208,8670897559533371244698),(2209,55617340003330373889319048),(2210,3800466178930725363737),(2211,139104060276917),(2214,8634062623128440471701),(2215,463917494420340754),(2217,3136320327037581959197),(2218,986405429940093114),(2220,10625756950164750401559),(2221,7584145455),(2222,1085491219281592478),(2224,1135030265628328122)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2440891 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c01389d12051 0x16442c383851b86 0x94c8194ab78afe 0xa745d5802d0872) (w 0x15bc55b81e500ee 0x2a1430486070e92 0x138c008857f0b22 0x407c3c98e7d09b6)) (q (w 0x1c143a78aa70b0e 0x3b4c3cb878d01d6 0x1b1c271903a80ef 0x2a1601480271416) (w 0xec007821b2185 0x3ac00887490ade 0x1e4c01686090c0e 0x407c27184db1cfa))) (q (q (w 0x2ffc88091110b0e 0x3ac008874f00ee 0x15be4ea8077954e 0x1e4e01a847701e1) (w 0x3e5c3648b1d0969 0x6ac0f98de3228e 0x3e340c3905f097a 0x67c10f81f50926)) (q (w 0x1e4c7a0800f0e9e 0x15bc8809111005a 0x16fc2e084db1cfa 0x3ac00889a71c0e) (w 0x2f446ae407780ee 0x1d3c22b87f28adf 0xb4a03bc0770fe7 0x11dc2b74aa7984a)))) (q (q (q (w 0x94c1288ab88adf 0x1c145428792956f 0x12d23c9c03b006a 0x18ec3d384b59c6a) (w 0x1e4c203812f0e9e 0x269c2c4911b08ae 0x17fc00881fd0b82 0x160a075c0eb00ee)) (q (w 0x17042c480eb009e 0x1de03b85ff0022 0x246444d831719ad 0x19a44698903130e) (w 0xa841fd8ce881d7 0x44449680eb0f4a 0x161c2c880551b9a 0x443a4857f1b86))) (q (q (w 0x181c01d807710de 0x1da454f40eb8c12 0x43440c590890382 0x3e14073822306f2) (w 0x1824303886f080a 0x3d3c03b86fd08ae 0x1cac71a911c8317 0x21bc0c5874f0ea2)) (q (w 0x11b4007807708ae 0x3ac7a780d10022 0x1b1478b867e8317 0x40439e87370956) (w 0x1d3c3d282a107f6 0x11c443787490316 0x1bf40758b0f0022 0x1824303803b00ee))))) (q (q (q (q (w 0x62e202849e81d7 0x62c0fec14712a1 0x62e03b886f0b4e 0xfec21d82db0871) (w 0x161c0c587a50542 0x444c8816b00ee 0x3b4c07591010c12 0x67484c83528317)) (q (w 0x2bd468282e10956 0x1d445ca8db90cfe 0x21bc3a48f4f17fe 0x9cc83c8b0f00ee) (w 0x44238846d001e 0x62c07586070c12 0x3ae30486070076 0x154c27e90990ead))) (q (q (w 0x37ec202837109ce 0x1dc437801101de 0x21bc0fe418b8016 0x182401d818b00ee) (w 0x4552111c60701d6 0xa840808b4109ce 0x62c111874f0f4a 0xec37e800b0e92)) (q (w 0x1dc303860901d6 0x4482111c0eb2222 0x12c43964273a016 0x2c3c37e867f0956) (w 0x394016829b0316 0x4411184711e9e 0x181c30480eb0076 0x19ec080418b80ee)))) (q (q (q (w 0xa6c55b8bb285b7 0x37ec33f80e5005a 0x2c3c0c584711e9e 0x3ac01d86fd0446) (w 0x4403b86070c12 0x9920c5c9d501d7 0x62a111c0770f4a 0xa9c362418b8a2e)) (q (w 0x2bac2a68a430e6a 0x3792132c7a51a7e 0x1f1c14f909d222a 0x407425e43179e6a) (w 0xc5c6f2801b0aa6 0x1dc3a7803b0f8e 0x448888bff0b7e 0x3b470085c101da))) (q (q (w 0x3e5441143178b82 0x1a6c37082131506 0x76c4a589491d22 0xb40b9801b0466) (w 0x1d3c291800f097a 0xc5c2a6864f09a6 0x1d2403b82db180a 0x2ffc2df84c5058e)) (q (w 0xd5400891012222 0x21bc0fe80eb0316 0x3d040fe431780ee 0x21bc18b86fd0df6) (w 0xc5e07585c100ee 0x15f426081f3210d 0x67c17282df1dd6 0x3f6484987511bca)))))) (q (q (q (q (q (w 0x1dc2a6847105b6 0x16fc18b8aeb0a46 0x1d240c5801101d6 0xa940048df883e7) (w 0x3c601680f10342 0x3947df819d15e9 0x2bac01c803701e2 0xb844408db881e3)) (q (w 0x1d243a880f106a6 0xdc008847100ee 0x12cc3a7907915d6 0xc5c0f990790b06) (w 0xb6c2df85c117fe 0x3ac3a4801100ee 0x1c944ad40f18316 0x10e486b801b0df6))) (q (q (w 0x3b43fb8f230f32 0x1e9469183f5073e 0x7ce008899100ee 0x1cfc25e82a90035) (w 0xc5e2a984fd203a 0x1bd418b89e51985 0x2c9c0f982230dbe 0x1d2416d85bf0b82)) (q (w 0x440c589912202 0x3ac03b80f10f4a 0x11c413285be8317 0xb6c07580f10316) (w 0x1dc43780110e92 0x10e405b843481d7 0x181c1e380ea81e3 0x394656418b8c12)))) (q (q (q (w 0x62c3a481e481cb 0xb414d873683cb 0x12bc10341f396c2 0x9cc57c829f0382) (w 0x1d3c00789490c86 0x18240b7834f01ca 0x62c1e081e508da 0x1e340f9875110de)) (q (w 0x44422874905b6 0x392403b80eb0dde 0x2114377878d03e6 0x443a482db01d6) (w 0x3f92072ced300ee 0xd4c3a782e11642 0x44042c184ab15f2 0x1e343a881f30102))) (q (q (w 0x2114377886f17fe 0x1d24008807705b6 0x3b4c075847701ca 0x161c255858281cb) (w 0xfec0f9873d19d2 0x4442286ef0542 0x39401d80770f4a 0xb6c07586070c12)) (q (w 0x3963a4801100ee 0x3ac23b803503de 0x11dc22b84b482df 0x394075874f1a46) (w 0x12dc0b7807710de 0x39403b86ef095a 0x1e8c6ec40e581d6 0x4403b80e50bfe))))) (q (q (q (q (w 0x1dd465887708023 0x232c2fd88b080ef 0x39043f040e592ca 0x2af43898dcf0a6e) (w 0x25244a38f11121a 0x29c6848a6708be 0x5be141870e81d7 0x23ea0c5c7150d32)) (q (w 0xa2c79841c199f6 0x117c29b87150902 0x373c55e8713189e 0x3c444868f71215e) (w 0x24cc4a3894b129a 0x1d3c00885eb1292 0x7be3a7824a83cb 0x23dc4638bc91155))) (q (q (w 0x3a0454741f39216 0x2322111c8ff11ea 0x7cc111890d10ee 0x28140f241f38022) (w 0xa7c0f942238022 0x1bf4303879d1602 0x88c0f2874f0202 0x14ca0f9c0112166)) (q (w 0x1dac30e83930292 0x2434490906f12a2 0x3d0c12b85eb128e 0x7ce00881e503e6) (w 0x252c4a8864b15c1 0x23cc57688c284cb 0x374414f8f6884e7 0x2244456801914a6)))) (q (q (q (w 0xdec1e68d391fee 0x1d4446488e11476 0x23e448689491e86 0x2f2c8b080111266) (w 0x1d3c08081f30446 0x7963a481e50022 0x1da431083791825 0x14dc5a3878483e7)) (q (w 0x1c541f081dd046e 0x3dc4541871308be 0x169c4a68f11136a 0x25240f2841104ae) (w 0x24cc4a589470e9e 0x14c40f942238022 0xa8408089510e7a 0x88c52286fd0f4a))) (q (q (w 0x7941fd85eb128e 0x79600881ef0e9e 0x7c20f7c0111265 0x279c71a8d6509e6) (w 0x21745e281b71d3e 0x23846e7830d079a 0x2f2c47c8949128e 0x442f581e508ee)) (q (w 0x1d3c0f78751121a 0x7cc73a898883e7 0x181c01d81e50022 0xa3460d41e58c12) (w 0x88e1be89b883e7 0x371c4dc837d0825 0xa7e73e8f448537 0x1f1a16dc79d1619))))))) (q (q (q (q (q (q (w 0x204c0cc43178756 0xf061d287c6869f 0x31b21e3cfb70b81 0x1c4c8a780eb0c2e) (w 0x3ae1598c531532 0x24344a688e11e22 0x251c23b894b1192 0x7bc3a782db0532)) (q (w 0x79418b83c1131a 0x99414c43178ea2 0x11dc3a78405062e 0x14243c242658b4e) (w 0x25347888f250e26 0x1d1c2b187d110be 0x238415d8aa51aee 0x24cc3258f110b4e))) (q (q (w 0x1d444a4894b0022 0xc5e13288f90e9e 0x23ec47283cd1221 0x3a7c21087e48783) (w 0x38d432c84671aca 0xe41128ecb01f2 0xf34321830d006a 0xa5c26d9102880f)) (q (w 0x2c3214bc7050b7e 0x168425c44218f1e 0x11de1e18e7d053e 0x3fdc4568421052d) (w 0xbbc20391250356 0x252418683cd0576 0x39d4486875111c2 0x443a7893311f2)))) (q (q (q (w 0x99416d83170e0a 0xe04631426583ca 0x441328988852f 0x1546b8426595e6) (w 0x84c34d42db8312 0x101e3678712862f 0x108647f83cd11d1 0x1c5224fc1b91639)) (q (w 0xc3407544ab8516 0x25244a380111266 0x3ae48687111e22 0x2a6422f8e430349) (w 0x69655e8f711506 0x2524545850701d6 0x9940f2893311c2 0xc22075c74f0022))) (q (q (w 0xf343258ff7154a 0x3c444a48e9f0576 0x24cc47c88e1121a 0x1c443a7801101d6) (w 0x299c53440eb9296 0x2bec5768d67036e 0x314c77688f9079a 0xc3432588c90566)) (q (w 0x253448689491e86 0x1d3c008893311c2 0x3ae4a7894b01d6 0x3aa116c2430459) (w 0x1e845b240eb8ea2 0x31546bb89ac8613 0x23e40d28a83060e 0x23844a589491ee2))))) (q (q (q (q (w 0x2b9401d85071266 0x1d443d082650e22 0x3ac1848bcb15e2 0x25320d2c74f0022) (w 0x3ae07581a5148a 0x69647083071191 0x39cc132c18103b1 0x440758988895b)) (q (w 0x12be3a78bca81d7 0x2972259c56f01d5 0x16fa25acad70cc6 0x124c25a892108ee) (w 0xf3457d8fd11c0e 0x24cc73a890d061a 0x25240fa88f90576 0x4417a894d0e9e))) (q (q (w 0x3ac259894711c2 0x3ac5bb875103ca 0x6140e840eb83ca 0x7963d28e86830b) (w 0x262224fc6d7093d 0x1d9a075c01101d6 0x12ba25acca9220e 0x3ae00884b301d6)) (q (w 0x12be482905d0ecd 0x3aa259c7671281 0x56c35540eb8e92 0x1b2c325818a896f) (w 0x6ac4ba897d1306 0x25f44ba8983136a 0x1e8c3cf874f080a 0x864862418b81d6)))) (q (q (q (w 0x3a0c00790e50fba 0x3ac2ff80350072 0x2c841b74219880a 0x62410c82750a2f) (w 0x271c57884050cb2 0x62c075874f0bfe 0x1e7c3d381fd0f16 0x28cc481418b81d6)) (q (w 0x8663f380ea83fb 0x2544291c69d01d5 0x1e6413c85168a67 0x14cc07585ff080a) (w 0x17fc6a242798316 0x1d3c4a4840581d6 0xfec60445179296 0x62c2998279028e))) (q (q (w 0x2a8a0c5c0eb0bfe 0x145c0c589791a46 0x14cc13c80eb0bfe 0x3ac2ff8d3c8317) (w 0x62c2ff8a8a84f3 0x31d4571451781d6 0x2a640538bd30adf 0x1d9c3b486451506)) (q (w 0x24cc486894d133e 0x1e8c00886150b4e 0x141c1aa80eb0f4e 0x145e4a585330a2e) (w 0x145c07587a7028d 0xc9c44545178a66 0x17fc6c045a1914e 0x41cc0b4460781d6)))))) (q (q (q (q (q (w 0x3acc31e8637033e 0xdb4466851b09a6 0x170420285bf01ce 0x3f5c4d286070f32) (w 0x17fc4cf876906f2 0xec208827901d6 0x1e621b6c2790e9e 0xdb448683f51b02)) (q (w 0x3ac2ff82790076 0x17040878c2c86db 0x1cf4126863d0b7e 0x4042a786fb0e6a) (w 0xec4a680eb0bfe 0x145c1b6874f04f2 0x4064a5818b0a66 0x10443cc8d0b0b81))) (q (q (w 0x3a4213cc0eb0bfe 0x9e436480eb0bfe 0x40428b818b0ea2 0x222472d88c084f3) (w 0x22441bc909486db 0x28c425b84391192 0xff400889330552 0x101601d80eb02be)) (q (w 0x1b242028aab1159 0x24343258ae51e42 0x1d3c01d894911c2 0x145c0c582790ea2) (w 0xf1c170418b9296 0x9e601b80eb0bfe 0xf1e37d86330f31 0x40447c811f0a65)))) (q (q (q (w 0x22b419b8278880b 0x3c443858aab13ca 0x192c0808ffb0a66 0x23840c5874f1292) (w 0x3ac2ff84050ea2 0x1d3c0fa8405078e 0x3ac2ff85170316 0x4064a7894b0202)) (q (w 0x62e46d8a3311b1 0xd840bd804504b1 0x2bec5398e1f06be 0x23e41c083cd1952) (w 0xaec47c41f5861a 0x25440c5890d03ea 0x3fe42d3818b8d26 0x40407587a70f3e))) (q (q (w 0x7d608089a70ea2 0xea12ccff911f1 0x1d440c580151e42 0x17fc2d38ff90a46) (w 0x2140a0427981d6 0xce47c689b31f92 0x924120824d0852 0x279421c84370546)) (q (w 0x57c00a874f0022 0x92607585ff10d6 0x20143fa8c9106c9 0x2a941c382d31c26) (w 0x23840d288c9096a 0x47436486930b4e 0x8cc1248e7b1476 0x1e540f7803b10d6))))) (q (q (q (q (w 0x2cb400a825904f2 0x3fe42d385330316 0x3ac2ff874f0ea2 0x62e08081f50a46) (w 0x7be35a8b870e6d 0x3ac2ff8b770315 0x3fe4080418b8202 0x966185889a83eb)) (q (w 0x24644c381f503f9 0x62c07587a70f3e 0x24641e6829683fb 0x23b448182bb130e) (w 0x7f410c81f50ea2 0x8660c580eb0bfe 0x3a8c00a82490075 0x7d431488d3165a))) (q (q (w 0x4040fe874f0022 0x8640c580eb0bfe 0x3ac2ff810116ee 0x2e644bf40118e92) (w 0x3ae2848696802b 0x442f58c4d12a5 0x4841784101929a 0x326c45f41218246)) (q (w 0x1c743bc412391b2 0x944016418b8eea 0x7d61708de70102 0x1d1c3f28c271939) (w 0x1da470282c90732 0x63c68486450ece 0x15c16a41fd9506 0x3d2202bc31f0572)))) (q (q (q (w 0x56c5994219890e 0x25544a842498122 0xa5e0088279a17e 0x24c185c5970eaa) (w 0x2cd420c80c516d6 0x276c00c842f085a 0xc2a1b2c34305c2 0x10640628b6b05f6)) (q (w 0xd0c4ed8019192e 0xe1e005809e8617 0x9f45a08d190926 0xf1e17d81d90072) (w 0x19d401d85470981 0x6405983c70392 0x1e0c1f184ae878f 0x12f42f58457202e))) (q (q (w 0x2d0423b85470a5e 0x19d44a9803b137e 0x1d3c3a981c90ce6 0x2cd41d8839f18fa) (w 0xf1c1d9862d13b6 0x59c0ad82e10862 0x3a2c171819d03d2 0x3dc2202c0190686)) (q (w 0x115c1e185031d8a 0x167c5278f7c8853 0x14ac4df8b41092e 0x1d442a38429097a) (w 0x10a663e81d90076 0x1d54008860d0f31 0x10a401c81c704fa 0x2cd41e3862d080a)))))))) (q (q (q (q (q (q (q (w 0x59c0ad841d0862 0xe7c74589db0032 0x62417083b30762 0xd0c17181e9033a) (w 0x12f42818bb284fb 0xec21d85470f7a 0x3d240078249081e 0x1d3c0e486730cea)) (q (w 0x2dac17d85970616 0x7a413e8c97018a 0xe7c74589db0032 0xd0c171819d05c2) (w 0x12f437f8ede8493 0x9f624485470cee 0xec0488219001d 0xb8c0ce8e8b04fa))) (q (q (w 0x81c21680c5053a 0xd0c17080190492 0x1b2438a894c8433 0x25409e87550f32) (w 0x1d441b2809e84fb 0x10bc59a821904fa 0x31414182a90836 0xb841248207085a)) (q (w 0x3d2217dc0190686 0x1d54049800f090a 0x86413e803b05f6 0x10bc2168b35018a) (w 0xa0c154829d0836 0x3a2c0ce8249040e 0xd0c00c82e105c6 0x6740e182048127)))) (q (q (q (w 0xb2124c09f0433 0x13fc13ec9e51e8e 0x2dac26084bf02c2 0x10ca17dc3430032) (w 0xd414e8207143a 0xbe40ec430b8072 0xbe618582070866 0xd964aa85c912bd)) (q (w 0x2c454386870125 0x10161a189da878f 0x1daa20dc0b10125 0x165c20ec95112aa) (w 0xde41e380110b22 0x2c41a182e1076a 0x2c4340841a8163 0xf1e2a384bc8163))) (q (q (w 0xa74103441b8912 0x393c01644298392 0x12fc27f842f93ca 0x2dac243807b0982) (w 0x24409d815b001e 0xd0c00c8e930162 0x1d4c04f44778d02 0xec24482fb00e2)) (q (w 0x64340842908ee 0xbe217dc0b10686 0x11ac4f2802d0546 0xa7487c42f99f92) (w 0x12fc242803b013e 0x2bc1248fc905f2 0xd0c00c807100f6 0x27e04982fb0162))))) (q (q (q (q (w 0x140409a877904f1 0xb74229802d0aa2 0xbe413784bf0342 0x6401b8df31f92) (w 0x1ec20c82fb012a 0xd0c04f815b16d6 0x3473b42498162 0xdc0ad84190492)) (q (w 0xbec0588019013e 0x9261bc841c813f 0xbe60ce83b51eed 0x1d9a20cc5510c71) (w 0x395220ec96b12aa 0xbe41e181350492 0x3d2c1b285748493 0xf0e20e893306cb))) (q (q (w 0x92425d8e7d026a 0x4f434382f90832 0xf0a124c13b085e 0x140427c81351c72) (w 0x3f2423584bb0aa2 0x4ec21780550492 0x10cc0fb8f768493 0x18e409a83c3076a)) (q (w 0x124c229813b027a 0x15403d8249094e 0xdc048815b16d6 0xbec05883430032) (w 0x4402e4091813e 0x2bc4ed8278826b 0x640488df702ce 0x1a2409a80b10686)))) (q (q (q (w 0x2465ff82fb013e 0x1a1c17d8751150d 0xb2048c09f0122 0x5845b5409f82b2) (w 0x2c61a1807b015f 0x1a1c2a38fa10ef1 0x92623584bf0976 0x9261248d8b0059)) (q (w 0xbe400783b51482 0x32c038807f0162 0xbee00c83430122 0x3c43d087ad0ea9) (w 0x34a414e8487076a 0x3c0ad84850076 0x1c403f80b105f2 0x21f400c83430196))) (q (q (w 0x2a0c00a40f18122 0x7fc3b98189002b 0x287421383f1178e 0xed452080f107f6) (w 0x121401d8d29053a 0xbe4007887d02b6 0x32c038807f0162 0x3c604880190686)) (q (w 0x3b2402e81a104dd 0x28f202ec0110636 0x1740788e7104f6 0x121401d829d1a52) (w 0x56c52082fb090e 0xbe400783b510fa 0x32c038807f0162 0x17600c83430122)))))) (q (q (q (q (q (w 0x3c630680110c21 0x3c02e8249090a 0x2c452083b505f2 0xd0c065807100fe) (w 0x24443e815b0032 0x67479b803a80bb 0x6452080f08493 0x9be048887d02b6)) (q (w 0xd9430e89551281 0x1a043448135083a 0x29042f5826f1786 0xd0c065807f00aa) (w 0x24443e81430032 0x290413c426f80ba 0x641a180cb00fe 0x39ca17dc05d0122))) (q (q (w 0xb41b2c1a10546 0x1a0424484c10a8e 0xb220ec0b10032 0x3c0d084851e92) (w 0x2c41038e730302 0x1fc18d813500e2 0x6452083430196 0xb220ec41d0122)) (q (w 0xbec20e82a31ff6 0x9e217dc26f0162 0x92400784530b7e 0x17413782fb02b6) (w 0x32c0388a4100fe 0x24443e80190686 0x13fc0d4802c84df 0x10766f984bf1a32)))) (q (q (q (w 0xd0c34084290075 0x24443e815b0032 0x4d420e442785f6 0x9bc21382790636) (w 0x2c403f805d05f6 0xd0c00c80cb1482 0x11ac007405d8122 0x642a984bd0163)) (q (w 0x9bc14f85be84df 0x16442cd8019026a 0x9f41e1859701e2 0x1742c885970172) (w 0x92600c83430492 0x640d4826f0059 0x165c1e1426f8686 0x39ca17dc05d0b22))) (q (q (w 0x31414e830b05ba 0xec04880190686 0x166c12482fb026a 0x44543424980ba) (w 0x12f218dc3c305f7 0xc6c2a987390a06 0xf0a20ec2071cde 0xa7420e83c3826a)) (q (w 0x924038803b04fa 0x165c2cd83430032 0x81a124c05d0b22 0x10761a18019095a) (w 0x2b62213c2a90635 0x107416e847787f2 0x166c1e184271ce6 0xd402e85910b2e))))) (q (q (q (q (w 0x641a1815b018a 0x58459944938122 0x129e048834300f6 0x165c2cd83c30125) (w 0x29e2256c05d0b22 0x1d4416e826f0f7a 0x81c20e8e730302 0xd0c00c83c3084e)) (q (w 0xe42c885970b36 0x1c425384930492 0x92602e84ad0172 0x7660f4847703b1) (w 0x39c40d58a231291 0x92423d831b0552 0x1742c885970686 0xec24283c68493))) (q (q (w 0x4d413c431b88d6 0x165c12480550126 0x92602e859b0b22 0xed41a182a90eed) (w 0xc2c0ec831a84f3 0x17403880b91fc2 0x641038249076a 0x684016819d0686)) (q (w 0xd0c4ed84a71ce6 0xff421b41d98492 0xfe417e430b8f42 0x7a418587550787) (w 0xbe4007831b20e6 0xb420280710172 0x640ec82a3053a 0x16442cd80910686)))) (q (q (q (w 0x9241da84a700ba 0xfe4268803a83b3 0xa8e7f981f70866 0x1e842078fdb21a9) (w 0xed41a181f7087a 0x3cc83981f70866 0x2e401583b50686 0x1a9a18dc07105f2)) (q (w 0x544d483c789b2 0x6240fb843307e6 0xc2c5e380370e1a 0xa8c18d82df026a) (w 0x2e409a83b50686 0x7de03882f9001e 0x2f1c0c48ecb0029 0x9dc1f883fb03fe))) (q (q (w 0x34a4219827b04fe 0xd0c05c81f7053a 0xd0c4ed8135076a 0x10bc82390d2802b) (w 0x2e40d0815905f2 0x5413e802d00e2 0x9e40ec84b10952 0xd0c00c8249076a)) (q (w 0x16442cb859b0122 0xd9200ac4a700ba 0x1c0a09ac0150d02 0x1a042c88597053e) (w 0x3c02e8019002a 0xd0c00c86811d26 0x121c007405d802a 0x1a0474980b100ba))))))) (q (q (q (q (q (q (w 0xb400a83430032 0x24a02ec4a7026a 0x54340805d00e2 0x1bdc281873880bb) (w 0x3f82049c5530836 0x314038826f090e 0x39cc049803b02b6 0xb402e82a91ea2)) (q (w 0x1a042148e93026a 0x6404884a7002a 0x7140d340158686 0xaa41a18f511ce6) (w 0x1e0a02ec019002a 0xf2c75a8fa3178e 0xff43d887bb0b22 0x93c12a843d1d86))) (q (q (w 0x56c02e82510486 0xaa47a88e730076 0x17600c83430852 0x265a048c13d01e1) (w 0xdc2049c47d08fe 0x4bc0b640b19de6 0x39e41b8412f822e 0x3747dc413599d6)) (q (w 0x246c2e9890a81bb 0x5b6232892e82b3 0x23e20d3cd6b0aee 0x2e6c0e941d9978a) (w 0x3d2c49941d398ee 0xdbc09b8d5e83ef 0x37bc477424386ea 0x440fb424991b6)))) (q (q (q (w 0x28dc470425592a6 0x1734879894484df 0x134582427792a2 0x9dc4a3404d90fe) (w 0x25442e6894484ef 0x3e7448a429d928e 0x88e1bf8222853f 0x332151c58b0b05)) (q (w 0xcdc1d3430b827a 0x1ee42ca842a8637 0x101629584c086cb 0x10766f98bc30c6d) (w 0x109e19a81670ebd 0x262a031c0630ae9 0x822215c9430bba 0x1ccc738826584ca))) (q (q (w 0x27c401b80351be6 0x164c00c8b350692 0x9c1108eca885f 0xe1419d876288d7) (w 0x36ba19ac3350f72 0x33ca23bce0304a6 0x363223dc5950d06 0x2c7a23ec56108ca)) (q (w 0x130223fc2a90d0e 0x292249c5570d0e 0x93415740a59aa2 0x129e6138746855f) (w 0x26e2256c4f30ae5 0x1eb448644b59a8e 0x12ee77b8dea896f 0x12ea25fc0810b05))))) (q (q (q (q (w 0xeac3ba44bb8756 0x160c281870889a3 0x1d6c2bf45098afe 0xeac3ae81f50a06) (w 0x26a228bc4d11c9a 0x140c2bf451b897e 0x238471189528a47 0x1d345018947128a)) (q (w 0x1e6c3d58517096e 0x119444644b789a2 0x14ce01c840c8a2f 0x236a2a3d04f1279) (w 0x1d8a2cdc90f1cb6 0x28222cfc33b0f72 0x9ac3c145ff8686 0x4245f9426b8efe))) (q (q (w 0x63c0008da505a2 0x6060c081d08c0f 0x7462cb80190925 0x2cec1ef8d491329) (w 0xaec38987150a6a 0x14d6040802c8927 0x182647c82bb11c1 0x2512306c2410559)) (q (w 0x13d457146298022 0x18ec2ab85a28c5b 0x174c4b046338c7a 0x994103464f9286) (w 0x1a142c9874d003a 0x1acc2aa873484cb 0x19a62e989428cc7 0x1acc39c84f90d4d)))) (q (q (q (w 0x33fc50f44f98dda 0x140c2c346738052 0x253465989448d3b 0x1aae4a8895311f2) (w 0xcdc5d889e51eb1 0x1d2c89485a48d97 0x2b440581568dbf 0x176450c84990fda)) (q (w 0x197c1898e110e32 0x23844a689450ece 0x253c4a889211122 0x14e4103828312a6) (w 0x169430a87530cea 0x4740c480550822 0x122c01d86df0e9e 0xb7c22a801d0852))) (q (q (w 0x13f4381857f05c2 0x1b2c28183371a0e 0x3c22a866d0e96 0xb8416f8079033a) (w 0x1b2c28184fd066e 0x19f41548200840f 0x81e83d82068853 0xb7c245c18917f9)) (q (w 0x81c35b8337076a 0xc4c44c42078d96 0x1724472466d91d6 0x2e2c1f1857511c6) (w 0x1e0c1e58a0711f2 0x19d60fb8bc712a6 0x138c01d80dd001d 0x183c2928b9f005a)))))) (q (q (q (q (q (w 0x17142e084fd1b6e 0x214128819d0cea 0x1d4c17082df00aa 0x1e841da8207066e) (w 0x414206ec7b30f62 0x23c233ac6911732 0x28a2348c89f0626 0x2f1c33a40dd81ba)) (q (w 0xd452c4675a03e 0x16fa25dc4bb01e6 0x19d467384bb0202 0x1d4c16f82511b6e) (w 0x81c03d807105f2 0xcdc06e8015076a 0xb8451487b30f42 0x26a217cc337076a))) (q (q (w 0x37413c82f90ce6 0x24bc630894081bb 0x1bfc380803a84f3 0x12ee1f9836e85f3) (w 0x19d616f819d001d 0x1b1c00784fd08a9 0xcdc16f8251033a 0x81c00a80dd08f2)) (q (w 0x248a36fc9c500e2 0x7dc49985771ad6 0x1c6a13cc18904f2 0x9e429c901f044e) (w 0x114c82c86710d5e 0x81c00a80dd08f2 0x19d436f89c500aa 0x9e619b89c500e2)))) (q (q (q (w 0x68a23cd10b1309 0x1b3444b467584a2 0x1c0414046df913e 0xa0601d81cd044a) (w 0x1b86243846d0971 0x1cba326c64d183d 0xf943c046f58f76 0x8a41ba43e58dd2)) (q (w 0x1bf677a83708df7 0x1032382cf7312a5 0x4de1ba836f026e 0x15e2385cd5b06e1) (w 0x39846b6470f8596 0xdc01c840a8e37 0x1c761ff8d628817 0x1c9635485270d59))) (q (q (w 0x11763e6845d1371 0x12d2299c0370a65 0x6f225acea91c2a 0x1c4a395c6430c92) (w 0x1b2285c6d50a16 0x1b605580ad007e 0x3c2055c6050075 0x180c05540ad8a5a)) (q (w 0x1d603a800e8157 0xb82396c5ef1511 0x2212397c07b065e 0x2eec30d47338f56) (w 0x419c5bc47578c3a 0x223a3aec92b1252 0x165c32045178a2e 0xa847a9475f82ce))))) (q (q (q (q (w 0x429485382ac8ee7 0x1eec21e47778866 0x17e4277478582ce 0x84c41388330066) (w 0x2d0c17145118a22 0x2594711895885c7 0x255a3c5c8e9122a 0x244c64c89631c46)) (q (w 0x1d2c3c4878b0dba 0x1e263a48bc70e9a 0x235a04bc097001d 0x10e23c5c907056a) (w 0x3f544a9478d87fa 0x1e4e3c48e688f1f 0xdb646c836d11ed 0x197632e8ae71885))) (q (q (w 0x245444b890f1275 0x195a3cacc8d0c8a 0xd8417880451a22 0x22fc2cd88868f37) (w 0x19740bb82370f36 0xdb43ca835f1266 0x41121b6c1d31476 0x164c00e8dc5001a)) (q (w 0x160c2c785870ec2 0x166c445465d8e96 0x28ec1b688c903f6 0xee41bc80f91266) (w 0x1dd4574865d142a 0x1d2477f874d0d7a 0x298c35887a91bba 0x7ec399879283f7)))) (q (q (q (w 0x21c50a83b903a6 0x1dd4574865d0e96 0x1d2477f874d0d7a 0x298c35887a91bba) (w 0x39a455f878883f7 0x74c32e808703f6 0x1ac43a687490e96 0xee477f8ddd0d7a)) (q (w 0x1ea43ba811715d2 0x1e3a043ca63142a 0x1ac43a6874b0e92 0x23fa043c08714c6) (w 0x166646864500b2 0x7ee3ba8d830b05 0x23e21b6cb8b1285 0x2384456894910ba))) (q (q (w 0x1a1485e8a45121a 0x252a043c0870cf2 0x21a1dcc94914f6 0x2cc17e40878e9a) (w 0x13262648eee8b37 0x2d6213dc27b03ad 0x1dd42c98ef31492 0x1f6a32eca0316fa)) (q (w 0x343430786111d6a 0x3be00880ef138e 0x15fc22b874b1721 0x20c6e68eba8c1f) (w 0x20c00480ee8107 0x183c2c98bcf0b0e 0x19743d584b7010e 0x1d6c2c140839296))))))))) (q (q (q (q (q (q (q (q (w 0x3be0418aef20f2 0x46412782dd077d 0x20c3ad8aee896f 0x20e50180ef0afe) (w 0x3be0148b11228d 0x251c4a5908b1299 0x4534850460f9242 0xf6446b46118546)) (q (w 0x1be433b465d9186 0x1cce04189508cf3 0x82217dc74b05f5 0xe4580419b8336) (w 0x1edc154858f04ca 0x1d6e34283451b3a 0x18423b0cc8712d9 0x1d8c5018349067e))) (q (q (w 0x1a14501858b0f6a 0x1d844b1461185f6 0x3d3c23887088ec3 0x10da3c4c57f0b06) (w 0xc4375478f87ea 0xc0c55a402f805e 0x1a9a018c2b30c86 0xc0e5eb8b851b8a)) (q (w 0x109a3c9c07f1fdd 0xd1c0b38fbb0616 0x9c61388f1e8617 0xd1e1f48b4f0f0d) (w 0x1d043b3856d0cad 0x59c2cb8638884f 0x1e56215896c8adb 0x4174519841f1215)))) (q (q (q (w 0x1e6e7ef8974883f 0x9c621e8271086d 0x23843d4c3d91219 0x197632e88be8f5b) (w 0x43e08b810f0df5 0x1ec63bf8c5f1fa5 0x36823dcc56116fd 0xc8448947c78b92)) (q (w 0x22cc44a892712e2 0x26600480988643 0x26a004c00901e5 0x2c07b409b8016) (w 0x2e00580f281ef 0x3a01ec03d001d 0x1c4007404f809e 0x1be037800e80e3))) (q (q (w 0x3a074c0e9001d 0x1e400740e381c6 0x1e675f8082801f 0x2b02079c6ed1745) (w 0x190c28547dd8022 0x107e3b2841e8a17 0x1d7a217d0e3085d 0x63c22e47e78f4e)) (q (w 0x11763e786590cae 0xa12402c81d0379 0xb52142c7410e8a 0x15ea405c2b900be) (w 0x49430e457b8212 0xf6c3c048138bea 0x3392422c6db1067 0x40da435c38d032e))))) (q (q (q (q (w 0x179c031486f9a9a 0x21de0c98c6080c7 0x21f628c825f0fd9 0x336243fce0517c1) (w 0x3942440c18f050a 0x195468e45938b26 0x59c3dd85fe910b 0x279c16487688bff)) (q (w 0x38aa164c6430e8e 0x1eec65348878bf2 0x19f41548ded0e72 0xc1c1598d509137) (w 0x238e3a08a4691a7 0x243e51386e71ac1 0x248e3f081970cbd 0x23cc4cf8df51181))) (q (q (w 0x57c3c64941920a 0x15fc2508fca8f1b 0x1e6605587988943 0x10d40b282a70059) (w 0x25563dd89e5086e 0x255e1fb83f90075 0x10a24acc5971bad 0xaf4329495b833a)) (q (w 0xec15087368ca7 0x1eec37c8d850df2 0x25863d290ea92bf 0x72e33e81cb0ced) (w 0xdc24becc89099d 0x25824c3c3f301da 0x17645a949618a9e 0xaa42ab8ea4931b)))) (q (q (q (w 0x14c85049918f76 0x26961978d0680a7 0x113c03891050195 0x155c2cb8b6f0986) (w 0x1072065c0190432 0x162c3b142199d42 0x332432b49a78f6a 0x18dc27f857e935b)) (q (w 0x1b5c58a49b3805a 0x1fb46aa8cc6938b 0x9c416f49c7910e 0x3b44e44271876a) (w 0x1714292803a9393 0x27264e4892d0b82 0x196a4eac0751fcd 0xc144d049f188be))) (q (q (w 0x29f2501c8e512da 0x1d2c20e4a058512 0x1ed434185950036 0x14ac793441d8aae) (w 0x184a504ccf10072 0x3c72513c039006a 0x155c504847b0176 0x1d2c20e85950ec6)) (q (w 0x3402504c7b50d06 0x155c50485850176 0x165434187b50ec6 0x74c3c340bb883a) (w 0x340406086408f0f 0x16543418763083a 0x11ea504c7b50aae 0x1d8c55f80c11c62)))))) (q (q (q (q (q (w 0x10742ca86830f6a 0x437205dca090176 0x282405d802b0a06 0x2ee34187b50aae) (w 0xea060c92d0075 0x10761b7840107fe 0x41d43cd8a332041 0x2494005479b91f2)) (q (w 0x3ec44308035009e 0xdbc121813706ea 0x91c12982e50f36 0x1afc363802704a2) (w 0x28265be824a8f37 0x3bc2514cba90e19 0x160c2bf807d1352 0x28f63a58a869463))) (q (q (w 0x1bcc354821b1eb5 0x93c08c802c8437 0x1f7c0f9839c9483 0x7ce3f487e51082) (w 0x196411e8d150321 0x7ce0ca831d03e6 0x2fba203c537080d 0x19246ef484184aa)) (q (w 0x1f1e2f887c69487 0x292629c80f10b7d 0xfc45b984db1105 0x298e040805a94b3) (w 0x14de29b85ed0c35 0x29a647883111179 0x31b42b980671a21 0x1116222844694e7)))) (q (q (q (w 0x111e32181f70e8d 0x128253cc44f0a5d 0xc6448644a18c4a 0x29f62c48dd68c4b) (w 0xb2542c3851391 0x413400c80730336 0x27220cdc6890692 0x284c016434981ce)) (q (w 0x17642eb87e89517 0xcdc5174a8f8ece 0x274652689d0953f 0x276622b89d90cbd) (w 0x1872526c3390f09 0x31241474aa39ae6 0x2ade236857e956b 0x323a55cc5ef1ee5))) (q (q (w 0x27fc31e4abd876a 0x2b5e12385089583 0xb2570c3431975 0xd0c7384ae581c6) (w 0x2bd637a8b6095df 0x4572577c2a915dd 0x1eec21c873d02be 0x2bee2f28be095f3)) (q (w 0x4da580c9a111c1 0x2c1601a8037083a 0x3a406f84d90059 0x437a586c2290442) (w 0x33c6704b15857a 0x155c55f8301022a 0x1ed412582a30b16 0x162c3d58a08819f))))) (q (q (q (q (w 0x86439e43018496 0x3ca46b842198ec6 0x11c42c247ab9bd6 0x164403f8e3713ca) (w 0x25660b389588b0b 0x9c2504c0151159 0x5419c87b31bae 0x15443f3427182ce)) (q (w 0x2ac1fd843713ca 0x18ec3d3833902ce 0x2ae2cb81670f4e 0x276a393c7271411) (w 0x165c13847e780aa 0xdbc136843284e3 0x2c8447c8a0987e2 0x17ac4708953158e))) (q (q (w 0x17f4300803b02ce 0xfc459c4abf8672 0x262c5638905073e 0x256455f81011b56) (w 0x17ac2fe86010076 0x3fc093410191c2 0x356207fc35f06ce 0x2afe1f181279aa2)) (q (w 0x95c2d388f90576 0x254c19c89e51412 0x59c2cb84190c2a 0x95e08088e10e4e) (w 0x254c69283e31ab1 0x261c47c85a70576 0x3542504c9e5023a 0x152c31c4b2d8c12)))) (q (q (q (w 0x1c9c12b8a090076 0x40420c861511c2 0x2542080c59702ce 0x40449989451bfa) (w 0x1d7a12bc9e51c6e 0x106613882570aa2 0x1d9c1e587830c9d 0x1aac1cf89510866)) (q (w 0x289c15690650672 0x10643dd856d0bd6 0x9c412b802b0aa2 0x40600a81670202) (w 0x24ca12bcac711f1 0x9c619c87e70aea 0x23e41b7820b0d31 0x1b345bc8c3d0796))) (q (q (w 0x2a2220cc741129a 0x25344a386cd1f1e 0x23844a9841904e2 0x252c5228101076a) (w 0xed4744805a84e3 0x4044c482710833 0xe7c3c7410197fe 0x1546136860c84e3)) (q (w 0x2c00480711e35 0x1fbc21a815b054e 0xe7c4fe83f504e2 0x9c63d280110672) (w 0x4042c280ab052d 0x1962055c1011c8e 0xa5e0c4810195e2 0x2c5c1b382390d29))))))) (q (q (q (q (q (q (w 0x12402288270e8e 0x354428c88030066 0x2b1c1f18c011a4a 0x3b1a024c2bb1342) (w 0x107c3b345358a6a 0x1c8409e863e883f 0x16641a08c03019a 0x1e1a066c15d0f6a)) (q (w 0x4f409c80c7026a 0x5744a985eb027e 0x1d542cc801f0616 0xc2c3da863a8617) (w 0x1d24364815d019a 0x3362cc801f010e 0xc2e0ea90e30175 0x1d3409b8fb106dd))) (q (q (w 0x3d3485043418e92 0x1d2c0668b668adb 0x346e240cd8e9a 0x160c2c78bd68b0b) (w 0x163c13245998b0e 0x36741a282a90de6 0xd8c01642658eb6 0xd261d78348868b)) (q (w 0xec72284e12079 0x1d2c44183f107e6 0x266c02743638e92 0x14a428189df0b0e) (w 0x3c3c3ee8a49171a 0xd8c01584db0b8a 0xd8e3a5824b0e92 0x254a1f9c7491479)))) (q (q (q (w 0x25243a4894b1592 0x252c81c91190e96 0x18363a587491292 0x17144e481190b31) (w 0x92c4368f5b01ce 0x1d6439c463f8e96 0x1aa465382410e76 0x2ef2120c6b510c2)) (q (w 0x1664880807d13fe 0x18fc47c83e317ae 0x92c5fc874912a6 0xfcc1208f5b0e96) (w 0x16145d042418c1a 0x29242df86a722aa 0x1d2c125863f0482 0x23e2120c60d07e6))) (q (q (w 0x1d244a985859342 0x166612086c917f2 0x16640768ad306ed 0x1b243a489530d4a) (w 0xfcc306824116ce 0x183412086f11492 0x2bac524424187e6 0x166619d8d5686ef)) (q (w 0xde474b8a850b05 0x904399858f0ed2 0x1cf2306c74b0496 0x112401d854d080a) (w 0x23e477a898702d6 0x1edc6ce801b059e 0xac3a4860d054e 0x92c2c78789004e))))) (q (q (q (q (w 0x90417d86830e96 0x1ce4128908682d7 0x1534242852b020a 0x8747469086880b) (w 0x101425c846d020a 0x14cc0eb82ab19d6 0x1d243a680390a9a 0x1a0c3a5824b0b1e)) (q (w 0x75c1bb857e83af 0x10bc87182cf1282 0x20c3a4874d02d6 0xbec341858f0f12) (w 0x20e3a5824b0482 0x379410e819f0681 0x3d3c2369079009e 0x1e24015857f0b06))) (q (q (w 0x20c3a5824b0b1e 0xbec04185990482 0x1d2c12582410b1e 0xcec6ab8a868107) (w 0x1d2c12582410b1e 0x994543416b8e92 0x1d2c12580830e92 0xe14341859283af)) (q (w 0x3bd42c183631392 0x5ac0eb82cf11f2 0x284c041874900f2 0x1d2c12582410b1e) (w 0x3a541a4834480f3 0x75e4cf890c82d7 0x5aa132c0792211 0x254c3a68265010e)))) (q (q (q (w 0x163c50980830e92 0x1e43a5824b0482 0x99628d914682d7 0x316447c86c91601) (w 0x3c0168b6118ca 0x15fc2c1846d0102 0x9943e189530e9a 0x1d2403c80831426)) (q (w 0x1a240b5833f0ec6 0x1d2c12582410b1e 0x67c10d8bec80f3 0x3c0168b61043e) (w 0x15fc2c1846d0102 0x284c0b58079150e 0x1d34120858f0106 0x1e63a5824b0e92))) (q (q (w 0x12fc29c8b671745 0x6c23d8ce317ae 0x42848178cf10b16 0x3d32041c74b0496) (w 0x20c826830b019a 0x1d2c125858b2142 0x33c19f8ce28107 0x20c0ea8685134e)) (q (w 0x20e3a5824b0b16 0x4d45208a29009d 0x438452c86a909b6 0x1d2409987dd1f4a) (w 0x89c04182a30602 0x40bc12590cf0076 0x9fc505404f8e96 0x94c4e88b63124a)))))) (q (q (q (q (q (w 0x3d740278503005a 0x23e4867803b044e 0x1d244a98e991cd6 0x92c85082a30602) (w 0x1e4041874b205e 0xb7c19d879a819b 0x140c016825304a2 0x33e3a4874d0e96)) (q (w 0xb40cf8a2918b1 0x4cc3ee800f09b6 0x1d2406684bf019e 0x162c85082a30602) (w 0x20c3a5902f0496 0x28a41e240cd80f2 0x136c0ce87071bce 0x4cc3ee859f001e))) (q (q (w 0xa8c180874900a6 0x162c25f8083205e 0x33e19f874b0496 0x33c2818fcf1bc5) (w 0x162c85084bf067e 0x410a067c74b0496 0xe142e089c90bd6 0x1d341818b850336)) (q (w 0x33c151858b12a6 0x9341298749019a 0x92c85085030d8e 0x1e4041874b0602) (w 0x9fc5b1867e8267 0x94c099870d0d3e 0xc043a485030d8e 0x40bc125858b2142)))) (q (q (q (w 0x4ce03c80830e96 0x23e41b28adb2041 0x4cc3ee804f17ae 0x20c06680cf1d32) (w 0x1e4850874912a6 0x35fa027c74b0496 0x2ec5eb85bf0bd6 0x14c19a861107e6)) (q (w 0xa8c3a489530e9a 0x42840278f4f0b16 0x14e3a5824b00f2 0x1c8c2f583f11afd) (w 0x184413d90871fb2 0x91c1b790a112a6 0x14c284825304a2 0x162c0278f4f20f2))) (q (q (w 0x1d3403c82a32142 0x13e3a5824b0e92 0x22b2029c5230059 0x44245fc8d9d0062) (w 0xfcc2c580871192 0x15b2018c74b1292 0x254c5568fd50d92 0x162c25f8bf90e92)) (q (w 0xfcc05d874d0062 0x269a03cc8ad0e96 0x22b4041c685067e 0x184a05dc3f30062) (w 0x14c0af842d211a 0x27941d88cc51366 0xfcc3da804f0e92 0x78a066c58b097e))))) (q (q (q (q (w 0x41944488013061e 0x6245fc80bb0366 0x1e419d80cd05be 0x33e1f980310106) (w 0x2f146ea837511f1 0x10d421e83cb0262 0x223418781e10506 0xb7c0c48f29019e)) (q (w 0x2ec0d980cd200a 0x1e42cf833b0d06 0x4194027858b17f2 0xfcc01880830f6a) (w 0x111a018c74b1292 0x27dc4a640798566 0x2542041c90d07b2 0x119404180871b1a))) (q (q (w 0x24844a2893303ee 0xc45fc874912a6 0x20e3a58949009e 0x86205dc78112a5) (w 0x1ed434185570616 0x2ec36486d3129a 0x16543a489530e96 0x254c3d48be70106)) (q (w 0x28f2041cbf90e92 0x24ca05dc33b1b3e 0xde419840cd8062 0x25142e989210ed6) (w 0x2524041833b009e 0x2ec06689510e96 0x1e2041c7490106 0x2fe45f3804f0062)))) (q (q (q (w 0xfca018c0831192 0xc60188079810e 0x1d9a041c21f0059 0x2544018804f053a) (w 0x36c3f0403180f2 0x1f92027c14f0292 0x16ec2db8c270b9e 0xcbc03882e080f3)) (q (w 0x1f6a043c24f033e 0x43464e40bb8802 0x33e6f2892c819b 0xea06dc19d153d) (w 0x312438a40bb8176 0x96c53d41338da6 0x26e209ac6d30e2a 0x1d9c086823909e2))) (q (q (w 0x1b4c20483e10ed2 0x4d44fb812d132a 0x382c3bf41359512 0x4d609a86d302d7) (w 0x31fa0a4c1491b8d 0x1554282419b8fda 0x7561da8d2a8367 0x160a0f1d04d1351)) (q (w 0x6747f841f7801e 0x86e09f8e8e8433 0x8e62f585c3178d 0x31e0ae8e9d018d) (w 0x90601c803501e1 0x1e62125c6d91329 0x1a1c065425b94a2 0x99643e84168197)))))))) (q (q (q (q (q (q (w 0x1302003c00710a1 0x18a213dc4890a9a 0x2544543829d965e 0x2be1a180ae8547) (w 0x1de217dc31d1539 0x2ba06ec3b501ba 0x1b4c52e40af80fa 0x25244908dab128e)) (q (w 0x39d4522894d12a6 0x1b2c21187aa8603 0x26a435b8bb10102 0x3afc5228f7f17d6) (w 0x2012185ce751b56 0x17c4d8430f8faa 0xcc640f8994863b 0x196a0c2c2750309))) (q (q (w 0x9ac4ca427588d2 0x3a41b84335910e 0xcee08a817081d3 0x36219fce331b89) (w 0xbc206cc04101fa 0x19444b40fd807e 0x332c3f642f1919e 0x53c30e4341910e)) (q (w 0xd266b289e6868b 0x25521b1c2a92275 0xcac2aa854f12ae 0xdde1598cce86cb) (w 0x1dda1d8c03112e5 0xe7c1f784370f76 0x1f821e2c167065e 0x143c3b487ed0726)))) (q (q (q (w 0xb426a852e87c3 0x2d9c39a8cbd0952 0x287404f43f396c2 0x27944fc813102ca) (w 0x153c2aa87bb2262 0xf5c0908414813f 0x6e41ea82ee87af 0xf5688985a08373)) (q (w 0x27e46f681310df1 0x210a098c2a9086a 0x4092202c81318ce 0x10262bf858308e2) (w 0x1aa481a85271cdd 0x21245e3442f8d5a 0x73c034443d8bd6 0x2c543a340698aee))) (q (q (w 0x6f2223c45f0caa 0xaf417744499c7a 0xaa43c2447b9c7a 0x196416687688953) (w 0x190c487886e859b 0x1da41bc8fc28973 0x279471b44f180fe 0x143e0b3858d198a)) (q (w 0x1ab228dca0103ed 0xac029857f09f6 0x19143668cd080a7 0x55e09081568a57) (w 0x14ce15483370869 0x348c1fd82a120ad 0x153c2aa803b13ca 0x36fc57243fb8f76))))) (q (q (q (q (w 0x884586803b09aa 0x15b63538539844e 0x3254564812d1085 0x3bec325890f181a) (w 0x163e1598d248b17 0x5ba2c9c3cb16f1 0x2bf45e0835f0356 0x1ce20b7c2bb0702)) (q (w 0x1ca2cac7370c56 0x2146b845999462 0x5ba2cfc32f140e 0x2adc0fb416f879a) (w 0x168622b8e3483ef 0x2032204cab70811 0x28c01f815508ba 0xacc20a82d307ae))) (q (q (w 0x28c4239403f94b6 0xa42c6807d0b02 0x6545668ae28147 0x15da1ebc28d1896) (w 0x49420b45c39ec2 0x211404986648c1b 0x1b4c3a182b70572 0x15c68a86588127)) (q (w 0x184666e81950fc2 0x18ae72c8ca910dd 0x68a31fcc371696 0xe7c17282e1066e) (w 0x193e1f48a348c97 0x3fa33fc5910811 0x1f8c3bf46839b62 0x17d4017877e8d0b)))) (q (q (q (w 0x1a142f98994805f 0x1de41bc8e1a8d0b 0x1a5627984688d13 0x1f9468887fd00d1) (w 0x1aae3a08d1e80d3 0x104c11a8045009d 0x29fc1af8361082a 0x200a027c2bb079a)) (q (w 0x283c15d80490002 0x10e02180fc8003 0x1260dd817b0d31 0x349a07ec6d1050d) (w 0x149c20e42358632 0x438435686a9026e 0x149e2cc8582850f 0x1b9c19a8caf11e5))) (q (q (w 0x17bc4fd877f20b6 0x5440a7806a8b33 0x24741bd829105a6 0x1f4c3ff8599120e) (w 0x159c2b4882d0f9a 0x27ea2ccc561184e 0x1d1c321897720b6 0x27ec4a945998b32)) (q (w 0x6542cc875303a6 0x16663888197031e 0x131e26584c7135d 0x2ea19acccb0669) (w 0x7d205dc037006a 0x14bc01d41f59bca 0x14b429086388997 0x1ad635082428a43)))))) (q (q (q (q (q (w 0x1b4648585c91221 0x84a373cb150fc9 0x16bc79242138662 0x60e0c1822c8663) (w 0x1e603c85cb0b6d 0x2ee20a4c14f0291 0x408448e422d9db6 0x96e3d1825a8b5f)) (q (w 0x44ba2b6c56d0d51 0x253a2dbcaf10d32 0x9545ed46f18062 0xfec51d857f0de7) (w 0x18143bd90991f9a 0x161c37943fb8542 0xecc6748a3b0c0b 0x1dec22883fb16c2))) (q (q (w 0x96c3a787510022 0x18bc15084390c06 0x1e8c377879903ca 0x16843bd860487f7) (w 0x25241d98ce91476 0xa8421c83fb1746 0x79412d87990c5e 0x1e8c377874f0ea2)) (q (w 0xaa457a896083cb 0x794751854f0f2e 0x1a3c57a873487f7 0x153c37787a30f2e) (w 0xfec0f2874f1d46 0x1bd41f943fb8062 0xfec1f9c54f0c6e 0x7941fe87971d46)))) (q (q (q (w 0x121429741e58f46 0x3adc0878fe709be 0x165c04e8169225a 0x137c7f343fb806e) (w 0x2e945b08ba30ada 0x1e440b180b30172 0x1e8c30181e50ea2 0x2f5c53c40b38dde)) (q (w 0x3adc01485871d8e 0xfec05981690b46 0x153c3c886370c7a 0x1e8c3a880370c06) (w 0x2ce01881e50dde 0x2e632186090e8d 0xe043b585ad06c1 0x1d144a888f9121a))) (q (q (w 0x96448c40b98172 0x5a60188f0911da 0x2e600880b91289 0x1fd43e48cb508b1) (w 0x642cb8df284b3 0x388405c43fb8d0e 0x7941e580b31f56 0x2ce14c87510f46)) (q (w 0x5ba14cc7a31c41 0x239c48988fd061a 0x1e8c3cc897312ea 0x5bc47c43fd8062) (w 0x5be3d18799061a 0x5bc228c75111c1 0x5be37780b304b6 0x240c05cc3cd0171))))) (q (q (q (w 0x96c3a783fd11da 0x1d440f282990166 0x5be0b780310dde 0x5bc48280b911dd) (w 0x2cc12d874f07fa 0x1bbc3a881e50532 0x2542059c1e5121a 0x251c0088945165e)) (q (w 0xacc47040118166 0x4617a80108167 0x270c2b487c91a2d 0x2fda05cc7470c9a) (w 0x20b4148814f02a2 0xacc6d9818f184e 0x720b7c5690ac2 0x15fa0f2c2030686))) (w 0xc434742038b42 0xa46018868c84b7 0x14cc0310d15 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,314470319957642904091991719960),(3,178675068977170),(4,981874339568910491),(5,981891931754954907),(7,959373385405841557),(8,17114734827),(10,905329640121639065),(18,224855228514332),(23,110621398472194730939392031),(24,249),(25,222656339492894),(30,13020446739),(31,1947272272896231525682089623388188),(33,279253966913708051),(36,727941992507887618170217103399),(38,64079857656638373778096279),(39,240187571256502968655800631351),(40,12215083159),(41,8670942609274748354716),(43,544964694386090003),(44,70730425426569326612176995),(45,139103993036956),(46,596757225156414555084433989785),(48,292763114783580182),(49,562996688168656921),(51,436895898602479645),(52,1724207861448344020639297109688338),(54,683368291194011359987143745544),(55,873787398689071253),(56,873797844385079445),(57,959373384130699413),(58,873797844385112213),(59,77380587588830130530107572),(60,29319919523408865856339994),(65,1058458074095050908),(66,116558635663509),(67,7158160958848528326809),(72,123160269275287),(73,314470925933248780793213771806),(75,873798943896756375),(76,89620802109591),(77,107214598766743),(79,72846082607973014214877320),(81,626468692572298988416612409497),(82,2576103732866613917946353115611182),(83,876612),(84,4464440851152175808532),(85,7416460412427028340857),(86,131406673731742),(87,65289853477495015019356313),(88,1139522868662984858),(89,12214247475),(92,140212620060227807590517656299252159389730),(93,8633918500242575319194),(96,927844889881985178),(99,557138306830746684840423358600),(101,596755108429326495972593049753),(102,29017651170518961222033452),(103,918837140468916378),(108,1270046982769172501),(109,869297544567791779),(110,1139537712271237289),(113,873801142919995547),(114,1053965470187978848),(116,7158192487895150117023),(117,495454789460172879),(119,1139542662825025693),(120,123160269275294),(121,1085496718316355740),(123,981891933634019483),(125,572019281459019839),(126,62129588150319),(127,85232590976020240381853719),(128,15705358372),(130,986394983572717723),(131,6166129846188831387078019269328925),(135,1058448727709327517),(143,12885925947),(144,252231819058225183),(145,837769598329659446),(146,8523096095),(147,314465787518850528159203737646),(149,8389410861),(151,1008911882332151963),(152,42540184510209612748996195609388425385),(153,69826572509231),(154,572025879736967271),(155,76773873942032803559751850),(163,12886425725),(164,34155733423786130577694753),(166,436900846605934617),(169,23576414872910430543773720),(171,713082479209485262695969333276),(172,9298113881829974696000),(180,105565331324985),(181,69826572566607),(182,1135017065582338117),(183,11053855106090751051190894625016532775526115672104),(192,819750800968704165),(193,128654538793125),(194,100067035119783),(197,139104396107964),(200,7869763114865550529410070061744152),(205,29017208394613598349279262),(210,100067638714425),(211,9298059783108572102676),(212,72846340749793457857699976),(215,12027741046407094935587),(216,69825900961833),(217,8892393616748880412868),(218,62129319567395),(220,3800322043949963690031),(224,67706930285913130943316006),(229,8892402627246200119465),(231,46734747664413),(232,8892344063958369771673),(233,1144019870952112191),(234,139103321989301),(235,12885925941),(236,837703619309920294),(239,123157584068704),(241,9335119983615833448601),(242,574464631640673654163245416612),(247,9445818464107142906029),(248,22971509232241996432949276),(249,1382810917751375450865148953837598659557130258),(250,8744716069821694279861),(251,972894630990749858),(253,1153060609002766549),(254,563008783736537141),(257,14497259623),(259,8744797139563191902377),(265,23576193511987594215571486),(268,824258248953847956),(269,122608902725799),(273,1769956439361036347),(274,1058459173606678686),(278,279805582297384189838066171932),(282,544971292596912173),(284,1144037464211669087),(288,15034212527),(289,76775607953990680858509482),(292,9298023806544864845878),(293,14462819373070820950046),(298,14228111443),(299,102263104978999),(300,117571946996054378116562962),(301,128108541313192),(302,571987942156083236),(304,1342104577746755623),(306,963150901760694301900329451550),(308,954852741670437013),(309,8523595823),(311,100064081723457),(312,77077913200373682459181209),(313,7084387492797782573120),(314,97926607328967565196673060),(315,76170591776968593043112029),(316,4868365159487937339417254643966105),(317,72846340961481884079562888),(318,61662338072320388378099860),(320,71032915225967506482290846),(322,382851601817575460),(323,76775497467183221668536490),(328,131957033582760),(331,15705358501),(332,131957033582792),(333,65300617398360823012605413912740085788),(334,17113784417),(335,8634085138375918829601),(337,138554573111393),(341,7084405511049885106344),(343,1080994215583162542),(344,8633941017688607113310),(354,113262651236539),(356,68726389620789),(358,68726053871669),(359,1144037462735388731),(363,12483723315),(365,1139513522208940053),(369,71335294236807156456661140),(376,8633886957998994792469),(380,131407411994782),(381,544964695325745172),(384,1139539913777676481),(385,76171182144862936817533125),(386,9372026982012914884704),(388,140204712665275),(389,9335110964320407085237),(391,30830043577578349324943378),(394,1080933733517140009),(395,737844605795656471878723534882),(397,869297544567824553),(398,25692477869176789232009237),(400,594280739471172786110579130404),(408,8855473042125128163411),(410,14462819367572122329153),(413,1008911880453030037),(415,71636234397104355530702997),(416,14352138903129663479854),(418,436900847075991581),(419,4685896363877215911983),(420,463906499908272173),(421,8855491114250145751124),(422,41210124826677110246065858751696650388),(423,14499375053308271304738),(430,554655172902200368687913189402),(433,77380144799395826833367193),(434,8892344068356080853173),(438,9371900854832250650687),(443,252231819259666454),(450,98966449619093),(451,107214598815895),(455,3578961118364051087389),(467,842274297536159913),(468,3320792278522405650501),(472,15436021862),(475,139101912703165),(476,128658296528934),(480,8265006138417130242111),(481,7121271975399778410646),(482,68009198638809090744451225),(483,1071986469458518211),(484,139654889193564),(488,3578961116714783645727),(490,864783497633407033),(491,4169292959169043144745),(495,1765453939111059511),(496,309518560501554223934221828124),(498,69825901060143),(502,14295400551),(505,5192893616666457118928561239498910),(509,596756620472152828833902698649),(513,1135019818925662394),(514,314466089824101419159082418222),(515,62129588412495),(516,972894630990676130),(517,1144028117692047546),(524,1139539911294492825),(525,70126220865768382243831944),(526,927844889882189994),(527,1008922877649961085),(528,8633913996089433268287),(531,8389304403),(532,72846303896839356083912868),(533,9372081013107238641757),(535,76775645045663053290750119),(542,76775054646251209176285279),(543,12175729348854992699467),(546,4631060530),(547,14647097645578318176293),(548,1324114368627277863),(549,1468225710895726663),(552,2089014),(556,4899495972),(557,9372026982009962094644),(558,1769943793567760402),(560,68725181620297),(565,1139541563380555949),(570,76775645045663053291045066),(571,140204712927405),(572,9372026955621817253998),(573,34088619008035),(574,68725584339017),(575,8892402623947866644649),(581,1917093),(582,122608969900226),(585,970579147012754740223349809177),(587,1144046262184312928),(589,959377234703098004),(590,2271867583068813984076555291426840),(591,62129319632943),(592,8302039252998217646279),(594,9298194964216057405525),(595,1787982934243164194),(596,72846082535912671599206553),(597,62129789476909),(598,3579091739247865643085),(599,1135030265628278842),(601,138552692932692),(602,118781573972109235302416440),(603,864795044787560597),(604,4686036001303449288732),(605,869298094726267039),(607,118761551470749),(611,32342123319906909152313362),(612,32342123319908009335046172),(613,71939277558298949392384158),(616,140754468430005),(631,1486240109874995269),(632,959366237774880893),(633,53332622811205),(636,8892389116999288594608),(644,1067471873238204571),(645,7584145487),(647,8892344070555104092313),(648,2576101250941131395784070798860322),(649,2576143350272859847990536810676254),(651,954873082366435352),(653,972894631259185314),(654,114912388505794),(656,1076484020496883872),(657,130306625151181),(659,76473229033234568840495257),(661,69826572542042),(665,77380144655278989490167977),(666,8301994212053134778540),(667,508960090381574223),(668,8670884048183659610267),(674,864795043109781656),(675,8855491114249071943764),(680,131953275003048),(686,128649437724714),(694,8781713157802972954779),(695,37783101259506270081654825),(701,414377899526168605),(706,102263105110071),(709,4685954936511499026473),(711,571987942693052463),(713,105011884204139),(714,72846562344937564032196784),(716,42207877402310752732544359924974895141),(717,65591236305604590248927385),(719,626461739957447017302272155812),(727,1144046262184050752),(730,56826413176181623748255826),(731,8634112153377687060522),(737,3615944689499939184691),(765,7181082665),(767,8892344059559786389657),(771,207996898256790618663836475416),(772,12483739699),(773,139653010940122),(774,4685765762786624143391),(775,1080992568463392895),(776,37783396317325710911045657),(783,314474552046647362073450242092),(786,105561236906037),(788,2089050),(789,38388006922706995577602076),(790,508957890351472681),(793,633900262407274883261364699288),(799,572025879065796667),(805,7121285485099551572116),(806,56630956286002),(807,69825901027375),(809,58829375463459),(814,9371810780640545595444),(817,77380144857965714686615757),(820,9371900821843076685915),(821,698093680531562549),(822,8855256894083771007033),(823,128656282918948),(825,1139510222869733529),(826,130303403532450),(828,8892375605648435757214),(831,959377233092559001),(833,400218920854903678837517294263458528026647),(834,970583378806678856914597953566),(836,76473265913202562736496690),(840,9371765728147974070329),(842,97926570480519812097810498),(846,130306423758996),(853,54431530131476),(858,628945782019510296158437597366),(863,138554573168874),(864,1071985916682657962),(869,959378883769442473),(872,8265096213702239805504),(879,9371999915327724838936),(880,70126220906305177406480579),(883,2804202367019250974748),(888,120),(890,8892344075503913148573),(892,132507192058014),(893,1058449279075770522),(894,918840439607877786),(897,1040442578087477443),(898,1144046262452797534),(900,112161730027669),(901,70729097265501268687995034),(903,27808430166961558038929445),(907,92367097372725),(909,6789217039383253393429),(910,1058448729051619482),(914,129758144356522),(916,69826572542026),(917,1324112719359836199),(918,572019282264465499),(919,846777347407585433),(920,846779545894019226),(939,279803768798023839199522947097),(942,72544183153929737626181704),(944,9371999958216127406176),(950,68725651284013),(953,77380144655275690619691168),(962,72846082535912671599263897),(965,1144016572014116915),(966,77380661308229890700869791),(969,959367338091905177),(970,9372081019710080008285),(982,105565331120191),(984,8855473088860479545438),(988,50033483948105),(995,436899197338787871),(997,10994759399378321236002),(998,216058464321554),(999,26374594578),(1000,218257487577106),(1001,220456510832658),(1003,220457182003228),(1004,224855362748446),(1005,8633932013241286017178),(1007,3252489),(1008,213310356422684),(1010,217708402933788),(1012,222656205258780),(1013,122103647846613067556470802),(1014,213860246470686),(1016,217708537167902),(1017,2089157),(1018,3186987),(1019,72844901930781155104465056),(1021,2367765),(1022,3252501),(1027,3219739),(1028,1053958874460487732),(1029,382836758209134611),(1033,69825498677279),(1034,3252517),(1037,3252519),(1039,3219755),(1040,3219787),(1042,58830784970802),(1048,3219805),(1049,69826370871343),(1050,1139516821147672730),(1054,3219773),(1055,37479504601416623416770588),(1056,116556689137714),(1057,23576414949485369715179550),(1058,69826572197935),(1059,6912581673),(1061,3219781),(1062,3252549),(1063,3318085),(1065,3187015),(1067,3252551),(1069,3187019),(1070,463906499706937385),(1072,130857655943341),(1077,35737886433325),(1078,1085498367852109997),(1079,38388006922696549210505244),(1080,1053954476615459010),(1081,4169256927623446454313),(1082,3187055),(1083,46734143496233),(1084,33854018603831621241389086),(1087,53881774686285),(1088,46733002711075),(1090,29924345512703687286759474),(1091,69825095802911),(1101,596759038729724008855957414057),(1111,9298212978621948969053),(1116,851211119455780884),(1122,900812289283104805),(1129,572023676820955167),(1137,5704933449),(1159,69825901379663),(1169,1747438441425444892),(1174,103366643802266),(1178,986394981894955163),(1194,72846082585455016682127541),(1195,113262651236535),(1196,1085491218744877209),(1197,596756921522908011636685324451),(1198,116555078336566),(1199,72846488539946320928448670),(1214,32039412254177979615526942),(1216,1144050660901961848),(1222,68725584076829),(1223,864791195288543289),(1224,8892393616748611903657),(1225,1071986469458452675),(1226,215509513912350),(1227,2877989338365145890834),(1228,31132717844420014532444178),(1230,1008922878186094661),(1231,8389140533),(1232,69826370822199),(1233,869299194237984922),(1234,959370087005331609),(1236,139104127639708),(1237,1351778),(1238,14497259618),(1242,62129588461606),(1243,167680623869980),(1244,216059135492124),(1245,2878034374362090684444),(1246,7379454280955094016037),(1247,1071985916615409820),(1248,1139541013624758459),(1250,1765473183786131486),(1251,14352138905328686735406),(1253,8264952076524132671509),(1254,972894627433300004),(1255,140754468577483),(1257,130305752391836),(1258,7158151941202839290006),(1259,7382851658),(1260,108314513285268),(1261,1139516820946329748),(1262,7382851626),(1263,1071985917487964323),(1264,554655475281256294918944678040),(1265,53882177364018),(1266,112163139592373),(1267,843812),(1268,53881774612516),(1269,382836208453361689),(1270,14647160697073082892357),(1271,140204713017537),(1272,53881774563364),(1273,495452590436900937),(1274,103912238227547),(1275,69826572509246),(1277,69825498669118),(1278,1148524020402397338),(1279,14966317118),(1281,76775645036649803500224571),(1282,508960089106128937),(1283,1139515171880214682),(1285,9298240007917838893258),(1286,139653412798532),(1287,8523472958),(1288,9371950397727291392174),(1289,118761551667401),(1290,139104396091548),(1291,14966317166),(1292,8523489359),(1293,46734747705364),(1294,113262516822174),(1295,846776247090651289),(1296,69826572509222),(1297,6912786470),(1298,69826572509254),(1301,252231819259576340),(1302,508960090515644448),(1303,869297544769216676),(1304,76473229033234569377570969),(1305,8389140539),(1307,69825297129527),(1308,69826370871351),(1309,102266796671027),(1311,8892344075503443386521),(1313,5503410211),(1314,16980517057),(1315,6577365065),(1317,554655173086694864564186710164),(1318,72846082535912671397937305),(1319,8389402709),(1320,1071985916682657967),(1321,544971292999589924),(1322,292766415063523360),(1323,265743167897444377),(1325,292768064330965014),(1326,62129789739081),(1327,29319329160039565072105505),(1328,4685765759488022167590),(1329,9335110964320071491733),(1330,6577365069),(1331,7181344845),(1332,9371765736944067092537),(1333,100066833408057),(1334,14295400517),(1335,14352008288843187314722),(1336,139104396083425),(1337,29319845709415371904483362),(1338,6577299529),(1339,959370086870974617),(1342,8892344070555641061536),(1343,292766415130648598),(1344,8892389092256921264297),(1345,876580),(1347,17047617766),(1348,69826572542046),(1349,972894630990676124),(1350,16980475965),(1351,222659493978156),(1352,12818833502),(1353,1787965339506991138),(1354,50583239802953),(1355,62129789476905),(1356,7181344841),(1357,436900847075991577),(1359,869297544567791780),(1360,828761847171620956),(1361,101553901355201108105560096),(1362,60480052191267),(1363,7969952739552263577650),(1364,508960090515800137),(1365,495452590436704297),(1367,3136198723250170396697),(1368,69826572509278),(1369,6912647209),(1370,91883048272648485057429544),(1372,8855491124145750286427),(1373,292766964819337252),(1374,1139516820879220900),(1375,314465787518837017360321626158),(1376,9445746390015396536382),(1377,123159530414173),(1378,1613922),(1379,69825297080375),(1380,69826169856094),(1381,69826370871355),(1383,16040583295),(1384,6912884786),(1386,139104396058812),(1387,1067471873238196379),(1388,58337681405927365620785305),(1390,9445602263833278414911),(1391,544969643463712790),(1392,77379554359468630784417945),(1393,62127776210985),(1395,270248416993779748),(1396,1139543212782231701),(1397,128656686538949),(1398,53881573171253),(1399,8892235973167320187033),(1400,15705358435),(1401,2089080),(1403,7084401006900703273116),(1404,4888650044064751854962995279298734),(1405,68725181661261),(1406,292766415130648614),(1407,6912909385),(1408,100064081854523),(1409,8633941019887496151101),(1410,9371810783939551117471),(1411,9371950397727291424942),(1412,923343489412317364),(1413,9445872488058130366619),(1415,128657827389637),(1416,131957302050973),(1417,8228202722262258802772),(1418,218257487749171),(1419,571990141984759834),(1420,1459212463857270820),(1421,167680758104094),(1422,7382818854),(1423,72846562326919315621159088),(1424,1548413),(1425,11476516971),(1426,1058472919582498986),(1427,123156108107928),(1428,1058450378654703779),(1429,69826371133531),(1430,6863008520374881542175),(1431,8389402715),(1437,252231819058356271),(1438,22971951976621062603735068),(1439,8389402701),(1440,9445818464106941358256),(1441,1062978718233215141),(1444,140754468569269),(1445,69825498406943),(1446,69825498374175),(1447,499930348655099951),(1448,140754468823227),(1450,68725986730013),(1451,140201960456276),(1453,8781713157804315213980),(1454,562980743303954461),(1455,1058450378654703789),(1456,132507057873052),(1458,140754468479163),(1459,132507192090782),(1460,122608164495519),(1462,7859195713916340985909),(1464,237712598388891330330897981468),(1466,614091105568215146606508966081),(1468,69826572542014),(1472,1071985917353828522),(1476,8855509141296394911912),(1479,864793395251372126),(1480,15705358404),(1481,139653681233988),(1483,846777347407716521),(1484,8855491099960185708638),(1489,1085498367852232860),(1490,8892402629444485013660),(1491,959374484850303128),(1493,1008928922883293336),(1494,4464440855001540362265),(1495,819747501359702073),(1496,959372835851509917),(1497,72846562344929316084162736),(1498,1080992568865210410),(1499,122608030015637),(1503,1071985916682657955),(1506,279255616248537126),(1510,237709877973728782491456970780),(1514,918837140468826260),(1515,13624737989),(1516,1884259),(1517,15435710514),(1518,126458065084500),(1519,1035944468165574706),(1521,53332018872397),(1522,118761551651016),(1524,21104029974469335514477812982061695000),(1527,7181320242),(1528,3468397758508429402131),(1530,27505866598602031528951835),(1533,38386272807148185243189276),(1534,1916964),(1535,117111478722713),(1536,571989592027619350),(1538,17114677347),(1539,53332421550100),(1541,8855491107651666583633),(1543,499930348118155272),(1547,436900847008981065),(1548,2398342472750139326484),(1550,15034122365),(1552,58829979541554),(1553,69825297129531),(1555,218259165700130),(1556,72544183289037726178861150),(1557,436899197338927177),(1559,213860716535842),(1560,436899197338689561),(1561,572019281995718711),(1562,68725181472797),(1563,68725986779165),(1564,1769967986112372780),(1565,8855473106448706035808),(1566,572019282264154167),(1567,50033483989069),(1568,16040845439),(1573,4563836969),(1574,128651384201310),(1576,360328106927792153),(1577,3136239257296285614109),(1578,382838407678042141),(1579,869299194237984938),(1581,1917027),(1582,8855491103255029473344),(1584,5704851492),(1588,1769969082939154453),(1589,33852911673072115048087580),(1590,50583239565331),(1591,1967604204936899590316472741904412),(1592,240186060172929849473211006996),(1596,752701396169895883961522225160),(1597,69826572148783),(1598,102266125508775),(1600,216059739791394),(1602,128657893621796),(1605,8855473082259450224692),(1606,128654940856372),(1607,869298094457921700),(1609,13624737991),(1610,69826169856062),(1613,8389091381),(1614,29017651170518961221894172),(1615,4169256928723025199151),(1616,8855473099851636269140),(1617,3578961118364319547417),(1620,8389091373),(1621,1769983378134097948),(1623,1765480878152605755),(1625,572025879736836155),(1627,737844302235972945069583220773),(1628,139104395993276),(1631,810733705035440277),(1632,423388948615307290),(1634,8892344072205176938656),(1636,14497259589),(1637,69825901322319),(1638,71333560148283137287602345),(1641,1765463285496799278),(1642,869297544567750809),(1644,5503361059),(1645,139104395993269),(1646,8389042221),(1647,1459212463790161989),(1648,77379554463061318086918296),(1651,8744810636617775857818),(1654,1067456478330593434),(1655,83419460514522278003908626),(1659,1153060606049755323),(1660,140754468511931),(1662,140754468577477),(1663,139101912670389),(1666,138554371817629),(1667,959370087072440473),(1668,7181082669),(1672,3136257265096450080786),(1673,5704851476),(1674,26106159122),(1677,6577102889),(1680,382851051658977300),(1682,571987942693027887),(1686,71939609532131683140452521),(1687,4169256925424154722351),(1688,815247751231381667),(1689,69826371133519),(1690,69826572460111),(1692,4464494904794943995929),(1693,1139516821349032106),(1695,131407344656581),(1696,22971952030670855738851356),(1697,1486237360290619461),(1699,8389304397),(1701,4685725226541284319257),(1702,8389451853),(1703,68724644552745),(1704,571987942693027871),(1705,4685896383120481574938),(1706,1751970081485447198),(1708,4685905389768638054430),(1714,292768064398008357),(1719,50583239802947),(1720,1139513522209980564),(1722,126455917600820),(1723,53881774465043),(1724,292766964886396967),(1725,270246767524896803),(1726,83419017873729301931819029),(1727,8634112159975696490590),(1731,508946894698184713),(1732,3136275286093304504340),(1735,69825095778335),(1736,68725584134173),(1737,68725584175133),(1738,10403119255),(1739,8389140525),(1740,831929559864841930209755471897),(1741,1062978720179380399),(1745,7121298996997744017558),(1746,30789882634260),(1747,3800371589042483200018),(1748,2804202359321729925138),(1749,139103993340097),(1750,72846304040963891955007624),(1751,140204713017569),(1753,544968543952085028),(1754,8486367067301645451320),(1755,1080994218401947820),(1757,4464548950739855573017),(1758,1080969476370210990),(1760,8855491103258720591966),(1762,130305551278274),(1763,34155032438498081972142108),(1764,128658296160306),(1765,102265051635863),(1769,56630352207925),(1773,140754468823221),(1775,53881573171235),(1778,112162871140533),(1779,918837140670292132),(1780,1062978718233223331),(1781,1139515171880214698),(1784,23576045938032805247467550),(1786,118761551470745),(1790,8389353557),(1791,8389353549),(1793,140204712927420),(1794,6577430605),(1796,572019282264203323),(1797,7584079951),(1798,69825901109295),(1799,68727060938797),(1800,69826572116015),(1801,68725181423645),(1802,68725181521949),(1803,837759151493054619),(1805,7859195713916340969522),(1807,562985691710423069),(1808,140754468872427),(1811,101167217483874),(1812,101167217483883),(1814,69825498456095),(1815,11216124833512066236456),(1817,878300893853974677),(1818,843844),(1819,959372836119945369),(1821,8523669551),(1822,319523),(1823,7822248249101296885912),(1827,140204712665269),(1829,1071986469458370723),(1830,139104060137653),(1833,571992890495377446),(1835,959366237774971033),(1836,69825901371471),(1838,878304192523108507),(1839,810737553594581141),(1841,571989592027619366),(1842,481941790480883767),(1843,16107167847),(1845,1080956278068961333),(1846,15435915332),(1855,1144042962441273470),(1856,837768498012176421),(1860,106115020071065),(1861,918840439003750548),(1865,70126220762172394527023240),(1867,864793395117137981),(1869,1013423178809458849),(1870,873787398823288983),(1875,101167217778845),(1877,88255385108873683681992741),(1878,58829375496247),(1879,105557344608311),(1883,864779649745617045),(1884,117111613096084),(1886,1139516820879220884),(1888,860289794953273506),(1890,8707921659766498492578),(1891,1013427027838517396),(1894,414377900465627165),(1895,1067454278904684692),(1896,14499604766029345603637),(1898,18777434771310937384439321413005049874),(1899,9335137999664885350570),(1900,1085494517682479270),(1902,31132976175410885589000222),(1905,38387527320874626991898654),(1906,68725986828317),(1907,105564391546937),(1908,139104395993275),(1909,614082641869839596455638401188),(1910,140204713058491),(1912,76473265913203121821540508),(1913,139101912670395),(1914,112163139592379),(1917,58830784684073),(1918,69826572410959),(1920,846777897163497635),(1921,126452360945775),(1922,131956831412335),(1923,8633941001195530043449),(1925,1139539911093215405),(1926,959378334483194011),(1928,131956831281259),(1929,64382827035356422594650261),(1930,918840439003775129),(1931,1067459227311104173),(1932,72846562344937562890952873),(1933,56826302738952798155849876),(1934,123709353566356),(1938,131956831248458),(1940,11476992165),(1941,9445818463005819003055),(1942,1058448727910678691),(1943,869298094726373530),(1945,9371954865034578108441),(1948,1157548814259364036),(1949,117111142949015),(1951,123709353992393),(1953,140204713058485),(1962,130304208838818),(1963,9335115465171859439803),(1967,29017651170518961557438492),(1969,128654940602420),(1970,138554169589828),(1973,126452360896574),(1975,139104060276923),(1976,1916996),(1977,1080992568865448030),(1978,7181205540),(1980,128658296045604),(1981,128658296840260),(1983,76776124715054914449703099),(1984,1351748),(1985,1144028117624897718),(1987,8633941017688204460089),(1988,1053968770869780564),(1989,60480321019942),(1993,596759038692803501859083255964),(1997,508965588677697577),(1999,1085480772847411358),(2003,131956831412286),(2004,8892344068356080902325),(2006,1144042963178389566),(2007,70730646904592900950057044),(2014,614076294640320205283031974036),(2016,918840439003709588),(2017,846776247090618516),(2033,34156213039132047025881116),(2035,873787398487720084),(2036,873803341943267476),(2037,463921344858726428),(2038,1144037463138140328),(2042,76775644937549720843518036),(2051,1080992568865448047),(2052,9371999958215322099796),(2056,8633941019887630368831),(2057,8301940156211544694937),(2065,1144042962709815422),(2067,8892344072204908503199),(2070,846777897163530409),(2072,72846082535912671397879968),(2076,139653681111143),(2080,1058448727709048926),(2083,846777347407683748),(2084,102263104741439),(2088,1144030867007455301),(2090,105565599555694),(2093,8486367067297953923135),(2096,8634112159975964926046),(2097,128658296528990),(2098,123709353795737),(2100,131955422748872),(2101,7084387492799728959540),(2104,8634085149369223168093),(2105,977384485380456601),(2107,113811936993429),(2110,959372836052836505),(2112,8486367065098930667583),(2113,481941790480850997),(2114,819747498339254325),(2116,8523323606392395554974),(2125,8634112146777865838632),(2129,8707921659766699942043),(2133,954862088324022309),(2134,7822239208911122407465),(2138,77380144655277889911382176),(2139,128654941421636),(2140,8265096208206829166646),(2144,7527140881267734954138),(2148,7822239234750920949799),(2154,8633923006041897058458),(2156,1080980472224153698),(2157,9150593983987880329397),(2164,128658296528958),(2166,8265096218102433816648),(2168,1008922878186332232),(2170,1080992568865447998),(2173,918840439406518426),(2174,810731503931039785),(2178,873798943896707223),(2182,8855491120852114456682),(2183,7822284280644410130516),(2187,1085491219281576092),(2191,138554573168797),(2193,869298094726373546),(2195,178675740147740),(2198,105563922063512),(2200,72846082585455016682102953),(2202,139104396075233),(2203,314474552489445781036144640044),(2204,14227923017),(2206,1053968769259864245),(2207,864793395251372142),(2208,8670897559533371244698),(2209,55617340003330373889319048),(2210,3800466178930725363737),(2211,139104060276917),(2215,463917494420340754),(2217,3136320327037581959197),(2220,10625756950164750401559),(2221,7584145455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2440891 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24fa17ac0310ea9 0xc42d143fd8062 0x137e01885a4890b 0x1ef22d0c0310f81) (w 0xc447645a38062 0xd4601883508b4b 0x1f12301c03112f5 0xc448c46058062)) (q (w 0x1a2e01889688c5f 0xd4a346c0310f7d 0xc42ce43538062 0x1a3e0188f7e8b3b) (w 0x2602377c0311dd5 0xc45ba46f38062 0x1c3601890da8e0f 0x18ca1a6c0310699))) (q (q (w 0xc47de46338062 0x3f0474581a28063 0x251203ac02d00ea 0x16fc4a245c78b8e) (w 0x1c8631288c88b7f 0x3374135812517d1 0x2aa451685e30bc2 0x1c9e78386028e47)) (q (w 0x1bc2301cf870c05 0x444a941a5834a 0x14e611485388e67 0x1e3213ec33704f9) (w 0x19ec13d47378f4e 0x2be2c880ae84f7 0x32a02ec68100b9 0x12ec58240cb865e)))) (q (q (q (w 0x1a062c48a8a8977 0x21aa0fdc7af03f5 0x147c25043198632 0x4c619b81308943) (w 0x6ba183c3070b1d 0x1c4488641af800a 0x136e26d89448a3f 0x2512271c4e31289)) (q (w 0x13844a244d389a6 0x163e2fe894489c3 0x25122fec6011289 0x3b44a244d789ae) (w 0x39e073894481db 0x2512070c0e11289 0x13744a245bd8b7a 0x180649a894489bb))) (q (q (w 0x2512082c1051289 0x17144a245c18b82 0x182e2d3860a8b8b 0x13a207ac5a701e9) (w 0x169c27244e98b4e 0x3de2d380f689cb 0x22005c5a70015 0x169c30940098b4e)) (q (w 0x15b6725856c8b4f 0x22120d3c561034d 0x19f409846138e86 0xd162f183448263) (w 0xa52303c2b70c0d 0x16340fd4295956a 0x58c50a877083f7 0x1cee74e803a82c7))))) (q (q (q (q (w 0xbbc0db8d650171 0xbb617680b993ce 0x21643e681b50fb1 0x8620dac48110aa) (w 0x3544ca448184d2 0x1d261af83670446 0x26923a5cc270fc9 0x9042e0474d8756)) (q (w 0x164450947558fb6 0x2ecc0898af68eb3 0x2f5c69f85c1228e 0x17023adcb0f09f6) (w 0x1d7e5878aeb20ee 0x1d8e2df8bb70b89 0x3ca23bbcd550f01 0x21417082e5065a))) (q (q (w 0x1e1e1d58deb140e 0x12ea3c4c6e31a65 0x26523c6c0350306 0x1e46716878f941e) (w 0x1e5e1ba892d0305 0x1e66005800900e1 0xb7c3cdc0850f2d 0x4147f347a385c2)) (q (w 0x1eae30f8c948f53 0x315a109c2630425 0x79421442638416 0x17ac2e041e58552) (w 0x114e22988708853 0xdc23dac58f0c71 0x163c31e47b781da 0x17f42e047bd8a9e)))) (q (q (q (w 0x57c37c47bf81da 0x1f0e6ef8a6e8f83 0x18dc2a280c30b35 0x4142e040c38c7a) (w 0x166e16283708a8b 0x18de378831f1121 0x6d23e2c0e70b89 0x158c2b285150bea)) (q (w 0x1b4c33287471562 0x1f2626d85be8a2b 0x50c21982830e31 0xf2c29f80fb145a) (w 0x1f562c785be8287 0x39c2e047dd89c2 0x1f9e26985be8fc7 0x1da23f7c4e10d4d))) (q (q (w 0x178c2f08b3d047a 0x297438c86db0ece 0xd3c32f48038a7e 0x29d4231882b0c92) (w 0xd3e11e8b3d052a 0x46c03784e30b89 0x584037c0e70df6 0x20b656883b0900b)) (q (w 0x2c92147c6db051d 0x7c2112c03b044a 0x195c32f8649047e 0x214626d802c9093) (w 0x1a9a42ac6a710da 0x17ac2df485190a2 0x1fbe37f87ee90d7 0x38445a6824b0efd)))))) (q (q (q (q (q (w 0x92e36d824a90e3 0xb1401d8ef501d1 0x1a9c27084e309b6 0x20fa074cd9b1c96) (w 0xb122efc5df0bb6 0x4e4112483f89c2 0x136c76285c50b7e 0x138c35342258fde)) (q (w 0x220e44d86a690fb 0x39c43e8ba50209 0xb143db803a910b 0x1fbe1cf87ef1b36) (w 0x1ab22b6c56d1345 0x3c04007488d89b6 0x804343801c91db 0x1b8c26641ff83fe))) (q (q (w 0x3e4a100c69b0d32 0x1392212c165084a 0x345d289df0052 0x43c292863c899b) (w 0x43e2a78ba513be 0x1702272c4e10b7d 0x1dd412985bf1616 0x18144ff89038ee2)) (q (w 0x1ca44a549058ef6 0x19da48cc4c5129a 0x128c2588fa7039a 0x1804284803b0b0e) (w 0x138c34f80e10222 0x246402d86b909c2 0x3863bc85c10b7e 0x252a088cf0d00b5)))) (q (q (q (w 0x4440e6c94d16f2 0x17ac2df85c101c2 0xb1405840e193f6 0x1adc07387c50a4a) (w 0xdca058c77900b6 0x1c0a258c5c513a6 0x3843c1452588da 0x16fc26d81cc81c3)) (q (w 0x3841db87830bd6 0x23e2070c9fb120a 0x1de20e6c2d706c2 0x1b0c01685830232) (w 0x1a7e2f889948c03 0x16fa035c04300d5 0x160c2c3862709f6 0x170427d8f388e07))) (q (q (w 0x241638183850b8a 0x27ca0a5c14b1b8d 0x262a36ac6430daa 0x1e2c5f74919933e) (w 0x1dc42818b488f17 0x41945ff86050e1a 0x24d618688e0924b 0x16fa49fc6f1121a)) (q (w 0xb427e846f1e72 0xe9c726877511da 0x2e5a4a0c0810756 0x135c00743bb8776) (w 0x7414c8208928b 0x25863028774929f 0xf524b4c0811429 0xb7c040802d0342))))) (q (q (q (q (w 0xbfc67f89a505c2 0x1c9a4b9c6f1127e 0xb7c02d81891506 0xa449f82ff134a) (w 0x71c6de497b92e6 0x7414c894f040a 0x1a044bd8cdb0ea6 0xbfc49f86f107aa)) (q (w 0x71e4b980290056 0x140c5418b430e4d 0x62425b858709f6 0x25ec1d58973038e) (w 0x376c7bc41c7a0ca 0x161c3a884570c0a 0x1fc0e381890ea6 0x126a102c93f0f26))) (q (q (w 0xc8c456429988e2 0x3dd45a189148647 0x161c22b84fb0646 0x6243a682050d76) (w 0x1fc378893f0f26 0x3c42df420592e6 0x1d447f4840b01ea 0x4bc06281ed05fa)) (q (w 0x13ec23791051fce 0x2694102819d0b0e 0xbfc3c9807f0e9a 0x25cc0e38029127e) (w 0x71e26f858281eb 0x2434102c3251121 0x3d637880f50647 0x41ca205cb671dad)))) (q (q (q (w 0x371400686730346 0x126e03f8df50b0e 0x1d8a27dc4db0b89 0x6741a9467389b6) (w 0x16c04082e505c2 0x1d3628d802c8e4f 0x43543c6800b1281 0x411c0ce82e111da)) (q (w 0xeee701832d0776 0x2d0a4a0cb231bd5 0xa624b9c58717ae 0x1af424d429980fe) (w 0x181450a8081038e 0x251a24dc7790eea 0xf645bc497b93f6 0x26064a588e1129a))) (q (q (w 0x243466d898792a6 0x13743ea449b8936 0x25247cd88ac89bb 0xeec3a9894b129a) (w 0x23e21ddccdb01de 0x1f564a5894d1c12 0x243424d8cdb0776 0x25a430243bb92a6)) (q (w 0x126c4d283bb038e 0x24320e3c7790eea 0x126e4a983bb8faa 0x380c6028ac50e19) (w 0x115c38641c7838e 0x7e435a86768fab 0x7d45ea803103d6 0x13b427a85b883f3))))))) (q (q (q (q (q (q (w 0x195c0ee81f10e82 0x197c23d81d90476 0x1b2447087150e26 0x3dc01a822b1702) (w 0x34422b81d3129a 0x7740fc82f483bb 0x2f5c227811b0b7e 0x161c76386350c4e)) (q (w 0x3d416387270b06 0x20401380f90052 0x1ac4302906500b6 0x7760e387791bb6) (w 0xcb43a989e70641 0x77417282e10312 0x2046ed860520ca 0x71c3bc86b100b6))) (q (q (w 0x380c38687f3038f 0x25ec4a941c7838e 0x7e62f7895283bb 0x24443b08a3911c9) (w 0x2664511423b92da 0x1ad63c1896c89db 0x2e4a176c2ed14fd 0x16fc22b85eb1852)) (q (w 0xe427390890afe 0x1cc425d81370012 0x34015819f043a 0x16240fb80810d02) (w 0x1ed20cfcee9038e 0x107489680090a96 0x1a0410e87310976 0x16240fb8081033e)))) (q (q (q (w 0x1d7c2bf419f838e 0x43d44a944e78ec6 0x67c66d849a8e4f 0x1d7e50a8778833f) (w 0x24323b0c9811219 0x25823dac97b2092 0x2040cf875f8ebe 0x1cc425d8008833f)) (q (w 0x16242c14009843a 0x171458785c0843b 0x87610e89608e63 0xd4c0f5867705e9) (w 0x161c25182e505c2 0x1d4c08041eb8b06 0x2b540f582e50312 0x71c0cf821d0316))) (q (q (w 0x67e2f789468317 0x2ffc0e341eb8efe 0x82c5da418b8316 0x337c792421d9bd6) (w 0x35940cc8817109e 0xb1c10e83cb08f6 0x2bc4486894b0cae 0x26d415d82ec843b)) (q (w 0x8744a6894911f2 0x2bc432c890d1296 0x76c3a78629058e 0x3d0c24a80f50ad6) (w 0x8760c581c711c2 0xd4c89e874f0315 0x8760c58751043a 0x29dc0c48c051399))))) (q (q (q (q (w 0x62c10e807f0b22 0x27642c3418b838e 0x62e0c5805b0102 0x2e632183cd0171) (w 0x71e2c3870319f9 0x336c0c583ab0935 0xbb62738582843b 0x128e48e8dbb113d)) (q (w 0x2434273cca31121 0xde407a821d128e 0x8760c583ab03a6 0xeac26d8763038d) (w 0x82c3a441c799fe 0x243447c8609137e 0x1e0450786c90db6 0xeac0e9894d12a6))) (q (q (w 0x44d467f84eb077a 0x1c0e0c5821d038e 0x82c1ae87830945 0x17ac09c80d10816) (w 0x1bc426d85bf0b8a 0x33fc1d581d306f2 0x8746ed86050316 0x19344cc435d8e06)) (q (w 0xaec58b8ee3008a 0x23ec2fc8d791802 0x283c0e0891111ca 0x1160e989fb171e) (w 0xd7402284a312d9 0x74c1bc86f101ea 0x1c44349818b0756 0x8746ed87030c0a)))) (q (q (q (w 0x1fb43678696808b 0x2fd426487e10ca2 0x83410780d501a6 0xd7c1b0894b0422) (w 0x23844a68eaf0576 0xde43cf8ddb11f2 0x62c67f84eb0756 0x1160228f430c52)) (q (w 0x34e21087d5014d 0x96206ac3cd11f1 0x139c4a341c182f6 0x35606a88e0841b) (w 0x3d4022890d041a 0x1160c583ab06f2 0x71e0e387530e4d 0x52a106cefd12a5))) (q (q (w 0x52e2098415028a 0x2244106820f921a 0xde407a81c7129a 0x62c67f804509d6) (w 0x8768248952838f 0x71c0c583ab121a 0x19cc2c141c799b6 0x1ed44a9425985da)) (q (w 0xeac26f825906bb 0x102e0e3818b19fe 0xa7c7b58f33113d 0x1d4c486821d082a) (w 0x3d42c3876309b6 0x11c402283ab06f2 0x71c0c58cff0816 0x62c1d5835c843b)))))) (q (q (q (q (q (w 0x1143a8821d038e 0x241a0e3d065008b 0x1ad45c788f1009e 0x1d6c2df85eb03a6) (w 0x249412c85870d76 0x13ac1d5837901ea 0x33fc02281c700fe 0x74c0e381dd0316)) (q (w 0x1a9a027c18b0756 0x16fc2e2813916ce 0x18140ee86b709b6 0xeac0e9804f1bb6) (w 0x13e0c58cff038e 0x31417e81ed003d 0x4bc6e58241160e 0x1aec3ad87310b7e))) (q (q (w 0xeac49282590b0e 0x33fc14c807f077a 0xcbc3c981c70316 0x23ea0f6c045009e) (w 0x23e210ec96d07a6 0x7e44a9829f9846 0xeac0f681dd043a 0x25ca0e3c18b038e)) (q (w 0x13c3c981c70d6e 0x11414c807f0756 0x13e486818b19fe 0x23ec4728ead12c9) (w 0x25342038148838f 0x104c20a894b128e 0x34e14c80d309d6 0xd7c3f080d70381)))) (q (q (q (w 0x2f1459d828b06c2 0x253447c8609029e 0x1054490894711c2 0x1a4c31484eb0826) (w 0x3d0c14c906501a6 0xeac67f8045009e 0x35407a818b06f2 0x1d44486818b0756)) (q (w 0x84c4ee4045809e 0x34e4c3890c809f 0x171206ac3850b81 0x24144e78cf7174e) (w 0x3ce42e040f59de6 0x1f140738bd70293 0x170408885be8317 0x62c4a98b8f0bd6))) (q (q (w 0x706069877500b6 0x17042df83851d71 0x3d44a98b8f0bd6 0xcfa0e0c0450382) (w 0x22c22e41dd9622 0x17e4125831915be 0x1e04464890d11c2 0x1eb4448894d0f06)) (q (w 0x70402d895301f2 0x83a0e0c04501a6 0x7b6448894d141e 0xde477984eb0f5a) (w 0x8c010803e83f3 0x7b4464890d11c2 0xde40d281f903a6 0x11430a81c112a6))))) (q (q (q (q (w 0x7061eb88bc8043 0x1f42010c0210de1 0xdec3f8808b1af6 0xc1c56f8e531842) (w 0x2434470894b11f2 0x240c44885f91192 0x254c3c18a0f0bd6 0x74c0228a3b034a)) (q (w 0x44d43d78ee90de2 0x9c20440218042 0x10220fcc05b0df6 0x7e408c83ad1cbe) (w 0x83e2c181f9870a 0xc641bd8a57007d 0x232448688e111f2 0x185410781d31122))) (q (q (w 0x34c0108589034a 0x33b43bc403f808a 0x1bc2109cef30c02 0x45c65c403f807e) (w 0x45e2ab8ce10c82 0x842c4803f0f5e 0x16343b090228043 0x37a4039403f8042)) (q (w 0x149c1148052867f 0x28c02d8ef30b1a 0xd765f285be80a7 0x17e4470800111f1) (w 0x2e3c3c085eb06ba 0x1634050805303a6 0x1140d2803f0042 0x16c1bc8aa680a7)))) (q (q (q (w 0x1aa051c58d0146 0xb4c08191590ff6 0x241c52d837b14aa 0x23c415980a303a6) (w 0x15ac02988d7123a 0x28402281a50c2a 0x1ab201fc03f0042 0xefc122805397ae)) (q (w 0x82035c05b1352 0x30a201fc03f03f6 0xe48448aeb10d6 0x1cc25d81370012) (w 0x11b43bc8251048e 0x15fc03e8ef30c02 0x842c68f1d0eb2 0x2322051c3bb007e))) (q (q (w 0x78c7b7435f808a 0x22e402d43ad8eb2 0xef678e805500fa 0x28c1af83ad1476) (w 0x842c68045034a 0xef481140a3807e 0x28c46b88f10566 0x842c68045034a)) (q (w 0x155c0b186408147 0x163401f80a30f5e 0x2db447040218042 0x6943618503007f) (w 0x1144648daf08ee 0x28e0108e0306f2 0x26a408c83ed1291 0x36bc70180a30e9e)))))))) (q (q (q (q (q (q (q (w 0x1fcc2c340a38042 0x28c6d78e0315d2 0x2c26e40218042 0x107425d83851d8e) (w 0x28e016824706ea 0x161c1c28e5f0e15 0x28e051802b0a06 0x22440f6814b1239)) (q (w 0xc94486414b929a 0x1f6c1e588910296 0x18f42d380390a0e 0xe1472f80bb1d6e) (w 0x33e427585010b0e 0xde407a876f1de6 0x2c4401080450146 0x1f6c1e5814a8147))) (q (q (w 0x3d5c27480390a0e 0xe142be8e331cbe 0x13ac1d78379008a 0x161c31287791de6) (w 0x3d44648f7108ae 0x28c3b887790c62 0x3dc2051c49b008a 0x16a051c0a31992)) (q (w 0x2ee5a880f50316 0x24c207ac9f71291 0x253c07a891d0382 0x22444a682f7063e) (w 0xdc41578f550796 0x1d4c464871d0df6 0x1a8411384ca8297 0x2e04567836e82c7)))) (q (q (q (w 0x18c431384ca8317 0x62c28486a1044e 0x115c5eb844f141a 0xe1406f85871d8e) (w 0x26a44e086b70296 0x1d4c0228b510d72 0x50206fc0a30042 0x135401d814b8802)) (q (w 0x15f465f871d1eae 0x1de41d78ef3070a 0x7065eb90a28317 0x184049864d1da9) (w 0x2f6428388870632 0x24344a688911292 0x22404b803b1242 0x23240e0871d1fce))) (q (q (w 0x3bc45eb8de9007a 0x13ac4a983af0b0e 0x1d4c06f87791de6 0x11401080a30176) (w 0x18c4313818a80c3 0x11d2044cb510c6a 0x14843534093806e 0x2f5c0498eb70076)) (q (w 0xe1438e80890afe 0x843a980df00c2 0x160a030c0450146 0x2263b185bf0c4e) (w 0x2245eb81110291 0x2f5c2e240898eea 0x24e08c81130b0e 0x14c2c38f3901a9))))) (q (q (q (q (w 0xefc4d482450ee2 0x22602280890126 0x243447c837b1c35 0x18416b88c90c6e) (w 0x306447c4097808a 0xb5c4648637121a 0x35603080bb808a 0x1c4c38a853b1b8d)) (q (w 0x24744c28931041a 0x8ac5c086c920aa 0x46c07b8035023a 0x160c7638635001a) (w 0x9c06a80550b0e 0x1dd402d802901f2 0x9e05180610112 0x4647198473012d))) (q (q (w 0x11403080271612 0x156c2d380c2812f 0x8ac3b78039006a 0x264c4308c7d1d82) (w 0x360068bd71702 0x34364905512a5 0x2c2404b85871d8e 0x1140108089004e)) (q (w 0x1072006c0610146 0xcfa013c77915ae 0x3c747b881e31462 0x16342bf8bd708ae) (w 0xeec5c94035801a 0x1f422b803500d6 0x16340228f1d0afe 0x84a006c6f1001a)))) (q (q (q (w 0x15fc23881f9070a 0x13048a18290806b 0x18e422980b7016a 0x9342a5858f0b7e) (w 0x1804013800904a2 0x1f403987530426 0x3bcc3bc8035075a 0x15fc23684710b06)) (q (w 0x15405d40098b12 0x2424d40278b06 0xd60068021008a 0x87c25b842f030d) (w 0xd43a9805b1352 0x9c03e80730d02 0x16242bf846d0b06 0x114010800d0012))) (q (q (w 0x32e45748a708013 0xefa006c0090b0e 0x32e453881130d7a 0x9e77480450b8a) (w 0xf4c57685b10399 0x243447c8c5b06f6 0x1e0c0539010806b 0x3ba489a88c9006a)) (q (w 0x9c4a980450012 0x24006845717ae 0x1ebc2c48116801b 0x252481c8aca804f) (w 0x32030c90d11f2 0x240fd8009004e 0x1c12004c0210ea2 0x240c2f58dc10ea6)))))) (q (q (q (q (q (w 0x243028b5112a6 0x7ac3a99006801b 0x2d444a9800d0ec2 0x1da006c0090c0a) (w 0x1d4c3d84021808a 0x8e44a9878303a6 0x464089858717ae 0x843ba87711352)) (q (w 0x3600680090c0a 0x161c2bf807d09bd 0x15fa010c0e70e62 0x9e26f83850e62) (w 0xb4a01fc03f1191 0x1ae3c1865d0166 0xfa03bc1c50ced 0x6ac1dc403f8e42))) (q (q (w 0x43a41e5808985fa 0x3cec05f803f0ea6 0x1aa013c0270afe 0x1d4c5c8403f8e42) (w 0x16fc2f5803f012f 0x154013845717ae 0x843af8379008a 0x19f403b40278012)) (q (w 0x1441a68d7f007f 0x28e0e1818680ef 0x2d6155825b0e71 0x1d4c05a8f7b0145) (w 0x17ac12080ad00ee 0xdac0768105091a 0x13fc2df812f06d2 0x115c5eb87311de2)))) (q (q (q (w 0x9c2c1858709be 0x8450a875f1de6 0x860228009001a 0x7ac3be80a70561) (w 0x15fc22b809712f6 0x9e004802109be 0x2fc03587530111 0x7ac3be857f1e76)) (q (w 0x154390897b0796 0x115c04b806a80ef 0x1f43af837900ee 0x7ac3be8055004e) (w 0x114390802112f6 0x9bc48640278012 0x25ec0f5877d00d7 0x25c044c00900ef))) (q (q (w 0x84013858708ae 0x2d9a010c6f112a6 0x1714013c88501da 0x123c265409789b6) (w 0x13fc5c080f3044e 0x32fc2bf814117ae 0x137c19d83851c66 0x1cea039cbbf00e6)) (q (w 0xdac2478fe70a5e 0x13fc5c080f3044e 0x160c2c384df17ae 0x1b245df83c700e6) (w 0x25c4bd81eb0796 0xebc04b860b12a6 0x8435887791de6 0x860068009008a))))) (q (q (q (q (w 0x232447c82b50d11 0x28e3a98b8e80e7 0x15f403e8a1500e5 0x1ce022872105da) (w 0xb3c02c8e810cb5 0x41845c785290396 0x4e42f580f1015a 0x115c5eb87310b7e)) (q (w 0x3402280730b0e 0x2401082ed09be 0x8247f640598de2 0x2f405f89bf0e3e) (w 0x14c2c3857f09be 0xefc57b8245049e 0x388435887790126 0x840068009008a))) (q (q (w 0x14c02c895280a7 0x232401a80a280a7 0x84029804500c2 0x18610e891080b3) (w 0xb5c2cc8a8d05a1 0x1c84464897b00c2 0x14c0108009008a 0x1bc400680590d62)) (q (w 0x2f5c3b1400d92a6 0x3bcc238843c8043 0x17ac2e080e70ebe 0x25c7794053808a) (w 0x2d4430286b10ef2 0x1d7c073837080b3 0xe1472f875480c3 0xebc23887590b0e)))) (q (q (q (w 0x16402280611de6 0x3bcc03e875e80b3 0x1862c887590b06 0x340298a9100b1) (w 0x1d4c4a440538012 0x161a039d03900b3 0x11c42a981710316 0x1ac43bc8ef3075e)) (q (w 0x2d443028061041e 0x182c0f5808900e6 0x14c0228009001a 0xf4c335400d92a6) (w 0x232448688f90b82 0xa7c48640538bd6 0x1ed4022800d00a6 0x364a98009001a))) (q (q (w 0x244a340538e9e 0x26640c7817e80c3 0x19343a38569184e 0x1fc447082170566) (w 0x3c4436b8751103e 0x2f644a48a5d138a 0x17b449083190e9e 0x18a44a680610be2)) (q (w 0x3477683551192 0x6e452f4061808a 0x28b418c82b30daa 0x25344708949182e) (w 0x14c3a886291242 0x1c8403089471192 0x114004800d1dda 0x1d440d24061921a))))))) (q (q (q (q (q (q (w 0x18603086f080e7 0x34bc2b4818f132d 0x252c3a38a831842 0x13b203ec2b318b6) (w 0x19343a38569036a 0x2f6422880898566 0x1254314874f1292 0x25344a385f10bda)) (q (w 0x3477688c90c52 0x28e004804500c2 0x1a542b4818f000d 0x3dc43a38a831842) (w 0x297a003cc5b1296 0x187430d85370a7a 0x63c34a865a816b 0x16b43f28079109a))) (q (q (w 0x2d42e585cf0b56 0xacc0dc87470c9a 0x15ac22880798632 0x3bb44a684950c52) (w 0x24343a7894917b2 0x2439080a3128e 0x18400680451192 0x17b404440618de2)) (q (w 0x26e434f40898be2 0x297c31186210b9e 0x101c1e8807c8147 0x23e44a6894b11c2) (w 0x5ba03ec90d128e 0x251c470837903b6 0x1e742b387751b6a 0x2bc403e87470e22)))) (q (q (q (w 0x1c8411a80530c52 0x23240308a3b0012 0x32da004c045001a 0x2384411849f079a) (w 0x2f6c0c78c271292 0x253447c837b14a6 0x18a400486930022 0x28ec029800d1192)) (q (w 0x28a004c061008a 0x11629f8a750daa 0x112004c0091219 0x1163218a5d0dae) (w 0x2600687510011 0x32029c3cf193d 0x2a4a004c00915e6 0x1d84828400d856e))) (q (q (w 0x18662d80090cae 0x1f6134808519cd 0x13a051c75300c1 0x2de43668e0b025a) (w 0x291c49d404f9512 0x63c86c804f1252 0x39fc62d8659032e 0xcbc03e40b59012)) (q (w 0x35c472680ef00c2 0x2bc432c818905be 0x2405a83ab0146 0x164c2cf406186aa) (w 0xeac32c818905be 0x63c02740a38c8a 0x436205ac659032e 0x443a05bc0090c8a))))) (q (q (q (q (w 0x39fc3ae86cd1532 0x252c0308009016e 0x151407386fa80c3 0x136c2718ef3005a) (w 0xffc36040b78b7e 0x17f42c7803b044e 0x214205dc46b016e 0x21dc42440bd9352)) (q (w 0x371c4dc89230826 0x35642b087b9039e 0x248449a84650fda 0x1b6430a80bf8496) (w 0x39c8a040c38db6 0x2dc05e858f075e 0x30c443811d08d6 0x1b6405f40c38d92))) (q (q (w 0xc3459640bf8db6 0x30c05f80d591c2 0x1b4c02c40bf8c2a 0x25340048933017e) (w 0x371c38c40bf80c2 0x158461f40c38a82 0x1754081857481bf 0x37c111829b082a)) (q (w 0x18546ac40f18ac2 0xec07685c081e7 0x40e38086ff01ef 0x446081846b016d) (w 0x16ea05fc0bf0f01 0xdc406880e3087e 0x44e34989a91382 0x13142dd80d91435)))) (q (q (q (w 0x2efc3dc81130d4e 0xf2c05d89210ac2 0x20844ae88e111f2 0x1b643be824b100e) (w 0xea05dc6c90da6 0x2449941138bfa 0x73c2fb8fe2822f 0x4662b080df0efe)) (q (w 0x119408c8a17016d 0x1c7401d41199e16 0x46608c89208237 0x40e37f81130205) (w 0x1cbc02d412f8e02 0x5261d587870273 0x2ec08b811911f1 0xf4c1ee83cb0012))) (q (q (w 0x2fc4a6806107b2 0x39c0604061921a 0x2f42fe858f075e 0x2ee097846b0222) (w 0x2bf2030c06112a5 0x18437840bd861a 0x2fe3a9898080c3 0x1e02060c8650185)) (q (w 0xf2c4a040c398ba 0x2fc62e89150186 0x28c47040bf92a6 0xcf403e40a39472) (w 0x252a03ecd7105be 0x401c486894d0146 0x28e05f89530012 0x232203ec3ab00f9)))))) (q (q (q (q (q (w 0x252c4a68c5b016a 0x342402740b592a6 0xd5405a40bf99b2 0x220402740a38146) (w 0x2864233819a816b 0xeea061c713014e 0xa2c0cc41118146 0x3aa08cc71915c6)) (q (w 0x219408c85410d9e 0x299c22f8a6f1022 0x2a0c5f782c11726 0x261412a89070c8a) (w 0x44448e897f1286 0x125430a8009058e 0x1e2a075c0a300c2 0x3ac1dd897f04aa))) (q (q (w 0xea051c0a30012 0x2dc4968b690b1e 0x393402d86b901ce 0xb6c2bc40b78756) (w 0x30423385d10cbe 0x1b6444387ed0ac2 0x39344d480f90db6 0x2dc03084950c2a)) (q (w 0x2de4a681170146 0x1d4c0de8e5311c1 0x27c43e640c183b6 0x22b40ca880b0f9e) (w 0x23243128cd90182 0x221c1258033103a 0x1b6436980bb0ac2 0x45c36989490db6)))) (q (q (q (w 0x2de4a680a3016e 0xf2c1ec814911c1 0x2dc05180090f02 0x3ae0be81ba8183) (w 0x113432d85a90e1d 0x15843a3800d08be 0x19542e885788223 0x314c405805f1372)) (q (w 0x120c08887430f9e 0x26543ec87f110b2 0x198405d85611dfa 0x2acc6f840bb8632) (w 0x25245ec8b1d121e 0x22041ee83d90176 0x18943bf8781108a 0x28c03084951192))) (q (q (w 0x30408b80b7129a 0x692030c6f1121a 0x1d4c06a40a38ea6 0x92c07880f2816f) (w 0xf4c36d86d9016e 0x1d4c47040b791f2 0x24cc05b830d0177 0x3c140308009129a)) (q (w 0x1bc40309055121a 0x38bc20a406192a6 0x336c03040b7882e 0x3ce77480608183) (w 0x240a01ac0351191 0x2e3c01a85eb0f5e 0x254c06080f300c2 0x44689685c0806b))))) (q (q (q (q (w 0x236208cc6451275 0x349420988bf06f6 0x69406a887904be 0x44fc507890d1476) (w 0xd489a806081ab 0x4be6928ee2806b 0x15846e94149910e 0x5c62328d9882df)) (q (w 0x29a01ac7530069 0x1fc416187d108be 0x1e0432286e50e8e 0x15844438a43141e) (w 0x41842f5890282fb 0x3cc01a80610f5e 0x15842ea8ecc82ff 0x66e68487e08317))) (q (q (w 0x271c0dac18b01be 0x6e46aa88328373 0x23f20dac887036a 0x443a0bed05b02fa) (w 0x5f44b741b9a012 0x1b740da906a82fb 0x233c15a88fe836b 0x2bc43a3817d036a)) (q (w 0x2406081b90ac2 0x306079817f006a 0x242c2b08cdb04e5 0x2bc40bf80f30182) (w 0xd60308009006a 0x30615c8d110b85 0x294a01ac03512a5 0x3ce15a837b196e)))) (q (q (q (w 0xd603091350069 0x2592030c75301a5 0x320403340d3816a 0x34d4440899518de) (w 0x5f618c88451c5a 0x5fe467872d1195 0x2fba0dacd430e51 0xd6c10889951902)) (q (w 0x27745a58c7b0f02 0x245448b88f3080e 0x13a0dcc91118ba 0x12ac4a486671c7a) (w 0x252c8038acb15e2 0x6ee4a98061129a 0x14420dac1b5014d 0x199c1aa817b046e))) (q (q (w 0x27744eb8a830266 0x244c32b81b91ee6 0x6ec4858915122e 0xd44a990070012) (w 0x251a030c06115e2 0x5f44644133806a 0x297c61c862282f7 0x1c846ed817a82fb)) (q (w 0xd430289531bb6 0x4cc08b894d00c2 0x32845954061921a 0x6e68a9806682f7) (w 0xbac13382b51085 0x17d42f987810a2a 0x6ee57f8a210c86 0x24fa030c0610de1))))))))) (q (q (q (q (q (q (q (q (w 0x359432c41c18ea6 0x1054232857a8397 0x1f840be8a5f0a86 0x219453381cb1872) (w 0x24cc48680610e22 0x35544ca877d0012 0x5f62f985f50dca 0x5f43c083d90175)) (q (w 0x1220bec90d0382 0x207c40e8261108e 0x2b2c669803313ba 0x19947c58c951c1a) (w 0x5f44a486dd1472 0x17cc486894b18b6 0x66a0bec1330bea 0x32043a3419b94ce))) (q (q (w 0x72e0c986588383 0x418c0be875300d5 0x364660406b82fa 0x1ac4a940d98aea) (w 0x5f632281ca80d7 0x214c61789e9035d 0x15942b187e11b52 0x15dc1658f74835f)) (q (w 0x30bc3a382b91a22 0x66c68486451102 0x54441480b68337 0x3662b080d88397) (w 0xcd444381cd900e 0x12b20e7c5c90bde 0x1ac472641e38bb6 0x43f681ca83db)))) (q (q (q (w 0x21741f28b4b0a32 0xc3447b910f158e 0x242c46f893907b2 0x193c09341cb926e) (w 0x23ec4b1830d0576 0x17d4097412791ca 0x23f418682bb158e 0x35bc58a41f991ce)) (q (w 0x3b7453041fb8e8a 0x1fc461c81fb0e8e 0x17cc2fa87910692 0xc34321864f0f06) (w 0x1f248a3420991b2 0x1ac358820d8bd6 0x1ac0f68b8f00c2 0x28442a241ed80c2))) (q (q (w 0x366c7258ef306e2 0x1a9c26d887d004e 0x1ac03086b10dda 0x83c0e980d4841f) (w 0x1ac34987110cc2 0x356206ac1ed00c2 0x232c1ec8e0d11a6 0x28da107c8e512c6)) (q (w 0x1512108c8df0852 0x1b242f5887d1c96 0x84e35887810f06 0x1d1c0cb89f10019) (w 0x190c4408c8118de 0x39643f889950372 0x84c84083db0cba 0x1c841078e2d0422))))) (q (q (q (q (w 0x354004803503da 0x1ac03086b1004e 0x6e66408994801b 0x190c72c88810e8e) (w 0x84c1f483eb041f 0x236c46189130566 0x184006890b1222 0xd40f6872100d6)) (q (w 0xbba006c0d50012 0x3cc3a388bf1dba 0x2654104881f0c86 0x38b450781f90dd2) (w 0x1c840938a3b227e 0x2d2c72c8edc824f 0x244c32182ef15da 0x244446d88c311e6))) (q (q (w 0x74c51d81cb024e 0x7b439080d5001a 0x18438880350012 0x182006c06b0d26) (w 0x105206ac06b0e66 0x352093c14f06fe 0x13843e2400d801a 0x1004110803b005a)) (q (w 0x1c74779837106ea 0x3563588027012e 0x35f202cc0590019 0x31c43f0887f228a) (w 0x53e3f687f90c86 0x1ac447c820d1845 0x184035800d01aa 0x38b47068c6e8397)))) (q (q (q (w 0xd241c78881141e 0xd240a741d39182 0x20a407980b70c32 0x76c3c887ed103e) (w 0x2d2c1f28127141e 0x1c840e982cf1846 0x45c09980590396 0x3543498711006a)) (q (w 0x166030806b001a 0x1641e980d511f1 0x254c030806b001a 0x144a006c6f1121a) (w 0x17bc2b08813039e 0x4cc2f78c230b92 0x18438880091266 0x166006806b0d26))) (q (q (w 0x9ac665844312f9 0x144c0f185730b66 0x3562f785611026 0x16448589110da2) (w 0x1a4c38880350012 0x254c006806100d6 0xd63cf84d0801b 0xaec4204059801a)) (q (w 0x24ec46f805911f2 0x166006877b0012 0x252c2b0860917dd 0x343148059006a) (w 0xd8406b830e806b 0x14e15d805310e6 0x376c00687510069 0x33ba01ac00d0f3e)))))) (q (q (q (q (q (w 0x21a43e98aa30ffe 0x37c2b981fb08be 0x2a543298d770e8e 0x15842e48645180e) (w 0x245c49e897911d6 0x1f4458405992ce 0x35dc0778e4d1b52 0x301c2ba88e50baa)) (q (w 0x191406f8d7100aa 0x29c22f8a830312 0x3431481170ac2 0x1fc2030c0350012) (w 0x23cc035c0fd0f8e 0x71c46c8407088e 0x158454180a700c2 0xd41638059022e))) (q (q (w 0x186004800d0c52 0x217c3ec81fb1a5d 0x3442dc84cf10c6 0x14dc6b8845f0f2e) (w 0x17241d580550ae6 0x180c47f8c070f8e 0x18448a896511d2 0x16408b80df0ac2)) (q (w 0x343148035058e 0x1f4403540618012 0x2fbc15d82c311b6 0x17242b9845f0a6e) (w 0x34bc4ca406b8ac2 0x1f1c15d807d81e2 0x245447486030842 0x71c2e4853700d6)))) (q (q (q (w 0x158403083551486 0x18a41638059022e 0x1660048035001a 0x16602c8f430019) (w 0x164030c7510019 0x1ae6bb8d1080b3 0xd431485c9128d 0x32068c117001a)) (q (w 0x2f6432c40d78e9e 0x35c40c480d701df 0x1584068857500aa 0x34608b800d0c52) (w 0xc3415d80b916ad 0x18a405cc8df11ee 0x34bc10a40f1858e 0x2fd43f083670fea))) (q (q (w 0x191c05e805306fa 0xaec3a386430c92 0x239447d83c1061a 0x17242ea85d112ce) (w 0x2436880f10ac2 0x16400886930c52 0x3c60688035001a 0xb1c31480b91215)) (q (w 0xdfc1be87e08173 0x2f402180531a2a 0x119c22f86430c92 0xaec2b985750e8e) (w 0x239447d83c1061a 0x1f205ec56112ce 0x14dc47c8609079a 0x2f418687c7129a))))) (q (q (q (q (w 0x238400686290022 0x2407880b9121a 0x34401a800d00b2 0x151c555403580c2) (w 0x16649c88ab1f12 0x1e8a01ac0350de1 0x420c49c407d86a6 0x239a05cc93b11be)) (q (w 0x1d1c15982b9229e 0x2bc405cc0b90316 0x18a43bd800904aa 0x35c01a800d1192) (w 0x3463cf8b50817b 0xdec1e6805315f9 0x190c48988e711fa 0x25343a386490c8e))) (q (q (w 0x440688a3b04aa 0x18a43bd8009017a 0xd400688c90c4a 0x14e006875101ae) (w 0x3460cb838d1575 0x1694159874f1059 0xff42b080351192 0x34314800900a6)) (q (w 0xb52029c00d0ea2 0x191c078c31d0d56 0x1d0c06f823519b2 0x172418c8a7281bf) (w 0x37c3a382b311ca 0x22403c40df99b2 0x24e449e80d1008a 0x24dc48588df17ba)))) (q (q (q (w 0x1e62b080de808b 0x1e43688feb1225 0x18a43a780450316 0x2f400887211192) (w 0xd4029800d0012 0x3043a3404580c2 0x1e60c5819a80c3 0xff41598c531fd5)) (q (w 0xff42e485a5034a 0x1a2c06b87510762 0x2324022862f00a6 0x340048629006a) (w 0x265404783768013 0x48430e400d9002 0x1d8c34e40358be2 0x1dd41298db7076e))) (q (q (w 0x1ecc5b28dab0ee2 0x30f447040458012 0x22044c95300a7 0x22447c408f83aa) (w 0x36ac044c94d1296 0x1d4c00487b316ca 0x1dfc198894a817b 0x401c47c82b50e8e)) (q (w 0x2f44a98af11192 0x36ac3d98b65011e 0x252a022c0450012 0x2534029c8f900a6) (w 0x16fc78b8db6811f 0x2a245bc85eb0796 0x35e63d8abe81a3 0x2206fc5611265))))))) (q (q (q (q (q (q (w 0x14ac4a540f39b56 0xfac54c80c281fb 0x3d44708e111296 0x1854803894d1266) (w 0x3ba061c0bd008a 0x2f40048abd0312 0x2d9447f40c38186 0x2fe0048aed017e)) (q (w 0x1ecc05f80df01f9 0x25344648af10012 0x254c05e80450186 0x2de2022c0091b56) (w 0xe7205ec93b06da 0x17c40582d3047e 0x2fe00484110eca 0x286c491805f1a29))) (q (q (w 0x43f4456405f88ca 0x60c13689e08187 0x240454f8c57140e 0x259c07083cb07c6) (w 0xcdc1da804511d6 0x34428f40ef8012 0x1a3c06e800b200e 0x1e34325800f1762)) (q (w 0xc6c54f80db0f2e 0x3d60048337076a 0x302a07eca0311f5 0x3842f780fb0a56) (w 0x11407a8b9901fa 0x7742c140ef81de 0x137c047868f0afe 0xd72047c0ef008a)))) (q (q (q (w 0x3be00483a50162 0x113c04d814102c5 0xdcc5eb81150abe 0x160c02d85231b8a) (w 0x11ac3bc85090afe 0x25ec30586c90796 0x241d280ef03d6 0x160a04dc04509be)) (q (w 0x3be2bf80218042 0x1df407ac25711c1 0x3bc08ac1eb12f6 0x3be02284df0136) (w 0x240408bc3e301c1 0x23a090c8eb12ce 0x1494071408f81de 0x16c69d83710a72))) (q (q (w 0xbd400483a5177e 0x7ac4bd86c90796 0x16a077c045011e 0x3bc058c0b10fc6) (w 0x1a077c009074a 0x2324182877d0166 0x12542b581eb12f6 0x3444a54007808a)) (q (w 0x3bc003868f129a 0x1e04780450012 0x2a7c0c480dd0201 0x1e00480070616) (w 0x23e00380450229 0x2ce00480dd05e9 0x238447c811701ad 0x2cc0d28a3b0242))))) (q (q (q (q (w 0x1e0478007008a 0x2384047c11711f1 0x241d280b08167 0x239406b88fa8163) (w 0x37400440d192ce 0x23e458086d31292 0x28bc3cd89da81af 0x2aba06ec009076a)) (q (w 0x272c15980ef9a42 0x69447288931196 0x1dfc403824a8203 0x17bc40980d501b2) (w 0x3562b081010b92 0x2c206cc4e501ed 0x1141aa893301aa 0x40207bc693000e))) (q (q (w 0x6ea080c9370ac2 0x240446088fd0da6 0x6f208bc0090822 0x1df449981d91102) (w 0x206c07a88c911c2 0x2d2c69a86d30fe2 0x253447c8c7b1602 0x3dc51d811501a2)) (q (w 0x1c02281a503b6 0x232c68480d281a3 0x1d5a069c96712ca 0x2abc0a6823f0bbe) (w 0x233c15983471a72 0x1d9454488e9112e 0x3d60d280090822 0x1dfc11f86e318e1)))) (q (q (q (w 0x34e46a58aaf029a 0x2264159834700ca 0x3d4475897911a2 0x342405a40f7834a) (w 0xc1c6d281b8816b 0x191415980650e8e 0x23ac4bc88d11132 0x2d44a54115834a)) (q (w 0x17d42f981151192 0xd5449980d301ee 0x3440038045034a 0x2f605e893c81a7) (w 0x17cc05e80530229 0x34c5cc80fd0bea 0x14e022800701a2 0x268c1e5897b0161))) (q (q (w 0x1c06e89db010a 0x240298337008a 0xaec1f18682800f 0x2f66198e631802) (w 0x34658e80eb0a29 0x253400380d700a5 0x312c2798b18800f 0x22b442588c9032a)) (q (w 0x12544a388e110e2 0xc2c003856b0136 0x14e4a680450012 0x21c402b87cf1a35) (w 0x231c455888f2156 0x15e06a810111be 0x268c78580850c95 0x15c49e409b8012)))))) (q (q (q (q (q (w 0x1e0c1e5809b01aa 0x14c34983552082 0x14e0588007008a 0x14c022819f0161) (w 0x15e3a18d1a80a7 0x22d417d8c691a35 0x2a2443882b30dbe 0x34e2f7817f1656)) (q (w 0x233c625838514d9 0x14ac58884b1116a 0x241d280d30ef2 0x11407280e10796) (w 0x225a069c00700a6 0x35605a88b513d6 0x1a640be818d0a21 0x323470886970cb2))) (q (q (w 0x116c4678f631142 0x34c49980f501aa 0x14c0728355175e 0x22fa069c007008a) (w 0x34c06ac8e9210a 0x34e4a6800700a6 0x34d42f78a5d0751 0x2a243668729014e)) (q (w 0x277206bc8b1116a 0x2de436683cb04c6 0x15842e485b481bb 0x2406e894a81eb) (w 0x14e4a680d300a6 0x114029808f128d 0x2d340e68870811f 0x6b40e040d38b92)))) (q (q (q (w 0x24cc04588ad0f9e 0xf8c5a580010496 0x2c047318c010576 0x14c047894711f2) (w 0x23840038baf008a 0x1144a34007929a 0x26a4057892080a7 0x11407081430ef2)) (q (w 0x23e0048343074a 0x24ca069c5ef01a5 0x1c02980d3011e 0x23e47080b106aa) (w 0x1c6462584990321 0xe7411e802303ce 0x1fb46d981091076 0xacc469819505f6))) (q (q (w 0x384400484110eca 0x40620c800881ef 0x232c07b86d902d5 0x28447288b10202) (w 0x28b4490410986aa 0x1ae407c867f02a6 0x28420887791352 0x17bc8208009074a)) (q (w 0x22ac07b88c681f3 0x34c7088b4d01f2 0x3e61aa80a11dfa 0x19c3a380bf0f9d) (w 0x2fe15988811902 0x45600483a51009 0x3e408a89a90d1d 0x114003808f0212))))) (q (q (q (q (w 0x315c39282c481f3 0x3a2466a89a91e52 0x3e447041098012 0x3e604780070212) (w 0x23c07c81090349 0x5dc027408f800e 0x232c68489dd1506 0x3132027c965060a)) (q (w 0x142207cc04f0bde 0x12c449485911e2e 0x14ac1e581431622 0xe9402280e10ef2) (w 0x233a084c0090686 0x20ec43180bf036a 0x2d343f687d9132a 0x24cc08acd351c22))) (q (q (w 0xd5402780f90212 0x2d445f4121808a 0x424499812111d2 0x1140d2804f01f2) (w 0x3e60478355000e 0x24a432c87411435 0x62449980551506 0x42666a907d13b6)) (q (w 0x241a180f90156 0x23a207cc08f000e 0x5fc77e85fb01ee 0x34d407b4121834a) (w 0x48429588e9119e 0x6941aa856b01ae 0x34c03c88e881af 0x35203cc1a502fe)))) (q (q (q (w 0x35c4998079022a 0x1e61aa81a501ca 0x1e405583390211 0x284022800901f2) (w 0x1e64a6808f000e 0x1e44a380450165 0x44d0408f808a 0x239447d8d5107c6)) (q (w 0x2b1c069836c8003 0x23da059c5ef13f6 0x206c05e88c1017e 0x26543f8883b100e) (w 0x34d47088d510fda 0x404780b303b6 0x69400380a11476 0x7ca059c04500f2))) (q (q (w 0x2f8c033874700be 0x23046d982851016 0xb3c7408ff5114a 0x28ec00087650166) (w 0x1c0508079034a 0x2b9a02fc08f008a 0x22046378383032e 0x315463d8b4b1a6a)) (q (w 0x17c46c88bf11be 0x69451d8001011e 0x11400380a100f2 0x17e62a819a8003) (w 0x183c00381010001 0x11400480010156 0x38a000c94d000e 0x16c2c3830108da)))))))) (q (q (q (q (q (q (w 0xfbc1d28b290ea6 0x1c52003c009106a 0x10cc80380678506 0xfbc1d283330ea6) (w 0x401c2db40798012 0xfbc69d820b0ea6 0x2c9c03c80010012 0x2441a8385000e)) (q (w 0x37c2003c0450002 0x288448783e71c7a 0x1e663d864313ee 0x23ec465831503be) (w 0x1c00082e9008a 0x99c2fa8842811f 0x1d4c47e8a211562 0x2ce69a82e90822))) (q (q (w 0x161a05ecf031655 0x2fe23684e30ec6 0x3ec4a48a570459 0x2d2c781877f1192) (w 0x1d4c059889118f6 0x38400380010012 0x2322003c08f008a 0x37c2003c0070c6e)) (q (w 0x2ac44878267025a 0x30ec32189f7163a 0xc7c440875312c6 0xba444988cb126e) (w 0x3d4499408f83b6 0x2c600483a50162 0x225449380651a25 0x1dfc5588c8b1942)))) (q (q (q (w 0xc7c10740d38ea6 0x24cc44882d718f6 0x17d447c88c91292 0x34e047875301a6) (w 0x1944408c8101dd 0x2cc6578895056a 0x1e0c5588c8b1942 0x2ce69a87530efe)) (q (w 0x24e206ac11711ed 0xe0c638407980f2 0xad462a80651a72 0x23346ba80d081af) (w 0x35c44a40d19916 0x1e406882b5041e 0x35463d87f11036 0x76c17480b30bea))) (q (q (w 0x2c406984950ea6 0x1c004808f1a6a 0x231a03cc0450002 0x2882059c88f063e) (w 0x23346ba851501d6 0x2254321851481a3 0x2cc068831f056a 0x31ec5a587f11036)) (q (w 0xba469a807911f2 0x34c24a875303b6 0x4003808f0162 0x15c17d4079808a) (w 0x24dc4588065011f 0x2aba058c8931196 0x229444488c100ae 0x15e0618e811fea))))) (q (q (q (q (w 0xb4353852d0f91 0x3b4073803b1352 0x2cc07a817a8167 0x34ec3a982270a72) (w 0xe941f788351e16 0x1e416780b100ae 0x11400380010012 0x13c18f805e80f3)) (q (w 0x259444988cb126e 0xd2c59581b4809f 0x5fc0da405f9276 0x66c44b40b1919e) (w 0x208402f8c5501ae 0x2d2c69a8c7b132a 0x2c9c033843280bf 0xccc1d283ef106a))) (q (q (w 0x208405840678012 0x34d406a8caf00be 0x401c0338f7321ea 0x1e4000804f0ea6) (w 0x225a02fc045000e 0x208405881b5063e 0x43d402f88f9195e 0x401c55c80671a6a)) (q (w 0x1e402780010ea6 0x22d2027c045000e 0x30c05a82f1011e 0x116c4ee88ce80bf) (w 0x24cc69d820b00be 0x13c167805707de 0x1c000800900f2 0x14e40594007808a)))) (q (q (q (w 0x20d47858d3b044e 0x14ba027c00907de 0x248429889490912 0x49401d8a2d0c42) (w 0x1b4c3c18843023a 0x14e436486db0db2 0x2cac2f7860b044e 0xfbc41a804f1a76)) (q (w 0xba4004841106aa 0x14c00088f9009f 0xedc02d4057808a 0x164405780bd04b2) (w 0x15c16787530602 0x1c029804f0012 0x2ac2003c0450002 0x23dc3a988fd022e))) (q (q (w 0x1140008053009e 0x112c576404f800e 0x2f743bf8a2514ba 0x1fc442b8ca11272) (w 0x231c69a8c7b1696 0x16e558894880af 0x232415a8aff0a29 0x1d4c02b894917b2)) (q (w 0x40298007009e 0x82c4ee894a800f 0x400483ef1a76 0x1d4c47c8007200e) (w 0x124510404f8002 0x1fc44a4881b1296 0x2bc463d8b4b1a6a 0xb3c0ed8753200e)))))) (q (q (q (q (w 0x41748045009e 0x26a003c053000e 0x11600483ef0616 0x114024c9e711f9) (w 0x2af40c4819d0ea6 0xfbc69d40458012 0x11479488f90012 0x40048007157a)) (q (w 0xc0405f88ec808b 0x16a027c009076a 0x13c04285c10bd6 0xcac3a98053017a) (w 0x2400080071d7a 0x298a022c04506aa 0xbf2027c009076a 0x3ca433a804d085e))) (q (q (w 0x26409e85c0809b 0x2140268e3f05fa 0x3e9c1e580bd009e 0x3af4022875300a6) (w 0x24003832b157a 0xed409c40458002 0x1c02280010012 0x240038abd0916)) (q (w 0x237a000c94d0002 0x44a9400780b2 0x386a022c74f0003 0x1dd41bc83b70a06) (w 0x1e844f783091476 0x69400080091192 0x24dc0b78962809b 0x4464862911ca)))) (q (w 0x2524768800c809f 0x14dc6368c31006a 0x28ec5ef88e10b92 0x18a43bd82550612) (w 0x13c0d280091192 0xd8002 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139654957236345),(3,72544183289048721295474772),(4,2072768),(5,878288799226093659),(6,5132043910464229323839994220978289),(7,959373385405841557),(8,17114734827),(10,905329640121639065),(16,7969952816527540961370),(18,224855228514332),(19,8892393622245230207066),(23,110621398472194730939392031),(24,58035154771588933066358932),(25,222656339492894),(30,13020446739),(31,8892402627246200004771),(33,279253966913708051),(34,139104328933497),(36,126456319918116),(38,9335133482317805682809),(40,12215083159),(46,72846303955395498699202713),(48,29621818896375254859661340),(49,562996688168656921),(52,1724207861448344020639297109688338),(53,29621818837829559215472668),(54,683368291194011359987143745544),(55,71031328720392280591245402),(56,873797844385079445),(57,17114234937),(58,7527145386516227129506),(59,1008911881862111323),(62,4746608791866524039987327231393944),(65,1058458074095050908),(66,116558635663509),(67,7158160958848528326809),(68,1144046262452437174),(72,123160269275287),(73,959376684477554778),(75,8892393622246438428762),(79,72846082607973014214877320),(81,15503622201),(82,2576103732866613917946353115611182),(83,876612),(84,4464440851152175808532),(85,7416460412427028340857),(86,131406673731742),(91,752701396206816400304110895136),(92,579425459442425006097544396853),(93,1892406),(96,242661940399106091659307532316),(99,557138306830746684840423358600),(101,72846082571938719637774489),(102,29017651170518961222033452),(103,918837140468916378),(108,1058467970773532762),(109,869297544567791779),(110,7121285485096531271787),(111,14227824723),(115,102814874558554),(116,71939794188746145781997658),(118,102815008776282),(120,2008169023540219681743914255351842),(121,16980467937),(126,76775645036649803769364576),(127,85232590976020240381853719),(129,72241988732143958209445978),(130,873801142919979098),(131,6166129846188831387078019269328925),(135,633898146676455130863257477283),(136,999904681198288986),(137,1013432525530710106),(140,128657088340052),(141,8670897558983346995354),(143,12885925947),(145,837769598329659446),(146,8523096095),(149,8389410861),(151,2576143350272859703855555109339166),(152,633898146602650122576448626857),(154,572025879736967271),(155,76773873942032803559751850),(163,12886425725),(164,21103766325435267763936399976200331314),(165,67102282895142189979091094),(171,713082479209485262695969333276),(172,9298113881829974696000),(180,105565331324985),(181,69826572566607),(182,1135017065582338117),(184,831929559864882464256004792345),(190,7181017129),(192,819750800968704165),(194,100067035119783),(210,12215287865),(211,1135017063367745556),(212,72846340749793457857699976),(215,255045269911689228128090398748),(216,69825900961833),(217,8892393616748880412868),(232,8892344063958369771673),(235,12885925941),(236,837703619309920294),(242,596757225156387529087012618404),(247,9445818464107142906029),(248,22971509232241996432949276),(250,8744716069821694279861),(251,972894630990749858),(254,563008783736537141),(255,72844569826326987182211224),(256,817078813271168379930169327658),(257,14497259623),(258,83571004416057),(259,8744797139563191902377),(268,824258248953847956),(269,122608902725799),(274,71335294367421991145013338),(284,1144037464211669087),(285,76775423657706521147916384),(288,15034212527),(289,76775607953990680858509482),(292,9298023806544864845878),(293,1765480880501809182),(298,14228111443),(301,128108541313192),(302,571987942156083236),(306,963150901760694301900329451550),(308,954852741670437013),(309,8523595823),(312,77077913200373682459181209),(314,97926607328967565196673060),(315,76170591776968593043112029),(316,4868365159487937339417254643966105),(317,8892371093803075444872),(318,7527140876318724554900),(320,71032915225967506482290846),(322,382851601817575460),(323,76775497467183221668536490),(327,752705931449748067019622023208),(330,11216192389155744219176),(331,15705358501),(332,959379434062127257),(334,17113784417),(337,138554573111393),(344,8633941017688607113310),(354,113262651236539),(356,68726389620789),(358,68726053871669),(369,71335294236807156456661140),(378,17047535798),(380,131407411994782),(381,544964695325745172),(385,76171182144862936817533125),(387,572023676820955183),(395,737844605795656471878723534882),(397,869297544567824553),(398,25692477869176789232009237),(400,594280739471172786110579130404),(401,105563317805113),(416,14352138903129663479854),(418,563003286044024861),(423,2576046778254561660186617291538460),(424,833265998702641304),(425,864792845495894168),(430,999917878827876442),(433,77380144799395826833367193),(434,8892344068356080853173),(451,107214598815895),(467,842274297536159913),(476,128658296528934),(481,7121271975399778410646),(482,68009198638809090744451225),(483,1071986469458518211),(484,139654889193564),(490,864783497633407033),(495,1765453939111059511),(496,309518560501554223934221828124),(498,69825901060143),(505,5192893616666457118928561239498910),(509,596756620472152828833902698649),(513,1135019818925662394),(514,314466089824101419159082418222),(525,70126220865768382243831944),(526,927844889882189994),(527,1008922877649961085),(530,596759038692803501859083378849),(531,8389304403),(533,9372081013107238641757),(546,4631060530),(547,14647097645578318176293),(548,1324114368627277863),(556,4899495972),(560,68725181620297),(572,9372026955621817253998),(573,34088619008035),(574,68725584339017),(575,8892402623947866644649),(576,64079820763150776181948568),(578,119311240331416),(585,970579147012754740223349809177),(587,1144046262184312928),(590,2271867583068813984076555291426840),(592,1013432526000758983),(594,9298194964216057405525),(595,1787982934243164194),(596,72846082535912671599206553),(599,1135030265628278842),(600,71635865421694332984049754),(601,138552692932692),(602,118781573972109235302416440),(604,4686036001303449288732),(607,118761551470749),(611,32342123319906909152313362),(614,72846562340419668203036763),(617,113813212455002),(619,112713566543962),(621,129206375243866),(622,123708951257178),(623,123159866572952),(624,129206509461594),(625,129206240960602),(631,1486240109874995269),(632,959366237774880893),(636,8892389116999288594608),(637,129206374842458),(645,7584145487),(647,8892344070555104092313),(651,954873082366435352),(653,972894631259185314),(654,114912388505794),(658,1040448625468580035),(665,77380144655278989490167977),(666,8301994212053134778540),(674,999905782454829146),(680,131953275003048),(686,128649437724714),(694,71939794188725254859743413),(695,37783101259506270081654825),(706,102263105110071),(709,4685954936511499026473),(711,123710025097306),(714,72846562344937564032196784),(717,927847638728401050),(718,123159866671304),(720,1157564759124213952),(721,1157564759124345056),(727,1144046262184050752),(734,122609170866266),(735,14899822682),(736,14899429466),(738,13557252186),(739,122059347935322),(765,7181082665),(766,123710024704090),(767,8892344059559786389657),(771,25390246369237135664635928),(772,12483739699),(773,139653010939995),(774,4685765762786624143391),(776,37783396317325710911045657),(777,3652874208093711826997),(783,314474552046647362073450242092),(786,105561236906037),(788,2089050),(789,38388006922706995577602076),(790,508957890351472681),(793,77380144799411771362508952),(795,10201014325),(799,572025879065796667),(805,7121285485099551572116),(806,56630956286002),(809,58829375463459),(817,77380144857965714686615757),(820,9371900821843076685915),(822,8855256894083771007033),(823,128656282918948),(828,8892375605648435757214),(832,1013427027637010588),(834,970583378806678856914597953566),(838,1157564759124345024),(840,9371765728147974070329),(853,54431530131476),(863,138554573168874),(869,959378883769442473),(880,70126220906305177406480579),(883,2804202367019250974748),(887,64382384290980105672786084),(888,120),(889,139654084739192),(890,8892344075503913148573),(892,132507192058014),(893,1058449279075770522),(894,918840439607877786),(899,72846082666530256543350977),(900,112161730027669),(902,1008923427942727861),(907,92367097372725),(909,6789217039383253393429),(910,1058448729051619482),(912,105565196853305),(913,2576175538829316984752100975484952),(917,1324112719359836199),(920,128656082157658),(921,16175161470),(923,9408852893623519674527),(933,3357681261968605069340),(934,7969952806080502579356),(945,111063157874778),(950,68725651284013),(953,77380144655275690619691168),(955,1751970081216643102),(962,72846082535912671599263897),(964,69826169806927),(967,1765480877078724638),(969,959367338091905177),(970,9372081019710080008285),(972,54709723211336026663592027),(980,7158178962800133701722),(981,2576175537016149575729394666184748),(987,855787295844065370),(990,9445818456958437687386),(991,123707608784986),(992,8892407130847639511201),(993,14352008288844261113915),(994,111063225049178),(997,10994759399378321236002),(999,26374594578),(1000,218257487577106),(1003,220457182003228),(1006,129207717453914),(1007,3252489),(1008,213310356422684),(1010,217708402933788),(1011,122059683897434),(1012,222656205258780),(1013,122103647846613067556470802),(1014,213860246470686),(1015,71335294367415394142429274),(1016,217708537167902),(1018,3186987),(1019,72844901930781155104465056),(1022,3252501),(1025,38388006967742992791109672),(1027,3219739),(1034,3252517),(1037,3252519),(1039,3219755),(1040,3219787),(1042,58830784970802),(1048,3219805),(1049,69826370871343),(1054,3219773),(1055,8670884051483536875610),(1058,69826572197935),(1059,6912581673),(1060,2804211377517107675164),(1061,3219781),(1062,3252549),(1066,72846562344939210748952666),(1069,3187019),(1078,1085498367852109997),(1079,38388006922696549210505244),(1080,14462819373069881819191),(1082,3187055),(1086,1071986469458436186),(1088,46733002711075),(1089,596759038729742038647629684905),(1091,69825095802911),(1094,1062978718434410586),(1101,596759038729724008855957414057),(1111,9298212978621948969053),(1122,900812289283104805),(1129,572023676820955167),(1137,5704933449),(1142,64382458077957500022628501),(1159,69825901379663),(1164,1144052852273455157),(1174,103366643802266),(1183,12886392889),(1186,64382863973879465500647514),(1194,72846082585455016682127541),(1195,113262651236535),(1196,1085491218744877209),(1197,596756921522908011636685324451),(1199,72846488539946320928448670),(1213,123153825882174),(1222,68725584076829),(1223,864791195288543289),(1224,8892393616748611903657),(1226,215509513912350),(1230,1008922878186094661),(1231,8389140533),(1233,869299194237984922),(1234,959370087005331609),(1237,1351778),(1238,14497259618),(1243,167680623869980),(1244,216059135492124),(1245,2878034374362090684444),(1246,7379454280955094016037),(1250,1765473183786131486),(1251,14352138905328686735406),(1258,7158151941202839290006),(1259,7382851658),(1265,53882177364018),(1266,112163139592373),(1267,843812),(1270,14647160697073082892357),(1274,103912238227547),(1277,69825498669118),(1278,1148524020402397338),(1282,508960089106128937),(1285,9298240007917838893258),(1287,8523472958),(1288,9371950397727291392174),(1294,113262516822174),(1295,846776247090651289),(1297,6912786470),(1301,252231819259576340),(1305,8389140539),(1307,69825297129527),(1308,69826370871351),(1311,8892344075503443386521),(1313,5503410211),(1314,16980517057),(1315,6577365065),(1317,554655173086694864564186710164),(1318,72846082535912671397937305),(1319,8389402709),(1320,1071985916682657967),(1326,62129789739081),(1330,6577365069),(1331,7181344845),(1332,9371765736944067092537),(1333,100066833408057),(1338,6577299529),(1339,959370086870974617),(1342,8892344070555641061536),(1344,8892389092256921264297),(1345,876580),(1347,17047617766),(1351,222659493978156),(1354,50583239802953),(1355,62129789476905),(1356,7181344841),(1357,436900847075991577),(1359,869297544567791780),(1360,828761847171620956),(1362,60480052191267),(1376,9445746390015396536382),(1377,123159530414173),(1378,1613922),(1379,69825297080375),(1380,69826169856094),(1383,16040583295),(1388,58337681405927365620785305),(1390,9445602263833278414911),(1392,77379554359468630784417945),(1393,62127776210985),(1399,8892235973167320187033),(1400,15705358435),(1404,4888650044064751854962995279298734),(1405,68725181661261),(1408,100064081854523),(1409,8633941019887496151101),(1417,8228202722262258802772),(1418,218257487749171),(1419,571990141984759834),(1420,1459212463857270820),(1421,167680758104094),(1423,72846562326919315621159088),(1424,1548413),(1427,123156108107928),(1428,1058450378654703779),(1431,8389402715),(1438,22971951976621062603735068),(1439,8389402701),(1440,9445818464106941358256),(1445,69825498406943),(1446,69825498374175),(1447,499930348655099951),(1450,68725986730013),(1453,8781713157804315213980),(1454,562980743303954461),(1455,1058450378654703789),(1456,132507057873052),(1459,132507192090782),(1460,122608164495519),(1464,237712598388891330330897981468),(1476,8855509141296394911912),(1479,864793395251372126),(1481,139653681233988),(1483,846777347407716521),(1484,8855491099960185708638),(1489,1085498367852232860),(1493,1008928922883293336),(1494,4464440855001540362265),(1495,819747501359702073),(1496,959372835851509917),(1510,237709877973728782491456970780),(1515,13624737989),(1516,1884259),(1518,126458065084500),(1519,1035944468165574706),(1524,21104029974469335514477812982061695000),(1528,3468397758508429402131),(1530,27505866598602031528951835),(1533,38386272807148185243189276),(1534,1916964),(1535,117111478722713),(1536,571989592027619350),(1543,499930348118155272),(1550,15034122365),(1555,218259165700130),(1557,436899197338927177),(1559,213860716535842),(1562,68725181472797),(1563,68725986779165),(1568,16040845439),(1576,360328106927792153),(1579,869299194237984938),(1581,1917027),(1584,5704851492),(1589,33852911673072115048087580),(1596,752701396169895883961522225160),(1597,69826572148783),(1598,102266125508775),(1602,128657893621796),(1607,869298094457921700),(1609,13624737991),(1613,8389091381),(1614,29017651170518961221894172),(1620,8389091373),(1621,1769983378134097948),(1625,572025879736836155),(1634,8892344072205176938656),(1638,71333560148283137287602345),(1644,5503361059),(1646,8389042221),(1666,138554371817629),(1667,959370087072440473),(1672,3136257265096450080786),(1673,5704851476),(1674,26106159122),(1677,6577102889),(1682,571987942693027887),(1686,71939609532131683140452521),(1688,815247751231381667),(1696,22971952030670855738851356),(1697,1486237360290619461),(1699,8389304397),(1702,8389451853),(1703,68724644552745),(1704,571987942693027871),(1705,4685896383120481574938),(1706,1751970081485447198),(1708,4685905389768638054430),(1731,508946894698184713),(1732,3136275286093304504340),(1735,69825095778335),(1736,68725584134173),(1737,68725584175133),(1738,10403119255),(1739,8389140525),(1741,1062978720179380399),(1745,7121298996997744017558),(1746,30789882634260),(1747,3800371589042483200018),(1748,2804202359321729925138),(1750,72846304040963891955007624),(1760,8855491103258720591966),(1764,128658296160306),(1778,112162871140533),(1779,918837140670292132),(1786,118761551470745),(1790,8389353557),(1791,8389353549),(1794,6577430605),(1798,69825901109295),(1799,68727060938797),(1800,69826572116015),(1801,68725181423645),(1802,68725181521949),(1803,837759151493054619),(1807,562985691710423069),(1811,101167217483874),(1812,101167217483883),(1814,69825498456095),(1818,843844),(1819,959372836119945369),(1821,8523669551),(1827,140204712665269),(1829,1071986469458370723),(1835,959366237774971033),(1836,69825901371471),(1838,878304192523108507),(1841,571989592027619366),(1842,481941790480883767),(1843,16107167847),(1845,1080956278068961333),(1846,15435915332),(1855,1144042962441273470),(1865,70126220762172394527023240),(1867,864793395117137981),(1869,1013423178809458849),(1875,101167217778845),(1877,88255385108873683681992741),(1890,8707921659766498492578),(1895,1067454278904684692),(1900,1085494517682479270),(1905,38387527320874626991898654),(1906,68725986828317),(1907,105564391546937),(1917,58830784684073),(1918,69826572410959),(1929,64382827035356422594650261),(1930,918840439003775129),(1931,1067459227311104173),(1932,72846562344937562890952873),(1933,56826302738952798155849876),(1940,11476992165),(1941,9445818463005819003055),(1942,1058448727910678691),(1943,869298094726373530),(1951,123709353992393),(1967,29017651170518961557438492),(1970,138554169589828),(1977,1080992568865448030),(1984,1351748),(1985,1144028117624897718),(1997,508965588677697577),(1999,1085480772847411358),(2004,8892344068356080902325),(2006,1144042963178389566),(2007,70730646904592900950057044),(2016,918840439003709588),(2017,846776247090618516),(2037,463921344858726428),(2051,1080992568865448047),(2057,8301940156211544694937),(2067,8892344072204908503199),(2070,846777897163530409),(2072,72846082535912671397879968),(2088,1144030867007455301),(2098,123709353795737),(2100,131955422748872),(2104,8634085149369223168093),(2110,959372836052836505),(2116,8523323606392395554974),(2125,8634112146777865838632),(2134,7822239208911122407465),(2138,77380144655277889911382176),(2139,128654941421636),(2140,8265096208206829166646),(2144,7527140881267734954138),(2148,7822239234750920949799),(2154,8633923006041897058458),(2166,8265096218102433816648),(2168,1008922878186332232),(2170,1080992568865447998),(2173,918840439406518426),(2187,1085491219281576092),(2191,138554573168797),(2193,869298094726373546),(2195,178675740147740),(2198,105563922063512),(2200,72846082585455016682102953),(2203,314474552489445781036144640044),(2204,14227923017),(2207,864793395251372142),(2210,3800466178930725363737),(2221,7584145455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2440891 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18a43bd82550171 0x340798af11192 0x3602680450002 0x190c02689e31279) (w 0x23ac159804512e2 0x44648629001a 0x472380010ea2 0xb1421c40018012)) (q (w 0x57c1fc843a801b 0x600086f0806b 0x60008a450011 0xa12004c6e30efd) (w 0x10da022c8ad032a 0x136162803b02be 0x18c15b82b91a21 0x11643e8404f8e8e))) (q (q (w 0x44a840538fca 0x15dc309804e80af 0x13e0328da5185e 0x1d9c2f287e11122) (w 0x6943b483970732 0x166464893300ae 0x59437a87bd0225 0x198c0f782a1005a)) (q (w 0x1bb433d8557163e 0x344c490405b8f76 0x1663a9805880bf 0x1f82006c3a30019) (w 0x138c2a2404f809e 0x17ec45340638b7e 0x1da41c88959122a 0x122402e81d680cb)))) (q (q (q (w 0x17602c806503a2 0x19633789bd216d 0xe4448683430951 0x174032876906f2) (w 0x17602b88c900b2 0x1746fe805b03ad 0xc7202ec0571192 0x24840ca8d8908b2)) (q (w 0x1144408afb115a 0x2c841b1404599ba 0x1640eb87bb008a 0x17402b88c90146) (w 0x30bc03040459266 0x33747098a650fc2 0x1d9c027889480b3 0x1643a0864315f6))) (q (q (w 0x18dc66e8e131102 0x13e464804500ae 0x22044a4864300b1 0x186440805880bb) (w 0x744577821b0bfd 0x1963128717147e 0x194022805d00ad 0x2482027c8c9009e)) (q (w 0x190c02c8cd911c6 0x232402780571292 0x2d840134045808a 0x114499402781ce) (w 0x337470980c0808b 0x1bc2027c8810e8e 0x2bec0784045808a 0x1bb407440598c8e))))) (q (q (q (q (w 0x1d04324805880bb 0x1d0c3a2804e80b3 0x13c02c8060809f 0x13e464805719ba) (w 0x384c7f540599266 0x1d4c4a385dd1292 0x16402288c9034a 0x13a022c93300ae)) (q (w 0x1160228a870146 0x15c027cdfd0c51 0x17e42dd4045808a 0x16617d84cf0082) (w 0x5aa022c0451265 0x3844030c9950496 0x1cd2032c2b31aa2 0x2c7a033c5570cf6))) (q (q (w 0x6c37c827b1f3e 0x19ec2c48959204e 0x19647028b7080f3 0x82c20e408f821a) (w 0x79c24c8bcc8133 0x8fc144865f0e32 0x211444387ec8137 0x175c04d8d410fc2)) (q (w 0x43477e8cb3165e 0x4ba04dc7670ed2 0x3002057c3e31aa2 0x8541cd83e301fe) (w 0x20f441885e90046 0x35440308807103e 0x23c3a186450c92 0x11ec0de4023821a)))) (q (q (q (w 0xaec1f18e631a4a 0x2c64dc8d411032 0xb42a781650019 0x11fa006c4f90e7a) (w 0x4302059ca7d0f82 0x1df45f840b58d46 0x133c39582ef05e6 0x1fc441087cf1036)) (q (w 0x1d0c3238d5100c2 0x2a0c32c87150e82 0x175c708823f047a 0x221c03040b98ece) (w 0x175c05c89b90162 0x1da40868e111dfa 0x212c58c40b98ece 0x2d340588061047e))) (q (q (w 0x384401188030bc2 0x2e43b38769021a 0x42c08682d88163 0x27ec1358404817b) (w 0x19245d68274817f 0x7840df80050c0e 0x3060ca825d0526 0x30e6aa8833138d)) (q (w 0x265402085f71aa5 0x1d0468a88d31456 0x65468d80c104ba 0x20743f089b9133e) (w 0x1f9442687e9105e 0x1d9c2ec85d719ba 0x106330856b115a 0x15a060c8870185)))))) (q (q (q (q (q (w 0x254c46480450082 0x1bb4436800c8083 0xaa43dd894b11f2 0x15ac0fe894d0cfa) (w 0x3630a8c9b008a 0x34061cb2f128d 0x75c02b88c90082 0x1d9a006c0571192)) (q (w 0x1066a78b5d193a 0x34666e88a9032a 0x42d479783510099 0x59407387bd00de) (w 0x2294376886d005a 0x13ac2318d4f216e 0x3443b48379019a 0x337464d87bb0c2a))) (q (q (w 0x15ac03c80570ece 0x366c081404d808a 0x3374020406f81d2 0x15ac4c188b7032a) (w 0x11400686151192 0x34464804d0002 0x353c8938b188083 0x43466e88ad032a)) (q (w 0x22c2026c7690ece 0x2fa2068cb3f1a9e 0x31e412e802f0026 0x20bc45681950bf6) (w 0x3343f087e910ea 0x1da4086804d01a2 0x15ac02b8cdd0ece 0x344648661008a)))) (q (q (q (w 0x2c62017c0410822 0xf2c57c4041918a 0x23844a582ef0dda 0x6240f281ab0392) (w 0x3343a184f70cbe 0x1da40fe8379011e 0x18542b5876719ba 0x1d4c05982a90cfa)) (q (w 0x1aba059c057008a 0xbe408280d389c6 0x1edc59484b1048e 0x1bc1e5911f0d8e) (w 0x19840fe89791dc6 0x1da406684eb06f2 0x185464d89010ece 0x3494469800119ba))) (q (q (w 0x15ac3a988eb0566 0x251c0598057008a 0x1f1407380b48167 0x252c02e86b316c2) (w 0x1a1450783cb11f2 0x23845a683070fda 0x2cc59f87e11372 0x326c66e87690732)) (q (w 0x232402b894d0ea6 0x332006c02f001a 0x33743b488a71a9e 0x18e2017c767133e) (w 0x75c02b405d8222 0x364a9800d1192 0x1c4c38c8195051d 0x219c42685411632))))) (q (q (q (q (w 0x1fa44dc87e5105e 0x3bf44cf87670bae 0x1fb2059ccdd131a 0x1d043a18d1500b2) (w 0x65468d825d08b2 0x7f43f088ad10b6 0x15ac3b380b30bae 0x33744c68efd0c2a)) (q (w 0x15c00688c9008a 0x2ce3a988e880b3 0x1c5412588d30175 0x267c4dc882b052a) (w 0x37fc4648cdd131a 0x1640ed800d00ae 0x1d4c03288e480b3 0x17342ec8cdd1372))) (q (q (w 0x16402b87671bfe 0x42da02cc00d1192 0x1da43b380cd09ee 0x19666e80450ad6) (w 0x1b1c27082c51e2d 0x2294364806f1416 0x13ac27a8d4f0e26 0x1d9c0178769019a)) (q (w 0x185466e87111cd6 0x15ac30a80650002 0x11402c800d1192 0x1254026402f80ae) (w 0x1c8a026c0450ad6 0x2974308824b0bea 0x213402680411006 0x3341cc87e51372)))) (q (q (q (w 0x267c3b380d10ed2 0x337402c80450ad6 0xbc464800d00ae 0xa546a88b1a805f) (w 0x1c6405986db0db2 0x7f43a184f50e26 0x33743b4808f019a 0x15ac0ed899f0ece)) (q (w 0x16400688c9008a 0x10630a802f00ae 0xa0474b83f70245 0x234c01e803b2112) (w 0x13843f68d15023a 0x624505882909c6 0x1b6c36c8283052a 0x1c4c38c865f0d92))) (q (q (w 0x3347af84eb09ee 0x33743b4808f0732 0x1142b5899f0ece 0x15c00687111192) (w 0x10430a802f03b6 0x2ea01ec00100b2 0xa5438c861710e2 0x2cfc3f489b9105e)) (q (w 0x33744cf81db128e 0xf43b387690732 0x23240068057005e 0xc5a006c74f12a6) (w 0xbe3f084c70fea 0xf61a08d930fc1 0x363a020c00d1291 0x243c6a6886f17f6))))))) (q (q (q (q (q (q (w 0x3642026cca90c86 0x19602680598716 0xe5441781070ed5 0x243c71d84b90066) (w 0x26dc05b40338c86 0xcc09283dd1c3e 0x38ec6a686430256 0x4343a580cc8067)) (q (w 0x279c3b48e05031e 0x190c66e87670592 0x252430a856b00df 0x15c022800d1192) (w 0x2d627d90fa8167 0x2d205bc4e10b8d 0x238447c80b5804e 0x104420285cd1296))) (q (q (w 0x25a05dcac90f06 0x9c37e80978d66 0x17d45a680ba81a3 0x38ec4a38b550972) (w 0x326c321812b0166 0x15c02088c912a6 0xcc0ca80bc8083 0x2d541cc89110ed6)) (q (w 0x251c716890c8177 0x1c4409580bb0972 0x2ee00089510c86 0x4ac7168ee50971) (w 0x2ec46a88cb1186 0x247205dc0010c86 0x2cc05d88d71232 0x344a480010082)))) (q (q (q (w 0x415184968083 0x106059800d0082 0x254459781fd12c9 0x10431488c90022) (w 0x4022856b0166 0x15ac14e806e8177 0x1be02088c9008a 0x2cc4b5800d0545)) (q (w 0x1be00080bb00de 0x1bc4ba8b2f12c5 0x3405980410c52 0x20fc2e2400d8002) (w 0x22ea020c02701a2 0x435f406f8002 0x2ee00086c68167 0x24ba05ec0010d89))) (q (q (w 0x44c540d18002 0x35e000896a81ab 0x2272070c00112e9 0x448d40e38002) (w 0x39e00088ee81cb 0x168a074c0010b41 0x434640eb8002 0x3c60008d0481df)) (q (w 0x1292079c0010805 0x47b240f58002 0x3e600088ae81ef 0x12ca07dc001095d) (w 0x413b40ff8002 0x40e000842a8203 0x5b2083c0010491 0x40d341098002))))) (q (q (q (q (w 0x44600081588217 0xc0a08ac0010791 0x43ca41178002 0x48e00082a28243) (w 0x1bc2000c001223d 0xfac1774125801a 0x49e36d824b0892 0xbe401d82c514a1)) (q (w 0x46a096c7bf0fba 0x46e3df80270fba 0x2fa097c86d16b5 0x166a05fc5ef0b9a) (w 0x4ce01385c709c2 0x10ea09ccdff0fc1 0x5063dd87bd12ae 0x50e455858b1275))) (q (q (w 0x52a0a6c55707f5 0xec2fe815d012a 0x1614470414b8e3a 0x30dc5a584b8829f) (w 0x2d405f894682a7 0x326c20882e911f2 0x2d457882cc816b 0x1c840d2895300ae)) (q (w 0x2d637888c9024a 0x153c022858d0c81 0x6942ff816712ae 0x38a022c7bb024a) (w 0x114321831f059a 0x225409287170c4a 0xc7c38b8625008a 0x1bc446480b5024a)))) (q (q (q (w 0x1140398124808b 0x2a1c022c1250146 0x69400640738ea2 0x2344e2407380e6) (w 0x2360db8aa505e6 0x2d63df87dd0075 0x2fe77e8dff1375 0x3603980a30019)) (q (w 0x2cbc3b385d3126d 0x1d9c27b8c5080e7 0xf9c6c740a38a76 0x5761d08b5e82b3) (w 0x69402287510de5 0x6943a9800d024a 0x116163800d824a 0x23cc48e863f1221))) (q (q (w 0x1344b641259226 0x6840ce874c82c7 0x211c01e416b801a 0x109c3e1416d9c76) (w 0xe2c066845f0fc2 0x4ac3b387691c6a 0x283c052416f8c86 0xf8c15d8ac71a4a)) (q (w 0x136c3b182e2814b 0x4ac0a9816e82f7 0x23e40328d4d0c86 0x25540bd800c82a7) (w 0x255c1958bb116c2 0x254a0b7c00d0fba 0x7da0a9c94902a6 0x23820bdc00d0b12)))))) (q (q (q (q (q (w 0x54c02b40a5814a 0x5fe04285c082a7 0x60e28289450b0d 0x5944aa87bd12ad) (w 0x343dd832b0052 0x1e046548bfa8317 0x163c70b85c6831f 0x4ac6a04191806e)) (q (w 0x279a0cbc045032b 0x66e47081d91d56 0x65c1c487e5102a 0x1da41bc84350796) (w 0x18a43b385d70bb2 0x1e94208801115e2 0xaa419b81530ea2 0x22d20cfc00d008a))) (q (q (w 0x15a42d5869b1b4e 0xd5c1ac87470c9a 0x69e75581d8834b 0x1f9440a81a50335) (w 0x17643b481970712 0x1d440cf87670bae 0x54c0088af10c52 0x66e4a480450822)) (q (w 0x23d20cfc0730c51 0x23fa0d2c8f71532 0x51a0d5c00d1c52 0x28cc088419b8336) (w 0x37f447b41ad8ece 0x66c02b41b5835a 0x48e09189468337 0x37f449e41b78336)))) (q (q (q (w 0x6ee5ff800c8373 0x1da40dec5d9032d 0x37fc47e86430ece 0x80a0dfc1530c52) (w 0x12a0e0c1b70b12 0xb945fa808b00aa 0x1d1c0c486471a2a 0x5cc4268c271632)) (q (w 0xde40bd87e10fca 0x1d9c15d87690bb2 0x32a40e0889511ce 0x12540558dff037e) (w 0x1d44208856b0c52 0x12e0068153036e 0x69a045d0650019 0x1f9440a88e107be))) (q (q (w 0x279c28585d91372 0x18a46ff80450ece 0x253420881bf1952 0x5ce0a9819b0ea2) (w 0x4c4248b3d1b0d 0x1ff40ab8b4f00da 0x26e43f2880d0926 0x1d9c15d87690bb2)) (q (w 0x5cc44a88e7124e 0x37fc0df8ca90116 0x1854314804b129a 0x6dc3a884110ad6) (w 0x4e02281530336 0x54a025ca331115 0x190c25341578ea2 0x26e43f28913011a))))) (q (q (q (q (w 0x32a40258a330576 0x25343b4810711f2 0x175c2ec81570116 0x6dc0a986290ece) (w 0x2f7a009c19b0026 0x37f4025c8df0576 0x1dec3a881bf04aa 0x104400981530c52)) (q (w 0x4c0a98629036a 0x41e3a9801380ae 0xf8c69289b90f1d 0x32a45a58b3f186e) (w 0x254c4a388e10c12 0x1d4c0abc8f902a7 0x30c31441738026 0x26420b9c1730337))) (q (q (w 0x1e60068079040e 0x174c3198b131285 0x19c5b0876702ca 0x1eec03c86ed00b6) (w 0x11fc3e0903080b7 0x64c6a04067801a 0x57c2fe863282cb 0x140c20d41a78f76)) (q (w 0xa84153802d0076 0x1be44af8b1f01e2 0x35540a740f18cf6 0x24ec3f08943029f) (w 0x4740d385d30bae 0x6c47c838901e2 0x1da4086837900ce 0x2ac03c805b0ece)))) (q (q (q (w 0x340098173020e 0x24ca02dc0130e9e 0x87c29a411d8ba6 0x7140ce8f3f030e) (w 0x1624370817b001a 0x16520b9c5570cf6 0x1be40c382a5048e 0x17f40b58681038a)) (q (w 0x419402e84bf02f6 0x342ab867b0b12 0x1be478c803a80bb 0x61c03880c6830f) (w 0x744749827b090e 0x19ec2cb833d0032 0x51a063c00d0aae 0x140c05e405b80b6))) (q (q (w 0xcf400c81a90986 0x61e00685570b2e 0x8920dbc11d0ecd 0x54c07d41bf8056) (w 0x23e4052895281f7 0x41c0ab81538c2a 0x71e65988f88383 0x70402d8953129a)) (q (w 0x23ec659896680b7 0x3ea0e0c953165e 0x3844011415382a6 0x11448088d90047) (w 0x1da43b380a50397 0x4c3a7805a839b 0x71e0e3895280b7 0x2ba0e7c74f0025)))))))) (q (q (q (q (q (q (q (w 0x20c00740af8576 0x21f47948fc10102 0x20e00681bf0d52 0x23820e8c6ed1105) (w 0x4c33088f9015e 0x1a4c3a981d392a6 0x75600987110c52 0x4c0dfc1bf0d95)) (q (w 0x2c044a941d7801a 0x1da427a810d1a82 0x11e43b387131c1e 0x7540eb80830d92) (w 0x4c3a984110c52 0x2bc4754083808a 0x1d4c041815283af 0x2122041c6290026))) (q (q (w 0x23d447b8d4708ca 0x1143b38769021a 0x41446a3884883b3 0x18540ec80a51286) (w 0x76c103875301f6 0x1d9c3b4810d0026 0x114314805b0106 0x72c4834083801a)) (q (w 0x15ac0e640fb8c52 0x4c3a981570c2a 0x72e31481d50822 0x24c445e80a3113d) (w 0xe2406681cb130a 0x1d4c0ab861501f6 0x1044009856b1c6e 0x16c3b483790ece)))) (q (q (q (w 0x34041862903aa 0x20c3a981528107 0x20e0a386290026 0x1d3c388869303a5) (w 0x2402051c1070026 0x4c330898503ae 0x20c3498107038e 0x20e009874f0146)) (q (w 0x28e47a847d11ed 0x23fc3228e05032d 0x3ee3b38769021a 0x63a057c0af11d1) (w 0x2d2c3c487e11aaa 0x1914083c08f1c0a 0x19840578389021a 0x1d9c0a3c0830026))) (q (q (w 0x1da407d875312a6 0x20c2b584110026 0x53c05741538e22 0x1d4c3f0895302b2) (w 0x175c07d87690712 0x4c33087670bb2 0x54c20887110106 0x19145238106815f)) (q (w 0xe2c09090ed01f2 0x445a083c7690712 0x17f4062870700f6 0x1ef421b803b0276) (w 0x29340b382a1054e 0x31600687bb0672 0x41c30a87530149 0x104407d80130ece))))) (q (q (q (q (w 0x2bc02d80831cfe 0x2960578767023a 0x365c2f086e5226d 0x23cc47d913f171e) (w 0x51c48e40af920e 0x1da43b387111466 0x18540474107814a 0x1d4c08380af0c8a)) (q (w 0x20c3b387691606 0x2be009856b014a 0x23c22b86150e19 0x342b58645014e) (w 0x3041c98138820f 0x2c0c08f890711e6 0x20c3b385d90ed2 0x242a057c0af014a))) (q (q (w 0x6941c089091532 0x29405787691606 0x259202dc08300b6 0x2964bc89291006) (w 0x222057c6cb0019 0x4c3a9805b0106 0x221c05f4013839e 0x4e009805680b7)) (q (w 0x20e3f08bfb0eed 0x41c42f083891696 0x30dc3b387690206 0x2fe0b189628113) (w 0x40e45883271125 0x2d2c61b862b1129 0xc4c31588e6823b 0x47e61b8b4b023a)))) (q (q (q (w 0x4e647283131125 0x239208fc691023e 0x32aa0a3c8b10622 0x20dc47c8c37167e) (w 0x104400980a10652 0x53e02281db05d2 0x23b40a9c4d70ec5 0x3436584710b0e)) (q (w 0x70c0a9800e82af 0x161c0ab82dd03fe 0x3436582a908e2 0x137c010870c82a7) (w 0xb82010c00d02a6 0x54e00689e50ec6 0x2245278e591271 0x3a9c13480748113))) (q (q (w 0x255c1708433172e 0x27940a984e309c2 0x12047624075801a 0xa401586b309b6) (w 0x8447c808900ea 0xaa400982ff029e 0x864a38953001a 0x1d60068b211349)) (q (w 0x138c16f80871e29 0x21e00689e502a6 0x2d9c63e80950785 0x1acc26d8ba3111a) (w 0x22404380290056 0x1d400982ff11f2 0x18fc4594087928e 0x40c47c811d064e)))))) (q (q (q (q (q (w 0x254c0108013010e 0x23ec02c80be8043 0x860108b2f010f 0x2d2c59f8ca917d1) (w 0x28447c8c3707ca 0x2362044c9490822 0x47c04ac8890626 0x2244a340bf8026)) (q (w 0x8601080bf12a6 0x176447b804d1271 0x9f2026c7671bfa 0x62c3f3800d02fe) (w 0x237c189888e8113 0x40e5ee808e817f 0x47639e8acf0869 0x47e45e8327113d))) (q (q (w 0x50615481670281 0x3341c4823f0091 0x1b2c27587670ed2 0x12600686150ad6) (w 0x4763b483790239 0x14cc4ab858f0111 0x340a087bb1642 0x8400982ff0092)) (q (w 0x3554212894a8093 0x14cc1e587810d92 0xde41c487e12062 0x23e43b4805902b2) (w 0xd943dd86cb09d6 0x1244a9804d001a 0x39944bf40498042 0x25dc48388f104aa)))) (q (q (q (w 0x103c7958b610f06 0x155438385eb0bfa 0x12a41e583b313ca 0xbfc055850f0bfe) (w 0x12401087bb0026 0x109414b404d801a 0x103c50e827f03fe 0x40c4299815f1f06)) (q (w 0x7404f876906f2 0x12415487bb05fe 0x34010804d0026 0x3e0c13f8e9a80b3) (w 0x344f291312062 0x225418988e68113 0x155c343811c8283 0xbfc026869100b2))) (q (q (w 0xaa401087bb0026 0x143c0db404d8092 0x34026802100b3 0x19603288f8829f) (w 0x1340a786910282 0x44a024c0130092 0x1dcc31e804d8b1e 0x341b287bb02ce)) (q (w 0x160c2388f128227 0x342c4817b0afe 0xc9c1618068829f 0x426c09587471486) (w 0x1341f98af10356 0xf2c1fb89570f02 0x40c21a84270bca 0x1d9c3b4810d06f2))))) (q (q (q (q (w 0x185400982ff006a 0xd6022814f0f76 0x171c0c880851e35 0x69c216803b09a6) (w 0xa9c026802d0c66 0x44c0c587bb0542 0x53c01a8153801a 0xbfc0108113023e)) (q (w 0x1da201ac0130092 0x5bc5788767011e 0x4720a7c56b0c2a 0x341b287bb04b6) (w 0x47c01a814f02a6 0x8400982ff0226 0x3ea438340358092 0x143c150804d018a))) (q (q (w 0x1554560404d801a 0x1e1421d89e50796 0x2ac0b3801f009a 0xbfc01a8baf14d2) (w 0x12401087bb0026 0x8402c8035801a 0x1944a44021801a 0x124009811f006a)) (q (w 0xb2010c0570042 0x1e4c07981a10126 0xd60068bff134a 0xd4024c2050249) (w 0x4a01ac0210026 0x8420f40498092 0x269201ac03500b3 0x34024808713ea)))) (q (q (q (w 0x15c02c80350042 0xd47738012806b 0xc8c00940358042 0xd400690650093) (w 0x44e449040598042 0x16401a80cb1292 0x3b9c0108049001a 0x39a01ac0210026)) (q (w 0x4a024c0e5061a 0x860108035127e 0x7144ad40358ea6 0xc4c0714059801a) (w 0x152439c406581ce 0xc4407340878dee 0x2cbc0c1406f80de 0x1b2c006855308e2))) (q (q (w 0x24e0068059040e 0x2fa062c9d50019 0x4e403280e3949e 0x4e40498013006a) (w 0x4c17f80ab00ca 0x24e0068021006a 0x39600684ff0e19 0x15c0068b211c6d)) (q (w 0x2d844f28a1e81cf 0xaa433e81d109f2 0x333401640f3801a 0x3e0c11887f702c2) (w 0xaa439c85590072 0x2f201cc00d13ca 0x19f44f28039205a 0x4c17f80f300b2))))))) (q (q (q (q (q (q (w 0x3401080350126 0x397411c87828073 0x34b433c83cb0a3a 0x2f633e803b0392) (w 0x44e02b80730ec5 0x24408ec1b70b8d 0x56c08980c900a2 0x8bc0148057017a)) (q (w 0x39c2ce80f30056 0x4c17f8059006a 0x1ce404380931136 0xe415480210cfa) (w 0x3242188fc28053 0x6dc2e2402b801a 0x164038802b00a2 0x13f4154867d1682))) (q (q (w 0x3cc02b8e7f0052 0x4c17f80350b3a 0xe4010809301ce 0x44c0154071801a) (w 0x19f45a08071070e 0x39fc01484fd0552 0xbfc01a859d01e6 0x8404980e70026)) (q (w 0x4f408e402b8072 0x56c08980c900a2 0xe401484fd0056 0x167407980571cfe) (w 0x39c00982ff006a 0x2b62014c0210126 0x1be43c083cb1642 0x3cc73f80290d92)))) (q (q (q (w 0x24c02b82a901ce 0x146c05740298042 0xc4c46e402b801a 0x137c01580e28073) (w 0x24c02b80290272 0x4c17f8059006a 0x4fc38340298042 0x27942aa8b410df2)) (q (w 0x5428785ff0952 0x343dd82a90cfa 0x14659080668057 0x81c0af84851989) (w 0x1cf439f86f90112 0x194028801d013e 0xaa401487bb0056 0x8400982ff0cfa))) (q (q (w 0x4a00ec00d006a 0x24fc00e803514d6 0x61a00ec013006a 0x19f480980c716c2) (w 0x745434021801a 0x292015c7530053 0x32a45a585f30106 0x2cfc07d8b99186e)) (q (w 0x6fa01ac01d12a6 0x2242028c00d040e 0x2ac00988e10626 0x3f2033c00d0056) (w 0x15a01ac01d006a 0x7040284071983a 0x15c00e80350052 0x76c015806700e2))))) (q (q (q (q (w 0x25400940298822 0x327427586ca806b 0x1da41c583891966 0x19401a866d0ece) (w 0x4c2b5808b0d22 0xac0148615003a 0x30d424e4051801a 0x24f423284611952)) (q (w 0x3d7c38c40679256 0x247c3b4838b069e 0x32cc63d8ca901fe 0x212458b4071808a) (w 0x3564490812908ca 0x20e419483e3158e 0x1c46a38c350fd2 0x19c6548c7b1966))) (q (q (w 0x4c0ec8953008a 0x28400a8057003a 0xa430a81db0822 0x145a033c00d00a2) (w 0x179442484650072 0x1943b387690bce 0x150201cc045017e 0x1c5438c88670db2)) (q (w 0xe2463d8b3d1372 0x12543b485e70bca 0xd433680390ece 0x19c3488065017e) (w 0xa430a802b00a2 0x104400e801303b6 0x29ac3a98a868053 0x76009801d0052)))) (q (q (q (w 0xa62c784d30b8d 0x223a01ad0ad1155 0x24fa01cc8ab064e 0x76009801d0056) (w 0x22c0cd402b8ea2 0x32028c057003a 0x14403280679c4e 0x4c17f801115e2)) (q (w 0x48a038c02b003a 0x19a038c0710116 0x190c009806505fe 0xac00980710282) (w 0x42a038c01d0e9e 0x28c06f804b0e36 0x74314801305fe 0x3400a80710056))) (q (q (w 0x35a025c01d0e9e 0x15a041c5611856 0x37f405f404b8096 0xac025806500e2) (w 0x12e00e86290026 0xbfc0a385cd1541 0x1d44009807f0c52 0x22c006804b003a)) (q (w 0x1d44027803480cb 0x4c0258065003a 0x1943a8806e80cb 0x196025801d0026) (w 0x4c0328751175d 0x67a025c01d0096 0x6b4051406597fe 0x1be025801d0c52)))))) (q (q (q (q (q (w 0x12c02480650039 0x6d2032c00d0026 0x7431480650116 0x4c025802b0092) (w 0x194028806e80cb 0x12c009802b0092 0x743a881688057 0x4e02580130056)) (q (w 0xf2c3c185eb0265 0xe7c01389a312a6 0x212200ec00d0026 0x293c2f385e5133a) (w 0x76c02287690ece 0x5425480571266 0x4c83e8339073e 0x4340ca402b801a))) (q (q (w 0x1d9c57887691c0a 0x126022801306aa 0x57459481a305bd 0x2ac1f787530092) (w 0xac19c839f0822 0x3502025c00d0026 0x41c4322812b14ea 0x1d9c3b490ed021a)) (q (w 0x1cc00e4051808a 0x4c1aa805100cb 0x6dc026406f8822 0x12c00f806f149a) (w 0xac138907d073e 0x7e02b800d0026 0x341cf82790fdd 0x7c0098a870057)))) (q (q (q (w 0x350411f866e8097 0x1d9c3b485e70bca 0x24cc20883550096 0x11400a801320fa) (w 0x41f44998dfd001a 0x2b82025c00d0026 0x13c025404d8f4e 0x34009907d1266)) (q (w 0xac73380e08097 0x624630402b81aa 0xac085805505ce 0x7c19c839f01ee) (w 0x5402580d10212 0x34009907d1266 0xfd402680828057 0x12c068802b0c52))) (q (q (w 0x41f41cf80151266 0x448a00ac00d0026 0xe7c1f784350aa2 0x1da2015c00d0672) (w 0x281459f85e31a82 0x247c49b80ff127a 0x11400983551156 0x35040c988b08097)) (q (w 0x293c3b38c61021a 0x4c1aa84610ed2 0x12c87880450822 0x1044075802b0156) (w 0x7c00a801320fa 0x114011402b801a 0x24f446f87670ed2 0x2122011c943006a))))) (q (q (q (q (w 0xd543b48c6102ca 0x118423284110026 0x24843b385e7008a 0x41f420886150046) (w 0x4c01583c50156 0x8e006801f002a 0x22ac4a180350135 0x8c0dc8dfd008a)) (q (w 0x4c83e802b078a 0x8e006801f002a 0x10cc03d815b0f31 0x315c794855105ce) (w 0xe7c31489fd07ea 0x15a015c00d0672 0x7c00a802b0046 0x17ac05b40158026))) (q (q (w 0xf2c20087830076 0x7e009802706e2 0x136c39a8c410b8d 0x154c00980270d66) (w 0x8e00680131bca 0xae0068bff1839 0x1bec6f286b31119 0x31442a40358452)) (q (w 0x1a94025c4e30d46 0x284420685c70276 0x8c1ba892d06e2 0x9c01a8013004e) (w 0x452011c00d0026 0x11bc082404d8242 0x379404b85870e62 0x3403f89a50432)))) (q (q (q (w 0x1c689b834480df 0x9c38e8b21003d 0x38a407c401f8026 0x7c006807b8ece) (w 0xcf4009806f12a6 0x13c4006406f801a 0x4ec364804a8107 0x284420687810b8e)) (q (w 0xdd449683710796 0x12e00980271642 0xd600680270069 0x7c2044c0130096) (w 0x11ec3228a831c0a 0x42e407c830d07b2 0x1443b383950726 0x11400983550ed2))) (q (q (w 0x1ccc5c940518112 0x1bc041805120a2 0xae0ed80150056 0x14601387dd0295) (w 0x24a449381791049 0x4ac523842703e2 0x2bc40818a650cb2 0x1143b48767021a)) (q (w 0x76c06580510ea6 0x4c01590650c2a 0xa40a64051801a 0x404c0168021004e) (w 0x1a1c19e80190352 0x2b142614029801a 0x1a1c00c85970aae 0xac014802115e2))))))))) (q (q (q (q (q (q (q (q (w 0x136c06740198026 0x3401385c5016a 0xa608c808e8043 0x8fc46e86e70e8d) (w 0x119422f85710d56 0x43442484270cde 0x1be02285e50ed2 0x76c3b487670052)) (q (w 0x4c01090650c2a 0xac0288019001a 0x4043b5401980ae 0x182c0ce83790026) (w 0x4c72b8d07074e 0x64039800d067a 0x3483281b68057 0x34832893280a3))) (q (q (w 0x64028802a8123 0x1c425c401980ae 0x38b40d88847167e 0x242c45589371272) (w 0x14600f807a8057 0x1c6006832f0376 0xac0448a4f0475 0x11ec372831680f7)) (q (w 0xf6451b8a3909de 0x1fa46a08863104e 0x29c702812b004a 0x1d9c086801306aa) (w 0x41c4049c0450c8a 0x8c3b38095a172 0x263c03d867b0ed2 0x3a400c81bb00e2)))) (q (q (q (w 0xa646f24023802a 0x1c60068013134a 0x1d4c00a8dfd0055 0x5403b407180e2) (w 0x8e00c802300e2 0x8e01181bb0099 0x2e4c038c1070561 0x1da43b385eb004e)) (q (w 0x115c5eb85bf0b8a 0x8c00a80750e1a 0x142011c00d0026 0x34011804d065e) (w 0x1de04990b880a3 0x2243b380950ed1 0x8c0268051131e 0x25ea011c019002a))) (q (q (w 0x173448888e507b2 0x1d9c2e6896d002a 0x8c039802300ea 0x13648787aa8047) (w 0x4ac6a0894b1292 0x1da4578801306aa 0x43401485e5008a 0x1854009811b0ed2)) (q (w 0x1d4c4a980518ece 0x23a204ac1bb0046 0x1f9422388e7009a 0x195c09585e71a82) (w 0x109c70287690cb2 0xd540108af11f5e 0x27e3b380450026 0x28e46d80931229))))) (q (q (q (q (w 0x283c45a8c0f0dd5 0x23841ec80930f02 0x943ef887b002e 0x2840518d970fca) (w 0xa42f28015131e 0x4c0108769021a 0x27c33086150e22 0x6ec24a8767002f)) (q (w 0x5f4329806a804b 0x25fc5c984270c8a 0x250c4788e150042 0x25401288bd123a) (w 0x6400a80130376 0x5b449c40258046 0x174c08885d71156 0x25644384b880d7))) (q (q (w 0x3401185971be9 0x17a012c025036e 0x19bc0c482e700aa 0x1da4014800d06f2) (w 0x185400987670236 0xcbc012802300ea 0x115c32f405f801a 0x16343c981890b02)) (q (w 0x17c0db800d00fe 0x4194011405f8046 0xf640214075801a 0x1a400b88e11a26) (w 0x1bc3378d97031a 0x43405080a3084e 0x18543b480290bca 0x544c780130042)))) (q (q (q (w 0x99200bc767008a 0x28dc407878102aa 0x221c3eb87e107b2 0x4442eb88df1b2e) (w 0x5405085d30bb2 0x8c30a80170ece 0x64012805f131e 0x8200bc075002a)) (q (w 0x41444a18b931bfa 0x8c0128075002e 0x321200bc0570026 0xde453b8189165e) (w 0x5c00886290ed2 0x5c3148073001a 0x38a449d401980ae 0x18a419e800d1bfa))) (q (q (w 0x5c00880190116 0x11046d44023801a 0x2a0c73682bf1446 0x237c49c893b2192) (w 0x175c2ec87471156 0x9657887670ba6 0x443a886290046 0x6404582550e9e)) (q (w 0x5e02b80170ef6 0x3200cc32d0019 0x6740064023866e 0x17e1cf800c8087) (w 0x32034c2e10019 0x1140cc406f85ca 0x1d616f800c80e7 0x32050c9a30019)))))) (q (q (q (q (q (w 0x204006407f80fe 0x2963fb800c8103 0x1faa055cbb10019 0x379c00640b7808a) (w 0x2fe6f2800c817b 0x32062cecf0019 0x1c3400640c78dde 0x32e540800c8193)) (q (w 0x3502067ce290019 0x1140f840d1808a 0x35e0fa800c81ab 0x32070c31b0019) (w 0x11403640e3840e 0x3e007800c80db 0x32073c9fd0019 0x2a7c00640e9991e))) (q (q (w 0xc6018800c81e7 0x3207bcc570019 0x4c400640db81b6 0x3f6325800c81f7) (w 0x3207fc51b0019 0x34c4006410194ee 0x426476800c8207 0x32085c56d0019)) (q (w 0x11442441138fde 0x1f603e800c822b 0x2c2006c0dd0019 0x11405c40b1808a) (w 0x116022809a8173 0x2a1a04dc0170245 0x1d4c04d40dd8c52 0x4dc12085be8137)))) (q (q (q (w 0x4042c38f2917ae 0x18a403f876906f2 0x26c04180130376 0x1d9c56180c3002a) (w 0x26e00b80dc8107 0x35200bc0171299 0x3e0408040dd82f2 0x160422b876906f2)) (q (w 0x1fe041858d00fe 0x26e03f81b70135 0x24e44a181351275 0x46e3a9809a8203) (w 0x20a08ec45f1629 0x47409340918122 0x1e0440c81150fca 0x179425a87691b2e))) (q (q (w 0xc341ec87671c3e 0x198400a890d11c2 0x5c04889530136 0x24608d81db0c52) (w 0x1da46cb862d0199 0x5448588ab0ece 0x244041808b0c2a 0x187c3064083802e)) (q (w 0x2b8c42286d907c2 0x17942f38d97152e 0x3b9c4568767051a 0x5c0488015121a) (w 0x5631489530106 0x5200bc0451155 0x5602b807f036e 0xb41b880811495))))) (q (q (q (q (w 0x25c01380bf015e 0x4c00a80210196 0x20e59380a480ff 0xca045c03312a5) (w 0x38407e4033864a 0x4c4d580f28123 0x18d40b5409b95e2 0x7a421a8433164e)) (q (w 0xfbc7978d951b46 0x2ac079805f002a 0x258a052c0130046 0x3cfc070cb2f13ce) (w 0x39c00580370922 0x115405282f50c52 0x3cc0c480ab09b2 0x36c048810908de))) (q (q (w 0x4c057805f0046 0xde403a40378136 0x26e07087690312 0xb423784d90365) (w 0x1a4040810916c2 0x6404d876906f2 0x6603f80130196 0x640b4808b1291)) (q (w 0x76c00a8711121a 0x11a200cca87006e 0x137c4268005092a 0x19644d687e501aa) (w 0x15ac00a812b022a 0xb63b38769021a 0x3540ba83b912a5 0x434702812b0cb2)))) (q (q (q (w 0x6457887670ed2 0x2344a4401983b6 0x5e44708891129a 0x196409580d51372) (w 0x1d9c2ec85d7002a 0x540b48bd90c52 0xdc0ed80110ea2 0x16ac2ae40378032)) (q (w 0x3540bc81770e8e 0x17642eb86590256 0x2bc4046c7670117 0x6431481db006e) (w 0xfc411380f68033 0x17940cb8768806f 0x4c1aa87670bce 0x74543409b95e2))) (q (q (w 0x26c00c89331bfa 0x29600c84111266 0x242c4a180331271 0x254a019c015111e) (w 0x12c4a940ab803e 0xcc6fe80350156 0x640ed80130e22 0x1d1a01aca87014a)) (q (w 0x4ac025c65901ba 0xcc086842715f6 0x640ed87670ed2 0xce01a8af1014a) (w 0x1d1a025c2550095 0x179406a8179084e 0x1d9c32c83950726 0x1c4408085af0ed2))))))) (q (q (q (q (q (q (w 0x29401a8af10066 0x24ca019c01903b6 0x6600c8033009e 0x17c8918f2901d1) (w 0xd659788b08067 0x64009803305e9 0x31c17b8074809f 0x2fc1ba83711e52)) (q (w 0xf2013c097004e 0x175c4a98e0d1b2e 0x640138949121a 0xf63b38013009e) (w 0x1ea03ac6b301ad 0x7e01e8019003e 0x188c54a850d18d5 0x5448a28e15035e))) (q (q (w 0x4843b686431536 0x25dc44f896d123a 0x1c4400f8943117a 0x7e00c8015007a) (w 0x7a035c06b0cd1 0x6dc0098021003a 0x12200eca87007a 0x2dc222401f8822)) (q (w 0x12540c684690006 0x324174884d005a 0xd4c3f287e90c2a 0x19c702808f08ae) (w 0x1241c986570cb2 0x13c3b38769021a 0x6400a83550ad6 0xf6009801d15e2)))) (q (q (q (w 0xd544a181431271 0xf4208809b0026 0x3d2027c019003a 0x2bc407c802b009a) (w 0x1da402483930ece 0x299c499402b8032 0x743b380f90056 0xac028809e8057)) (q (w 0x254c0278019007a 0x1d9c2eb81bc8057 0x2bc400983550ed2 0x3044b7403d803a) (w 0x2a4234404d812a 0xbc6e48003008e 0x25fc0c68efb184e 0x13445e8977113e))) (q (q (w 0x1bc32b884d00aa 0xe4c0c487e10fca 0x19642eb85d906f2 0x15ac02487670ed2) (w 0x6400a801306aa 0xe015801d15e2 0x1d9a017c03d0055 0xc017841100d6)) (q (w 0x25fa001c0190056 0x22f44bb89851f36 0x275c03089788057 0x13427783dd07b6) (w 0xac8038f7321ea 0x26e406887e110b6 0x43409586571c0a 0x2bc400187690ece))))) (q (q (q (q (w 0x640098355003a 0xd5420881968007 0x31a00ec7690026 0x2bc400e802b9356) (w 0x18a43b385d90bae 0x643a8876906f2 0x9200ec0030022 0x443a8801d01be)) (q (w 0x4600186290032 0x3842ec823f01a1 0x2c39b87670ed2 0x1c24040800f09d6) (w 0x2ca40ae80fd055a 0x17c07383f5006e 0xc31483550822 0x2e00c80110026))) (q (q (w 0x229c489884701a1 0x963a880c6803b 0x279c58c84950641 0x741c987e5109a) (w 0x62400a801306aa 0x175c2ec8379004a 0x15ac00587670ed2 0x4400186290032)) (q (w 0x57459480fc8017 0x17c07383f5010a 0x1b200ec013002a 0x12644ca87fd028a) (w 0x456c4dc87e50ade 0xe4c2858e3515c6 0x24f444789391156 0x175c2ec85d30222)))) (q (q (q (w 0xf543b38769165e 0x6400a800b003a 0x2e00880030c52 0x174c003802b003e) (w 0x1d443b4876706f2 0x64008800b15e2 0x4ba001c0030c52 0x392c16280fd0102)) (q (w 0x251a003c86d0216 0x13345978423021e 0x20407e80411652 0x1c3598b6101ae) (w 0x17c00186ed10da 0x20c1b840078026 0x21c07d82c50f76 0x19f405782a901c6))) (q (q (w 0x2e009805f002a 0x2594008c17d01a1 0x6659785d7006a 0x19e484484870209) (w 0x76076867b1db2 0x7400fc1071295 0x28407b8f29030a 0x2c01987670ed2)) (q (w 0x1ba00ec0130006 0x12240c084bd0afa 0x19ec76c827b0a9a 0xd7422b8fac804b) (w 0xfc401284df0192 0xcc00e83cb058a 0x5400d801300be 0x6400380030016)))))) (q (q (q (q (q (w 0xd543b48767021a 0x1c00584110026 0x8fc5fe400b8006 0x4342eb801981a2) (w 0x1da400983550ece 0x1e43b48767003e 0x104400180070016 0x82005c065000f)) (q (w 0x1c009800b036e 0x435404280688017 0x1642f280d10466 0x10441aa80231266) (w 0x1d9c086801300be 0x7600a80030ed2 0x4843a98baf00ed 0xc3b4876701f2))) (q (q (w 0x1c005801d002a 0x8fc078866e803f 0x1efc01485e501a2 0x4c1aa801f0c2a) (w 0x1da43b3810d0822 0x2c00e801b0006 0x22aa00fc015000e 0x37f42eb893b0022)) (q (w 0x1da4086801d003e 0x1044003800b0ece 0x9a003c01306aa 0x14a005c01300fe) (w 0xaf415f8a7500e6 0x387c0a488170e86 0x24846cb83d9151e 0x30c0b9890d11c2)))) (q (q (q (w 0x76c3a9873302d2 0x1a4c3888661002a 0x2e003800b0006 0x68c00784d90179) (w 0x4c3538e4b0062 0xd4c03a801506a6 0x1c00a800b0ea6 0x4c00186ed10da)) (q (w 0x1ccc3a980888017 0x2c00381b70006 0x2c051891c8017 0x76003801502d2) (w 0x29c32284f70059 0x2c00fc94b0ece 0x137401d402183b6 0xfc33b81050392))) (q (q (w 0x17ac2df85c11926 0x33427b8b9300e2 0x1be43b3801d0726 0x1743a987bf0ed2) (w 0x1c00980210c2a 0xc33e856b0016 0x254c060894a8043 0x175c48683930fc2)) (q (w 0x843b487670bb2 0x252a010c00b000e 0x1d4c012c353019e 0x2c00380150042) (w 0x4448a40218006 0x5dc1004011914e 0x1f8406a885b000a 0x2a0c322823f1c0a))))) (q (q (q (q (w 0x1608680f90242 0x1da447080931295 0x25fc322804a804f 0x5a400e8393004e) (w 0x179408680070ea6 0x76c00286150052 0xc01087670ed2 0x42e2002c00b002a)) (q (w 0x3e409080930ea6 0xc01087690ece 0x5400283d50016 0x5c4494401d800e) (w 0x1f2a015c897116a 0x191434d89d702ee 0x4c1aa866f0056 0x122404c402f802a))) (q (q (w 0x117c4708dad0402 0x1914053809308ae 0x6c00983791296 0xe4c3f0885b002a) (w 0x179408680030ed2 0xf544a987690ece 0xd5400380050022 0xa42f2810d0026)) (q (w 0x1d9c3b4801d0c2a 0x6e00580150042 0x29c6a184ef0011 0x39fc00a802b005e) (w 0x219c3fa885b0036 0x441c989b90fc2 0x7430a80290bca 0x1c440098355000a)))) (q (q (q (w 0x1da43b3810d000e 0x1f82002c00b0042 0xe4c4a1893b0182 0x142eb81110ba6) (w 0x843b48767021a 0x44a002c0070016 0x2c448b400781c6 0x2600a816911b6)) (q (w 0x1f9408a89ed0059 0x2cfc4a3400b8ad6 0xe4c3b3810d0016 0x2da417c400b8ed2) (w 0x32426f811706ba 0xde4004800b092a 0x15ac33089530ed2 0x4c00381db000a))) (q (q (w 0x1e0018753002a 0x40c069800f0f51 0x2d417c809d044e 0x4c00a80070f7e) (w 0x2b72003c0030ea6 0x2b45d587831712 0x36400085eb16d2 0x4c00a80370226)) (q (w 0x1abc26d80d68003 0x31c7948243050e 0x26009801506a6 0x4b4075800112a5) (w 0x1c3b483790012 0x4c00180050ea6 0xf1c33884548003 0x3fc084857d09b2)))))))) (q (q (q (q (q (w 0x36c05780e30122 0x16a003c05f0046 0xe4c4a98009908a 0x17643b4894d121a) (w 0xc00280070ece 0x228a003c0010026 0x545d780450172 0x140018661129a)) (q (w 0x1c3a989530017 0x62b580030002 0x14942df84a101c9 0x15f426b850508aa) (w 0x2bc04880ff0212 0x1e02f802301b6 0x18f431d858920d1 0x7c2df85c1225a))) (q (q (w 0x254c00a8dc10bd6 0x76c3a9800701de 0x400280b30026 0x1d4c00140078006) (w 0x3404988ea801f 0x254c3b480131296 0x54003800f175e 0x3c0128001000a)) (q (w 0x1e0008015000e 0x1c3b38c5b0115 0x2532006c00103b6 0x441c989530012) (w 0x1d9c3b485d90bae 0x4002801306aa 0x65a008c00d000e 0x25fc2ec85d70c8a)))) (q (q (q (w 0x1d4c00587670ed2 0x1c00680110822 0x4c1aa856b0002 0x2d456140018006) (w 0x1e00980370ece 0x1d9c08685e50031 0x24cc6fe80070ed2 0x400983550822)) (q (w 0x10c0e28f2c8017 0x24b42de86ae801b 0xbe456180b5044e 0xde4031801196d2) (w 0x3400087690ece 0x250a006c0130006 0x1da46c983930012 0x344a6890d1bfa))) (q (q (w 0x2600580050002 0x254c00a8169004d 0xc004800b0ea6 0x2342e98118801b) (w 0x76c0048767001a 0x400340098002 0x136c06280ba800f 0x3642df80851b36)) (q (w 0x4400980150b82 0x1da43b383790026 0x14003800f06a6 0x2400a80030002) (w 0x250c00b893c800f 0x40038dfd0072 0x160048005002a 0x4c3a9800b00f9))))) (q (w 0x143b483790012 0x600a80030002 0x15c000874f0005 0xde2) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  intro h43 h44 h50 h52 h54 h58 h59 h61 h64 h107 h110 h114 h123 h125 h188
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2440891 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3424,(R u1 Z15 1),(R u1 Z15 1)⟩,Z999,Z1572,Z2412⟩,⟨⟨Z466,Z3868,Z466,Z466⟩,Z1158,(R (R Z1768 u3 3) u43 43),Z2683⟩,⟨⟨(R u6 Z642 6),Z4086,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1376,(R u70 Z1947 70),Z2845⟩,⟨⟨(R u65 Z821 65),Z4162,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1485,(R (R Z2165 u105 105) u110 110),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3519,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1039,Z1619,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z527,Z4032,Z527,Z527⟩,Z1198,Z1826,Z2730⟩,⟨⟨(R u7 Z691 7),(R (R Z4103 u43 43) u107 107),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1392,(R u71 Z1994 71),Z2891⟩,⟨Z882,Z1509,(R Z2272 u107 107),Z3294⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3603,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1086 70),(R u1 Z1644 1),(R Z2487 u110 110)⟩,⟨⟨Z570,Z4049,Z570,Z570⟩,(R u57 Z1234 57),Z1850,(R Z2801 u114 114)⟩,⟨⟨Z735,Z4121,Z735,Z735⟩,Z1417,(R Z2033 u8 8),(R u57 Z2926 57)⟩,⟨Z925,Z1529,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3313⟩⟩,⟨⟨⟨Z433,Z3668,Z433,Z433⟩,(R u7 Z1122 7),Z1704,Z2594⟩,⟨⟨Z610,(R (R Z4067 u43 43) u107 107),Z610,Z610⟩,(R (R Z1318 u89 89) u122 122),Z1892,Z2819⟩,⟨⟨Z777,Z4139,Z777,Z777⟩,(R (R Z1451 u61 61) u157 157),(R u57 Z2070 57),(R u123 Z3088 123)⟩,⟨(R (R Z973 u52 52) u148 148),Z1546,Z2343,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3446,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1003,Z1581,Z2424⟩,⟨⟨Z474,Z4018,Z474,Z474⟩,Z1176,Z1778,Z2693⟩,⟨⟨(R u6 Z650 6),Z4090,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1380,(R u7 Z1962 7),Z2854⟩,⟨⟨Z845,Z4166,Z845,Z845⟩,Z1490,Z2260,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3545,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1048,Z1624,Z2468⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4036,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1207,Z1833,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z701 7),Z4108,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1396,(R u71 Z2002 71),Z2897⟩,⟨(R (R Z897 u66 66) u114 114),Z1513,Z2278,Z3301⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3632,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1095 70),(R u1 Z1653 1),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z576,(R (R Z4053 u43 43) u107 107),Z576,Z576⟩,Z1274,Z1866,Z2806⟩,⟨⟨Z749,(R (R Z4126 u43 43) u107 107),Z749,Z749⟩,Z1421,Z2040,(R u123 (R u121 Z3026 121) 123)⟩,⟨Z931,Z1533,Z2330,Z3317⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3691,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u7 Z1129 7),(R Z1715 u2 2),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z618,Z4072,Z618,Z618⟩,Z1322,(R Z1904 u69 69),Z2824⟩,⟨⟨(R Z786 u72 72),Z4144,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1457,(R u57 Z2083 57),(R (R (R (R (R Z3180 u54 54) u58 58) u61 61) u64 64) u190 190)⟩,⟨Z978,Z1552,Z2351,Z3378⟩⟩⟩,⟨⟨⟨⟨Z141,Z3488,Z141,Z141⟩,Z1022,Z1587,(R Z2433 u107 107)⟩,⟨⟨Z501,(R (R Z4022 u43 43) u107 107),Z501,Z501⟩,(R Z1186 u8 8),(R (R Z1797 u67 67) u107 107),(R Z2699 u114 114)⟩,⟨⟨(R u70 Z664 70),Z4094,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1384,(R u7 Z1973 7),Z2859⟩,⟨Z856,Z1494,Z2264,Z3247⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3553,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1056 u69 69),Z1629,Z2478⟩,⟨⟨Z557,Z4040,Z557,Z557⟩,(R Z1214 u72 72),Z1839,Z2781⟩,⟨⟨(R u71 Z720 71),Z4112,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1405,Z2011,Z2904⟩,⟨Z905,Z1518,Z2289,Z3305⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3641,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1102 70),(R u65 Z1673 65),(R u57 Z2505 57)⟩,⟨⟨Z580,Z4059,Z580,Z580⟩,(R (R Z1291 u58 58) u154 154),Z1879,Z2810⟩,⟨⟨Z758,(R (R Z4130 u43 43) u107 107),Z758,Z758⟩,Z1425,Z2048,(R u123 (R u121 Z3038 121) 123)⟩,⟨(R Z945 u67 67),Z1537,Z2334,Z3321⟩⟩,⟨⟨⟨Z450,Z3754,Z450,Z450⟩,(R u71 Z1144 71),Z1730,(R u123 Z2637 123)⟩,⟨⟨(R Z627 u69 69),Z4076,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1345 u59 59) u155 155),(R u6 Z1914 6),Z2835⟩,⟨⟨(R Z791 u72 72),Z4154,(R Z791 u72 72),(R Z791 u72 72)⟩,(R (R Z1477 u89 89) u125 125),Z2135,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨Z984,Z1562,Z2386,Z3385⟩⟩⟩,⟨⟨⟨⟨Z187,Z3500,Z187,Z187⟩,Z1032,(R (R Z1613 u64 64) u160 160),Z2439⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z4028,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1191,Z1812,(R (R (R Z2722 u54 54) u61 61) u181 181)⟩,⟨⟨(R u70 Z676 70),Z4099,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1388,(R u7 Z1978 7),(R (R (R (R Z2885 u52 52) u54 54) u64 64) u184 184)⟩,⟨(R Z866 u2 2),Z1500,Z2268,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3586,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1065 6),Z1637,(R Z2483 u110 110)⟩,⟨⟨Z566,Z4045,Z566,Z566⟩,(R u57 Z1226 57),Z1846,Z2788⟩,⟨⟨(R u71 Z727 71),Z4117,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1413,Z2022,Z2908⟩,⟨Z916,Z1523,(R (R Z2301 u61 61) u173 173),Z3309⟩⟩,⟨⟨⟨Z425,Z3651,Z425,Z425⟩,(R u7 Z1113 7),(R u50 Z1696 50),(R (R (R (R (R u50 Z2563 50) u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨(R Z601 u5 5),Z4063,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1295 u58 58) u154 154),Z1884,Z2814⟩,⟨⟨Z769,Z4135,Z769,Z769⟩,Z1430,(R Z2059 u72 72),(R u123 Z3083 123)⟩,⟨(R Z950 u67 67),Z1541,Z2339,Z3328⟩⟩,⟨⟨⟨Z457,Z3824,Z457,Z457⟩,(R u71 Z1152 71),(R (R Z1745 u66 66) u114 114),Z2678⟩,⟨⟨Z633,(R (R Z4080 u43 43) u107 107),Z633,Z633⟩,Z1365,(R u70 Z1935 70),Z2839⟩,⟨⟨(R u1 Z800 1),Z4158,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1481,(R (R Z2142 u58 58) u170 170),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨Z992,Z1566,Z2398,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3425,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1000,Z1573,Z2416⟩,⟨⟨(R Z468 u66 66),Z4015,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1163,(R (R Z1771 u3 3) u43 43),Z2690⟩,⟨⟨(R u6 Z644 6),Z4087,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1377,(R u70 Z1950 70),Z2846⟩,⟨⟨(R u65 Z824 65),Z4163,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1486,(R (R (R Z2166 u105 105) u110 110) u122 122),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3521,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1041,Z1620,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z528,Z4033,Z528,Z528⟩,Z1200,Z1827,Z2736⟩,⟨⟨(R u7 Z694 7),Z4104,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1393,(R u71 Z1997 71),Z2892⟩,⟨(R (R Z894 u66 66) u114 114),Z1510,(R Z2273 u107 107),Z3298⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3610,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1089 70),(R u1 Z1647 1),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z572,Z4050,Z572,Z572⟩,(R u57 Z1235 57),Z1851,(R Z2802 u114 114)⟩,⟨⟨Z739,Z4122,Z739,Z739⟩,Z1418,(R Z2034 u8 8),(R u57 Z2927 57)⟩,⟨Z926,Z1530,(R (R Z2326 u110 110) u125 125),Z3314⟩⟩,⟨⟨⟨Z434,Z3670,Z434,Z434⟩,(R u7 Z1124 7),(R u50 Z1705 50),Z2613⟩,⟨⟨Z612,Z4068,Z612,Z612⟩,(R (R Z1319 u89 89) u122 122),Z1895,Z2820⟩,⟨⟨Z778,Z4141,Z778,Z778⟩,(R (R Z1452 u61 61) u157 157),(R u57 Z2072 57),(R Z3104 u122 122)⟩,⟨(R (R Z975 u52 52) u148 148),Z1547,Z2345,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3469,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1004,Z1584,(R Z2429 u107 107)⟩,⟨⟨Z477,Z4019,Z477,Z477⟩,Z1178,Z1784,(R Z2694 u114 114)⟩,⟨⟨(R u6 Z651 6),Z4091,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1381,(R u7 Z1965 7),Z2855⟩,⟨⟨Z847,Z4167,Z847,Z847⟩,Z1491,Z2261,(R u123 Z3242 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3546,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1051 u69 69),Z1625,Z2469⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4037,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R Z1210 u72 72),Z1836,(R Z2750 u125 125)⟩,⟨⟨(R u7 Z704 7),Z4109,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1402,(R u71 Z2003 71),Z2898⟩,⟨Z898,Z1514,Z2281,Z3302⟩⟩,⟨⟨⟨(R Z391 u137 137),Z3633,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u70 Z1097 70),(R u1 Z1655 1),(R u57 Z2499 57)⟩,⟨⟨Z577,Z4055,Z577,Z577⟩,Z1277,Z1869,Z2807⟩,⟨⟨Z751,(R (R Z4127 u43 43) u107 107),Z751,Z751⟩,Z1422,Z2042,(R u123 (R u121 Z3027 121) 123)⟩,⟨Z933,Z1534,Z2331,Z3318⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3696,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u7 Z1130 7),Z1720,(R u123 Z2625 123)⟩,⟨⟨Z619,Z4073,Z619,Z619⟩,Z1333,Z1905,Z2829⟩,⟨⟨(R Z787 u72 72),Z4145,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1462,Z2117,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z979,Z1553,Z2382,Z3380⟩⟩⟩,⟨⟨⟨⟨Z161,Z3489,Z161,Z161⟩,(R Z1025 u5 5),(R (R Z1609 u64 64) u160 160),(R Z2434 u107 107)⟩,⟨⟨Z503,Z4024,Z503,Z503⟩,(R Z1187 u8 8),(R (R Z1798 u67 67) u107 107),Z2700⟩,⟨⟨(R u70 Z667 70),Z4096,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1385,(R u7 Z1974 7),(R (R (R (R Z2880 u52 52) u54 54) u64 64) u184 184)⟩,⟨(R u50 Z858 50),Z1496,Z2265,(R u123 Z3254 123)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3555,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1057,Z1634,Z2479⟩,⟨⟨Z560,Z4042,Z560,Z560⟩,(R u57 Z1220 57),Z1840,Z2782⟩,⟨⟨(R u71 Z721 71),(R (R Z4113 u43 43) u107 107),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1406,Z2016,Z2905⟩,⟨Z907,Z1519,(R (R Z2297 u61 61) u173 173),Z3306⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3642,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u70 Z1103 70),(R u65 Z1679 65),(R u57 Z2506 57)⟩,⟨⟨Z590,Z4060,Z590,Z590⟩,(R (R Z1292 u58 58) u154 154),Z1880,Z2811⟩,⟨⟨(R Z760 u8 8),(R (R Z4131 u43 43) u107 107),(R Z760 u8 8),(R Z760 u8 8)⟩,Z1426,Z2049,(R u123 (R u121 Z3040 121) 123)⟩,⟨(R Z947 u67 67),Z1538,Z2335,Z3323⟩⟩,⟨⟨⟨Z451,Z3756,Z451,Z451⟩,(R u71 Z1146 71),(R (R Z1742 u66 66) u114 114),(R u123 Z2638 123)⟩,⟨⟨(R Z628 u69 69),Z4077,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1346 u59 59) u155 155),(R u6 Z1918 6),Z2836⟩,⟨⟨Z792,Z4155,Z792,Z792⟩,(R Z1478 u125 125),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3206 u122 122) u125 125)⟩,⟨Z985,Z1563,Z2390,Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3501,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1034,Z1615,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z4029,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,Z1193,(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R (R Z2725 u54 54) u61 61) u181 181)⟩,⟨⟨(R Z682 u110 110),Z4100,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1389,(R u71 Z1988 71),Z2886⟩,⟨Z872,Z1502,Z2269,Z3291⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3598,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u6 Z1069 6),Z1638,(R Z2484 u110 110)⟩,⟨⟨Z567,Z4046,Z567,Z567⟩,(R u57 Z1229 57),Z1847,Z2793⟩,⟨⟨(R u71 Z729 71),Z4118,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1414,Z2023,Z2909⟩,⟨(R Z919 u3 3),Z1525,(R (R Z2302 u61 61) u173 173),Z3310⟩⟩,⟨⟨⟨Z427,Z3661,Z427,Z427⟩,(R u7 Z1116 7),Z1698,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R Z602 u5 5),Z4064,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1307,Z1886,Z2815⟩,⟨⟨Z771,Z4136,Z771,Z771⟩,Z1439,(R Z2060 u72 72),(R u123 Z3084 123)⟩,⟨Z951,Z1543,Z2340,Z3351⟩⟩,⟨⟨⟨Z459,Z3825,Z459,Z459⟩,(R u71 Z1153 71),Z1746,Z2679⟩,⟨⟨(R u6 Z635 6),Z4082,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u123 Z1368 123),(R u70 Z1938 70),Z2840⟩,⟨⟨(R u1 Z804 1),Z4159,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1482,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3211⟩,⟨Z994,Z1569,(R Z2404 u43 43),Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3441,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1001,Z1575,Z2418⟩,⟨⟨(R Z469 u66 66),Z4016,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1168,Z1773,Z2691⟩,⟨⟨(R u6 Z647 6),Z4088,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1378,(R Z1952 u110 110),Z2847⟩,⟨⟨(R u65 Z830 65),Z4164,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1487,(R (R Z2167 u105 105) u122 122),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3522,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1043,Z1621,Z2466⟩,⟨⟨Z538,Z4034,Z538,Z538⟩,Z1202,Z1828,Z2742⟩,⟨⟨(R u7 Z695 7),Z4105,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1394,(R u71 Z1999 71),Z2895⟩,⟨(R (R Z895 u66 66) u114 114),Z1511,(R Z2274 u107 107),Z3299⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3611,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1091 70),(R u1 Z1649 1),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z574,Z4051,Z574,Z574⟩,Z1237,Z1852,(R Z2804 u114 114)⟩,⟨⟨Z745,(R (R Z4123 u43 43) u107 107),Z745,Z745⟩,Z1419,(R Z2035 u8 8),(R u57 Z2928 57)⟩,⟨Z928,Z1531,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3315⟩⟩,⟨⟨⟨Z437,Z3689,Z437,Z437⟩,(R u7 Z1126 7),(R u50 Z1707 50),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z613,Z4069,Z613,Z613⟩,(R (R Z1320 u89 89) u122 122),(R Z1900 u69 69),Z2821⟩,⟨⟨Z781,Z4142,Z781,Z781⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2074 57),Z3158⟩,⟨(R (R Z976 u52 52) u148 148),Z1549,Z2346,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3470,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1013,Z1585,(R Z2430 u107 107)⟩,⟨⟨Z480,Z4020,Z480,Z480⟩,Z1181,(R (R Z1794 u67 67) u107 107),(R Z2695 u114 114)⟩,⟨⟨(R u6 Z653 6),(R (R Z4092 u43 43) u107 107),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1382,(R u7 Z1967 7),Z2857⟩,⟨(R u50 Z849 50),Z1492,Z2262,(R u123 Z3243 123)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3547,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R Z1053 u69 69),Z1627,Z2470⟩,⟨⟨(R (R Z553 u44 44) u140 140),(R (R Z4038 u43 43) u107 107),(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R Z1212 u72 72),Z1837,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 Z706 7),Z4110,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1403,(R u71 Z2004 71),Z2902⟩,⟨Z900,Z1516,Z2283,Z3303⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3635,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1099 70),(R Z1661 u161 161),(R u57 Z2502 57)⟩,⟨⟨Z578,Z4057,Z578,Z578⟩,Z1280,(R Z1874 u5 5),Z2808⟩,⟨⟨Z752,(R (R Z4128 u43 43) u107 107),Z752,Z752⟩,Z1423,Z2043,(R u123 (R u121 Z3029 121) 123)⟩,⟨Z937,Z1535,Z2332,Z3319⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3743,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u71 Z1139 71),Z1721,(R u123 Z2628 123)⟩,⟨⟨Z622,Z4074,Z622,Z622⟩,Z1339,(R u6 Z1909 6),Z2833⟩,⟨⟨(R Z789 u72 72),Z4146,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1468,Z2122,(R (R (R (R Z3184 u54 54) u58 58) u64 64) u190 190)⟩,⟨Z980,Z1555,Z2384,Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3491,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R Z1027 u5 5),(R (R Z1610 u64 64) u160 160),Z2435⟩,⟨⟨Z506,Z4026,Z506,Z506⟩,(R Z1189 u8 8),Z1799,Z2713⟩,⟨⟨(R u70 Z670 70),Z4097,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1386,(R u7 Z1976 7),(R (R (R (R Z2881 u52 52) u54 54) u64 64) u184 184)⟩,⟨(R u50 Z860 50),Z1497,Z2266,(R u123 Z3255 123)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3560,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1060 6),Z1635,Z2480⟩,⟨⟨Z564,Z4043,Z564,Z564⟩,(R u57 Z1223 57),Z1841,Z2783⟩,⟨⟨(R u71 Z723 71),Z4114,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1408,Z2017,Z2906⟩,⟨Z911,Z1520,(R (R Z2299 u61 61) u173 173),Z3307⟩⟩,⟨⟨⟨Z421,Z3644,Z421,Z421⟩,Z1105,(R (R Z1687 u105 105) u113 113),(R u50 Z2551 50)⟩,⟨⟨Z596,Z4061,Z596,Z596⟩,(R (R Z1293 u58 58) u154 154),Z1881,Z2812⟩,⟨⟨(R Z761 u8 8),Z4132,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1428,Z2051,(R u123 (R Z3050 u107 107) 123)⟩,⟨(R Z948 u67 67),Z1539,Z2336,Z3325⟩⟩,⟨⟨⟨Z453,Z3818,Z453,Z453⟩,(R u71 Z1148 71),(R (R Z1743 u66 66) u114 114),(R u123 Z2640 123)⟩,⟨⟨(R Z630 u69 69),Z4078,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1347 u59 59) u155 155),(R u6 Z1920 6),Z2837⟩,⟨⟨(R u1 Z795 1),Z4156,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1479 u89 89) u125 125),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨Z986,Z1564,Z2392,Z3388⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3505,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1035,Z1616,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z4030,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,Z1194,(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z686,Z4101,Z686,Z686⟩,Z1390,(R u71 Z1991 71),Z2887⟩,⟨Z873,Z1505,(R Z2270 u107 107),Z3292⟩⟩,⟨⟨⟨Z368,Z3599,Z368,Z368⟩,(R u6 Z1071 6),Z1639,(R Z2485 u110 110)⟩,⟨⟨Z568,Z4047,Z568,Z568⟩,(R u57 Z1231 57),Z1848,Z2794⟩,⟨⟨(R u71 Z730 71),Z4119,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1415,Z2025,Z2910⟩,⟨(R Z921 u3 3),Z1526,Z2317,Z3311⟩⟩,⟨⟨⟨Z428,Z3663,Z428,Z428⟩,(R u7 Z1118 7),(R u50 Z1699 50),(R (R (R (R u50 Z2566 50) u54 54) u58 58) u178 178)⟩,⟨⟨Z607,Z4065,Z607,Z607⟩,Z1312,Z1889,Z2817⟩,⟨⟨Z772,Z4137,Z772,Z772⟩,(R Z1449 u157 157),(R Z2061 u72 72),(R u123 Z3085 123)⟩,⟨Z952,Z1544,Z2341,Z3352⟩⟩,⟨⟨⟨Z460,Z3854,Z460,Z460⟩,(R u71 Z1155 71),Z1749,Z2680⟩,⟨⟨(R u6 Z638 6),Z4084,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1369 u89 89),(R u70 Z1941 70),Z2841⟩,⟨⟨(R u1 Z806 1),Z4160,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1483,Z2158,Z3231⟩,⟨Z997,Z1570,Z2410,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3443,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1002,Z1576,Z2422⟩,⟨⟨(R Z472 u66 66),Z4017,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1172,Z1775,Z2692⟩,⟨⟨(R u6 Z648 6),Z4089,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1379,Z1958,Z2853⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4165,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1488,(R (R (R Z2168 u105 105) u110 110) u122 122),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3524,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1045,Z1623,Z2467⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4035,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1204,Z1831,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 Z697 7),Z4107,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1395,(R u71 Z2000 71),Z2896⟩,⟨(R (R Z896 u66 66) u114 114),Z1512,Z2276,Z3300⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3613,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1093 70),(R u1 Z1650 1),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z575,Z4052,Z575,Z575⟩,Z1269,Z1860,(R Z2805 u114 114)⟩,⟨⟨Z746,(R (R Z4124 u43 43) u107 107),Z746,Z746⟩,Z1420,Z2038,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z929,Z1532,(R (R Z2328 u105 105) u125 125),Z3316⟩⟩,⟨⟨⟨Z440,Z3690,Z440,Z440⟩,(R u7 Z1127 7),(R u50 Z1710 50),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z616,Z4071,Z616,Z616⟩,(R Z1321 u122 122),(R Z1901 u69 69),Z2823⟩,⟨⟨Z784,Z4143,Z784,Z784⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2081 57),(R (R (R (R (R Z3179 u54 54) u58 58) u61 61) u64 64) u190 190)⟩,⟨(R (R Z977 u52 52) u148 148),Z1550,Z2348,Z3376⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3472,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1019,Z1586,(R Z2431 u107 107)⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z4021,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R Z1184 u8 8),(R (R Z1796 u67 67) u107 107),(R Z2697 u114 114)⟩,⟨⟨(R u70 Z661 70),Z4093,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1383,(R u7 Z1968 7),Z2858⟩,⟨(R u50 Z854 50),Z1493,Z2263,(R u123 Z3244 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3550,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1055 u69 69),Z1628,Z2471⟩,⟨⟨Z554,Z4039,Z554,Z554⟩,(R Z1213 u72 72),Z1838,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z714 71),Z4111,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1404,Z2005,Z2903⟩,⟨Z902,Z1517,Z2287,Z3304⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3639,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1100 70),(R u65 Z1670 65),(R u57 Z2503 57)⟩,⟨⟨Z579,Z4058,Z579,Z579⟩,Z1286,(R Z1875 u5 5),Z2809⟩,⟨⟨Z755,(R (R Z4129 u43 43) u107 107),Z755,Z755⟩,Z1424,Z2045,(R u123 (R u121 Z3036 121) 123)⟩,⟨Z939,Z1536,Z2333,Z3320⟩⟩,⟨⟨⟨Z448,Z3746,Z448,Z448⟩,(R u71 Z1142 71),Z1724,(R u123 Z2629 123)⟩,⟨⟨Z625,Z4075,Z625,Z625⟩,(R (R Z1344 u59 59) u155 155),(R u6 Z1912 6),Z2834⟩,⟨⟨(R Z790 u72 72),Z4153,(R Z790 u72 72),(R Z790 u72 72)⟩,(R (R Z1476 u89 89) u125 125),Z2126,Z3199⟩,⟨Z981,Z1561,Z2385,Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3495,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R Z1028 u5 5),(R (R Z1612 u64 64) u160 160),Z2437⟩,⟨⟨Z512,Z4027,Z512,Z512⟩,Z1190,Z1800,(R (R (R Z2721 u54 54) u61 61) u181 181)⟩,⟨⟨(R u70 Z673 70),Z4098,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1387,(R u7 Z1977 7),(R (R (R Z2883 u54 54) u64 64) u184 184)⟩,⟨(R u50 Z863 50),Z1499,Z2267,(R u123 Z3256 123)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3582,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1063 6),Z1636,(R Z2482 u110 110)⟩,⟨⟨Z565,Z4044,Z565,Z565⟩,(R u57 Z1225 57),Z1842,Z2787⟩,⟨⟨(R u71 Z726 71),Z4115,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1412,Z2019,Z2907⟩,⟨Z913,Z1522,(R (R Z2300 u61 61) u173 173),Z3308⟩⟩,⟨⟨⟨Z424,Z3645,Z424,Z424⟩,Z1110,Z1693,(R (R (R (R (R u50 Z2562 50) u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨Z599,Z4062,Z599,Z599⟩,(R (R Z1294 u58 58) u154 154),Z1883,Z2813⟩,⟨⟨(R Z763 u8 8),Z4134,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1429,Z2054,Z3052⟩,⟨(R Z949 u67 67),Z1540,Z2337,Z3327⟩⟩,⟨⟨⟨Z454,Z3823,Z454,Z454⟩,(R u71 Z1150 71),(R (R Z1744 u66 66) u114 114),(R Z2643 u113 113)⟩,⟨⟨(R Z632 u69 69),Z4079,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u123 Z1355 123),(R u6 Z1923 6),Z2838⟩,⟨⟨(R u1 Z798 1),Z4157,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1480 u89 89) u125 125),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3208 u110 110) u125 125)⟩,⟨Z990,Z1565,Z2396,Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3517,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1037,Z1618,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4031,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,Z1196,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2729⟩,⟨⟨(R u7 Z688 7),Z4102,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1391,(R u71 Z1993 71),Z2890⟩,⟨Z876,Z1508,(R Z2271 u107 107),Z3293⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3602,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1074 6),Z1640,Z2486⟩,⟨⟨Z569,Z4048,Z569,Z569⟩,(R u57 Z1232 57),Z1849,(R Z2800 u114 114)⟩,⟨⟨(R u71 Z732 71),Z4120,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1416,Z2028,Z2911⟩,⟨(R Z924 u3 3),Z1528,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3312⟩⟩,⟨⟨⟨Z431,Z3665,Z431,Z431⟩,(R u7 Z1120 7),(R u50 Z1701 50),(R (R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨Z609,Z4066,Z609,Z609⟩,(R (R Z1317 u89 89) u122 122),Z1890,Z2818⟩,⟨⟨Z775,Z4138,Z775,Z775⟩,(R (R Z1450 u61 61) u157 157),(R Z2063 u72 72),(R u123 Z3086 123)⟩,⟨(R Z972 u148 148),Z1545,Z2342,Z3353⟩⟩,⟨⟨⟨Z463,Z3866,Z463,Z463⟩,(R u71 Z1156 71),Z1752,Z2681⟩,⟨⟨(R u6 Z641 6),Z4085,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1375,(R u70 Z1944 70),Z2844⟩,⟨⟨(R Z814 u145 145),Z4161,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1484,(R (R (R Z2164 u105 105) u110 110) u122 122),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z998,Z1571,Z2411,Z3417⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
