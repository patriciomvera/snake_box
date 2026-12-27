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
private def s2440891 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1245208) (lf 286739) (lf 286739)) (lf 10994736881380318609451) (lf 106115691323553) (lf 6577225764)) (node (node (lf 117110136348821) (lf 119859653066816) (lf 117110136348821) (lf 117110136348821)) (lf 132504104607919) (lf 7969930299079227113608) (lf 110620845065368920025317422)) (node (lf 10537361557) (lf 35737953443865) (lf 1008921229322191048) (lf 8523726910)) (node (lf 29140078370853) (lf 139101174472891) (lf 68725987057749) (lf 3244315))) (node (node (node (lf 630813) (lf 119858042454056) (lf 630813) (lf 630813)) (lf 4094009387) (lf 13356277955) (lf 128108608430249)) (node (node (lf 1253401) (lf 139651399532616) (lf 1253401) (lf 1253401)) (lf 3959840803) (lf 129207314768067) (lf 9372026984762366017710)) (node (lf 14966595743) (lf 101716973658265) (lf 50583239688212) (lf 141304358904001)) (node (lf 56628003282983) (lf 9298023808194401632412) (lf 12913153249393756454942) (lf 3211569))) (node (node (node (lf 1812111379) (lf 128654940913716) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 116561655931074) (lf 15973834922)) (node (node (lf 7969822190145161576584) (lf 2064508) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103366442524820) (lf 6376005711) (lf 1085498367650955440)) (node (lf 10625612834976808796184) (lf 279256166205571098) (lf 136903761928345) (lf 9482761497348356702400)) (node (lf 127005875298467) (lf 69823216672815) (lf 53332689952801) (lf 3211591))) (node (node (node (lf 46732801122323) (lf 138550679928886) (lf 46732801122323) (lf 46732801122323)) (lf 16040452263) (lf 1646665) (lf 1024077)) (node (node (lf 120409073868947) (lf 138553901154406) (lf 120409073868947) (lf 120409073868947)) (lf 35737953558581) (lf 8781650092566125297862) (lf 17249018089)) (node (lf 2617548835) (lf 33539064504349) (lf 122610245001371) (lf 3326221)) (node (lf 128104447402121) (lf 140200551866527) (lf 1153045214564843680) (lf 3244397)))) (node (node (node (node (lf 1335443) (lf 128653061865496) (lf 1335443) (lf 1335443)) (lf 129204227498147) (lf 7121298999747529801888) (lf 60480052543558)) (node (node (lf 1237015) (lf 131954281152576) (lf 1237015) (lf 1237015)) (lf 132504104607913) (lf 8560262142083443753096) (lf 132507192090831)) (node (lf 12684861589) (lf 94298575369917379513745432) (lf 5704933443) (lf 17249067231)) (node (lf 10773132750418941878306) (lf 139100906021037) (lf 68725718556749) (lf 3277089))) (node (node (node (lf 1679517) (lf 131952670539816) (lf 1679517) (lf 1679517)) (lf 401453) (lf 1613893) (lf 136904835670185)) (node (node (lf 252219172996677640) (lf 126458065109076) (lf 252219172996677640) (lf 252219172996677640)) (lf 31339638579221) (lf 630859) (lf 7584211025)) (node (lf 12819095703) (lf 136902151184553) (lf 14497259668) (lf 141304224751809)) (node (lf 56628540203047) (lf 35738356244535) (lf 140202833862863) (lf 3195187))) (node (node (node (lf 3422740499) (lf 139650057355316) (lf 3422740499) (lf 3422740499)) (lf 7449468971) (lf 56629748359235) (lf 925803)) (node (node (lf 50031738740763) (lf 131956025983066) (lf 50031738740763) (lf 50031738740763)) (lf 1499191) (lf 6375989319) (lf 811091)) (node (lf 123705863954585) (lf 103916399583387) (lf 1117012018828214424) (lf 3219847)) (node (lf 1035927981531652258) (lf 106115691405487) (lf 53332622835744) (lf 3195211))) (node (node (node (lf 46732801187861) (lf 116560715481146) (lf 46732801187861) (lf 46732801187861)) (lf 35737416622121) (lf 43985364615176) (lf 62129856929895)) (node (node (lf 1286173) (lf 138554169589866) (lf 1286173) (lf 1286173)) (lf 35737953558569) (lf 53331750395977) (lf 1153058409375531192)) (node (lf 2886000675) (lf 35738221977645) (lf 14698496154) (lf 3260687)) (node (lf 128104984289417) (lf 9371810785588483047582) (lf 876643) (lf 3285391)))) (node (node (node (node (lf 40134926082057) (lf 139648178307096) (lf 40134926082057) (lf 40134926082057)) (lf 129205167055019) (lf 9445602264933327044768) (lf 15638257831)) (node (node (lf 87421443301523) (lf 116561655005256) (lf 87421443301523) (lf 87421443301523)) (lf 1080969475564880040) (lf 120410416455883) (lf 132507192058031)) (node (lf 6375612447) (lf 101717107974297) (lf 1744981) (lf 17114718431)) (node (lf 99517413531813) (lf 139101174472885) (lf 1826911) (lf 3309861))) (node (node (node (lf 647199) (lf 100067638165556) (lf 647199) (lf 647199)) (lf 11611234469) (lf 5704851525) (lf 1117024664621220008)) (node (node (lf 119307817394325) (lf 138552693194836) (lf 119307817394325) (lf 119307817394325)) (lf 270246767524986916) (lf 6241755205) (lf 141303419363561)) (node (lf 1318945) (lf 9150449853405433594024) (lf 136904298930389) (lf 141303956250849)) (node (lf 96218610196643) (lf 69823350956087) (lf 1144037465621479630) (lf 3309881))) (node (node (node (lf 10134659219) (lf 116560447045686) (lf 10134659219) (lf 10134659219)) (lf 11879702699) (lf 1468229558850879559) (lf 876589)) (node (node (lf 102815008792731) (lf 128657893703776) (lf 102815008792731) (lf 102815008792731)) (lf 279253966913847318) (lf 14966989007) (lf 2089209)) (node (lf 123708011454621) (lf 103366643761306) (lf 52233044189211) (lf 3178761)) (node (lf 252224121671548936) (lf 106115691372703) (lf 123710025113761) (lf 3211601))) (node (node (node (lf 99516071190675) (lf 128655343566906) (lf 99516071190675) (lf 99516071190675)) (lf 62126769446953) (lf 128107668906183) (lf 62129856897071)) (node (node (lf 6241361947) (lf 139654083887216) (lf 6241361947) (lf 6241361947)) (lf 66524279136297) (lf 114912858317001) (lf 2097405)) (node (lf 11208532131) (lf 68723839311901) (lf 68725987057755) (lf 3195157)) (node (lf 8560081976655523119240) (lf 35738221944865) (lf 6913024067) (lf 3219847)))) (node (node (node (node (lf 11275534473) (lf 105564391079976) (lf 11275534473) (lf 11275534473)) (lf 1053944578930204834) (lf 5033730115) (lf 136905372803303)) (node (node (lf 86871620378770) (lf 128656283091016) (lf 86871620378770) (lf 86871620378770)) (lf 3557187603) (lf 129207314784459) (lf 131407411994799)) (node (lf 6375858207) (lf 101717107875993) (lf 50583239802948) (lf 141304359002353)) (node (lf 98967590600869) (lf 139100905971869) (lf 69825498701903) (lf 3195179))) (node (node (node (lf 1695919) (lf 116560312827956) (lf 1695919) (lf 1695919)) (lf 12684992677) (lf 117111478853827) (lf 61030076801067)) (node (node (lf 101715631349897) (lf 1884262) (lf 101715631349897) (lf 101715631349897)) (lf 270246767524872212) (lf 13758980293) (lf 141303419314353)) (node (lf 35736342732825) (lf 34638576115755) (lf 136903762026649) (lf 9482770506747171700960)) (node (lf 127005338443943) (lf 34638576148511) (lf 1144036915530023070) (lf 3350935))) (node (node (node (lf 1220629) (lf 126456051843126) (lf 1220629) (lf 1220629)) (lf 11745452199) (lf 113263121064130) (lf 925773)) (node (node (lf 120409073885339) (lf 139653010145376) (lf 120409073885339) (lf 120409073885339)) (lf 12819292311) (lf 16040714443) (lf 2089143)) (node (lf 1008911880453079196) (lf 35738222026797) (lf 423388948615282714) (lf 3195149)) (node (lf 92919941079177) (lf 105015911309487) (lf 141302345441441) (lf 3277151))) (node (node (node (lf 117110136283283) (lf 139650460008506) (lf 117110136283283) (lf 117110136283283)) (lf 106114751783085) (lf 119310502109321) (lf 69826438324303)) (node (lf 4093878293) (lf 66524816023605) (lf 123709085556937) (lf 2072764)) (node (lf 1351717) (lf 95509714830349899919622172) (lf 51133398294557) (lf 3227927)) (node (lf 1400875) (lf 292766964886405152) (lf 811077) (lf 102264782405656))))) (node (node (node (node (node (lf 548883) (lf 119856968712216) (lf 548883) (lf 548883)) (lf 102816082665643) (lf 106115557105825) (lf 1892455)) (node (node (lf 810733705035423890) (lf 123158187999296) (lf 810733705035423890) (lf 810733705035423890)) (lf 106114751766697) (lf 8560226109437932765320) (lf 110621361578709332567638062)) (node (lf 12684861595) (lf 66524816023593) (lf 1080978823360118984) (lf 8523595838)) (node (lf 3020234789) (lf 103916399665325) (lf 53332555767837) (lf 3277083))) (node (node (node (lf 630829) (lf 123156577386536) (lf 630829) (lf 630829)) (lf 368683) (lf 13624713411) (lf 136905372803273)) (node (node (lf 18143619751945) (lf 1736788) (lf 18143619751945) (lf 18143619751945)) (lf 3959840787) (lf 981897982156300482) (lf 9372026984762097385646)) (node (lf 10671579287) (lf 136901614280873) (lf 119311307415701) (lf 141304358772929)) (node (lf 56628540153895) (lf 9298010295745849426076) (lf 123710025195727) (lf 3244337))) (node (node (node (lf 3422724115) (lf 131953475846196) (lf 3422724115) (lf 3422724115)) (lf 7449485359) (lf 116561924366530) (lf 130857655943338)) (node (node (lf 7969822190145161560200) (lf 2080894) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101167217803412) (lf 7449747535) (lf 1153054011731607728)) (node (lf 10625756950164884652056) (lf 270248416591036442) (lf 1117015867454554312) (lf 3162371)) (node (lf 1035923583082487970) (lf 69823216672799) (lf 53332622934096) (lf 3227975))) (node (node (node (lf 29139004497941) (lf 139650191573046) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 44535120453641) (lf 1024045)) (node (node (lf 837756402579759250) (lf 139653412798566) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772813353) (lf 1712209) (lf 17249018073)) (node (lf 2885984291) (lf 68723570860085) (lf 14899962058) (lf 3162383)) (node (lf 128104984289445) (lf 140200551833759) (lf 9445746397715736690848) (lf 3309933)))) (node (node (node (node (lf 1597587) (lf 131951596797976) (lf 1597587) (lf 1597587)) (lf 129205167038635) (lf 9445602264933595545776) (lf 60480052543526)) (node (node (lf 30238247673875) (lf 136352327729216) (lf 30238247673875) (lf 30238247673875)) (lf 864788446912544936) (lf 1663051) (lf 132507192090799)) (node (lf 846764701413228692) (lf 94300641436780481776779288) (lf 5704933395) (lf 17249067199)) (node (lf 95119098552483) (lf 139100906021021) (lf 68725718556701) (lf 3293473))) (node (node (node (lf 1679533) (lf 136350717116456) (lf 1679533) (lf 1679533)) (lf 368677) (lf 4899512387) (lf 1117024664621465800)) (node (node (lf 88520954929301) (lf 128657088397396) (lf 88520954929301) (lf 88520954929301)) (lf 33538661834773) (lf 5436448837) (lf 7584210993)) (node (lf 14966579351) (lf 136902151184537) (lf 118761551593620) (lf 141304224686305)) (node (lf 10846928735012546469922) (lf 35738356244511) (lf 140202833862815) (lf 3178809))) (node (node (node (lf 5570224147) (lf 102266795671606) (lf 5570224147) (lf 5570224147)) (lf 4228243495) (lf 56630151028807) (lf 8389533803)) (node (node (lf 50031738707987) (lf 136354072559706) (lf 50031738707987) (lf 50031738707987)) (lf 279253966913945638) (lf 7449731143) (lf 811059)) (node (lf 123708011454623) (lf 105015911211163) (lf 1117015867454455960) (lf 3227907)) (node (lf 1384489) (lf 106115691405471) (lf 53332488618016) (lf 3244363))) (node (node (node (lf 10182836931263069331474) (lf 1523770) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 62126769446959) (lf 128106595147973) (lf 69826572574827)) (node (node (lf 2214830107) (lf 139653681234026) (lf 2214830107) (lf 2214830107)) (lf 35737953558553) (lf 62128917192781) (lf 2072701)) (node (lf 3422871587) (lf 35738221977629) (lf 122060489179290) (lf 3293455)) (node (lf 128105521160329) (lf 9371806279240076607646) (lf 811075) (lf 3309935)))) (node (node (node (node (lf 145138219417609) (lf 98967321215016) (lf 145138219417609) (lf 145138219417609)) (lf 129205167022243) (lf 9445602263833815416992) (lf 16040911015)) (node (node (lf 100615582834835) (lf 1638472) (lf 100615582834835) (lf 100615582834835)) (lf 3691421747) (lf 129206509478091) (lf 140203907735759)) (node (lf 4228112411) (lf 106115288719529) (lf 51132995624981) (lf 17114718399)) (node (lf 94569275629730) (lf 139101174472877) (lf 53332690034767) (lf 3227943))) (node (node (node (lf 148439304618014) (lf 102266661453876) (lf 148439304618014) (lf 148439304618014)) (lf 12684992683) (lf 5704884293) (lf 1925227)) (node (node (lf 101715094446217) (lf 139652204838996) (lf 101715094446217) (lf 101715094446217)) (lf 270246767524986900) (lf 630853) (lf 132507192074449)) (node (lf 35736342749209) (lf 9150449853405433594008) (lf 123709622493337) (lf 141303956250817)) (node (lf 100616656707747) (lf 69823350956079) (lf 1008928926708908190) (lf 3277117))) (node (node (node (lf 10403094675) (lf 1490998) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 113812943986883) (lf 8389484621)) (node (node (lf 120407194837147) (lf 131956428636256) (lf 120407194837147) (lf 120407194837147)) (lf 279253416822489110) (lf 16040730831) (lf 2040039)) (node (lf 123708011454617) (lf 104466155389082) (lf 51133398278219) (lf 3211529)) (node (lf 252227970163589128) (lf 140200686117047) (lf 141302345490593) (lf 3244369))) (node (node (node (lf 117108257235091) (lf 131953878499386) (lf 117108257235091) (lf 117108257235091)) (lf 11216124826914795126824) (lf 119311039013061) (lf 69826572574799)) (node (node (lf 2214830101) (lf 138555109113976) (lf 2214830101) (lf 2214830101)) (lf 66524279136281) (lf 123709085573321) (lf 17181941948)) (node (lf 11476967587) (lf 68723570810925) (lf 53332555816989) (lf 3227925)) (node (lf 8560118005452542083208) (lf 292768064666533936) (lf 6913024035) (lf 92369177608216)))) (node (node (node (node (lf 13423018121) (lf 109962437656616) (lf 13423018121) (lf 13423018121)) (lf 1417261) (lf 5033746499) (lf 132506789404873)) (node (node (lf 100065759912082) (lf 131954818023496) (lf 100065759912082) (lf 100065759912082)) (lf 3959873587) (lf 120410416439491) (lf 140203773485263)) (node (lf 10805829787) (lf 106115288703145) (lf 50583239802900) (lf 141304359002337)) (node (lf 1368103) (lf 7084401006900703232156) (lf 69825498701855) (lf 3244331))) (node (node (node (lf 13825851550) (lf 1474612) (lf 13825851550) (lf 13825851550)) (lf 846773498580123812) (lf 117111747289283) (lf 495454789460115498)) (node (node (lf 6789122479188201341064) (lf 1917034) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916265447573) (lf 14027432133) (lf 132506789224625)) (node (lf 53328528777241) (lf 2287666513556575436826) (lf 136904298930377) (lf 9482770506747171569856)) (node (lf 127005875314855) (lf 69823216705591) (lf 1843297) (lf 3195205))) (node (node (node (lf 29138736029715) (lf 128655075131446) (lf 29138736029715) (lf 29138736029715)) (lf 12819226795) (lf 126457260597442) (lf 925741)) (node (node (lf 102815008776339) (lf 128658296356966) (lf 102815008776339) (lf 102815008776339)) (lf 12282290327) (lf 14966972615) (lf 1892535)) (node (lf 1008911880453079192) (lf 35738222026781) (lf 423388948615217178) (lf 3244301)) (node (lf 128104447402149) (lf 105015911309471) (lf 1153045214564909264) (lf 3318163))) (node (node (node (lf 99516339658901) (lf 109964048269376) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849709) (lf 128106595131529) (lf 69826438324271)) (node (lf 6241361941) (lf 31339638497305) (lf 132505178579145) (lf 2089087)) (node (lf 29139809902627) (lf 106115557187765) (lf 68725718605901) (lf 3277079)) (node (lf 58827831894059) (lf 106115691421873) (lf 811045) (lf 105563317338136))))) (node (node (node (node (node (lf 548899) (lf 123155503644696) (lf 548899) (lf 548899)) (lf 129204361732267) (lf 141300197728433) (lf 56631493189671)) (node (node (lf 954848893111279762) (lf 126456722931776) (lf 954848893111279762) (lf 954848893111279762)) (lf 132503030833321) (lf 8560262138234951729288) (lf 132507192090855)) (node (lf 10805813397) (lf 66524816023577) (lf 1080987069898670284) (lf 69826371108926)) (node (lf 3557105701) (lf 103916399665309) (lf 68725987057741) (lf 3178785))) (node (node (node (lf 147339658756124) (lf 126455112319016) (lf 147339658756124) (lf 147339658756124)) (lf 3288703013) (lf 13624729795) (lf 136905372803241)) (node (node (lf 252219172996694036) (lf 119860995244116) (lf 252219172996694036) (lf 252219172996694036)) (lf 92484965266054652776169490) (lf 1053955576194228418) (lf 9372022478413690945710)) (node (lf 12819095707) (lf 136901614280857) (lf 14497259716) (lf 141304224751857)) (node (lf 56628003266595) (lf 9298023808193998979228) (lf 140202833862875) (lf 3309873))) (node (node (node (lf 5570207763) (lf 136351522422836) (lf 5570207763) (lf 5570207763)) (lf 3154468903) (lf 116561924391109) (lf 15772237994)) (node (node (lf 1269787) (lf 123159932829786) (lf 1269787) (lf 1269787)) (lf 103366241058964) (lf 6375989323) (lf 9445818464106941382832)) (node (lf 123705863954589) (lf 279255615845777434) (lf 1008925627771322520) (lf 3187075)) (node (lf 1035927981128999074) (lf 96111964126363120197550110) (lf 53332622934048) (lf 3342663))) (node (node (node (lf 46731190542357) (lf 105565599039546) (lf 46731190542357) (lf 46731190542357)) (lf 8781505959783715651750) (lf 43985364631620) (lf 13429788193594112835628)) (node (node (lf 981871590655615122) (lf 131957099724906) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772813337) (lf 53331750412361) (lf 16712016089)) (node (lf 3422855203) (lf 68723570860077) (lf 14899962010) (lf 3211535)) (node (lf 101716705222793) (lf 7084410014100092207262) (lf 1153045214162190496) (lf 3342701)))) (node (node (node (node (lf 1597603) (lf 136349643374616) (lf 1597603) (lf 1597603)) (lf 102816082649251) (lf 9445602264933595545760) (lf 56631426072614)) (node (node (lf 1252017190694215698) (lf 138551351017536) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 1080961229026328744) (lf 12175256455500821782594) (lf 140203907735783)) (node (lf 1302559) (lf 106115288719541) (lf 6107586627) (lf 141304358887647)) (node (lf 99517145063587) (lf 106115557138605) (lf 105180088500219139439820828) (lf 3178789))) (node (node (node (lf 13691617436) (lf 138549740404776) (lf 13691617436) (lf 13691617436)) (lf 499757) (lf 46734412128323) (lf 1117024664621465768)) (node (node (lf 119307280507029) (lf 131955623329876) (lf 119307280507029) (lf 119307280507029)) (lf 29140480991253) (lf 6241787981) (lf 7583965233)) (node (lf 14966841503) (lf 136901614182553) (lf 14295793812) (lf 141304224686273)) (node (lf 10847144907794660253730) (lf 69823350956091) (lf 140202699612367) (lf 3211577))) (node (node (node (lf 3422773267) (lf 105565330604086) (lf 3422773267) (lf 3422773267)) (lf 7449468967) (lf 56630151012419) (lf 1024107)) (node (node (lf 10404224882845128286226) (lf 138553095848026) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 279253966913945622) (lf 7449862223) (lf 679987)) (node (lf 106113677893785) (lf 104466222637226) (lf 1794139) (lf 3260675)) (node (lf 2066251531580122365960) (lf 140200686117051) (lf 123710025179345) (lf 3342667))) (node (node (node (lf 10182981046451145187346) (lf 123157785346106) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 35737416605737) (lf 119311039013063) (lf 69826572574823)) (node (node (lf 1946378261) (lf 136355548954736) (lf 1946378261) (lf 1946378261)) (lf 66524816023607) (lf 62128917192777) (lf 8389369917)) (node (lf 6644129827) (lf 68723839311925) (lf 53332555817045) (lf 3326223)) (node (lf 6789194545579406164104) (lf 1581121) (lf 811043) (lf 3252619)))) (node (node (node (node (lf 145140366901257) (lf 100066832859176) (lf 145140366901257) (lf 145140366901257)) (lf 837765199746654370) (lf 1597507) (lf 15503777959)) (node (node (lf 100615985504407) (lf 123158724870216) (lf 100615985504407) (lf 100615985504407)) (lf 3959857203) (lf 120410282221763) (lf 140203907735727)) (node (lf 6375596059) (lf 106115288719513) (lf 46734814781461) (lf 17114587327)) (node (lf 98967322140834) (lf 139101174472861) (lf 69825498701915) (lf 3309863))) (node (node (node (lf 1433759) (lf 105565196386356) (lf 1433759) (lf 1433759)) (lf 11879686309) (lf 11953868503918762827842) (lf 7449960523)) (node (node (lf 119307280490633) (lf 1785946) (lf 119307280490633) (lf 119307280490633)) (lf 252230719546621972) (lf 761933) (lf 132507192074417)) (node (lf 53328528793625) (lf 9150449853405433495704) (lf 136903762026697) (lf 141303956119745)) (node (lf 127004935774371) (lf 69823350956063) (lf 1144037465621479582) (lf 3277119))) (node (node (node (lf 10403111059) (lf 119858981978166) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 127007083520195) (lf 8389484589)) (node (node (lf 102814874558611) (lf 136354475212896) (lf 102814874558611) (lf 102814874558611)) (lf 12819308727) (lf 13893198023) (lf 2039991)) (node (lf 864779649745649816) (lf 1548349) (lf 51133398278171) (lf 3227913)) (node (lf 252227970163572744) (lf 140200686117039) (lf 141302345441489) (lf 3342673))) (node (node (node (lf 99516339626131) (lf 136351925076026) (lf 99516339626131) (lf 99516339626131)) (lf 11216124835161333678124) (lf 128107132035269) (lf 69826572574767)) (node (node (lf 4093911069) (lf 139654620758136) (lf 4093911069) (lf 4093911069)) (lf 35737953542185) (lf 132505178595529) (lf 17181941948)) (node (lf 11476983971) (lf 68723570810909) (lf 51133398294605) (lf 3277077)) (node (lf 8560118009301034123400) (lf 292768064666533920) (lf 7181459523) (lf 98966247473176)))) (node (node (node (node (lf 13423149193) (lf 116559507521576) (lf 13423149193) (lf 13423149193)) (lf 3288703019) (lf 5570617411) (lf 132506789404841)) (node (node (lf 100066162573463) (lf 136352864600136) (lf 100066162573463) (lf 100066162573463)) (lf 3691405347) (lf 129206509461699) (lf 140203773485231)) (node (lf 10805829783) (lf 106115288703129) (lf 46734747664404) (lf 141304359002305)) (node (lf 30239321546787) (lf 9298023808194401697964) (lf 69825364451407) (lf 3309867))) (node (node (node (lf 1204243) (lf 123157382692916) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 117111747322053) (lf 131407411765419)) (node (node (lf 7969714099905612644488) (lf 1966192) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103915996881045) (lf 114362968260804) (lf 1153054011731804368)) (node (lf 53330676293661) (lf 279256166205636650) (lf 123709622395033) (lf 9482770506746634698944)) (node (lf 100617059360931) (lf 69823216705583) (lf 53332690051153) (lf 3227973))) (node (node (node (lf 46730922074131) (lf 131953610063926) (lf 46730922074131) (lf 46730922074131)) (lf 16040452267) (lf 126457663258823) (lf 8389533773)) (node (node (lf 120407194820755) (lf 131956831289446) (lf 120407194820755) (lf 120407194820755)) (lf 855785096552431766) (lf 16040714439) (lf 139654621610166)) (node (lf 1008911880453062808) (lf 68723839311931) (lf 414381199000682522) (lf 3260685)) (node (lf 128104984289447) (lf 140200551866551) (lf 1013431976446263456) (lf 3178861))) (node (node (node (lf 117108525703317) (lf 116561118134336) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783081) (lf 128107668971721) (lf 69826438291535)) (node (lf 6241624093) (lf 66524279119913) (lf 132506252353741) (lf 69826438225983)) (node (lf 2751766563) (lf 106115557187757) (lf 68725718605853) (lf 3162395)) (node (lf 10994520702001000833058) (lf 106115691421857) (lf 6644342821) (lf 109961363914776))))) (node (node (node (node (node (lf 141841429446674) (lf 126454038577176) (lf 141841429446674) (lf 141841429446674)) (lf 102815948431523) (lf 141300197728417) (lf 61029808136231)) (node (node (lf 954862087519248530) (lf 128655746220096) (lf 954862087519248530) (lf 954862087519248530)) (lf 132504104607917) (lf 8560262142083443769480) (lf 140203907735787)) (node (lf 12684894365) (lf 66524279021593) (lf 6107603027) (lf 17249067247)) (node (lf 3557138469) (lf 139100906021045) (lf 68725987057693) (lf 3211553))) (node (node (node (lf 1417373) (lf 128654135607336) (lf 1417373) (lf 1417373)) (lf 4094042157) (lf 111063963566275) (lf 132506789159081)) (node (node (lf 252219172996694024) (lf 123159530176596) (lf 252219172996694024) (lf 252219172996694024)) (lf 1482805) (lf 1679437) (lf 1974385)) (node (lf 14966579355) (lf 106115288604825) (lf 118761551593620) (lf 141304224751841)) (node (lf 56628540137507) (lf 1564735) (lf 123710025195679) (lf 3162419))) (node (node (node (lf 1812127763) (lf 138550545711156) (lf 1812127763) (lf 1812127763)) (lf 4228243499) (lf 1630279) (lf 130857655943338)) (node (node (lf 50031738724379) (lf 126458467762266) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163456660) (lf 7449731147) (lf 1153054011328954544)) (node (lf 106113677910169) (lf 105016045559963) (lf 1117015867454554264) (lf 3195139)) (node (lf 1035927981531660455) (lf 106115691405495) (lf 436900847076114464) (lf 3162443))) (node (node (node (lf 46732801155093) (lf 109963645616186) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 43985364631560) (lf 1957999)) (node (node (lf 981886983952629915) (lf 136355146301546) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524279136309) (lf 62128917192783) (lf 16712016057)) (node (lf 6644080675) (lf 68723570860061) (lf 122060489179290) (lf 3244303)) (node (lf 128105521225897) (lf 9371810785588751483038) (lf 843875) (lf 3162479)))) (node (node (node (node (lf 13020446866) (lf 138548666662936) (lf 13020446866) (lf 13020446866)) (lf 129204361715875) (lf 9445602264933595480224) (lf 16040927463)) (node (node (lf 1252030385236402194) (lf 139650862661696) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 1080969475564880044) (lf 12175328513094859710530) (lf 132507192058063)) (node (lf 4228128799) (lf 101717107974313) (lf 6107586579) (lf 141304358756543)) (node (lf 99517413499043) (lf 106115557138589) (lf 105181121531399715324264476) (lf 3227941))) (node (node (node (lf 385055) (lf 139649252048936) (lf 385055) (lf 385055)) (lf 11879686315) (lf 5704818755) (lf 1117020816129196200)) (node (node (lf 119307817394327) (lf 136353669906516) (lf 119307817394327) (lf 119307817394327)) (lf 33538661720085) (lf 663629) (lf 62129789599792)) (node (lf 8191210140627843104918) (lf 7084382990303170461848) (lf 123709622493385) (lf 141304224555201)) (node (lf 10847144912193109418018) (lf 35738356211759) (lf 140202699612319) (lf 3277113))) (node (node (node (lf 5570256915) (lf 109963377180726) (lf 5570256915) (lf 5570256915)) (lf 7449600047) (lf 1468216364308684866) (lf 876621)) (node (node (lf 10404368998033204142098) (lf 126458870415456) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 252231819058266134) (lf 14027448523) (lf 6577340466)) (node (lf 123705863938201) (lf 104466222637210) (lf 52233044189259) (lf 3350935)) (node (lf 252227970163589156) (lf 106115691372719) (lf 141302345490649) (lf 3178833))) (node (node (node (lf 10182981059645553156114) (lf 126456320278586) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 62126769446957) (lf 128107132035271) (lf 62129856897103)) (node (node (lf 4093878299) (lf 138554572243056) (lf 4093878299) (lf 4093878299)) (lf 31339772715033) (lf 12396716465226540220488) (lf 8389361724)) (node (lf 3615787041520735256611) (lf 68723839311917) (lf 53332555817037) (lf 3178773)) (node (lf 8560118009301034123428) (lf 35738356162593) (lf 7181492323) (lf 3187075)))) (node (node (node (node (lf 110512261243017) (lf 102265856147496) (lf 110512261243017) (lf 110512261243017)) (lf 1053937981860438178) (lf 4765294659) (lf 1071984270166769830)) (node (node (lf 100615985488019) (lf 126457259802696) (lf 100615985488019) (lf 100615985488019)) (lf 3557187619) (lf 129206375243971) (lf 131407411994831)) (node (lf 6375596055) (lf 136902151184567) (lf 51132995510293) (lf 1153061708313116862)) (node (lf 98967590576290) (lf 139100905971885) (lf 53332690034719) (lf 3162411))) (node (node (node (lf 1695903) (lf 109963242962996) (lf 1695903) (lf 1695903)) (lf 12685025453) (lf 112713432342723) (lf 7181459499)) (node (node (lf 119309428007061) (lf 1835104) (lf 119309428007061) (lf 119309428007061)) (lf 270245118056103956) (lf 14027432139) (lf 141303419314385)) (node (lf 53330676293663) (lf 1531963) (lf 119311307448473) (lf 141303419248833)) (node (lf 100617059377319) (lf 34638576148527) (lf 1144037465621381278) (lf 3309887))) (node (node (node (lf 84672462880915) (lf 123157516910646) (lf 84672462880915) (lf 84672462880915)) (lf 16040468655) (lf 127007486189767) (lf 1024113)) (node (node (lf 120407060603027) (lf 138553498501216) (lf 120407060603027) (lf 120407060603027)) (lf 105015642742935) (lf 14966972619) (lf 2089191)) (node (lf 1008894837821505688) (lf 35738222026805) (lf 423388948615282762) (lf 3178765)) (node (lf 97318121824421) (lf 140200686117023) (lf 123709622460577) (lf 3277149))) (node (node (node (lf 117108525670547) (lf 138550948364346) (lf 117108525670547) (lf 117108525670547)) (lf 97318524526761) (lf 128107668906181) (lf 69826438324327)) (node (node (lf 6241394717) (lf 139654889193596) (lf 6241394717) (lf 6241394717)) (lf 35737953542169) (lf 132506252353743) (lf 17181941948)) (node (lf 93469629776035) (lf 95507501207548606221221916) (lf 68725718605909) (lf 3162391)) (node (lf 8560118009301034107016) (lf 292768064398032928) (lf 7181459491) (lf 100065759117336)))) (node (node (node (node (lf 368669) (lf 1376296) (lf 368669) (lf 368669)) (lf 3020251173) (lf 3615931174303144902723) (lf 136904835915977)) (node (node (lf 100066162565266) (lf 138551887888456) (lf 100066162565266) (lf 100066162565266)) (lf 3691405331) (lf 129207314800843) (lf 9372026984762366017742)) (node (lf 12819112095) (lf 136902151184565) (lf 414377900465750036) (lf 141304358904033)) (node (lf 56627600613411) (lf 9298023808194401697948) (lf 69825364451359) (lf 3178801))) (node (node (node (lf 1543675923) (lf 126455917625396) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 112163609419970) (lf 15973834954)) (node (node (lf 7969822186296669536392) (lf 2031736) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366442524836) (lf 1695823) (lf 1153054011731804336)) (node (lf 53330676293657) (lf 279256166205636634) (lf 136904298930329) (lf 9482770504547611443392)) (node (lf 127005338427555) (lf 69823216705567) (lf 53332690051105) (lf 3162439))) (node (node (node (lf 46731190509587) (lf 136351656640566) (lf 46731190509587) (lf 46731190509587)) (lf 12819226791) (lf 126457663250626) (lf 8389533741)) (node (node (lf 120409073901723) (lf 136354877866086) (lf 120409073901723) (lf 120409073901723)) (lf 1515577) (lf 16040845519) (lf 2039929)) (node (lf 1335331) (lf 33539064504365) (lf 423388398255423514) (lf 3293453)) (node (lf 128105521160359) (lf 140200551866543) (lf 1153045214564909216) (lf 3195245))) (node (node (node (lf 117110136316053) (lf 1572928) (lf 117110136316053) (lf 117110136316053)) (lf 132503030849705) (lf 8560262142083443769540) (lf 69826438291503)) (node (lf 10805813403) (lf 66524279119897) (lf 132506252353737) (lf 8523726942)) (node (lf 3557072931) (lf 106115557187741) (lf 53332555767885) (lf 3195163)) (node (lf 10994736874783114616866) (lf 141300197744829) (lf 565285) (lf 116558433779736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23e617382ed1069 0x23e442682f91061 0x2134181881491f7 0x23fe17c884c91fb) (w 0x18fa480c07f0a55 0x1d9401949038846 0x1d1c3f88764920b 0x6a4483c0070066)) (q (w 0xeec3804909834e 0x24361bd834e9217 0x127c487c5ad0ac5 0x1d0c3f787569223) (w 0x24560038913804a 0x1284322491780d2 0x1d0e3a180069233 0x9448dc7490eb1))) (q (q (w 0x244a48fc765123b 0xb2a489c007030e 0x3842b249218346 0xd3c09685649247) (w 0x249e02c851a924b 0x18ea494c4290c01 0x124401d492b8bd2 0x24be131803a925b)) (q (w 0x24ba498c68f0075 0x17ac003492f89ba 0xb23a4c7490e8e 0x10c43004933871a) (w 0xa4c17182b4926b 0xa541b182b0926f 0x24ee2f786ce9273 0x1bc23e1c7ed0f85)))) (q (q (q (w 0x1fb43c9493d8e3a 0x24fe2f386008f27 0x1bba4a0c44b0c11 0x19b438049438ae2) (w 0xe4e1c9802c928b 0x1c0a4a3c2890825 0xf3448649498b2a 0x25362c887029297)) (q (w 0x1b0a4a7c35d0ddd 0x10424a8c69309ee 0x1fc43bf49538512 0xcc06787650eff) (w 0x1c0c266870092ab 0x256609683e892af 0x14923bec7ef0ef9 0x164437f495b887a))) (q (q (w 0x257e26186fe92bb 0xea4b0c5990b92 0x16542e2496384be 0x179c336860a92cb) (w 0x25a62f3860c92cf 0x25ae33685e70c11 0x1bd24b6c67d0dfd 0x1b3428e496f8722)) (q (w 0x25ce27685c892e3 0x1db24bac363067d 0x10223a7c0330e9e 0xafa3b6c31b0512) (w 0xc6c4a3497786f6 0x257e260895e928f 0xf143b487e90f69 0xec438147b58066))))) (q (q (q (q (w 0x25ee1d8870092f3 0x1af24bec6670dfd 0x102a4bfc6c704ae 0x1a4449849818512) (w 0x260e36489349263 0x178a4c2c3910581 0x54c06049878a7a 0xe541c94989864e)) (q (w 0xe5639686f08727 0xe761cf80270739 0xe7e21184b90885 0x1faa3e3c7ef0f8d) (w 0xcc340876b0fb6 0x263603382b29317 0x1d0a4c7c36d0ddd 0x1d1614c87438e8a))) (q (q (w 0x924c8c0670a35 0xd5c15847578eae 0xaca4c9c2f9052a 0x19dc4bd499580c6) (w 0x18ec254848c932f 0x247e48f80329333 0x1fc43a3499b827a 0x4e403180a48e8f)) (q (w 0x267e1d882ca933b 0x1bc24d0c7250de1 0xea416649a38e56 0x269e03f82c4934b) (w 0x182a4d4c30d0825 0xa6c16649ab8cee 0x26be33b8608935b 0x1bca4d8c7190de1)))) (q (q (q (w 0x19ac37f46f38e32 0x26d609a85c89367 0x1c0a4dbc3550df1 0x199c30449b9874e) (w 0x26f633386c09377 0x17124dfc4310a31 0x61415a49c1827e 0x27160c2893e9387)) (q (w 0x1bba4e3c1850571 0xa4c36749c986aa 0x27361ab833e9397 0x273e2f381a70c15) (w 0x170a4e8c1850561 0x68c30549d389da 0x1bfa4ebc5e713ab 0x25f436149d98cda))) (q (q (w 0x276e214852a92fb 0x2776198807f0669 0x26ea4edc05913b5 0xa4c15849bb888e) (w 0x27861b186ee93bf 0x18fa4f1c6a30c7d 0x5e430049e58e22 0x27a61dd870293cf)) (q (w 0x1b3a4f5c6770dfd 0x1d9c01949ed8bee 0x27be1d687008ecf 0x1c024f8c5e70d9d) (w 0x10c423249f3874e 0x10224fbc4ed13eb 0x199c32049f9864e 0xa4c17382cc93f7)))))) (q (q (q (q (q (w 0x27fe07a85c493fb 0x1f9a500c2950561 0x108c25247e78fde 0x1d8e3f787629407) (w 0x236a502c2950d9d 0x22fa503c5e70bd2 0xa4c4254a098da2 0x8dc1cd4a0b852a)) (q (w 0x283e1d482ca941b 0xd744434a118536 0x4b41f34a1390e2 0xa4015839a942b) (w 0x24be1ed892e942f 0x21b413883ad07e5 0x286641188d311b2 0x27fe2c389ff0ddd))) (q (q (w 0x1c0450dc3ad1099 0xeec19f4a1d9216 0x1fbc3df4a1f8536 0x28862f3860a8f7f) (w 0x288e39b84ff0d89 0x4ba512c6571159 0x55a513c14b01be 0x1032514c11b01fe)) (q (w 0x84c1a64a2b86f6 0x28be2ca86fe945b 0x28c600b85410181 0x22aa519c0170175) (w 0xe0437b4a358c92 0x18a42a086e8946f 0x1eee3f887ba9473 0xd3251dc3550699)))) (q (q (q (w 0x8fc1654a3d8422 0x1fb43de4a3f8482 0x9448d87a08f7b 0x1d1e3a380069237) (w 0x1b1a520c1210821 0x15c44524a438bae 0x943ed875e948b 0x291e07d82b28ebf)) (q (w 0xaca524c3750dde 0x1c0a031c06306ea 0x29361e18a4b8b36 0x293e127824d0595) (w 0x161c528c3750ddd 0x1984331802494a7 0x18fa52ac7f10eb2 0xca52bc02d0926))) (q (q (w 0x3ec37747638ec6 0x296e105834c94b3 0xea52ec20b0059 0x29252fc68b0d12) (w 0x194c0124a6180b6 0x1d943f887590caa 0x1d6652986790066 0x30a3b2c0ff0819)) (q (w 0x127c2704a63802e 0x299e00b848694cb 0x29a624f86970c7d 0x29ae26f84d10d89) (w 0x1522536c49f0c7d 0x29be2f085db02a6 0x1c02538c49f0ac5 0x5c0604a738cd6))))) (q (q (q (q (w 0x29de01583a494eb 0x29e609f82f707e9 0x25da501c4b91405 0xcb45184a7b863e) (w 0x28e61968a389463 0x1a4cec2f71339 0x1d34003474b8e96 0x1d363ae8024800f)) (q (w 0x923adc75b0049 0x1da401940258ec2 0xce3b580328ebb 0xa923b0c7a70549) (w 0x1fbc3bb42a58f52 0x1dae3f787968ed3 0x1dc23b0c7ef0ec1 0x1fc43cc47718fe2))) (q (q (w 0x1e5e3f887c88eef 0xa923ccc7f10fbd 0x1fb43aa42a58fe2 0x1dce3f687728eab) (w 0x1e3a3bcc7ed0ef1 0x1fb43a5478f8fda 0x1e3f480068e97 0x1d723a6c7e90e99)) (q (w 0x1f6c3c5475d8fd2 0xce3ed80328f17 0x2482012c7b90049 0x1e9e14d83a905d2) (w 0x1ea609f830107f1 0x27423dcc4a1084d 0x14923e4c29505ea 0x1f6e2508499087e)))) (q (q (q (w 0xb0c16082390325 0x24e23f4c0790fbf 0x243f447ed830a 0x1fbe11786408fd3) (w 0x1fda3f8c7ed1061 0x1fca53ec30105d2 0x29f653e881505d6 0x262167c19d059d)) (q (w 0xdc2d84a7f8256 0xd42db45b18b6a 0x2a0626f86a30b6b 0x2a0e32b864d11c9) (w 0x2a1643289791095 0x23aa543c12701c5 0x27a450d4a898c9a 0xeec4264a1b8e06))) (q (q (w 0x286c5424a8b875a 0x26ae2f789aa950b 0x272546c4db08bd 0x84c3204a8f8256) (w 0x21d44f488f49523 0x9840bb4a9390be 0x4840ab4a9584ba 0xc1c00881d4952f)) (q (w 0x2a6e326885a9533 0x2a7617982f10fe5 0x2a7440a83070fed 0x2041c782c0953b) (w 0x11cc23b86c0953f 0x2a8e1d4833e9543 0x247a552c871110e 0x4d4553c4eb09ce))))))) (q (q (q (q (q (q (w 0x20342e285c30276 0xfca09ac8d511da 0x121a09dc3a906ba 0x232a554c4d109b6) (w 0x190a555c8d50ae2 0xa6c1654aad840a 0x22dc2ca88b4955f 0xd5c3e44ab19186)) (q (w 0x2ad64f488529567 0x2ade40982e71029 0x2adc17882fd1061 0x2ae61d6887e956f) (w 0xbf441a4abb8e06 0xbe44094abd9032 0x247a55ecabd0606 0x25862e289610afe))) (q (q (w 0x156255fc77f1209 0x1d743c4814101d6 0x15b42e185c512be 0x1e140a04ac18a0e) (w 0x2b162f388b89587 0x179c4544ac78d9e 0x2b2e21985189593 0x1b5442a4acd8afe)) (q (w 0x2b4636988b8959f 0x2b4e0a0874d0f11 0x1d9a56ac6d510ad 0x2afc0664ad78ef2) (w 0x2b662f486ce957f 0x245256dc7730eb5 0x1c3ba4add8196 0x1b544294adf80da)))) (q (q (q (w 0xefc1de891e95c3 0x2b9637888c095c7 0x1ba2573c3bb0599 0xbd41f94ae98656) (w 0x15b428d4aeb84e2 0x22ac4d988ac95db 0x2bc613886ae95df 0xac2579c1a31355)) (q (w 0x2bd61af81818302 0x170a138c27107e5 0x2be62b78af789d2 0xaca57dc4e30b85) (w 0x67c4834afd86ae 0x5042e54aff8342 0x2c0e28686ce9603 0x276c15a45f58bea))) (q (q (w 0x1c0a4edc1850c02 0x943f24b05875a 0x2c262598b078cca 0x2472585c0590a51) (w 0x18044828b0d8966 0x2c46287874a961f 0x2bda589cb051069 0x142c3a14b158afe)) (q (w 0x141c4c84b178a12 0x19b44854b198ada 0x2c762b7891c9637 0xad436485150c01) (w 0x2bd614a8af48a2b 0x15fc48e4b1f85fa 0x15d45654b218b06 0x2c9626b8a029647))))) (q (q (q (q (w 0x9a403687730ecd 0x29e41fa804101d6 0x2c9e159833f07e6 0x2182594c24912a9) (w 0x6145004b2b8daa 0x2cbe37a8355165b 0xa541d68357164d 0x179c33f8b0e964f)) (q (w 0xbf45974b0f830a 0x2cc600881d2965f 0xd84599c0690565 0x4dc1fa4b35852a) (w 0x8243204b3786ae 0x2cee2f488ba9673 0x2cf619f80c50ac9 0x257c2e14b3f86aa))) (q (q (w 0x1e1c3b18b211683 0x2ca419e4b438f0a 0x2b5c0464b45867e 0x18456bc2cd149e) (w 0x14625a3c2950566 0x146a216c509085a 0x1d2c5a4c50b00c2 0x24143ab8b21085a)) (q (w 0x14825a5c7630ece 0x24143ab8b210866 0x2cfc37b4b4d8ec6 0x2c5c2198756967f) (w 0x2d125a7c51b0a42 0xa545a48b4f055e 0x247a5a2c17f166a 0x9340e74b4f8492)))) (q (q (q (w 0x260c28c4b518486 0x9d40e649838862 0x13a42758169002a 0x50406785cb068a) (w 0x1e7c3ab877f1642 0x1d8c48287510f0a 0x166c2cc8b511696 0x2bd459a87010e06)) (q (w 0xa5415a806700c2 0x2d0c0a08960839b 0x2d0e218851c92c3 0x22fa5a9c6db11bd) (w 0x1b544314b5585fa 0x223c1d4886296af 0x2d6e559888e96b3 0x264a5aec35714f1))) (q (q (w 0xeec5954b5f830a 0x5d60ba82149657 0xbec03382950569 0x11c0474b61830a) (w 0x14242858746811f 0x1d262f6874896c7 0x1d1a5b2c7971209 0x19402e8757085a)) (q (w 0x10b45b1851a885b 0x10b63b189051642 0x10bc3ab805f0e8d 0x2d8c28d85190866) (w 0x2d9e3b189051642 0x170a5b4c5e91081 0x16645a04b6b954e 0x2db62c089e09683)))))) (q (q (q (q (q (w 0x7fa5b7c17f16c5 0xbf459646398c72 0xd8c124833c96e3 0x2b52124c701052a) (w 0x5042e44ad585c6 0x1e1e3c3890512be 0x1e1a5b9c783019d 0x2bd448e89050b32)) (q (w 0x1e1e1d683bd077e 0xd0c067808f14c1 0x1e0c3bd891d0446 0x16642df875d120a) (w 0xef41dd83bf052a 0x1dee24c8500811f 0x1722530c63703fd 0x2d044af858515a6))) (q (q (w 0x14e4400495f8b32 0x2dd627285c895a7 0x24125aacb550fd9 0x8ac4afc91d12be) (w 0x27845298a010b0a 0x5fc0ff4b7786c6 0x1dac3ac80cf0686 0x1d343ab86ff0f06)) (q (w 0x1614115805b011e 0x27845298a010566 0xefc14a836316ee 0x2bda047c3ad077a) (w 0x2b6c0364af78b0a 0x2474124890495b7 0x166c4f0858515ea 0x9263818a530b32)))) (q (q (q (w 0xb8c17e8ae1117d 0x8ac5a74b778fda 0xa54500833d0e02 0x294c1b189e10b0a) (w 0x2d3e38185990b36 0x2b965728b77103d 0x16343ebc74d0fad 0x2de63f6882e8b1b)) (q (w 0x2b0a5bdc57113c1 0x2d042e2876301e6 0xcfc2a887029587 0x2dee5bd88208aa3) (w 0xfd2522c5811489 0x2dfe1ae8b7d827e 0x24725c0c4b70a01 0x12bc48f4b838cc6))) (q (q (w 0x1bbc2e18b4106ca 0x2e1638183bd077e 0x20ea5c3c0770215 0xa6c5734ae595ca) (w 0xefc1de890495cf 0xd94111833c9713 0x2a9c3c28b009717 0x2e3e5538b00971b)) (q (w 0x1cb43b18b8d1179 0x16642cd88c110fe 0x1e1a5c8c3ad077a 0x2e4401188bf05fa) (w 0x2e4e17e8b349723 0x2e465c88b95917e 0x73617e81850399 0x25525cbc54d117e))))) (q (q (q (q (w 0xcfc134854d1692 0x2e5c1ab82f507e6 0x2e542cc859b052a 0x25564518ae51722) (w 0xefc58f8b9312c1 0x2e4638183ad077a 0xd0c5cac1f90c81 0x17140a0836101d6)) (q (w 0x19b45a940eb852a 0x2d4e445872d11da 0x1c0c1d68b9111e6 0x1e140754b978dfe) (w 0x22b457786730ec6 0x2e5c458887d0e5a 0xefc1de83ad0cce 0x2b944aa87030dfe))) (q (q (w 0x19b436d882481d7 0x255640c872d1052 0x10b2075c0eb103d 0xa5458f82b502f6) (w 0x1d5a577c06705f6 0xd844ca4b978cb2 0x1d8c5cb4995852a 0x2e5e2cc859b077a)) (q (w 0xabc0ff816903a1 0x28c067833f068a 0x270c17d829500b6 0x2a9c3bf87770b96) (w 0x1c043358675120a 0x1cb44568995172e 0x22bc58f8b2710fa 0xa5417d8b611162)))) (q (q (q (w 0xabe2cc859b0a9a 0x2c362cc8b0d1711 0xd7c5868b450e01 0x148459a82b3056a) (w 0x20ac40e82ff00ce 0xa542cd8599055e 0x2d0457742af8a9a 0x5ee0bd82b495df)) (q (w 0x1cb457a80a10269 0xefc57788f31116 0xbec38183ad077a 0x22b44ca8b6a826b) (w 0x22bc43e8b1f0e5a 0xefc17d81351162 0x4d638183ad077a 0xacc2e1835f154d))) (q (q (w 0x19c3968829166a 0x20ac40e881905fe 0xef41d68135105a 0x3ac1578703077e) (w 0x2c02075c29515ca 0x1e1c42e878509d6 0x2a2c430872d0ec6 0x166c1dd83bd075a)) (q (w 0x732157c2fd0b32 0x2e4c15781cd96be 0x19d43b18b8c855f 0xd7c445872d11da) (w 0x242c5a3835706c2 0x23cc42f83bb05c6 0x16642cd854d055e 0xb3401f89c2855f)))))))) (q (q (q (q (q (q (q (w 0xbf41dd890b15ae 0xa5415788af10a2 0xd12157c5990b36 0x1ddc33580cf03fe) (w 0x67448288ad0efe 0x2abc527872d0116 0x2c9c43e8995059a 0x214458f83bb1216)) (q (w 0xbec5b088b1115e 0x166c2a68295055e 0x5845b1408b8b32 0x19c4c88905056a) (w 0x2d2456b8aaf149e 0x205455b83bb1216 0x1664045882b103a 0x2e42045c2950b36))) (q (q (w 0x2a4c40a8851026a 0xcdc075808b13d2 0x2e240e6408b95ca 0x16642a68b1f1642) (w 0x2472075c8a3117e 0xabe5c48135896a 0x2582075c0eb103d 0xeb41de83bf163e)) (q (w 0x2d4c42f435f8e06 0x27a42c1835f11e6 0xd7e37f8703075a 0x1e160a08aa70b91) (w 0x1e143c3c361148d 0x19cc3ae8789163e 0x21f417e872d115a 0xa541af88b1115e)))) (q (q (q (w 0xeb41de83bf0dfe 0x4d4482435f8e06 0x1cb44568673132a 0x22c4457887d163e) (w 0x1bfc1af82fb16c2 0x1c0c1d683bd077e 0x27a436d881486bf 0x20a437f866d104a)) (q (w 0xd7c41688190e5a 0x22c0758703075a 0x2a9c2e5408b95ca 0x1e2439681411192) (w 0x2e243ae88811642 0x2e4c0e683bd075a 0x22944658b61163e 0x166c2cc8821119a))) (q (q (w 0x2b0446540eb8b2a 0xeb41de83bf1722 0xd8415941cd8e06 0xeb414a87851586) (w 0x1bfc339875d0f12 0xd7e38183bd077e 0x2c7c1af85731639 0x1cb445686731712)) (q (w 0x22bc452887d05fa 0xeb437f81cd1162 0x15bc2e141cd8e06 0x26545c4891d154e) (w 0x1cb458f88ad0ce6 0x22c445788a510fa 0x1bfc0e682fb16c2 0x1c0c1d683bd077e))))) (q (q (q (q (w 0x15b44c88ac0839b 0x734410881d0a0e 0x1c0c1df83bd075a 0x22e572808b01d6) (w 0x3ae3ae87d90b41 0xcf403081151651 0x73614a82b3067e 0x1be2045c08b116d)) (q (w 0x14b425c85a18726 0x2e3c1b082b300b2 0x21fc14a872d117a 0x166c1de875d0f12) (w 0x26dc19f43618b32 0xa5459383610fb3 0x2c7c2cc859b0a22 0x158c062881f05fa))) (q (q (w 0x2ac446085910aca 0xa543c3436195ca 0x22f4396887e8f0f 0xa5415787d892c3) (w 0x16442b280c50b32 0x207c17e8787163e 0x22c46083611562 0xabe0d18aae8117)) (q (w 0xd8643d872d1135 0x2e2448e84a70b41 0x26541d6859910fe 0x1f62523cb1f05fe) (w 0xa543ecc565018a 0x22c5238ab10b22 0x166c587408b903e 0x22c4604a478b32)))) (q (q (q (w 0x1e243c2408b917e 0xefc1af875d0f0e 0x19cc38183ad077a 0x14c041435f8dfe) (w 0xeb44b047858202 0x4d42e149618e06 0xef41df8aa71712 0x2b0e245863e9583)) (q (w 0xd7e17e8b1f06bd 0x2b02577c18503a1 0x2c7c37f87030ce6 0x26564b082fd132a) (w 0x12b62e484ad0b89 0x2b060a0875d0f11 0xd7c572808b12c1 0xd7e0458ae5132a))) (q (q (w 0x20524b0c1270ad1 0x27a4572835f12aa 0x22c37f8703075a 0x2d4c549435f9182) (w 0x1bfc1d6835f11e6 0x2b9419b808b0e06 0xbf44db8b2c8117 0x22e04588b686bf)) (q (w 0x22a4aac76b03fd 0x23c5a749958fda 0x22c4ca8b7b0a9a 0x265617e881e811f) (w 0x2dc4411408f811e 0x22fc0458363011e 0x23e11986408117 0x158a549c77300d9)))))) (q (q (q (q (q (w 0x1b54545496192c2 0x2c06543856895eb 0x2baa586c649110d 0x22f443f83ad06ae) (w 0x2304394872515d7 0x2c7640f808b15ca 0x1fb2593c6d510b9 0x195c45e4b2985f6)) (q (w 0x2c745728733168b 0xbd443f4b478116 0x2c745a38ab90492 0x2c7636d88a88493) (w 0x2862124c249103d 0x1c94441835705ea 0x1c9641183370e52 0x298250ccad50fd9))) (q (q (w 0x2864411416d82da 0x2b94045872511ae 0xd7c47b408b8492 0x926045882f11ea) (w 0x2cb21afc0590a59 0x4442e5472586ae 0x1d543ad4a198b86 0x20bc3948b5a94c3)) (q (w 0x22c57288f70492 0x2b961b18b708493 0x23d45bc82e316ad 0x22c417824915ca) (w 0x15943c2852c8493 0x2d3e25c843e968f 0x2d5e2928b538846 0x2d6e2f9819f0c15)))) (q (q (q (w 0xfda124c2491075 0xc061808b5f827e 0x2d86121824d03a5 0x2dae4ff8af70ead) (w 0x161c5b8c3670ddd 0x2dee33a870096f3 0x22225c6c72f1181 0x1c9647682fd0e4a)) (q (w 0x2ae443f835704e1 0xbd444542718e4a 0x9245c6827105fa 0x1c9601287d484e3) (w 0x7540e8823f04e9 0x22fc59788c09573 0x2c74428427184e2 0x2cbe1de8b7a963b))) (q (q (w 0x236a138c271103d 0x26ce37f89b30cda 0x1bc25bdc6770e01 0x92457588c10e6a) (w 0x54c2ef427184e2 0x9c6138881e95d7 0x2b8a5c6cae511d9 0x2e325c7c57b0afa)) (q (w 0x2c9a5c6c2710cae 0x2e3432b87ed05c6 0x195c4144b2784e2 0x58c10f81fe971b) (w 0x2e325c9c33d1723 0x149a138c271164e 0x1cac37a49299252 0x24a2593c3551182))))) (q (q (q (q (w 0xa1c361492980b2 0x9245938b2c972f 0x20a593c2fd04e2 0xe544454b2d80a2) (w 0xeb41388b2711e6 0x2e662838558964f 0x1bfa5cdc4fd0bc9 0x141c49d4b9d8b3a)) (q (w 0x2cac1ca8af4973f 0x25b257ac271164e 0x2d5457a4b278b3a 0x2cae54f893295eb) (w 0x2d5602d82990565 0x2e8626481191209 0xaca5d1c31d12ed 0x24745d04ba586c6))) (q (q (w 0x17b414b86ce974f 0x244e0bf89129753 0x5525d5c3dd0699 0x1f6c2b44bad8242) (w 0xac25d7c5290f0a 0x5a40fe4bb18d96 0x46c2ee41fd848a 0xd3c1198352848b)) (q (w 0xd4c11983a49767 0x13fc2f24bb5869e 0x2ee6210845e976f 0xb25ddc4ff090d) (w 0x12221cbc3970732 0x1fc1604bbd8c46 0x2f060908158977f 0x1bba5e1c4d70ad1)))) (q (q (q (w 0x10bc48a4bc58b02 0x17b43a14bc78866 0x1e340c44bc98bd6 0x17e428c478d962e) (w 0x145c15a4bcb8d9e 0x2f3e2fe851c979b 0x1c025e8c2110c81 0xac2527c3c1149e)) (q (w 0xb725e9c18706d2 0x1bfa5eac1b7079e 0xfca5ebc6730b32 0x26325ecc3f701ea) (w 0xefc5254bdb85fe 0x2cde1d58b369497 0x2f761e683810699 0x158a5d2c0671749))) (q (q (w 0x1ecc1bb4bdf8b5e 0x1cb44c043778e9a 0xde43a687b29303 0x1ece02080cc86f3) (w 0xf0c16681170e05 0x2f8633c8762859b 0x2f8e39986230dd1 0x3aa5f2c7471741)) (q (w 0x27a5f3c70312ae 0xdac599411d823a 0x2fa61b683f29667 0x2fae10883df06a5) (w 0x18225f6c26307d1 0x29840094bef8992 0x2fc6108835294c3 0x2fce1b5813d07e9))))))) (q (q (q (q (q (q (w 0xda4158822507e5 0x6061b48180844b 0x146a5fac4ed0d5d 0x1bba5fbc5070aee) (w 0x10bc28c4bf98aee 0x2ff61c382c497f7 0x13ba356c6ad07f1 0x1b3a5ffc5cb0982)) (q (w 0xfca600c29f0a16 0x5841584c03847e 0x92c6014c0582d6 0x301e14c86ce9807) (w 0x43e08781110e05 0x158c088c4df0c7d 0x127c344863e9813 0x303626e87169817))) (q (q (w 0x1802607c3b5123d 0x24d2215c42b0bd6 0x30460c289c30d96 0x103420486b90e71) (w 0x30562bb85189827 0x1bba60bc59f0e05 0x306e1b88c198afa 0x30761b481870571)) (q (w 0x1ba260fc69917a1 0x14ec5f14c218c4a 0x30960338c109847 0xad2613c31305b9) (w 0x2452614c17f052e 0x1bc2615c18302fa 0x2d443054c2d8e5e 0x8a448e4c2f8342)))) (q (q (q (w 0x30bc57f8905039e 0x2f92618c5e71856 0x10bc4894be58496 0x1c6c37849138866) (w 0x30d617389de9867 0x85261bc105081d 0x40c0714c398462 0x30f61828b7c9877)) (q (w 0x128a147c237051d 0x14dc05e44a38972 0x3106137891e987f 0x310e45c82af10d5) (w 0x311609e85830b89 0x311e14982e10595 0x3925e1cbc30ac9 0x2ec2624c0790102))) (q (q (w 0x1cdc2f24c4b8bf6 0x90c4824c4d89fe 0x313e3808957021e 0x247a628c5bf07e9) (w 0x170c2e284e501ea 0x14bc2ed4c5395ee 0x3c455f4c5589fe 0x2afe2af85570226)) (q (w 0x1b3a588c50d1621 0xc9400c4c578bf6 0xd9c3ab4c598646 0xb262dc6ef0cba) (w 0xafc1c2c383070a 0x317e109864498bb 0xd325a7c903169d 0xa2435f4c61870e))))) (q (q (q (q (w 0xcc3ca81aa98c7 0x121c5dc848898cb 0x180436582b498cf 0x31ae03f852898d3) (w 0x30c0608051013d 0x5ee14b817a98db 0xae2637c0e10ad1 0x1c942774c7186aa)) (q (w 0x31ce039854a8e4b 0xae263ac20102dd 0xd4252cc37514b2 0xd541f94c7781c2) (w 0xfca355c6ab0df2 0x19c4b84c798452 0x17224b8c2ff131a 0x12842b14c7b8d5a))) (q (q (w 0x31fe33589ee98fb 0x1c02640c0850589 0x32161d98c838cfe 0x1bba620c26b1881) (w 0x32261b88c878b16 0x2472645c00901c5 0xaca646c57d0af6 0xa4c1594c8f86be)) (q (w 0x324e07b83f49923 0x1d5a64ac59512f1 0xed43814c978cb6 0x2dd264dc59b1933) (w 0x89c1394b758b32 0x12d425785ca844f 0x327e2108442993b 0x2efa650c00b0105)))) (q (q (q (w 0xe4437c4ca3863a 0x1c041258a20994b 0xa546474ca78cfe 0x1c7638e896e9953) (w 0xfd41fc824104e5 0x14dc03f8a6284e7 0xea44d643f98642 0x32ae29b8528935b)) (q (w 0x1be2226c44d0c11 0x5cc0c94cad870e 0x32c63998ae8995f 0xb0a659c3b1188d) (w 0x32de03f8cb58642 0x20a65cc59912d9 0x4dc4cd4cbb8012 0x32f63cc89049337))) (q (q (w 0x15a4efc2e113bd 0x5cc61c4cbf80e6 0x5d612c81749873 0x230a0b6c22302d9) (w 0xc4c5ea42238da2 0x26be2f789ae84b3 0x2e920c0c2f50301 0x1bec0454ba5852a)) (q (w 0x9c615382708117 0x1a8257ac1cb15e9 0xb234fc69f0072 0xa9c04546a18202) (w 0x9c637d82708117 0xea57ac2a715e9 0x5c0fa4bd584c2 0x330e00b81f69983)))))) (q (q (q (q (q (w 0x110a662c3d50075 0x117c24284870976 0x332608483a4998f 0x1412665c39f0ac5) (w 0x245a666c4cf096e 0x2312667c50902fe 0x334652288a70aee 0x2dfe17583a916fd)) (q (w 0x20d441887f51066 0x335602a80e299a7 0x222266bc65710e5 0xbd440a4cd98cae) (w 0x1fc440a4cdb85c2 0x33760c288168fe3 0x20c24d2c2e11349 0x176a66fc8330536))) (q (q (w 0x262a670c4ff0a76 0x1bfc2ab824f098e 0x8e41a64ce38e06 0x339e26d896299cb) (w 0x332674c1b503e5 0x1744361404d809a 0x33b6117828a99d7 0xea677c6571085)) (q (w 0x2440074cf18296 0x2e062678b8099e7 0x6267ac32d14c5 0x2bec3624cf783ca) (w 0x33e61eb8cc495f7 0x15a67dc6270d8d 0x4543d94cfd80ee 0x151a3d9c55d0aae)))) (q (q (q (w 0x5a44aa4547802e 0x3c432587571806 0x2abc19f833d096a 0xd7414d894f0cbe) (w 0x2b6614d8ad892ab 0x330267fc1250ac9 0x19dc4204cc18c4e 0x340e06c83509a03)) (q (w 0x33fa682c3a71299 0x4140aa4cff825a 0x33560918cd49a0f 0xb4684c0d30ac9) (w 0x85a686c4991a17 0x3082687c00d093a 0x1bc2610c3290e66 0x96c10a4d118e52))) (q (q (w 0x1c4e389863e9a27 0x191431f825d0429 0x14b4297843e9a2b 0x6143004d178a52) (w 0x255617689549a33 0x346e47883b11111 0x34762d685af0075 0x185a0cbc239032d)) (q (w 0x347e30d868f08ae 0x34860c3822d0561 0x348e284850b1211 0x32aa692c22d06ed) (w 0x1a2c01d4d2780e6 0x34ae103834c9a53 0x262a63cc22d18f1 0x21fa696c70112ae))))) (q (q (q (q (w 0x34c640f8d2f8606 0x34ce15f89dd0589 0xe2c69ac3890059 0xdfc1be802c9a6f) (w 0x34ee35b85de9a73 0x2552107c20f0075 0x323462d49558752 0x255c2cf8763120a)) (q (w 0x3236597865f0e06 0x197c5c7876318b5 0x19cc5ce4b8f877e 0x2cbc6468b8f18b7) (w 0x2e3e0c682be965f 0x22e2646c6491175 0x245269ec8bd0cda 0xa84151836706ca))) (q (q (w 0x4ba150c3450682 0xd060a483e3012a 0xd962f28bad0bb5 0xf8e4048305110d) (w 0x245618282f31099 0x24543fd82ed0fed 0x2eb61c48a5a922b 0x8a462780f70269)) (q (w 0xdb45f483f5131e 0x2fa624c802c826b 0x313e2b2856301b2 0x24ca576c50715d9) (w 0x1ae411d4933871e 0x34fc148823a9a7f 0x1572148c039005a 0x1ec1604d418aee)))) (q (q (q (w 0x2f8633d8be09a87 0xb1a686c5a71a19 0x14cc2944d458326 0xa3611a828c9a8f) (w 0x250a6a4c4a11a29 0x1e3c3ad4d4b86aa 0x353e12a86c29a9b 0xd3a6a8c3930ded)) (q (w 0x4fc46c4d53878e 0x355e1b683f49aab 0x7b26acc4a10c7d 0x173c2924d5b84fa) (w 0x14b405685249abb 0xdb432b82729abf 0x1e941394d61827e 0x359606f803a9ac7))) (q (q (w 0x2b726b3c39f0905 0x4fc5304add818e 0x6441634a61827a 0x261e27f89869ad3) (w 0x350a674c18d19d1 0x109a6a1c02d1266 0x35ae21b8483096e 0x18fa6b6c5071169)) (q (w 0x280c2b44b4f969e 0x333c28c4d6f9786 0x333e49a8b490a42 0x35c6144861d03e9) (w 0x9f46b9c3cf0821 0x2e6e39b8b9a9aeb 0xede1db83b91209 0x66c0e08a2111c5))))))))) (q (q (q (q (q (q (q (q (w 0x48c02a809e8383 0xee61c28d0280ab 0xb4681c4990c7d 0x35e61c5802c9aef) (w 0x35ee42186491081 0x35f6477864911d1 0x62c11d81dd02ed 0x10f41a580d9005a)) (q (w 0x18b43158ccb1786 0x2f0a6bfc5ad0dae 0x1be26bfcd7f068e 0x1b446bf4d819a6e) (w 0x360e64688bc9aff 0x5da6c2c7031511 0x17a430046118c22 0xb1419080849b0f))) (q (q (w 0x281c3004d89857e 0xe0439f4d8b82f2 0x36126c6c6f90de2 0x2a226c2c591074e) (w 0x36146be4d8f9366 0x1be46bf8c5f0ac6 0x35f26bfcbc3068e 0x361637c8d7d9506)) (q (w 0x2f0c1a38d7f093e 0x36460e381769aff 0x195c4604d938daa 0x211a6cbc8bd1b2b) (w 0x2716470882d138a 0x2e3a6c7cd8f1179 0x363c4604d998646 0xa2c39d86c29b1f)))) (q (q (q (w 0x36761e386dc9b37 0x367e01c86f91b36 0x367a68ccd19105d 0xd1c2d185ad09be) (w 0x21226cfc5690ac6 0x189c6cf4d199a32 0x110401584bb0c36 0x35fc0068443073e)) (q (w 0x367c31184409b3f 0x31726cfcd7f001a 0x27746368785031e 0xb41e681590a52) (w 0x1c7c2ed43dd87ba 0x11ec31383dd13bb 0x1244267843f08ee 0xdc00685ad121e))) (q (q (w 0x23da1eecbc301b2 0x2d7c4044da19512 0x22e25afc88711a2 0x2d7e5af8da396f6) (w 0x36964738b7b11bd 0x1fc62e82df16bd 0x221c09a884096bf 0x2dec4704da78c9a)) (q (w 0x369e55e8da711d2 0x8d46d08b5f1b4a 0x367439d86c304ce 0xb437c83a70a52) (w 0x1cdc6c5829096bf 0x186c3138b5f0bb6 0x1364267843f08ee 0x10a42b18491093e))))) (q (q (q (q (w 0xf7406c834b001a 0x35fc6cf8bc3068e 0xf746828da08523 0xa4426b8c5f1afe) (w 0x367c5e183470df2 0x21040c288268523 0x281c1eec6010c9a 0x34163818da096bf)) (q (w 0x367e2b18d9d8b22 0x10fc25c8c5f121e 0x341d382910c46 0x2f0c1a386f91afe) (w 0x35fe07185688523 0x2400684430052 0x36a61488037073e 0x182a6d5c30d057d))) (q (q (w 0x1b640e345ef8bde 0xa544ba41c782ee 0x36b623b852892eb 0x10fc01480e31785) (w 0xdc148800d0012 0x36c612488769b5f 0x335a6d9c10101c5 0x21c26dacdb10492)) (q (w 0x36e643b8db78c9a 0x36cc2944dbb8116 0x11dc01b80091786 0xa461488da91b5e) (w 0x159a6bfc0091afd 0x35fc6d4c12d024a 0x23d66d288f49aff 0x35fa6d2c7370d85)))) (q (q (q (w 0x34221839f0052 0x98c12d86409aff 0x36f669e87009b5f 0x36fe3818d8711d5) (w 0x8342c8817702f2 0x23ac32488f09b83 0xf7c6e04dc38e06 0x158c096803b12c6)) (q (w 0xe9c214839f18be 0xea6bfcd7f0522 0x5da6e0c3df07c2 0x371e12f8dc5841a) (w 0x36fa6e4c7150ac5 0x35ba6dfc179074e 0x2421f802901c6 0x35ba6e5c035001a))) (q (q (w 0x372c23b85291b66 0x36bc01a8d7f0012 0x35fe1488cff0076 0x158c2c884291b7d) (w 0xec6e383df1406 0x35fe6bf829119fe 0x188c36184bb087d 0x371e0c7823a9b7f)) (q (w 0x33fc01d8daf1afd 0x108422042918522 0xac1d04d7f88d6 0x12ec2224dcb8052) (w 0x2acc4164dcd88ea 0x373e32b88ec9567 0x1b0c1d3870f1b39 0x374612a82631b9a)))))) (q (q (q (q (q (w 0x370a6e9c0531b65 0x1c542c88dd5874e 0x37461cf85631ba2 0x16da6ebc70f0de1) (w 0xe9c6e186c30e56 0x95413180391b9a 0x37442b18dd70b22 0x1b0a6e1c035073e)) (q (w 0x243c01d4dd18e5a 0xe9c6cf839f1baf 0x375a6cfc39f1b52 0x1bda6ebc39f1b52) (w 0x37543968dd107f6 0xec2b1859109be 0x370c6cf8dd707ce 0x37561cf8da91b9a))) (q (q (w 0x222a47cc8f911fd 0x23e647c885f05c2 0x346247fcdc31b3d 0x1be2475c8eb0bd2) (w 0xe7c47f8569068e 0x36b421f48ff9baa 0x374c2b184b90846 0x23fc68ccd6f024a)) (q (w 0x11d425d85009b3f 0x375619082c09b87 0x367a6ebc43f1b96 0x19dc4704d9f8e2a) (w 0x36e26edc8e91bb3 0x173c3614db98492 0x374c2944ddd8b9a 0xe42db4ddf9ade)))) (q (q (q (w 0xe9c6ce8d189bc3 0x20fa68ccd9f11fe 0x33744194d019a02 0x173c6f083e699bb) (w 0x11dc5a985630e1e 0x1bc46e983ff0a52 0x33fc68c86f91ade 0x108c00743ff91fe)) (q (w 0x1cec361862a91ff 0xe9c6e48d9c9a33 0x23fc2b183470df2 0xffc1488d6f01c2) (w 0x273614a89cc87ff 0x21d44228295067d 0x367e49982c49b3b 0x37264298c43103d))) (q (q (w 0x2cae1868b2b057d 0x378601d84d718dd 0x23fe49188ff0ac5 0xea6f1c2630c7d) (w 0xe7c6d48de31812 0x37966e788f29bc7 0x21e442482950565 0x37a66d783fe9bcf)) (q (w 0x15945a98dd31b59 0x10e40074deb8ac6 0x374c6d68b4e9bdb 0x37ac01d8bc309be) (w 0x37a41ff8de319fe 0x37be538803a9bc7 0x37c61318903001d 0x37c431f84df0075))))) (q (q (q (q (w 0xe7c6d48c6f0ac6 0x36a66f183ff0522 0x31f46f8c923001d 0x37ce6f183ff0522) (w 0x2d4c2b4834b0c89 0x37841ff82911bda 0x33fc6f18df31bd2 0x1ccc5cb42919b52)) (q (w 0x33fe49982c087ff 0x20b26a7c2631a9d 0x21dc43088e1055e 0x2af453e888a9b53) (w 0x378e02b800e94fb 0xd7441a4de9824a 0x4a46f44ded86c6 0x37ce124886a9bd3))) (q (q (w 0x3a6fac3110585 0xc3c1614df782ee 0xafc18880849bf3 0x253c43f4dfb858a) (w 0x82c34386409bfb 0x16b434d8a649bff 0x3806313843e94cb 0x380e478865711ed)) (q (w 0x381612d82550475 0x1382703c623087d 0xc7c1604e098b46 0x237433b88e49c17) (w 0x19b433588da9c1b 0x334c41e466b9c1a 0x1934552885a99a7 0x334c505886b1bda)))) (q (q (q (w 0x1b0a552c0bb1182 0x1a5413f8cd38e12 0x243c5ef85630076 0x2d4c21f862f0976) (w 0x2f144684e0d8dae 0x19345098bc59156 0x37ac01b8a029c1f 0xea46d44e118ac6)) (q (w 0x20b4430888d05e2 0x332a6d4c87711e6 0x383c6d44e139c22 0x1b5c70985af1bbe) (w 0x27762d289dc9b53 0x1a546efc2810d85 0x36a43908e131a3a 0x11d44ee86d90c4e))) (q (q (w 0x36a64d88e0d08ee 0x221a707c185108d 0x223270ac871075a 0x158a70bc877075a) (w 0x19dc4854e1996a6 0x21dc47088e910c2 0x11dc23a85da9c37 0x1fa408e80be9c3b)) (q (w 0xeec6db411d8186 0xeec4304db79536 0x34146db8e1f90ee 0x22ea711cda11c43) (w 0x1bfc6ed8e258c9a 0x386c6db87029c4f 0x19dc32688e09b6f 0x1bfc714ce151c37))))))) (q (q (q (q (q (q (w 0x3682716c7031c57 0x1b6c3174db79b6e 0x18747134e2f9c46 0x389e2c88da11c5e) (w 0xb74717c30d1b71 0xe426f81c31b36 0x335409380090b6e 0x15a4014802b150e)) (q (w 0x38a20e1c443073e 0x341437f8d01061a 0x2045438d6e9c53 0x29fc16e81710586) (w 0x29fe6dc87e9001e 0x36e26ddcdbb1c51 0x36846dd8a7f18d6 0x189c6db85910386))) (q (q (w 0x389c23b84750c36 0x384c2c88da90522 0x199c37f88c28387 0x9fc0db821904ca) (w 0x15a4543803b0012 0x169c2c886db0c5e 0x369253fc5a31406 0x388a348c6910502)) (q (w 0xa40158a7f0b22 0x384c0e18291087e 0x376437f4a7f9b52 0x36ee7158d049b73) (w 0x36ec39b828112f9 0x168c6d085910076 0x29fc23a861b0b4e 0x70e6d48e130386)))) (q (q (q (w 0xc3c6fc81db05b9 0x2a8a4bec6db0c5e 0x21e4431888f0536 0x285c029897d150a) (w 0x3145438cd506aa 0x15a401486f9072a 0x36a41488b53087e 0x29fe0e18e130b22)) (q (w 0x22140c18c4515c5 0x22a4412886f119e 0xe5470a86771b0e 0x16dc25f87030dfe) (w 0xe7c2538569024e 0x2a8e2c884290886 0x14a46ddc1271ba5 0x2a8c4614dd99ade))) (q (q (w 0x186c6d486271bb2 0x70c7098a7f08ee 0x337a0e1c1c31346 0x2ce40074a0b9416) (w 0x1594350805314ff 0x1b0c1288cec9547 0xe7c2948aa30e12 0x1a1c31f86410932)) (q (w 0x189c23a84770386 0x24fc4374cdf9c1a 0xa0401d4da999ba 0x1c5c36185af1c27) (w 0x383423a8cdf0e42 0x70c34382911222 0x38360048d1499bf 0x158c713c569150e))))) (q (q (q (q (w 0x110c1cf80290056 0x38ae342863e9c53 0x15a2718cb530c5e 0xb2719c5631b76) (w 0x20403c8a7f94fe 0x38de03b800e9c6b 0x81401d4e39805a 0x34a4320820f1c72)) (q (w 0x14a4719849f087a 0x70c71884771c52 0x36a61248da89a53 0x2a8c71ac5a71c6a) (w 0x27bc0e04e3b8852 0x704510886e8383 0x63c0bb819b10fe 0x14c0078df30383))) (q (q (w 0x10f42b28e1d0d42 0x2040e0802c9c3b 0x92437f88788383 0x1e40e0800e9c7b) (w 0x38742c885a71c7a 0x38ec333863d0d62 0x10f42948e331a52 0x38c430d84771c52)) (q (w 0x186c36e8cdf0386 0x70666f81c31c62 0x387606980dd14fd 0xac25c8e271c31) (w 0x38ee70086270052 0x15a0e0c1c30382 0x83c3204e3d8256 0x39061dd89209c7f)))) (q (q (q (w 0x34a2721c3630685 0x14a2694c1c31c76 0x10a470e85651c6a 0x1264700839f19be) (w 0x25845a9861b08ee 0x3a71ac1c31a52 0x1e4499802d1b8e 0x52c6264dc78102)) (q (w 0x36a46e385289c77 0x38d435a863d1c76 0x2d4c70084770c36 0x34a44b08499073e) (w 0x70466f81c30852 0x21941d8884a8383 0x169c2d1803a8387 0x164436d8e228d6b))) (q (q (w 0x34a626c8a0299bf 0x360a6e3cdd91c21 0x33644464dd98382 0x38d632b885c9c23) (w 0x345271dc191057d 0xac3228961041e 0x39165348443073e 0x1e4040860f14fd)) (q (w 0x10f436b8db50a52 0x18c431684771c8a 0xea723cdd90382 0x18fc2b48699024e) (w 0x18845348b531c32 0x288432b88dc9c93 0x392c51088e09c97 0x3c0c581770336)))))) (q (q (q (q (q (w 0x1a8402986670c7a 0x332c21e85291546 0x39240e0862b08ee 0x37642b285631c8e) (w 0x393610286409c97 0x27844214e4f8d3a 0x3946460865710e6 0x2a8c729c0350d45)) (q (w 0x158c24f85291bd6 0x2fc19381589cab 0x62c0bb4c3f987e 0xa40158e269caf) (w 0x3a713c443073e 0x396e34e8e599c7e 0x397e03b8e5d8076 0xb4730ce4f0075))) (q (q (w 0x389c21e85291cbe 0x11d45328e4b0b5e 0x3924315847708d6 0x11ae0e08dd91c8e) (w 0x299633386ff1c05 0x389e43789e910b1 0x11ac5408a6d0b6d 0x37647238e491c96)) (q (w 0x2c1466b4e5f8382 0x309c731ce031c22 0x19040ba88c10dba 0x1902613c5911672) (w 0x398a732c035042a 0x1904119822f081e 0x399446087390b22 0x4ac09086a3184e)))) (q (q (q (w 0x11ac72f8037006a 0xa447238e491c96 0x37aa235cdd90382 0x11d41cf85dd0236) (w 0x38642b1856508ee 0xbfc3fb4c278b4a 0x37ac1cf4e4785ce 0x38e42944e4b8ac6)) (q (w 0x1a6471f8641040a 0x11dc21e8e5f8076 0x7047228e490c62 0x37642358e4b0b46) (w 0x18fc12e86449c93 0x19041028e389cc7 0x299473184991c7e 0x398c1cf803b0a52))) (q (q (w 0x392431584770076 0x309c72585910b46 0x29960e08dd908d6 0x159423b84750489) (w 0x11ac53285a71c32 0x29962c088ce88d7 0x392642d864910b9 0x1f7a725c7090de1)) (q (w 0x1b5c2db4e65866a 0x37645348e451bd6 0x31ee09f8c7a9c8b 0x1cfa028c051001d) (w 0x1bc46f585a10e12 0x39143158e29087a 0x38a66ec846b0382 0x286e4358a1b1185))))) (q (q (q (q (w 0xac2b48e0d01c5 0x3764221839f0052 0x12642d18e5e9c1b 0x1bc42e785291c66) (w 0x38346ec8e291bd6 0x1bfc6f34e4588d6 0x199c5ea81ed05be 0x8cc722862d0c82)) (q (w 0xe5c23d82370472 0x42424c8b53005a 0x168c29480591c66 0x37ac1aa85cf0b22) (w 0x309c70686f90de2 0x11ac0e08dd91c52 0x16bc3838aa2984f 0x1bc401b8a030932))) (q (q (w 0xe7c5a984770a52 0x2a8e2358c2712c2 0x1cfc2d382450ac9 0x11dc23a86f11546) (w 0x12645a986f90726 0x309c01b89611406 0x14620e0c46b0382 0x2172122c51d01f6)) (q (w 0x622235c8890752 0xc9c5144aa39a9a 0x158a613c40b081e 0x160445149e593ca) (w 0x1d46cf4d4d916e 0x30de0848c369bb3 0x214c43f83a91b91 0xcc405d4de790d6)))) (q (q (q (w 0x1d9608187648663 0x21926f5c6870e2d 0x393c0164e0d86da 0x391601d80d71c53) (w 0x12e450186871c39 0x16bc01b8bdf0aca 0x21ac6a689e097bf 0xcfc12381fe9cbf)) (q (w 0x8a435741ff8686 0xea414d833a9ccf 0xcee436888310ae 0xfc22584491211) (w 0x15a42d68a029cd3 0x2f546fb4e6b8aca 0x168c2b14df78c82 0x2a042b14e6d893e))) (q (q (w 0xe8e11b83a29cdf 0x21aa187c30f057d 0x127c0884e71875a 0x83e1078df68223) (w 0x37de14d82f11c81 0x9e610282790475 0x351a604c49f1811 0x79c2074e4180fa)) (q (w 0x27a44184e739826 0x1ac435985e09ceb 0x169c2b28e1d0236 0x21fc4f7886a9cef) (w 0x17462e8840e9cf3 0x39ee09581230acd 0x39f643783ad1109 0x21dc436858110d1)))))))) (q (q (q (q (q (q (q (w 0x2d665ac88789cff 0x3a06499831b057d 0x1c0c70a86771cf9 0x2f165e288e89d07) (w 0x1bfc45d86771171 0x3a1e2998c6a9d0b 0x3a2643383ad10f5 0x20d2745c6bb0821)) (q (w 0x38344194e8d93de 0x19b44f74e0d9bda 0xafc19280849d1f 0x29944704e91858a) (w 0x35366a688c094cb 0x278a749c6d10381 0x374a4f1ce631812 0x35bc5018e95806e))) (q (q (w 0x27544184e979c66 0x2c6c4184e999026 0x3a6e1388843107e 0x23844778b1b10c1) (w 0x278c6be4b1b90ee 0x187c3118e93073e 0x335a74ec1c10882 0x1b547018b1b1d36)) (q (w 0x380e37083649637 0x14a40408c6b08ea 0x3a6e0e08e9d0a62 0x1cd42058235057d) (w 0xb474d831f1266 0x14c429482910102 0x2c6c74e843d0382 0x8d60e08e930c52)))) (q (q (q (w 0x8d458dcb531c65 0x70474e85310a52 0x8d43118b1a846b 0x70474e85310a52) (w 0x8d430f8b1a846b 0x70474e85310a52 0x3c5408b38846b 0x1e411a8e931caa)) (q (w 0x11dc2948081005a 0x14a474b8e9d087a 0x8d46da84771d3a 0x8d60e086291d26) (w 0x1b9430fce330a51 0x3a7411a8a8196a6 0xe42da42358382 0x8d43118a808b6b))) (q (q (w 0x26211ac1c11d3a 0x1b4c11a40999cf6 0x1b8437842358382 0x7060e082351503) (w 0x8d631f8e630d45 0x320258dc6871aed 0xea5d1c37b1746 0x16942b14c819b8a)) (q (w 0x32040d8803a9b6b 0x37c2d385669b8b 0x1a7c7048dc48acf 0x36d40078c5f031a) (w 0x35fc6e68c6f0c5a 0x35fe0e0839f0ace 0x214a6e2cc5f001d 0x22e440f88bb15e6))))) (q (q (q (q (w 0x3956653891e9c13 0xec64081bd1c11 0x36842b185a3001e 0x37144ee856718de) (w 0x35fc22086271b9a 0x7041cf8cad18de 0x31bc2148dc51b16 0x35f22b3c1c1073e)) (q (w 0x31bc4eec00f18be 0x35fe0e08cad073e 0x1a54640825319a5 0x158c30081790076) (w 0x281c6e6890f17be 0x31bc6bf800f18be 0x334e0e0839f0852 0xdc01a86a51b35))) (q (q (w 0xec0de8c809d27 0x2a5412986c29d2f 0x332a74dc03b1902 0x3a6c01c8d9b09be) (w 0x32b462f8e930e76 0xac0148d8b1746 0x31bc221800f18be 0x35fc3138cd30852)) (q (w 0x3734220839f0ace 0x183c31f45678382 0x332e30782649747 0x334e01d81bf041a) (w 0x32b42b3861b13b9 0x11040e0839f18de 0x35fe2c088aa8acf 0x11042b3862313b9)))) (q (q (q (w 0x7041cf8c6f195a 0x168c2e78e9a8acf 0x159c23b844093bb 0xd34103800e8acf) (w 0x10f4749c385005a 0x20474fc62b1d3b 0x20474e4ea180f2 0x3a962948ea380f2)) (q (w 0x9fc1a682bb03d9 0x63401d820d0362 0x25842d1800f1d4f 0x2d4c317801b1c32) (w 0x1e46358ea11d4a 0x6d46404ea18a52 0x168c754c00f031a 0x2d4c3188e1912c2))) (q (q (w 0x3a8429480791d4a 0x3a9614881c10ace 0xec35c828106c9 0x12ec00785a319a6) (w 0x2d4c21f8e1912c2 0xa447508ea50c36 0x1e40408c6b0382 0x221a669c5670a52)) (q (w 0xb743268a9b12f2 0xdec15d8d1903ba 0x34620eec8c10c5e 0x7743b682bf03ce) (w 0x243c26f8da10132 0x3a7c0c68ea718be 0x6c31789610976 0x16442b48a29087a)))))) (q (q (q (q (q (w 0x334c74984b90ac6 0x31ac294808100f2 0x7042b38291195a 0x159c2948079001e) (w 0xec45868d1a83bb 0xd247248e731a0a 0x1b5c0bb8da10e72 0x1b6c0c681b518be)) (q (w 0x2d4c2b4800f0c62 0x3a7470c8a970b22 0x70465681dd00f2 0x2046698c6b0522) (w 0x23020f3c5670a52 0x187471882bb9c4a 0x1e40ee8e9d03ce 0x159c14885290102))) (q (q (w 0x1b720eec1c1195a 0x31bc04c897d1b6a 0x11dc2918e8716a6 0xa442b381c103ba) (w 0x2c36754863083cf 0x2a6c1d8864d110d 0x334c6c388e899a7 0x277434881791a0a)) (q (w 0x16942d185910076 0xb141bd83348d23 0x368434881930fbe 0x1694586861d1c62) (w 0x2642d1897d03ce 0x32b414884291d0e 0xac5a9896118de 0x148c70c843f0976)))) (q (q (q (w 0x159c0ee84770382 0x18bc65a854a8133 0x79e6e28a0713ce 0x18c2348c37b1945) (w 0x63465a497d9b36 0x16dc01c869112fa 0x32b436b854b0c1e 0x2640f3800f12c2)) (q (w 0x3864637802b0976 0x11dc2918b53087e 0x7042b3842903ba 0xd341bd8e028133) (w 0x168c007803b041a 0x10fc70c89610976 0x3a1c0e08e9d16a6 0x14a403c80810522))) (q (q (w 0x7762b380990a62 0x1b9c6df8a2b0515 0xe426f86250dc2 0x10fc01589610b6e) (w 0x317c6c78081152e 0x38642c88b530da2 0x31ac14885291d46 0x7042b38cad03ba)) (q (w 0x14a403c800f0132 0x1b9404c86d30ace 0x84c1a940998132 0x22141d8885883bb) (w 0x159e39b8a6e83cf 0x9924becd1b10b9 0x383c41649dd83c6 0x28ae0ed826493cf))))) (q (q (q (q (w 0x6fe64081bf0075 0x168c537cd8d1af9 0x66436b800f037e 0x188463789610ac6) (w 0x110c220839f0056 0x35f2221c1c10132 0x2c36103834d0712 0x364318843d005a)) (q (w 0x78c6654c819ade 0x168c01d81bf041a 0x188470c8a6f036a 0x38436b800f1902) (w 0xa442218d6f01be 0x61461a44438382 0x239c420882710b6 0x361c32689e694df))) (q (q (w 0xdd41b9891e9903 0x23a453783c30782 0x1b6c640884110b6 0x129c2148da11a0a) (w 0x6640df84bf0b22 0x1b5c007843f0056 0x258404c861d18de 0x110c30d8e1916a6)) (q (w 0xd2430841bf8382 0x66400781bf0df2 0x10fc6b78c6f0056 0x110c30d861d16a6) (w 0x3a0dfc1c10132 0x4241a7437398de 0x1584105802d0a52 0xdcc32084b9073e)))) (q (q (q (w 0x18c423b8df10c1e 0x110e0df81c10522 0x110c3108b531745 0xe2437c4443837e) (w 0x186c30e8e308c23 0xec06f83529747 0x307c5d184430426 0x70414881bf14d2)) (q (w 0x12e406c802c837f 0x71a221c5630aca 0x110c50182070072 0x370c74d4ba38ac6) (w 0x2e8c2d685a50e12 0xdca5d1c1c117be 0x70447f8bdf964a 0x2c36586844298df))) (q (q (w 0x25c4640c6491011 0x2f445f88bd146a 0x1b6451ac0551af6 0xb40ac843d010e) (w 0xd546be838917ba 0x169401d820d069a 0x11dc23d8b0d0b5a 0x26414884290c56)) (q (w 0x37c6378009037e 0x11ee0e08e6b01b2 0x110c1038ce51745 0x377a5d1c1c10522) (w 0x29ba5eec6950e42 0x9940de89c50c9a 0xd545ee83a504f6 0x347434a820d069a))))))) (q (q (q (q (q (q (w 0x26c473580d90852 0xa4431784751746 0x70463781bf0132 0x9fc13241bd88f6) (w 0xec34a820d0362 0x6f43138b53121e 0xa4473580df08f6 0x3a5a0decc6f0382)) (q (w 0xec36e81b113ba 0x18b41a48d8d0b46 0x25842b48d7d0d3e 0x31bc0de8b0d164a) (w 0x1be414881c1037e 0x2d7c47044759afa 0xf744f3860088f7 0xd341c483dd940e))) (q (q (w 0x38642218627040e 0x31bc04c82910852 0x1a7e23a81bf0382 0x6144128677104d) (w 0x281c37f8d010c02 0x2642c8842911d6 0x277634f81bf037a 0x9ca586c1b104c9)) (q (w 0x1d8c48f879f027a 0x233c44282f9076a 0x19941da8cbc9747 0x93c5d18677110e) (w 0x8ac37f8cbd9a02 0x332e50387030c02 0xed41d88c651355 0x222c46f88f50766)))) (q (q (q (w 0x12fc4618ccb11ce 0x1ac435c8b0d0076 0x1bc41aa83491346 0x380425386f9072a) (w 0xaec37589dd0396 0x1644592856912c2 0x26414884290d3e 0x6f4637815f0382)) (q (w 0x6f623a86a7037e 0x3c5488a950075 0xa441a689230472 0x159406f8563093e) (w 0x6f40e08c4f0416 0x11d61a48644837f 0x38f46f0469f8ad2 0x8440168109001e))) (q (q (w 0x15840ee83530416 0x15841a748f58d3e 0x704148837386e6 0x7041488a2d037e) (w 0x12e447a49dd837a 0xa440df89dd0d3e 0xdca0dec1bd0382 0x6fe14881c1145a)) (q (w 0xa440df8a5b189d 0x4245da41bf8382 0x2d4c69c84770a52 0x26425c8561073e) (w 0x70434f82910382 0xdce0de8a81037e 0x8e424f820f001d 0x158c2b28c4f01be))))) (q (q (q (q (w 0x7040df83731246 0x61449b885a837f 0x209a107c6ff0cee 0x20ec6d0820f13d6) (w 0x1b94294805908f6 0x189430c84410daa 0x365c2c884290c46 0x34ac221420f8da2)) (q (w 0xa4437c820f11fe 0x6fc0de81c10132 0xdce3998e9a841f 0x6641b980391b25) (w 0x381c01584bb074a 0x3644b086250c32 0x2f7c59285690692 0x70404c81bd041e))) (q (q (w 0x1b4c2c88d8f037e 0x6f436881bd037e 0x364a04cc1bd1502 0x8e401c8e190c52) (w 0x110c50183490da6 0x2642b1856511fe 0x6f40e081bf041e 0x3024731803a8133)) (q (w 0x25e442d41bd92c2 0x70633b81bf910e 0x83e26884df0d85 0x20621b9c03b0516) (w 0x23f4220c2ed05e2 0x11de0c2882a8887 0x11ee1018a2b0475 0x21fa268c1b704c9)))) (q (q (q (w 0x6f415d469f92f2 0xb247ac0990846 0x36447a88fd8c22 0x23fe04c84230ad2) (w 0x230a49bc6f911e9 0x12fc2d188bf1996 0x268c2db49dd8b22 0x24dc1aa838113ba)) (q (w 0x129c21b862f0396 0x6f44b0842911fe 0x108c47a8cad0dd6 0x34d249bc6a70132) (w 0x20724eec6f90876 0x1fca5dac839030a 0x20c25efc18512e2 0x2ed45ef88350762))) (q (q (w 0x20325efc7031b0e 0x22bc4158845184a 0x2f453e8bdf113a 0x150c36d805514de) (w 0x7400580870b22 0xe045e0835511d6 0x187437c89a301b2 0x32b40de8429126e)) (q (w 0x15a406c88f513ba 0x26447f84370846 0x9940f48a348703 0x1b6c2e785d30c1e) (w 0x18c40dc8cad0de2 0x25842d1803b0c56 0x2774656800b010e 0x1be41a483550852)))))) (q (q (q (q (q (w 0x15a406c84370702 0x26421181bd11fe 0xe046c688f50522 0x1c3423d41e991ea) (w 0xb41c482770dee 0x26c4315862d086e 0x7a42d6803b0dae 0x36447a89610522)) (q (w 0x7a604c84230ad2 0x388a1c0ce830dfd 0x18bc14484090626 0x168c709840e88f7) (w 0x38bc71045438e6e 0x304c23d861d1b42 0x36a41868db688f7 0x304c23d861b0c4e))) (q (q (w 0x368223dc5910a86 0x11ec66f85911c5a 0x2c61d8a8701fe 0x108c4b081bd0ad2) (w 0x10a4148809903d2 0x26421181bd1afa 0x150e36b862e88f7 0x6dc16380551549)) (q (w 0x9940ed81df03c2 0x1a54062854304fe 0x19345098bc483b7 0x2f740ed84391182) (w 0x3fc61d8e330522 0x15a454380270432 0x340de81e90016 0x26421189610076)))) (q (q (q (w 0x11ec2d285ad1b86 0x26421181bd1afa 0x258461d86f883b7 0x2c0f481db0ad2) (w 0x17720edc0990846 0x76c2b141e19a76 0x1bfa0edc0990846 0x38246d041c18382)) (q (w 0x398c30c86250daa 0xec0ed84230da2 0x1bc404c85a70b46 0x102a0f4c1db0e62) (w 0x1ccc69c82870dce 0x386c0df4219805a 0x368430c85910dfe 0x1b440de82910432))) (q (q (w 0x36421d81db0daa 0x86604c84230ad2 0x64c2148a7b07b9 0x189400684450056) (w 0x26421181bd0432 0xa460ed86190c46 0x16dc01c86e106e5 0x1b440f482910c4a)) (q (w 0xac04c842312c2 0x76c3118219088a 0x2c020f4c1db1342 0x371a10cc4450052) (w 0x26421181bd03d2 0x2c10c81db0dca 0x108c0f481db0c46 0x1b4c6c741e98132))))) (q (q (q (q (w 0x76c36881e90b22 0x7a604c8423037a 0x214210ccd7f11a1 0x158a148c8570b02) (w 0x108c0ed8a8103d2 0x193442040998132 0x7a64c7887e83b7 0xcc2163cdfd10d5)) (q (w 0x2a2c5ac4331803a 0x1b9437085de86e7 0xec06f856a87bb 0x11ee11c83a4888b) (w 0x3a2a1cb970059 0x1fc2a5449b8936 0x22ea307c5250a5a 0x18c637f86198cee))) (q (q (w 0x2f42373cdaf1479 0xc746a1470d8d16 0x178423e85de913b 0x36424a802c91d7) (w 0x1a8a47ac5650ac6 0x5dc24f864104c2 0x22ea47fcc5f0426 0x1b0a49bc8b916f6)) (q (w 0x126c4874a138d26 0x243e6f089228937 0x227c44885811129 0x29f63358700946b) (w 0x1bfc4be866d03cd 0x34e46a9497d8e06 0xd8c14a833c9503 0x1c040fc89fa950f)))) (q (q (q (w 0x35c2b24aa5867a 0x2f06040852c9603 0x2f1641c82e710a1 0x3a5efc3631549) (w 0x14dc4804c098126 0x30ee2d385649203 0x21f2637ce8d1065 0x334e4348ccb93de)) (q (w 0x1fca66fc0790a59 0xb2672c303060a 0x145c15c4d0589fa 0x7f4246892a9a33) (w 0x193c3bb8797082e 0x132468dcba10c02 0x279c19b83b30ca2 0x36e46ed89ab135e))) (q (q (w 0x23844748e17111a 0x281c2a68da71c4a 0x34d61e3834c9a57 0x3aa587c67d161d) (w 0x2bd43da4d3b96ce 0x350e5bd84c90232 0x2e8420b87bb0869 0x105e37f86090e02)) (q (w 0x6840d18d43135d 0x376c42386ff1442 0x389447088e9105a 0x346a3ddcd2b07da) (w 0x92c2648af5030a 0x30a40d54af58ca2 0x193c3ab879500d2 0x20743b180330762)))))))))) (q (q (w 0x13243288af51032 0x7f257ac24b0232 0x123431d81fd8ca2 0x1b3c152c2a50006) (w 0x193c3bb879716c6 0x2e845798b5b075a 0x2bd440988351072 0x132455e8a070a9a)) (w 0x92c33b86ff135e 0x246c9ab16f6 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220456510832658),(18,224855228514332),(25,222656339492894),(38,10404224894390134603803),(40,106663500767381),(42,12215083159),(49,4611938249146934468633),(69,1008898684031033397),(71,130857655836845),(76,15638159557),(117,3542202753600092225566),(135,8523096095),(136,129207583334607),(142,4381527892462799515929387417632904),(154,4686035980413936533557),(157,4611978784842518552624),(182,163833876693035),(186,102266125508775),(189,252230718942634004),(192,292763116193030185),(203,103915929772194),(222,15772377290),(223,8633941017688607113310),(224,8633941017688607088734),(225,7084387493899240202298),(227,77077507286426321207722147),(230,151101157320973961365399060209357266788380),(237,128654941069364),(238,1058450378587398298),(240,8892380105951139266720),(243,8486367065098930667583),(244,105561505628213),(254,1342131516721160231),(255,737844302162181460226912567322),(263,1153054010724966576),(268,8634085149369223168093),(273,2039934),(274,2398355983549021437997),(275,11216124833512066236456),(282,9372026982563074130122),(290,46734747664413),(292,1144037462735388731),(300,869295345141883030),(312,1080956278068961333),(313,752701396206807393104721936416),(316,8670839012737410244772),(326,1080961229026295973),(327,1080969476370210990),(328,8265096208206829166646),(336,37781736065328029788094490),(338,2409329952779515396627505167806069781950325176306994831394),(343,3800308534800416170025),(349,2064618),(355,105565599539292),(358,571987942693027871),(359,2066283061725517602838),(384,3578961118363514118169),(391,846777347407683748),(408,41210124826677110246065858751696650388),(413,554655172902200368687913189402),(416,77077323035165512447508633),(431,14295793685),(432,9482765974551113826368),(434,77379554463061318086918296),(441,9371810782839703068731),(443,22971952030670855738851356),(444,37479504601416623416770588),(448,8634112159975964926046),(450,112162871140533),(457,139101912703165),(458,16980517057),(459,139101912670389),(462,1135012671898730676),(463,14228742341),(465,9298010295745849467036),(475,1765453939111059511),(476,8080592741425252483229),(494,1121524415421202592),(497,8633941001195530043449),(508,7859218298442515480729),(511,9187564047073396924589),(523,2576138397605860722761082014834734),(533,4899495972),(534,240186060172929849473479458841),(544,864783495552507959),(545,864791195288543289),(546,8191340770308690239662),(550,495452590436900931),(565,8855301946572114747451),(570,1058456975791579291),(571,1116985074618114085),(573,9298023808193998921884),(582,23204104103575216809002913092955168467288368963687),(589,1148538315395580050),(593,981897982089142466),(598,53332622811168),(616,71938096854073946102120617),(650,3136320322089578283044),(673,77380144857950869400330396),(675,74961665934849711573115017),(680,38386826277023841251713074),(691,614091105568215146606508966081),(710,29017651170518961221894172),(720,16980213953),(728,139653010940122),(730,139653010940079),(744,633893310419657238951633584304),(759,60480321019942),(762,58829979541554),(775,9150593983987880329397),(776,16980074669),(780,128651384184935),(783,986407079945781434),(792,128651384119390),(796,90069069184355891866329122),(821,1080992568865448047),(840,959372836052836505),(847,105561639862327),(848,112161730027669),(853,9334561469082183909432),(854,4169328987966330568736),(858,123710025195694),(883,129205234262191),(889,140204713058492),(902,132506923262127),(905,140203504779455),(910,140204712665269),(914,33852911673072115048087580),(929,213859441066002),(930,1751936542488027170),(931,216058464321554),(932,26374594578),(933,218257487577106),(934,220457182003228),(935,224855362748446),(938,3252489),(939,213310356422684),(940,314474553006008669839607316510),(941,217708402933788),(942,220457316237342),(943,222656205258780),(944,117570176023058208151322642),(945,213860246470686),(946,9445602264933326889115),(947,217708537167902),(948,3186967),(949,3186987),(950,72844901930781155104465056),(952,3219733),(953,3252501),(955,3219755),(956,3252503),(957,71032657030107717078442184),(958,3186971),(959,3219739),(962,98966449619093),(963,418867204697006109),(965,3318049),(966,25692736060538478311809058),(967,3252517),(969,3252519),(971,3219787),(972,3219821),(979,463906499706937385),(980,3578961117264002490393),(985,698225990808482368784529850389),(986,23576414949485369715179550),(988,1058466322244468931),(989,42208100647480189318127442220020654201),(990,3252549),(991,3187015),(993,3252551),(995,3187019),(996,292766965087772713),(1003,191869879681052),(1004,9335052420814993842226),(1005,8670956121723435049160),(1007,828761848514101396),(1011,3187055),(1012,959367887847751827),(1014,562982392772861993),(1015,130857655738541),(1016,55012766377005623722573878),(1102,918840439003775129),(1141,9445782428162425692320),(1146,999919526887252140),(1148,9150449851756030926901),(1149,864791196093849657),(1150,139101912653980),(1151,628946084177155720366095892643),(1152,959377234703327385),(1153,130857655902403),(1154,215509513912350),(1155,2877989338365145890834),(1156,31132717844420014532444178),(1157,69826370822199),(1158,869299194237984922),(1159,986391134409572499),(1160,140203504918735),(1161,3136257270044453732370),(1162,864791194214801465),(1163,210472778704296257388619669522),(1164,129207314702506),(1165,167680623869980),(1166,216059135492124),(1167,2878034374362090684444),(1168,3800308533151081578537),(1169,122060489056403),(1170,986391685037809818),(1171,81919790981202),(1172,972894624077348885),(1173,60480320782378),(1174,986401031960510622),(1175,1076469725167837367),(1176,132507192058014),(1177,112163139592373),(1178,53881774612516),(1179,128658296528958),(1180,562982392772861988),(1181,58830784970802),(1182,17114833089),(1183,6912770084),(1184,495452590436900937),(1185,68725987041340),(1186,69826572509246),(1187,77380144655277889508679840),(1188,69825498669118),(1189,1148524020402397338),(1190,14966317118),(1191,68725651284027),(1192,9445881516150522241200),(1193,77380144655278989221634208),(1194,4612231016109069262903),(1195,8523472958),(1196,9371950397727291392174),(1197,118761551667401),(1198,14966317166),(1199,21104029974469335514477812982061695000),(1200,14698496159),(1201,113262516822174),(1202,572010485164761120),(1203,69826572509222),(1204,6912786470),(1205,69826572509254),(1206,69825901346895),(1207,140754468479157),(1208,4464494909193460293657),(1209,508960090515644448),(1210,562984042241630234),(1211,869297544769216676),(1212,69825297129527),(1213,69826370871351),(1214,76775645018617812804952158),(1215,1153054011328954543),(1216,76473450290568017609162921),(1217,50583239729188),(1218,1139516820946329748),(1219,77380144799411770624311449),(1220,68010047216050380687458440),(1221,33854018603831621241389086),(1222,3136216739298148761625),(1223,68725651284021),(1224,414377900465627161),(1225,544971292999589924),(1226,92367097372725),(1227,572015983460884535),(1228,817073675336435017756311044138),(1229,29319329160039565072105505),(1230,292763114783580182),(1231,4685765759488022167590),(1232,16980582641),(1233,16980517089),(1234,2398342472200383512598),(1235,959370086870974617),(1236,77378373745326066475860128),(1237,69826169856038),(1238,292766415130648598),(1239,69826169856070),(1240,17114833137),(1241,1053968765165641822),(1242,436900846270406681),(1243,2072637),(1244,12818833502),(1245,131404995027042),(1246,1085495067505197167),(1247,50583239802953),(1248,436900847075991577),(1249,252230719546662932),(1250,9298194940031231033412),(1251,270246767524913172),(1252,12684599388),(1253,53881573138485),(1254,292768064599400474),(1255,60480052191267),(1256,270246767524986921),(1257,508960090515800137),(1258,495452590436704297),(1259,60480052191273),(1260,69826572509278),(1261,65289853013548929068187689),(1262,9335011876332646129820),(1263,292766964819337252),(1264,68725651234869),(1265,9372026982563074236618),(1266,140203504918730),(1267,1135006073419169829),(1268,69825297080375),(1269,69826169856094),(1270,58829375422499),(1271,69826370871355),(1272,6912884786),(1273,12818833518),(1274,46734613487686),(1275,508960089911664710),(1276,58337681405927365620793497),(1277,15771975791),(1278,544969643463712790),(1279,68725987065885),(1280,270248416993779748),(1281,128656686538949),(1282,53881573171253),(1283,15705358435),(1284,2089080),(1285,102266796671027),(1286,7084401006900703273116),(1287,2398342472750273544230),(1288,292766415130648614),(1289,9445881516149381390512),(1290,9371950397727291424942),(1291,923343489412317364),(1292,53332488618015),(1293,1144019870952112222),(1294,864791192536989755),(1295,571990141984759834),(1296,7382818854),(1297,72846562326919315621159088),(1298,131955623436372),(1299,557140121141952939102823506070),(1300,123156108107928),(1301,589329885639389040764133908645),(1302,1058450378654703779),(1303,69826371133531),(1304,9187383865151929393302),(1305,60755311598650549368701076),(1306,9298167936027800084552),(1307,140754468479163),(1308,1153058407294771353),(1309,104466155388989),(1310,1058450378654703791),(1311,252231819058356271),(1312,77379480572492335677833375),(1313,77380144830938618357219489),(1314,981901275388715101),(1315,2576140873485902449560434032058396),(1316,562980743304069149),(1317,69825498406943),(1318,69825498374175),(1319,571987942693027887),(1320,68725651185693),(1321,68725986730013),(1322,26374807580),(1323,1071985917823385756),(1324,562980743303954461),(1325,1058450378654703789),(1326,1058458075168858268),(1327,132507192090782),(1328,29319255323512129057988617),(1329,65289410679062857581273236),(1330,9298194964216057405525),(1331,70125667467947571359850649),(1332,129208120205519),(1333,9445818460807802511536),(1334,130857656082639),(1335,74962034712087604405026876),(1336,129207516225743),(1337,69826572542014),(1338,65289410679062857581273238),(1339,9298082356639026282652),(1340,3578961118364319522841),(1341,1121502422638174372),(1342,1080992568865447998),(1343,8781708637161385066642),(1344,918840439406518426),(1345,16108044413),(1346,864793395251372126),(1347,562984042241630250),(1348,139653681234045),(1349,864791192536604731),(1350,126458804101314),(1351,122607761555607),(1352,130857655820451),(1353,14647093112288856678418),(1354,131403384914083),(1355,1008928922883293336),(1356,4464440855001540362265),(1357,128655075287094),(1358,819747501359702073),(1359,959372835851509917),(1360,8892402619549820166320),(1361,22971509232241996432949276),(1362,8670541705885052788786),(1363,34155733437280435375947804),(1364,8560293671679284551816),(1365,9150593986731625611357),(1366,1071985917487866029),(1367,279255616248537126),(1368,139653010899039),(1369,9297915686061095739445),(1370,100064081723451),(1371,819754099503210553),(1372,752701396169895883961522225160),(1373,105561639862331),(1374,864790095776915513),(1375,1906771832616264286537480967405586),(1376,23576414872910430543773720),(1377,15973834827),(1378,1884259),(1379,15435710514),(1380,126458065084500),(1381,50583239802957),(1382,53332018872397),(1383,136903828127798),(1384,2039910),(1385,136903762026520),(1386,9187487407804271468585),(1387,2251540603391880423469506143387666),(1388,58829375496247),(1389,25390246315180194898550802),(1390,27505866598602031528951835),(1391,25389877335262724433813522),(1392,2039862),(1393,38386272807148185243189276),(1394,563016477834649641),(1395,571989592027619350),(1396,9445854489604351598745),(1397,9445746397715736567961),(1398,53332421550100),(1399,252230718942658568),(1400,508967236401635369),(1401,572015983460802601),(1403,563003286044123209),(1404,436900847008981065),(1405,633898146676441593118957748316),(1406,2398342472750139326484),(1407,31132717844412317951049746),(1408,122060488810643),(1409,53882177216562),(1410,69825297129531),(1411,4575296991717451202588),(1412,4575296991716981440540),(1413,14497259541),(1414,71938096822548198619160739),(1415,314470321470248889940401438748),(1416,218259165700130),(1417,7084360442062691590196),(1418,436900846606327881),(1419,213860716535842),(1420,436899197338689561),(1421,9408924974309382127772),(1422,116555078336566),(1423,544967994061987881),(1424,1769967986112372780),(1425,50033483989069),(1426,128657827389637),(1427,69825901322319),(1428,562982392571437081),(1429,7859231815839407055012),(1430,810733705035440277),(1431,572025879736836155),(1432,2693476862731758125081),(1433,3136239257296285614109),(1434,382838407678042141),(1435,3578961116714783645727),(1436,130857655705763),(1437,1917027),(1438,8191340691134322532402),(1439,77380587507757082175037490),(1440,69825498677327),(1441,46734747705364),(1442,1966205),(1443,8191340774156578226328),(1444,50583239565331),(1445,1967604204936899590316472741904412),(1446,240186060172929849473211006996),(1447,130857655926981),(1448,499930348118155300),(1449,13624737989),(1450,270246767524782099),(1451,118761551651016),(1452,9371810782839703584831),(1453,60480052076579),(1454,3578961118364252413977),(1455,8634112153377687183428),(1456,499930348118155272),(1457,216059739791394),(1458,181974409265182),(1459,29319587423453350765805598),(1460,128654940856372),(1461,14315236404484656144428),(1462,563003285439995957),(1463,1769961388371255333),(1464,68725651234845),(1465,14757800599428658323474),(1466,572010484292198432),(1467,68723436593193),(1468,68725986779165),(1469,69826169856062),(1470,3578961118364319547417),(1471,4612122903329330618393),(1472,123159329726664),(1473,216062424088604),(1474,38388006895683750760767516),(1475,7859159740101682217107),(1476,1765480878152605755),(1477,562984042241605677),(1478,131952670646312),(1479,846777897163497635),(1480,1342130966160039973),(1481,737844302235972945069583220773),(1482,15973834795),(1483,9445818464105330647213),(1484,423388948615307290),(1485,8892344072205176938656),(1486,69826371084367),(1487,481941791085076530),(1488,1765463285496799278),(1489,1410063531835835866289780772872210853709906236510367481896),(1490,4612068856835065946137),(1491,28714792440736857998065692),(1492,5503361059),(1493,1148521271623344298),(1494,1139539911093215405),(1495,71032472549158379721228440),(1496,445889352217042980),(1497,104466155413658),(1498,954862088324022309),(1499,9445818456959042003104),(1500,126457663250629),(1501,72846340934460285912662152),(1502,75264524574546076341141640),(1503,959370087072440473),(1504,117111143178397),(1505,14698537114),(1506,7822239241349198676025),(1507,3136257265096450080786),(1508,26106159122),(1509,50583239802930),(1510,28110661563311823107014692),(1511,445903097857089556),(1512,130857655820463),(1513,292764765661839405),(1514,131405465313438),(1515,69826572460111),(1516,292768064398032925),(1517,4464494904794943995929),(1518,1148550410090848431),(1519,71029077938338228481728562),(1520,1751970081485447198),(1521,9187564034978299257016),(1522,28714607950778122295853074),(1523,4685905389768638054430),(1524,1058466322579816604),(1525,1148547110146531482),(1526,9372022455321329320094),(1527,495452590437032015),(1528,1058450378587496602),(1529,3578961118364051087389),(1530,508967237542551600),(1531,68725584338964),(1532,68725584339004),(1533,50583239802947),(1534,1139513522209980564),(1535,831929559901820997195992203296),(1536,53881774465043),(1537,292766964886396967),(1538,270246767524896803),(1539,53881573122067),(1540,873798943896707223),(1541,132506923524303),(1542,9445881505703953752254),(1543,314460346836166942910618894364),(1544,3136275286093304504340),(1545,42208100647479886865194521586801508512),(1546,562999986905301060),(1547,69825095778335),(1548,68725584134173),(1549,68725584175133),(1550,292764765661798420),(1551,129208119943343),(1552,1121528812863496361),(1553,9187564039926101582008),(1554,3136275286093304504345),(1555,633893007081312119729128022171),(1556,30789882634260),(1557,2804202359321729925138),(1558,16980385985),(1559,3800470662737129971748),(1560,2089281330794276368109256260681746),(1561,17114833121),(1562,544968543952085028),(1563,9445602264932790018197),(1564,102266259726501),(1565,123709756268698),(1566,4464548950739855573017),(1567,304928894237698004548296326711805285138568),(1568,34155032438498081972142108),(1569,8486339977525703663657),(1570,436900846606229533),(1571,292768064330965030),(1572,8043739782374401204373),(1573,54429852565557),(1574,8892344072204908503200),(1575,1058467972921122988),(1576,29319956425899265936031800),(1577,2535541389237231457416395994005534),(1578,9445818456959444754633),(1579,5503336485),(1580,136901614280841),(1581,69826572410959),(1582,918837140670292132),(1583,129206173786275),(1584,1139515171880214698),(1585,9445818464106941259945),(1586,23576045938032805247467550),(1587,70126184012814281074090120),(1588,306275564543836180),(1589,118761551470745),(1590,65288783480752204265234568),(1591,7084387492799728959540),(1592,851211119455666196),(1593,74961665934850261261656211),(1594,49515893021059882311932294552961187875),(1595,986391685037899923),(1596,35738289111085),(1597,34155733495837676966182937),(1598,129207516225731),(1599,572019282264203323),(1600,128653061922840),(1601,69825901084719),(1602,69825901109295),(1603,68725181480989),(1604,68725181521949),(1605,837759151493054619),(1606,1917041),(1607,7859195713916340969522),(1608,270246767659229204),(1609,3431387165774643134493),(1610,572010485097439287),(1611,213312839712796),(1612,69825297129503),(1613,69825498456095),(1614,6510190624),(1615,116561924382917),(1616,878300893853974677),(1617,959372836119945369),(1618,16980123829),(1619,8523669551),(1620,7859195713916542320693),(1621,117111478493332),(1622,16980074677),(1623,94569476980901),(1624,9187564043775398912153),(1625,571992890495377446),(1626,815244452293714068),(1627,959366237774971033),(1628,69825901371471),(1629,810737553594581141),(1630,11752144512175702816744804113112683165961491409670715757396008),(1631,959351393294139539),(1632,72845197051658138817970329),(1633,70125113957525223174865049),(1634,1148531167630712990),(1635,574473699432992604957456220296),(1636,9298023808193998979221),(1637,7822284248207676047419),(1638,131956429430987),(1639,242664056130074476590288773164),(1640,1008926177526521949),(1641,7822284280644410130516),(1642,102265051635863),(1643,131953878605882),(1644,131954281259072),(1645,819747495520706613),(1646,837768498012176421),(1647,117111143178387),(1648,9445854494552758141129),(1649,2576143350272859847990536810676254),(1650,756688308402659385),(1651,1004412131129745566),(1652,70126220762172394527023240),(1653,77380144857960216524095649),(1654,864788446912536744),(1655,131953475952692),(1656,1013423178809458849),(1657,873787398823288983),(1658,75263602169766953224446100),(1659,101716705083529),(1660,140201558548671),(1661,9445818447612186329257),(1662,959353042628690067),(1663,918840439205175444),(1664,8634112153374935605300),(1665,130857656082637),(1666,1085491219281576092),(1667,864779649745617045),(1668,122060488827037),(1669,999919527491109023),(1670,8670983144969795371167),(1671,7637866384454172639403),(1672,16980582593),(1673,860289794953273506),(1674,1058456975590129826),(1675,1013427027838517396),(1676,28110661563314022331621412),(1678,140202699612334),(1679,1085494517682479270),(1680,30789882757165),(1681,31132976175410885589000222),(1682,2804193363119000944668),(1683,117111478493331),(1684,131407344656581),(1686,38387527320874626991898654),(1687,105561236906025),(1688,105564391546937),(1689,614082641869839596455638401188),(1690,869298094726373546),(1691,139101912670395),(1692,112163139592379),(1693,235235811431461379980543672350),(1694,131956831412335),(1695,77682376290325531360313508),(1696,4612095892728226332698),(1698,56826302738952798155849876),(1699,123709353566356),(1700,8670956110176750764194),(1701,103912238227547),(1702,138553499222109),(1703,1153054009718202543),(1704,140754468569281),(1705,869298094726373530),(1706,9371954865034578108441),(1707,4611978786491785977888),(1708,130857656082627),(1709,58337459986447837458366600),(1710,1157548814259364036),(1711,117111142949015),(1712,6166162033838778608563748044341273),(1713,1000289404063883448084546781216),(1714,986401580642582683),(1715,70125519893996081396629640),(1716,6936804533563641110676),(1717,8560212598639050645640),(1718,14630428755),(1719,128657558904986),(1720,72846303896839356083912840),(1721,77378373727311667630825632),(1722,77378373727311667563667616),(1723,1071985918628692124),(1724,1139522868595876012),(1725,131957100281908),(1726,16913400042),(1728,16980213947),(1729,1966314),(1730,16108044476),(1731,7181205540),(1732,64080005230591513344573586),(1733,128658296840260),(1734,9372085536505726763195),(1736,69519950026403812748853411),(1738,2064497),(1739,2064624),(1740,1121499673456353443),(1741,345768760504175044472686234774240092324008),(1742,74960263815616336570581018),(1743,918840439003709588),(1744,139654890078334),(1745,126452360896574),(1746,8892402623948336406704),(1749,869298094457921700),(1750,1049455824656179348),(1751,15772147887),(1752,76776087713450685401202812),(1753,837756402512601234),(1757,122608030015637),(1758,131956831412286),(1760,140201558532283),(1764,8486340043503917580344),(1765,1135019818925662394),(1766,128107333427397),(1767,136355548995704),(1768,9335137999663073337520),(1769,102265185853589),(1770,846776247090618516),(1771,41874738836952595795633343026619949204),(1772,7527140876318389018771),(1773,9298212981914779746415),(1774,8892402623949343236272),(1775,9445818464105330647215),(1777,873787398487720084),(1778,138555110064248),(1779,8486367067301645451320),(1780,873803341943267476),(1781,9445881516151193452734),(1782,864790092890742843),(1783,1058467972921016478),(1784,999919526820143266),(1785,1144037463138140328),(1786,824258248618221716),(1787,4686017986905946644521),(1788,824258248953856148),(1789,64080005239605309669081234),(1791,1148550411902738605),(1794,860290894666244260),(1796,1053968768857079935),(1797,1121502422705283220),(1798,864793395117137981),(1800,138554572800064),(1801,1085480772847411358),(1802,8633941019887630368831),(1803,9298023806541174374463),(1804,122060489162949),(1806,71939757223185560984871067),(1807,9297996782744386895935),(1810,1917053),(1811,8486340043501166444638),(1812,1148547111287382172),(1813,132506923622602),(1817,120410080755861),(1818,131953610170422),(1819,959373384130732181),(1820,7859231816388424515733),(1821,846777897163530409),(1823,1071985917756203166),(1824,123709353599129),(1825,4611951759945816686618),(1826,631420452508048057631379775635),(1827,819738703185780789),(1828,131957100298294),(1829,17114833119),(1830,130857655722157),(1831,140203504558253),(1832,1135039059976421468),(1833,9372026984762097385631),(1834,38387195153366215794343964),(1835,779216205366214819),(1836,8781708638260896710802),(1837,77077691897995440988340370),(1838,9408897936767021465746),(1839,1008922877246808117),(1840,1148547111421583518),(1841,15772237999),(1842,614076294640320205283031974036),(1843,62129789599789),(1844,255037713608681681500409880597),(1846,129207717552335),(1847,76775645059171102991540426),(1848,102263104741439),(1850,6715425560588500557876),(1851,596758131924651820640416317599),(1852,105565599555694),(1853,120410080534679),(1854,8486367067297953923135),(1855,9298167936026860560442),(1856,918840439003750564),(1858,128658296528990),(1859,123709353795737),(1860,7379562422875380580415),(1861,633898146491870578942523408544),(1863,572019281995767867),(1864,75263454537274165730443410),(1866,113811936993429),(1868,55012766376997380338499636)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2440891,get4 s2440891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2440891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149429685370f09 0x164424685650132 0x123633b862f0dfe 0x30a41e28b631395) (w 0x241459a80690f6e 0x4641258ba70066 0x26ac328864f16f6 0x123231dc9af0992)) (q (w 0x552246c7bb072a 0x31c24e5c11b01fe 0x2bd629686f900b2 0x301a246c48d1171) (w 0x4645d08aff16c6 0x182c37f87010992 0x10bc6178b5b0c12 0x2cd60c282fd0c02))) (q (q (w 0x1d7c087836b07e9 0x19943ee87e30ec6 0xa646184ba798f2 0x1f74332801f1a42) (w 0x2e9a638c2fd0ec6 0x2cd433e8c71076a 0x180421784b3185e 0xad259ac18505fa)) (q (w 0x1d7c034817b0e8a 0xbf433287dd0fc6 0x2c7c51b887082f7 0x2cd4443872d02f6) (w 0x2bd425988ab085e 0x61417e80990c02 0x123446d8841104e 0x281c35387bb0dd6)))) (q (q (q (w 0x1cdc0a9898682f7 0x1e5c3bb82a4891b 0x2bfc20d892a854b 0x113a151c2a30672) (w 0xa9219cc4c9083a 0xa8c36742a58c9e 0x1edc3e183c50672 0x68c0d080330ece)) (q (w 0x1b3a151c1190992 0x1f0c4f78339054a 0x19dc5d087670546 0x13240cf81a30342) (w 0x26ac4d78b7b0232 0xa9c50384610a9a 0x193441642a393d6 0xce40b586ce854b))) (q (q (w 0x1d9c3ca87c30356 0x13241d981190066 0x28844d78b7b132e 0xe5440c841d8cee) (w 0x19dc15186ff054a 0x5ec503862f08c2 0xe546568e7c82f7 0xa9609e85ca8547)) (q (w 0x5ec45c47459642 0xb4408b8d3a82f7 0x67c227860c822f 0xa7408b42d1800a) (w 0x2d9a08bc9210346 0x1ea400a47bb8b36 0x8a4116875503aa 0x2d6c3dd87670306))))) (q (q (q (q (w 0x166c2cc86fd0766 0x5ec45d49218606 0x261e6448c0e82f7 0x27fc5c28d250ddd) (w 0x8c465749978b02 0x161c09e85c695eb 0x14922e3c91d09de 0x43c2e44aff8a5e)) (q (w 0x24743ea890509de 0x1f0c1684b1f804a 0x2d9e1ba8c868f87 0x313a5d3c4990979) (w 0x4d443e8737172e 0x21a420b86670dfa 0xbf43f686610c02 0x16442308839176a))) (q (q (w 0x2ed665384ff0bce 0x46430484c901d5 0x30be2f38ca70dfa 0xb4458b8c070e95) (w 0x1d5c3ad842f0f82 0x6145b38601123a 0x301e2f386610cc6 0x30bc4ab84611076)) (q (w 0x23045da854d0b76 0xdc464986ee976b 0x321e48c800e98e3 0x146a649c20b1672) (w 0x1b3c3b080430dda 0xd743e082d1162e 0x32241fa891d0eae 0xb4633185e708c2)))) (q (q (q (w 0x2e5c016815111d5 0x21fa3b0c4ff0e6e 0x198c2a6811705a2 0x1d8469785910ec2) (w 0x255c33380eb021e 0x16442a68c2f0e02 0x228c3308ca70b76 0xb1208bc4ff174e)) (q (w 0xd3c10581930d42 0x385c1c2834d145a 0x19fc51042d1874e 0x45c46041a18342) (w 0x5ec04c8bb5054e 0xdc437741178c5e 0x241448e88eb8b0e 0x1d9a5dac5990b36))) (q (q (w 0x16642cd87bb0f86 0x118445b81a10bce 0x172a3e1c6630f77 0x161c27786ef01ea) (w 0x24143b1891d0f9e 0x229c07ac5990b36 0x19840d084610f86 0x18bc35388c10cc6)) (q (w 0x2e9a08bc81f022e 0x52c2f047c38132 0x346e345803b195f 0x1f0c39b87610d12) (w 0x92c0e74d2b89fe 0x9065a887010482 0x21b208bc1171171 0x220a697c3ad195a)))))) (q (q (q (q (q (w 0x268c3dd4d3b872a 0x2484697883c8f77 0x1bac3198b3518f2 0x12405249218bce) (w 0x17428d85bf0d9e 0x1d8c2858751002a 0x34ec2cc859b1862 0x24fc0ea842f1242)) (q (w 0x7c01181830452 0x268c23086a70f76 0x1992011c1a10bce 0x6842cc89050f32) (w 0x4fc64e40498b36 0x8a61cb86f8814b 0x166c3808b0f1072 0x1eee01084a7114e))) (q (q (w 0x21a4490cbad189d 0x122587c3a7075a 0x1a9c5878c790f76 0x229c37585910c66) (w 0x1eee10d86648093 0x124618c39510f9 0x21fa011c9a30046 0x8c024c303072a)) (q (w 0x2b2c48e4023903e 0x543a88753162e 0xc040be81d30b7e 0x2d441268bd907ee) (w 0x166c696870104d2 0xe9c4908e7c83a7 0x1b9c6b2835084d3 0x313c10583891816)))) (q (q (q (w 0x34b40c18b508603 0xfb413489ef03a6 0x74e2cd85910c66 0x74c134c3951109) (w 0x233c024830110de 0x268c01188251152 0x11843538591022e 0x261a011c17b0c5e)) (q (w 0x2cd442340498cc2 0x1c0c024811785a2 0x6842f3863312da 0x1f0c35381d387da) (w 0x45c63c45bf89fe 0x18cc35385bf0cc6 0xfb42f384ff0f86 0x82c0708c868b7f))) (q (q (w 0x3a40168b391766 0xe9c1da8905123a 0x1bfc4b687030cce 0x22c443486610cc6) (w 0x68427f87c30b7e 0x36452e45bf960a 0x29761a78921869a 0x1d8443f4b51870a)) (q (w 0x13fc3e186ff0cce 0x18bc01185bf17b3 0x198c08b45bf82f6 0x179c319870303a6) (w 0x1a9c451811787da 0x301c499883a83a7 0xa04675840f1182 0xe9c43f803b0e6e))))) (q (q (q (q (w 0x1bfc4b687030cce 0x24cc490890c9a5f 0xf0c54088509243 0x2474434890501b2) (w 0x1cdc2a180e915c6 0x22c443e86610cc6 0x25b43818d2f0cce 0x169c2d181d30dfe)) (q (w 0x8c23081a10b7e 0x5ec31784ff0f86 0x544709841083a7 0x1c0c33383a70a86) (w 0x21fc39b84ff0dfe 0xc0c5ec85a70b46 0x13fc3e181d305be 0x74e011817b0c5e))) (q (q (w 0x366c36182510c85 0x199c015849909f6 0x1cec35386ff022e 0x1f3c2e3411787da) (w 0x1c0c1da89050ec6 0x229c331866112da 0x1a9c0d081171162 0x8c0bd862f08c2)) (q (w 0x301c4cb411783a6 0x19f444688830cc2 0x162c5b845bf8dfe 0x21b45eccae316e3) (w 0x265c41e89211a5f 0xe9c3308663180e 0x19f40bd88c10e06 0x74c08b85bf0dfe)))) (q (q (q (w 0x340c31784610046 0x8c37f866702f6 0x16fe69c8a3c822f 0x1c0a51ecb7915c5) (w 0x2c7a603c96d15c6 0x27fc33181a112da 0x22c44538d438cc2 0x18bc23086a7022e)) (q (w 0x45e40f81d30046 0x74e52e8bad1af1 0x12f26bcc2291066 0x35e46bfc49909f6) (w 0x18cc3538b05166a 0x1c0c1d385e70dd6 0x1f3c25784ee966b 0x17142e1810f0ec6))) (q (q (w 0x2af415c88349af3 0x35463968d509b1f 0x8b449f85171b1e 0x160c1148b1f0306) (w 0x1a9c69d8d790afe 0x2cd437f867f12da 0x74a0c1cd7f08c2 0x2c144348703074e)) (q (w 0x60e6bf81831862 0x60449f836b1611 0x60a0c0c3030562 0x1be20c1c9a30132) (w 0x86c40b802d0716 0x160c1148b1f0492 0x25b433f8d790afe 0x60c40e88230dfe))))))) (q (q (q (q (q (q (w 0x35fc23086a71346 0x5ec31781170132 0x346430041178046 0x1bbc41f8c4b030a) (w 0xe9c52e8355070a 0xc0c582886f0e06 0xec3338dde8307 0x34ac2d385a30dfe)) (q (w 0x2c7a28bc73709fe 0x2d043308663049e 0x29944ff86ff0e06 0x60c4428517119e) (w 0x238445484610d4e 0x13ec04c84bc8307 0x21ba0c1c1830932 0xe9c151824903a6))) (q (q (w 0x2646bf89a30e06 0x8c08b88250306 0x3a011c17b0c5e 0x38fc293811780e6) (w 0x3fc08d809902aa 0x39b463e86b10e6e 0x14bc2b28c5503c2 0x248c6498c4e8307)) (q (w 0x1902584c5910a2f 0x199c5844b358416 0x20f2618c17b0e02 0x105c5da893f030a) (w 0xe1446086630cc2 0x30c41d386fd14ba 0x16440c1851108c2 0x179c317817b0046)))) (q (q (q (w 0xe9c52e44178342 0x14b470e8db29863 0x324e2b28c7d19be 0x4d44194d198b22) (w 0x199c68c82491b62 0x39e2695c3030e02 0x60c20b8d2b0dfa 0x18bc0bd80230b22)) (q (w 0x198407a44178132 0x105c44688830cc6 0x16440c184610d4e 0x684317817b0046) (w 0x199c618870081eb 0x346220bcd391612 0x291a584c7010cce 0x20cc436866314a6))) (q (q (w 0x1c0458482491b62 0xf1451e80ea948f 0x132408c80330f6e 0x275446086630cc2) (w 0x105c52386fd0c12 0x15340d080f507da 0x5ec01185910306 0x3d604c85e70c5e)) (q (w 0x19843318ca71769 0x3d607a881e8307 0x126427d843d0979 0xf1407a88b8878b) (w 0x3d6317817b0046 0x105e04c8aff0c5d 0x19fc3dbc663163d 0x1bfc2c385850cfa))))) (q (q (q (q (w 0x21b43fc89d59382 0x28f44324a47960a 0x19843318a471106 0x1c0c1d382d116a2) (w 0xb46230890112da 0x1bbc0c280fb0571 0x24742e38371107a 0x1b22e3c6610cc6)) (q (w 0x7c1368c1d0f52 0xa6452e866506aa 0x279c49f81810966 0x171c46b8877108e) (w 0x1d8c3b887990f9e 0xe9c31983b5120a 0x19843db401f8e06 0x220c41a888d14a6))) (q (q (w 0x1bfc33e867f003e 0x11841688249157a 0x294c48f401f8a22 0x4d433083b50cc6) (w 0x1bfc409867d0cfe 0x27543f98901157a 0x7c41688231032 0x63c643401f88c2)) (q (w 0x2cac01687e90462 0x2b8c42b80e9061a 0xe9c490886d13d2 0x25b44ff8b1e8303) (w 0x198c0c086630cc2 0x606381896d0cc2 0x4c401684ad0f75 0xc343cc8c13153e)))) (q (q (q (w 0x235c43b8e1f1712 0x1c0c1d389210302 0x24cc31981a112da 0x60604c801f08c2) (w 0x21b4136cd3914b9 0x12b61e2826c85a3 0xb442568d431b61 0x7c2308703074e)) (q (w 0x60412486a7078a 0xf1407a8099082e 0x1a9c317817b0046 0x86c5e0802c8303) (w 0x1984653896d163e 0x12b2168c46113fe 0x205c256c703074e 0x20b441182d10492))) (q (q (w 0x26420b801f0302 0x5ec01183c501ea 0x324a00fc6a70c5e 0x24cc6098a9f152e) (w 0x2d447138e7d061a 0x1bfc3338703074e 0xae20c0c0991202 0x12b4442836d06be)) (q (w 0x20fc437818505fa 0x209447081810492 0xf1404c8417003e 0x3d4317817b0046) (w 0x2f040408dac803f 0xb41c48df281eb 0x8a4296872b0212 0x7c37880990df2)))))) (q (q (q (q (q (w 0x18bc0bd8023078a 0x8e070800e803f 0x5ee1e483cb0075 0x1f5448284ef1369) (w 0x22fa0c0c025123a 0xecc4c3401f803e 0x356400742d1826a 0x64411d435f9522)) (q (w 0x105e1c182850416 0x11a2256c4fd174d 0xea2e3c013095e 0xee401647a98e1a) (w 0x1ede0148d768773 0x1284605870d0889 0x1f561d383528f77 0x1ea23f4ca531ca9))) (q (q (w 0x15942b180df093e 0x317a4c3c5910f53 0x14c16249b58932 0x1cdc0a5894693ab) (w 0x21bc4a78884948f 0xd1408a80ea952f 0x288437e84cd0cfe 0x1b343c6816102c6)) (q (w 0x179c21889350a32 0x238444f88b110ee 0x2cae00984689613 0x148433280670b8d) (w 0x1d2c58b87e10ea2 0x14640bf850b0a12 0x211c2f38431126a 0x171e470889f1162)))) (q (q (q (w 0x37401d8a5f1c99 0x39f23f0c5651cda 0x199c0cd87011442 0x3c1048b391cae) (w 0x304e2c88c7d0fc2 0x24cc52382791bdd 0x164460981910056 0x62c104823a84f3)) (q (w 0xe74609c00f0477 0x302c3598d1a9863 0x30c439b800f1672 0x1f842c88c7d050a) (w 0x261c00f82790b22 0xa440d98e5684f3 0xd543778e7f1216 0x82459c823b0cce))) (q (q (w 0x39346f74291850a 0x3c2b280dd14be 0x230400f8c7d0522 0x9e64c3859104f2) (w 0x31f473b8dd31a2d 0x21ba148c02b0aca 0x20f23f0c8330fd2 0x20fa3f4c86d13c2)) (q (w 0x1f844f083671caa 0x19843f485990b36 0x77c0bb47e18dde 0x8ec358839d0822) (w 0x49408d818b0412 0xac071800f1c3a 0x159463e8285004e 0x77c029852c83bf))))) (q (q (q (q (w 0x7c31385650c1e 0x261c13c82910132 0x26ec31f41df8b22 0x251a11dc4a1084e) (w 0x1a2c71f42798e6e 0x152403d8cb48523 0x189c71f814503c2 0x15220a2cc0b031a)) (q (w 0x1acc2ed85e1029e 0x189c00781450d62 0x31f404c84ad005a 0x12b40168b010b22) (w 0x36220a2c0990b22 0x346a449bb831a 0x321e122875e9863 0x198c0c4878d0f22))) (q (q (w 0x1984218815f126a 0x2254453800f0bce 0xa4401d415f919e 0x32d668482919816) (w 0x1bbc1aa800f1376 0x24cc3b64d099862 0x21f4092811b0932 0xa440c185650ac6)) (q (w 0x34242c0800f1152 0x30c42c881cb02be 0x2fa20c1c627054e 0x2fa62b2856301ae) (w 0x164400f81450306 0x3a0a2c1df130e 0xb45808591196a 0x30c404c8591095a)))) (q (q (q (w 0x1bbc11687e08307 0xa546178bde8fc3 0x57e2a688cf02be 0x1d8c580c6630ead) (w 0x16042c288a9194e 0x4340af859916f2 0x39fc5f4800f0522 0x72c0a281830fc2)) (q (w 0x30c42c8801f0c4e 0x14b20a2c98703be 0x15942b184990d42 0x12d40748b0682bf) (w 0x16ec2568b09005a 0x8ac31986a70a9a 0x227c47085e7126a 0x3bc5b941839162))) (q (q (w 0x19fc1a2833d0eba 0x5840b18a210dfa 0x586366850b0f1a 0x5845668245160d) (w 0x60c46b85990b36 0x21dc31986a70a9a 0x179c49a822b0862 0x586458889f11c2)) (q (w 0x2c5c25a87dd0cc9 0xa540bf85c70d9e 0x8ac0b082a70307 0x22c443b85e7126a) (w 0x57c0a288e1113e 0x7c31381cb0d4e 0x2644c386330b22 0x23d4007414583be)))))))) (q (q (q (q (q (q (q (w 0x5861c18e3a82bf 0x7f20efc1451c49 0x26640b481ab0776 0x1d9c3bb87970f26) (w 0x13245d084490232 0x26ac4d78b7b0496 0x23a444f8ddb0357 0x72c2a681df11c2)) (q (w 0x514503801f0c4e 0x82c63b8c12828b 0xe0e2188cce83bf 0x12b651a8d791129) (w 0x199c1d387b716a1 0x7c20b86ff0e06 0x1cdc205478d828a 0x1f0a3c9c31b071a))) (q (q (w 0x24cc20547c389fa 0x1f86144831b0e6e 0x21923c9c2850f25 0x2f624c3c8690092) (w 0x261c582887d0cc2 0x1c0c33f83a70f26 0x86e10d896d0dfe 0x19843318ae3130d)) (q (w 0x1c0c33f83a70fc2 0xb4074896d0dfe 0x51400f87c30436 0x265c697421b8f1a) (w 0x1c0c33086630092 0x261e3318a3c8f27 0x1c0c3c988a710d2 0x25b410d8661194e)))) (q (q (q (w 0x86e3c682a7028a 0x1bba3c9c7c30fc1 0x1e4c53288cf18a6 0xe9c1278e7d077e) (w 0x21bc33186ff0e06 0x189c10d88971152 0x86e3c68145003e 0x1e6446b8b150cc9)) (q (w 0xe9c70b8b890f26 0x25b449a822b0e06 0x227c45888770bce 0x1a9c3c6821b11c2) (w 0x18cc0a2801f0c4e 0x124136887a8437 0x1e3644883a70cc6 0x2c5c36782ad0a39))) (q (q (w 0x28d65b3817f0eae 0x103c27b821119e1 0x34e439b8da5069a 0x12451a88350512) (w 0x179c21889350456 0x358a532c3a70cc2 0xed42c6803301ee 0xdb417c8acd931e)) (q (w 0x199c53288a29613 0x25b437f87030f1a 0x1e3631387c3194e 0x12451a89971079) (w 0x179c21889350456 0x228c381896d0cc2 0x1e34653896d095a 0x321a024c6270d4e))))) (q (q (q (q (w 0x19943ee87e3162e 0x61c0bf85c7096a 0x22c44238431126a 0x1a9c2f38049113e) (w 0x12631986270396 0x1a0426584c313e9 0x93c33087570fce 0x198c5b386ff0e06)) (q (w 0x225c45488e1107e 0x198c5b38c06895b 0x219c44888370cc2 0x28d45ec88328987) (w 0x24d433087030cc6 0x171e2f3896d0862 0x3c415b817f03fd 0x2e24571877701f6))) (q (q (w 0x19844f086630e06 0x20e4340c29506c6 0x130c4b685c710d2 0x8ac0c144c38c66) (w 0x22c443b8847126a 0x12b42f384c3113e 0x86c25680490c66 0x7c31381cb0d4e)) (q (w 0xea024c633028a 0x8e427b81ed036e 0x54c01685430036 0x104420581510296) (w 0xa2431387c30e6e 0x2645e041838626 0x264307421b805a 0x105c10d87c3095b)))) (q (q (q (w 0xdb4566421b8c4e 0x175c0a885428987 0xa2439b8d39081e 0x1ff417f84c310f6) (w 0x19fc1d385250a66 0x25b437f87030cce 0x14440e586a70a9a 0x198c2dd8837113e)) (q (w 0x225c3e186610132 0x2c7a261c627113e 0x22544b686ff0cfe 0x2254330866314a6) (w 0x1a9c10d88370986 0x227c44b8049028a 0x2e1210dc01f0c4e 0x22545bc8a3d0b0a))) (q (q (w 0x1c0c1d38e890f26 0x219c44b866312da 0x25b434044c38c4e 0x20dc43388970c66) (w 0x189c44f821b0986 0xb210dc145003e 0x1bbc2c680e9166a 0x14442a68a5d06aa)) (q (w 0x198c1d387c30b76 0x1bfc38186670cc2 0x130e02481451182 0x12400f86270959) (w 0xd2435b8c26895b 0x12642b484bd0c86 0x171e58488828b0b 0x2dac3b183b510fd)))))) (q (q (q (q (q (w 0x2c429645c78b8e 0x152c1938d390812 0x189c14485850a4a 0x20ec33185c68b0b) (w 0x1a9c2a6896d0cc2 0x1bfc381824f0a22 0xe9c04c85851172 0x72c37f87030cce)) (q (w 0x86c0248145003e 0xe9210dc4c3095a 0x243c2c2812b19fa 0x248c5d9834f0b6a) (w 0xe9c548800f01c2 0x8ec37f87030cce 0x86c47085e70132 0x12b40248145003e))) (q (q (w 0xa146ee421b8986 0x14b4040802d1926 0x2c4c419423b8a4a 0x198c5848864895b) (w 0x1c0c12784ad0d02 0x12b6330896d0dfe 0x21aa2c2ce751065 0x12b40c185850d02)) (q (w 0x15344b680990476 0x144431981cb0d4e 0x1c0c1d386ff0cce 0x39f2256c7c30b76) (w 0x16161d38e270306 0x12b470b81831c3d 0x199c024801f0b0a 0x51438183a70dfe)))) (q (q (q (w 0x1a0441e44ad8436 0x261c435458590da 0x25b438186610b0a 0x22e404c860f1182) (w 0x51400f8627095a 0x86e10d80490c66 0xe9c445818310bd 0x1c0c58289e90cce)) (q (w 0x51426188750dfe 0x14920c1c01f0436 0x4ac65f84ad8a96 0x248c2da890f0132) (w 0x1bfc333835f01c2 0x1240a2801f0c4e 0x19844c340498306 0x12443a896d0e06))) (q (q (w 0x237c479818311aa 0x2262024c1450436 0x3dc139418393d6 0x5140248e8481ef) (w 0xe2414281de8093 0x26020a2c7bb189e 0x213c0efc3930626 0x2cfc4e683608437)) (q (w 0xd7e14a8565018a 0x18243a787c50671 0x1b3c1af86fd077a 0x12641148837052a) (w 0x219c2cc859b0ac6 0x179c0a286a7112a 0x28c035435f8b22 0x13a464e817f08d2))))) (q (q (q (q (w 0x19942858b630042 0x10c449a85190a42 0x77c42840a38bce 0x2c3c48581df90fa) (w 0x220a1b0c3a710d2 0xec4e6827f1ba2 0x28a261c86d107a 0x24d411584e99642)) (q (w 0x1cb443e45858bce 0x20e414a89cd167e 0x16d62b280c510d2 0x2c843ba87e50145) (w 0x8ac3ae874f120a 0x130c2cd85b5126a 0x1bf4266867f1c3a 0x18cc37586a70cce))) (q (q (w 0x31f41af85e7028a 0x14041148565018a 0x16442b18499093e 0x1dc43cc84e88147) (w 0x22dc49a8ba1030e 0x8a41b0824b1076 0x126438086091442 0x5142b180a306be)) (q (w 0x164431986eb0d4e 0xa5441e40a38bce 0xa5441d435f90da 0x189c051436190d6) (w 0x374a051c8b91346 0x1ac43508e1d0712 0x31f4378852d0932 0x2642b285630df2)))) (q (q (q (w 0x28e2c880a30987 0x7a274c0c51399 0x1802051c0490146 0x303a2dac6cf16de) (w 0x21a44328b15188a 0x9fc1158dd110da 0x171e433803b126a 0x20f41af84310b69)) (q (w 0x86c43d435f912a 0x1dc43cc835f0b0a 0x171c58289e91712 0x25b42f386eb0d4e) (w 0xe9c37f867f0cce 0x77a10dc5010e06 0x86c4348b0f13d2 0x126424f82291c3a))) (q (q (w 0x31f431985650ac6 0x199c38183a7028a 0x189c26189a30dfe 0x21bc5828268828b) (w 0x7c0a2830103bf 0x1eda0a2c0a30092 0x199c1d381d3175a 0x37420e9c6ff0e06)) (q (w 0x161474482698512 0x24143b8879906be 0x1a9c10d8501021a 0x25b438185e70dd6) (w 0x44437f867f0cce 0x21f2088c2290c66 0x4444348b051aa2 0x268c37f86671a06))))))) (q (q (q (q (q (q (w 0xb2088c62703a6 0x1ac40848ba7011e 0x1be4378852d0d6e 0x77a088c0990222) (w 0x7c0a2811103a6 0xea051c0a30092 0x23d4248800f161a 0xe2469b8349068e)) (q (w 0x37c35886b90df2 0x248c2b285630de2 0x9a2088c049003e 0xed42e4888509c6) (w 0x5162c1891f021e 0x1241ca8e8916f5 0x189c05188990222 0x28c45d4111803e))) (q (q (w 0x19dc0d589ea83a7 0x72c08881d30a9a 0x22e4051801f140e 0x60e0c188968223) (w 0x1b0a0d5c5910c61 0xec69b827f09fa 0x1cac2d185a70dee 0x74c0a288ce83a7)) (q (w 0x19ec33c883f0706 0x1bfc32882a30cce 0x236c454864f0e06 0x281c2c881830356) (w 0x1bfc4b68cbc828b 0x210417c8c1d0e06 0x2e8a0c1c9eb110e 0x1c0c37f83b30cf2)))) (q (q (q (w 0x236c41f88850ca2 0x34dc02c84a70306 0x32b437c852d06aa 0x5141ca89a30132) (w 0x1bac31381cb0d4e 0xe541c041458b22 0x7c0888591028a 0x7e45f80a30092)) (q (w 0x12618d819103d9 0x1b3a051c0090109 0xf2420741118a2a 0x12401641459a72) (w 0x9e4523896302a2 0x60e14487c30f26 0x6ae140868b19d5 0xd3a0e9c4910979))) (q (q (w 0x94436141df84b6 0x7e00f88c28437 0x113a134c2990e95 0x67c5ad89690996) (w 0x9e629b8c6a833f 0x1aa151c36d191d 0x11403643018a16 0x1fec747880a86bf)) (q (w 0x41c16043838ff2 0x195c47044c3820a 0x10f457f451591ba 0x16d60d88d5a8b0b) (w 0xb22e3c65711a5 0xab430046819c76 0x1bde00f8d968d43 0x1d6c0b2878f0311))))) (q (q (q (q (w 0x1cae20e89ea82cb 0x2224472841d0dfd 0x2e9a20ec66b11ba 0x1be41cb872d89f2) (w 0x7c31586f70132 0x1c043248e148ebb 0x19ac20e86f9070e 0x18b40e5875d140e)) (q (w 0x1bdc00f862b08c2 0x1dc639f86f08ebb 0x1d7637b801f0eba 0x1d723c6c4a1001d) (w 0x21d23aec6f7194a 0xa54552478f93de 0x212a3c9c3ad06ae 0x1e6650e886512f6))) (q (q (w 0x27f23dbc6f90ded 0x1e4c43947bb8762 0x1f76444872d1a6e 0x18ac42180990ee2) (w 0x1edc3ae86f7003e 0x7b418c87988fcb 0x8dc11c89670336 0x255c0e648378cda)) (q (w 0xacc03489ef0e06 0x39f443782f9052a 0x736442883f1152 0x219441987bb1095) (w 0x2f418c8089143a 0xe6c0a781090186 0x2bfc0e6866d106e 0x153404c872d1a6e)))) (q (q (q (w 0x18b400b875d0dee 0x14f43f287b706aa 0x1bda0a7c01f0c56 0x7c0a7873f0de2) (w 0xec1088350829f 0x1cb469b878e839b 0x1edc3b8866d0132 0x53c46f88ed1116)) (q (w 0x53e37b801f0c56 0x146a18cc72b1175 0x118418c472d8d9a 0x18ac0a78a0710fe) (w 0x22e400f862d0396 0xc6629b8524829f 0x12f43c7c4f10469 0x1eee1c984990132))) (q (q (w 0x1eda3f2c01f1179 0x18ac37b814f0f76 0x32343f2414f803e 0x2f6c665414f829e) (w 0x1eee3ee88428f6f 0x31bc43582950f6d 0x34dc1c187bb0cda 0x1dc457f86f906aa)) (q (w 0x12643c78ba68707 0x2642d083830f1f 0x18ac37b875d029e 0x7c315878f003e) (w 0x20221c1c8b90132 0xce23c7c7fb0e56 0x30a45b189b30f82 0xce617f80671322)))))) (q (q (q (q (q (w 0x1cae43e872b1155 0x239417f863b0dfd 0xce4640463b9016 0xfb431d433992d6) (w 0x1076335841d115a 0x10bc4d98be514f9 0x30145aa872b12e2 0x25ac4b3878f05fe)) (q (w 0x1be41aa8c2d083a 0x10762308aff1af6 0x166c1258e670859 0x26cc53e8bd70b7a) (w 0xce40338c290cd6 0x202446888ab05fe 0x26ca125c64912ce 0x14b43c285650b22))) (q (q (w 0x10746bd88bd0496 0x192446d424b88c2 0xe0c503824b11ba 0x18b40e5862b0132) (w 0x53c3ae86f7003e 0x53e3c28d6e803f 0x2cca00fc01f117d 0x38cc296424b8d9a)) (q (w 0x7e00f88c28673 0x24121c1c0611225 0x107633886a91432 0xf92216c07d1955) (w 0xd2e2b28e1d0696 0x1c4c6d786410942 0x16942dec6d90e2e 0x60a316c71f0d0e)))) (q (q (q (w 0x30e431782bf03d6 0x18b41e689330ec2 0x1c5c6058daf0c82 0x1a1c2d2871f0f86) (w 0x2cd458d4183803e 0x1e320f5c01f0d0e 0xf8431f8213121e 0x3645a883b917d6)) (q (w 0x1a1c0f58029004e 0x1b641a541eb803e 0x16bc2b2434b8e2a 0x18ee4ea862d8076) (w 0x393c11984a1001e 0x64460586410c7e 0x19ae58d86871672 0xb1a37bc94f10d5))) (q (q (w 0x7ac395c8c11a9a 0x7ae0c1801f1362 0xf34490849913c9 0x102c0a38cc48ebb) (w 0x367a3b0c31d0826 0x393c118863b010a 0xb449986870c82 0x150c35d84f50ec2)) (q (w 0x24cc00f87210d0e 0x7ac04c862f1afe 0x64c6ec800e8a87 0x150c3ae80271862) (w 0x7ac04c862f1afe 0x16bc38b4543803e 0x14023aec3d70c77 0x1b0c33580291222))))) (q (q (q (q (w 0xa442a186270512 0x1a1c0f587210eba 0x34ca0c1c183003e 0x23c36c86410462) (w 0x23e00f81830d0e 0x103a07ac0f50059 0x2e5c0ab84f5198a 0x1c843ae8933050e)) (q (w 0x240407a8027011e 0x1a1c31783c515fe 0x23e04c8183003e 0xb420b823b0c1d) (w 0xac58d40f58d0e 0x26400f80f502af 0x2640478bc10c4e 0x37fc00f408f8306))) (q (q (w 0x159470e803a81eb 0x1a1c3848c0b18fa 0x6540158d3f040a 0x3d41ce86871672) (w 0x18ec01d4183803e 0x190472784a10696 0x1a1c01589e51816 0x60e00f818303d7)) (q (w 0x1a1c32082330de5 0x18b20c1c01f0306 0x2c6c06c8c0b0e1a 0x60e0478183003e) (w 0x2af411dc6d91bcd 0x60e0478183003e 0x2c6c24c837f14b9 0x1a1c1e680f50c7e)))) (q (q (q (w 0x13d473040f5803e 0x1a1c390875d172e 0x35342e187e88697 0x16442d284e31182) (w 0x344c10a871717ba 0x1a1c3ae82910c82 0x3d41ca834b0e42 0x23c00f862f0306)) (q (w 0x84468e8c4e8307 0x1a1c1a5cdff0c82 0x12840de4543803e 0x1c6438f872a837b) (w 0x16f2316c543003e 0x1a1c31685a50f86 0x26c42a1872b003e 0x33e438b462d803e))) (q (q (w 0x1a1c39085a512a2 0x1c4c605877a8c77 0x55a335c6870e2e 0x16b428041578052) (w 0x55c31d866b8cd6 0x18b439082890d86 0x7c34381830c4e 0x18b66e9852c8307)) (q (w 0x31f42b2863b9c3a 0x150c04c801f0d0e 0x34fa379c183078a 0x14dc0ad4713840a) (w 0x35c03b85270216 0x3c389802d0ec3 0x6540de803b078a 0x1bcc2d685af0522))))))))) (q (q (q (q (q (q (q (q (w 0x1c7c0c180990c4e 0x1c640478543073a 0x2e9c31d4195803e 0x7c3438c7d0aca) (w 0x150c35b81830132 0x1c4c1028a2a8c77 0x1dc29646b98d72 0xec00786b9005a)) (q (w 0x1c3c14881bd174e 0x18bc31d85ad0b5e 0x1adc2a1839d032a 0x23c00f86870e32) (w 0x16f20cac1830132 0x7c0ca81570d0e 0x1b0c13f803a8a87 0x2c6a2dec62f0a02))) (q (q (w 0x6f400781eb0ec2 0x2642de8291073a 0x16942d681570d0e 0x60c0ca85430b5e) (w 0x1bc41a5801f011e 0x23e00f8687032a 0x1b0a0cac62d0ac9 0x1a1c317866b0512)) (q (w 0x14920f5c01f0e42 0x7ac01d8bdd08fa 0x55c48881950b4a 0x1c843ae81830132) (w 0x3d400f8687011e 0x2a44007408f811e 0x55e488803a81eb 0x32a20c1c1510bc1)))) (q (q (q (w 0x38920f5c35705f2 0x1c5a1a5c8c1011e 0xdc01c869307ca 0xd2e378834a88fb) (w 0x23022a1c6950075 0x86447445bd8c9a 0x221c1b68a6e8433 0x7c38c85bc8c5b)) (q (w 0x323a047c08f1176 0x23c1a5463b8526 0x22ec4d885bc811f 0x150e34985428697) (w 0xe9c38b45bd8e2e 0x1ade09281948cd7 0x214a047c08f117d 0x1bce40f86b985e2))) (q (q (w 0xea387c5811151 0x15942f087138236 0x1a541ea87168ec3 0x1e361eb803a8ef7) (w 0x15944b084991c39 0xa0c204478f98fa 0x1eee0478b448f6f 0x23023eec31b19fd)) (q (w 0x8cc1d047bb8f76 0x13642b143a18c82 0x38fc722800e8fcb 0x20de68685628fd3) (w 0x8a2187c191061d 0x7a41cc5630932 0xea443f48958db2 0x21ac3ec886b10a6))))) (q (q (q (q (w 0x20e43dd88951416 0x340c11447d98f76 0x7c49e87d89073 0x40c01647bb8f76) (w 0x19a445e47d98472 0x192445e46699172 0x23c3dd8d82912b 0x22ae32488888f77)) (q (w 0x23a6468813f1011 0x24ca1c1c0690705 0x19dc45048f589fa 0x340442448a19132) (w 0x186630c88c29203 0x206c44c8af3109d 0x24862188b5e921f 0xabe1dd82ef055d))) (q (q (w 0x2546304867d123d 0x25444b3c44b123d 0x292c40f85e70342 0x22dc3308b790cc6) (w 0x21ac31188930c4a 0x5c400749518f76 0xafc0bc893492d7 0x31b4094840c92f7)) (q (w 0x26060a9853f0182 0x207c42982af1001 0x24cc36a8981130f 0x2646398801d063e) (w 0x7860a9853f03c1 0x20ea4cbc2fb13a1 0x78440f88011652 0x4a474541e18c4a)))) (q (q (q (w 0x14fc06085e318da 0x189400e832b02a6 0x7824d9c7310c46 0x188c3e186251322) (w 0x214a0f0c86b0f76 0x78440f887f0f4e 0x189415d89510daa 0x20ea0f0c86b0f76)) (q (w 0x1f2640f887f0f92 0x1fc19285390239 0x230c0f088c0823b 0x78645c87bb0da2) (w 0x254640382ef1885 0x14924c8c6d50f75 0x7846cb49cd8a62 0x275601b8e5283c3))) (q (q (w 0x1fda3f6c2e30fd9 0x25ba4f2c2e305f6 0x268445e496f8e52 0x21ac3368a1c93eb) (w 0x27d40f04a199186 0x25bc50c49f58f76 0x1eec4c889f51172 0x28624facdf303c2)) (q (w 0x189445c88bd1a22 0x26440f087bb13ea 0x1c9e39386f09323 0x1b443dd81e11322) (w 0xd8c4e841e18f76 0x1b3449382c08f77 0x374c092840c924f 0x2124c8c2c10162)))))) (q (q (q (q (q (w 0x1a92042c0530202 0x124435e86c704ae 0x24cc24c84fb0203 0x27d62a280850582) (w 0x24cc24c84b70201 0x15942b189f51322 0x1ccc0f0831f0dd2 0x20ec4f0886a8203)) (q (w 0xb1c0808d4d1182 0x1f62080c8c11a9a 0x21416082c31b96 0x1f6617b8134858f) (w 0x40646081011689 0x4022e3c5c711ad 0x2a2c09a41018da2 0x37b44c688110ff6))) (q (q (w 0xb8417287fa931b 0x213454587d89323 0x26344c888630fee 0x14fc50586d11076) (w 0x15923fbc7310dd2 0x1ba429f87f7058e 0x4040f088a30e62 0x175c20842c78daa)) (q (w 0x724130825f0d8a 0xa240fa81f702e2 0x214c157881e84bf 0x1b444c388c2855f) (w 0x14fc29d801b04be 0x78408087310dd2 0x238c1dd89508baf 0x97c2eb882510b2)))) (q (q (q (w 0x1b4429f853b0036 0x4040f087310dd2 0x65c52184128baf 0xa240fa81f702e2) (w 0x25464cb881e8fef 0xb1e16386d50bad 0x21aa17dc2fb1849 0xc8c41d42c7858e)) (q (w 0x1b4446182af0fb2 0x200443f88530752 0x1cc427f85da855f 0xc9419687c88baf) (w 0xb1c43f835d055e 0xabe36a886b1172 0x1eee41d87bb103d 0x205c3fc82fb10cd))) (q (q (w 0xcac50587bb1066 0xc5c670831f0652 0xb1c16f88a3055e 0x117a080c1010e62) (w 0xe7c23f842509aa 0x4060808d96855f 0xb1e39a853f15d1 0x230218bc53b0bad)) (q (w 0x47c0ad41018202 0x30e4322410b8216 0xcb437444d59cc6 0x1f2617081348f77) (w 0x205e29f83250dd1 0x33d23ddc53f0f75 0x1df406749878a82 0x26464d08100931b))))) (q (q (q (q (w 0x15042b18ccd055d 0x21ac1b98dbc855f 0x34444c886d5132f 0x40608082230da2) (w 0x24124c8c04103fd 0x300c30549e18cde 0x69430549f58ce2 0x4dc2e241a58ce2)) (q (w 0x19bc22687429433 0x5fc32c8b4b0eae 0x1a403089f51a42 0x2cdc14a83570566) (w 0x330a226c99305f2 0x6943a149f5864e 0x287648e8757120a 0x343a211c4230945))) (q (q (w 0x136c22c44a38072 0x28ae186898488b3 0x1dea47cc2a711f1 0xcdc1b9477b8e42) (w 0x28d61898d7486e7 0x390a1a0c5ab0681 0xa0c0244a3d852a 0x3d634e80f48093)) (q (w 0x6aa4d2c2931349 0x17cc0d241ab8ba6 0x290e3998ce0834b 0xb1a2e9c5d319d5) (w 0x244472249b39366 0x299629b8c3e948f 0x35823fbc7370fed 0x141c6a04a6f85ee)))) (q (q (q (w 0x291e06e8a469517 0x1d62532c01714c9 0x160c28d47598cf6 0x40445f406980d2) (w 0x14f427f8a66954b 0x2af631286be94cf 0x164436886d51435 0x5fc56f4a1b954a)) (q (w 0x2b3617089df0566 0x16dc09581211461 0x150400b86291552 0xe5472f88c08243) (w 0xcac2a08be29463 0x2ba666b887695bf 0x1b4446189d91179 0x2a942c88a1b1462))) (q (q (w 0x4b45204a1b9172 0xca41448a6b0b6e 0x9fc55e4a318e66 0x188c27f897e9483) (w 0x2aec461497f8e62 0xca43fb8c2094d7 0x25fc00d89510fef 0xa54153803b1002)) (q (w 0x2544400497f86c6 0xd8c14a897f0c4a 0xa041e78c3692a3 0x304049803b010e) (w 0x189400e8c6d0186 0x54c195853f15be 0x319a043c735058e 0x13fc61080c38032))))))) (q (q (q (q (q (q (w 0x21c4a8497f8a76 0x16445a282a714d6 0x23042d385a30b4a 0x2eda4a8caa51436) (w 0x1b541974aa58a76 0x1c9c4a8432f8dd2 0x1ba24a8c86b1436 0x249a50dc3290c52)) (q (w 0x230a4e4c6cf1392 0x230a55dc59112fa 0x4043688591156a 0x1aa55ac86b0daa) (w 0x22fa55ec13f027a 0x94c0e44ab5956a 0x29aa129c1f703e6 0x29ae08085a50b22))) (q (q (w 0x13fc3748c5918cd 0x188c584c7310a76 0x29ae535886a961b 0x1afa587c53f18d9) (w 0x6ac20989330f86 0xec31882810d16 0x1cd42d385911186 0x4042d185a5063e)) (q (w 0x18c471388e28c63 0x40436a85a50b22 0x1f0e71a88608c63 0x18c44b788c313d2) (w 0x40436a85a50b22 0x2c4e1c182b08c63 0x7a23e4c3b10f91 0x268441d88c11a9a)))) (q (q (q (w 0x3d4250864683d3 0x111207ac69d0422 0x16bc6f884458942 0x2c5606f81dd006a) (w 0x3d607a80e117d5 0xaba1f0c3e11629 0x2472090c6290242 0xfbc35742a5854a)) (q (w 0x276446143ef8e0a 0xfda4ecc8bd1172 0x4841d9880105ee 0x1abc2e0865b154e) (w 0x22e433686591882 0x230c2cc859b117a 0x18a41574121916e 0x200417b86ac855f))) (q (q (w 0x160c1b585cb055e 0x164445e8121027a 0x48645b889313b2 0x48440f89d715c1) (w 0x1b44461866d1146 0x4860f488bd1172 0x3102157c3ef0b91 0x166c2cc89050e8a)) (q (w 0x196c357826b055e 0x19b409084ed0cb2 0x22e445b88c3117a 0x21fc45181e90da2) (w 0x2ecc10b41219076 0x64c11c8c7683d3 0xf8401d42af95ea 0xe122c1c0f507df))))) (q (q (q (q (w 0xec06f8351136a 0x84c38686410d12 0x1ab614f874a8b83 0x2ed23a2c92302bd) (w 0xec438089790cfe 0x22e445b86610cc6 0x32b446086d510a6 0x21fc09086df156a)) (q (w 0x268444a41219186 0x1b4409048959176 0x189451887a88243 0x25ee2f3897a8f53) (w 0x2ad46cb8729146d 0x442394c1210dbe 0x1ea440f818505c6 0x2ad436a88530526))) (q (q (w 0x22e42f388a30dbe 0x230471281210e52 0x26d60908729072a 0xabc0078af51231) (w 0x389453d85c10f52 0xe5446089b51076 0x48436f8ab50e52 0x8e40cc41218da2)) (q (w 0x1be425e8d368333 0xb841748812855f 0x121425d850485c3 0x79c38142e9890e) (w 0x193410c41c18382 0x10c44e242198dde 0x2742282c8b1113e 0x275c42747298526)))) (q (q (q (w 0x1ea644b88a11036 0x1b1c35e82570515 0x77e0ef83509027 0x9fc40dc1b703e9) (w 0x246667788469143 0x111601a80370889 0x37c49181dd001d 0x37c61d4445888a)) (q (w 0x271608783f4936b 0x23fa4e8cc7d001d 0x274401d86e70472 0x37c4918e6d189e) (w 0x7da47fc1210aca 0x23fc6be49d18036 0x1b5455d81210e4e 0x1cd4195898091ff))) (q (q (w 0xcac0a98b0e9303 0x1cd451b8d9693b3 0x2ba2518c12111fe 0x29ac41d863112de) (w 0x48436f8a3112a2 0x834101815e946f 0x272c2b2415f9246 0x1f6440042038bc2)) (q (w 0x20c2106c87f1076 0x1f66430884d026a 0x80a553c9b50241 0x1eec553803b09ee) (w 0x48451b87310c4a 0x7c406c847a954f 0x9745ea8353069a 0x189452080350072)))))) (q (q (q (q (q (w 0x6c4d1847b84fe 0x48439886250f76 0x290255dca37154e 0x1cc436a8abb17da) (w 0x28dc55380350242 0x6c40c887449483 0x290419181f503ee 0x1eec00d8aa704fe)) (q (w 0x48451b87310c4a 0x268c398847a8363 0x230c10688c088f7 0xec00d847b074e) (w 0x1eec0d885a30b4e 0x4844d187310c4a 0x984362420d946e 0xc8c37481f50b9a))) (q (q (w 0x169c01d827f041a 0x1eec00d81b10b46 0x28dc09087310c4a 0xdc22286a48363) (w 0x8bc11b834c841b 0xbec40742378516 0x22c444f8847105a 0x80c29f85da888b)) (q (w 0xdb417087288407 0x223c4318849105e 0x1a96398820288f7 0x1a9427b89b50075) (w 0x1ca60908a370d6a 0x22c654887b9001d 0x2906016827b0d7d 0x13f4398856501b2)))) (q (q (q (w 0x1f62553c1210d4a 0x1f66426883119b6 0x28da55dc2550d7d 0x2132553c729154e) (w 0x221440c888715e6 0x34252856295e7 0xe40af8265038a 0x13f46e688b10daa)) (q (w 0x48449186a50d76 0xe422e81b1146e 0x21020e2caa70e52 0x1984170895705a2) (w 0x228c57986630c9a 0x141423d87d90c82 0x7141d383d904b6 0x6c451b81211346))) (q (q (w 0x70423d41c58e52 0x268c5e886d50a0a 0x1ca40d88a370242 0x11ea0e2c1c50b22) (w 0x1a2c36a85051c12 0x28dc09089a3038a 0x3a420e2c7290362 0xd3406c80e115ea)) (q (w 0x70454440e1869e 0x16445e882d19182 0x3841c284fd0d4a 0x1b546a780e18242) (w 0x1ca40e281b10e62 0xb8651b81211346 0x281c3d489351145 0xe141dc8e0502f2))))) (q (q (q (q (w 0x96c38682e109fa 0x1b5439489a301c2 0x48451b81b1038a 0x80c2c882d081c3) (w 0x98c1a6838509fa 0x1b54070868b04ba 0x268c3988729038a 0x3082070ca370242)) (q (w 0x6c6398832904be 0x18943fb87bb0035 0x13dc35e41c58e62 0x248c04d8a270076) (w 0x1cc416386d50d6a 0x169c4ec42038242 0x74c016425b9366 0xffc04c85e102a2))) (q (q (w 0x225a0e9c4f70e62 0x74c01d425d921e 0x1ad4491809b144e 0x7410186d504b6) (w 0x28dc09080e1038a 0x8343f2803a8137 0x26e090809b0d6a 0x992101c92104b9)) (q (w 0x80c461420d83f2 0x228c2228bd10407 0xd404389a30daa 0x26c09081c50072) (w 0x80a12dca3701c2 0x1b54451825b0d16 0xd404381c5088a 0x268c070809b0072)))) (q (q (q (w 0x1782043ca370242 0x13dc2d186c50802 0x228c101868903a6 0x714282803b0d6a) (w 0x21c1e583c70792 0x28dc09089a30e62 0x54c042408781c2 0x26e1bd890d081a)) (q (w 0xb1c4c086250039 0x2bd431281b0838b 0x71400d808506a2 0xc7c160809b078e) (w 0x3840438a7b06f6 0x2160908a370e62 0x29ac41d863110d5 0x48436f808512a2))) (q (q (w 0xcbc05c8aa4810b 0x188c0f286c6810f 0xc5c2d18c67010e 0x188c39886e909fe) (w 0x484042853b11fe 0x2c242d185d6810f 0x14ec47f8623010e 0x30a043c121010a)) (q (w 0x1cd429d8a1b058e 0x168c27985da8137 0x25fc2d18a428187 0x21c5188adf0c46) (w 0x2ba2043c121010a 0x168c4b78b0d0c62 0x25440808a6b1076 0x48436f8085010e)))))))) (q (q (q (q (q (q (w 0x1cc431287ba810b 0x2163688084810f 0x212070c02914ed 0x7a41a941018da6) (w 0x22341d888608243 0x7165a986468363 0x235c4078b5d108d 0x21ca0e9c877111a)) (q (w 0x202c42e88d316fe 0x21841d481d283cb 0x9dc13241d390ee 0x2ee417441e9840a) (w 0x23bc0f288888407 0x74e0e9888c83cb 0x96e473864d11e5 0x27e212ec5010d81))) (q (q (w 0x1934316425f828e 0x996639852484c7 0x76e460826303b5 0x98e42b8a111105) (w 0x21d442f87ed1089 0x35f213bc8f31056 0x324441d42d18de2 0xb8645f885311f6)) (q (w 0x21fa168c70905a1 0x22fc435883b03d6 0xa8a18bc60f03d7 0x230441d887f0526) (w 0xe8c20842a391f6 0x2554470432f881a 0xa1436043b9910a 0xb461a582d087ff)))) (q (q (q (w 0x1a5439082810d7d 0x28ec17044018076 0x57c63083df0db2 0x14b40ca805907be) (w 0x158c50180350da2 0x214a170c03905a2 0xb846be42a38546 0x38413d825c85c3)) (q (w 0x3640af834d074a 0x65434a803907be 0x280c01a85650c1e 0x26c416885630072) (w 0xb8436b86d1011e 0x57e49e8d7c81c3 0x38616880e10ef6 0x34da12ec3490df1))) (q (q (w 0x974385834d125a 0x3842b2856301be 0xc5a12ec2d10de2 0xb442b1825d16a6) (w 0x183c151425d8da2 0xb442b186d916a6 0x57c12ec25d0da2 0xd340cc81c682bf)) (q (w 0x126c016820707fe 0x23c01d8491099e 0x37c06c89230dae 0x1b4416885630aca) (w 0xa1438586c48333 0x1244267802d03b6 0x150c36c81990076 0x37c06c86d7011e))))) (q (q (q (q (w 0xb442b180e10aca 0x1b440af89b10c1e 0x1c841e685bc8333 0x158c06f8b530332) (w 0x6660af82d10aca 0x34c3c280b7065d 0x1c4c0ca852d0a4a 0x26c42b287170d26)) (q (w 0x1b4430786b70e42 0x9745a982d10aca 0x38416885630332 0x138c4de40d382be) (w 0xa140c881f681c3 0x1b4406988be82bf 0x34c61982ba81a7 0x6662998aea81a7))) (q (q (w 0x11946238e690565 0x13b459b83a906ae 0x22f4435883b134a 0x282c42988b710fe) (w 0x3d401d41db91f6 0x9762d785ad040f 0x21bc1dc86d910b1 0x1a7401d42a391ba)) (q (w 0x1cc03e8a7e85a3 0xce424c82d10a5a 0x11743dc85af04ba 0x1ce06986d70b5a) (w 0x219c4aa86d9109d 0xb8644d889f10f6 0x1b442d280730959 0x10a436c81da80e7)))) (q (q (q (w 0x34c12e82a305c2 0x1cc72585a50dae 0x16b410380d280e7 0x11046f341db8b5e) (w 0xb8603f8dd68547 0xb842a587db0c3d 0x1c4442989030546 0x34c72581db0db2)) (q (w 0x1b44039860f0dae 0x1ce36888bf0b4a 0x1b020edc2650a59 0x76c007426584a2) (w 0x16bc22e87b90522 0x169403986d70da2 0x11920edc0d30b5a 0x247448284e50896))) (q (q (w 0x264c17c822b166e 0x2bdc435883b16f2 0x224c43f823d116e 0x97445c88c10076) (w 0x1b5c4d885af0b22 0x34c2d685a500e6 0x34a151c1db0852 0xc0c11d4317837a)) (q (w 0x14a42a582e1103e 0x974148800f00f2 0x26c40ed82a3062e 0x34c2d786d700e6) (w 0x1ce43f85a50da2 0x10fc32184bb04c9 0x1cc45f41db96a6 0x1b5c45c40738da2)))))) (q (q (q (q (w 0x1cc49e8d968477 0x974047840084bb 0x1b4436b85af0b5a 0x38640ca407380e6) (w 0x159424c87e884bb 0xd401c8c7d0ac6 0x99603980d30d3a 0x1d0438b8a6d1b81)) (q (w 0x34c0398c4f0c22 0x1a6c1f742a38da2 0x99606982650546 0x9941e6837d14b9) (w 0x1cc0698c4f0056 0xa8e3838e1c84cb 0x31f42b1825d0932 0x1cc06986f10aca))) (q (q (w 0x21bc1dc885885c3 0xb846cb431791ba 0x8fc4b3426584ca 0x179c51086590c12) (w 0x8fe2768e6717ea 0x34c03986870a2d 0xb84039825c85c3 0x1a1c039878f04ca)) (q (w 0x81a132c0d304ca 0x1cc12e80d31222 0x824383864085c3 0x20dc06e8761001e) (w 0x31f42b282e1006a 0x1cc2b184990a06 0x37606982651222 0x1a1c3c7851704b9)))) (q (q (q (w 0x1ce03980d301ba 0x34e1ea869d0e2d 0x109a06ec5370a4d 0x12ac2e1425d88aa) (w 0xc645a342658962 0xc661938a7485c3 0x360a19cc2e100e5 0xe962d785ad040e)) (q (w 0x16b472c80771c51 0x38cc24c84a10b5e 0x360c34e83a50a5a 0x128472c40779a3a) (w 0x1dc19c43a58c7e 0xd407a80e28673 0xc5e51083168773 0x8a46498667117e))) (q (q (w 0x71c0bb8e810336 0x1b5c0c782090db2 0xb41dc8d65001e 0x126419c8bc119be) (w 0x244463e85630aca 0x1de03b8d830da2 0x396219cc91107dd 0x16bc2d682d10872)) (w 0xb460398d8300ee 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220456510832658),(15,1144050660432199899),(17,986394983572717723),(18,224855228514332),(25,222656339492894),(36,7121258459103539544200),(38,10404224894390134603803),(40,106663500767381),(42,12215083159),(49,4611938249146934468633),(52,436895898602479645),(57,140202431127752),(59,1148549861073395908),(66,136904634491092),(67,1121528813467279513),(69,1008898684031033397),(71,1117025214377279707),(76,15638159557),(77,616564265748172723577484288193),(81,954852741670437013),(82,53331481862169),(97,9445746396066469241033),(105,9445881512851785916591),(110,959377234703098004),(112,1085495065357181009),(117,3542202753600092225566),(122,1148547112294113455),(123,6166129846188831387078019269328925),(128,16711901396),(133,554655173086694864564186710164),(135,8523096095),(136,3615944675205281366052),(139,959373384130699413),(142,75263491403740715653734536),(144,8633932013241286017178),(154,4686035980413936533557),(157,4611978784842518552624),(162,77378779596215884910551200),(167,8634062623128440471701),(171,1148547112294006942),(175,72846340749793457857699976),(176,842274297536159913),(178,22971509263769393049149468),(182,163833876693035),(186,102266125508775),(189,113262651236539),(192,18611159567476680676047782345984671769),(193,9445746397715199697053),(202,8191340774156578275486),(203,103915929772194),(204,9445746397715535241369),(207,12027741046407094935587),(208,69825900961833),(210,62129319567395),(213,72846451614928575923609761),(216,9298023804342151118911),(222,15772377283),(223,8633941017688607113310),(224,8634112159975696490590),(225,7084387493899240202298),(226,1071985917353828522),(227,77077507286426321207722147),(230,8670897559533371244698),(233,623989486730117571685739855996),(237,596759038692835022658696921263),(238,1058450378587398298),(239,103366643802266),(240,1049465171914481850),(242,623994323614014674716771680368),(243,8486367065098930667583),(244,71939757092565227463319718),(245,9150544435045593465012),(254,1342131516721160231),(255,737844302162181460226912567322),(257,4868352778576129060271875627196552),(259,9408897943914652590238),(262,8781505959783715618859),(263,1153054010724966576),(268,9298212978621949124668),(269,9445818464105330499755),(273,2039934),(274,2398355983549021437997),(275,11216124833512066236456),(276,16980213941),(282,9372026982563074130122),(283,7084405511049885106344),(285,2089062),(287,34156213151733583119106076),(288,571987942156083236),(290,46734747664413),(292,1144037462735388731),(293,3136320327037581959197),(297,574473698252265855907775398024),(300,869295345141883030),(301,138555110015096),(302,1040442578087477443),(303,58337681405927365620785305),(305,67706930267851450950811686),(306,53332622811205),(308,1787965339506991138),(310,8670956115125022998715),(312,1080956278068961333),(313,752701396206807393104721936416),(315,76171477058551796274102392),(316,117111478722713),(326,1080961229026295973),(327,1080969476370210990),(328,1085496717510729886),(336,37781736065328029788094490),(337,636378257884642009033127223451),(338,118780540859862767351898156),(343,1139525068491620539),(349,2064618),(355,1121523865665151129),(358,571987942693027871),(359,2066283061725517602838),(360,9408920464112685326482),(368,8191340774156913901748),(372,594281344819634416248291901576),(381,382846104058011673),(384,83419017873729301931819029),(391,846777347407716521),(395,5111761500859396944701735287242790),(396,65289410719595254227607702),(407,5192920838652308857113610638590108),(408,41210124826677110246065858751696650388),(412,1148547112294113454),(413,554655172902200368687913189402),(416,9408852888124015198361),(421,17114734826),(431,10182981076687983411221),(432,12483723315),(434,77379554463061318086918296),(441,1144019870682701883),(443,22971952030670855738851356),(444,37479504601416623416770588),(448,8634112159975964926046),(449,382843905034723349),(450,112162871140533),(457,139101912703165),(458,16980517057),(459,139101912670389),(462,1135012671898730676),(463,14228742341),(464,76171108344352201986490524),(465,9298010295745849467036),(466,8781708645408527597714),(475,1765453939111059511),(482,8892389109851255054537),(494,1121524415421202592),(496,9408897943914652590239),(497,8633941001195530043449),(508,7859218298442515480729),(523,8892389092256921264297),(526,118478899786350507477139534),(529,119860593516741),(533,4899495972),(534,117111478526105),(545,864791195288543289),(550,2454451367624186471050790390161461),(556,122608969900226),(565,8855301946572114747451),(570,1058456975791579291),(571,1116985074618114085),(574,633902378027445689815859151030),(582,8892344075503443386521),(593,932356736383549611),(609,101167217778845),(616,71938096854073946102120617),(618,129206173778085),(628,698093680531562549),(650,138554573111398),(675,74961665934849711573115017),(680,38386826277023841251713074),(691,614091105568215146606508966081),(705,1148547112294269115),(706,123709353992393),(710,29017651170518961221894172),(720,16980213953),(728,139653010940122),(730,58337459986447837324140680),(735,8670888555083097137327),(736,8892389109849510027427),(739,138554573062240),(744,633893310419657238951633584304),(745,8892402623949342900385),(759,60480321019942),(762,58829979541554),(775,9150593983987880329397),(776,16980074669),(780,139653681111143),(796,90069069184355891866329122),(797,7859195713916340985909),(820,131956831281259),(821,1153061708313116735),(832,7527118359970660556956),(840,959372836052836505),(847,105561639862327),(848,441390150434840597),(853,9334561469082183909432),(854,1787965339641208866),(860,100063678767145),(883,129205234262191),(889,100066833408057),(891,102262970744897),(903,8486457105753718923357),(910,140204712665269),(914,33852911673072115048087580),(915,16980582625),(917,1135030265628328122),(918,50583239548948),(929,213859441066002),(930,999919526350258338),(931,216058464321554),(932,26374594578),(933,218257487577106),(934,220457182003228),(935,224855362748446),(938,3252489),(939,213310356422684),(940,38388006958741292705030174),(941,217708402933788),(942,9445881514500852031647),(943,222656205258780),(945,213860246470686),(946,9445602264933326889115),(947,217708537167902),(948,3186967),(949,3186987),(950,72844901930781155104465056),(952,9372085536505726763200),(953,3252501),(955,3219755),(956,3252503),(957,1148550411030372527),(958,3186971),(959,3219739),(962,98966449619093),(963,418867204697006109),(965,3318049),(966,1148531167630713006),(967,1071985918830403743),(969,1058415735782989877),(971,3219787),(972,864793395251372142),(979,463906499706937385),(985,698225990808482368784529850389),(986,23576414949485369715179550),(987,58337681405931763935813792),(990,3252549),(991,3187015),(993,138554572718134),(995,3187019),(996,572025876515315765),(1002,102815746965567),(1003,191869879681052),(1006,918840439003750548),(1007,828761848514101396),(1008,72846082585455016682102953),(1011,3187055),(1015,130857655738541),(1016,55012766377005623722573878),(1033,77380144830929270830629032),(1035,9445854489604955480217),(1037,70124486763723117825433736),(1051,8670983146620136554655),(1052,1139541563380818101),(1098,16980582634),(1102,918840439003775129),(1104,72846340749794557503545480),(1109,131954281111616),(1140,8634085116382598930465),(1141,68725986828317),(1146,8892344068356080902325),(1148,1116998272918429749),(1149,864791196093849657),(1150,139101912653980),(1152,9371999958213174616116),(1153,130857655902403),(1154,215509513912350),(1155,2877989338365145890834),(1156,31132717844420014532444178),(1157,69826370822199),(1158,869299194237984922),(1160,140203504918735),(1161,3136257270044453732370),(1162,864791194214801465),(1163,210472778704296257388619669522),(1164,138554572701748),(1165,167680623869980),(1166,216059135492124),(1167,2878034374362090684444),(1170,986391685037809818),(1171,6936804533558204604467),(1172,972894624077348885),(1173,60480320782378),(1175,1076469725167837367),(1176,132507192058014),(1177,112163139592373),(1178,53881774612516),(1179,128658296528958),(1180,562982392772861988),(1181,58830784970802),(1182,17114833089),(1183,6912770084),(1184,495452590436900937),(1185,68725987041340),(1186,69826572509246),(1187,77380144655277889508679840),(1188,69825498669118),(1189,1148524020402397338),(1190,14966317118),(1191,68725651284027),(1193,77380144655278989221634208),(1195,8523472958),(1196,9371950397727291392174),(1197,118761551667401),(1198,14966317166),(1199,21104029974469335514477812982061695000),(1200,14698496159),(1201,113262516822174),(1202,572010485164761120),(1204,6912786470),(1205,106663836426386),(1206,69825901346895),(1208,4464494909193460293657),(1209,508960090515644448),(1210,562984042241630234),(1211,869297544769216676),(1212,69825297129527),(1213,6936804533558942801993),(1214,76775645018617812804952158),(1217,50583239729188),(1218,1139516820946329748),(1219,9187383865151929393300),(1220,68010047216050380687458440),(1221,33854018603831621241389086),(1222,14351972229807048187922),(1223,68725651284021),(1224,6044420523312590522178867751460883),(1225,544971292999589924),(1226,92367097372725),(1227,76775645018617813073838207),(1228,817073675336435017756311044138),(1229,29319329160039565072105505),(1230,292763114783580182),(1231,4685765759488022167590),(1232,16980582641),(1233,16980517089),(1235,959370086870974617),(1236,77378373745326066475860128),(1237,69826169856038),(1238,292766415130648598),(1239,69826169856070),(1240,17114833137),(1242,123709756498079),(1243,2072637),(1244,12818833502),(1245,64080005230591513277464722),(1247,50583239802953),(1248,436900847075991577),(1249,252230719546662932),(1250,4685765762786892644383),(1251,270246767524913172),(1252,55617265986631460559954002),(1253,105563922063512),(1254,136904298897604),(1255,60480052191267),(1256,70125077064037075755761816),(1257,508960090515800137),(1258,1144046262788341919),(1259,60480052191273),(1260,75263934175138629668774024),(1261,65289853013548929068187689),(1262,9335011876332646129820),(1263,292766964819337252),(1264,14462756321575989264414),(1265,9372026982563074236618),(1266,819738698890780713),(1267,1135006073419169829),(1268,69825297080375),(1269,69826169856094),(1270,58829375422499),(1271,69826370871355),(1272,6912884786),(1273,12818833518),(1274,70125113998057619821199513),(1275,508960089911664710),(1277,15771975791),(1278,544969643463712790),(1279,68725987065885),(1280,270248416993779748),(1281,128656686538949),(1282,53881573171253),(1283,15705358435),(1284,2089080),(1285,102266796671027),(1286,7084401006900703273116),(1287,2398342472750273544230),(1288,292766415130648614),(1289,9445881516149381390512),(1290,9371950397727291424942),(1291,923343489412317364),(1292,436900847075991583),(1293,9445854480807251943593),(1294,18777434771310937384439321413005049874),(1295,571990141984759834),(1296,7382818854),(1297,72846562326919315621159088),(1298,131955623436372),(1300,123156108107928),(1301,1139516820879220884),(1302,1058450378654703779),(1303,69826371133531),(1305,60755311598650549368701076),(1306,9445602261084432310432),(1308,1153058407294771353),(1310,562982392571445274),(1311,252231819058356271),(1312,77380144857964063539716252),(1314,981901275388715101),(1315,9408897943914518110355),(1316,562980743304069149),(1317,69825498406943),(1318,69825498374175),(1319,571987942693027887),(1320,68725651185693),(1321,68725986730013),(1322,26374807580),(1323,1071985917823385756),(1324,562980743303954461),(1325,1058450378654703789),(1327,132507192090782),(1328,29319255323512129057988617),(1329,65289410679062857581273236),(1330,4543787174429467893747834472808596),(1331,72846340934452039373889689),(1332,129208120205519),(1334,130857656082639),(1335,752705326396335277715820445721),(1336,129207516225743),(1337,69826572542014),(1340,3578961118364319522841),(1342,1080992568865447998),(1344,918840439406518426),(1345,16108044413),(1346,864793395251372126),(1347,562984042241630250),(1348,139653681234045),(1349,562999986905235482),(1350,126458804101314),(1351,122607761555607),(1352,130857655820451),(1353,14647093112288856678418),(1354,131403384914083),(1355,8486367067297819705436),(1356,4464440855001540362265),(1357,128655075287094),(1358,819747501359702073),(1359,959372835851509917),(1360,8892402619549820166320),(1361,22971509232241996432949276),(1362,9445854494552757969056),(1364,8560293671679284551816),(1365,9150593986731625611357),(1366,1071985917487866029),(1367,279255616248537126),(1368,139653010899039),(1369,9297915686061095739445),(1370,1035948325047058552),(1371,819754099503210553),(1372,752701396169895883961522225160),(1373,9445818464106941243567),(1374,83419460514522278003908626),(1375,1906771832616264286537480967405586),(1376,23576414872910430543773720),(1377,15973834827),(1378,1884259),(1379,15435710514),(1380,126458065084500),(1381,50583239802957),(1382,13958232755725798699512176204006490130),(1383,136903828127798),(1384,2039910),(1385,136903762026520),(1386,9187487407804271468585),(1387,2251540603391880423469506143387666),(1388,58829375496247),(1389,25390246315180194898550802),(1390,27505866598602031528951835),(1391,1121528811856863385),(1392,2039862),(1393,38386272807148185243189276),(1394,563016477834649641),(1395,571989592027619350),(1396,138554572750906),(1398,53332421550100),(1399,252230718942658568),(1400,508967236401635369),(1402,11476992165),(1404,436900847008981065),(1405,633898146676441593118957748316),(1406,2398342472750139326484),(1407,123709353959620),(1408,213313645019164),(1409,53882177216562),(1410,69825297129531),(1411,4575296991717451202588),(1413,14497259541),(1416,218259165700130),(1417,25692219587739809405616149),(1419,213860716535842),(1420,436899197338689561),(1422,116555078336566),(1424,1769967986112372780),(1425,50033483989069),(1426,128657827389637),(1427,69825901322319),(1429,9740241199025571037208),(1430,810733705035440277),(1431,572025879736836155),(1432,2693476862731758125081),(1433,3136239257296285614109),(1434,130857655820461),(1436,130857655705763),(1437,1917027),(1438,8191340691134322532402),(1440,69825498677327),(1441,46734747705364),(1442,1966205),(1443,8191340774156578226328),(1444,50583239565331),(1445,1967604204936899590316472741904412),(1446,240186060172929849473211006996),(1447,130857655926981),(1449,13624737989),(1450,270246767524782099),(1451,118761551651016),(1452,9371810782839703584831),(1454,3578961118364252413977),(1456,499930348118155272),(1457,216059739791394),(1458,181974409265182),(1459,68725181423645),(1460,128654940856372),(1462,563003285439995957),(1464,68725181472797),(1466,572010484292198432),(1467,68723436593193),(1468,68725986779165),(1469,69826169856062),(1470,3578961118364319547417),(1472,123159329726664),(1473,216062424088604),(1474,38388006895683750760767516),(1475,7859159740101682217107),(1476,1765480878152605755),(1477,562984042241605677),(1478,131952670646312),(1479,846777897163497635),(1480,1342130966160039973),(1481,737844302235972945069583220773),(1482,15973834795),(1483,9445818464105330647213),(1484,423388948615307290),(1485,8892344072205176938656),(1486,69826371084367),(1487,481941791085076530),(1488,1765463285496799278),(1490,4612068856835065946137),(1492,5503361059),(1493,1148521271623344298),(1494,1139539911093215405),(1495,71032472549158379721228440),(1496,445889352217042980),(1497,104466155413658),(1498,314474552489445781036144640044),(1500,126457663250629),(1501,72846340934460285912662152),(1502,75264524574546076341141640),(1503,959370087072440473),(1504,117111143178397),(1505,14698537114),(1506,7822239241349198676025),(1507,3136257265096450080786),(1508,26106159122),(1509,50583239802930),(1510,28110661563311823107014692),(1511,445903097857089556),(1512,130857655820463),(1513,292764765661839405),(1514,131405465313438),(1517,4464494904794943995929),(1518,1148550410090848431),(1520,1751970081485447198),(1521,9187564034978299257016),(1523,4685905389768638054430),(1526,9372022455321329320094),(1527,495452590437032015),(1528,1058450378587496602),(1529,3578961118364051087389),(1531,68725584338964),(1532,68725584339004),(1533,50583239802947),(1534,1139513522209980564),(1535,831929559901820997195992203296),(1536,53881774465043),(1537,292766964886396967),(1540,873798943896707223),(1542,9445881505703953752254),(1544,3136275286093304504340),(1546,562999986905301060),(1547,69825095778335),(1548,68725584134173),(1549,68725584175133),(1550,292764765661798420),(1551,129208119943343),(1552,1121528812863496361),(1553,9187564039926101582008),(1555,633893007081312119729128022171),(1556,30789882634260),(1557,2804202359321729925138),(1558,16980385985),(1561,17114833121),(1562,544968543952085028),(1563,9445602264932790018197),(1566,4464548950739855573017),(1568,34155032438498081972142108),(1572,8043739782374401204373),(1573,54429852565557),(1574,8892344072204908503200),(1576,29319956425899265936031800),(1578,9445818456959444754633),(1579,5503336485),(1581,69826572410959),(1582,918837140670292132),(1583,129206173786275),(1585,9445818464106941259945),(1586,23576045938032805247467550),(1587,70126184012814281074090120),(1588,306275564543836180),(1589,118761551470745),(1590,65288783480752204265234568),(1592,562985691710423069),(1594,49515893021059882311932294552961187875),(1596,35738289111085),(1597,34155733495837676966182937),(1598,129207516225731),(1599,572019282264203323),(1601,69825901084719),(1602,69825901109295),(1604,68725181521949),(1605,837759151493054619),(1606,1917041),(1607,7859195713916340969522),(1610,572010485097439287),(1611,213312839712796),(1612,69825297129503),(1613,69825498456095),(1614,6510190624),(1615,116561924382917),(1616,878300893853974677),(1617,959372836119945369),(1618,16980123829),(1619,8523669551),(1621,117111478493332),(1622,16980074677),(1623,9445746397715199697055),(1624,9187564043775398912153),(1625,571992890495377446),(1627,959366237774971033),(1628,69825901371471),(1629,810737553594581141),(1632,72845197051658138817970329),(1635,574473699432992604957456220296),(1636,9298023808193998979221),(1638,131956429430987),(1640,1008926177526521949),(1641,7822284280644410130516),(1642,102265051635863),(1643,131953878605882),(1644,131954281259072),(1646,837768498012176421),(1649,2576143350272859847990536810676254),(1650,756688308402659385),(1651,1004412131129745566),(1652,70126220762172394527023240),(1654,864788446912536744),(1657,873787398823288983),(1659,101716705083529),(1660,140201558548671),(1661,9445818447612186329257),(1666,1085491219281576092),(1667,864779649745617045),(1669,999919527491109023),(1672,16980582593),(1674,1058456975590129826),(1675,1013427027838517396),(1678,140202699612334),(1679,1085494517682479270),(1681,31132976175410885589000222),(1682,2804193363119000944668),(1683,117111478493331),(1684,131407344656581),(1686,38387527320874626991898654),(1688,105564391546937),(1689,614082641869839596455638401188),(1690,869298094726373546),(1691,139101912670395),(1692,112163139592379),(1694,131956831412335),(1698,56826302738952798155849876),(1699,123709353566356),(1701,103912238227547),(1702,138553499222109),(1703,1153054009718202543),(1705,869298094726373530),(1706,9371954865034578108441),(1707,4611978786491785977888),(1710,1157548814259364036),(1711,117111142949015),(1715,70125519893996081396629640),(1716,6936804533563641110676),(1717,8560212598639050645640),(1718,14630428755),(1719,128657558904986),(1720,72846303896839356083912840),(1721,77378373727311667630825632),(1723,1071985918628692124),(1726,16913400042),(1728,16980213947),(1729,1966314),(1730,16108044476),(1731,7181205540),(1732,64080005230591513344573586),(1733,128658296840260),(1734,9372085536505726763195),(1736,69519950026403812748853411),(1738,2064497),(1739,2064624),(1740,1121499673456353443),(1742,74960263815616336570581018),(1743,918840439003709588),(1744,139654890078334),(1745,126452360896574),(1746,8892402623948336406704),(1749,869298094457921700),(1751,15772147887),(1757,122608030015637),(1760,140201558532283),(1764,8486340043503917580344),(1765,1135019818925662394),(1767,136355548995704),(1769,102265185853589),(1770,846776247090618516),(1774,8892402623949343236272),(1777,873787398487720084),(1778,138555110064248),(1779,8486367067301645451320),(1780,873803341943267476),(1781,9445881516151193452734),(1783,1058467972921016478),(1785,1144037463138140328),(1786,824258248618221716),(1787,4686017986905946644521),(1788,824258248953856148),(1789,64080005239605309669081234),(1796,1053968768857079935),(1797,1121502422705283220),(1798,864793395117137981),(1800,138554572800064),(1801,1085480772847411358),(1804,122060489162949),(1810,1917053),(1813,132506923622602),(1819,959373384130732181),(1820,7859231816388424515733),(1824,123709353599129),(1827,819738703185780789),(1828,131957100298294),(1832,1135039059976421468),(1834,38387195153366215794343964),(1837,77077691897995440988340370),(1838,9408897936767021465746),(1841,15772237999),(1842,614076294640320205283031974036),(1843,62129789599789),(1846,129207717552335),(1847,76775645059171102991540426),(1848,102263104741439),(1852,105565599555694),(1853,120410080534679),(1854,8486367067297953923135),(1855,9298167936026860560442),(1856,918840439003750564),(1858,128658296528990),(1859,123709353795737),(1866,113811936993429),(1868,55012766376997380338499636)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2440891 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38e016861101c5 0x10f407181030df1 0xb442b2807700e6 0x360c37885650546) (w 0x1dc168843d0872 0x39746c140e380e6 0xee603980770872 0xacc66e836313cd)) (q (w 0x282c2f38e990c02 0x16465543df956e 0x145459c866707be 0x80c016801704ee) (w 0x10f42148537085a 0xa0c199420383c2 0x9de0c581f103e6 0x335c3f881a3103d))) (q (q (w 0x11e429443df953a 0x23041ef827707df 0x2ce43338a210336 0x10f468581e10a2a) (w 0x1b5c368820284ef 0x1b6407183e105a2 0x1dc21c83b9001e 0x9da101cd8300e6)) (q (w 0x9c6f282030106 0xf8400786d91a16 0x10e46c180e30772 0x1dc16886d7087a) (w 0xb4453886d100e6 0x94c6f340279b06 0x20e47d86f9032e 0x217c44583a916b9)))) (q (q (q (w 0x23544228875101a 0x20e199808301c7 0x20f43fa8c7b1069 0x2c2c15941979086) (w 0x20c0cb84790407 0x23ec37c809906aa 0x1b5c36c80e31416 0x1cc368893d1a4e)) (q (w 0x3d42c8800900ee 0x16b401385af0076 0x349c01340839b06 0x195c0e940e380e6) (w 0x2e34416419783ca 0x7c471c83ee83a7 0x7a621e843903d2 0x195c26581811015))) (q (q (w 0x183425a87870b1a 0x66c72888c10c16 0x6140e9827d03d2 0x8f423085111076) (w 0x1804115817915d2 0x24620c0c4290bce 0x153404c81811c8e 0x65c1ea81970a2a)) (q (w 0x37942c8869d0012 0x20c36880e30dae 0x9c2d7803b01ea 0x1dc0398d830b5a) (w 0x291c2b240838db2 0x1dc21e8d8301c7 0x9e041802700e6 0xb2041c0f50671))))) (q (q (q (q (w 0x15c2b080d7155a 0x1a7436c8d27151e 0x16bc16880790076 0x1dc21e8d830b5a) (w 0x396a02bc02700e6 0x1cc21c8a71006a 0x2ce468541819b06 0x10f4538803b001e)) (q (w 0x6046c180730872 0x360a0cbc07700ae 0x1dc02b81811bde 0xc5c32b88f283a7) (w 0x66c7408cb703ca 0x8240c78177038e 0xf840078d0b0db2 0x6040cb866703a6))) (q (q (w 0x10e46c18a710452 0x15c36b8027087a 0x9e368807300ee 0x9c6c1805701c5) (w 0x9e0398077087a 0xec01a869d0749 0x46c15185de80af 0x31f4488852f00ae)) (q (w 0x158c24c80730aca 0x15e6c180270b4a 0x14bc02b80530a51 0x9c2d280730aca) (w 0x15e13f84d0804f 0x1c84140808f0d7d 0x38e1a5802680ef 0x7c2047c61b011d)))) (q (q (q (w 0x2a820c0c1b9002e 0x1af20cbc02d04f6 0x81c07141c789ea 0x2e1a0e9c5af0b5a) (w 0x1b440f541e581ae 0x94432041e983a6 0x81e148800e83d7 0x10e42d7815b03ca)) (q (w 0x26c40e9839d03d2 0x1b4404787091482 0x38c3438073078a 0x1c24520842d004e) (w 0x23c07183c50d0e 0x347401380730da2 0x14a423986bc82b7 0x1c2452080811782))) (q (q (w 0x9c04783c50d0e 0x38c0ad86d100e6 0x11cc294415b9a3a 0x29043628c370a5a) (w 0xf14343828107aa 0xec013872100e6 0x38c2d685af02b6 0x1b440398027011e)) (q (w 0x3d401a8195011f 0x35c103415b81c6 0x374c1e28529032e 0x31f434380f5006a) (w 0x9c047856501c6 0x1e3c0ab807302b6 0x38c04780270d0e 0x169438f8c54811f)))))) (q (q (q (q (q (w 0x9e0398027011e 0x21b2039c2670419 0xd2c6c1408f84c6 0x38e01388a281af) (w 0xea42f386ab0c11 0x214c45c887f05da 0x3d455a886b117a 0x20ea0abc02701ae)) (q (w 0x2abc302844d1072 0x22dc42982ed0752 0x2ad4435869d1172 0x22f401380d701ea) (w 0x38c36c887f02ae 0x3d439589b10dae 0x22f2071c02701ae 0x1a74460865700ee))) (q (q (w 0x35c36b80e3127a 0x16b401d80778da2 0xd6448e40e38b5e 0x24741ac83f281eb) (w 0x33346b341579882 0x56c2a3847e82b7 0x2cf20cac39f199a 0x28820cbc29b06ba)) (q (w 0x8c410b41d38352 0x214c173883a83cb 0x81e0b881c883d3 0x1b5c55a420d93ea) (w 0x20e04180d6842f 0x181c6918245047d 0x8c64fb84310896 0x8c444981950ac5)))) (q (q (q (w 0x283c6e48c7d08be 0x24f443f82ed0752 0x21ac14d810d1146 0x22f436b88b903c2) (w 0xec42980271362 0x35c04188b700ee 0x35c53886d901c6 0x1c846f5423181c6)) (q (w 0x74e33881d2847b 0x1cac071823d1b2d 0x9c06b80830462 0x20c03b872b0f1a) (w 0x38c53880270462 0x2c4c28c407781ae 0x20c03b821681af 0x2172013c6d1004e))) (q (q (w 0x16944398889032e 0x1de439846b004e 0x2304041cc33004d 0xc1c3fd40e38c9a) (w 0x19543ad41979032 0x38c45d42178ca6 0x9c38d8d9481c7 0x8c403b88ee8463)) (q (w 0x1c8c38f80e30b06 0x244436c80270e36 0x1d7401d407781c6 0x20e0418d948463) (w 0xf9211fc7ef0d7d 0x1c5c11f88371b5e 0x160c0f088bd0d0e 0x1b6401385a50dae))))) (q (q (q (q (w 0x78607180770106 0x34c45e86870461 0x20c01385a503c2 0x169453880e300ee) (w 0x2032013c0e3004e 0x11546b5407785d6 0x2440a38a328107 0x38e66888c081a7)) (q (w 0x14f40ca8d151af9 0x100c51c83f914c6 0xdec4c28289080a 0x78619382c1071a) (w 0x16cc320877b1af9 0x724013803904c2 0x298c16d853d0dba 0x261400b89870176))) (q (q (w 0xb041c6837b02ea 0x2c04f4231864e 0x98435f82e908be 0x98e16d81c90072) (w 0x185401d84f1090d 0x5c05782630372 0x1c0c1dd8ae884c7 0x13c427085911c92)) (q (w 0xec32086bf032a 0x6e430986151186 0xdec0ba86d70db6 0x29944c28a39071a) (w 0xb042038263071e 0x6340eb8153028e 0x65619387dd0586 0xe7c68a86c71af9)))) (q (q (q (w 0x190435f8d7c84ef 0x13c413b848309ba 0x1c5a13bc1750076 0x98436e80270b66) (w 0x65413b8039036e 0x101c51c826314ca 0x5c0a9814707fa 0xe341bd87dd130a)) (q (w 0x75c0c682c1071e 0x7220cac3270586 0xb0c0c68231006a 0x5c19380bb05b6) (w 0x1ce455084828463 0xfac01d841109e2 0x18546b5800f01a6 0x8c436b81b90c26))) (q (q (w 0x2ec53182db0a7a 0x5c0eb8195130e 0xb041bd87dd130a 0x34e19382c3031a) (w 0x115c30b86971af9 0x244041800e832b 0x1f744c281950076 0x9f414482c3031a)) (q (w 0x34c0fa84030176 0x20e19382c1002e 0x1084212846d0979 0x656048800f1ad6) (w 0x2c0f08a8d1819 0x65401d86d9013e 0xfec2028a630106 0x9f43ee82c3031a))))))) (q (q (q (q (q (q (w 0x34c0fa84030176 0x75e00b83270582 0x24c00784531ad5 0x65401d81d70dba) (w 0x28e405d8a630106 0x7d413e84050806 0xb0c3ee818d01a6 0x20e19380170582)) (q (w 0x34e0c681b303e5 0x35a40164195813e 0x53425d81d79266 0x5c5318487090a) (w 0x258c20441e1864e 0xe401a827d03ea 0x102416b81c88463 0x23320e4c23103ea))) (q (q (w 0x20a130ccd10ada 0x2614131cd970c4e 0x1bba056c0ad064e 0x7d213bc8c119a2) (w 0xb20dcc1b904fa 0x12ec13dc9330f6e 0x115403d8487090a 0x4a40a3800f14c6)) (q (w 0x5c67480ad0122 0x27a13fc621064e 0x115c0f080710db6 0x18840dc827f0076) (w 0x7860568327002e 0x24cc01682830391 0x206a0e4c051086e 0x114c01d809f04fa)))) (q (q (q (w 0x65402881c9090a 0x5c038807b0156 0x20c0f080ad064e 0xd3c26a8d84813f) (w 0x121415e84250eda 0x4a402881c904a6 0x78404a80170246 0x27c0a38a6300f6)) (q (w 0x331a091c0ad064e 0x51c1fc8123001a 0x2b400b809f006e 0xd5413b400d83c2) (w 0x6341c88d88813f 0x65627c85dc8247 0xe7c73d809f1375 0x98428d409f8246))) (q (q (w 0x171c45181c99ada 0x12046668e7b04c3 0x189c0918195013e 0x27e094827b0256) (w 0x12dc73d8ca504c1 0x14421b848109f2 0x9ec02c8627013e 0x78c6c440518252)) (q (w 0x39ec13083910812 0x1094094812b0bba 0x1ec028846f08be 0x2440a38a6300b2) (w 0x2b41938017006e 0x146006862703c2 0x365a00fc027003d 0x14463680ab130a))))) (q (q (q (q (w 0x189c0568327002e 0x365a028c279001a 0x14400686271456 0x78c16c84088123) (w 0x365a04fc3911bf6 0x2ac04f80ad8c4e 0x24c13c809100f6 0x36193800d00a2)) (q (w 0x298a024c0490059 0x146193807b029a 0x2462d980270b6d 0x24e0c685b50075) (w 0x121c0b88453001d 0xa2427a81f513ea 0x2b46cb8327002e 0x5c19380bf00e2))) (q (q (w 0x27d204fcca5001a 0x365a055c1910506 0x94c0c8802d09f6 0x115401d825918ce) (w 0x27c0a38093001e 0x2fc0388051194a 0x3418c8017064e 0xb2091cca5015a)) (q (w 0x121417484bb02be 0xea056c0ad18ce 0x5c19386210372 0x27c0068319028e) (w 0x329404f8123015a 0xc9c00b898900a2 0x10dc0074051801a 0x5c27d8483013f)))) (q (q (q (w 0x2b40ad8562815b 0x14dc2a08017003e 0x2b2091c53d0122 0x75c09182610c4e) (w 0x14429b853d0162 0x48e00b83270126 0x5c0af80ad0059 0x14f413080ad864e)) (q (w 0xc9c04980510a6e 0x189c1304093802e 0x14429b853d0126 0x8c415e89f48127) (w 0x5c19380bb04fa 0x24c00f803b001a 0x24e02885410246 0x2f546cb84fb0d81))) (q (q (w 0x7c130412383ea 0x9f409181958c4e 0x24c038803b03ae 0x14f42a08327002e) (w 0x7d2049c0510a6e 0x48e1938017041a 0x97a0ebc2891b2d 0x27d409182bd07a2)) (q (w 0x14f42a0819503ae 0x2ec01a80510a6e 0x3400b8327028e 0x1ec0a68a3283c3) (w 0x20a0a6c00d064e 0x14dc29e8541032a 0x1ce44d441e380a2 0x5c436c82bd015a)))))) (q (q (q (q (q (w 0x75c0fa812313ea 0x15041938017032a 0x24c01c85370a7a 0x2c4038814d03c2) (w 0x22e2049c05103c6 0xa24660819b12d2 0xc9c04984471b2e 0x24c02c82628127)) (q (w 0x48e1e882dc8127 0x24a0b8c4970c7d 0x18840554093994a 0x56c12e40ab8126) (w 0x24c31085370a7a 0x33a40078051002e 0x24c19380170c42 0x14422a800e80a3))) (q (q (w 0x5c3108ce9013e 0x2ac0168093064e 0x1c40414051829a 0x146049862100a2) (w 0x20e27d868f0d81 0x1c4056845512d5 0x20c01d81470176 0x1441448d7113ea)) (q (w 0x6e467480ab005a 0x340a680930c42 0x242006c327002e 0xdac3ab40518256) (w 0x2ea415c82990e86 0x112c48340838d9e 0x196464b40938892 0x12a40778d24813f)))) (q (q (q (w 0x46c0ac40ab8dde 0x33241a740ad820e 0x15dc43e411b9766 0x2a6c430414d911a) (w 0x2d641b981c282b3 0x6566b688a282b7 0xd441a6812517d9 0x230c01381948373)) (q (w 0x75e4bc88528387 0x23042b887451169 0x15c445a41e1916e 0x221a0f1c8b71182) (w 0xd6c07a420d91d2 0x8c6298852881eb 0x123a129c12b0181 0x2a2c5cc8259898a))) (q (q (w 0x2f2a001c0030082 0x2f24367425f8086 0x1dd412f806b0556 0x3e425987570e9a) (w 0x141c5fc8519045a 0x1cd429d8a1a80d7 0x319c55485da84bf 0xb1c0a983dc84c3)) (q (w 0x196032851a84c7 0x9ee459858111ed 0x1ba2103c20703ed 0xb1c39a8785063e) (w 0x14ec3118bba84ff 0x13fc31384868507 0x3ae16680ea8523 0x1b3a151c2f90269))))) (q (q (q (q (w 0x1462155c17f1622 0x8b41bc42c784ca 0xb4615a82b101f2 0x14a216bcaf5057d) (w 0x1cd437442d98102 0xc9c4a942db863e 0x1bfc127870285d3 0xac407c8ada85d7)) (q (w 0xc5e0bf80011852 0xa4629e80170521 0x214a18cc0810059 0xe8a199c86b0536) (w 0xce620684110eca 0x207c44982fb1145 0x9c45a42fb9002 0x22bc2bb88ca8697))) (q (q (w 0x6c10381f486b3 0x7d631285390daa 0x81e69c83cb081d 0x18fa1b9c4fd0d79) (w 0xde634286c1096e 0xc6c54f89330d01 0x187414481ee871f 0x20441798862873b)) (q (w 0x115421c847e873f 0xe962f88b028747 0x1c020c1c7370305 0xd421dcc67f077a) (w 0x4941f443bd8426 0x147a092c351069a 0xe41f342ad855a 0xf645f843c5806e)))) (q (q (q (w 0x10bc366808287bb 0x180460e82b50966 0x20e17a81850bce 0x29c054803f00dd) (w 0x29e2d5803a80df 0x29a054c4df0121 0x1d400740a78b52 0xbd626c842280eb)) (q (w 0x17cc367816b0c19 0x54c29e85e482d7 0xf861408d7287bf 0x10421f2c64d104d) (w 0x104a1f3c28107aa 0xb0a1f7c1530e6e 0x25c00742c389aa 0x17a40458870812f))) (q (q (w 0xbec41d43f996d2 0x22e44d588ba85f7 0x8e415e839a87f7 0x53c4e643fd8212) (w 0xec4424414f8462 0xb9442b43ff906a 0x22544604401900a 0x101e44a8d96880b)) (q (w 0x1096312873318c5 0x4041968323029d 0x40429887310dd2 0x24fa0a7c4070c4a) (w 0x1ac0e4432d8852 0x232447788d30ae2 0xf3420641c9915a 0x10b6064891e880f)))))))) (q (q (q (q (q (q (q (w 0x10de0d182e315dd 0xa4c2f382e313b5 0x110603f8df485c7 0x98a08ec01d0239) (w 0xcac0a989d904a6 0x98e36d885c84a7 0x236212ac2550519 0x954206427b84f6)) (q (w 0xec443f42558826 0x20c2195c853051b 0x6c447b43ff87fe 0x41c07f83bc8363) (w 0x41e2b68a1881ff 0x203a222c14d1101 0x111e3ff880317f2 0x392004c00901c9))) (q (q (w 0xf4007400b8016 0x14e029800e807b 0x3a038c071001d 0x35400740db81b6) (w 0x3e03c800e81ab 0x278a03cc25703d5 0x1a2c0ed40e5804e 0x7ae37d897c83b7)) (q (w 0x367212bc72307bd 0x44208cc1150232 0xad2088c6c90d9a 0x2fda1efc29900c2) (w 0x3e4290406b80d6 0x166c08785c48893 0x11761d98700889b 0x198472a445f8cea)))) (q (q (q (w 0x1962c5806488d7 0xc0668031091d 0xe28385590aae 0xc626682430ec5) (w 0x2b2a236c5a10ee1 0xc54208446f896a 0x4445d4431582a6 0x74129447382fe)) (q (w 0x11e62988c2115be 0x2f3223dc5391961 0x1cdc174447f8bfa 0x167c64c42e982a6) (w 0xa8e1d882a28903 0x318c36087371701 0x2502241c61d0512 0xa4c16644858cfa))) (q (q (w 0x19c009448785ce 0x12d4257852108d2 0x5fc58b87510eae 0x1b243008185030e) (w 0x19f45f740138862 0xa9420e446992da 0x266a152c66f0d52 0x10762e185c5095e)) (q (w 0x1c5a0e3c61b038d 0xa1c0164491814e 0x24cc206840b02a2 0x1b540ac449b8e6e) (w 0x203c18382ef04b6 0x19344044159905a 0x2a6c36a825a894b 0xf9425282ef060e))))) (q (q (q (q (w 0xf4401d415982b2 0x6341ce43cf879e 0xf9614e89ec873b 0x284a252c57700d5) (w 0x6ec30b44ab8e42 0x61412041bb8c3a 0x12c65b2848e895b 0x1afa255c4f70955)) (q (w 0x2f7434a84ff0c5e 0x12f62be8a50896f 0x1cdc14484ff19f5 0x11ec312811c898b) (w 0x2644e6411d8daa 0x13461888bbe899f 0x1822271c3b51389 0x2fa126c60d049a))) (q (q (w 0x122421080711812 0x34c27f853d14ce 0x33dc13040bf802e 0x1cc429886e881a7) (w 0x1fd4177883089cb 0x2e9440344f193ca 0x1492279c83f1152 0x13d601685db0976)) (q (w 0x2642280c67113c1 0x2e72281c06d0002 0x1416240876317c2 0x9561c88255057d) (w 0xea1c8c0df1249 0x77c2b2856909ae 0x1d46f143918722 0x145e21786008a2b)))) (q (q (q (w 0x2232290c6850c81 0x355a2a0c8810ae2 0x9822a1c3b50266 0x188c29d80190da6) (w 0x1af2130c4ff0e62 0x351a26ecbb909ba 0x13fc26e82830166 0x1b4c130853b0dd2)) (q (w 0x2ef226ec7310c46 0x13fc26e852b0166 0x14ec31187310dd2 0x56c38240b384c2) (w 0x2ef405c85e489bb 0x14ec31186e904c2 0xa0a2a3c73109fe 0x1ba455280b9193e))) (q (q (w 0x98429d86230e62 0x204a059c5470166 0x1cc427f80b30056 0x77c01d40b38c46) (w 0x98654a86a28173 0x2772103c14b040d 0x151e294852500fa 0x1a2c32082051aed)) (q (w 0x8e4084802c840b 0x1d2c20c87b28ac3 0x160e3a6875b0f06 0x158a083c597020d) (w 0x9b22c5c9610122 0x16861e48e630932 0x139e27385930b85 0x20ba2d2c61d003d)))))) (q (q (q (q (q (w 0xea178c86305e2 0x51401d45ad983e 0x14640348bc6828b 0x187463145af9692) (w 0x14e429a89d08b67 0x308431283290512 0x16d63c98e248a73 0x16de2f381950d9d)) (q (w 0x2fe446345bd852a 0x1b4c1b185bd1152 0xbc06741018202 0x213429c88148b7b) (w 0x15942c889e90daa 0x1d7c3ce81ff018a 0xa540bc818502fe 0x18cc25a8a530b6a))) (q (q (w 0xd8c37781010cc6 0x322c10a81c48b8f 0x162c2b4896109be 0x76c70c80290056) (w 0x26429a843f16a6 0xadc02c852d0a52 0xa5419b81bd0b8e 0x38941b18b450202)) (q (w 0x140c1728ace8133 0xd8c14a8a01056e 0x14e441041db8a22 0x1dd40ed8179030a) (w 0x22043af874d0f3a 0x4042da86630132 0x12d45298943168a 0x389431983630dde)))) (q (q (q (w 0x61429c88228133 0x11ec20041db82f2 0x2b5441186250daa 0x26444181db1402) (w 0x4042da8363168a 0x205417287f28133 0x11e410182a709e2 0xd8c14a86d51842)) (q (w 0x21fc04c81010a62 0x16d466c41db8b6a 0x133c17a421583b6 0x2a0c3228641139a) (w 0x1f0c1dd8a8703f2 0x14c437582df0dd2 0x1cd408086d503b6 0xa541018099042a))) (q (q (w 0x264080853106c6 0x250c46440998446 0x4061b1865711a6 0x30d40edcc4b0555) (w 0x85636c885705ce 0xa5417c81db1325 0x8543ad41db86c6 0x250c25a8aab0afa)) (q (w 0xd8c14a86ef0cc6 0xd0a10ac0270132 0xb9c647422395ba 0x1b6426b88550846) (w 0x2a1a155c0270e2e 0x10061d382f5972a 0x291414a863f0556 0x389434383630dde))))) (q (q (q (q (w 0x26410a88cb118a 0x140a155c0270202 0x150417c82b314de 0x1e743b982ab0e42) (w 0x24743af875b0f42 0x198c32684b50b02 0x23145728a530dde 0xa5408082151196)) (q (w 0x9c04c83630dd6 0x2c440b18a3c8203 0x18dc11142158aaa 0x31c21642238bea) (w 0x31e543897503f6 0xf9a0fdc42109c1 0x1c7c11e84910356 0x27c427941ab8d0e))) (q (q (w 0x12dc29283270386 0xa0416f84230b9a 0x12440d585a917ba 0x18fc20086d7047a) (w 0x26414a82a70d0e 0x40438f80270df6 0xea417a41ab9c4a 0x1d6a155c09910be)) (q (w 0x8ac17ac58d042a 0x12d417c89930f0e 0x26445f83630dde 0xf9e28881010b76) (w 0x1e1c115851305e9 0xd6417c89930566 0x9c04c829507ce 0x1bbc25a81010b76)))) (q (q (q (w 0x221217ac87f06c6 0x1a1c34688871276 0x17dc32a822286b3 0x108c47c8c8e8447) (w 0x1bac22285a90db2 0x1b3c11188870c7e 0x1bbc25a80271102 0x40417a809906b2)) (q (w 0xcf21f3c29506c6 0x19040fc83e70cd6 0x1b3c1ac8223110e 0x1c7c01382951102) (w 0xd8c37784b50202 0x312c367435985ea 0xbd41b1829505f2 0x1b6415542f586b2))) (q (q (w 0x389417a83590d0e 0x88c10a86ce8557 0x88e25a8363052a 0x85a0d5c1ab0555) (w 0xd8c377857d0446 0x6ac32588c91272 0x134c2f04217804e 0xd04053803b0922)) (q (w 0xf4c0a98339146a 0xbfc414885d1016 0x85c16f82fd05ce 0x1bac15383370c96) (w 0x85e08087230356 0x21540cc8bf91789 0x9c15386d91c8e 0x391a0ccc2e70e46))))))) (q (q (q (q (q (q (w 0x9f420881530db2 0x207c0cc80a707aa 0x66639182df05fa 0x59c3a585f11171) (w 0x1d6c49c82150d9e 0x1e745fc850316aa 0x1d343ba82b30ebe 0x1bbc3c38295096a)) (q (w 0x9c45a83630cbe 0x85c0cc86d7117a 0x22fc08081ab06c6 0x2646e741678132) (w 0xbe466c41998356 0x28f41238b90842f 0x88e1b18295067e 0x163432b81db1111))) (q (q (w 0x8ac3ad85bb0a22 0x1bbc3c384b51272 0x59c0cc821706c6 0x22b2080c1010356) (w 0x2a1a0edc8c917f2 0xbc1d582479722 0x33c2aa8c5684fb 0x192c111804104fa)) (q (w 0x1e74080844503b6 0x8ac3a6875f0f06 0x85c49c82b30f0e 0x59c37784b50332) (w 0x1bac14a80270356 0x85462b410186c6 0x59e1b186ef052a 0x2a1c4ba85bd02d9)))) (q (q (q (w 0x18436780cf0226 0xd8c37782950a26 0x140c0ff857716ce 0x1d7c3c187750f3a) (w 0xa543318ba90e9a 0xd8c37780fb096a 0x38943198363056e 0x2f24580416d852a)) (q (w 0x12d4367816d00b6 0xd8c15b86ef01f6 0x198c3a6405b852a 0xd8c37784b50eea) (w 0x15945e1809082db 0x33c46585bb021a 0x1e0c06285550b1a 0xbfc45f41998e9a))) (q (q (w 0x144c022816d00da 0x3ec500809900b6 0xa541b182b70dde 0x5b639b831480b7) (w 0x215c42682e91c8d 0x6ae17e881f05ce 0x131401d801b1141 0xa241e784110296)) (q (w 0x1af43448e2483b7 0x389210ac4f70e6e 0x154200fc01f14d2 0x18c452821795c6) (w 0xa5422382ff17b6 0xd8c37784b50dd6 0x1632111c05b0456 0xa5417f8063042e))))) (q (q (q (q (w 0x8ac1b186ef096a 0x59c3ad421780b6 0x200c155c57d04fb 0x7c1118511042e) (w 0xd8c37784b50456 0x85e25f805b0132 0x61436182891055 0x2b8c06388e714be)) (q (w 0x8ac00f88cb0afa 0x16c1b186ef096a 0x85c04c84bf006e 0x1cdc27b82150b76) (w 0x31e2d28476803f 0x2b743cd864d03fd 0x179c36786611622 0x237c0c3817f074a))) (q (q (w 0x232c5bb882b0c3a 0x2641b18295018e 0x9f42c6421580b6 0xa5417f8bdb00c6) (w 0x8ac1b186ef096a 0x12d4155421780b6 0x16c11583630dde 0x88c2d288028447)) (q (w 0x2b9404c82170fe6 0x163210ac5bb042a 0x16ec15985130446 0x12d42fd86cf0456) (w 0xa5402d83630dde 0x391c0ed881e842f 0x85a13ec73705be 0x1bbc572827d0f0e)))) (q (q (q (w 0x85e10a801f06c6 0x1d2c367850d019d 0x1d343ad85fb0f06 0x7c45ea810d0cc2) (w 0x5e463184c50036 0x87c41582890e6e 0x287c1dd8a8702c6 0x85400f805b10be)) (q (w 0xd8c14a8b5500c6 0x87e10b8099101a 0x76e39b831303b5 0x76c42f82e5043d) (w 0x203410a801f1056 0x16c0c28099042e 0x33c08c89e8803f 0xa9c19b8a1f009e))) (q (q (w 0x8ac3a687830132 0x16c1b186ef096a 0x7fc01e81988233 0x96c0bf864d037a) (w 0x217c18981ef0366 0x17ec14486cf0232 0x1d7c3ce81851056 0x15340638b6d14a6)) (q (w 0x5e414a8aab11aa 0x1bbc25a805b0456 0x264375801f06c6 0x7fc52580ce818f) (w 0x16343c1879d02fe 0xbfc031874d0ebe 0x12d402d822b052a 0x2004031c3630dde)))))) (q (q (q (q (q (w 0xc4c0f781b3007a 0x1534144805b02f2 0x18cc063808b0b4a 0x26400f8e25037a) (w 0x114031408b8a22 0x1dd43ce86cf0a06 0x1e1c3a6875f0bf6 0x14440458e470566)) (q (w 0x12d402d822b052a 0x153406383630dde 0x18a022ce250c66 0xd8c3ff82ff16aa) (w 0x16044b888048117 0x18cc02285ff0116 0x7c377805b1c4a 0x1162a680c706c6))) (q (q (w 0x18e5aa864d00c5 0x38c288880305fe 0x88c1b186eb0dde 0x7e00f80c7008a) (w 0x88c17f8bdb00c5 0xa5400f88ed1016 0x7e32b809906c6 0x33c0178113048d)) (q (w 0xa5432681ff009e 0x1d7c3ce874d0f06 0x8ac1b186ef096a 0xefc067404580b6) (w 0x40b1833d0686 0x17ec3678223008a 0x8ac14a874d0f06 0xd8c37784b500b6)))) (q (q (q (w 0x6ac0b688b6809f 0xcfc40f83a70512 0x161c078878715ca 0xa543778b45009e) (w 0x18e00f83ed06c6 0x1cdc0a983a7065d 0x1e1c46a833f05be 0xcdc074858701e2)) (q (w 0xd8c3758295054e 0x22e04c865711da 0xacc367851306bd 0xeec0c285fb0616) (w 0x1dd405083ed052a 0x18c045874d0f5e 0x1bbc25a822b003e 0x1b3a063c05b06c6))) (q (q (w 0xa542fd8167008a 0x12d402d822b0eb6 0x2a1c0b183630dde 0xd8c377808b018e) (w 0x7e031801f00b6 0x17ec36785550089 0x2a1c4ba816301e2 0x16c14a888b075a)) (q (w 0x26400f83630dde 0x16e17c887e808b 0x7c377804f0f0e 0x404461804506c6) (w 0x11606c8390803f 0x1d7a027c95b0059 0x18e37783710cc2 0x18c2be857b0ebd))))) (q (q (q (q (w 0x22e18d897680c7 0x171204cc31d07dd 0x10e429240c797fe 0x3a64a685e0819f) (w 0x330206ac0d50059 0x2b2a078c289064e 0x242c42941018b12 0x34424b802c8227)) (q (w 0x346109820b01b6 0x10643cb864d091d 0x59e14e86ac8233 0x30c082809b06c9) (w 0x8c429884ff154a 0x1b1204dc731010a 0x14aa061c6e901a6 0x1fc6518933087a))) (q (q (w 0x3440f40d38a6e 0x1cbc626825482db 0x6660a9800d063a 0x103449984f904ad) (w 0xc740a980a707aa 0x54c39185df0e46 0x1ae40b640a78a7a 0x66629e819882db)) (q (w 0xb320d5c2cd17cd 0x31346cb41db8666 0x6660cc853d02a6 0x142c5b1808d059d) (w 0x24143bc881f1796 0x293c1668b410ece 0x85649381ff916e 0xd541bd86ef10ed)))) (q (q (q (w 0x228c0ff829b042a 0x2844618ca51a9a 0x214c0b6800d063a 0x101a0ccc2790332) (w 0x2f2c45141ff86f6 0x85614d80e3032a 0x2fe407c865d1a49 0x230445188b50a36)) (q (w 0x38c0ca82a707da 0x9c0e48215004e 0x240388d448393 0x102c0a382870016) (w 0x252c1e681ff0eca 0x1c84013831d06f6 0x229c03588c48013 0x1c5c2c888c10b8a))) (q (q (w 0x51c140803b0d26 0x38c206840b0262 0x9c13b83550e42 0x347c6e4400b8142) (w 0xec4358aaf0336 0x2c1d383d507ae 0x28405381c90012 0x664069800d063a)) (q (w 0x66438e816d10a6 0xd1411086388017 0x11c3ce86cf143e 0x133456b80330096) (w 0xeec5738a4f059a 0x3614d890b13d2 0x178a025c3191a2d 0x205c06086b30256))))))))) (q (q (q (q (q (q (q (q (w 0x524398853f064a 0x2f408d84dc814f 0x1644096812b024e 0x7412981491186) (w 0x177a060c6dd0a7e 0x52405380c10e62 0x744d086d10cce 0x2b7c05940a78a7e)) (q (w 0x2d3c4e640c1810e 0x1b4c0538a5e81a7 0x14d45a940a78daa 0x7d2095c52d0a52) (w 0xca4144868b0a6a 0x112098c4251842 0x2d4c07240458716 0x225437886e30a4a))) (q (q (w 0x51e36980851342 0xec536849f1cdd 0x1b4c13683c90796 0x1264072416d8da2) (w 0x5b6369816d0333 0xaea0e4c1471b2d 0x4240954147828e 0x35dc06c85690722)) (q (w 0x7d63698085166a 0x8bc36186e10d81 0x7fe31f86411702 0x2f0403e894d168d) (w 0x21ac1dd8b530256 0x2b8436888c303ea 0x7fc6bb86d3010a 0x51c31f81470392)))) (q (q (q (w 0x230c485886a8257 0x4ac3338ae10da2 0x37c4f9835283eb 0x1b44461863d03ea) (w 0x51c0958a5f0cce 0x4ac344858b0392 0x1012095c1c9028e 0x2f8c6cb41479c4a)) (q (w 0x2140958535063e 0x365a0e4cd110da6 0x1b4c04281470262 0x188c23d41f59a22) (w 0x14a40b683910f0a 0x7d4124886b1a72 0x256c0a386d10392 0x1b4c042812b0a6a))) (q (q (w 0x265c02288fc82db 0x1b443e488c2808b 0x20ec460887f15c2 0x268402241c982da) (w 0x1b4446186d50392 0x214095853512b6 0x44a022c16d0da6 0x170459c886b0cce)) (q (w 0x10e4040800f005a 0x230c36a85250a52 0x51c4ad82290e7a 0xc8c37486d102da) (w 0x4ac29a8629008a 0x3642089c6d3010a 0xb4104818f040a 0x14a421c8081001e))))) (q (q (q (q (w 0x8a40898d970a4a 0x14d40a3895b008a 0x1b4c04286d50256 0x44e52f863e808b) (w 0x641418b5312c2 0x2144e68e6d1772 0x29c5a740198da6 0x2144e680190182)) (q (w 0xc8c5d740198da6 0x21c31284e50136 0x1b4c04285310032 0x158413080528033) (w 0x168432084990236 0x6f40728daf0dce 0x6411887270da2 0x2144da803b0422))) (q (q (w 0x21ac029c6d31cda 0x1b44461891904e2 0x21e02280190e4e 0xb40c782611671) (w 0x6f4072800f0932 0x8c4368808705b2 0x1b4c73680850a62 0xe82043c0450032)) (q (w 0x6346cc8c5d04c2 0x39416d800f0932 0x1c9c36884cf037a 0xb6400c8e6d0462) (w 0xc8c36980850a62 0x97c3c98e108137 0x3940298b5310d6 0x64043809b1232)))) (q (q (q (w 0x273439386d11186 0x663698085008a 0x114029c7271b2d 0x158c2c881c0810f) (w 0x53c04380b316a6 0x230c36a84cf04fe 0x35bc29882310da2 0x21402289cd0032)) (q (w 0x1f2441d40198da6 0xb8c40f40459182 0x21e57080859842 0x21c022c04510fd) (w 0x1b4457088c31076 0x14c29880879342 0x34a04dc6d31172 0x230c4eb8e090cce))) (q (q (w 0x2cc36a8ae10da2 0x29e40f86d300a6 0x2ce312832309c9 0x34e029809b103e) (w 0x52c201820f0b71 0x24cc1c68b9b09ea 0x14c39880190da2 0x742072c53105b2)) (q (w 0x3a1c400801105de 0x5e457080d30346 0x29c18f80e5057e 0x4ae029809b0166) (w 0x2abc624835110d5 0x102c20983a7023e 0x1ff417781cf04ce 0xafc0bc8af50256)))))) (q (q (q (q (q (w 0x34c0d180e51c16 0x29c16d831f0c46 0x3a1c00c853115c2 0x14c04d80b30e62) (w 0x16da029c6d31172 0x251445e409b8526 0x2302053c87f0762 0x10c405389a1182a)) (q (w 0x224c45a88a3032a 0x14c57086d11186 0x8ac55140a78032 0x29c45c40b3926a) (w 0x1c0446140a78da6 0x13fc06080c281a7 0x19b445e87310c46 0x230c36980d30cce))) (q (q (w 0x2b44053853b0da2 0x2b8436888c3051a 0xc7c6118d96814f 0x30e02988a28183) (w 0x15642ab89e90155 0x1bbc1aa897a8157 0x6445a85771126 0x1b4c45c80a7063e)) (q (w 0x29c06080c31182 0x64029809a8183 0x30441d8ae115a2 0x7aa029c0a7185a) (w 0x230c36a86d31a22 0x1b4400c80531562 0x2bd4320409b9342 0x99c0d18b30814f)))) (q (q (q (w 0x15140988afb103e 0x22f417286e30dca 0x199c4f588bb13a6 0x78c40088930dfe) (w 0x2b8455886d31172 0x6402988b70136 0x10da060c6d11186 0x304610881f0022)) (q (w 0x2ac444989d3117a 0x20040f186d31172 0x14c45b809b15c2 0x365a060c6d10032) (w 0x2c644518535010e 0x22e445a82a70182 0x14c45b80190da6 0x1902043c8010136))) (q (q (w 0x199c377835505ae 0x207c0d186ff07f6 0x22e45588ae11842 0x14c00c81e30da6) (w 0x26c46086d11186 0x306043883b063e 0xafc57a89fb0dfd 0x1bbc71283550262)) (q (w 0x78c3698ab10a8a 0x1b4446180530032 0x20ec18f809b1182 0x2722061c0c1010e) (w 0x14d40ca88a3158a 0x78c36980c10186 0x26c46080530032 0x21e043883b063e))))) (q (q (q (q (w 0x21e043809b1b2d 0x22e45708ad30109 0x21604380a10da6 0x20ea035c06b1145) (w 0x2b7c035811d010a 0x14c00c81e3116a 0x21c050809b1182 0x230a042c09b1b2e)) (q (w 0x645588ae10d3e 0x6602986d1010a 0x4f409b898d0ead 0x2c442b9875a80a7) (w 0xb02042c55f0ab6 0x8e40c7831100e2 0x21e1c281de80e3 0x3102045c18d0115))) (q (q (w 0x3c294409b826e 0x30e0c68df88183 0x2f2069c12d19cd 0x24205ec14919e6) (w 0x241201ac039006a 0x81c01d40398ce6 0x3966d284f709fa 0x2fa08ecbd10921)) (q (w 0xc41fb40bf8c4e 0xae45d889288063 0xbf44e1412b86da 0x22d40cc846c8263) (w 0x34446168395145e 0x30b445b866d127a 0xe5445e88c31172 0xe546c64137927a)))) (q (q (q (w 0x51e49e8c2d1a22 0x18020a4c061122d 0xbac482414f886a 0x36c1a7416d8902) (w 0x416082815c81b7 0x63e4278c9510f5 0x33602080ed0199 0x6563208ced0d85)) (q (w 0x1d8a0ccc2110fa9 0x236a0d1c481164e 0x17120deccb90cf2 0xf3c24d41c9827a) (w 0x74618684fd09ee 0x25e20f5c01911bd 0x7d617683b118a2 0x29e43ad803f1525))) (q (q (w 0xa4c159822513fa 0x124c270403f85da 0x1af45cb8471005a 0x258c02441ff94be) (w 0x24cc4a3811f02a2 0x13dc27e87370fc2 0x6a41d782ca8093 0x65e6728196823f)) (q (w 0x34920d4cb9f115d 0x170c3778b85095e 0x196c0a4420593fe 0x20e219842f0106) (w 0x81e2268b410f69 0x6d401d81170179 0x60600b81f10302 0x1494294843d1c71))))))) (q (q (q (q (q (q (w 0x275426c8bd483e3 0x2ac2107c6450c82 0xdda10ac59105c2 0xa241f7421781f2) (w 0x179c234846a843f 0x2e6c4998ca28443 0x1912111c1530a66 0x1742112c5250972)) (q (w 0x24cc3bd83d50502 0x1cdc27b84fd0076 0x124c25180d4845f 0x84410580d10076) (w 0xd3a06ac63f01a3 0xa4c52740d181a2 0xcf40cd80728463 0xa6c1ae8a110276))) (q (q (w 0x4ee2a3811680e7 0x302039c3a900e5 0x33c0f840c1819e 0x7c6350851c819f) (w 0xa6422f80930c11 0x24e33686cb052e 0x91e65c866308d5 0x64a129cb791496)) (q (w 0xdec16282c10636 0x95e1e08c8284ab 0x34631f80d10699 0x323a12dc7590dfd) (w 0x10d212fc6f906aa 0x1fc6ea426184ca 0x541f881d484cb 0x2f3a0eac983018e)))) (q (q (q (w 0x11c02942678d92 0xcfc1fa83f3043a 0xa6c1d489ad067a 0x340008ad680a7) (w 0x2eaa000c9570536 0x2dd4019400d95ea 0x4f43f183b50766 0x876583866517e6)) (q (w 0x14a2136c2f917a5 0x2e24432413b8276 0x1bfc73e867d02da 0x1b2138c5951292) (w 0x9cc159813f027a 0x9c443c888f06ae 0x1e8c3a380070eea 0x141c588850d0a1e))) (q (q (w 0x238c73e894880db 0x1b603686cf0bce 0x1b6c0ad89491185 0x61c0bf818500da) (w 0x2c9c0b6406d8d4e 0x9c6270803a82db 0x9de26f84d30bb9 0x9f643e856d1105)) (q (w 0x156a0b9c17303c9 0x26a042c0850ade 0x994699409b827a 0xf6402b41e58032) (w 0x1c7c08e40578422 0x35606a8640823b 0x2b1a132c019117d 0x8bc50585250386))))) (q (q (q (q (w 0x16ac37d8bdd1bba 0x1b6401384230502 0x8f42d4811d0dae 0x18fc38f86870922) (w 0xa24255422f8d0e 0x1af211ec22f19f2 0x13dc343871f0c5e 0x8f411786d719f2)) (q (w 0x60c0ff423d8032 0x33e411e84f70bb6 0x1c7c11783d70e2a 0x127422984e083ff) (w 0x272c68380ff1bc6 0xdc29e809d02aa 0x35424e8de2813b 0x2bc0588a910c7e))) (q (q (w 0x16a40ff86d908fa 0x7ea057c6870e3e 0xa42968d1716a6 0x2bc0aa85491a0e) (w 0x11f42ed85e1013a 0x1b6401b85a909ee 0x640ff86870e3e 0x179c19986ce813b)) (q (w 0x1bbc2aa833e815f 0x2304435887f06ba 0x222a057c0af0d9a 0x6448a885f00ee) (w 0x9c05788b480ef 0x1d0c5c8842a815f 0x1bc405740b18ed6 0x7fc1d3809d1b82)))) (q (q (q (w 0x27611d86d90e3e 0x1ca07fc71f0de1 0x2164442886f05da 0x1c7c24888df11c2) (w 0x1cc43541558032 0x1ce38f849105da 0x1cc0fdc6d910a5 0x1ce343809d023a)) (q (w 0x21d4057c3a9015d 0x47436b815510be 0x1b640ff80ff013a 0x1ce03980190d0e) (w 0x1cc43b80af10c1 0x27408e86d702aa 0x1a1c36c81ff01fe 0x2b1a039c1ff10fe))) (q (q (w 0x1b5c36c88530536 0xbc179808c813b 0xedc34182d3155e 0x69c4e789690996) (w 0x24743b487e70e86 0x250c330822d0eae 0x214c46088b916f2 0x274366850f0a1a)) (q (w 0x22d437d86330d4e 0x21ac36b86d9004e 0x214a017c073116e 0x276367808d8526) (w 0x78c377835501a1 0xf3454880271182 0x21fc01780730d0e 0x21da017c9b11412)))))) (q (q (q (q (q (w 0x4fc56640af9566 0x2c443d18273027a 0x141c1498c3502fe 0x132c34140d18a1e) (w 0x2c440d389cf12d2 0x79207fc6cf023e 0xb12053c4d1014e 0x2a440078e65001a)) (q (w 0x1bbc1aa80a70dee 0x78c460801907da 0x118c126400d804e 0x1dcc3b1872500de) (w 0xdbc3ad87570b96 0x2942cb859306e2 0xc1409f89c10dde 0x230445b8ac51002))) (q (q (w 0x994153851103c6 0xbc36b88b90d4e 0x9c45a80731362 0x5e4196852c80df) (w 0x34037807f196e 0xbc36b88b90d0e 0x20ea006c0731362 0x26c401788c1131e)) (q (w 0x1cc4d881e3001a 0x59c07f400d804e 0x1fac3ad885305da 0xdbc03186610db2) (w 0x18cc2f386ef06e2 0x22e401388b50df6 0x105413281e31182 0xbc01386a7001a)))) (q (q (q (w 0x3636b89b100e6 0x155c2ae81150099 0x1b3c3be8ac3009b 0x70c33085e70eae) (w 0x1bbc1b78371129e 0x1bec46088b901c6 0x1b5c0068027116a 0x1a1c03989b1005e)) (q (w 0x9e00c862e801b 0x1b72017c0190c55 0x64457406f8032 0x29e00c854a80e7) (w 0x23b2071c0190e75 0x6442f40ff8032 0x55600c88e6823b 0x222a0f1c0190e7d))) (q (q (w 0x6446a41e58032 0x8be00c833483ff 0x159a11dc0191a65 0x64307423d8032) (w 0x9ce00c8330849b 0x6a213fc0191cc9 0x1f740c940198032 0x1d601680751b3e)) (q (w 0x22d20d4c56b1169 0x16c41d42838ac6 0xaae1f18154851b 0x230a0f4c1e904c9) (w 0x1a3c0e342b7801a 0x2fe18880be838f 0x13a08cc4b30231 0xbdc2a1404f8a5e))))) (q (q (q (q (w 0x8663758218858b 0xaca118c2e70461 0x140cf40d781ae 0xe2bb8002833f) (w 0x22d2167c4991169 0x127c45a42d38942 0xb662d188b485af 0x22d216dc5a71169)) (q (w 0x37c45a42e1892a 0x36606c88b481bf 0x22d2011c0231169 0x15a445a42e38aca) (w 0xb9e2a685b085cb 0x352073c54d01cd 0x1b2c23f40d59522 0x7262c381c885df))) (q (q (w 0xc5a026c6cd0099 0x2f449842f5852e 0x6040c586c1022e 0x5c27f83a3050a) (w 0x203a05ec29108ae 0x60617f886b003e 0x26a0c5ccf30075 0xa1627685c915f2)) (q (w 0x165c2c98573123d 0x12cc53089730b96 0x399c578846708ca 0xbde27686af04d6) (w 0x172c64e85731881 0x4fc2598b2a85f3 0x1d9c3aa82f90136 0xbdc22582850b2e)))) (q (q (q (w 0x13b457886af04d6 0x1d1c0d2874e8137 0x69622787c10f8a 0x6943df805f013d) (w 0x14642178107089e 0x30a02fcaed0ada 0x32448241078146 0x32619e834501ea)) (q (w 0xb8a135c38709a1 0x256a090c121006a 0x40c50642858a6e 0x34a417182291542) (w 0xbde59284b916a6 0x2c945018e9505c5 0xa0c6dd82e485f3 0x266420d89ae85fb))) (q (q (w 0x24143cb85e91256 0xc4e4ab89048617 0x77c0b943159936 0x1654102417386a2) (w 0xc662c882e2862f 0xc7e27b82d90bc1 0xc8e06f82db05c5 0xb8a192c2eb0a09)) (q (w 0x46c6f143278046 0xca60bd834e8237 0xcb613282ff1001 0xa0a197c0d905c9) (w 0xb641414331859e 0xb5c31f433585ae 0x1bfc07085c28673 0xd06167802c81c3)))))))) (q (q (q (q (q (q (w 0x18fa1a1c63f166a 0x1a5c19c43418682 0xe633a80388673 0x5ec01d8d3901b5) (w 0x18fc16b82d3059e 0x18fa06dcc1f1522 0x120c31f434585a6 0xd14548802286b3)) (q (w 0xd8e06a890c86bf 0x3a1b2c2cf0c89 0x189c00d438d971e 0xa0a0f6c1ed03de) (w 0x78c37841ef85ae 0x22ea1d0c6fb0723 0x9721d5c8bd14e6 0xb3c1d5425d8872))) (q (q (w 0xe4c38185910506 0xe4e4a483a10df2 0x8721d0c5971209 0x1bec46881e30d4e) (w 0xa0a10ec899110e 0x14a429685cf0972 0xb8c25c8d5c8757 0xebe1d5878505ca)) (q (w 0x250209cc1391881 0xe421dbc5e70cde 0xbb442943bf9d0e 0x7da1e4c26510fe) (w 0x65a1e5c01b005e 0xafc040802d0322 0xb7c1cb84d10582 0x201a1e9c2650792)))) (q (q (q (w 0x10a430085e70db6 0xe1c0bc83fd0a5a 0xa3a1eac3c90df2 0xbc1e581f3036e) (w 0x1be44d186db0036 0xf241328197009e 0xf4c014802b05be 0x22ac26a82aa805f)) (q (w 0xf5429683050972 0xf4c132802f07fa 0x3a1c37c83871346 0x37621e80dc805f) (w 0x65e4478303105d 0x221a0dbc303103d 0x12e40db8d8709aa 0x5e4135852d0852))) (q (q (w 0x1fc13283c90882 0x244141417987a6 0x1b646f483c501ce 0x2b405d81d905ba) (w 0x12e421d8c091bc6 0x13440bc818d0a5a 0xb7c220807f04d6 0xf4c01780290792)) (q (w 0x39e1828800805f 0x994017817990fe 0x6de52f8642805f 0xbf20f9c2cf05c9) (w 0x2d4c26a426b859e 0x1fc06e428f8a5a 0xaae4a488b681bb 0x214c45e83b114e5))))) (q (q (q (q (w 0x21aa181c8c31176 0x21fc45d88bd18fe 0xaac46143c59186 0xf4e2ca88c28797) (w 0x23621eac90912d1 0x1b342ae43d78e06 0xbf417c852487b3 0xf8e53e88c285f3)) (q (w 0xf9e1558e7110fd 0xfc61728b2505c5 0x1bfc200c595116d 0xeae1d586f08807) (w 0x268c37c83870789 0xbe617c8528880b 0x101e4478c3d1021 0x21fc205cb7d1001))) (q (q (w 0xd540178405116e 0x101637c838702b6 0xe1c16782fd0755 0x7e406443ab872e) (w 0x21fc43583330c82 0x1c044ab86670cea 0xe1c0ad88bd1186 0xeac4d18397094e)) (q (w 0x101a064c6f9080a 0x6dc0fc833b0e06 0xb942c88127018a 0xd5413282cf0506) (w 0x1be41cb838702b6 0x32420286f103c6 0x11c1d28908836f 0x2b9c14d8a1f1a5a)))) (q (q (q (w 0x215c436859f1806 0x2a144ab808f1106 0x2362023c15b1292 0xbc0db8047080e) (w 0xe1c0ad835504ca 0x78c35386330df2 0x30cc20286f10192 0x23e1d4886a808f)) (q (w 0x22da058c1690161 0x23c42940c98816 0x11c43f80c9011f 0x1be41c38355005e) (w 0xeac36d83e2808f 0x5a662d88c28193 0xfcc1fa81330271 0x20040b4813390fe))) (q (q (w 0xd5401780c9117a 0x1be41cb8047094e 0x4e673888c28193 0x32437c838710fe) (w 0x9ac29440c99346 0xf9c461416985f2 0xe1c0538169036f 0x7e606486f9072e)) (q (w 0x8346d18d551021 0x1b6c43f813907ea 0xbc29682fd059e 0x10f4023838706aa) (w 0x32437c839703f2 0x1be41c381b68273 0x11c36c81390192 0x21e2064ce87008f)))))) (q (q (q (q (q (w 0xf5c542886300a6 0xbdc141859102b6 0xbc1df81690a5a 0x1fc253838706aa) (w 0x1be41cb80470192 0xe1c0ad80c90796 0x49c08940538df2 0xf2c167828305ca)) (q (w 0x56c02986f103c6 0x1be41cb80c9070e 0xb740ec801c80a7 0x335401a8a150176) (w 0xbdc1f88283015a 0xe1c1df81690a5a 0xe5c06e807f0732 0xc4422080c90df2))) (q (q (w 0x21b2089c04700a6 0x21aa09cc8d9075a 0xf4c4618169960a 0xe1c08983cb0272) (w 0x110414786f90192 0x37403f838700a6 0x21fc37c8397008e 0x215c56c88d080a7)) (q (w 0x32c05840c990da 0x9bc19f833d0eae 0xccc09e8aaf147e 0x22dc42988bd10d6) (w 0x129c1f983f51126 0x3a1c6c186330696 0x11c02989b101ba 0x1be41aa8387072e)))) (q (q (q (w 0x1be41c3808f005e 0xbe02986d910fe 0x1bc2023c30310fd 0x4ca029cd37075e) (w 0x23e40088bd12ae 0xd5469b84a70656 0x22f432c808e8163 0xd540f480b102b6)) (q (w 0x268c01786f91186 0xe2465d80ce811f 0x2c629486f90212 0x892065cc5f022d) (w 0x34dc299813b0426 0x2d5c14140cf8df2 0x214c000886a8227 0x1c042c881130b3e))) (q (q (w 0x284067815b150a 0x7a4023808f0a66 0xd541014047805e 0xa4c067c5330df2) (w 0x7a4023884910c6 0x1912023c08f005e 0xe6c119811396a6 0x268c02341338df2)) (q (w 0x4ee1428d80808f 0x33a0dbc02f1075 0x7a40db813b1416 0x11e023808f005e) (w 0x11a047c63b10a5 0x14c37c40479866 0xec1ed812e80a7 0x2cb41ee82af0926))))) (q (q (q (w 0xe2c69b87850a46 0x2d4c23a40cf8df2 0x24c1d28a1c836f 0x12fc240865b133a) (w 0x22f440088b9158a 0x25c01d889310fe 0x6dc1ee8de30112 0x2d4c62f803d1076)) (q (w 0x230c1c5852d13ba 0x1b6c37c8d37094e 0xbc0238d8300a6 0x17542e780ce80a7) (w 0x8d2044c6f10bb2 0x9dc31f4037806e 0x2d4c01b8d070076 0x1e141ee80890a4a))) (w 0x360c02386db00a6 0x37805e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,314470319957642904091991719960),(1,3680006817038777239257711377067613293386104853),(3,220456510832658),(4,77077913200373682459181209),(5,7416460412427028340857),(6,17114734827),(7,959373385405841557),(9,382851602958426140),(12,7821959978038919389234),(15,8389091381),(17,873801142919979098),(18,224855228514332),(19,128108541313192),(23,139102516674741),(24,963150901760694301900329451550),(25,222656339492894),(26,15034212527),(27,5152358509531253861189305243230360),(28,1765480880501809182),(30,13020446739),(31,20106541037975305378573754555666178076),(34,1135012671294267447),(35,1139534415078621366),(36,72846082607973014214877320),(37,8301994212053134778540),(38,85232664893609171287957532),(39,1013427027637010588),(40,123160269275287),(42,12215083159),(43,72846562340409222574235817),(45,105561236906037),(47,18777434768838986646895778023351050305),(49,1824026574669226028),(50,562996688168656921),(52,436895898602479645),(53,954831846654042136),(54,42207877402310752732544359924974895141),(55,17047535798),(56,7158160958848528326809),(57,14228062292),(58,7527145386516227129506),(59,105565331324985),(60,15772033199),(65,279805581854608295471048106018),(66,29319919523408865856339994),(67,918837140468916378),(69,869297544567791779),(70,12214247475),(71,7859195780986818723893),(72,123160269275294),(76,72846082535912671397937305),(77,34156213151733584327417921),(78,100062135468085),(79,26039164956),(81,954852741670437013),(82,53331481862169),(83,123159866572952),(84,131406673731742),(85,2576175533086734860636024220344372),(86,1008911882332151963),(87,9297996775047603691573),(88,76472528043442371925803160),(89,242661940177835235316827701276),(92,927844889881985178),(94,40047699464044946055917370423402373273),(95,72846082571938719637774489),(96,972894630990749858),(97,824258248953847956),(99,101553901355201108105560096),(100,8634085135079397130322),(101,71032251125168654190321813),(102,1270046982769172501),(103,2821364169929508202900659597282145159011827861),(104,11053855106090751051190894625016532775526115672104),(105,122608902725799),(106,130857655820443),(107,27808430166957160193761330),(108,102814874558554),(109,8781708652004725186650),(110,959379434062127257),(111,102815008776282),(112,72846340713734968923897948),(113,1157564759124213952),(114,633898146676410077273455460526),(115,83571004416057),(116,9445746390015396536382),(117,2576103732866613917946353115611182),(120,8892235973167320187033),(122,1769956439361036347),(123,6166129846188831387078019269328925),(127,16107110512),(128,68725181661261),(130,1008911880453030037),(131,64079820763150776181948568),(133,554655173086694864564186710164),(135,8523096095),(136,382851601817575460),(137,129206039650474),(139,959373384130699413),(140,1769983378268446789),(141,5111647598890913620903675437465750),(142,12214796342),(143,3800322043949963690031),(144,70730425444587573009924186),(145,7121271975399778410646),(146,76773873942032803559751850),(149,65289853135151067010867236),(152,544964695325745172),(153,626468691649889722738983469212),(154,4686035980413936533557),(155,139103993381057),(156,9371954898022007578687),(157,1139527817203507353),(162,633887567320965733768578203806),(163,16980123835),(164,25692477869176789232009237),(166,9298113881829974696000),(167,97926607328967565196673060),(170,15704457322),(171,65300617398360823012605413912740085788),(172,1135035760233349177),(173,1144019870952112191),(175,72846340749793457857699976),(176,842274297536159913),(178,22971509263769393049149468),(179,218257487749171),(180,102263104979009),(181,56630352330787),(182,14462819367572122329153),(184,130857655967939),(185,1053945679448416410),(186,102266125508775),(188,105563317805113),(189,113262651236539),(192,9297996766251309277237),(193,8892344075503913148573),(197,7600932352364429648023),(199,60453375350180720883228744),(202,633898146676455121516401901736),(203,9371810772940340797497),(204,1058448728514576447),(207,1468230108203786275),(208,69825900961833),(209,14352138903129663479854),(210,279805581596367392537403703314),(212,122059347935322),(213,314465787518850528159203737646),(216,9372081002115880681535),(220,76775607953990680858509482),(221,8892402627246200119465),(222,8634112124236803612751),(223,8633941017688607113310),(224,8634112159975696490590),(225,14228111443),(226,1071985917353828522),(227,1153054011261837513),(228,563003286044024861),(230,8670897559533371244698),(232,8892344068356080853173),(233,62129319632943),(234,30694478234777786460753544253025833594314308223000),(235,100064081723457),(237,6863008520374881542175),(238,1058450378587398298),(239,103366643802266),(240,76170591776968593043112029),(241,1157564758318907584),(242,12885884992),(243,8486367065098930667583),(244,12215287865),(245,15436021862),(246,72844569826326987182211224),(247,129207516127322),(248,3615944689499939184691),(249,129206374842458),(250,38387859321730609516609591),(253,2089014),(254,1342131516721160231),(255,15033368672),(258,38388006895683750760808500),(259,314466089824101419159082418222),(263,9372026982563073835175),(266,76775054646251209176285279),(267,22971952030670855738851349),(268,1053965472335110204),(269,9445818464105330499755),(270,2865964299529063911394879347688001389902340140),(271,72846082535912671599206553),(272,4686036001303449288732),(273,8892344070555104092313),(275,11216124833512066236456),(276,16980213941),(279,864792845495894168),(280,572023676820955183),(283,7084405511049885106344),(285,64382384290980105672786084),(286,72846082666530256543350977),(287,9445818464107142906029),(288,571987942156083236),(290,46734747664413),(291,4686036001307006058524),(292,1144037462735388731),(293,3136320327037581959197),(294,1008923427942727861),(297,572025879065796667),(298,7121285485099551572116),(299,69825901027375),(300,12175328522440708546626),(301,38388006940721396436082718),(302,1040448625468580035),(303,9335011875773561086002),(304,97926570480519812097810498),(305,131956898398262),(306,120),(307,54431530131476),(308,1787965339506991138),(310,544971292596912173),(312,71939277558298949392384158),(313,4056957344718186047839883005968532),(316,117111478722713),(317,9372081019710080008285),(318,8265096213702239805504),(319,58035154771588933066358932),(321,14899822682),(322,117111747322009),(326,105565196853305),(328,8892344063958369771673),(336,37781736065328029788094490),(337,4686036011200463429685),(338,279808000370456427017458425900),(341,123153825882174),(342,27808430166961558038929445),(347,16175161470),(349,2064618),(353,8670879544035148996756),(354,4686035980413332348953),(355,3579091739247865643085),(358,571987942693027871),(359,129206375243866),(360,307032101694791467132395077668),(361,129206240960602),(363,129206509461594),(364,123710025097306),(365,123710024704090),(368,112713566543962),(369,14899429466),(370,13557252186),(371,139653010939995),(372,8892344059559786389657),(373,8523595823),(375,3652874208093711826997),(376,9371765736944067092537),(378,25390246369237135664635928),(380,1053961074356207706),(381,954873084246294680),(382,111063157874778),(384,83419017873729301931819029),(389,2576138398814971036839143815856158),(391,846777347407716521),(393,1765480877078724638),(394,14462819364271641051182),(395,38388006895682651182071860),(396,10335543386),(399,9445818456958437687386),(401,123707608784986),(402,14352138905328888275009),(403,999905782454829146),(404,927847638728401050),(406,10201014325),(407,111063225049178),(408,129207516110938),(409,12483739699),(410,129207717453914),(412,129208120107098),(416,1071985915474444378),(417,1071985916481077338),(418,130857655885914),(421,2089050),(428,72846562340433412971045033),(431,1071985916481069146),(432,12483723315),(433,8781708631113802932405),(434,129206374973530),(441,9445818464106941522125),(443,22971952030670855738851356),(444,8892389116999288594608),(448,8634112159975964926046),(449,382843905034723349),(450,112162871140533),(454,64382458077957500022628501),(455,959378883769442473),(456,1144053409680982208),(457,9335133488361427968062),(458,16980517057),(462,596756921522908011636685324451),(463,9371765728147974070329),(464,14462684255185053270062),(465,70126220906305177406480579),(466,56630956286002),(475,62129319829577),(476,69825901060143),(478,1058449279075770522),(482,1144046262452486330),(484,12886392889),(487,113262651236535),(490,31132717862440461429620754),(492,414381198463623194),(494,1058448729051619482),(495,382836758209134611),(496,77380144655275690619691168),(498,58829375463459),(499,1008911882130546779),(503,72846082535912671599263897),(504,128656082157658),(508,70730425426569326612176995),(509,128658296528934),(510,864795044787560597),(511,9371810780640545595444),(512,123153825914971),(513,123153826037851),(523,8892389092256921264297),(526,29319919527914665916350508),(533,4899495972),(544,959367338091905177),(545,864791195288543289),(548,414377899526168605),(550,69825498677279),(556,122608969900226),(558,69826370871343),(559,69826572197935),(564,69825901379663),(565,38388006922696549210505244),(567,5704925261),(569,46733002711075),(576,69825095802911),(578,572013784102199369),(579,572023676820955167),(582,8892344075503443386521),(589,72846082585455016682127541),(594,68725584338968),(598,571987942558785577),(600,32039412254177979615526942),(606,68725584076829),(609,101167217778845),(610,1085491218744877225),(616,959370087005331609),(625,571992890830946335),(627,508960090381574223),(628,698093680531562549),(640,1765473183786131486),(642,14352138905328686735406),(650,7158151941202839290006),(651,53881774563364),(656,132506923622570),(675,9335025395927621263513),(705,125239032658703183214094897747641415933970),(706,123709353992393),(710,29017651170518961221894172),(726,1058472919851032734),(727,29319845709415371904483362),(729,9445818464106874151081),(735,8670888555083097137327),(745,8892402623949342900385),(759,60480321019942),(780,139653681111143),(820,131956831281259),(840,959372836052836505),(889,100066833408057),(903,8486457105753718923357),(914,33852911673072115048087580),(918,50583239548948),(931,216058464321554),(932,26374594578),(933,218257487577106),(934,220457182003228),(935,224855362748446),(939,213310356422684),(941,217708402933788),(943,222656205258780),(945,213860246470686),(947,217708537167902),(949,3186987),(950,72844901930781155104465056),(955,3219755),(958,3186971),(959,3219739),(962,98966449619093),(965,3318049),(972,864793395251372142),(979,463906499706937385),(985,698225990808482368784529850389),(990,3252549),(991,3187015),(995,3187019),(1003,191869879681052),(1007,828761848514101396),(1102,918840439003775129),(1141,68725986828317),(1146,8892344068356080902325),(1152,9371999958213174616116),(1153,130857655902403),(1154,215509513912350),(1155,2877989338365145890834),(1156,31132717844420014532444178),(1158,869299194237984922),(1161,3136257270044453732370),(1165,167680623869980),(1166,216059135492124),(1175,1076469725167837367),(1177,112163139592373),(1178,53881774612516),(1179,128658296528958),(1182,17114833089),(1183,6912770084),(1188,69825498669118),(1189,1148524020402397338),(1190,14966317118),(1191,68725651284027),(1195,8523472958),(1196,9371950397727291392174),(1198,14966317166),(1199,21104029974469335514477812982061695000),(1202,572010485164761120),(1209,508960090515644448),(1212,69825297129527),(1221,33854018603831621241389086),(1223,68725651284021),(1225,544971292999589924),(1226,92367097372725),(1229,29319329160039565072105505),(1231,4685765759488022167590),(1233,16980517089),(1235,959370086870974617),(1240,17114833137),(1243,2072637),(1244,12818833502),(1247,50583239802953),(1248,436900847075991577),(1251,270246767524913172),(1253,105563922063512),(1262,9335011876332646129820),(1263,292766964819337252),(1267,1135006073419169829),(1268,69825297080375),(1269,69826169856094),(1271,69826370871355),(1282,53881573171253),(1283,15705358435),(1284,2089080),(1285,102266796671027),(1286,7084401006900703273116),(1291,923343489412317364),(1296,7382818854),(1297,72846562326919315621159088),(1298,131955623436372),(1300,123156108107928),(1302,1058450378654703779),(1316,562980743304069149),(1317,69825498406943),(1318,69825498374175),(1319,571987942693027887),(1321,68725986730013),(1322,26374807580),(1323,1071985917823385756),(1324,562980743303954461),(1325,1058450378654703789),(1327,132507192090782),(1344,918840439406518426),(1345,16108044413),(1346,864793395251372126),(1348,139653681234045),(1352,130857655820451),(1355,8486367067297819705436),(1356,4464440855001540362265),(1358,819747501359702073),(1372,752701396169895883961522225160),(1373,9445818464106941243567),(1374,83419460514522278003908626),(1375,1906771832616264286537480967405586),(1376,23576414872910430543773720),(1378,1884259),(1379,15435710514),(1380,126458065084500),(1393,38386272807148185243189276),(1394,563016477834649641),(1396,138554572750906),(1398,53332421550100),(1402,11476992165),(1404,436900847008981065),(1406,2398342472750139326484),(1407,123709353959620),(1410,69825297129531),(1411,4575296991717451202588),(1416,218259165700130),(1419,213860716535842),(1422,116555078336566),(1424,1769967986112372780),(1425,50033483989069),(1427,69825901322319),(1430,810733705035440277),(1431,572025879736836155),(1433,3136239257296285614109),(1434,130857655820461),(1437,1917027),(1440,69825498677327),(1441,46734747705364),(1442,1966205),(1444,50583239565331),(1445,1967604204936899590316472741904412),(1446,240186060172929849473211006996),(1449,13624737989),(1456,499930348118155272),(1457,216059739791394),(1459,68725181423645),(1464,68725181472797),(1468,68725986779165),(1469,69826169856062),(1472,123159329726664),(1473,216062424088604),(1477,562984042241605677),(1481,737844302235972945069583220773),(1484,423388948615307290),(1488,1765463285496799278),(1492,5503361059),(1494,1139539911093215405),(1498,314474552489445781036144640044),(1503,959370087072440473),(1507,3136257265096450080786),(1509,50583239802930),(1512,130857655820463),(1520,1751970081485447198),(1523,4685905389768638054430),(1529,3578961118364051087389),(1531,68725584338964),(1532,68725584339004),(1533,50583239802947),(1534,1139513522209980564),(1536,53881774465043),(1544,3136275286093304504340),(1547,69825095778335),(1548,68725584134173),(1549,68725584175133),(1550,292764765661798420),(1551,129208119943343),(1555,633893007081312119729128022171),(1556,30789882634260),(1557,2804202359321729925138),(1558,16980385985),(1561,17114833121),(1562,544968543952085028),(1573,54429852565557),(1581,69826572410959),(1582,918837140670292132),(1586,23576045938032805247467550),(1588,306275564543836180),(1589,118761551470745),(1592,562985691710423069),(1594,49515893021059882311932294552961187875),(1596,35738289111085),(1602,69825901109295),(1604,68725181521949),(1606,1917041),(1607,7859195713916340969522),(1613,69825498456095),(1614,6510190624),(1616,878300893853974677),(1619,8523669551),(1622,16980074677),(1623,9445746397715199697055),(1625,571992890495377446),(1627,959366237774971033),(1628,69825901371471),(1629,810737553594581141),(1641,7822284280644410130516),(1646,837768498012176421),(1649,2576143350272859847990536810676254),(1654,864788446912536744),(1666,1085491219281576092),(1674,1058456975590129826),(1675,1013427027838517396),(1681,31132976175410885589000222),(1686,38387527320874626991898654),(1688,105564391546937),(1690,869298094726373546),(1691,139101912670395),(1694,131956831412335),(1699,123709353566356),(1701,103912238227547),(1703,1153054009718202543),(1705,869298094726373530),(1711,117111142949015),(1720,72846303896839356083912840),(1728,16980213947),(1729,1966314),(1733,128658296840260),(1739,2064624),(1744,139654890078334),(1746,8892402623948336406704),(1749,869298094457921700),(1765,1135019818925662394),(1777,873787398487720084),(1779,8486367067301645451320),(1785,1144037463138140328),(1787,4686017986905946644521),(1798,864793395117137981),(1801,1085480772847411358),(1810,1917053),(1813,132506923622602),(1819,959373384130732181),(1824,123709353599129),(1852,105565599555694),(1855,9298167936026860560442),(1858,128658296528990),(1859,123709353795737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2440891 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40c2968b5305c9 0xd5c64740538212 0x20ec196887f10d6 0x226017803706c2) (w 0xcb443f8afd10d5 0x24e01783611076 0x424650843f0111 0xbc01b86f9142e)) (q (w 0x199c73c88c28113 0x2242968d171206 0x360c01786f9142e 0x151c0654037806e) (w 0x14945a98d471b06 0xf12044c0370a66 0x149403e80890266 0xdc299802f1a8e))) (q (q (w 0x149421e8d80806f 0x16404940898a5e 0x2241e240938a52 0x83c0bb4097806e) (w 0x1b6c37c820907fa 0x1f408b804f012e 0x149421c85290126 0x11c01b80890a5e)) (q (w 0xde02386d91346 0x1f405340478722 0x3641f8852d0a4a 0x1e141f88524809f) (w 0x23c41d407d814e 0xffc04682b28113 0x6d430b408d8e06 0x2261468088811f)))) (q (q (q (w 0x24e16e819b07f5 0x22436d8937074e 0x1f42928d5f016e 0x226146808c80fb) (w 0x240410e89eb1171 0xa3430086ff0456 0x22404bc6db140e 0x10a45a982830b22)) (q (w 0xbc375805900fa 0x34dc25383550de2 0x23a03ec0370df2 0x15413981c10c3a) (w 0x2260d9817680ab 0x23e11b80270d81 0x1b6c0478d8b0111 0x164401a80a900aa))) (q (q (w 0xd2406f802308b2 0x12ec14180ad068e 0x10a45a983f113ba 0x1f4294852d014e) (w 0x11c02786f91a6e 0x107201ac02f006e 0x2be433c87570ae6 0x6fc60e8325031e)) (q (w 0x93c41d887f116e 0xa3415584030dfa 0x18d43668abe809f 0x18040c3821d0566) (w 0x22dc503883b037a 0x10ec65d803d0db6 0xd5469b838b094e 0x1494214804f069e))))) (q (q (q (q (w 0xcdc37580a70f0a 0x100c37e824f0de2 0xa3401a82ab074e 0xf602c8037005e) (w 0x2dc04686db0125 0x100c37e85251abe 0x16414682ab074e 0x10a404b808c809f)) (q (w 0xd5469b84a7009e 0x1bac02c803d0df2 0xaac20186fd0de2 0xdc017828d006a) (w 0x13e0eb887e807b 0x15615584030dfa 0x129c04b407d806e 0x10a403e86f91a6e))) (q (q (w 0xaac37e803d0a5a 0x1bc437580350806 0x994461802f006e 0xd7c06f8a5e806b) (w 0x22616782e5007b 0x38ac108845b04e1 0x4bc5a984bb038a 0x1e146508b2d0a4a)) (q (w 0x2a4408b80a7020a 0x378c270818a811b 0x38ac108834908b6 0x29c5a984bb038a) (w 0x5c404685290a5a 0x100c1d386671522 0xb9c46180890556 0x1be469b838b0112)))) (q (q (q (w 0x11c01b802f006a 0x21ac14a825e806b 0xa3417c85231076 0x3374300408d805e) (w 0x136c0dd824907f2 0x2440548381150a 0xfc414181270b22 0x234296842916a6)) (q (w 0xdc01a8047005e 0x7dc6f9408d84ca 0x2d405b86410d62 0x44c2968525014e) (w 0xe6c50682330472 0xbc37886f900a6 0x23e01a8047006e 0x236047808d1185))) (q (q (w 0xac2047c1391105 0x23c1b0806d136e 0xbc146883b0556 0x11c0468035006e) (w 0xbf201ac8c304ca 0x10f410a404796a6 0x1b601786f91a6e 0x78c37c80891a6d)) (q (w 0x32ec090408d8de2 0x10f4142852d0f0a 0xbc37c8d370716 0xd403689b9011a) (w 0x1b6c45c406d806e 0x14b2047c619011b 0x10f427d815d019e 0x2c437c8d370716)))))) (q (q (q (q (q (w 0x23c37881e30276 0xd4173840300fa 0x230c036802f006e 0xb8c1d684e8806b) (w 0x164441d887f10d6 0x1f6169825c80db 0xd4036816910fd 0xdc01a83e7005e)) (q (w 0x1b636b80359186 0x5ba047c037116d 0x143c588890902fe 0x80414983a50d9e) (w 0x1b643bb876710a6 0x26c28086690ce2 0x196c36b8ac51172 0x23c2cb85931126))) (q (q (w 0xcdc41d834b117a 0x23e01780351362 0xa4c1db811f1335 0x22e457c89730cb6) (w 0xd2c44988bd10a6 0x22dc41d806d0db2 0xd44d8828d011e 0x23e43f802f006e)) (q (w 0x992048c6d903d1 0x6941ea408f811e 0xa4c1d286cf0a1e 0x22e456281fb0127) (w 0x164c230834b0dae 0xd2c45e88b70b2e 0x23c01a89b11076 0x266a04bc037005e)))) (q (q (q (w 0x17142e184e709d6 0x5fc13086008153 0x15543ad80850f7a 0x2a42b785730aa6) (w 0xa4c08f86cf074a 0x14440fd80858cb6 0x26c445e84610696 0x21fc36b88b9158a)) (q (w 0xdc1468097116e 0x23c01a802f1076 0x164c049408f84ca 0x24741d040938b2e) (w 0x266c2e585c90ae6 0xd540e580d0812f 0x1bd46f388b710a6 0x1b3c35387190a1a))) (q (q (w 0x1b41a58a071b06 0x282c01b828d04da 0xbc01a883b011e 0x74c1d48b92806f) (w 0x2c4445c88530f36 0xd5c4c98ac702fe 0x18cc00688bd10d6 0xd441d834b006e)) (q (w 0x23c0178a0b00da 0x19641db8096805f 0xbc43f403789da 0x26c3388036805f) (w 0xd436c802e806f 0xbc5048034805f 0xd614b8268805f 0xb419380d90779))))) (q (q (q (q (w 0xa0c16782d31a6e 0xb645e8803a80db 0x23e59a806d05b6 0x2f9c2838245013d) (w 0x25e44984310ec6 0x26e33a86730b76 0xb641c580d90399 0x43459a806d0682)) (q (w 0x26e333809b0902 0x25e33a8673012d 0x2a642982ed03b5 0x25e2dd809b012e) (w 0x228c04b866d0119 0x25e6c188bd005e 0x146a04dc5071645 0x55c1fa857901e6))) (q (q (w 0x2b6283809b01ea 0xb8a058c5bb17cd 0x1a6434b803b01be 0x2d459a806c816b) (w 0x25e04b8700816f 0x122c2af80cd1685 0x23c44985070c7e 0xe43bf8b1d10d6)) (q (w 0x23e333866d0dfa 0x228a065c2db0075 0x1d8c04f40cf805e 0x141c37f82450b3a) (w 0x3444ae806c81a3 0xea036cbad0862 0x1b444940d187ba 0x1a5c06580b480db)))) (q (q (q (w 0x1b443540b58d32 0xe9c017808f019e 0xec41d983ad076a 0x21fc04b88bd1b06) (w 0xe2c06c80b880db 0x2dc1a082db05b2 0x230a047c0b5166a 0x214a036c26500da)) (q (w 0x72c36d81ad1966 0x1d2428b8746812f 0x25c40f818507be 0x1e5441d805b1752) (w 0x141c24080390066 0x19d4339866d011e 0x32b4067866d1172 0xab204bc8bd1b06))) (q (q (w 0x10bc20f86010a9e 0x2d628386cf006a 0x24742fe85750a3d 0x1d2459983df00c2) (w 0x1f1422880b50d96 0x316c482874f0ece 0x196c301808f0a0e 0x614041893e80c3)) (q (w 0x2b14510846918ca 0xed41d880611172 0x1bfc380845f08e6 0x1b4230883b00b6) (w 0x33c04b88bd1b06 0x7ba030c87f195a 0x184132406d8b22 0x20e36d81e880c3))))))) (q (q (q (q (q (q (w 0x2c2047c6db0151 0x19cc0478039015a 0xe643583ad0cea 0xbb4047c6db10a5) (w 0xbc45e88a30072 0x39e443f8d3d00c2 0xe6461826500c2 0x1861fb822707e9)) (q (w 0xb8a01cc9a30071 0x18740ca40979396 0x20c41ab884a815b 0x262c1218a4f07e6) (w 0x21fc50581e90152 0x34b2054c79912ae 0x2de24080b5949e 0x2e614c8bc703e1))) (q (q (w 0xa541ab8b931325 0x37e01c88b681b3 0x3d64cd8b210b95 0x1a2081c0390721) (w 0x1b6c1e440698496 0xfd42188448820b 0x1d5c07a899b09de 0x1f3c32786511642)) (q (w 0x228c43f81030d4e 0x2f8448286fd005e 0x3d62cc859b0cf6 0x3d438083b1011d) (w 0x7f2047c87f020a 0x27bc5d0830b0eee 0x18242f78b7b190a 0x2cec04788b90cee)))) (q (q (q (w 0x166c2cc887f1176 0x23e01c840101be 0x3a1404786db009d 0x3345cc404f811e) (w 0x13c461408f8a36 0x2c5c49a819e809f 0x14243ab8c2b0f7e 0x1e7c03040f58a16)) (q (w 0x141c0474105827e 0x16540b684810efe 0x15fc163408f8ada 0x43b181048213) (w 0x1e9c1dc8a4b099a 0xbb44348cd313d2 0x21f442888a90762 0x95c0d54001914e))) (q (q (w 0x21b446782ed0536 0x166c05a410590ae 0x21bc176829b13d2 0x2fec0b3411790b2) (w 0x348c4cf411f8d9a 0x1d9c590811f0d9e 0x16642cd831518f2 0xbb42f382570e06)) (q (w 0xcc411441219096 0x2a1402781278b22 0x2564193412f995a 0x307c5488d37069e) (w 0x18fc1678345007a 0x4ce02781030d0a 0x180c099815b0151 0x40c02786330d4e))))) (q (q (q (q (w 0x121c5f340a9825e 0x233c41e83b1190a 0xc644bc413390ae 0x2a44193413990a2) (w 0x1c0c3338591068a 0x145c01a413b8e02 0x2d8c5a586cf030e 0x241403485e708e6)) (q (w 0xecc1ff8cb90ece 0x326c09c813b03ce 0xe4097828d0266 0x40c01e80a9005e) (w 0x2d8c4824069809e 0x179c65c84730d9e 0xa4c09d83c10786 0x220c4268835110a))) (q (q (w 0xa34027806910fa 0x2a40178039025e 0x20c469182ca80d3 0x1ddc2f380d90d9e) (w 0x45c33f89050242 0x282c3cc8c9b12ae 0x348a082c28d020a 0xb2c5028a4b1972)) (q (w 0x20d443288850bce 0x40828883109a 0x2a4034815b1416 0xe4017812f051a) (w 0x13c31981030d4e 0x13c15b81028003 0x4f41ad83f480d3 0x600080688153)))) (q (q (q (w 0xec01682d7065d 0xd3c1a883db0416 0xf404483dd1a6e 0x236046800080d3) (w 0x1d5c23780a50601 0x4163b1876f169a 0x1a443581271609 0x45e081804f0002)) (q (w 0x255c64d8c851695 0x20cc63c8bf308e6 0x36463c81048243 0x2a44ab83150eee) (w 0xa340908a4b0772 0x33c06f808d022e 0x13c00080690c66 0x1a4435408d8206))) (q (q (w 0x13c000808d075a 0x99443f88c30206 0x11340478ce28003 0x2c142b685950a0e) (w 0xbc45180df0b2a 0x13c31981030d4e 0x106425840698002 0x14642ab82eb164e)) (q (w 0x141c2268ce30212 0x21f4441827d0b2a 0x1a9c01c802f00d2 0x4081804f0c66) (w 0xe661980019186 0x1c06387751579 0x146408f842f0fa6 0xf9460086cf0136)))))) (q (q (q (q (q (w 0x15b42f48aed137e 0x22b4472885d0a0e 0x1924003c8d31112 0x41a58039054e) (w 0x47c5e5404f805e 0x3142ae848f0f96 0x139c5fe842f02e6 0x15b41c380590a32)) (q (w 0x234442d887115da 0x33c04d8507009e 0xd2c01c82a7000e 0x2f2a027c02f0002) (w 0x15b4324885b0536 0x141c02783370192 0xd2c1538007019e 0x1e01780390002))) (q (q (w 0x1e00389b10001 0x1c027c6d90001 0xd2c2b688b6800f 0x16606780010072) (w 0x22da034c6d70001 0xa94304408d8072 0x22f4273865b00be 0x26c4df85f91172)) (q (w 0x23403485070a32 0x1c006834b00b2 0x1e43f80cf0002 0x1660c3836913bd) (w 0x1a40e18a070139 0xbc37d80071076 0x99c15a405f8002 0x2ea42f5808d8292)))) (q (q (q (w 0x23e365809b04da 0x21742b6865b0b5d 0x23c367829310ae 0x24c042408f9752) (w 0x22a44568059006e 0x229c43e88511592 0x166283808e806f 0x179c1c18a0505a1)) (q (w 0x221457685190526 0x164441827d109a 0x1b5c01b85070136 0x34146883b0696) (w 0x401786eb00be 0xde02780070072 0x31d2027c0b90d9d 0x2f1c489876b034e))) (q (q (w 0x2d2428c8357013e 0x179c00c80d70cb6 0x141c1498b3303a6 0x15b408e81e900e6) (w 0x3fc36c81eb00e6 0x79401c81ff00d2 0xd2c003883b006e 0x6201cc001005e)) (q (w 0x1b640f5811d0526 0x1c41d834b005e 0xe4006815500d2 0x30b4000c0370002) (w 0x6628388a2800f 0x14a2017c1470001 0xeec1c94037808e 0x1c01788b710d6))))) (q (q (q (q (w 0x1b6c09b400790a6 0x22f464680070002 0x24f400040079186 0x70c3674007800e) (w 0xe60bd840e805f 0x11e0a583d10821 0x600383950001 0x1e40f81850221)) (q (w 0x19414b8299178d 0x10ac3a540598d9e 0x4460405f8eb6 0x1474177805880cb) (w 0x1660338c29162e 0x32a034ce2500c9 0xb40a88183063e 0x288c1b9823f0502))) (q (q (w 0x1cdc342861b09fe 0x1cc2d982fa80e7 0x21639b868517ee 0x19c042804510a5) (w 0x1b6c03480651002 0x1a415b80011076 0xdfc01c40459146 0x16602c87568073)) (q (w 0x19e43f82a310a5 0x28425280731186 0x20ec03480450db6 0x12b440a404580ca) (w 0x10ac0a440738462 0x207c44981851822 0x198c00384730202 0x230c03387370b66)))) (q (q (q (w 0x20ec04180690d0a 0x228c36d804500ca 0x592003c2650dae 0x13a022c6010456) (w 0x2d9c3308757162e 0x164403404f8cc6 0x1b2c2f381011796 0x2d9c239804f0d92)) (q (w 0x1c032832d0cc6 0x179c02740599076 0x13a041c4731172 0x34c174408588e6) (w 0x2654246829101e2 0x20c032408f80b6 0x20ec02c808f000e 0x2ea4009889280b3))) (q (q (w 0x22e42f38b67009e 0x1c41d805900ca 0x2d9c05c40079146 0x4e23986cf0cc6) (w 0x232003c00704c9 0x1b242f685eb0202 0x1b2c3668012809f 0x4c02780848027)) (q (w 0x228c41d80650cc6 0x1604154872c8027 0x2d9c2268246809f 0x1b6c45b85811172) (w 0x4c003883b03d2 0x13c2f3802e80b3 0x19402c88d911c6 0x4c0f4883b0db6)))))))) (q (q (q (q (q (q (q (w 0x4c0f486d9000e 0x1e0008d971146 0x2d2009c0011b2d 0xe2017c3bb059a) (w 0x1b1401684f702a2 0x3904016403986f2 0x5c05e8489087a 0x5e29784ff0c3a)) (q (w 0xae2027c7d70b1d 0x81a02cc0fb01fa 0x53a041c94905d6 0x1417a85ed1532) (w 0x90413a81cf035e 0x16746714085830a 0x67437689051622 0x2140e78c35090e))) (q (q (w 0x1e5448e864d030a 0x1e9413a875b0f7a 0x198c25e86610ebe 0x194039881f011b) (w 0x1c28883ed0db6 0x13a039c83b0c06 0x1174282404f80b2 0x1204583875717c2)) (q (w 0xecc2ce8906811f 0xf641fa85590832 0x3b407986cd052e 0x271c15886010086) (w 0x13c047836b1896 0x1043a540438902 0x17ac3d9855d0f02 0x180463486c90bda)))) (q (q (q (w 0x8425984b50952 0x31e436d81b08043 0x2592020c001111a 0x23c021813d00b2) (w 0x2bc19b80210082 0x144441689e7111a 0x4039883b000e 0x214118808c8043)) (q (w 0x1d7c3d287951032 0x198425e875b0f7a 0x1b342af40418cc6 0x6144e382b1019a) (w 0x167437f84c7103e 0x4d424083b3120a 0x1d5c3be804106da 0x180c00f84bd123a))) (q (q (w 0x1cc01086610cc6 0x8641d80070a22 0xac458886ed0f65 0x4401a82f50262) (w 0x1d6c57281850856 0x198c25e874d0f06 0x8446140118cc2 0x1a1459a80388043)) (q (w 0xa2439b88bb10d6 0x7c32688bd0c3a 0x22dc2b880e0806b 0xd420182ab0dfa) (w 0x241201cc2890c3a 0xbac48e84871682 0x15c42ca866110ba 0xd401c88d30db6))))) (q (q (q (q (w 0x20ec33184bd0042 0x1b6c033402180ca 0xe65c0863e806b 0x19441d80210069) (w 0x23c415b8e248043 0x86000802111ee 0x389434280db10d5 0x20ec03288bd003e)) (q (w 0x32c19340358042 0xce41a28c1f1522 0x1e467640418d0a 0x190430d84ff0d82) (w 0x29242c640438d0a 0x383436d8a0b0dde 0x389433186610082 0x19400385bb0a22))) (q (q (w 0x944145404f9076 0x19e320823f0d7e 0x186c5c0821b0329 0x1a14320863f00ce) (w 0x38c03280679c4a 0x401a8021009e 0x25c2ee404f917a 0x13fc36d815b129a)) (q (w 0x323a00bc0170a5e 0x282c4a6828316a6 0x383400b86db02b6 0x389200bc0071076) (w 0x378a00bc0170082 0x2a441718e3700a2 0x1a140e3834301aa 0x7c4358e2500fa)))) (q (q (q (w 0xe601c86bc8083 0x38c0208e250d0a 0x1c30e8065002e 0x13c01a80211076) (w 0xce42d640178002 0x7c54188730646 0x4477883b0042 0x1bbc0fa82628043)) (q (w 0x22241b6802111a6 0xd441d801711de 0x19432b88c30002 0x306c3ab40178dae) (w 0xb6470940218346 0xf452f82e30d7e 0x10a457f40358646 0x2ae2020c185127e))) (q (q (w 0x1f1c3d0848f0022 0x198c25e8757123a 0x224c2158035030a 0x6144358041004e) (w 0x1a9c00f86330a22 0x179c234873707da 0x4640f88b90cc2 0xd60c2812b10fd)) (q (w 0x88443f82c51001 0x61401a853314b2 0x4445c8663103e 0x20ec6cb8017000e) (w 0x230c000806500d2 0xd600b88b88023 0x174c16c82cf0289 0xf452f82e305ca)))))) (q (q (q (q (q (w 0x2b8c60b40418646 0x179c234866108d6 0xd9c60c404f8cc6 0x39203cc04f00e7) (w 0x1cdc435885300ae 0x13f42df40578512 0x15a03ecda501ca 0x11ac086848714be)) (q (w 0x11a403c883b097a 0x21aa02bc5e70cc6 0x15c41d801f0082 0x44144873700ca) (w 0x106461803500d2 0x1984331802110fd 0x3dc3774057994e 0x88401983710f4a))) (q (q (w 0xce2f38469194e 0xed4638891b00c1 0x19843318033021e 0x66401d4033994e) (w 0xb8c2c882d90e06 0x21944438323007a 0xcc41a801f0c9a 0x230c35381cb00ae)) (q (w 0x1940088041006a 0x3471240118026 0x2d1400880650083 0x7cc540401180ca) (w 0x18616b81a880af 0x21ac02bc03d00ad 0x81c2b888bb10a6 0x29344f5870307da)))) (q (q (q (w 0x22dc52982210b36 0x7c3318011194e 0x19401a883b1186 0xcc0c28058806b) (w 0x294c1ba88830dde 0x22dc64d887e80b3 0x1a9c33180590442 0x88202cc0011182)) (q (w 0x20d43318c9b11d6 0x402c8847107a 0xd4c1d3803e80b3 0xdb41ee821110c6) (w 0x447b801f10f2 0x4b40ee811a807f 0xb5c01f803b00a2 0xf417282e305a6))) (q (q (w 0x263c6d088790ae2 0x223c00f8a530cc2 0x16447b884911b2 0xd400880070a22) (w 0x4c00b88b90002 0x4400682ba8023 0x460008d970002 0x203a00bc73700f9)) (q (w 0x443040358002 0x14600080e2807f 0x368202cc0011b95 0x473f40698002) (w 0x2160008ae880fb 0x532046c00103c1 0x413d408f8002 0x25e00081588127))))) (q (q (q (q (w 0x992000c0010301 0x2e0405640118022 0x1a1460f863f0072 0xf419a80d08073) (w 0x2cd452b409b8646 0x16542b88082813b 0x6a416b83288107 0x96c102409f807a)) (q (w 0xbac2268b411316 0x2a62b885950dfe 0x2b65bc8a4b0441 0x21ac02b8083116d) (w 0x389400f83ed0592 0xa340f488c300ca 0x7e132883b0022 0x13dc00385330bc9))) (q (q (w 0x7a41748153079e 0x5a003c7370022 0x19341e3880914be 0x265414480470002) (w 0xbfc01a82df0e6e 0x265402d800703d2 0x99441d801f0022 0x404880108003)) (q (w 0xcd401d40018026 0x96400140078646 0x5e1be8a5a8023 0x220a00fc2a70001) (w 0x2214432888f04a6 0x13e02788d880af 0x215a02dc571062d 0x198c05688231bee)))) (q (q (q (w 0x329c33180208107 0x233c3878a968043 0x21945da841c8123 0x1b0a03ec86d00fa) (w 0x11c057ce2514be 0x40e88737061a 0x2fe410b8bf6808f 0x32bc05740b5803e)) (q (w 0x439b82890092 0x293c4ab80ea8173 0x2f61dd829b13d2 0x31616782fd0585) (w 0xe9c1e7806d0e05 0xec16d828280db 0x11c24d8281059e 0x47128335061a))) (q (q (w 0x389445b806d0026 0x21ac03c8663015a 0x126c062800080db 0x419a83cf061a) (w 0x22e403688c2818b 0x14bc060406d80de 0x2f442940c18002 0x1b60368064817b)) (q (w 0xd741d684e30161 0x1e4056887f116e 0x1b4653866310d6 0x1b603288c31172) (w 0x1b202dc01f00b5 0x12943ff406d8082 0x4c0368064818f 0x32613c800080db))))))) (q (q (q (q (q (q (w 0xc4a066c6db00d9 0x2de41dd8a4f123a 0xccc3318a4b0cc2 0x33e46188b710a6) (w 0x16140bb82090095 0x30400081b5031a 0x13fc30d852f0746 0x10e0218e248097)) (q (w 0x1d2042c0cf0109 0x2f446140c18322 0x21aa05ec5bb10d6 0x2f404240cf965e) (w 0x2f606788c2810b 0xd62017c29b005d 0xbc42940cf8d0a 0x230c036860310d6))) (q (q (w 0xd2c31986db01a3 0x2172069c06d0d4e 0x1b6c042402f805e 0x2161a580d300da) (w 0x1b5c353863301a1 0x21ca068c0cd00da 0x1b430188f1005e 0x21431980cd017a)) (q (w 0xbe03686d701a2 0x15c464d8b411315 0x100c45b824f0152 0xbc712406d8556) (w 0x8f403d8d04805f 0xec09482db0176 0xa04143831f081a 0x1cdc18e809902a6)))) (q (q (q (w 0xe3c000407b8002 0xbe0178064810b 0x2012027c04f119d 0x201a054c823060e) (w 0x2ee5258b79048e 0x2ec179824710b1 0x201205ecb791496 0xe7c05e885705e6)) (q (w 0x50464e8b82817b 0x1e2c4358a4b16f2 0x28418487ad0f62 0x72c16483ed005e) (w 0xb8417e40cd803e 0x10f4296838d01a3 0x3a069c001071e 0xaf40f681b301a2))) (q (q (w 0xa2421e852d01a6 0x932068c001071e 0x406880a7006e 0x24cc17e82c0806f) (w 0x28c03a40a78002 0xb04204830f0986 0x29c16982d7079e 0x345203ac0011266)) (q (w 0xa401582cf020e 0x33401b8e2500ea 0x4144802f05be 0x2272014c8b71186) (w 0x29c16982bf00e2 0x48a01bc0011266 0xd9452f8175012a 0xdc01582cf0c7e))))) (q (q (q (q (w 0xae01782df1c4a 0x2ec18382531049 0xbc01580a910d6 0x13a014c8c30052) (w 0x230a015c86d00e6 0xfb4014802b00b6 0xa6c1dd8b8a8053 0x1eac64e830912be)) (q (w 0xee452587631582 0xbc050886b16f2 0x7c45c8cb907da 0x1fe4179884a806f) (w 0x22da027c02f017a 0x72c02788c3006e 0x20c43540378052 0xdc01782f11172))) (q (q (w 0xc1c40840298052 0xa240234037905e 0x353c1f5404f8052 0x24cc27e823d05b6) (w 0x2c11182e9043e 0xa439b802f05be 0x2ba038c001009e 0x6c02480b905b6)) (q (w 0x41448737098a 0x201c17988588037 0xa4038801a8093 0x1c625288a28037) (w 0xa4039c0a10446 0x21aa03ac0010036 0xe7c024807980f2 0xbc027801b00ea)))) (q (q (q (w 0x12616c80ca8037 0x1cdc0a983e10bc2 0x25a027c00103a2 0xbc16f804f018a) (w 0x8f2027c01b0052 0xa04024807b11ea 0x3a2024c0010446 0x104449983a709fa)) (q (w 0x54c00e804907de 0x13c54e82f10016 0xa439b802f05be 0x1cc027c0010036) (w 0x22e2014c0010052 0xbc01b804f00f2 0x6e03280290036 0x1640c880530059))) (q (q (w 0x413c84d10882 0xde07380568053 0xa600d802f0052 0x253a01bc037005d) (w 0x13e43c888f0126 0x11a403e80ad116d 0x179c3318661194e 0x13e00d8091009e)) (q (w 0x352c26840298052 0x6c00080370056 0xa6032804f0052 0x6c0148d31005d) (w 0xae0bc802e8053 0x6c01480011d0e 0x1c0c08a82a0806f 0x2cc571800502c6)))))) (q (q (q (q (q (w 0x198c5b884850442 0x21f42f389350cc2 0x13e43d801f10ca 0x10c408a8045067d) (w 0x224c45180b11912 0x21ac1d6835d160a 0x7c64285e70cc2 0x22e403888c3009e)) (q (w 0xa400d80a1017e 0xac00080370396 0xbc69880650036 0xf2401740298036) (w 0x1b6c00dc01b0052 0xae02d88a68053 0x6d41ce4037894a 0xbcc01a40458002))) (q (q (w 0x14540004035807e 0x57c0ba8520807f 0x13e000861d1ae2 0x449980c1057d) (w 0xa2430e8379008a 0x185c0ec82be808b 0x24cc027804508aa 0x4144861d06f2)) (q (w 0xa47128034808b 0x1a140224035805e 0xbc16f800b006a 0xd6000801b0052) (w 0xd403280cf1c49 0x1bcc017401b8036 0xa41e4801b0052 0x1940208013005e)))) (q (q (q (w 0x164404f401b8026 0x243446183a70e06 0x400d837b007a 0x228c71284a50053) (w 0xf343908c26805f 0x4144837b1296 0xd40178064806b 0xc741bd80a1043e)) (q (w 0xbe000801b0d22 0x5c5168193057d 0xdec00583c71c4a 0x400d802f063a) (w 0x129401b88b28017 0x5e1f68e250052 0x5c04c80710091 0xdec050800b003a))) (q (q (w 0x6c01780090d22 0x2600980650002 0xd541c280890431 0x182005c0010036) (w 0xf6c381803b0b22 0x6c01e834f074e 0xef41b28384802f 0xfc1a1401d8426)) (q (w 0x10ec011402f85a6 0xe14044852d07e2 0x403f84d10186 0xd65da81c88047) (w 0x121464d8ca708d6 0x2b2445486630cc2 0xde43e8891114e 0xf41ee800b002d))))) (q (q (q (q (w 0xee71280178036 0x8e00d80231186 0x2efc1c280891c49 0xfe00083210036) (w 0x6a40948667005d 0xe9c4ac83e90e02 0xf400581df069e 0xf400e400b8036)) (q (w 0x6c005801d8002 0x1a2022ce25005f 0x8c01f8045056e 0xb3c04340238012) (w 0x401e82e5000e 0xfe00d8e25000f 0x1c2011c0650046 0x8c13c80498142))) (q (q (w 0x1294459404f8002 0x15e2b888b680a7 0xd5400d808d0ddd 0x2efc0b082e7031a) (w 0x4190801b196e 0xde01c803680b3 0x28400d8e25094a 0x8c02c800900a2)) (q (w 0x2efc459404f809e 0x15c437784a506aa 0xc84050804f11b2 0x122027c0010046) (w 0x8c02780011d0e 0xd4110402380ca 0x326c0d086630cc2 0x21f440e88a71152)))) (q (q (q (w 0x114064803a806b 0xe12027c0090192 0x6c02cc4d101ba 0x129401a405b8002) (w 0x16c36d80090142 0xd40048054806b 0x146201ac023009e 0x7542ff817d162e)) (q (w 0x29543ab87530fa2 0x22cc33186ef1912 0x13e46c86610126 0x20bc44781970192) (w 0x2435380a1006a 0x7471240358046 0x1fc00d83110fbe 0x19c03740558002))) (q (q (w 0x8c004805100aa 0x223c0cb804e80ab 0x13e00480a1105e 0x1a9c01180550076) (w 0x1a9c02a804f008a 0x14b201dc0230012 0x110457a8e250226 0x2aea027c00100fe)) (q (w 0x2bd41a681250372 0x15c3778355134e 0xec02780510036 0x8c01a80270012) (w 0xe471240278002 0x24028801b004e 0xdc4594027806a 0xec01384a51c4a))))))))) (q (q (q (q (q (q (w 0x28400d8051006a 0x26c71240278012 0x9a01ac0270036 0x1640004037807e) (w 0x15ec01088a88073 0x88201dc577011e 0xe4024404f8902 0x31aa01cc0370036)) (q (w 0x14600080270a7a 0x147c2ae81191209 0x2ac07c80ef0b3e 0xddc2838257164e) (w 0xcdc43e8885109a 0x15600f822d0036 0x34b400a8b610e01 0x8843a981e7104a))) (q (q (w 0x154240837114aa 0x1bbc11680a10cc2 0x389431980090886 0x1a9c02180090076) (w 0x144029800908c2 0x8c05080370072 0x19147124015804e 0x110457a852716a6)) (q (w 0x124000807f0a66 0x540138023006a 0x47438026802b 0x1c040a18030806b) (w 0x1d5c1d889790f12 0x214433184810e9a 0x15dc2be808f0af6 0xfc03580090142)))) (q (q (q (w 0x110c01385bb0142 0xd40048023002a 0x2a2425280068013 0x9c01a80091166) (w 0x10403280a10036 0xc6c000400980ca 0x8e1bd8000802b 0x200fc01f0311)) (q (w 0x2040004027857e 0xd63b680008063 0x201bcc5d0001 0x8ec0004039870a) (w 0xfe20b80008077 0x2007c00f0001 0x9fc00040439b56 0x14604580008093))) (q (q (w 0x2029c2550001 0xd8c0004055871a 0x2600480128003 0xb41a780310215) (w 0x22401e8039010a 0x6c0048007007e 0x11c5148034805b 0x109c037892f1aa6)) (q (w 0x15421d849702e2 0xa24028808500a6 0xfc0048023002a 0x230a00ace250036) (w 0x5445c887f0066 0x540bc40358396 0xca00ac009006a 0x5445e4033860a))))) (q (q (q (q (w 0x5400688bc802b 0x2d200ac6571c4a 0x1bbc28c822d0966 0x141c2bb801b066e) (w 0xd40148012806b 0x389400a88a307da 0x11e247804c807f 0x21f445980331151)) (q (w 0x230a019c0090ffe 0x5400d8007002e 0xc2648046809b 0x5ac5e587cd0f06) (w 0x160c012874d000a 0xdbc28c805d0966 0x2fe445c80c71912 0x21fc00c857717ee))) (q (q (w 0xe004801b066e 0x74026800b1185 0x1a9c0198003000e 0x5431981cb0036) (w 0xe7128013007e 0x54001800d1449 0x1ecc20c8010800b 0x943a687cd0f06)) (q (w 0xdc41b78bf70966 0xcdc01a86ef0a32 0x2e28385770036 0xc1a58633000a) (w 0x2bd402140039c4a 0x6c03780231a6a 0xb5401340058006 0xd441a78af50076)))) (q (q (q (w 0x36044803d0072 0x21fc2bd80211185 0x14001800d1172 0x13c46140118036) (w 0x44377822d06e2 0xc00688b910fe 0x22ca002c01b000a 0x112008c00b0056)) (q (w 0x1c9200ac005002e 0x3d42e589bf0982 0x270409f80a51912 0x223c04986630bce) (w 0x20bc471881111b2 0x1435380151166 0x1c01480030012 0x2c45140038036))) (q (q (w 0x18cc00280030017 0x2d140208e250026 0x14c018809c8007 0x2cd40008a9102f6) (w 0x389400d80030d0a 0xfb400880288003 0x1a002c6330002 0x6c31980050016)) (q (w 0x32000ce250002 0x17a002c01b005a 0xa7414f8661003e 0x18c63880b70f22) (w 0x214c44986630762 0x1dc036804b10fe 0x240e586db056e 0xc31986a70c06)))))) (q (q (w 0xda002c001000a 0x1240c9800f092e 0x8bc00d863f1522 0x400286db0012) (w 0x6c0018685166a 0x6c003802e800b 0x2c00182b70db6 0x389400286330002)) (w 0x1b5c0014001968a 0x13280650002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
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
  have u118 := (R u54 Z2753 54)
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
  have good : Claims4 f s2440891 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4022 u43 43) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1028 u5 5),Z1621,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z466,Z4093,Z466,Z466⟩,Z1198,Z1847,Z2829⟩,⟨(R u70 Z664 70),Z1392,(R Z2059 u72 72),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z856,Z1511,Z2341,Z3445⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4039,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1065 6),(R u65 Z1670 65),Z2683⟩,⟨⟨Z527,Z4112,Z527,Z527⟩,(R u57 Z1234 57),Z1895,Z2854⟩,⟨(R u71 Z721 71),Z1415,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3299⟩,⟨Z905,Z1531,(R Z2404 u43 43),Z3546⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4058,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1118 7),(R (R Z1743 u66 66) u114 114),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨Z578,(R (R Z4130 u43 43) u107 107),Z578,Z578⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1967 7),(R Z2908 u118 118)⟩,⟨(R Z760 u8 8),(R (R Z1452 u61 61) u157 157),Z2269,Z3316⟩,⟨Z939,Z1552,Z2444,Z3644⟩⟩,⟨⟨⟨Z431,Z4075,Z431,Z431⟩,(R u71 Z1155 71),Z1799,(R u54 (R u50 Z2770 50) 54)⟩,⟨⟨Z625,Z4156,Z625,Z625⟩,Z1376,Z2005,(R u123 Z3083 123)⟩,⟨(R u1 Z795 1),Z1487,Z2317,Z3380⟩,⟨Z987,Z1576,(R Z2485 u110 110),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4027,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1037,Z1634,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z474,Z4098,Z474,Z474⟩,Z1207,Z1851,Z2835⟩,⟨(R u70 Z676 70),Z1396,(R u57 Z2072 57),(R u123 Z3243 123)⟩,⟨(R Z866 u2 2),Z1516,Z2346,Z3472⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4044,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u54 (R u6 Z1073 6) 54),Z1693,Z2693⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4117,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1272,(R u54 (R u6 Z1915 6) 54),(R u54 Z2862 54)⟩,⟨(R u71 Z729 71),Z1419,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3303⟩,⟨Z916,Z1535,Z2416,Z3555⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4062,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1126 7),Z1749,(R u54 (R u50 Z2754 50) 54)⟩,⟨⟨Z596,Z4136,Z596,Z596⟩,Z1322,(R u7 Z1976 7),(R u57 Z2926 57)⟩,⟨Z772,Z1462,(R Z2273 u107 107),Z3320⟩,⟨(R Z950 u67 67),Z1562,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3663⟩⟩,⟨⟨⟨Z440,Z4079,Z440,Z440⟩,Z1168,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2807⟩,⟨⟨Z633,Z4160,Z633,Z633⟩,Z1380,Z2022,(R Z3104 u122 122)⟩,⟨(R u1 Z804 1),Z1492,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3386⟩,⟨Z996,Z1585,(R u57 (R u50 Z2493 50) 57),Z3823⟩⟩⟩,⟨⟨⟨⟨Z161,Z4031,Z161,Z161⟩,Z1045,Z1638,(R u123 Z2629 123)⟩,⟨⟨Z501,Z4102,Z501,Z501⟩,(R Z1214 u72 72),Z1880,Z2839⟩,⟨(R u7 Z695 7),Z1404,Z2117,(R u123 Z3254 123)⟩,⟨Z882,Z1520,Z2382,Z3495⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4048,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1089 70),(R u50 Z1707 50),(R Z2699 u114 114)⟩,⟨⟨Z566,Z4121,Z566,Z566⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1923 6),Z2890⟩,⟨Z739,Z1423,Z2261,Z3307⟩,⟨Z925,Z1541,(R Z2429 u107 107),Z3586⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4066,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1139 71),(R (R Z1771 u3 3) u43 43),(R u54 (R u50 Z2760 50) 54)⟩,⟨⟨Z609,Z4142,Z609,Z609⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z1993 71),(R u123 (R u121 Z3026 121) 123)⟩,⟨Z781,(R (R Z1479 u89 89) u125 125),Z2280,Z3351⟩,⟨(R (R Z975 u52 52) u148 148),Z1566,Z2470,Z3690⟩⟩,⟨⟨⟨Z450,Z4085,Z450,Z450⟩,Z1181,Z1833,Z2813⟩,⟨⟨(R u6 Z642 6),Z4164,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1384,Z2038,(R (R (R (R Z3205 u110 110) u118 118) u122 122) u125 125)⟩,⟨(R u65 Z821 65),Z1497,Z2332,Z3413⟩,⟨Z1000,Z1601,(R u57 Z2502 57),Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4035,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1055 u69 69),(R u1 Z1647 1),Z2678⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z4108,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R u57 Z1226 57),Z1886,Z2845⟩,⟨(R u7 Z706 7),Z1409,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3292⟩,⟨(R (R Z897 u66 66) u114 114),Z1526,Z2390,Z3519⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4052,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1100 70),Z1721,Z2713⟩,⟨⟨Z570,(R (R Z4126 u43 43) u107 107),Z570,Z570⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1938 70),Z2903⟩,⟨Z751,Z1439,Z2265,Z3311⟩,⟨Z931,Z1546,(R Z2434 u107 107),Z3613⟩⟩,⟨⟨⟨Z421,Z4071,Z421,Z421⟩,(R u71 Z1148 71),(R (R Z1794 u67 67) u107 107),(R u54 (R u50 Z2765 50) 54)⟩,⟨⟨Z616,Z4146,Z616,Z616⟩,(R u123 Z1367 123),(R u71 Z2000 71),(R u123 (R u121 Z3038 121) 123)⟩,⟨(R Z789 u72 72),Z1483,(R (R Z2299 u61 61) u173 173),Z3373⟩,⟨Z980,Z1571,Z2480,Z3754⟩⟩,⟨⟨⟨Z457,Z4089,Z457,Z457⟩,Z1191,Z1840,Z2820⟩,⟨(R u6 Z650 6),Z1388,Z2048,(R (R (R (R Z3209 u110 110) u118 118) u122 122) u125 125)⟩,⟨Z845,Z1505,Z2336,Z3425⟩,⟨Z1004,(R (R Z1613 u64 64) u160 160),(R u54 (R u50 Z2547 50) 54),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4023,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1032,Z1627,Z2594⟩,⟨⟨(R Z468 u66 66),Z4094,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1200,Z1848,Z2830⟩,⟨(R u70 Z667 70),Z1393,(R Z2060 u72 72),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u50 Z858 50),Z1512,Z2342,Z3446⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4040,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u54 (R u6 Z1067 6) 54),(R u65 Z1673 65),Z2690⟩,⟨⟨Z538,(R (R Z4113 u43 43) u107 107),Z538,Z538⟩,(R u57 Z1235 57),(R Z1900 u69 69),Z2857⟩,⟨(R u71 Z723 71),Z1416,Z2158,Z3300⟩,⟨Z907,Z1532,Z2410,Z3547⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4059,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1120 7),(R (R Z1744 u66 66) u114 114),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z579,(R (R Z4131 u43 43) u107 107),Z579,Z579⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1968 7),(R Z2909 u118 118)⟩,⟨(R Z761 u8 8),(R (R Z1453 u61 61) u157 157),(R Z2270 u107 107),Z3317⟩,⟨(R Z947 u67 67),Z1553,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3645⟩⟩,⟨⟨⟨Z433,Z4076,Z433,Z433⟩,(R u71 Z1156 71),Z1806,(R u54 (R u50 Z2771 50) 54)⟩,⟨⟨(R Z627 u69 69),Z4157,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1377,Z2011,(R u123 Z3084 123)⟩,⟨(R u1 Z798 1),Z1488,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3382⟩,⟨Z990,Z1579,Z2486,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4028,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1039,Z1635,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z477,Z4099,Z477,Z477⟩,(R Z1210 u72 72),Z1852,Z2836⟩,⟨(R Z682 u110 110),Z1400,(R u57 Z2074 57),(R u123 Z3244 123)⟩,⟨Z872,Z1517,Z2348,Z3473⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4045,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u54 (R u6 Z1076 6) 54),(R u50 Z1696 50),(R Z2694 u114 114)⟩,⟨⟨Z554,Z4118,Z554,Z554⟩,Z1275,(R u6 Z1918 6),(R u54 Z2863 54)⟩,⟨(R u71 Z730 71),Z1420,(R (R Z2167 u105 105) u122 122),Z3304⟩,⟨(R Z919 u3 3),Z1537,Z2418,Z3581⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4063,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1127 7),Z1752,(R u54 Z2755 54)⟩,⟨⟨Z599,Z4137,Z599,Z599⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1977 7),(R u57 Z2927 57)⟩,⟨Z775,Z1468,(R Z2274 u107 107),Z3321⟩,⟨Z951,Z1563,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3665⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z4080 u43 43) u107 107),(R Z442 u2 2),(R Z442 u2 2)⟩,Z1172,Z1828,Z2808⟩,⟨⟨(R u6 Z635 6),Z4161,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1381,Z2025,Z3158⟩,⟨(R u1 Z806 1),Z1493,(R (R Z2328 u105 105) u125 125),Z3388⟩,⟨Z997,Z1586,(R u57 (R u50 Z2496 50) 57),Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4032,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1048,Z1639,(R u123 Z2638 123)⟩,⟨⟨Z503,(R (R Z4103 u43 43) u107 107),Z503,Z503⟩,(R u57 Z1220 57),Z1881,Z2840⟩,⟨(R u7 Z700 7),Z1406,Z2124,(R u123 Z3255 123)⟩,⟨(R (R Z894 u66 66) u114 114),Z1522,Z2384,Z3501⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4049,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1091 70),(R u50 Z1710 50),Z2700⟩,⟨⟨Z567,Z4122,Z567,Z567⟩,(R (R Z1292 u58 58) u154 154),(R u54 (R u6 Z1924 6) 54),Z2891⟩,⟨Z745,Z1424,Z2262,Z3308⟩,⟨Z926,Z1543,(R Z2430 u107 107),Z3602⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z4067 u43 43) u107 107),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1142 71),Z1773,(R u54 Z2761 54)⟩,⟨⟨Z610,Z4143,Z610,Z610⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z1994 71),(R u123 (R u121 Z3027 121) 123)⟩,⟨Z784,(R (R Z1480 u89 89) u125 125),Z2281,Z3352⟩,⟨(R (R Z976 u52 52) u148 148),Z1567,Z2471,Z3691⟩⟩,⟨⟨⟨Z451,Z4086,Z451,Z451⟩,(R Z1186 u8 8),Z1836,Z2814⟩,⟨⟨(R u6 Z644 6),Z4165,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1385,Z2042,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨(R u65 Z824 65),Z1499,Z2333,Z3415⟩,⟨Z1001,(R (R Z1609 u64 64) u160 160),(R u57 Z2503 57),Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4036,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1057,(R u1 Z1653 1),Z2679⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z4109,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R u57 Z1229 57),Z1889,Z2846⟩,⟨(R u71 Z714 71),Z1412,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3293⟩,⟨Z898,Z1528,Z2392,Z3521⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4053 u43 43) u107 107),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1105 u118 118),Z1724,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z574,(R (R Z4127 u43 43) u107 107),Z574,Z574⟩,Z1307,(R u70 Z1944 70),Z2904⟩,⟨Z752,(R Z1449 u157 157),Z2266,Z3313⟩,⟨Z933,Z1547,Z2435,Z3633⟩⟩,⟨⟨⟨Z424,Z4072,Z424,Z424⟩,(R u71 Z1150 71),(R (R Z1796 u67 67) u107 107),(R u54 (R u50 Z2766 50) 54)⟩,⟨⟨Z618,Z4153,Z618,Z618⟩,(R u123 Z1368 123),(R u71 Z2002 71),(R u123 (R u121 Z3040 121) 123)⟩,⟨(R Z790 u72 72),Z1484,(R (R Z2300 u61 61) u173 173),Z3375⟩,⟨Z981,Z1572,(R Z2482 u110 110),Z3756⟩⟩,⟨⟨⟨Z459,Z4090,Z459,Z459⟩,Z1193,Z1841,Z2821⟩,⟨(R u6 Z651 6),Z1389,Z2049,Z3211⟩,⟨Z847,Z1508,Z2337,Z3427⟩,⟨Z1019,Z1615,(R u54 (R u50 Z2548 50) 54),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4024,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1034,Z1628,Z2610⟩,⟨⟨(R Z469 u66 66),Z4096,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1202,Z1849,Z2833⟩,⟨(R u70 Z670 70),Z1394,(R Z2061 u72 72),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u50 Z860 50),Z1513,Z2343,Z3469⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4042,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1069 6),(R u65 Z1679 65),Z2691⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4114,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1237,(R Z1901 u69 69),Z2858⟩,⟨(R u71 Z726 71),Z1417,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3301⟩,⟨Z911,Z1533,Z2411,Z3550⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4060,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1122 7),(R (R Z1745 u66 66) u114 114),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨Z580,Z4132,Z580,Z580⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1973 7),Z2910⟩,⟨Z769,(R (R Z1454 u61 61) u157 157),(R Z2271 u107 107),Z3318⟩,⟨(R Z948 u67 67),Z1555,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3651⟩⟩,⟨⟨⟨Z434,Z4077,Z434,Z434⟩,Z1158,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u54 Z2777 54)⟩,⟨⟨(R Z628 u69 69),Z4158,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1378,Z2016,(R u123 Z3086 123)⟩,⟨(R u1 Z800 1),Z1490,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3384⟩,⟨Z994,Z1581,(R Z2487 u110 110),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4029,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1041,Z1636,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z4100,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R Z1212 u72 72),(R Z1874 u5 5),Z2837⟩,⟨Z686,Z1402,(R u57 Z2081 57),Z3245⟩,⟨Z873,Z1518,Z2351,Z3488⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4046,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u54 (R u6 Z1077 6) 54),Z1698,(R Z2695 u114 114)⟩,⟨⟨Z557,Z4119,Z557,Z557⟩,Z1277,(R u6 Z1920 6),(R u54 Z2875 54)⟩,⟨(R u71 Z732 71),Z1421,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3305⟩,⟨(R Z921 u3 3),Z1538,Z2422,Z3582⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4064,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1129 7),Z1758,(R u54 (R u50 Z2758 50) 54)⟩,⟨⟨(R Z601 u5 5),Z4138,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1345 u59 59) u155 155),(R u7 Z1978 7),(R u57 Z2928 57)⟩,⟨Z777,(R (R Z1476 u89 89) u125 125),Z2276,Z3323⟩,⟨(R Z972 u148 148),Z1564,Z2466,Z3670⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4082,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1174,Z1830,Z2811⟩,⟨⟨(R u6 Z638 6),Z4162,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1382,Z2028,(R u54 Z3178 54)⟩,⟨(R u1 Z811 1),Z1494,Z2330,Z3390⟩,⟨Z998,Z1587,(R u57 (R u50 Z2497 50) 57),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4033,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R Z1051 u69 69),Z1640,(R u123 Z2640 123)⟩,⟨⟨Z506,Z4105,Z506,Z506⟩,(R u57 Z1223 57),Z1883,Z2841⟩,⟨(R u7 Z701 7),Z1407,Z2126,(R u123 Z3256 123)⟩,⟨(R (R Z895 u66 66) u114 114),Z1523,Z2385,Z3505⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4050,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1095 70),(R Z1715 u2 2),(R u54 Z2703 54)⟩,⟨⟨Z568,(R (R Z4123 u43 43) u107 107),Z568,Z568⟩,(R (R Z1293 u58 58) u154 154),(R u54 (R u6 Z1925 6) 54),Z2892⟩,⟨Z746,Z1426,Z2263,Z3309⟩,⟨Z928,Z1544,(R Z2431 u107 107),Z3610⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4068,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1144 71),Z1775,(R u54 Z2762 54)⟩,⟨⟨Z612,Z4144,Z612,Z612⟩,(R u123 Z1355 123),(R u71 Z1997 71),(R u123 (R u121 Z3029 121) 123)⟩,⟨(R Z786 u72 72),Z1481,Z2283,Z3353⟩,⟨(R (R Z977 u52 52) u148 148),Z1569,Z2478,Z3696⟩⟩,⟨⟨⟨Z453,Z4087,Z453,Z453⟩,(R Z1187 u8 8),Z1837,Z2815⟩,⟨⟨(R u6 Z647 6),Z4166,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1386,Z2043,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨(R u65 Z830 65),Z1500,Z2334,Z3417⟩,⟨Z1002,(R (R Z1610 u64 64) u160 160),(R u57 Z2505 57),Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4037,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1060 6),(R u1 Z1655 1),Z2680⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z4110,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R u57 Z1231 57),Z1890,Z2847⟩,⟨(R u71 Z717 71),Z1413,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3294⟩,⟨Z900,Z1529,Z2396,Z3524⟩⟩,⟨⟨⟨Z368,Z4055,Z368,Z368⟩,Z1110,Z1730,Z2742⟩,⟨⟨Z575,(R (R Z4128 u43 43) u107 107),Z575,Z575⟩,Z1312,(R (R Z1952 u110 110) u118 118),(R Z2906 u118 118)⟩,⟨Z755,(R (R Z1450 u61 61) u157 157),Z2267,Z3314⟩,⟨Z935,Z1549,Z2437,Z3635⟩⟩,⟨⟨⟨Z425,Z4073,Z425,Z425⟩,(R u71 Z1152 71),(R (R Z1797 u67 67) u107 107),(R u54 Z2767 54)⟩,⟨⟨Z619,Z4154,Z619,Z619⟩,(R Z1369 u89 89),(R u71 Z2003 71),(R u123 (R Z3050 u107 107) 123)⟩,⟨(R Z791 u72 72),Z1485,(R (R Z2301 u61 61) u173 173),Z3376⟩,⟨Z984,Z1573,(R Z2483 u110 110),Z3810⟩⟩,⟨⟨⟨Z460,Z4091,Z460,Z460⟩,Z1194,Z1842,Z2823⟩,⟨(R u6 Z653 6),Z1390,Z2051,Z3231⟩,⟨(R u50 Z849 50),Z1509,Z2339,Z3441⟩,⟨(R Z1025 u5 5),Z1616,(R u50 Z2551 50),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4026,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1035,Z1629,Z2613⟩,⟨⟨(R Z472 u66 66),Z4097,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1204,Z1850,Z2834⟩,⟨(R u70 Z673 70),Z1395,(R u57 Z2070 57),(R u123 Z3242 123)⟩,⟨(R u50 Z863 50),Z1514,Z2345,Z3470⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4043,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1071 6),(R (R Z1687 u105 105) u113 113),Z2692⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4115,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1269,Z1905,Z2859⟩,⟨(R u71 Z727 71),Z1418,(R (R Z2165 u105 105) u110 110),Z3302⟩,⟨Z913,Z1534,Z2412,Z3553⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4061,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1124 7),Z1746,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z590,Z4134,Z590,Z590⟩,(R Z1321 u122 122),(R u7 Z1974 7),(R Z2911 u118 118)⟩,⟨Z771,Z1457,(R Z2272 u107 107),Z3319⟩,⟨(R Z949 u67 67),Z1561,(R (R Z2459 u64 64) u176 176),Z3661⟩⟩,⟨⟨⟨Z437,Z4078,Z437,Z437⟩,Z1163,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2806⟩,⟨⟨(R Z630 u69 69),Z4159,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1379,Z2019,(R u123 Z3087 123)⟩,⟨(R u1 Z802 1),Z1491,(R (R Z2326 u110 110) u125 125),Z3385⟩,⟨Z995,Z1584,(R u57 (R u50 Z2490 50) 57),Z3818⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4030,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1043,Z1637,(R u123 Z2625 123)⟩,⟨⟨(R (R Z500 u3 3) u43 43),Z4101,(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,(R Z1213 u72 72),(R Z1875 u5 5),Z2838⟩,⟨(R u7 Z694 7),Z1403,(R u57 Z2083 57),Z3247⟩,⟨Z876,Z1519,Z2355,Z3491⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4047,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1086 70),(R u50 Z1701 50),(R Z2697 u114 114)⟩,⟨⟨Z560,Z4120,Z560,Z560⟩,Z1286,(R u54 (R u6 Z1921 6) 54),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z735,Z1422,Z2260,Z3306⟩,⟨(R Z924 u3 3),Z1539,Z2424,Z3585⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4065,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1130 7),(R (R Z1768 u3 3) u43 43),(R u54 (R u50 Z2759 50) 54)⟩,⟨⟨(R Z602 u5 5),Z4141,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z1988 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z778,(R (R Z1477 u89 89) u125 125),Z2278,Z3328⟩,⟨(R (R Z973 u52 52) u148 148),Z1565,Z2467,Z3689⟩⟩,⟨⟨⟨(R Z446 u2 2),Z4084,(R Z446 u2 2),(R Z446 u2 2)⟩,Z1178,Z1831,Z2812⟩,⟨⟨(R u6 Z641 6),Z4163,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1383,(R Z2034 u8 8),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z814 u145 145),Z1496,Z2331,Z3412⟩,⟨Z999,Z1595,(R u57 Z2499 57),Z3866⟩⟩⟩,⟨⟨⟨⟨Z187,Z4034,Z187,Z187⟩,(R Z1053 u69 69),(R u1 Z1644 1),(R Z2643 u113 113)⟩,⟨⟨Z512,Z4107,Z512,Z512⟩,(R u57 Z1225 57),Z1884,Z2844⟩,⟨(R u7 Z704 7),Z1408,Z2135,(R Z3261 u125 125)⟩,⟨(R (R Z896 u66 66) u114 114),Z1525,Z2386,Z3517⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4051,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1097 70),Z1720,(R u54 Z2707 54)⟩,⟨⟨Z569,(R (R Z4124 u43 43) u107 107),Z569,Z569⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1935 70),Z2902⟩,⟨Z749,Z1428,Z2264,Z3310⟩,⟨Z929,Z1545,(R Z2433 u107 107),Z3611⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4069,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1146 71),Z1778,(R u54 (R u50 Z2764 50) 54)⟩,⟨⟨Z613,Z4145,Z613,Z613⟩,Z1365,(R u71 Z1999 71),(R u123 (R u121 Z3036 121) 123)⟩,⟨(R Z787 u72 72),Z1482,(R (R Z2297 u61 61) u173 173),Z3372⟩,⟨Z978,Z1570,Z2479,Z3746⟩⟩,⟨⟨⟨Z454,Z4088,Z454,Z454⟩,Z1190,Z1839,Z2817⟩,⟨⟨(R u6 Z648 6),Z4167,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1387,Z2045,(R (R (R Z3208 u110 110) u118 118) u125 125)⟩,⟨(R (R Z840 u89 89) u113 113),Z1502,Z2335,Z3422⟩,⟨Z1003,(R (R Z1612 u64 64) u160 160),(R u57 Z2506 57),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R (R Z4038 u43 43) u107 107),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1063 6),(R Z1661 u161 161),Z2681⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4111,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R u57 Z1232 57),Z1892,Z2853⟩,⟨(R u71 Z720 71),Z1414,(R (R Z2142 u58 58) u170 170),Z3298⟩,⟨Z902,Z1530,Z2398,Z3545⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4057,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1116 7),(R (R Z1742 u66 66) u114 114),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨Z577,(R (R Z4129 u43 43) u107 107),Z577,Z577⟩,(R (R Z1317 u89 89) u122 122),Z1958,(R Z2907 u118 118)⟩,⟨Z758,(R (R Z1451 u61 61) u157 157),Z2268,Z3315⟩,⟨Z937,Z1550,Z2439,Z3642⟩⟩,⟨⟨⟨Z428,Z4074,Z428,Z428⟩,(R u71 Z1153 71),(R (R Z1798 u67 67) u107 107),(R u54 Z2768 54)⟩,⟨⟨Z622,Z4155,Z622,Z622⟩,Z1375,(R u71 Z2004 71),Z3052⟩,⟨Z792,Z1486,(R (R Z2302 u61 61) u173 173),Z3378⟩,⟨Z986,Z1575,(R Z2484 u110 110),Z3811⟩⟩,⟨⟨⟨Z463,(R (R Z4092 u43 43) u107 107),Z463,Z463⟩,Z1196,Z1846,Z2824⟩,⟨(R u70 Z661 70),Z1391,Z2054,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u50 Z854 50),Z1510,Z2340,Z3443⟩,⟨(R Z1027 u5 5),Z1617,(R u54 (R u50 Z2560 50) 54),Z4021⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
