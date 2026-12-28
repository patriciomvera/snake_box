import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2438535 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 109963242962996) (lf 286739) (lf 286739)) (lf 8781505959783715651750) (lf 132505178579145) (lf 9445818464107210014896)) (node (node (lf 87421443301523) (lf 138553498501216) (lf 87421443301523) (lf 87421443301523)) (lf 34638710399019) (lf 68725718605901) (lf 3449251)) (node (lf 12819095707) (lf 13624713411) (lf 9445746397715736690848) (lf 3522871)) (node (lf 1384489) (lf 120410416455883) (lf 7315742765) (lf 3309935))) (node (node (node (lf 630829) (lf 128655075131446) (lf 630829) (lf 630829)) (lf 3557187619) (lf 51132995510293) (lf 140754200363224)) (node (lf 972865490711134356) (lf 11658617006051033448476) (lf 121510733455517) (lf 3260687)) (node (lf 2885984291) (lf 117111747289283) (lf 195720318304292) (lf 3195205)) (node (lf 32438613270563) (lf 7315497029) (lf 1135039063399416012) (lf 3424633))) (node (node (node (lf 1812127763) (lf 119860189937736) (lf 1812127763) (lf 1812127763)) (lf 11363446580124630417428) (lf 136904298930389) (lf 208915598770236)) (node (lf 1946378261) (lf 4228309039) (lf 6510338139) (lf 3178785)) (node (lf 3557105701) (lf 126457663250626) (lf 132506789404873) (lf 3391829)) (node (lf 7315267629) (lf 7449747535) (lf 110620845065368920025317422) (lf 3441023))) (node (node (node (lf 10182981046451145187346) (lf 1835104) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12282282134) (lf 52232909905995) (lf 17249050873)) (node (lf 14832345237) (lf 12685025441) (lf 1585320401457348640) (lf 3195179)) (node (lf 56628540203047) (lf 128106595131529) (lf 59930565173291) (lf 3514795)) (node (lf 7449485359) (lf 8781650092566125297862) (lf 1657386792661942320) (lf 138548666662936)))) (node (node (node (node (lf 1597587) (lf 123157382692916) (lf 1597587) (lf 1597587)) (lf 1369155862660497452) (lf 1080987069898670284) (lf 9445818463007429755056)) (node (node (lf 86871620378770) (lf 138553901154406) (lf 86871620378770) (lf 86871620378770)) (lf 11584834534455804051482) (lf 53332555767837) (lf 3383707)) (node (lf 8191210140627843104918) (lf 42336097181763) (lf 811075) (lf 3309881)) (node (lf 10920724715757726105608) (lf 120410416439491) (lf 68727060930637) (lf 3441009))) (node (node (node (lf 1679533) (lf 109963645616186) (lf 1679533) (lf 1679533)) (lf 3691405331) (lf 12544200348022960848916) (lf 140754200363224)) (node (lf 1269787) (lf 12685107357) (lf 139103322218709) (lf 3227925)) (node (lf 6644129827) (lf 116561924366530) (lf 61029808365607) (lf 3424585)) (node (lf 10994520702001000833058) (lf 14832738507) (lf 1957999) (lf 3187075))) (node (node (node (lf 10134659219) (lf 131954818023496) (lf 10134659219) (lf 10134659219)) (lf 12617949348) (lf 136903762026649) (lf 17249050845)) (node (lf 4093911069) (lf 12819325103) (lf 6376087583) (lf 3359011)) (node (lf 99517145063587) (lf 1477224663142154248) (lf 128108608430249) (lf 3539285)) (node (lf 11879686315) (lf 6375989319) (lf 132507192058063) (lf 98966247473176))) (node (node (node (lf 117110136283283) (lf 2031736) (lf 117110136283283) (lf 117110136283283)) (lf 31339772813337) (lf 12765561280206010400794) (lf 141303956250849)) (node (lf 4228128799) (lf 140750240579760) (lf 123710025179345) (lf 3244337)) (node (lf 96218610196643) (lf 8560226109437932765320) (lf 13355938164705535475754) (lf 3457381)) (node (lf 4228243495) (lf 62127843418185) (lf 132507192107185) (lf 109962437656616)))) (node (node (node (node (lf 40134926082057) (lf 136351522422836) (lf 40134926082057) (lf 40134926082057)) (lf 16174686383) (lf 5704933443) (lf 203416228479026)) (node (node (lf 10330428896601853558792) (lf 136355548954736) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1548349) (lf 68725718556701) (lf 3195149)) (node (lf 1297054836638056472) (lf 5704818755) (lf 6913024035) (lf 3522875)) (node (lf 128104984289447) (lf 5436448843) (lf 110016824881924623630434348) (lf 3391859))) (node (node (node (lf 148439304618014) (lf 123157785346106) (lf 148439304618014) (lf 148439304618014)) (lf 33538661834789) (lf 119311307415701) (lf 2072763)) (node (lf 10404224882845128286226) (lf 16980091061) (lf 139103053717709) (lf 3408153)) (node (lf 11476983971) (lf 56630151028807) (lf 131407277777063) (lf 3195211)) (node (lf 1053944579064430763) (lf 15906513101) (lf 7584211023) (lf 3416479))) (node (node (node (lf 29138736029715) (lf 119860995244116) (lf 29138736029715) (lf 29138736029715)) (lf 103366241058964) (lf 136903761928345) (lf 1153060608667254972)) (node (lf 6241624093) (lf 105015911309487) (lf 123160269373646) (lf 3211559)) (node (lf 98967322140834) (lf 119311039013063) (lf 136904835670185) (lf 3277149)) (node (lf 15906250925) (lf 14027448519) (lf 1080995317913796814) (lf 116558433779736))) (node (node (node (lf 117110136348821) (lf 128657491050586) (lf 117110136348821) (lf 117110136348821)) (lf 66524279136281) (lf 999920078253801626) (lf 1157563659344281824)) (node (lf 6375596059) (lf 140750106263712) (lf 123709890961569) (lf 3424565)) (node (lf 127005338443943) (lf 1663051) (lf 15906726059) (lf 3424615)) (node (lf 11879702695) (lf 12396716465226540220488) (lf 141303419347177) (lf 123156577386536)))) (node (node (node (node (lf 13423018121) (lf 116560447045686) (lf 13423018121) (lf 13423018121)) (lf 16174686377) (lf 1744981) (lf 25233924152)) (node (lf 119307280507029) (lf 68723570860077) (lf 139103322218715) (lf 3326221)) (node (lf 15100813469) (lf 5704884293) (lf 7315677221) (lf 3309887)) (node (lf 8560081976655523119240) (lf 5436448837) (lf 139104127639757) (lf 3539315))) (node (node (node (lf 13825851550) (lf 136351925076026) (lf 13825851550) (lf 13825851550)) (lf 31339638464533) (lf 120960776315028) (lf 138554170359994)) (node (lf 981871590655615122) (lf 1564735) (lf 9298167940976811344028) (lf 3162395)) (node (lf 2751766563) (lf 127007486189767) (lf 130857454854310) (lf 3178833)) (node (lf 3020251173) (lf 8707854109071898132676) (lf 7449960527) (lf 3539325))) (node (node (node (lf 46731190542357) (lf 131955623329876) (lf 46731190542357) (lf 46731190542357)) (lf 11437233557518980268054) (lf 1117015867454455960) (lf 25636356158)) (node (lf 10805813397) (lf 17248542909) (lf 1843297) (lf 3408169)) (node (lf 56627600613411) (lf 119311039013061) (lf 1117020816129196200) (lf 3408225)) (node (lf 8707709976289488486564) (lf 16040714443) (lf 62129856946257) (lf 126454038577176))) (node (node (node (lf 1237015) (lf 126458870415456) (lf 1237015) (lf 1237015)) (lf 66524279021593) (lf 53332555816989) (lf 3219847)) (node (lf 10805829783) (lf 6644342851) (lf 9445746397716005191888) (lf 3359031)) (node (lf 127005875364007) (lf 58829979607107) (lf 68727060930667) (lf 3441003)) (node (lf 12819226795) (lf 132505178595533) (lf 141303419314385) (lf 136350717116456))))) (node (node (node (node (node (lf 548899) (lf 116560312827956) (lf 548899) (lf 548899)) (lf 1450033) (lf 132506252353741) (lf 8892402629997261095088)) (node (node (lf 100615582834835) (lf 128658296356966) (lf 100615582834835) (lf 100615582834835)) (lf 34638710399003) (lf 68725718605853) (lf 3482023)) (node (lf 12819095703) (lf 13624729795) (lf 9445746396616225063072) (lf 3178809)) (node (lf 26940786663461) (lf 129206509478091) (lf 68726792478797) (lf 3342703))) (node (node (node (lf 147339658756124) (lf 131953610063926) (lf 147339658756124) (lf 147339658756124)) (lf 3557187603) (lf 1531274456545771588) (lf 17181909224)) (node (lf 972861642219094152) (lf 11658900734477227884572) (lf 139103053766861) (lf 3293455)) (node (lf 6644080675) (lf 117111747322053) (lf 195719646969892) (lf 3227973)) (node (lf 58827831877675) (lf 7315628109) (lf 1135039063399415980) (lf 3449251))) (node (node (node (lf 5570224147) (lf 123158724870216) (lf 5570224147) (lf 5570224147)) (lf 11363464594523139899412) (lf 123709622493337) (lf 208915598639164)) (node (lf 4093878299) (lf 4228309023) (lf 6510338127) (lf 3211553)) (node (lf 3557138469) (lf 1646665) (lf 132506789404841) (lf 3424597)) (node (lf 4094009381) (lf 5302214727) (lf 132507192090855) (lf 3473791))) (node (node (node (lf 99516071190675) (lf 1884262) (lf 99516071190675) (lf 99516071190675)) (lf 104465886920854) (lf 12765570287955625001034) (lf 141304224686305)) (node (lf 14832607389) (lf 17248526513) (lf 12986944728738600452128) (lf 3244331)) (node (lf 10846928735012546469922) (lf 119311039013001) (lf 61030076801099) (lf 3375461)) (node (lf 3154468903) (lf 1712209) (lf 1657386792527724592) (lf 98967321215016)))) (node (node (node (node (lf 1597603) (lf 126455917625396) (lf 1597603) (lf 1597603)) (lf 1369155862660481064) (lf 1080987069898670280) (lf 811091)) (node (node (lf 100066162565266) (lf 131957099724906) (lf 100066162565266) (lf 100066162565266)) (lf 11584825526706189451290) (lf 68725987057741) (lf 3178761)) (node (lf 1318945) (lf 46734143692867) (lf 811043) (lf 3359035)) (node (lf 10920724719606218129416) (lf 129206509461699) (lf 68727060930605) (lf 3457393))) (node (node (node (lf 13691617436) (lf 116560715481146) (lf 13691617436) (lf 13691617436)) (lf 3959840803) (lf 1531274456545656852) (lf 140754200363224)) (node (lf 50031738724379) (lf 16980091067) (lf 123709890928797) (lf 3277077)) (node (lf 87650737709102135901454371) (lf 116561924391109) (lf 1612349146651181126) (lf 3457353)) (node (lf 10994736874783114616866) (lf 15906480331) (lf 62129856929895) (lf 3219847))) (node (node (node (lf 10403094675) (lf 136352864600136) (lf 10403094675) (lf 10403094675)) (lf 12617949332) (lf 136904298930377) (lf 16980484317)) (node (lf 6241394717) (lf 12819325087) (lf 12913153249393756454942) (lf 3457315)) (node (lf 99517413499043) (lf 1477224663142137864) (lf 136905372803273) (lf 3359067)) (node (lf 11611234469) (lf 7449731143) (lf 132507192058031) (lf 100065759117336))) (node (node (node (lf 99516339658901) (lf 2064508) (lf 99516339658901) (lf 99516339658901)) (lf 66524279136309) (lf 12765570287405265141786) (lf 17249018097)) (node (lf 6375612447) (lf 140750240579744) (lf 141302345490649) (lf 3309873)) (node (lf 100616656707747) (lf 8560262138234951729288) (lf 13355938164705535279146) (lf 3506533)) (node (lf 7449468967) (lf 62128917192781) (lf 141303419363561) (lf 116559507521576)))) (node (node (node (node (lf 145138219417609) (lf 138550545711156) (lf 145138219417609) (lf 145138219417609)) (lf 11879686313) (lf 5704933395) (lf 2039929)) (node (node (lf 10330428900450345598984) (lf 138554572243056) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 33539064504365) (lf 105180088500219139439820828) (lf 3244301)) (node (lf 10805829785) (lf 46734412161093) (lf 7181459523) (lf 3277117)) (node (lf 128104984289445) (lf 5167996997) (lf 139104396091627) (lf 3424627))) (node (node (node (lf 1433759) (lf 126456320278586) (lf 1433759) (lf 1433759)) (lf 33538661834773) (lf 121510330671253) (lf 1925339)) (node (lf 10404368998033204142098) (lf 16980091053) (lf 139103053717661) (lf 3424537)) (node (lf 93469629776035) (lf 1468216364308684866) (lf 128108608413863) (lf 3244363)) (node (lf 1053944579064422562) (lf 14832738501) (lf 7584210991) (lf 3441021))) (node (node (node (lf 46730922074131) (lf 123159530176596) (lf 46730922074131) (lf 46730922074131)) (lf 1499191) (lf 1117015867454554312) (lf 7449862207)) (node (lf 10805813403) (lf 860289795624386718) (lf 123160269373598) (lf 3227943)) (node (lf 98967590576290) (lf 128107132035271) (lf 1117024664621465800) (lf 3318163)) (node (lf 12684992677) (lf 14966989007) (lf 1080995317913796782) (lf 1245208))) (node (node (node (lf 810733705035423890) (lf 131956025983066) (lf 810733705035423890) (lf 810733705035423890)) (lf 31339638497305) (lf 1810525) (lf 3162371)) (node (lf 6375596055) (lf 1597507) (lf 141302345474257) (lf 3473717)) (node (lf 127005875314855) (lf 58829040083011) (lf 1071986469458493610) (lf 3457383)) (node (lf 12819243183) (lf 12396716473473078771788) (lf 132507057856721) (lf 126455112319016)))) (node (node (node (node (lf 13423149193) (lf 1490998) (lf 13423149193) (lf 13423149193)) (lf 1080961229026328744) (lf 51132995625029) (lf 25233924152)) (node (lf 119307817394327) (lf 68723570860061) (lf 123709890977949) (lf 3162383)) (node (lf 15100813465) (lf 11953868503918762827842) (lf 6644342821) (lf 3350935)) (node (lf 1044928033423917192) (lf 6241787981) (lf 139104127639725) (lf 3252619))) (node (node (node (lf 1812111379) (lf 138550948364346) (lf 1812111379) (lf 1812111379)) (lf 33538661720085) (lf 118761551593620) (lf 2072701)) (node (lf 981886983818403986) (lf 4228341815) (lf 9298154428528259072156) (lf 3195163)) (node (lf 3557072931) (lf 127007486173379) (lf 127558852591782) (lf 3211601)) (node (lf 4094009387) (lf 1695823) (lf 7449960495) (lf 3359103))) (node (node (node (lf 46732801155093) (lf 136353669906516) (lf 46732801155093) (lf 46732801155093)) (lf 105015642742935) (lf 1794139) (lf 210014103650366)) (node (lf 12684894365) (lf 12819243169) (lf 53332690051153) (lf 3424553)) (node (lf 56628003282983) (lf 128107132035269) (lf 1117024664621220008) (lf 3440993)) (node (lf 3288719403) (lf 14966972615) (lf 1657386792662171728) (lf 128653061865496))) (node (node (node (lf 30238650343447) (lf 128657893703776) (lf 30238650343447) (lf 30238650343447)) (lf 11511025036863824265240) (lf 51133398294605) (lf 3227907)) (node (lf 12819112095) (lf 5033746499) (lf 8302034753247350751392) (lf 3408183)) (node (lf 819750800968704162) (lf 12175256455500821782594) (lf 62129722712141) (lf 3457387)) (node (lf 12819226791) (lf 132505178595529) (lf 141303419314353) (lf 138549740404776))))) (node (node (node (node (node (lf 141841429446674) (lf 1474612) (lf 141841429446674) (lf 141841429446674)) (lf 62125695672361) (lf 132506252353737) (lf 9445818464107209818288)) (node (node (lf 100615985504407) (lf 131956831289446) (lf 100615985504407) (lf 100615985504407)) (lf 34638576115755) (lf 53332555767885) (lf 3514795)) (node (lf 14966579351) (lf 111063963566275) (lf 843875) (lf 3211577)) (node (lf 31339370061861) (lf 120410282221763) (lf 68726792478765) (lf 3375473))) (node (node (node (lf 1417373) (lf 136351656640566) (lf 1417373) (lf 1417373)) (lf 3959873587) (lf 1531274456545771540) (lf 17181909208)) (node (lf 972865490711134344) (lf 12685107381) (lf 139103053766813) (lf 3326223)) (node (lf 2886000675) (lf 112163609419970) (lf 195720318058532) (lf 3227975)) (node (lf 58827831894059) (lf 14027432139) (lf 1080994218401956012) (lf 3473785))) (node (node (node (lf 3422773267) (lf 126457259802696) (lf 3422773267) (lf 3422773267)) (lf 11363464596172608667668) (lf 136903762026697) (lf 1711436585126035516)) (node (lf 6241361947) (lf 11732412989545260630046) (lf 6510338079) (lf 3277089)) (node (lf 10773132750418941878306) (lf 44535120453701) (lf 136904835915977) (lf 3473749)) (node (lf 7315234853) (lf 6375989323) (lf 132507192090831) (lf 3506559))) (node (node (node (lf 117108257235091) (lf 1917034) (lf 117108257235091) (lf 117108257235091)) (lf 104465886920854) (lf 12765570287955625000986) (lf 17249050865)) (node (lf 1302559) (lf 17248526497) (lf 1585320401457250336) (lf 3309867)) (node (lf 10847144907794660253730) (lf 8560262142083443769540) (lf 61030076801067) (lf 3391845)) (node (lf 4228243499) (lf 62128917192783) (lf 132507192107241) (lf 100066832859176)))) (node (node (node (node (lf 13020446866) (lf 128654940913716) (lf 13020446866) (lf 13020446866)) (lf 11879702697) (lf 1080987069898653896) (lf 811059)) (node (node (lf 1253401) (lf 136355146301546) (lf 1253401) (lf 1253401)) (lf 11584834533905444192282) (lf 68725987057693) (lf 3211529)) (node (lf 53328528793625) (lf 4899512387) (lf 7181492323) (lf 3391803)) (node (lf 97318121824421) (lf 1053955576194228418) (lf 8389501005) (lf 3482023))) (node (node (node (lf 385055) (lf 1523770) (lf 385055) (lf 385055)) (lf 3959840787) (lf 121510599237829) (lf 2072811)) (node (lf 50031738740763) (lf 12685058221) (lf 139103322218701) (lf 3227927)) (node (lf 11208532131) (lf 1630279) (lf 1612349146651181094) (lf 3490121)) (node (lf 129205167055019) (lf 14027432133) (lf 7584211051) (lf 3375485))) (node (node (node (lf 10403111059) (lf 138551887888456) (lf 10403111059) (lf 10403111059)) (lf 12148048020) (lf 123709622395033) (lf 16980484285)) (node (lf 4093878293) (lf 12819292335) (lf 123710025195727) (lf 3195173)) (node (lf 99517413531813) (lf 119310502125765) (lf 136905372803241) (lf 3391835)) (node (lf 11879686309) (lf 7449862223) (lf 131407411994831) (lf 102264782405656))) (node (node (node (lf 117108525703317) (lf 123159932829786) (lf 117108525703317) (lf 117108525703317)) (lf 31339772715033) (lf 14967087323) (lf 17249018081)) (node (lf 2080595991) (lf 1153025970829394080) (lf 123710025179297) (lf 3375413)) (node (lf 127004935774371) (lf 8560262142083443769480) (lf 13355929156955920744490) (lf 3359079)) (node (lf 7449600047) (lf 62128917192777) (lf 132507192074417) (lf 1376296)))) (node (node (node (node (lf 110512261243017) (lf 102266795671606) (lf 110512261243017) (lf 110512261243017)) (lf 132503030833321) (lf 6107586627) (lf 3080313)) (node (node (lf 10330428900450345582600) (lf 138555109113976) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 33539064504349) (lf 123709890978005) (lf 3260685)) (node (lf 15100813471) (lf 5167980613) (lf 7181459491) (lf 3309885)) (node (lf 792726454291169416) (lf 6241755211) (lf 132507057873101) (lf 3473779))) (node (node (node (lf 1695903) (lf 128655343566906) (lf 1695903) (lf 1695903)) (lf 29140480991253) (lf 120960776315076) (lf 1925307)) (node (lf 120407194837147) (lf 16980091037) (lf 9298167940976811344076) (lf 3490073)) (node (lf 1351717) (lf 113812943986883) (lf 131407143297191) (lf 3293515)) (node (lf 1417261) (lf 15906480325) (lf 7449960551) (lf 3473789))) (node (node (node (lf 46732801122323) (lf 126458065109076) (lf 46732801122323) (lf 46732801122323)) (lf 11437260579666835947558) (lf 1008925627771322520) (lf 25636487262)) (node (lf 10537361557) (lf 12819341489) (lf 123160269275294) (lf 3309863)) (node (lf 1368103) (lf 128107668906183) (lf 1117024664621465768) (lf 3342687)) (node (lf 15906218149) (lf 16040730831) (lf 1080995317913600174) (lf 119856968712216))) (node (node (node (lf 954848893111279762) (lf 136354072559706) (lf 954848893111279762) (lf 954848893111279762)) (lf 66524279119913) (lf 53332555817045) (lf 3187075)) (node (lf 6375858207) (lf 4765294659) (lf 123709890896033) (lf 3506485)) (node (lf 127005338427555) (lf 58829979623499) (lf 1941613) (lf 3359083)) (node (lf 16040468655) (lf 114912858317001) (lf 132507057856689) (lf 128654135607336)))) (node (node (node (node (lf 368669) (lf 123157516910646) (lf 368669) (lf 368669)) (lf 3691421747) (lf 51132995624981) (lf 25233924152)) (node (lf 119307817394325) (lf 68723570810925) (lf 121510733455565) (lf 3211535)) (node (lf 1008894837821505688) (lf 112713432342723) (lf 7315431461) (lf 3547567)) (node (lf 1044931881915957384) (lf 7315529805) (lf 139104396091597) (lf 3375481))) (node (node (node (lf 3422724115) (lf 116561655005256) (lf 3422724115) (lf 3422724115)) (lf 11363464596172608782372) (lf 120960574849172) (lf 68726792364093)) (node (lf 1286173) (lf 4228341807) (lf 9298167940976408625308) (lf 3244315)) (node (lf 29140078370853) (lf 113263121064130) (lf 130857387475110) (lf 3342673)) (node (lf 7315234859) (lf 5436465223) (lf 7449927759) (lf 3383707))) (node (node (node (lf 46732801187861) (lf 138552693194836) (lf 46732801187861) (lf 46732801187861)) (lf 12752183462) (lf 52233044189211) (lf 141304224751857)) (node (lf 14832378013) (lf 17248542897) (lf 53332690051105) (lf 3457321)) (node (lf 56628540153895) (lf 128107668906181) (lf 1925227) (lf 3473761)) (node (lf 3288719399) (lf 16040714439) (lf 1657386792662171696) (lf 131951596797976))) (node (node (node (lf 1252017190694215698) (lf 131956428636256) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 11511308765289750265880) (lf 68725718605909) (lf 3350935)) (node (lf 14966595743) (lf 5570617411) (lf 9445746397716005191840) (lf 3424567)) (node (lf 1035923583082487970) (lf 12175328513094859710530) (lf 8389501035) (lf 3342701)) (node (lf 16040452263) (lf 132506252353743) (lf 132506789224625) (lf 100067638165556))))) (node (node (node (node (node (lf 1335443) (lf 119858847760436) (lf 1335443) (lf 1335443)) (lf 1369121227842879528) (lf 1008921229322191048) (lf 9445818464106941382832)) (node (node (lf 100615985488019) (lf 136354877866086) (lf 100615985488019) (lf 100615985488019)) (lf 11584834534455804051498) (lf 68725987057749) (lf 3547567)) (node (lf 14966841503) (lf 1613893) (lf 876643) (lf 3277113)) (node (lf 10920724719606218145828) (lf 129206375243971) (lf 8389533805) (lf 3408241))) (node (node (node (lf 1679517) (lf 138550679928886) (lf 1679517) (lf 1679517)) (lf 3691405347) (lf 1531270608053633044) (lf 16712007896)) (node (lf 972865490711117960) (lf 12685107373) (lf 123709890928845) (lf 3195157)) (node (lf 3422871587) (lf 116561655931074) (lf 1892455) (lf 3342663)) (node (lf 58827831861283) (lf 13758980293) (lf 1135037413930401964) (lf 3506553))) (node (node (node (lf 5570256915) (lf 128656283091016) (lf 5570256915) (lf 5570256915)) (lf 103915996881045) (lf 119311307448473) (lf 17249050861)) (node (lf 2214830101) (lf 12819325111) (lf 6376087631) (lf 3293473)) (node (lf 95119098552483) (lf 1477220814650114056) (lf 136904835915945) (lf 3490133)) (node (lf 7315365933) (lf 7449731147) (lf 132507192090799) (lf 92369177608216))) (node (node (node (lf 99516339626131) (lf 1966192) (lf 99516339626131) (lf 99516339626131)) (lf 31339772813353) (lf 12765570287955624935450) (lf 17249050849)) (node (lf 2214846491) (lf 104466222547104) (lf 1585320401323032608) (lf 3211569)) (node (lf 10847144912193109418018) (lf 7969930299079227113608) (lf 13355938164705535475786) (lf 3424613)) (node (lf 7449468971) (lf 53331750395977) (lf 132507192107217) (lf 102265856147496)))) (node (node (node (node (lf 1122313) (lf 131953475846196) (lf 1122313) (lf 1122313)) (lf 132503030849705) (lf 6107603027) (lf 679987)) (node (node (lf 10330428900450345598996) (lf 138554169589866) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 855787295844155546) (lf 68725718556749) (lf 3178765)) (node (lf 53328528777241) (lf 46734412128323) (lf 6913024067) (lf 3440955)) (node (lf 128104447402149) (lf 1679437) (lf 8389500973) (lf 3359091))) (node (node (node (lf 647199) (lf 119859250413626) (lf 647199) (lf 647199)) (lf 1482805) (lf 121510599237781) (lf 2072795)) (node (lf 50031738707987) (lf 12685058205) (lf 139103322218653) (lf 3277079)) (node (lf 11476967587) (lf 56629748359235) (lf 1612345298024710182) (lf 3162443)) (node (lf 837765199746654370) (lf 14832771277) (lf 7584211047) (lf 3391869))) (node (node (node (lf 1220629) (lf 1736788) (lf 1220629) (lf 1220629)) (lf 103366241058964) (lf 136904298930329) (lf 16980353213)) (node (lf 6241361941) (lf 12819292319) (lf 123710025195679) (lf 3227941)) (node (lf 94569275629730) (lf 128106595147973) (lf 132506789159081) (lf 3440987)) (node (lf 12685025453) (lf 14027448523) (lf 131407411994799) (lf 109961363914776))) (node (node (node (lf 117110136316053) (lf 126458467762266) (lf 117110136316053) (lf 117110136316053)) (lf 66524279136297) (lf 14967070875) (lf 17248952545)) (node (lf 4228112411) (lf 140750240481440) (lf 123709890961617) (lf 3391797)) (node (lf 100617059377319) (lf 8560262142083443753096) (lf 13355938164155175485482) (lf 3408231)) (node (lf 11879702699) (lf 12396644407632502292552) (lf 141303419363537) (lf 119858042454056)))) (node (node (node (node (lf 11275534473) (lf 109963377180726) (lf 11275534473) (lf 11275534473)) (lf 16174686381) (lf 6107586579) (lf 25233924152)) (node (lf 88520954929301) (lf 68723570860085) (lf 123709890977997) (lf 3293453)) (node (lf 10805813401) (lf 5704851525) (lf 7315677253) (lf 3277119)) (node (lf 1044931881915957412) (lf 7315497035) (lf 132507057873069) (lf 3506547))) (node (node (node (lf 1695919) (lf 131953878499386) (lf 1695919) (lf 1695919)) (lf 33538930286629) (lf 990910679573102740) (lf 1794235)) (node (lf 837756402579759250) (lf 9298010295745849426076) (lf 8265136760400524181660) (lf 3522841)) (node (lf 29139809902627) (lf 127007083520195) (lf 130857454854342) (lf 3342667)) (node (lf 3288703019) (lf 15906611405) (lf 61030076833839) (lf 3506557))) (node (node (node (lf 29139004497941) (lf 128657088397396) (lf 29139004497941) (lf 29139004497941)) (lf 11437260579666835947542) (lf 1117012018828214424) (lf 25636487230)) (node (lf 12684861595) (lf 12819341473) (lf 122610177917086) (lf 3375401)) (node (lf 30239321546787) (lf 119310502125705) (lf 1080992019110232232) (lf 3375457)) (node (lf 15906349229) (lf 13893198023) (lf 1974385) (lf 123155503644696))) (node (node (node (lf 954862087519248530) (lf 138553095848026) (lf 954862087519248530) (lf 954862087519248530)) (lf 66524279119897) (lf 68725987057755) (lf 3195139)) (node (lf 10805829787) (lf 5033730115) (lf 123709622460577) (lf 3522869)) (node (lf 127005875298467) (lf 58829979639883) (lf 7584194667) (lf 3391851)) (node (lf 11745452199) (lf 123709085573325) (lf 132507057660081) (lf 131952670539816)))) (node (node (node (node (lf 630813) (lf 126456051843126) (lf 630813) (lf 630813)) (lf 3959857203) (lf 46734814781461) (lf 141303956185305)) (node (lf 720660063086346376) (lf 68723570810909) (lf 139103053766869) (lf 3244303)) (node (lf 2617548835) (lf 117111478853827) (lf 195720318304324) (lf 3178821)) (node (lf 1044931881915941000) (lf 6241755205) (lf 139104396091565) (lf 3408249))) (node (node (node (lf 5570207763) (lf 1638472) (lf 5570207763) (lf 5570207763)) (lf 11363464596172608782356) (lf 123709622493385) (lf 208915598770268)) (node (lf 2214830107) (lf 4228341791) (lf 1826911) (lf 3277083)) (node (lf 3020234789) (lf 126457260597442) (lf 136905372803303) (lf 3375445)) (node (lf 4094042157) (lf 6376005711) (lf 7449927727) (lf 3408255))) (node (node (node (lf 10182836931263069331474) (lf 1785946) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12752183446) (lf 51133398278171) (lf 141304224751841)) (node (lf 12684861589) (lf 17248542881) (lf 1585320401457348688) (lf 3162411)) (node (lf 56628540137507) (lf 119310502109321) (lf 61030211084363) (lf 3490145)) (node (lf 4228259887) (lf 16040845519) (lf 13577312605488510795824) (lf 136349643374616))) (node (node (node (lf 1252030385236402194) (lf 136354475212896) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 1531963) (lf 51133398294557) (lf 3416479)) (node (lf 10671579287) (lf 13356277955) (lf 9445746397716005126304) (lf 3473719)) (node (lf 1035927981531652258) (lf 113813212455107) (lf 7315742797) (lf 3285391)) (node (lf 16040583343) (lf 123709085556937) (lf 9445818464107210014928) (lf 102266661453876))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x93244bc06f0875 0x1ef43ce48998292 0x226e30886170f1e 0x18fc44ec6810f65) (w 0x228634e8030913f 0xc433b87ab0d39 0x57c0b088a3800a 0x5861c4830482bf)) (q (w 0xaa452c2bb0cad 0x1ce22cdc59b0b32 0x1e7430a48a78f52 0x229c34d48a98d12) (w 0x1be63de86f8914f 0x8c33987a90d1d 0x12456c0051157 0x16ac29646738ce6))) (q (q (w 0x22c633c8690915f 0x22d634e88b38046 0x22aa251c4a30055 0x12455c0050286) (w 0x57412a48b78cee 0x22ee34187689173 0x13c21248bd8a3e 0x23063c68772917f)) (q (w 0x1d94461c7b10f3d 0x231e1838522918b 0x1db436bc7bd0dad 0x232e283856e9193) (w 0x1dd2466c1ff0071 0x233e3d687758f7a 0x2346283857d0acd 0x15a2469c5c90071)))) (q (q (q (w 0x233246ac5070aee 0x1ea438f48d787ba 0x76c0d4471f8e5e 0x19dc284800483b7) (w 0x103c30848d98cf2 0x2376034843891b7 0x148a46fc5050a41 0x1ef43b648e1862e)) (q (w 0x87c14b823c91c7 0x14fc334862091cb 0x1a243dd865891cf 0x230e46186ee91d3) (w 0x1eec32b48eb8c36 0x23b630e879d0d12 0x1e60aa807904c1 0x188a392c79b0e49))) (q (q (w 0x182c29148ef8cd6 0x1a0c3d2861c91e3 0x1cb6342872c91e7 0x1872479c8f30db9) (w 0x1c2a47ac6890f3a 0x23de143870b8d12 0x1b4a47cc6610c45 0x141429146d38f36)) (q (w 0x1e7c33f876511f7 0x11dc32148fd8c36 0x1e843d1878891ff 0x240e471879c9203) (w 0x1e74482c7bd0f75 0x23b62d788ec920f 0x1d02484c8bb0de5 0x1d8437a490b8f62))))) (q (q (q (q (w 0x1e343a2490d8e8e 0x1da621387458ed2 0x1d1a487c6610c49 0x1d1e21386858d0a) (w 0xaa488c9070c31 0x1e7c30c49138566 0x1a1e34386f6922b 0xbc237bc8eb0479)) (q (w 0x23cc0c449178432 0x24660b9826091e7 0x1eba48dc4c10cb1 0x247e3cf891d8f62) (w 0x1952490c61d0c86 0x248e37686890f76 0x10d2492c5470c45 0x1ef43c749278642))) (q (q (w 0x1b72494c6110dda 0x230429646dd8d06 0x1e142ee492b8f4a 0xbba496c7bb0d12) (w 0xac4175492f8432 0x1aee3d586ba9263 0x24ce32c83cd0cad 0x185a49ac5510c4d)) (q (w 0x1ae249bc6810f42 0x1a043d046b98f52 0x24ee19184349273 0x1ad2310c54b0c41) (w 0x24f63d386b58ec2 0x1d9249fc59f0055 0x244432a49418f62 0x25163d886ee9287)))) (q (q (q (w 0x13944a3c3c10ca9 0x16e432d49498986 0x7ec01c494b898e 0x1ac64a286b0929b) (w 0x14e2454c8a90f75 0xb1c12f494f82e6 0x14142d7852c92a3 0x14be282852e92a7)) (q (w 0x25562d785050a55 0x1bc24abc89d0e85 0x167449f4959913a 0x256e2ce8608927f) (w 0x148a4aec76911c1 0x195c3dd86890ec6 0x2586482876292bf 0x195236dc7a30db5))) (q (q (w 0x87412049638b7a 0x259e2c3863e92cb 0x63412449698f66 0x1d043d8875892d7) (w 0x25be14b828892db 0x19f6018867d0d49 0x86417346a58eaa 0x25c615282488eab)) (q (w 0x19024a3c3bf128d 0x1dfc38b49738b0e 0x1c5e01882c50d42 0x6224bac8e30ec5) (w 0x1ec436c48c99192 0x25e648287ac92ef 0x242c3cf497b8c7e 0x25fe0aa853c92fb)))))) (q (q (q (q (q (w 0x1962395c78d0e55 0x1e7c30a49819152 0x1d044c2c67f1307 0x231430a4987884e) (w 0x262e10c82e89313 0x1bba469c5cb11a5 0x182c47046ef92ee 0x263619c853692ef)) (q (w 0x2924c7c2b10495 0x129425149918236 0x18bc26088748947 0x264e1d98328894b) (w 0x265641f844b10c1 0xedc01584af0b4d 0x244e15a8912932f 0x22924ccc1730339))) (q (q (w 0x190c3d686890f76 0x221c2e1888c9337 0xca24cec5050a0e 0x1cba4cfc301074e) (w 0x9cc120472f8f52 0x22b24d0c05b0282 0x2bc4d1c37906ea 0x69c23284630156)) (q (w 0x1d4c3c049a58346 0x1e0601885c10d46 0xc5c28f87450845 0x26164c287ae934f) (w 0x147c4d4c89f0ecd 0x8fa4d6c3171357 0x1a1421249af80b6 0x15f431f49b18f4e)))) (q (q (q (w 0x19ce33a86729367 0x109233ac3170a3d 0x227c3d049b580b6 0x26de13b86188f43) (w 0x8a4dcc14111c1 0x16d4296468f8d1e 0x26f602b823e9377 0x15bc2b4839706f5)) (q (w 0x22d645a80308adf 0x19e633c8311116d 0x19da45bc06f08a5 0x15dc28f46778f56) (w 0x9224e0c507137f 0x19024e1c6410522 0x197431149c58afa 0x15fc18c851e938f))) (q (q (w 0x198c32849c98a0e 0x2736243863e9397 0x147a4e7c57d0c89 0xfb42f149d1862a) (w 0x27561f685da93a7 0x177244ec89d0ecd 0xae432b41838306 0x276644e89c493af)) (q (w 0x276e34087670a41 0x16d429549dd8f66 0x1a243b1852093bf 0xc5c3b449e18f76) (w 0x141c29049e38cea 0x19fc3b2852093cb 0x19523b2c6190f3e 0x14f24f0c5ad13c2))))) (q (q (q (q (w 0x262429049e782ee 0x141c2bb89e09313 0x27a62d6865493c3 0x180a4f5c2910479) (w 0xc5c21149ed8b52 0x27c60a0824093df 0x190a4f9c1410489 0x1e3c30849f58522)) (q (w 0x26c430d49f78d12 0x8f448488e093f3 0x1e8c3b849fb8282 0x1bf24ffc7c113fb) (w 0xfb426f46fd8f46 0x280e0ae852c9403 0x27ba502c05b0481 0x195233fc67f0e82))) (q (q (w 0x1a063b886810f82 0x237a3a0c8a90ca9 0xc1c21d47718282 0x1a0c3ae84de940f) (w 0x13c50346838f16 0x281e48e87588ebb 0x2482504c5af0e81 0x1e8430b4a0b852e)) (q (w 0x283e4bc8654941b 0x25e43214a118c7e 0x285603780a69427 0x1eec50bc7bd0f09) (w 0x161c3d047bb8bb6 0x181250cc6170f43 0x1b5c3c74a1b8aea 0x18fa36bc6110312)))) (q (q (q (w 0x1a263b686890f5a 0x18fa3c7c2970c85 0x1d843af4a1d8af2 0x1d863d384e70ebf) (w 0xb9a50fc5b50e81 0x1812510c6590572 0x1b140884a238b52 0x289601886a10efe)) (q (w 0x1dce3c687730a55 0x1852513c53f0c45 0x1a7c01847a18f42 0x185433f879e8d3f) (w 0x28a62bb89e48cff 0x25f630a897d0845 0x195a3c5c78d0f15 0x27fc32c4a2b8b52))) (q (q (w 0x23d43b64a2d92aa 0x28be2d4874091eb 0x1c02518c5870bb5 0x1a412547018e3a) (w 0x28d606484e09467 0x2552394c7a30e51 0x1892344c5870d12 0x1dcc3e14a378cd6)) (q (w 0x1ace3d186b28ee7 0x18fa3b3c7a30ecd 0x227c3a149dd93ba 0x1d0a44fc3170846) (w 0x161c44f47438f46 0x28e609a88de913f 0x147a51dc21f0479 0xe3251ec52b12ea))))))) (q (q (q (q (q (q (w 0x242411e4a3f8602 0x22f645e87949213 0x220a34dc7a90d35 0x1dc2520c5050a0e) (w 0x236a484c1411212 0x205245ec317117a 0x27ba46dc21f043a 0x1e443084a43881e)) (q (w 0x29162a686228f23 0x97a4d3c505134d 0x1d2523c2cf010a 0x2926126824901be) (w 0x292e25684af0055 0x12ce25984b10055 0x190a3ddc7bb1149 0x1ecc3ad848d146a))) (q (q (w 0x9c01285a4946b 0x293e0bb8264949b 0x294611282bb0511 0x294e42e862d10ad) (w 0xc6a52ac17304b9 0x295e29085250a12 0x16862d080290b45 0x168e320891d0f0d)) (q (w 0x181a52cc5050a59 0x216252dc66f080a 0x285c3b64a5d8b0e 0x285e14886408edb) (w 0x297e07b80d30239 0xc2530c4c10e81 0x1952453c3f1114e 0x1ebc3204a638b6a)))) (q (q (q (w 0x25e432047af8f62 0x299e23b863e94cb 0x215a534c015013d 0x1eac3904a6b8aee) (w 0x1c8e3cd87228e43 0x29b6011831b0d26 0x22c601188b10dcd 0x19dc0024a6f840e)) (q (w 0x29c6245863e8cef 0x181a2d1c5a30bb5 0x1822539c6010762 0x11dc4284a7589ee) (w 0x29e6305851e94ef 0x1a5e01187530d2d 0x8fa53dc0cf047d 0x196253ec057053e))) (q (q (w 0x2a061618a7f898a 0x2a0e0f681eb04a9 0xa7c14e848b0045 0x190a542c6410c7e) (w 0x2a262468a87853e 0x1a442c6858f0045 0x1a6c0184a8b8f56 0x16542cb802a8d37)) (q (w 0x23e028808e951b 0x1e7a547c40309fd 0x160c01147af8f5e 0x1eac3488a850b0a) (w 0x2a242dc80310d3a 0x1a7606982ea8d23 0x1bc23bbc7b10eed 0x5405346f18f46))))) (q (q (q (q (w 0x1ebe3d78618950b 0x176a3bdc78d0ef5 0x4641784a91868a 0x13e408d84569527) (w 0xfd41b34a9589fe 0x2a6600a80a4952f 0x76a51fc3a7147d 0x141451e41b7836e)) (q (w 0x27762c389dc83b7 0x1245ec5071179 0x1a5401140058cf6 0x1a4e34980228cf7) (w 0xc2011c6990045 0x1a8c01846958d42 0x1a66364812a8063 0x1842095c6cb0255))) (q (q (w 0x1e4c30846a18f2a 0x1b263cb86108d47 0x4aa308c7990c21 0x1c7435b412b8f1a) (w 0x1b2e38e87108d6f 0x1a62388c7bd0e95 0x1ec438646998f7a 0x1c763d8874c8e1b)) (q (w 0x1a8a3a5c7b10f21 0x1ea436f46a38f46 0x1a9e3d586a68dbf 0x1b82366c7ab0d99) (w 0x1eac39846e18f56 0x1aa63cd86a88e63 0x1b3a356c79b0d59 0x1e6c00246cf8f36)))) (q (q (q (w 0x19ee3bf867a800b 0x1b1a34ac77f0d29 0x1d4c39a46c78ea6 0xc63a980308e6b) (w 0x237a011c71b0045 0x11dc417471b827e 0x1514313474d9062 0x18fa3bfc4450ea7)) (q (w 0x74c0a7474d8e9a 0x1a43c6c24d0496 0x1e4e0a088e48f23 0x19023cac027016d) (w 0xa5c2c3879312b2 0x1e4600387908f2f 0xa5c4048477100d 0x1e6e4b387998c82))) (q (q (w 0x1d363a687990c7d 0x1e6a3ccc7930ff9 0xc7c1b3479b8b0e 0x1ea608280888f47) (w 0x1346269803509a1 0x222a269c2bb0cb1 0x147a3d5c5870afa 0x15f428f47b18a0e)) (q (w 0x2082403ca410f7b 0x259e269882313d2 0x14da4ddc50d1375 0x5d429e4a3d8a82) (w 0x2a6e07e811c82eb 0x2a7613c80110315 0x1f1a54fc57d1041 0x1f2a550c27104de)))))) (q (q (q (q (q (w 0x2a8655087e504f2 0x2a8e03882af0495 0x2a961ac835d0c05 0xf961f583e51169) (w 0xfae1e983db06d9 0x21fa553c22504a9 0x130442f44a5894a 0xa0c2324aa990c2)) (q (w 0x1f8c13587e49557 0x9bc13a87fc955b 0x121445a4aad955a 0x213c43084e11292) (w 0xa5414982eb0216 0x1d7c0a0823d0522 0x196415e82bf0f4e 0x251410f879d120a))) (q (q (w 0x228a4a4c6190f3e 0x25243f64aaf8a16 0x9d44024949900a 0x2524559c7ed1563) (w 0x2ad635d88a09293 0xdf24a4c9491059 0x27dc23185090a0e 0x28ec1c786ed0e22)) (q (w 0xbac39882911226 0x13844a3810b1142 0xaf415f821f09be 0x2aac51d4ab78cb2) (w 0x1d6c3ac86f10e3a 0x1d3a555c659156e 0x31c23284250e86 0x1a543628111017e)))) (q (q (q (w 0x11d426f84e1128e 0x1b040884ab7881e 0x25264a488689573 0x2522557c509155d) (w 0x141443149499552 0x2af628288549577 0x121455fc3190845 0x2b063168870890b)) (q (w 0x218c41f85450c45 0x1d2c2118505062e 0x2aaa561c21f1216 0xafc15e8ab704e6) (w 0x2b0c3ac87bf0cb2 0x103c435886108ea 0x19ec3624aab8282 0x18b443d4ab78222))) (q (q (w 0x2aae5548aaa958b 0x2b1e269874b0f7d 0x213c42f8aab0fd9 0x2ad40584aab900a) (w 0x2524555882c956b 0x11d456187be9293 0x20144308659081e 0x2aae4278aa910be)) (q (w 0x1d2a558cab10c2d 0x2ac43f64ac3843e 0x19643e0893910d2 0xae4554882d1556) (w 0x10423549499292 0x2ac635486929557 0x1892564c62d0fb5 0x18b43fa4acb8892))))) (q (q (q (q (w 0x2b3e05788ac959b 0xa540ee88b10411 0x6240c5857f0b02 0x444f085211476) (w 0x219c513886295a3 0x19544f485b515a7 0x9cc568883e95ab 0x2b2c31287d3088a)) (q (w 0x1b6c37885070282 0x219456a87c10ece 0x21ac3f688050c5a 0x18b444646db9552) (w 0x2b5613a861695a3 0x2b5e15f82bd1169 0x1484450857f1165 0xaf428385b915b3))) (q (q (w 0x219414a8293057e 0x18b411e86590caa 0x1e744a08945120a 0x2b540a0821f0f3e) (w 0x21a43f6880504ea 0x252436d886b1552 0xf4420346db84fe 0x25261ee833c87a3)) (q (w 0x95a56dc7bf0ca9 0x1cbc3474add8576 0x2b860ae89ba95bf 0x2b8e149813d0479) (w 0x228a572c5b51285 0x139a573c15b02b2 0x10543a54ae98222 0x902576c51315d7)))) (q (q (q (w 0x25044a285230eba 0x185c48384d28ebb 0x1644011877c920f 0x22841d088b28b23) (w 0x1dc44b1877d8a46 0x12577c1410a0a 0x11d44f74af1882e 0x104c33949ef881e)) (q (w 0x1d0c2114af38822 0x16bc4524af5862e 0x182c20f852295ef 0x2b8a57cc241083f) (w 0x2bee13a8ae3843e 0x14da57ec5ad1149 0x11ec55f4aff8b86 0x2c0e317886a9603))) (q (q (w 0x50429246db8db6 0x5044758a3a960b 0x2c2608884e2960f 0x2b6628385bb15b1) (w 0x14143b885bf0ef9 0x15fc2b4477d8282 0xa445834b0b8a0e 0x2c3e008834a961b)) (q (w 0x6ac145803b0165 0xa22588c6bb0dc2 0xbb2589c23f0182 0x17411f40fd81fa) (w 0x148258ac21f052a 0x26ea58bc5070282 0x141c4324b1982aa 0x2c7618b85249637)))))))) (q (q (q (q (q (q (q (w 0x108a58fc94709bd 0x22d2187c411061e 0x7ac0c34b2183ce 0x25dc21141e183c2) (w 0x141c44641eb862e 0x2c8e18b842692ef 0x24a211cc23911c1 0x6ba494c2410a0e)) (q (w 0x10403f4b258262 0x104420986768083 0x21f42d6887a80ff 0x2c9e2da887a8823) (w 0x2362594c62f1101 0x8ac33c48d98a16 0x19e646c89f70a46 0x19da595c7311141))) (q (q (w 0x2032187c68f061e 0xc3c4504b2d8a0e 0x130c58f430f8d36 0x154187c30f163f) (w 0x2c54571823f026e 0xafc10f82971476 0x1ecc3788743057a 0x1edc3af87ad120a)) (q (w 0x442597c4870f1e 0x73c36082b7017a 0xf0417582ef0d36 0x138432a84df0216) (w 0x1b0613a88688783 0x6ac1454b2f965e 0x1ae436f85130166 0x1a3c349800513ee)))) (q (q (q (w 0xe8c09b8055083a 0x2bec51d8b15047e 0x2514386878f0c82 0xa5c3cf879d123a) (w 0x9d430b8275043e 0xafc22d8b2f10fe 0x26143c746b9857a 0x1ae43f887f9090e)) (q (w 0x2cbe37887928d73 0x107c3514b318f66 0x504121805511b2 0x87c14b8b1f1142) (w 0x1bc43b382bd057e 0x1d7c3d689050f66 0x2cce243878f0f6e 0x241409d8143061d))) (q (q (w 0x28ec58a823f00aa 0xc3e15e82bf043e 0x26d4121813b00fd 0x2284381827d00b6) (w 0x184c10f8b1f0d36 0x24143af8b33061e 0x1eb43db87430de2 0xa5c243878f0f66)) (q (w 0x218415e82bb057e 0x1092187c6db0d72 0x90a35cc41300aa 0x2c560a089b580ba) (w 0x90c212812100fd 0x228435f80b300ba 0x1d0c22d86b90d2a 0x79c14487b30de2))))) (q (q (q (q (w 0xa5c10f870b050e 0x196426184c50cae 0x121c3c787ad120a 0x2cd613a8b069667) (w 0x2b8c0de88f70dd9 0x2cc02a824291ef 0x15940d5801d027a 0x1c2c14482870252)) (q (w 0x1ecc3d686f10d46 0x163c3474565843e 0xa1c597870e966f 0x2ce610f829703ce) (w 0x1b6c1878b3310c1 0x251c08884e4861f 0x23ae4758afa9667 0x1d6c3618b331141))) (q (q (w 0x163c45946c38f82 0xec35f80b29667 0x87c571823f0cf6 0xa5c58388689677) (w 0x6ac3488654967b 0xa2c45086e50986 0x2cec09b88b30d2e 0x87c14b8a3b15c6)) (q (w 0x122c54482bd057e 0x2cfe3e0870f0f1e 0x18cc4324b418f66 0x130c45088b30b0a) (w 0x2cca5a1c2bd057e 0x122c14b86411512 0x2d0c3618b338f1e 0x190454482bd057e)))) (q (q (q (w 0x1ecc3c7848b052e 0x2cc020808e8d87 0x1abc45981bd0516 0x137434a88a10d7e) (w 0xaec15f821f0986 0x2ccc4504041857a 0x215a047c2bd057e 0x16c456944dd8c66)) (q (w 0x10432a808f12c6 0xa5c3208a8908b6 0x1ad4361878f0916 0x1ecc3e08b410dea) (w 0x6aa357c45b0e1e 0x2adc27245618ac2 0x130c58f89470916 0x1bd622487d28d87))) (q (q (w 0xdcc2c185130acd 0x228400288b31622 0xa5c26186530d3e 0xdce15e82bf043e) (w 0x160e59e8b2f0d5d 0x10e2357c13d0485 0x2ade0a08243009e 0x1b0636d86c10b05)) (q (w 0x1822569c5b5110d 0x5041214b2f842e 0x22cc36188a09667 0x227644e8640967b) (w 0x9cc5a0c6f50c49 0x1b6c2c186c1109e 0x71459e4583861e 0x2a243208a3b0916)))))) (q (q (q (q (q (w 0x2514482875f0f1e 0x1e7c3ce87a7123a 0x6aa360c2970c32 0x1a44059828b0276) (w 0x1a3c32a86bf0dbe 0x71402880410cf6 0x190451d823f0916 0x241435a878f1512)) (q (w 0x1e9c48e89450e1a 0x1b0430c879f0f3a 0xaf415f821f052e 0x160e2c187ec8083) (w 0x23da35acab100c1 0x2cec14446c1843e 0x1f043df86f10e1a 0x22cc4508b390cae))) (q (q (w 0x1e3c320848b0d82 0x130c262821f052e 0x2a244ac8a7c91ef 0x1bc43858b1292b3) (w 0x2c4e54487b30f5a 0x1394049801107e1 0x39c03081ab0af2 0x1b94016802f01da)) (q (w 0xec59d873b0d52 0x22cc3498697026e 0x28ec11f8289050e 0x1acc378870d0ebe) (w 0x19643e087bf0f8a 0x190424586c111ee 0xbe10f82970f1e 0x24e10f82971625)))) (q (q (q (w 0x116c598802f805e 0x3b65a0886881cf 0x213c073827504e6 0x195c0e28b2081cf) (w 0x1c344828a3b050e 0x87c3cf879d128a 0x160c07387ec8d67 0x2c1a073c30f0db6)) (q (w 0x1bbc0c54583852e 0x4f609e8ae30382 0x706249867b0ea1 0x33c53e86b10129) (w 0xe8c09e81c10196 0x87c14b878f0c82 0x1f5c42180111662 0x21fc3128acb088a))) (q (q (w 0x1f5a09ec8530b06 0x9cc43f84939596 0x1fc4429813d04ea 0xc3c22d86db01ce) (w 0x4f60778b3a81cf 0xc3e3c789790cb1 0x118a358c4770982 0x22cc33b8391082a)) (q (w 0x130458f84df1142 0x1a6c0638ab88d83 0x217a377cb1f09c2 0x1ee43c7875188ee) (w 0x39c36d87930d0e 0xa2422e86588d0f 0x1e7c3ce870d120a 0x1fb4343886091ef))))) (q (q (q (q (w 0x29de2438a768d0f 0x24143af8aa90781 0x29dc3c787ad0f6e 0xafc15c827f0c76) (w 0x1b6c07380ed057a 0x3b6343827504e6 0x2aba1e0cacb0fa9 0x119432a83c7015e)) (q (w 0x1a8c388890508c6 0x103c3c787b30f5a 0x2b2c554885308fa 0x3b4436887f0fae) (w 0x87c36d82bf057a 0x1a1c139827501ce 0x2abe4bc878e81db 0xf045548a77061d))) (q (q (w 0x2aba187c6b110ea 0x2aa4429865908fa 0x21b443f87d71596 0x9d413980ed061e) (w 0x1fb434380e70db6 0x3b61d2840681cf 0xa64187c58f0c81 0x22d2343c8b30783)) (q (w 0x137c58f8299073a 0xaf415f86430c7e 0x39c40246db8cb2 0x2abe1128adc81cf) (w 0xd2255cc58f0e35 0x22821a4c9470796 0xa1a1e5c2bf057a 0x2b7614c8641037a)))) (q (q (q (w 0x23aa574c3e515d1 0x13c4f848eb84ea 0x1e7c4a289f09627 0x87c14a89bc9643) (w 0x2ce609b8240937b 0x2d0608883e509c9 0x2c1253dc29514f5 0x2d0e45983a3073e)) (q (w 0x2d043778295047d 0x16c434a86c5043e 0x196415e82bf0caa 0x2c865908ad4968b) (w 0x2aa256cc14115b1 0x87c53d4b039606 0x2d1e332886694f7 0x22525a4c62f0fdd))) (q (q (w 0x1b145a044a5894a 0xafc5a2869514f6 0x19542d88659057a 0x35402580729683) (w 0xf2c5a184de968b 0x16c415e82bf07ca 0x250447586550cb2 0x25144de87a70ebe)) (q (w 0x2d1c13a89b70f3e 0x2bec5a04b4381ce 0x1e7c3d389450ebe 0x2d0c5a382750c2e) (w 0x14f25a0cb0301ce 0xf945844b4382f2 0x1fdc4f48acc87cb 0x2c0c0738b410cca))))))) (q (q (q (q (q (q (w 0x2b662dc8ad8959b 0x2b42566cacd10d5 0x2254332889113d2 0x2b360738b03159a) (w 0x2b46232839508d5 0x2b12584c0ab08c9 0x39c332887d13d2 0xfa42bd85da958b)) (q (w 0x2b145948aa88af7 0x2b52562cacd1102 0x1392566c7c11272 0x32e1f68a010196) (w 0x2b12566cacd1589 0x2b543fd4b299152 0x5044f0888c9683 0x11e458449e18c5a))) (q (q (w 0x1fe44f088909613 0x2ca444a80e70cca 0x13045668b4893c3 0x1f0449c8b4113c2) (w 0x12964f084a5158a 0x12943f88ad510fd 0x129656287c11272 0x122c35945838b06)) (q (w 0x1e7c48e878f0c82 0x131430b8093052e 0x116c02086591266 0x1fbc23b8a0a8083) (w 0x244425285830082 0x24e13a87ec8083 0x2cd43f840418082 0x21a425282970082)))) (q (q (q (w 0xbfc1a783248083 0x104330886a894b 0xa4c357458381ce 0x2b8c45946af843e) (w 0x1d5a359c273137a 0x87c4f847578e22 0x139406581109223 0x11443a940cb87da)) (q (w 0x242454583ca8ea7 0xa5c10f888512c6 0x23a484c77f0f2e 0x2cfc379872b0692) (w 0xf9c1a5408f8f66 0xf2c33b86b30612 0x8fc1a4813700a2 0x23c378872911ca))) (q (q (w 0xa5c48488490022 0x196410f827312b2 0x116c13987970caa 0x1042c180e70cd6) (w 0x6ac2bc8866811f 0x2cec347828b0dbe 0x4dc24582bf057a 0x2b8c3c7802f0c82)) (q (w 0x1bc448e870d11ca 0x256404787c10f7e 0x160c14b821f04e6 0x104073866b0832) (w 0x122c59b402f88b6 0xa5c3c78a890c82 0x7c2858b10811f 0x295c29082430042))))) (q (q (q (q (w 0x1eb43b386f10e16 0x5042c3808f0f66 0xd0c1e5869b0e42 0xafc20c8297043e) (w 0xa5c4b94021857a 0x13c35788b2811f 0xc26239848b0872 0x6aa1a4ca2509c2)) (q (w 0x90c1f3c28b026e 0x7410f80c7017e 0xd2424684e1017f 0xafc14b83cb0dc2) (w 0x1bc4385875f057a 0x23c3d987ad0f6e 0x219c4f485b10dea 0x31e32c86550cd6))) (q (q (w 0x87c3ee8449156d 0x1e3c32084730b0e 0x1f043df86f1123a 0x160c14b802f018e) (w 0xbe02080e70cd6 0x2b8c02881370d81 0x24143af823f11ca 0x1eb43db86f10e22)) (q (w 0x1e3c15f82bd0f66 0xa5c43984770d62 0x31e10f827312b2 0xd263df891d0f35) (w 0x1b063c78a0709bd 0x19ac1398797018d 0x1043358866818f 0x162c56b472981ce)))) (q (q (q (w 0x1e3c544874d0916 0x1b14065474d84fe 0x11dc01086951082 0x1edc3af82bd057e) (w 0x2fc51240218e9a 0x841e586e109c2 0x1edc378870b0ebe 0xa5c3a687b30f5a)) (q (w 0x160c01780e7018e 0xaf415f89e90082 0x1ca432a85b10cb2 0x160c01787290692) (w 0x14409b83728043 0x1bcc3c585de805f 0x1acc063c2050b16 0x1e5a065c3cb15ae))) (q (q (w 0xd26335886704e6 0xf2c56b80c70611 0x123424586530986 0x1dc443140c789b6) (w 0x176c1f6883f0efe 0x1ed43b3878b0b0e 0x219c063878f0f66 0x2cf2063c6f50ca6)) (q (w 0x1bc4482875f0d5e 0x19043d987ad0f6e 0xc2614b85b30b0e 0x8fc12181850bc1) (w 0x1f043e186f10f16 0x10e402783090cae 0x11cc245848d09b6 0x1bd42628297043e)))))) (q (q (q (q (q (w 0xec35781aa8613 0x4dc12143738002 0x2cc00e80c10356 0x1a5437286bf06e6) (w 0x195c2d985ad0062 0x1c2c4828289050e 0x1e3c3d987ad0de2 0x130414b821f0612)) (q (w 0x31c43384c3098a 0x39c010866b0692 0x258a00ec0410b06 0x862de83310ee6) (w 0x1c34472813d07cd 0x19543e087bf0de2 0x2b5c34b85b10dca 0x11dc42c85790b16))) (q (q (w 0x1e3c320848b090e 0x9cc4ac82bd052e 0x3061398b31043e 0x1e3c320848714b9) (w 0x216209ec297018f 0x122c2438ad70b62 0x50452b4309891a 0x7c05f84e30bb2)) (q (w 0x1c8436283e51402 0x16c41e586950dc2 0xaf415f885913d2 0x289427040bf8caa) (w 0xaf415f86c30663 0x1d9c18480bf162a 0xa5c3d986f10e16 0x1eb44828655043e)))) (q (q (q (w 0x2fe09e87b70ebe 0x1bbc184c487109d 0xaf415f80bf0d5e 0x1eb448287b30de2) (w 0x30409e87b70ebe 0x136c0658858817f 0x194c261848b090e 0x30610f827312b2)) (q (w 0x239411f8ae3005d 0x1eb4378877b0e16 0x3043c787b30f6a 0x9cc4ac84c1052e) (w 0x1d7c574402f843e 0xaf434a86c50f6e 0x1e3c15f805d0986 0x1a8c17c84228183))) (q (q (w 0x3040d0807f000a 0x15402e80b30516 0xf2c34f86bb1666 0x1d0c26182bd057e) (w 0x1ecc37887ad0e16 0x219c10f82970f1e 0xbc184884f0982 0x26ba017c66b017e)) (q (w 0x247406340bf84e6 0x30614b86590f7e 0x1fc05981371369 0x1b9435f85650826) (w 0x1bc401886951142 0xa1c0f382890f66 0x195c10f87ad0e16 0x121c3c787ad120a))))) (q (q (q (q (w 0x30426284c3109e 0xbc33586b1052e 0x160c02080e7003a 0x158200ec8610fda) (w 0x13c21e402f8252 0x30614b8b348083 0x31e18083a70649 0x32e28881590a59)) (q (w 0xe2073c15d154d 0x744024129948e 0x161c0c188de827b 0x162c320418392a6) (w 0x190a0f3c2990343 0xd2624682f98536 0xdce24585890c7d 0xf9610f82951369))) (q (q (w 0x1d2a011c0230e79 0x77410443e78a1a 0x21420c4c18b0312 0x16b432b44e38c5e) (w 0x158625484388a23 0x2b022b2c50713ed 0x46c17545838c5e 0x177e18b89c08bb3)) (q (w 0xaf434ac5b30cad 0x1ac631688648d5f 0x1ddc583828111a9 0x195c13a86170f3e) (w 0x1e7448286b10b5a 0x1a82358c2750c2e 0x1ac443446b39176 0x27a2358c86710d6)))) (q (q (q (w 0x1b164e086c392c2 0x1892358c6b10fd9 0x1c8633686ef8896 0x220a394c4410c49) (w 0x1cf632a89e90b5e 0x28a23a6c90d084d 0x19b431247718282 0x1f6c4d088568ee7)) (q (w 0x132e35284ca8f37 0x1dc2352c05b1645 0x90443286f31176 0x504139805b0c5a) (w 0x113c22087d3109e 0x1bce10f88670ee6 0x21aa472c4950871 0x1ac6358813d0de6))) (q (q (w 0x1fb2342c6850d91 0x1b2c3dc46b18d62 0x1eb438884628d97 0x12042418ad68de7) (w 0x30606088688f73 0x9cc3e949098d62 0x11f442747978f2e 0x113c3cb8866921b)) (q (w 0x19b456547978ee6 0x4f43cb890892b3 0x6e40d546b18d62 0x230c11f47978242) (w 0x1fb2484c05b136e 0x125443b49738d62 0x231c21b49a18952 0x138e271885c918f))))))))) (q (q (q (q (q (q (q (q (w 0x61a4d7c60b118d 0x1b9c4dac1670412 0x1d2c46c850b0da2 0x25042eb89a1135e) (w 0x26863d286dd0f3e 0x2514488c2751221 0x2bbc4d049af8f3e 0x26bc02780510476)) (q (w 0xaec15f821f09c6 0xa4c14a8275057a 0x294a271c79f1282 0x2444027823b118e) (w 0x11ac233860b08e6 0x1d3c14185b9078e 0x119a11dc7c10caa 0x17041ba856d0746))) (q (q (w 0x19dc09b869915ce 0x2b443058417082a 0xf2c56b867d0f06 0x25044a284e30476) (w 0x175c10f879f0f3a 0xa4c14a82bd057e 0x1de43a782810506 0x9d430b87c10caa)) (q (w 0x16e42c1886a826f 0x2bbc2e0423b8caa 0x1e7c4a086550bae 0x195456c867d0f06) (w 0xa543cf89410f82 0x138e14982bd057e 0x21743e886630bb1 0x1f0411d84e28adb)))) (q (q (q (w 0x90402788c68477 0x119c30584730282 0x119e13a83c708d6 0x10540308b390ced) (w 0x2b5c3538ad1082e 0x251411d84670796 0x9d410f879f1282 0x1d3c1418293052a)) (q (w 0x4dc2b687c10caa 0x9d430b82b90522 0xbb42fb8502826f 0x24dc09b423b81b2) (w 0x85c302413784ea 0x1f8433785d8882f 0x4f409b8b0688cf 0x1d7209bc27512e6))) (q (q (w 0x21dc26383cb11b2 0x2514120804f11ca 0x15842338051043e 0x1e7c4a28241009e) (w 0x87c14881410c2e 0x9d458382750572 0x131c5858ad688cf 0x18bc316885110ae)) (q (w 0x1e7c3bb84e38ca6 0xa5414982810c2e 0x119c583885d04ea 0x25cc09e8275026e) (w 0x194411d893e826f 0x124039423b8cc6 0x140c08d825f08cf 0x8ec48982b50806))))) (q (q (q (q (w 0x209433184a90872 0x4f409b889510b6 0x4de15d82b912e6 0x26d211dc40f08c9) (w 0x1b44373850b0a0a 0x15420f86790e96 0x25044a286dd0482 0x185c3cf87a50f3a)) (q (w 0x107e13a821f0282 0xaf415d85d70526 0x140a149c275160e 0x9d458645618806) (w 0x103c0a089288b07 0x18bc3168875111a 0x17643ef805b04e6 0x248c05f45d98cc6))) (q (q (w 0x46c30287df0b52 0x13e428184bf05c2 0x244c25684030b3a 0x225433185d90522) (w 0x87c09e81370526 0x215a09bc2b912e6 0xc1c0278ad9087a 0x19540a085250482)) (q (w 0x24144a088eb057e 0x25144de821f0f3a 0xa4e13a8ad50f3e 0x138c12083070081) (w 0xa0414981410a4a 0x1ddc4a088eb043e 0x2b543cf8945137a 0x10613a8b0704ea)))) (q (q (q (w 0x15b42218b171591 0x194431685750082 0x1e7c4a086630572 0x85c525404195aa) (w 0x104149c4f105da 0x23ac20f86630572 0x21a415e82bb0bae 0x131c32a404190d6)) (q (w 0x1042c18868883f 0x1064b9813d026e 0x1dcc09bc441109d 0x15b6334862489c7) (w 0x19a449f811905d5 0x160c14986508b07 0xa4e2b682b90cd2 0x1aca09bc1370ad9))) (q (q (w 0x141c0a088e1081e 0x2fc3cd87d50f9e 0x27ec4ca45838832 0x2c6c4fb45d98c16) (w 0x15922ecc2730bb2 0x17643ea87db081e 0x18bc31685830dda 0x112c227829109b2)) (q (w 0x87c14981370ada 0x25cc09e804110d6 0x4de2e185388083 0x102149c63310e9) (w 0x143445740418182 0x144111823e8183 0x15b607a88a08acb 0x1db42ee45838792)))))) (q (q (q (q (q (w 0x161c0f481df12a6 0x6fc45945d98b5e 0x19042ec858301a2 0x24143da86570c7e) (w 0xd1428f87631176 0x161c2ed85dd07d2 0x160a1a2c5af0a0a 0x3442ec83e99166)) (q (w 0x190432b81c3062a 0x241446f851f0c7e 0x1e1c3c28767123a 0x16bc28285870f12) (w 0x2a4428f4345868a 0x1f043e187670f16 0x14142c383450caa 0x34453743458b5e))) (q (q (w 0x70c1cf81dd0bef 0x60c31f86410bba 0x1e2c46f851f12a6 0x1f0c3b389fd123a) (w 0x14142c387c10f7e 0xbd419941838b5e 0x136c1f742f58792 0x22ec3da863f0736)) (q (w 0x1ce439382f50a3e 0x161c2ed869b0cfa 0x195c2ec80f50a0a 0x60c32a83c9068a) (w 0x70c1f442f58b5e 0x19041a2c39f01a2 0x247446f851f0c7e 0xbd43c487870ece)))) (q (q (q (w 0x176432a85050b0e 0xbd62d781830cae 0x70c34789470d35 0x237c32085db01a2) (w 0xe7c4a0891d0f12 0x76c344876f13fa 0x3d42ec82f50a56 0x16bc0c186570caa)) (q (w 0x1d2a0c1c5870a0a 0xc3a17ac50b0442 0x4ec455430f853a 0x1766359851e87d3) (w 0x1dc2331c3930635 0x1e1a33cc5070d66 0x4940d446899282 0x1d2c37d41e383c6))) (q (q (w 0x1a9e3b3851e8d33 0x169a359c2ff0681 0x92a2d3c027004a 0x50c4f2472780de) (w 0x118c57a874e8ebb 0x11d408584e08edb 0xc6418888ac8f0b 0x13fc30f84fa8f37)) (q (w 0x22be30584269157 0x2384120860b0e99 0x19ca3a6c141062e 0x1d92463c5090a16) (w 0x46c17748e58282 0x504283876491d7 0x145c211491184ea 0x902491c90b0e96))))) (q (q (q (q (w 0x248c31f44218842 0x2a0c32b4923923a 0x261432049298582 0x5bc1668262926f) (w 0x16c426186549343 0x26d62078424935f 0x29fa484c2771211 0x24ac30b49e1857e)) (q (w 0x1e72495c15d04de 0x1c4c15049f193ee 0x141c44d49fb8cf6 0x28a617b837a9417) (w 0x262a529c48f0c7d 0x19ec3894a5d8cca 0x1ec12b42a38546 0xa740d0407b8586))) (q (q (w 0x2c601d80b08343 0x2c1453fc39f0c7d 0x3cc32c4a8b8b1a 0x11aa079c2c304ae) (w 0x16e434d4257878e 0x2ade0bd853c9523 0x1882560c5ad11a9 0x24cc26546218cd6)) (q (w 0x151c3134ac58cb2 0x14ae1e4852a9593 0x1092566c5430a71 0x190a568c40f08fa) (w 0x22bc33a4ad988fa 0xc2c45648af862e 0xef61de83f28617 0x1962574c1fb02f9)))) (q (q (q (w 0x17fa074c0e901d6 0x142429140eb87fa 0x16d432b4aef861a 0x55412e82b915eb) (w 0x1d3430688e0960f 0x17ec338474d8282 0x25f2585c2eb05ce 0x15c1224b0d88fa)) (q (w 0x132432c4057853e 0x2c462418642848b 0x1d3618b87690e99 0x1ca23b4c543129d) (w 0x15343144b158cda 0x1d3602d874c8c53 0x2c5e09d82210481 0x22b2591c2c714a9))) (q (q (w 0x2ca609f81398272 0x4e646f871b0271 0x2cc6202854106d1 0xfa618c831107d1) (w 0x15b2599c3ed0f75 0x87437b456d877e 0x36412546f784d6 0x2ce60a78248966f)) (q (w 0x47259dc4c1120d 0x18c41694b3f81ba 0x2d1e0a7824e9683 0x6ba59bc2b1166d) (w 0x13044c04b498396 0x2d3606b80b69697 0x20b24f8c9f10c29 0x1ca073c86301ce))))))) (q (q (q (q (q (q (w 0x16a44bf407381be 0x25fe15d88a504aa 0x2d3e30b88c51381 0x2d46202866f0a05) (w 0x2d4e33282190c11 0x14e24e8c58d13a1 0x10fc27c4b5582e2 0x103c44d4b57880a)) (q (w 0x3bc0628ab496b3 0x229a55ac46b08c6 0x2c7c26f80ef03da 0xc6418b823b0cb2) (w 0x25f438e89050ebe 0x1e7c3ce87a714c2 0x2da453c4c10c2a 0x11c431b80f701a6))) (q (q (w 0x2bc620a8af081a7 0x2d6e1db80e30055 0x7fc16980350ba9 0x2d7e28c874a96bb) (w 0x190c2c4829b0d1d 0x77c34a4b618c7e 0x2d8e00480748d2b 0x2d961308ae904bd)) (q (w 0x2d9e40a8ae11069 0x18025b4c5770acd 0x1acc1b74b6b8432 0x1bc21c46b386da) (w 0x294024808a96db 0x1a2428f4b6f814e 0x1a261f683170bb6 0x201a5b8c47d0c7d)))) (q (q (q (w 0x26aa5b9c57d1352 0x163431f4b758b0e 0x2de62be852096ef 0x231630a88c50a45) (w 0x2922086c10d09c1 0x26225bdc24d0092 0xf342ed4b7d8aee 0x161c5b843bf877e)) (q (w 0x16cc1608656879b 0x2dfe15c8a2a8583 0x2e0624783130845 0x2da5c1c4910c85) (w 0x12044594b85800e 0x4b40a74b878906 0xa4409a82489713 0x141c4e285211717))) (q (q (w 0xe742734b8d8afa 0x284c32b44e78746 0x29e653c8422971f 0x29625c8c1351311) (w 0x2e4e2df865703d2 0x92a5bec50716f9 0xcf25cac04f0522 0x47c2904b978016)) (q (w 0x121c5ba411f8a16 0x1bc5424b99862e 0x250453c4b9b888e 0x4bc0a74a799216) (w 0x2e7e14b8640973b 0x258a5d0c06f0499 0x22cc2b64ba38986 0x2dec0038b648adb))))) (q (q (q (q (w 0x11dc26f4ba59492 0xaec5534ba78982 0x1ade35b87489753 0x2d223a4c98d0071) (w 0x7dc592412f825e 0xbe0de802e83ef 0x277a0dec2f70cc5 0x141c5b446638a1a)) (q (w 0x277e13a88e4931b 0x26b24b9c22f12e5 0x60402049ad8a0a 0x12d401384b88083) (w 0x174401b85d2896b 0x17462c0875c8973 0x722e9c55d100d 0x604358401d845e))) (q (q (w 0x10611780408d63 0x18fa3aec22512fd 0x7f401c480794ee 0x2c9600a819c92ff) (w 0x235a5a4c015033d 0xeb41944b698206 0x2eae1a0836b06da 0x10225d6c16f04b9)) (q (w 0x12f25d7c3cf074a 0x11f44364bb1875e 0x147a53bca7710a6 0x13405b4bb38a0a) (w 0x2ede2c38836976b 0x1f925dcc0250979 0x5043f347998f32 0x1ffc11287fc9777)))) (q (q (q (w 0x2efe28387bc977b 0x1e025e0c17904b9 0x195423181ed078e 0x2f0e48287110cb2) (w 0x26ca5e2c53f0a71 0x1efc32d4a0f941e 0x2f2615d8bc78e96 0x66a5e5c1790a71)) (q (w 0x121c4d54bcd82da 0x203a5e7c57d0a0e 0x4f43ff4bd18306 0x2f56305889e97a7) (w 0x1942076c3cf01d9 0x85c2018a4b1226 0x13fa5ebc6010bfe 0x85c1784bd9820e))) (q (q (w 0x2f762a7860897b7 0x11a423180f10161 0x2f7e36f868e8163 0x2daa5f0c11b0a01) (w 0x153c5924be38cde 0x2f9e2da880c97cb 0x2ed25f4c6c51019 0x16bc4534bb581fe)) (q (w 0x229e5308475081e 0x18a25f5c0090111 0x1243c646298cd6 0xaa5f6c00704c2) (w 0xc92255c4a70956 0x2fbe21c843d087e 0x1c194802902a5 0x2da429c4bf18012)))))) (q (q (q (q (q (w 0x5a5b4c2610a76 0x15141b4836508a2 0x2fce24389b286cb 0x9425fac06b0495) (w 0x279a5fbc1d703aa 0x54a5fcc3db07be 0x141c5bc4bfb83a6 0x128424e802a96f3)) (q (w 0x2ff60e389fa8943 0x2ffe32b89330f01 0xa9e15482a70055 0x2d82154c5f909f9) (w 0x132434d88a1170e 0x24740f386591266 0x1e7448286af0f3e 0x1ee434d8b608bf3))) (q (q (w 0x107a3dcc2bf03ce 0x1abc2fc87b90b62 0x1e7c3ce891d120a 0x14e44a4853a883f) (w 0x1ee60a482488bf3 0x26ea4a4c57710c9 0x23e2340c5b50d02 0x1b40154b618a8a)) (q (w 0x103c23a89f880db 0xabc156802a970f 0x17ec2f881d89803 0x17ee2dd8a908be3) (w 0x292548c1f10435 0x12ac21c4c038036 0x73410d4c058886 0x14e40bc8748980f)))) (q (q (q (w 0x9e400888f29813 0x187449e809091e7 0x53a048c2790022 0x24f65248075004a) (w 0xd1e1a383bd0695 0xc121dec0e100e9 0xdfe1bf83e1075a 0xe2367c6cf0d25)) (q (w 0x6c2605c2cf059a 0x7cc3024c0d8426 0x30465b48a54981f 0x1392609c1730a86) (w 0x305608587a70ebe 0x98a60bc2cf04c9 0x8340ca4263810a 0x2e7c36582889833))) (q (q (w 0x267c1b446cb852e 0x2b3e0558ace9837 0x27da60ec14d04a1 0x5245e64c1f845a) (w 0xac6008bf4979b 0x308e1d283049843 0x217a612c31d06d2 0x30a62118c27881e)) (q (w 0x17162e285c70071 0x171e10c85430339 0x140a615c2cd05dd 0x1582616c3ad0766) (w 0x16dc29645618cde 0x23d452c45b782b6 0x2f863378be091eb 0x30be0138029056d))))) (q (q (q (q (w 0x17662bb85070bb1 0x702618c66f16ad 0x27044324c338736 0x1b144474c3590ce) (w 0x141c46246c59126 0x30e63d58524986f 0x223261dcb7d111d 0x24143d286150a22)) (q (w 0x147a61ec7631176 0x310632c8c3f92c2 0x1492621c88b0a0e 0x19643e08c458ece) (w 0x3126482873c988f 0x312e44286811115 0x1cf2626c18310c5 0x1eac61fc867187e))) (q (q (w 0x148a627c86b1482 0x1a044434c518ece 0x2b4c4464c53911a 0x29044af88c515a7) (w 0x2bd44b085d292bf 0x31564468887112a 0x315e4468bbf1129 0x260462a4c598c2a)) (q (w 0x20340a087f498b7 0x290462ec5230ba6 0x1962630c76718bf 0x29046284c638f82) (w 0x316a632cc6318a3 0x18cc3178471097e 0x319c5fc847098cf 0x2dc16982b9060e)))) (q (q (q (w 0x1c0058329004e 0x18dc01b8035133e 0x21ac3d58c4098cf 0x11c452084bf1883) (w 0x152c2a286330c5e 0x9c05b8c6718d3 0xc1c194899f064e 0xd400580070572)) (q (w 0x30041244c678c6e 0x215c286885498d7 0x14b6286852c98db 0xb7e27c82df09f5) (w 0x1eac5cf8b050fcd 0x27064e0888e98df 0x147a638c21f12dd 0x27044494c738f56))) (q (q (w 0x2504639cc731383 0x31de09a88c498eb 0x15640b58c550266 0x2eec6324c799482) (w 0x92c63dc13d0ffe 0x189416a843118fb 0xc1c2a6866b0c0a 0x6c463c8c4f0572)) (q (w 0x12fc26683df17f2 0x2dc23886330c5e 0x9c01483a7075a 0x1c15c8307064a) (w 0xdc1698c670016 0x2bd20d8c0350c6e 0x1e744198835120a 0x20e263cc615027a)))))))) (q (q (q (q (q (q (q (w 0x65263ccc79027a 0x20ea606c133181a 0x35405b4c7f827a 0x2fe41ec84709903) (w 0x52c0154bf993ce 0x31e2641cc6b00e2 0x222618c54f1862 0x984606814700da)) (q (w 0x15520a3c00702d6 0x60c41b4c0d9862 0x31fc09e88331863 0x30342a58b1518ff) (w 0x10e4641862f028e 0x31e42a58c7e981b 0x320c60684cd028e 0x18bc21c8c8117f2))) (q (q (w 0xae401b8035000e 0x18cc01a803705a6 0xd741b0834f0646 0x51e31b8c670362) (w 0xe44a681f90265 0x41c08084708363 0xc9a0d8c1b117f3 0x23a43b14c0d8016)) (q (w 0x4d415c8c6491d3 0x7fc0ba8c67897e 0x321e4628c54990b 0x321a644c66f0c09) (w 0x321401c4c879482 0x321e15c8c86990b 0x2dc23886331909 0x2fe401381b1000e)))) (q (q (q (w 0x2c1838329133e 0x2fe60a38c0d069e 0x219c606c5af10c5 0x15dc4494c858cae) (w 0x31ca645c7ab111e 0x3102639c7c10ece 0x18dc5fc4c419482 0x2cce2d68b3297f3)) (q (w 0x7fc005833d02e9 0xd3c0ba4c8d828e 0x1f020bac1ff191a 0x319c0d84c8d98a2) (w 0xc9401380b708e2 0xcc0058007060e 0x6c60ba8147147e 0x319e2388c810871))) (q (q (w 0xae418384bf18c9 0x51c51f8c6702ea 0xd740998135000e 0xcc0fd81f90362) (w 0x28fa0bac63317f2 0x41c08084710c66 0x6c40ba80388363 0xc9a0a3c637028e)) (q (w 0x26020bac34f05fe 0xeb43024bf9897e 0x7cc0ff8c0105b2 0xc1c63b824898cb) (w 0xae41838c551482 0x7ec0ff853d0c5e 0xcaa632cc6502ea 0x1e52633c35b075a))))) (q (q (q (q (w 0x1e56193832b0012 0x1e5463cc54f18f1 0x32245fc899f08e2 0xae41838c5518ca) (w 0x14f40f9803318ce 0x18bc0ba81fb03fe 0x323e0c1889098cb 0xd8464381350329)) (q (w 0xc1c63285530aaa 0x7ec0ff853d03e6 0x18122aac62f02ea 0x7fc0f98c670cd6) (w 0x1eac32045558aaa 0x223c4df889298cb 0x31366268866937f 0x14f42aa8c8790d6))) (q (q (w 0x7ec0ff81750c5e 0x22464080a68aab 0x31d43cf4c91809a 0x320263ac8690c2a) (w 0x19943024c818096 0x22545f9887e9927 0x247430a885b111a 0x19643e087bf1272)) (q (w 0x31e264ac4bf099a 0x325401c4c798a82 0x31ea64ac1070572 0x18140a782d50492) (w 0xae4335854d0a7e 0xa441248bd298f7 0x1d9c48e8c6f18ca 0x151c3e087bf029e)))) (q (q (q (w 0x31ec4358c410cb2 0xe401484cd07be 0x319c15c83070656 0x41c0a38c95097e) (w 0x31a42aa899f08e2 0xae41838471192a 0x31e2634c555133e 0xf842f584f90f1a)) (q (w 0x17ae15c854f0072 0x98402680d31921 0x32042f584b90a62 0x17ae237810105a6) (w 0x17ac2a585450971 0xd741b0803907c2 0x31a4080846f0f2a 0x319c0ba899f028e))) (q (q (w 0x315a080c62f0aaa 0x19643e089390c2e 0x574060417591d2 0x11be2a38ab68183) (w 0x4020a8c15103b1 0xeb420341018c6e 0x16d444444b986b6 0x15f44884555911e)) (q (w 0x20ec41c87e70ffe 0x21922f5c13d106a 0x244643188e98b6a 0x18543ce89050cae) (w 0x92c2f5854318aa 0x12e4302861f05b2 0x156255bc2b9060e 0x2dc29e80d7122e)))))) (q (q (q (q (q (w 0x13dc192800905fe 0x1104644866f075a 0x7ec0ff8037156e 0x320421c835d03e6) (w 0x22255bc1010066 0x11241308c57809a 0x31be17f833c98d3 0x1eac6328c450f65)) (q (w 0x92c1268291026a 0x31ee637853c988b 0x32561ae8c918aa6 0x93409a8c8d1909) (w 0xc9419e8c2f0a7a 0xbc406b80b70012 0x3254224861f14be 0x320421c835d060e))) (q (q (w 0x324219eca3f08e2 0xd7455b833d0882 0x28fc2388c810872 0xcc0ff81fb03e6) (w 0xcf608082b9006e 0x31ea0d8c0350361 0x13ac3024ab78a82 0xdc26a44e989d2)) (q (w 0xd3e1a78c6e89d7 0x20e43ff8bbb186d 0x32043c6813d106a 0x15042a180c708e2) (w 0x31e2637c1b1060e 0xc04063800d00d2 0x203263ccc8108e2 0x16d441a888f18e2)))) (q (q (q (w 0x2a432b824d10c6 0x4d4238870d120a 0x257c063879f0f3a 0x31e421c835d0c2a) (w 0xae41838c6f18aa 0x31a42384c6f8362 0x19ac0638ae90c4a 0x31bc2a5854d0a7e)) (q (w 0x24e462c4ae98362 0x316632c87c10ece 0x316a637c4bf0a7e 0x31be25f8c6f146e) (w 0x19ac30282d518f9 0xf4c62c854d0a7e 0x31bc21884d507be 0xae41838ae9097e))) (q (q (w 0x2ba608081b1028e 0x6c4637c4eb05a5 0x6c457482d3067a 0x31e61fe803895d3) (w 0xb6c01c85c91911 0x31ee3378c7909fe 0x195c2d48c790c09 0x315430a879d120a)) (q (w 0x2d5c63d85590432 0x19bc0d882b9060e 0x4045748b15059a 0x31e6266803896af) (w 0x2ba40d882cd16ae 0x31ee640843896af 0x316a63ec34f0a79 0x31f425f82b9060e))))) (q (q (q (q (w 0xdc0ff81fb067a 0x316e0d88b5705a6 0x316a5f3cbe71015 0x7cc19e84e90c4a) (w 0x19bc5ab82d303fe 0x11c2274c1b115d2 0x1e4409e4ae998f6 0xc04063800d0a92)) (q (w 0x316e3b38c3496af 0x14f42d486570f82 0x2464026800d05fe 0x2ba41ae855b02e6) (w 0xc1c4168b5708e2 0xf841d6840c96af 0x31a401c85330a62 0x1514063847115d2))) (q (q (w 0xb340d882b916ae 0x29046398c848a63 0x2d5e0248b648a67 0xae418385310a65) (w 0x28fc1e782de8a63 0x154a16fc1b115d2 0x31c2388c571232 0xb7c1ae84430ab6)) (q (w 0xb7e0d88531162a 0x4f41e7cbbb0ffd 0x149409a82490a63 0x151c32c87c10ece) (w 0xb646278c8b0572 0xae41838c590c4a 0x14c251fc2df097e 0x1d9c2928135049a)))) (q (q (q (w 0x14c664586590f82 0x31642988547189d 0xae41838a3f0862 0xb7c63c82df097e) (w 0x31bc16fc1b1059a 0xc8401545318362 0x1c40ca800d029a 0x2db421c801900d2)) (q (w 0x319411b8be8947f 0x1f043b381751872 0x1b1432c87bf123a 0x28fc2188c4497d3) (w 0x1b14621855b17d2 0x1b1618384bf1916 0xc7c00688dd17d1 0xc1c62186c506ba))) (q (q (w 0x14c458a84bf1916 0xb4c0fd81f3067a 0x51c15c84e905be 0x40631781010362) (w 0x4020a3c5b50cb5 0x27fc33141018c6e 0x20b44b988048363 0x204410f828885bf)) (q (w 0x3004127433d9072 0x207406087f089d3 0x30643e887910f6 0x39e40d80e70fd9) (w 0xe9c1268c8108e1 0x2d9c3f343a798d6 0x87c36545319066 0x222457087fa8d8b))))))) (q (q (q (q (q (q (w 0x762365c88f104e 0x323c44348dd85b2 0x18cc0804a3f912a 0x247431f89be8203) (w 0x29044d54b679282 0x21925f4cc8b1357 0x15044d58c398afa 0x18fc62d87b29357)) (q (w 0x11cc43589ab1916 0x2fa65f4886a9357 0x4041d989ab0655 0x185443449ab860e) (w 0x311645d87a51887 0x26aa62bc2171925 0x2dd444849ab8c5e 0x322c5b34c5b912a))) (q (q (w 0x29025b3cc5b1306 0xdc1694c698a7a 0xb6463b85f098df 0x2d9c2a0841718aa) (w 0x7ec0ff8c690572 0x1e4400645f183f2 0xb640ec8c7f0296 0x151431281f303f2)) (q (w 0xc942f8854b0aa2 0x128424f8473060e 0x12e41d984a5085a 0x4044d58495006e) (w 0x105c09a88dc8be3 0x237615c855312be 0x23745f4866b082d 0x12e42f8831f0a7a)))) (q (q (q (w 0x7fc0fd81f903e6 0x12542398307006e 0x12944d5849f0942 0x1ef20fcc1010766) (w 0x18544468895133a 0x195c3e087671272 0xb3c0bd44b98b52 0xf8401c85430a7a)) (q (w 0xae410b84b911ba 0x219c61e8c348be3 0x17c60d982b90be2 0x223a3dec78d0bd5) (w 0x24141488af50c86 0x1e7c3ce81d9123a 0x257c4318615026a 0x17f43de854318aa))) (q (q (w 0x2c0d985f1081a 0x11cc15c80c7064a 0x12540fc84a10866 0x12944d58307093e) (w 0x92a0ecc1010766 0x17c62f5840d9802 0x127c24a84330a9e 0x26ac0ec81010766)) (q (w 0x1524206813c91bb 0x76446e8533105a 0x10cc24a82b9060e 0x4041d989ab093e) (w 0x20d45b9883a83b3 0xb640a84533827a 0x151c312878d05ba 0x2c51b8be90366))))) (q (q (q (q (w 0x10cc2398307064a 0x26ac216849f0942 0x7640fc81010766 0x1514206853282a3) (w 0xc1c0ec81510aa2 0x10cc24a83b308e6 0x54608089ab093e 0x5420d9c1ff181d)) (q (w 0x406319810108da 0x93a0a8c03518dd 0x200a071c0e101c6 0x30d20ecc82b12e6) (w 0x153c19241f99282 0x211c58787da91bb 0x141c62d495f8fea 0x311461a499d911a))) (q (q (w 0x2dce2a583249357 0x222a080c6370201 0x219a607c8850b6a 0x195c3e1878b0bc2) (w 0x16bc2d688828bc3 0x17862f08c0f981e 0x264a62dc007029d 0x5044094c69892a)) (q (w 0x31ce5da825e98df 0x20e441282bb18a9 0x31de528883498ab 0xc94238802718e5) (w 0x3dc5744c73818e 0x219263cc47109f6 0x23043658c7b8ba6 0x18543cf87a51282)))) (q (q (q (w 0x11c45da825f18aa 0x267c01385410a9e 0x31f61838329064e 0x320c642c0690019) (w 0x153c19184390bd6 0x323663e8c7306ba 0x2a7e4108a9f0f61 0x1d74647cbbf1069)) (q (w 0x1d744134c91953e 0x241437c8c911076 0x2a843cf879d1282 0x2db43aec8690c2a) (w 0x2ba401a834f0bd6 0xd3e2ac80c7060e 0x24cc14d8a831169 0x294445280f315ba))) (q (q (w 0x323c541c2250576 0x34c04f4c91953e 0x10c42f584590f22 0xd3e063801b069e) (w 0xa4454f8b8d18ed 0x16d44524c778eaa 0x20ec444888f104e 0x25044828c7b192b)) (q (w 0x315430a879f0f3a 0x9c5da834f0a86 0xc1c063832508e2 0x39a1a7cc8d18fa) (w 0x14c43658a9f0576 0x1e744a088c10df2 0x2a8430a879f0f4a 0x153c62a85eb16da)))))) (q (q (q (q (q (w 0x32341a7835d0a82 0x13e21a7c30718fa 0x324263ec35d06b6 0x247438689050df2) (w 0x1854550879f0f3a 0x32345df888c991b 0x1f7c1368a82977f 0x185441c87f9104a)) (q (w 0x1be438587a50f6a 0x2efc3b188bb120a 0xaec41a4a8390d6 0x241464a85d3153e) (w 0x12e43cf879d1282 0x86462a8c890c2a 0x31e42218a830a86 0x11c41c783ad0152))) (q (q (w 0x31c192832718e6 0xc1c1a7866f18fa 0x52c274434f8202 0x17c20a5c5eb0f7a) (w 0x264c2198c6911ba 0x321a7c34f0766 0x2db403487a9149e 0x12e623684390bd6)) (q (w 0x93412e812d0f19 0xc9c25c84310bd6 0x2a7c15d8c8e8973 0x20ec15d882689d3) (w 0x20e415d88248be3 0x13a445d87a50c2a 0x156425c8c590be2 0x155225cc307097e)))) (q (q (q (w 0x2504482865518f6 0x21a430a879f0f3a 0x13a432c47bd897e 0x1e744a08905192a) (w 0x315430a88dd8f3e 0x12e42a187bc949f 0x31ec43544b9860e 0x314c30a879f1282)) (q (w 0x12fc183825d02aa 0x237455086168f7b 0x1ef452748dd98aa 0x40418384b90a82) (w 0x2ada25cc34f097e 0x5e601c85cb02f2 0x15643decbad0071 0x5e626684cf02f2))) (q (q (w 0x17c43cf894109d1 0x2ab20bac1750c2e 0x2a0e0ba8aa116da 0x134c4b0c9610f61) (w 0x223444a88250afa 0x110c5504aad9072 0x5d655681751506 0x2a0e2e582111911)) (q (w 0x293a55bc4bf02e9 0xc9c0bc8ab70a86 0x31a425f8101060e 0xe20bcc34f0972) (w 0x25fc12e4ab78422 0x13343378ab70c0a 0x46c5b74bbf899e 0x15042a78bbf11ba))))) (q (q (q (q (w 0x5e41ae836106b6 0xd3c25f84b9099e 0x20620bcc101060e 0x18bc0bc434f8576) (w 0xd8646d8bbc82f3 0xa2a127cc81049d 0x9d447e44b9852e 0x1f9c1e787ff1066)) (q (w 0x2d4246dc13d1072 0x18cc0bc48fd822a 0x20b4454896682f3 0x20b25dec8691153) (w 0x2e7c4044bbf827a 0x315618389aa98a7 0x30f262cc1c30381 0x224441287b10576))) (q (q (w 0x92261ec839111a 0x5e462a4c69829a 0x9ac13b87ca82f3 0x5e6319817898ab) (w 0x2092639c0490019 0x33c4be4c79844a 0x1b3c0a24c7b930e 0xc2618488608d9f)) (q (w 0x31f61ae835b09f5 0x1a720c8c19105cd 0x7940d540d781ae 0xada0d5c28b0512) (w 0x3dc27f469d839e 0x32364f4883681ef 0x3de26780f708e1 0x3fe08280ff08e1)))) (q (q (q (w 0x20aa07bc66f01ed 0x323e41d8831090e 0x324641a89731019 0x32364b38c8d1069) (w 0x202a2bcc5790bb9 0x195264bc833173e 0x310c3ce89051222 0x32662fe82ee9223)) (q (w 0x1b2e36589ff1929 0x21f264ac0850071 0x21aa64dc893090e 0x1e1c2ee43098612) (w 0x327e2278772993b 0xc9c650c35d0ee5 0x31243d64ca382f2 0x18cc4358c4b18ca))) (w 0xe9c12484bf0522 0x97407f81551712 0x1d3c99f04be 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,218257487577106),(14,123156577083445),(16,463924643997802569),(17,185272809914396),(23,1342132618984276011),(24,222656339492894),(32,1116927346164015145),(43,93091900048575592447320089),(54,959378882359926933),(57,851279295821291666),(60,12281241623),(61,11437233557518980210713),(63,216059739791394),(71,1711436585461309493),(72,4464440851152175808532),(73,92367097372725),(88,7018411948854286449054533474811925),(95,93090424327064095132295193),(96,886437612311621332146138185824),(99,13624737989),(101,1612349146650714147),(105,8191345281055142977682),(107,140750240325787),(113,121508182917277),(115,93700237360177264957308984),(116,25635856415),(117,77380144857966264442429647),(118,123159329726664),(121,14094708618988599263263),(123,72846082657526905579323551),(126,9445737372922416595103),(127,990912328102043799),(128,1062977619862528191),(134,12986944728738600050713),(143,195720317820963),(148,113261980008601),(149,128451984121095870547787811),(151,102266259726501),(155,1085496718383702182),(156,881445952768691939758376714258),(158,123157383282747),(163,1720433888440598590),(165,5111781309110132003088476065300628),(168,113812272791734),(175,31132717844420014532444178),(176,986402131136774339),(186,343045836670816290334090152187054856585284),(188,74962108728768922662748346),(193,8389533799),(196,752757008528485587979675664392),(200,8597038525643287224480),(208,1711436585461260333),(213,6369414459848786694579663816376346),(216,210563658211398),(217,9445818463005819003055),(219,1342104578082299938),(222,1459212463790161989),(224,29017651170518961221894172),(236,8855392020768249675860),(237,495455339551440964),(240,10920972421984172711972),(241,1342104577746755623),(243,1711436585461309485),(245,13135613054937746448420),(251,102266125508775),(252,229264282435652),(284,107598013890386547947511829),(285,12765570287955625025562),(290,210012828319775),(295,6936813540762291781787),(299,104576178997238185388007450),(305,855784545655709849),(329,136355213410394),(337,4575134837390646280220),(339,13691756731),(340,596757527166580597898155270304),(352,210014304657455),(367,131953879056552),(378,229253677752355),(380,1711436584052023325),(388,138553499222109),(389,210472778962622732014591377426),(391,208915598319661),(408,7139648369266160666162172761702424),(414,777501304935034428973220593690),(418,235236717609276733838900707365),(419,831994842449487004186045874184),(420,1711436584387567645),(423,954863182198333499),(432,102266796671027),(434,75264155603631956639121576),(441,1711436585461620813),(447,8781650092016235233475),(467,23021327190481880416005141297263709513996016386216),(478,995412076083191954),(479,1657386792527847503),(480,208915598368813),(485,215509514051643),(486,1711436585461571669),(487,837768498012176421),(488,1008921229187940551),(498,11363577187812560371741),(499,1878059875398467634),(500,3136257270044453732370),(501,8560293671679284551816),(518,13691691156),(520,1080992568462663776),(523,9445818464107209818285),(527,1697925786579460155),(528,762599174861357561160967536676),(563,810733705035440277),(567,616566079247609626062098907298),(578,1531277205324841037),(585,9445854485206102966296),(592,121510733455532),(593,139103053766828),(594,128106796474565),(597,123709890928812),(601,139103053717676),(602,1135030266232520916),(604,94905288791508336031121434),(613,3542202753600092225566),(616,15034212570),(617,210013029621815),(622,120410751189076),(625,16711950420),(627,1585326998728319008),(628,107603031859698087257210943),(629,123160269021342),(648,210014305083454),(661,13208364209366475989071),(662,1612349146919657510),(663,196819494158374),(664,108207494967665988298145850),(665,5111746645580106111758057551396932),(682,1135035764393869423),(688,8892344074404938490016),(690,11363464596172608577555),(694,28714976930695593230434332),(695,7343049350197241128486661276581930),(700,13577366650333441122352),(701,13577312605488443662409),(705,1765463285496799278),(712,37480832969676653955743772),(717,139104127639708),(720,138554573168874),(721,4612194985665668710460),(723,138554371817629),(731,13208350698567593484329),(738,132507192090782),(739,1085494515132055688),(744,195720250826797),(745,1603407919570575428),(748,508965587268436018),(751,1603343596932210761),(752,8855491124142595883056),(757,76171477274747668534821032),(760,1135009372893577279),(763,28110329485885850555613224),(764,1044962120566325414),(765,213862461562910),(776,237501088940082),(784,136905372664009),(788,136905372663977),(817,196819762864198),(825,213859441066002),(826,1603340847549161545),(827,216058464321554),(828,4169446090902021226537),(829,220457182003228),(830,224855362748446),(831,544986138151632969),(832,58830785069094),(833,1661881595122647120),(834,187473309876274),(835,14500852278518685851676),(836,34156213174252132622835785),(839,213310356422684),(840,940872212884411088938564173854),(841,217708402933788),(842,210014304608303),(843,222656205258780),(844,170980635459634),(845,213860246470686),(846,9298010295745849467036),(847,217708537167902),(848,233103042428978),(849,231453774987314),(850,12544168821175697711129),(851,231454446207044),(852,3252501),(854,3252503),(855,210014304690223),(856,1080962870575276073),(857,70126184012814281074090120),(858,25390246315180194898550802),(859,2793753),(860,1531274456545533971),(861,3219739),(864,37782510954696409239478325),(865,196270409736286),(866,4612172441275964235802),(867,3318049),(868,235302065684530),(869,76170960747878315168432252),(870,3219749),(871,22971509232241996432949276),(873,3252519),(875,242661032745497172557686931464),(877,7748821409414879239963415163658268),(878,3481897),(879,3186987),(880,3219755),(887,140754200305865),(888,3449141),(889,14056842373115293614154),(890,136903762026520),(891,544968543952085028),(892,3383607),(894,3449143),(896,3547447),(901,3383611),(902,3416379),(904,3383643),(907,2877975834164675854366),(909,1603340847884378153),(910,3416411),(911,2711877),(912,16711950537),(913,3252549),(914,3252551),(915,117110606307481),(916,140754200305877),(917,3481929),(918,3514697),(919,3187019),(920,3219787),(922,3318091),(926,1720503715951943774),(928,8121073758),(929,3449173),(930,2924885),(931,1932090974889607188),(932,8781695141206379839646),(933,229254751731762),(934,25692699261632521009700889),(936,119855156830301),(937,136904701452441),(938,1085471976418779296),(939,2892123),(942,41875712484232316768124197591286218820),(943,3514721),(944,1697910392007295008),(946,544994935116857380),(947,3449189),(948,1085498367583641769),(950,28413151371727649001521225),(952,1603343596931948585),(953,16711950552),(954,3383659),(955,3416427),(957,3481963),(958,7220812672721433811213421260292124),(959,136904701550793),(960,33854018603831621241389086),(962,12987232960764153913429),(965,3481969),(966,99517077930132),(967,1711436584052023349),(968,117110136438931),(969,11363757331797856657449),(970,7822320315492702863515),(971,1342130966160039973),(972,762626076966171254961583095862),(973,3136257265096450080786),(976,68727597834332),(977,65289853509024612403929224),(980,122605748281490),(981,131957099831405),(983,563016481123041336),(984,195720318378052),(988,103366241099939),(989,4169459615996366512183),(990,927845989125267614),(1027,14020507397294648033377),(1099,972894630655205529),(1100,99517145047188),(1101,544989436484976690),(1102,196271215050812),(1103,4612194975768520573001),(1104,215509513912350),(1105,2877989338365145890834),(1106,210014103363639),(1107,544992186270965845),(1108,8855491099960185659486),(1109,75264229467180991491211424),(1110,2804202360970796040210),(1111,13135613063733839470612),(1112,167680623869980),(1113,216059135492124),(1114,2878034374362090684444),(1115,74961665934843113161040021),(1116,93695551328666912121307177),(1117,3481957),(1118,3984978655114875707442),(1119,1531305793096949842),(1120,3481959),(1121,3088693),(1122,66527030706212),(1123,26106159122),(1124,13245014469045129609224),(1125,1630363545428901930),(1126,131405465510046),(1127,3121515),(1128,1630371791967707210),(1129,132507192058014),(1130,1630365194897940522),(1131,131404995747998),(1132,26374594578),(1133,74961887327289498418872388),(1134,41875712484232014093929414068798210116),(1135,195720318345252),(1136,1603335349118509092),(1137,3383655),(1138,4464598508477295796265),(1139,1121528813870391512),(1140,15704383591),(1141,1153045212417097881),(1142,544997684231520312),(1143,16712081640),(1144,195718640336932),(1145,4464440851153048338457),(1146,544996034964029478),(1147,113944690002938164670849074),(1148,16980582632),(1149,195719982514212),(1150,8892344074404938457247),(1151,1711436584387829820),(1152,3088753),(1153,3088743),(1154,3383679),(1155,544987235918217271),(1156,4464494904794943995929),(1157,3416405),(1158,116556621914203),(1159,16980582616),(1160,136355147202654),(1161,16980213949),(1162,27918278712),(1163,1153054008375845024),(1164,127005875314838),(1165,210013231210558),(1166,3416445),(1167,3121529),(1168,563016480049299512),(1169,15385147558010427162674),(1170,140754200354985),(1171,990910679573176515),(1172,14094708618988599263279),(1173,4464607518428148195369),(1174,1724940787072729136),(1175,1153054008510062752),(1176,1153060605579927712),(1177,25636233278),(1178,136903694819497),(1179,68727597793340),(1180,3449209),(1181,990910679573176521),(1182,64079746917623837158973586),(1183,139104396091548),(1184,3416421),(1185,66527836225592),(1186,3416373),(1187,25636249679),(1188,15704399981),(1189,1720433887635169342),(1190,113262516822174),(1191,1071984270166646953),(1192,12550856854),(1193,196820165517350),(1194,196820165517382),(1195,3121493),(1196,136904298897561),(1197,77380587593332631719747760),(1198,29621818896386251586568212),(1199,812159395311111233931762597956),(1200,210563725353028),(1201,210013633888335),(1202,11363446581224343371796),(1203,14094393464879741386811),(1204,230905831366748),(1205,846776247627620519),(1206,2892117),(1207,94905288805022433649508378),(1208,12550840484),(1209,131952670105653),(1210,2941285),(1211,136355146301539),(1212,3137917),(1213,210564866211932),(1214,544986138151632964),(1215,131405465313438),(1216,8120942654),(1217,3407993),(1218,3121273),(1219,544982289659494420),(1220,66527702040612),(1221,1153054008510218409),(1222,1630365194897940554),(1223,16980025492),(1224,1013428673683046536),(1225,121510263562434),(1226,136903761068104),(1227,1067481769648562348),(1228,8560329682332281020552),(1229,4612181464967960551479),(1230,76171477301774759427276868),(1231,14228742341),(1232,100617059377302),(1233,32342123319906909152313362),(1234,856686849419560108617013616683),(1235,3984960641266122113097),(1236,196271215050844),(1237,136355549888580),(1238,4612172463818167459913),(1239,210014305001551),(1240,1697907642758479892),(1241,208915598762076),(1242,1531274456948449300),(1243,206716306628633),(1244,13134523179978826620969),(1245,196819762864166),(1246,11363460092572981239833),(1247,107603696185707707914534980),(1248,13135216819544397938756),(1249,1711467375209980012),(1250,208915598762044),(1251,139104932995304),(1252,195720251088973),(1253,9335137998564702781628),(1254,1711436585126076501),(1255,1711436585058926652),(1256,1603350193397932105),(1257,13577312604388260913200),(1258,13577312605488510935113),(1259,25637150830),(1260,196271215042620),(1261,231454446207012),(1262,563012082405703716),(1263,544994935116832809),(1264,210013230948383),(1265,3984938119419493163028),(1266,195720318378020),(1267,1071983718196240547),(1268,210014305083486),(1269,11364045560524539576356),(1270,8892393620597372223599),(1271,1531277205727518793),(1272,66527030820914),(1273,11363464596172608708628),(1274,208919893876828),(1275,227055728476210),(1276,4464526443738177142804),(1277,2804179850670448672796),(1278,3449191),(1279,3137895),(1280,12987016787982040137801),(1281,13208364209366475661353),(1282,93090424309049696622772249),(1283,3121505),(1284,66528037625950),(1285,544994384287301682),(1286,563016481123303480),(1287,563010433742258268),(1288,563010433809367132),(1289,210564866080828),(1290,7969952806079697199240),(1291,208919893876844),(1292,563016481458847800),(1293,9445818464105330507885),(1294,1711436585461702748),(1295,66527634972766),(1296,1720478423561011294),(1297,9445818463005818880111),(1298,2877899259225504448536),(1299,140754200436967),(1300,12175256455500821782597),(1301,25637543998),(1302,508963389050503230),(1303,16040009822),(1304,1657393389933281360),(1305,117110606307475),(1306,1891580569482674205),(1307,16712081624),(1308,195724143591527),(1309,11363464597822077575204),(1310,1085498367583789254),(1311,1135043461647220856),(1312,15705358435),(1313,1531274456948449353),(1314,140754200436905),(1315,12282224793),(1316,954862637811957906),(1317,139103322218668),(1318,131957302050973),(1319,623996741834759922235151728708),(1320,1414163272303042586),(1321,1711436585125978189),(1322,127006345191593),(1323,107606351922296704683540516),(1324,196819964190758),(1325,8892402627797768020144),(1326,1139543209628106921),(1327,123156108107928),(1328,66527836250203),(1329,210013902397534),(1330,210564866211900),(1331,1711436585126076507),(1332,7416352313939464470676),(1333,1053958868621434964),(1334,25390246441303527272054812),(1335,2804125800877313556508),(1336,1711436585126076493),(1337,9445818464106941358256),(1338,633898146602654643770208157857),(1339,1008926177526521949),(1340,1878060424416108612),(1341,11363613216609780801565),(1342,93091900048575593386844185),(1343,1711436585125912645),(1344,210013230915615),(1345,8892393620048757522607),(1346,7969898756287098986644),(1347,1711436584051974173),(1348,1711436584387518493),(1349,14021128846211247677481),(1350,132507057873052),(1351,77380144799411771899748512),(1352,1080961228892078247),(1353,1153045212282880157),(1354,633900261816965561004265701576),(1355,65289632134584929007206536),(1356,7969898756287098986646),(1357,1008928922883293336),(1358,89464975092337560468619289),(1359,13135135722857952739382),(1360,819747501359702073),(1361,14295670941),(1362,72846562344929316084162736),(1363,11437260581316170539046),(1364,15034171487),(1365,104575551794423932041486355),(1366,623996741834561761648363421764),(1367,1396148323836420118),(1368,152287461081116),(1369,98967321780281),(1370,57491017589530227767376192838092308498),(1371,132504977023134),(1372,1603350193733214249),(1373,1884259),(1374,126458065084500),(1375,1531274456545771597),(1376,199019188805674),(1377,1878054926186668085),(1378,14093744867360509378590),(1379,3615985221895981555762),(1380,136904701575337),(1381,140754200207513),(1382,1085498367583527078),(1383,27505866598602031528951835),(1384,1531292598890307604),(1385,1117021365884354671),(1386,206716306628649),(1387,2878034383708946268188),(1388,1711436583985127484),(1389,27918188638),(1390,114859537981652103437107245),(1391,181974275031068),(1392,1612347497383387177),(1393,11363460092572981370921),(1394,544994385696899128),(1395,31132717844412317951049746),(1396,549711876443434445575661502622),(1397,1878054926790713394),(1398,1878059874593038386),(1399,195717969240100),(1400,218259165700130),(1401,213860716535842),(1402,210013902397502),(1403,1720437186975195191),(1404,881506398395621404264207106084),(1405,11363739317399145783337),(1406,1720437187243630647),(1407,1085496718383702214),(1408,1531273906789957709),(1409,15033401439),(1410,1603340845535633449),(1411,1720475670150963239),(1412,104575662488404121520398365),(1413,76171477270244069175951520),(1414,4612231004015783723076),(1415,12101424440460393652249),(1416,1711436583984922653),(1417,11363865416539444756521),(1418,16711950549),(1419,1387139475112747028),(1420,196823789428839),(1421,1917027),(1422,1603340846676647972),(1423,1720568578212331599),(1424,4464364296557258154004),(1425,127006143865001),(1426,8560194570494699421849),(1427,1053965465556934752),(1428,2804202359321729925138),(1429,181974409265182),(1430,128654940856372),(1431,9445818463007429755053),(1432,72846304040963891955007624),(1433,34156139382771686790619191),(1434,544968544220520489),(1435,139100368937117),(1436,846776247292068002),(1437,4464548965033305374775),(1438,63477776516424547395729029021087006744),(1439,1008927823371681944),(1440,1139515721300426910),(1441,1071983718196240559),(1442,98966449619093),(1443,6936791017816621072532),(1444,8560194570494699405465),(1445,66526963785790),(1446,851282594758877330),(1447,544997684500004920),(1448,8892344074404938457248),(1449,9335137998565172445353),(1450,1071984270166581417),(1451,8486326525008052134035),(1452,4464553468634677575730),(1453,130306960498860),(1454,8855513644347206090934),(1455,1878060973500547109),(1456,139104932913353),(1457,954870333856481429),(1458,1035928530884771990),(1459,76171477301774757950881860),(1460,1044962119962255526),(1461,9445818464107210014889),(1462,990910679572979865),(1463,7969813182946242404488),(1464,1711436585126027349),(1465,9187564044324349452482),(1466,563012082405703748),(1467,208915598639181),(1468,195721459228708),(1469,954862637811957911),(1470,66528037658660),(1471,25637544127),(1472,12544348966810664149065),(1473,1711436583582269469),(1474,837759151493054619),(1475,4464548965035050205204),(1476,94569275646117),(1477,12147204133),(1478,1711563583618261099),(1479,563010432735363132),(1480,90717830348898),(1481,210030746722351),(1482,12147204117),(1483,113263121064099),(1484,4612194979067860787273),(1485,7859218298442515480729),(1486,94569476980901),(1487,1711436585125765173),(1488,117110136406169),(1489,210013633912911),(1490,69521056871586679282237592),(1491,1585335794821455952),(1492,1396148323836420134),(1493,574473699432992604957456220296),(1494,104465886994601),(1495,131956429430987),(1496,9298167940976408666268),(1497,195720318345284),(1498,102265051635863),(1499,1080966173539803194),(1500,9298167940976408625325),(1501,837761893560393765),(1502,9150666053125850710110),(1503,123157786034344),(1504,127006345191599),(1505,8376912496917237589239450678476830),(1506,1121528814340202662),(1507,4058725100662133604402),(1508,33249076024624198285975602),(1509,1071984270166646959),(1510,8560329681232299581576),(1511,563008783803654212),(1512,1080962875004870708),(1513,1008908583193346100),(1514,4612194979617281056841),(1515,77380587593335932133900513),(1516,77379554481075716529324191),(1517,1153054008375877792),(1518,77380144848943669944123561),(1519,164382088986652),(1520,8892344075504450142361),(1521,8892402629997261234345),(1522,8892235963821471350937),(1523,1053968768722395188),(1524,9298240005718479175748),(1525,107212988154007),(1526,824258248886763667),(1527,8302025742198999892116),(1528,954871434978828435),(1529,1711436585058967637),(1530,103366241001625),(1531,130304276013204),(1532,14966267966),(1533,103915929772194),(1534,4021732515179359797276),(1535,115456548321307236879417374),(1536,13691756725),(1537,7969894252137715802262),(1538,1013427025690697876),(1539,1080961229026295973),(1540,8781695141206379913374),(1541,13825990839),(1542,15435964527),(1543,131957100691567),(1544,1044962119425269926),(1545,132506654793897),(1546,1697945576715042896),(1547,100616455315606),(1548,788222854663798920),(1549,70125519893996081396629640),(1550,846776247359185044),(1551,1860040527677186067),(1552,112162334146713),(1553,941365035351441603),(1554,8560212598639050645640),(1555,14630428755),(1556,1531343726248108100),(1557,1153022121733382304),(1558,9445746394416463519904),(1559,1135019818724311220),(1560,1080966173539754042),(1561,29017651170518961557438492),(1562,195729177788484),(1563,66527634685988),(1564,15704498285),(1565,9298212923640260730916),(1566,614090803668639490190821130308),(1567,72544183288991541053079620),(1568,76171182126845781541945406),(1569,3080440),(1570,2924792),(1571,486440441366429732),(1574,16108011645),(1575,9298240005718479192132),(1576,1896144101419024420),(1577,114856217815451453128179771),(1578,819738703185780789),(1579,9335137999664952508589),(1580,237712598388891330330897981468),(1581,94569275629715),(1582,881484038617951225741583335492),(1583,107603032057855374236033092),(1584,127248076626593098325008452),(1585,28186492990),(1586,1711499815500619836),(1587,128107333427397),(1588,103366241132713),(1589,13691691172),(1590,1053968770869780564),(1591,1135006070465699877),(1592,11585118262331840045082),(1593,106663500767381),(1594,9298276037814301507652),(1595,284382280472076151610431566042884940782187931125710874),(1596,1116992771199557683),(1597,544982289659494429),(1598,70428231027305395770663072),(1599,76171182108828090672513192),(1600,102265185853589),(1601,959378882963988629),(1602,959373385405841557),(1603,16913400038),(1604,8892402629996791333040),(1605,138554573144173),(1606,14094393464880010543198),(1607,9298167936026860560442),(1608,8855491099960051826794),(1609,9335137999664952508592),(1610,927842140230459543),(1611,114856439203432173117735014),(1612,9445818461356618662048),(1613,9298240000213002199125),(1614,1873559574775955504),(1615,16711950489),(1616,1121524415421030597),(1617,584378126773713279950960214202)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438535,get4 s2438535 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438535 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x241454f88a50a61 0x1ecc3d6876713fa 0x3042618ad69893 0x241447189670cae) (w 0x34414c851f0ec6 0x3124632863f191e 0x322c52086cb181e 0xe3c01483a70c66)) (q (w 0x264c0808ca3060e 0x15142a8854b0652 0x31fa060c179064e 0x15442a280c11946) (w 0x3060bc83270a96 0x1ec21d3c179162a 0x258464849678ece 0x297c2384961991a))) (q (q (w 0x27144324a5f9536 0x21ac62887b31537 0x93414881350c66 0x19ac31284310496) (w 0x297c1754c49860e 0x30bc51b861f0892 0x31c01383b31892 0x404643854b16e6)) (q (w 0x297e1d381790182 0x20d2624c0ff0111 0x13a432b8a510b5a 0x1d9c482870b153e) (w 0xa4432087b30f5a 0x2a4019821b05ce 0x219c2388ae901a6 0x2e2c292470b897e)))) (q (q (q (w 0x1efc3b3891d18ca 0x312e3858c8d0f82 0x209c4478b331101 0x2cce41d884d1126) (w 0x2db4624825f1896 0x10e43198c8b00d2 0x149409a89c29897 0x1f043df8767123a)) (q (w 0xbbc019821a9387 0x314623880d3016e 0x311c64689c30be1 0x18cc6458c51097e) (w 0x1e4409a8b8904ba 0x312c218861f049a 0xa429f8547060e 0x31c19280270766))) (q (q (w 0x5dc63947918a8a 0x25824e1c25f04ba 0x322c5a28471097e 0x2584385883a968b) (w 0x2d140328c8b027a 0x19621c86331386 0xbac10d80330239 0x19430f844905d2)) (q (w 0xa41d98791185e 0x151c0638325004e 0xe9c52f85450a7e 0x5e408083070182) (w 0x2e4c45a40658c5e 0x5e662285228183 0x31d21d3c9d90ba5 0x2474632470b9636))))) (q (q (q (q (w 0x270e24388568f23 0x1924ecc44f1491 0x326c42c40658c6e 0x2a563378a9494bf) (w 0x24b25a2cc6f0ff5 0x2d12496c9e90b5a 0x311e61b87b10afa 0x312e44683a71129)) (q (w 0x3222628cc0f0ca9 0x16d43fa4a2f945e 0x31944df4c6f8fe6 0x1f043df8767123a) (w 0x26fe5208c0f0caa 0x31d61e983df0c09 0x80263fc1410ff1 0x5043f5420182de))) (q (q (w 0x16b43444c9b9006 0x5d2344c5770a0e 0x133401c85cb1686 0x2eb45274175897e) (w 0x150c0ba45cb8ab2 0x12fc17f83070b96 0x133426780390c66 0x1ef45178aac82eb)) (q (w 0x5d46338a830ab2 0x12fc08083070422 0x133c01c86370c66 0x23720bac065099a) (w 0x46c4bf808904ca 0x19bc1088b510c0a 0x153c26784cd097e 0x5d41ae835b0a82)))) (q (q (q (w 0xc1c26684cf0072 0x18dc31980090202 0x1ea412f417580ca 0x18cc25f891086b7) (w 0x21945c6886a8b97 0x310c3cf8941123a 0x18cc2e585430bd6 0x31aa0bac1750c6e)) (q (w 0xc745208179026a 0x172e2a0854f11b6 0xc1c31981750e15 0x17f427f41758c5e) (w 0x2d34385c66f05da 0x1ef6238863701a6 0xac10a866f05dd 0x2d62ac8471016a))) (q (q (w 0x2d2154c2a909f5 0x257a05ac0f7075a 0x1e944a0872b188e 0x1b1246dc6150f3e) (w 0x1fe4408857d0082 0x236c41c8895111a 0xeb46338c010886 0xc1c07b870b07c6)) (q (w 0x150c15484710152 0x18dc08087bd016a 0xc04069862f0c66 0xd740ba80650012) (w 0xc040ba80d30552 0x93a05ac0650012 0x2d343aa40f7969a 0x20d44b7880c849f)))))) (q (q (q (q (q (w 0x13a463b8af506c2 0x250448e870d120a 0x18543cf879d10c6 0x3fc12f886910d6) (w 0x2a40698559049e 0x93e183862f08e2 0x940a780f70bd5 0x22dc05240f7816e)) (q (w 0x17ac12f875d0f1a 0x150c00d80f701fe 0x34c17f8307049e 0x18cc31b84710012) (w 0x172c180862f0016 0x18dc0808307016a 0x2d603281750c66 0x156c2a981910a79))) (q (q (w 0x2704274865681ef 0x1e7c3ce8941120a 0x16a407b41918c2a 0x312412f8c3d0322) (w 0x32043ca84390886 0xc1c3178c8b169a 0x190414880f68323 0x1e7c4a0891d1382)) (q (w 0x97c6458c3d0c2a 0xd401980ff0baa 0x34c17f83070322 0x18bc31986370012) (w 0x34c63e830108e2 0x270207bc0090602 0x250448e8b0b142e 0x322c43486150f3e)))) (q (q (q (w 0x18cc00480d3060e 0x2d4180862f01ee 0x2d6032810102ea 0x1fb44318ae11035) (w 0x31743b188e310ca 0x19a439440f79482 0x97c07b86ca82eb 0x113c0a787a91492)) (q (w 0x319c19585030052 0x15342a5830702ea 0x189207bc53f0cd2 0x2c00480f709da) (w 0x40405a86370cd2 0x3de31780650c66 0x21942da8bf310f1 0x1ecc3e08655109e))) (q (q (w 0x1e345df419198c2 0x642127c6250862 0xe9c4324191897e 0x64412482910553) (w 0x646014814f0d96 0x97407f84eb02f9 0x93c195819104be 0x15342a583070cd6)) (q (w 0x18cc07b86370a7e 0x404032800b0602 0x2b2c1ad40f7816a 0x3de31780f68323) (w 0x93e3d88b050fe9 0x93e12787b11019 0x313a1adca41187d 0xbfc005846f060e))))) (q (q (q (q (w 0x13a62a38c86874f 0x1752275c9c310f5 0x2db416f44ed87be 0x64412f861f1892) (w 0x13a4276855708de 0xc040058009063e 0x1ec4432419185fe 0xa4432087b30ece)) (q (w 0xb7c014814f0492 0xc1c4358c8b0656 0x154e0be825c8a7b 0x2c1d3853d0a8a) (w 0xa043bb88d4874f 0x20b44328c410f7e 0x303c6288867137e 0x13b40c883a70a8e))) (q (q (w 0x25820c8c4bf060e 0x2c5426a43a79916 0x13b60c88033006e 0x2f041d389d90ee5) (w 0xe9e0148557029e 0xd6a29eca410d4d 0xc1c19583a70a8e 0x2c0048ca11916)) (q (w 0x13542768191097e 0x4040c880370066 0x3dc0328633016a 0x73c01540f78c6e) (w 0x19ac06b82eb05de 0x11c400480d30642 0x30bc17541918602 0xa4415486ca839f)))) (q (q (q (w 0x14fc33581cf0492 0x5f40a782650a9a 0xcac01980ff0052 0x153429f81910f2a) (w 0x2406983070a96 0xc04005863708e2 0x2ba430f80d68323 0x11ba05bc471016e)) (q (w 0x3fc2ea80d784be 0x155c05b80350066 0x2417f831f09d2 0x644180800b0c6e) (w 0x13a406b8556816f 0xd401980ff0baa 0x151464340d78f2a 0x18dc0c880b701ae))) (q (q (w 0x18cc31780f708e2 0x2c18082ff016a 0x11b4032c10100ca 0x20e414b8c4a816b) (w 0xcaa05bc811112a 0x151419540d78a96 0x40661c863e81ef 0x21ac30a879f123a)) (q (w 0x127c239863310d2 0x1e34299419180ca 0x2dcc00586330c6e 0xecc23983070a9a) (w 0x19424a849f0866 0x19424f8c870322 0x1fac0ae88188323 0x214c1f6883c839f))))))) (q (q (q (q (q (q (w 0x206c0ae852c84cb 0xaa63f6886310ca 0x1e344358c4518bd 0x319c24d8be100ea) (w 0x153c005800906ba 0xecc19480b50656 0xc1c0c8863300ca 0x5e409a80e2816b)) (q (w 0xc1c05a84bd0bd6 0x153c3198a410c6e 0x64403283b30656 0x11cc183863317d2) (w 0x35c64340b580ca 0x64403283b3016a 0x259c3d940b58c5e 0x1e8444740d78c7e))) (q (q (w 0x182c4ce88670bb2 0x2192071cb670c1a 0x1504645886b01ae 0x52a06bc3070656) (w 0x128424a80e30a86 0x18cc31b80d70866 0x1941d98473060e 0xb7a06bc62f016a)) (q (w 0x10cc00586370f1a 0x14fc2a380f7064a 0xecc05a80d70a8a 0x198c446406580ca) (w 0xa45dc40b5910e 0x10f4037845881af 0x25ec32b40e3886a 0x20f424388428297)))) (q (q (q (w 0x64639883ca82f3 0xbfe13a82790f91 0xc0614b821f050d 0x208a1adc0830019) (w 0x10f21aec837114a 0x16d441a43a780d2 0x100c01544339066 0x11be13c87da88db)) (q (w 0xba224fcc0b04bd 0x17f41fe8c011816 0x2de2274c66f0806 0x2c1c4dd44ed8282) (w 0x1df2299c76f0f7e 0xaac32845578b7a 0x2b9c17d88ca8b97 0xcca17dc22d050a))) (q (q (w 0x1d2a17ec3c905fa 0x1c9416282fd05f6 0x56c018869f0e32 0x3d41e4877702ba) (w 0x2e32162caf50b6a 0x260c17dc941123a 0x26ec162866285fb 0x1e943ce88c1120a)) (q (w 0x260c52083430c2a 0xd1457a42c5943e 0x26cc4e286631726 0x23044828b790ba6) (w 0x1e943ce8941123a 0x1fec30a83338f3e 0x2b7c51443458c5e 0xe7c0e180d10786))))) (q (q (q (q (w 0x2de42e989c511a2 0x24743e08767141e 0x17ae32a87bf0eee 0x16d416283450e81) (w 0xf1451442c58ab2 0x16e456b82a0868b 0x19ec38986550cb2 0xb1616288628c3f)) (q (w 0x1a9e18c858d0a3d 0x2e72162c2c510c9 0x18c441a41cb8396 0x139607484e48d8b) (w 0x2e0a365c48b16ed 0x29fc5d9470b853e 0x1c4e48e89410b1a 0x147a38cc4970771))) (q (q (w 0x16fc52c47258746 0x18cc162475d82b6 0x77c0f48186858b 0xbe20efc1e10cae) (w 0xd2456b41e18922 0x1dce09e883085f3 0x14ca1f8c3f109bd 0x27fc05a453385f6)) (q (w 0x22342da85eb0caa 0xb14434477d910e 0x19bc08a8916858b 0x1ec608d82f08f2b) (w 0x1a3a3dec66f122d 0x4c1a348b7861e 0x1a36459868d0e76 0x24744a08b8d10c9)))) (q (q (q (w 0xccc64b48db8f3e 0x18dc46d88650afa 0x18cc30a879f123a 0x16040dc85208667) (w 0x4940b182bb03c6 0x1b8439886d30ade 0x160c19780f50d3e 0x198c57a81e90792)) (q (w 0x1ddc46089051376 0x1e7c3d2879d1282 0x223c42685550c2a 0x60422d83331112) (w 0x18cc52082c50a9e 0xae412e882483d3 0x26ec32b88a502aa 0x20e417d876f0f7e))) (q (q (w 0x221c2da88950c6e 0xf240c8837a8667 0x241405a85670cae 0x1ed43d689fd0ef6) (w 0x2e7c18a830d0f66 0x204431b8839016e 0x22342be85b50666 0x212c44a85050c66)) (q (w 0x153c22d81e9110e 0x300417440b5858a 0xbe205bc2190cde 0x8d421341918782) (w 0x27443058b8083d3 0x90c09d81aa85f3 0x2b5c37080cf018a 0x1e3c1e086590796)))))) (q (q (q (q (q (w 0x25143868713120a 0xa5c3cf879d123a 0x15543a04333843e 0x26240e186408793) (w 0x17ac0d845838b1e 0x6c642385b50caa 0x19bc32084e91435 0x2084406887b0536)) (q (w 0xaec199819115ae 0x8642d485b50866 0x24142c186550cb2 0x1e7c3ce891d0e26) (w 0x29040d880210c2a 0x153c05a86330c6e 0x187a0d8c45b058a 0x160c4e28b9f0536))) (q (q (w 0x250448e890513a2 0x15f430a879f0f3a 0x6c442288831066 0x2d431986371482) (w 0x18cc1e482c50a9e 0x1df444a41b1816a 0x116c05a86330362 0x20b410f8804816b)) (q (w 0xb1611a89868363 0x65205ac62f0169 0x1c03a4333829a 0x251457c874a8793) (w 0xacc32844e99282 0x87c4fb45838b3e 0x3f608380fc8bd7 0x19ca30fcb910491)))) (q (q (q (w 0x31aa331caf3183e 0x1df60158741829a 0x24fa46dc44716d9 0x199432882f1022e) (w 0x24461668bac91bb 0x21aa4afc03f00c1 0x21724b0c8670306 0x92a4b3c8590306)) (q (w 0x25824b7c0d901b6 0x5a460c497b816a 0x26763198c0e82d3 0x6fc34a839b0ad9) (w 0x3442ee85db0cae 0x241431f8641133a 0x1e943ce891d0f16 0x222444285870f3e))) (q (q (w 0x18cc39e456d8c2a 0x221430a879d120a 0x2d44bd8a3f0ada 0x15b60c1887c816b) (w 0x222239ecc690055 0x2fdc250497b9412 0x26fe2828988933b 0x6524e1cac315b5)) (q (w 0x55410187671472 0x3144340892d0f82 0xfa428f49d98aee 0x2d21f4c50511be) (w 0x46427f40b58c5e 0x2826275888e93ff 0x224a3c9c2750f25 0x84c1734a1b9876))))) (q (q (q (q (w 0x3ec08180a4943f 0x1c961cf8724945f 0x263443185ab10cd 0xf641c645ab90ce) (w 0x293e2018c009473 0x211a53fc5b510ad 0x302c1544aad8b6a 0xc5c28f876311c6)) (q (w 0x219442788e90afa 0x2904431883f10d6 0xd3e1a7882a95b7 0x198c1c8873907e5) (w 0x1cb446880cb161e 0x1dac197877911c6 0x174c0ed853d0ec6 0x1f4c18b857d0776))) (q (q (w 0x219442788e915b6 0x265441687ed10d6 0x152c2eb8625089e 0x2c5426c8a410a9a) (w 0x25d42e940cb816a 0x23a418b82a903b7 0x20fc4358865109e 0x2d458a854d0a96)) (q (w 0xc5c0ed8a588723 0x21ac432884f11d2 0x189412e899502aa 0x2c5426c80cb0722) (w 0x18fa065c863016a 0x1dbc15441db8612 0x16d409e82fb0a66 0x2d42a680cb105a)))) (q (q (q (w 0x19ac431886b10ca 0x4b400640cb816a 0x13c09a895c8723 0xfce18b824b0492) (w 0x14045b781031931 0x6c08d844f014a 0x296334854b0a9a 0x32a2e9c44f0c49)) (q (w 0x1e32065c9610c66 0x25e44e6472d98e6 0xcc16785528ed7 0x1de62d788928aa7) (w 0x2576561876f14b1 0x25d613382730f95 0x108a065c0cb10c5 0x18bc06546858d0a))) (q (q (w 0x26562bb880c8197 0x182252cc3170d09 0x92a56dc3b7075e 0x1d245fc60f117e) (w 0x23ba025c04b01aa 0x2e6206ac9610196 0x354431496197aa 0x22042b6887881ab)) (q (w 0x2b9e33486228adb 0x54c17881d514e9 0x6740cf812d17f6 0x9cc3a64a758432) (w 0x259e4b388548e9b 0x19b4315c44f0c55 0x2be6336862295d3 0x2072582c0630495)))))))) (q (q (q (q (q (q (q (w 0xb8c0cf4b07914a 0x2c3e18b88289617 0x1d2a52cc21f14b1 0x18bc06a4b439482) (w 0x2d3601d81aa81ab 0x28a25adc1d716b5 0xe4c1a24a298726 0x160e3328582868b)) (q (w 0x315a25cc21f0971 0x84c1994b678b3e 0x2dce3378bd68667 0x1ac22dbc50d0b6d) (w 0x29457446b1845e 0x29d63378a74814b 0x725bbc2af17e9 0x16ec3484b8389b2))) (q (q (w 0x2e3602e84248d23 0x122602e84890849 0x21a24adc40112b5 0x1ae41f440d581aa) (w 0x19ac522813c87d3 0x2e664bc84d29723 0x20ea5cec54b0c45 0x29d43144bad9862)) (q (w 0x281e5038a0094eb 0x24743a589f5117d 0x7c40bf49f59216 0x2b1a5dcc19f0336) (w 0x18cc6324ac7844a 0x2f5e2278b6e97ab 0xbc25f4ca8d1911 0x43c2704bf39802)))) (q (q (q (w 0x2fd617d87be821f 0xbbc17480db0239 0x184c31b80d497ef 0x26564ca880e81ab) (w 0xdb41b583ad0811 0x19042be8a088813 0x5bc0ce4bfb8c86 0x291260fc20f1833)) (q (w 0x9a45024c318cd6 0x29fe53f88549877 0x2fde10882cd17ed 0x2f464058bd11025) (w 0x1f7261ecbaf0609 0x67a61fc7d90306 0x3641784c418032 0x2f5e08d8bd681b3))) (q (q (w 0x19625d6cbad1065 0x18ac00c4a6594ca 0x18ae334854d14ea 0x1e1a53ac3850771) (w 0x2a342b94c4385f6 0x2ab44224c458b8a 0x2c962a88b24955b 0x311e29c83dd0a75)) (q (w 0x31261ec83d70a6d 0x312e29d897f0a6d 0x1752627c5ad10ad 0x315e29d853703fa) (w 0x249258ecb1d108d 0x8340cb4c5d8cc2 0xcec0b04c5f82e2 0x318619c836482c3))))) (q (q (q (q (w 0x14e2633c317107d 0x235e625894d11ae 0xf5e1ec83d713cd 0x211a33cc6790fd1) (w 0x2c724f3c8490b5a 0x112c3134b1d96f2 0xc5c0a087e88897 0x313e627885898d3)) (q (w 0x1f743fb874d1091 0x7d40f8853898ef 0x3de1da80f683eb 0x31f61ed83df0a6d) (w 0x1e32509ca130ca9 0x3dc032493d927a 0xc0c62540f781aa 0x16b44324c4b9892))) (q (q (w 0x30460b98c10992f 0x189a2e7c5cf16a9 0x2674224889700ca 0x1962248b6d00de) (w 0x225244bc3030a6d 0xb9a4cec88d0afa 0x314c4184b558226 0x204c4ef87fa96db)) (q (w 0xbac34e82ee98a7 0x67c0ea86028d3b 0x640cc4c99842a 0x27b61f189ec9943) (w 0x85610a814d033d 0x137a651c3370609 0x28a21ccc39f0732 0x31920dec1bd0e3e)))) (q (q (q (w 0x80238fc567119e 0x85c3004201841e 0x233e2ef883e841f 0x1fc2132c26510b1) (w 0x28a643d88090ee2 0x30040eb80db056d 0x36e17482ef054e 0x51215bcbaf1835)) (q (w 0xc5c4c341458d9a 0x12143a289c88d9b 0x206c1358804890b 0x2d24096817e8e8b) (w 0x21743d088589837 0x185c3c8879e994b 0x294e2c48a528f23 0x2632454c8a91119))) (q (q (w 0xf7c280498d8b5a 0x2bc40e04ca787aa 0x8c414f874b0d26 0x141c4d989c50e4a) (w 0x2de409d85d1123a 0xcdc61242319282 0x2040898a689953 0x32b608182d29957)) (q (w 0x32be1a080090115 0x22c0a4816b0335 0x321a659c00d1963 0x32de10c8cb5931e) (w 0x21a465ccb7d10cd 0xcc6574cbb9152 0x32ca657c17f006e 0x20c0b78039066a)))))) (q (q (q (q (q (w 0x2d240968caf148e 0x32de00a8cb7033a 0x30766008c1d0055 0xdb41b58117075a) (w 0xb9a65ec015150a 0xcc106819d129a 0x96c0bf4cbf806e 0x96e65f819d05ce)) (q (w 0x330653b847510ed 0x180c0ce81fd02fd 0xed44c78c870432 0x100465b814906d2) (w 0x20c4c78c870a9e 0xda2661c099002a 0x542a78401196e 0x331604c898e996f))) (q (q (w 0x331418e8cb7190d 0x52404c8cc3001a 0x2d24096825b1802 0x5410c854f17ca) (w 0x32d604c8cb50136 0x24744358a770c85 0x1e844344cb78f3e 0x2252661ca7710ce)) (q (w 0x330e65b8cc30c2a 0x330c01c8c7d08e1 0x2a92662c219041a 0xb4c177867111a6) (w 0xa94662819d02e2 0x92c4cf85490522 0x32ac041804d131e 0xc741da83b3001a)))) (q (q (q (w 0x26c223844d08a2 0x32d42a48015179a 0xfd41b4404d8132 0x14ea662c339154b) (w 0xb9c19b853b831a 0xe40408103001a 0x2f3404d8251197e 0x26465a8549002a)) (q (w 0x204654800c998f 0x5c4106819c9993 0x540268cc49997 0x19c2026ccb50a92) (w 0xca4178836907f6 0x26640458009131e 0x152466580390672 0x14ec12840099802))) (q (q (w 0xce40268c010012 0x111c22684510072 0x152466580990136 0x3002004c015196a) (w 0x2401a8cc71992 0x5465a8549179a 0x300450f802a8013 0xdb41b583ad009b)) (q (w 0x34542833700d6 0x2404081030226 0x2062a48015179a 0x18c1ea894f0115) (w 0xe419c8cbd06da 0x542a48ccb0102 0x84c12d40818012 0x31cc18e8c010056))))) (q (q (q (q (w 0x22c1068c1884b7 0x96c1b583350072 0x1ac04b8cb118e6 0x204004801500c6) (w 0x5240b78cae8117 0x541068b49033a 0x5be0048cbd0102 0x674194c219190d)) (q (w 0x1c041898f02fe 0x5bc01c83351966 0x2400a808b197a 0x18b465d408b8102) (w 0x321c3188aa902df 0xffc3aa8135126a 0xebc07f8103048e 0x2145dc814d0056))) (q (q (w 0xdac18180350d66 0x54040806b04b6 0x240898a8518e6 0x2c5d540858116) (w 0xd40898b9b010a 0x20400480150116 0x18541488cb6810b 0x22e3388a3f05d6)) (q (w 0x52412dc2b10491 0xd9c4c984fa87ab 0x29dc3d0453b87fe 0x1d5643f887d1102) (w 0x3fc3dc82911985 0xf54005899f1326 0x309c6608424933f 0x242c5d5c84f1737)))) (q (q (q (w 0x1d5443486150f3e 0x2ebc1d780ff1833 0xf5429d899f06ce 0x4142a8854f0016) (w 0xd9a29dc103009a 0x14ec639831d1846 0x14ee081804d009e 0xac417381930491)) (q (w 0x41427d80ff0116 0x1924175408b8206 0x32e06584b50562 0x32c31b86310969) (w 0x32c5258c868197 0xd4c1a083030116 0x1ac02680290a76 0xd40818113150a))) (q (q (w 0x153c0408009002a 0x201a026c0850aa2 0x2474433886b0b0e 0x1d5443486150f3e) (w 0x46c04b898f0117 0x2400a804d16de 0x2142a880b50a9e 0xecc206404d8102)) (q (w 0x32e037843b11b6 0x32a026c009009a 0x46c04540ff8012 0x153c0048a85131e) (w 0x2040428551016a 0xcd454b40ff81fe 0xac173831d1816 0x924639814d0326))))))) (q (q (q (q (q (q (w 0x321a1a0c2b107aa 0x25c1a0854f0102 0x21402680ff00d6 0x261a004c0150012) (w 0xc1c4b38a3f184e 0x206199802a809b 0x21603581171509 0xdac1b3854f1879)) (q (w 0xac44c8873d063a 0x18c04283d5001a 0x3fe00a80090146 0x2aa412d813502dd) (w 0x264431882e90cc2 0xe44d0820d0562 0xf540068113066a 0x2a6400a80a300c6))) (q (q (w 0x28b4443416f8012 0xcce4548cb91122 0x2c940ca862d026a 0xae44a682c91552) (w 0xcdc196899102de 0xcd401c89a1041a 0xf540068a990226 0x2400a80a300c6)) (q (w 0x2f940fd8a5c82df 0xe4106862f02de 0x2a6408980ff066a 0x18c1ea800d0562) (w 0x3fe00a80090146 0x5a60a481690071 0x44c00a899109a9 0xd9a0b7c0091532)))) (q (q (q (w 0x15242a880b5009a 0xfac1ed83d30a9e 0x28c037804f02de 0x13607f8009002a) (w 0x320b7c54f0115 0x2d241b6812d066a 0x5410c83fb033a 0x1bc4c8816f0116)) (q (w 0x2400a80a300c6 0x2d22045c93501fe 0xac1a0c14d0426 0x152419c836d07ea) (w 0xaa1a9c085002a 0x340a68335184a 0x2140ce8b49025a 0x28c06a80b500c6))) (q (q (w 0xf4e1a98009002a 0xe041b783b301a5 0xf4c109802b07ea 0x21404580d5016a) (w 0x2405180631532 0x22e1a9804d002a 0x2d40698bb10d65 0x1004643435381aa)) (q (w 0x1acc5dc814d0056 0x3419b80391342 0x3fc045811302d2 0x540518063010a) (w 0x5ba1e9c0091532 0xd4c1e9816f8aa2 0x264400683370606 0x5a407f806f010a))))) (q (q (q (q (w 0x13454c81130116 0x2400a80a300c6 0xeb410a802a809b 0xc0e359836b0812) (w 0x332c01c416f82de 0x2a6408980150a92 0xc0a1a9c08b0012 0xd4c0b780d5016a)) (q (w 0x1bc07f808b009a 0x540518991010a 0xc74006404d8012 0x21600a840106d2) (w 0xc7406983af06d1 0x2d404282b7001a 0x13542238451002a 0x153c042408b889a))) (q (q (w 0x27460e808b1832 0x134223844d08a2 0xaa045c01502d2 0x21600a8215010a) (w 0x111c22684511832 0x28e00a8169009a 0x1144051854f1831 0x28e0268447089a)) (q (w 0x83465f82471691 0xe40048015013e 0x114404580a3016a 0xed41b4408b809a) (w 0x25fc64384010c06 0x2d460c40a3833a 0x83405180d38a9e 0x22c0318039183a)))) (q (q (q (w 0x111c2268451002a 0x306c0ce408b809a 0xb3c5aa40a3802a 0x2d24051824701ff) (w 0x113422880d30652 0x27c019804d088e 0x5a600480150226 0x24035811714d1)) (q (w 0x97c16b824a82df 0x34c19480a3042b 0x1134228800914d2 0x22c01b804d088e) (w 0xbc2045c16f02d2 0x4b412380850ce2 0x34c194819d1692 0x111c2268451002a))) (q (q (w 0x22c04e806302de 0x3fc0bf408b809a 0x240c29740d3831a 0x55443488630c2a) (w 0xcb4643821917ca 0x22e02684510116 0x2d2207fc21917c9 0x24534825105c2)) (q (w 0x7f45398c8682d3 0xb5c172825f0146 0x24534816f183a 0x22c0278169031a) (w 0xcd4552417f8496 0x1382128c31d0072 0x1d7c4358a771552 0x1d5443486150f4e)))))) (q (q (q (q (q (w 0x219a181c54f016a 0x247431f83298b0e 0x15b430a84870f3e 0x11342238967147e) (w 0xd4e435804d08a2 0xd4c10c817f17c9 0x13c534810b0606 0x111c22680090116)) (q (w 0x12da045c04d08a2 0x24fc46e8b53075e 0x113410c854f0c5e 0xac40b7804d088e) (w 0xc0e031800c82ff 0xd445d7824b060a 0xd4e158844d06b2 0xe4465f80d304a1))) (q (q (w 0xac40268063013a 0x52400a819d0116 0x5bc5a4814d0056 0xcca069c08b131e) (w 0x2aa405d81090572 0x18bc316863109a2 0x92409a818d182e 0xc741288369065a)) (q (w 0x2741ea800d06a6 0x834015898f00c6 0x2400a80d30426 0x5bc026844d08a2) (w 0x2ee045817f0562 0x34e124818f04c1 0x9240c98b4105cd 0x221a0c7c09d0562)))) (q (q (q (w 0x22a465c889113b2 0xb9c16582518c5a 0x2d455481350326 0xac4069818f0492) (w 0x4d412840d3813a 0x7ec16481951552 0x34c10689a105ce 0x263c05a82b1013a)) (q (w 0x54045817f0176 0x13422684510012 0x22c2a483408117 0xcdc18e83688177) (w 0xd4c4c78063001a 0x15245e6804d02fe 0x2ec015808b002a 0x152465440d382de))) (q (q (w 0x2ec01580150116 0x15245e6800d02de 0x2c140bfc08b002a 0x2df4482835c831f) (w 0x219450d8c650f5a 0x24642d485cd10d2 0x13422880d30012 0x32ac01c8169026a)) (q (w 0x1524665817f00c6 0xa9414880150116 0x18c6558749031e 0x542a48ccb02fe) (w 0xed4301404d8116 0x34e2008cc50b92 0x18c04283370721 0x34c01c8113013e))))) (q (q (q (q (w 0x13410c85c71692 0x332c5e680bb0056 0x240b7808b0a92 0x5b40a94009802a) (w 0x2410c85c71692 0x17bc51e404d802a 0xd4464c406386d2 0x1dc5f880630a6a)) (q (w 0x28bc0818447013e 0x940e98a1f05e2 0x2d2401c8113009a 0x332c00482190b8e) (w 0x84c0a9404d802a 0xe32031c19d0336 0x151c60840779892 0x22e28a874a810b))) (q (q (w 0x21dc440847510b9 0x11e408740bb94ee 0xfb42bb85da81a7 0xe5c0618bfc821f) (w 0x252089c63f0c86 0x38432840958d6e 0xc5c426416980ea 0x5fe568842702df)) (q (w 0x2b9a0c7cc27109d 0x18d443d419b8a7e 0x74e29f88ee833b 0x1f6a0fdc63317f5) (w 0x1c412542518c6a 0x1944199c93f065b 0x2c2fc43418cba 0x1e34024893c86a7)))) (q (q (q (w 0x21843a8886a86b3 0x5dc5b4825c86d3 0x20aa1c6c14f06d7 0x130443b43918c6a) (w 0xf561488a1287a7 0x1d2a01ec03d1245 0xf402f8233118e 0xe84347867b0d56)) (q (w 0x18fc21181c7019a 0x2474485840f15b2 0x97c0bb8358807b 0x164212423384ba) (w 0xfae222862087b7 0x296a1fac4bf09a5 0xcc2204c2190a9e 0x5745d44331963e))) (q (q (w 0x71c151447984de 0xa8e120823d019a 0x299a25ac577108d 0x177c41044d58b0e) (w 0x28044b68a428a2b 0x14ee18b87ce8a6b 0x7b632a81ed0cb1 0x2c5c11e80cd0d69)) (q (w 0x236a2edc13b0002 0x48436745ef8942 0x1c3c143847f11c2 0x160414886851176) (w 0xc5c35086a30afe 0x17e620788bd07e6 0x8a400283791569 0x1c40154229844e))))))))) (q (q (q (q (q (q (q (q (w 0x188621a84390646 0x20b4324c2251035 0x20fc3a6884e8d6b 0x28f235bc7d30fda) (w 0x101422b470f8672 0x4da27ec4ff09fa 0x4da39ec1730a86 0xb2c17641f783ee)) (q (w 0x7dc2b942a7854e 0x165430183a50c6a 0x10f20fbc5c30052 0x92c2068b5b076a) (w 0x219c20f885e874b 0x1df2206c86b105a 0x1e5422c47519546 0x103430a475583a6))) (q (q (w 0x168431a863310d2 0xcec01c87550f2b 0x10d418280191996 0x1c9c1d58ca3076e) (w 0x1352403c751076a 0x206c433885f1732 0x2aa4435882d10c2 0x110460886350c66)) (q (w 0xe43aa85a1100e 0x10d400c833b1996 0xedc1d58ca3060a 0x1d563938751076a) (w 0x1d542a185470f29 0x9240348149001a 0x190443540698496 0x21a430a879f123a)))) (q (q (q (w 0x1e566058a548eab 0x201e2a38b0b0c45 0x6440385750ea9 0x328c1d2806f048e) (w 0x1d441da83ab001a 0x65a034c0690522 0x16821d2c5430432 0x52409983a50ae2)) (q (w 0xedc1d3806902da 0x2622034c751076a 0x4d42a388691636 0xbaa099c2b10492) (w 0x15c6333811517b2 0xe42b888f901c5 0x6419d81331996 0x5240068ca3060a))) (q (q (w 0x166415882490e4e 0xec41db83a700d2 0x15d43a883b50756 0x208c13887dc80d3) (w 0x141c11285f88267 0x21d442d88391096 0xe9e1178825111a 0x141c423831710ad)) (q (w 0x1e7c4a089890a4a 0xba415c83a70c2a 0xac40c085490326 0xe9e3178c5d026a) (w 0x1d4526896f122d 0x1a4158862d0496 0x2d7429c43ab8c8e 0x15c617882eb031a))))) (q (q (q (q (w 0x166607d815111ad 0x17e629c8c470ba9 0x1664174820d031a 0x18c41d3818d8ae2) (w 0x1242cd893f1232 0xeac4c7824900ce 0xac403485750c8e 0xac4318818c80cf)) (q (w 0x2aa45de418d84b6 0x64c3d886310c5e 0x63403382b10492 0x64c178418d98ba) (w 0x263c124809716d2 0x6340b9891914aa 0x25e32380670562 0x24fc48b80dd11b9))) (q (q (w 0x63615882190cca 0x19c0c6862d012d 0x25e260884280cf 0x2b1a0c6c1d5029d) (w 0x143c575420d881e 0xeae33789fe874f 0xaf62df82bd0cad 0x2e0402c80530615)) (q (w 0xc2e2078ad10846 0x2b42287c96f0239 0x2e9a2b8cb7112ae 0x1666429885104ca) (w 0x166e3a18bab10c1 0x28422dfc21d1875 0x242c1f446478982 0x1d0c52143e99282)))) (q (q (q (w 0x21de15c8a548eab 0x2112454ca431091 0x2b6229ac8850a6a 0x1d0c48e817f172a) (w 0x6da442c75b0eb2 0x15dc49688d5134a 0x14371873306fa 0x8ec23180450786)) (q (w 0x49c3df871d0eee 0x16bc4aa86a30caa 0xc644fe840f12a6 0xe2022c5050622) (w 0x1a645534127820e 0x142c0b241b7844a 0x1bcc31f43c38a0a 0x1bce32f85d28d33))) (q (q (w 0xbac17881f30435 0x235e2fa82f08e67 0x24fc2fa80d90495 0x91c0b448db8562) (w 0x240e333865082d3 0x12a44e5492d8562 0x14ee29d87d0926b 0x24f608d844d0a05)) (q (w 0x85c49f8a4b1259 0x199415882f116ee 0x84461549558236 0x194416a8c7492af) (w 0xace1598bda92db 0x264608d8b511805 0x9724cfc2b31495 0x20c05c49a19522)))))) (q (q (q (q (q (w 0xa3c31b8a4712a2 0xb9c4d080250392 0x180c17185fe8107 0x24c407c850e8173) (w 0xcc5fb41c984be 0x46c33782f09343 0x1e264ed87889397 0x1cd401884c90689)) (q (w 0x1cd61e281a90dca 0x276640085df1005 0x7c60fe81f10c01 0x320a3c2bb028d) (w 0xc5c5564087810e 0x276e5208bc70d0a 0x1f8a4ffc6fd18c5 0x2012509c7e7043e))) (q (q (w 0x2bc434946b78d6e 0x1f2c3a68816943f 0x1f2e3fe87e51032 0x21143f989b910a9) (w 0x22ec2988865028e 0x2d0c350876f0f7e 0x1534318862d1482 0x271c29f821d0a96)) (q (w 0xaec13480e69373 0x1dbc56585310fa6 0x18b43188b430df6 0x8742a6865d1372) (w 0x2b82073c9c70a7e 0x99c008815d1192 0x218c43287d30282 0x14fc2a6883f0fda)))) (q (q (q (w 0x18b440d89c70a96 0xd0237dc65d1596 0xd06158824b085e 0x1bec402842f8c4a) (w 0x1a0443246fb8cba 0x12941f0468190c6 0x12962f9859d0bca 0x48442f8415159d)) (q (w 0xf3c0e28289050e 0x1d9c29e870d0a46 0xae432d87c10f7e 0xf842d485ed05de) (w 0xe3c19083ad067e 0xa4415a8913023a 0x10b406384a50ca2 0x152c29f854d060e))) (q (q (w 0x18c4307860b138e 0x18942688aa90c5a 0x2b2c4d080390c5e 0x31e37d8b150cba) (w 0x10f4039800716ad 0x1ce2ce84b10ca2 0xace2598b3f0565 0x194401585f501b1)) (q (w 0x244c1598583087a 0x14fc2a680c700e6 0x2c5432e8acb138e 0x232429640738df6) (w 0x1cc167825d02aa 0x4447482730282 0x218c3e98865100a 0x14fc2a6883f0fda))))) (q (q (q (q (w 0x18b456589c70a96 0x18941a086fb0cba 0x5a452440738cba 0x160a063c98f11b6) (w 0x3660148025096e 0x5a6420840f1079 0xace437840f10a9 0x1ce3178073031d)) (q (w 0x1f621a0c6311425 0x10b640587f30e9a 0xbbc15c81b1178d 0x12b448944a58136) (w 0x1796278899e8a7b 0x7f42f9c00702f9 0x322412f825d0112 0x1bee17082d7022a))) (q (q (w 0x97c12e85f30f51 0xb3c4b684d68be7 0x1bec4ab88ab0be6 0x153432889130806) (w 0x1bcc31789c70a7e 0x17ce32e86250bca 0x24fc32685f51525 0x17ce4e3865d0be6)) (q (w 0x10ca2fac64d11ad 0x29045568be714b2 0x2aa40d889da8c9b 0x18bc2a5853f131e) (w 0x17cc316863100e6 0x271c2fa865108e6 0x6c632e82eb0572 0x2d941f0800b067d)))) (q (q (q (w 0x14fc2a6809909a2 0x189431789c70a96 0xea422a85f30cba 0xe40d880e1096e) (w 0xbc416785fd0bda 0x18bc2a5865105d6 0x255c2f986250832 0x6c632e89c70bea)) (q (w 0x115219fc42d1089 0x271c32e86250a96 0x12921d4c4190be6 0x97413082d51446) (w 0x217c23a886085ab 0x11d43b6442d8c9a 0x257440044a590be 0x129425bc8451052))) (q (q (w 0xee41b8842d10c2 0x5540be800b064e 0x4a455483f905aa 0x244c158864f0752) (w 0x15344ab85f50362 0x1064039862f0a96 0x2904318865d0c4a 0x17cc4e3853f0c5a)) (q (w 0x11cc3aa885e8017 0x196c32884b70f82 0x98415c82d702aa 0x45c04d893f04be) (w 0x18bc2a58aa908aa 0x1974312841900e6 0x14fc3168a410c62 0x10b400585f3138e))))))) (q (q (q (q (q (q (w 0x18bc4e3854b0a7e 0x17cc316863100e6 0x27462d80748253 0xac44c7824912de) (w 0x17cc06c800b0252 0x271c2a6865d0c4a 0x14c2005c4190c5e 0x1cfc47189f70c92)) (q (w 0x92c239804f084a 0xac446d8a410ca2 0x153432e86310c5a 0x271c29f800b00e6) (w 0x21940a3880a8253 0x18bc554881b01ce 0x1d2c3b785310f7e 0x2904039812906c2))) (q (q (w 0x2c318862d0a7e 0x2642073c9c70a9a 0x113c052899f020a 0x6c32e811b17ae) (w 0x2c4e3854b0a9a 0x106435b400b81ce 0x39e35287c6814b 0x1534094800b0149)) (q (w 0x2e03989c70a96 0x1f4c0ae80110dad 0xd84039814104ce 0x152c41f88050a0a) (w 0x271c2a687ed138e 0x271c29f88631036 0xd3c0db41058c62 0x20ac0e7850504da)))) (q (q (q (w 0x15343f588190fa2 0x18c40058073138e 0x6c632e842e8253 0x2152094c1050252) (w 0x14fc08281290362 0x2b2a082c00b138e 0x414005884f0cba 0x4a610f86c8820b)) (q (w 0x9845f68099018d 0x9242f280d91712 0x6c415888db0ca2 0x18bc4e3854d131e) (w 0x266082865d0c4a 0x26f410483151161 0x62c3ae852315c6 0x1b643b787630dda))) (q (q (w 0x87c2828ac313ee 0x213a063c2730022 0x504063400b8016 0x15342eb87ed0fa6) (w 0x152c41f8805105a 0x18c4565809900e6 0x218c32e800b138e 0x203a005c9c70a7e)) (q (w 0xcc625407393b2 0x2661ec85d51472 0x1de04c889700ed 0x99440c8c4f0f75) (w 0x145440b409990b2 0x29ac04c882a818f 0x219434488668133 0x2cfa082c83f10c2))))) (q (q (q (q (w 0x62e17882e901f6 0x21aa0d8c0290e81 0x32343df891d18ca 0x99e15d882c839f) (w 0x16a40a582d59036 0xe041dc83e108e6 0x12fc43581090072 0xd5c1b1835f039e)) (q (w 0x317c16c82e50032 0x12c06f802b100e 0x2dec12682911232 0x168464586370492) (w 0x151c311862f03a6 0x37e0d880d51592 0x20b418485ad1335 0x20c2084c81b10ca))) (q (q (w 0x21aa0d8c411160e 0x2954084c8670212 0x188c31b829105b2 0x18bc06a81d30a8e) (w 0xc9e2888864839f 0x322c0ed435f8576 0xd7c43587bf123a 0x35431781d310ce)) (q (w 0x323c28389dc86bf 0xd7c41a88371076 0x74c31b862f1036 0x12448c80df026a) (w 0x19b406a81cf0496 0x12606a85470c46 0x2be206fc38500ed 0x4220e7c0d50a8e)))) (q (q (q (w 0xd7e608824b0522 0x151c0e986370c5e 0xd8e02581cf01aa 0x9c03a88990019) (w 0x74c2a3807701be 0xef41af407581aa 0x73c31b836308e2 0x18bc06a81d30a8e)) (q (w 0x3203ac04900ea 0x11541ab8337179a 0x73c03a8c7d18ae 0x151c0e98ac90092) (w 0xa5c402404981aa 0x35203ac109105a 0x1d44354077924a 0x35431b862f010a))) (q (q (w 0x30c403b866d0092 0x41404c88588093 0x2ba406a8637010a 0x12461880d50a8e) (w 0x12606a80490ea6 0x18a03ac4491591 0x1a4432a406386a6 0x20fc4e9886680ef)) (q (w 0x20b204cc6ff0f16 0x95415d80df8c6e 0x111440d821d0132 0x327204cc62f1916) (w 0x104443e887b0462 0x322c22084190132 0x9a437a40998c5e 0x21ac40280991036)))))) (q (q (q (q (q (w 0x5543178c310406 0x111403a801900c6 0x2660248ac90a8e 0x15e42bd81e50bed) (w 0x195c5608c650c7e 0x24143ba87b50f0e 0x2de43b188bb1282 0x20fc43388650b5a)) (q (w 0x18bc645886b088a 0x67c09a8153036a 0x5b461881810132 0x111403a801900c6) (w 0x5cc2a380491592 0x111400c854700c6 0x18e02480751592 0x2664cc82dd14a9))) (q (q (w 0x426171896b0bf1 0xac0b0840b14e9 0x92c25080710862 0x36519814d001a) (w 0xc1c599889d0a49 0xa441528247087a 0x4d40a684a1001a 0x332c04c8109033e)) (q (w 0x188c5e68c8b0b42 0x110400c806303a6 0x151c03a8ac9088a 0x189a006c0490c5e) (w 0x3464340638882 0x2c9c43c40718c5e 0x42615782e68133 0x2e6a0b0c6351115)))) (q (q (q (w 0x21f423b890b007a 0x73e42c88731126 0x191a157c0ad1169 0x18cc43942dd88ee) (w 0x7ce0f98c0685c7 0xba406e81d10055 0x147a06ec3b705d6 0xd4e305863f0836)) (q (w 0xd7e01c85cd0e91 0xd8e08d844d09f5 0x7ce17881f305d5 0x217c3e9805b0ae1) (w 0xc4c4be4371900a 0x1f82189c40f08f6 0xea63e887d515b2 0x102003c0070111))) (q (q (w 0x10645cd40418c26 0xee62ae871e8113 0x13fa04ac0950849 0x3d419e43bd822a) (w 0x183c274433d81e2 0x15412043d98c16 0xf456843f98446 0x1314086403d9216)) (q (w 0x131407484e0821b 0x30638980c081d3 0x27e2205c177010d 0xbb2208c49100b2) (w 0x4641ef80fd119a 0x167c49f89970756 0x153c20486090b26 0x2dc220dc219080a))))) (q (q (q (q (w 0xbd2216c82b176e 0x243a217c13b07b2 0x114211443188a2 0x2e72022c7c10e86) (w 0x18cc417444f8cd6 0x141c1f94451906a 0x1e08180068943 0x5dc252c25d04c2)) (q (w 0x6c1728a14896f 0x1d42248acb0e4e 0x110447340758efe 0x108628d842085cb) (w 0x13a608d866f125d 0x13ee135821d01e5 0x145630a891f0e15 0x10ac1a5805b0025))) (q (q (w 0x1a2c34783a3073a 0x5040a1813b15e6 0xc5c30588c50cea 0x258c2de852a8027) (w 0xc961d983248697 0xece2a083fb0bfd 0x14ae112826f1415 0xba408c82170055)) (q (w 0x14c63378c0105d6 0x2d422c9cc3910d5 0xebc203459f889a 0x5260a483a48b7b) (w 0x1802045c2270115 0x3ac46980390422 0x352075c66f11a6 0x11f401e43a583a6)))) (q (q (q (w 0x11f4207867e807b 0x17962e4870e8bab 0x2c322f6c14103bd 0x120c54345f3862e) (w 0x8642028bdc8beb 0x19ac56545f78cde 0x238c58c825c8bf3 0x13b44168763058e)) (q (w 0x218c2998805027a 0x23bc29f8b151862 0x30c43f688651036 0xc2e23e830a8a67) (w 0x1ff22efc5df1031 0x191e4ba87c904da 0xc5c094c7470251 0x45401c46498a0a))) (q (q (w 0x224c560888e8c9b 0x24403c88f28c9f 0x16c4263894280f3 0x1840008b4c8123) (w 0xac40f982488cbb 0x302c5e080388d13 0x1d6448e84d48d17 0x2222348c3ed174e)) (q (w 0x16b443346a58ef2 0x18fc2608a068d93 0x325c44546d788ee 0xb3c28746c98d92) (w 0x22a20e4c1c90d12 0x4d412d46ed88ea 0x1bfe15883f28df7 0xe2192c3250875)))))))) (q (q (q (q (q (q (w 0x2f0412e825f0816 0xd9463083371816 0x3ec59b811c86cb 0x198415882e905e2) (w 0xdc01984d6823b 0x102e31a882c806f 0x2aa2153c115054d 0x130443e470f8c66)) (q (w 0x2844435471f90e6 0x322c3648aa90176 0x18fc17d8a088e83 0x21ac3a3c91d1916) (w 0x1d2636486550f7e 0x2e2415b80d708e1 0x12c13083390492 0x1e341ac8c0b05b2))) (q (q (w 0x229440d84b70466 0x12fc43587470f7e 0x1d0431b882d0e92 0x321c3a98623002e) (w 0x195206bc6c911f2 0xb5432c42b78e1e 0x18cc554863505ab 0x14dc1a6835106ca)) (q (w 0xade31382b70b52 0x76a16ccc0b0465 0x2474433886b0b0e 0x35c47c82b70f7e) (w 0x301a06bc8f9190e 0x1a24124850f0066 0x10c40edc11d0562 0x60c43742b78cc2)))) (q (q (q (w 0x15b438f84c107a6 0x151415b8c86869b 0xec46c40d781ae 0xdf215bcb750852) (w 0x1cc415b83930622 0x7b42d880ef1142 0x1ecc3a186550cb2 0x161c31f87ad120a)) (q (w 0x1c8406b42b788ca 0x16344d486a681af 0x1b24507886486a3 0x2f0464a825e86cb) (w 0xf4e11589f68727 0x24042f144318a16 0x55c12c471f8c2a 0x1d1e2a180b48e83))) (q (q (w 0x1ae44be84890f35 0x122630a879f1216 0xe5c1d080b10851 0x9425d40b19166) (w 0x2d6c0d940258052 0x19bc08d89cb05de 0x120c49044bb8422 0x1d263198c388d73)) (q (w 0x2daa3aac91d173e 0x2474047476d8a86 0x11242228c408edf 0x1126314854d0432) (w 0x87c282818f0e95 0x6ac1f28bde8a9b 0xbd42848519159e 0x251414b821f1586))))) (q (q (q (q (w 0x15f42c6858f0e1a 0x215456c886e87cb 0x153648e82970a9a 0x18a631d80bb0f1d) (w 0x1f5405f89250fdd 0x2fe4288297043e 0x2ba429f808f10e5 0x19b44a2891d017e)) (q (w 0x11f41f28644817f 0x247414b8859031e 0x2fc336808f144e 0x2474314891d0a9a) (w 0x188c29f8866817f 0x35448e808f0cda 0x18ec0fd43e5817e 0xf9405f891d052e))) (q (q (w 0x7ee01680b2817f 0x319443e88ff05c5 0x23e48e8297011e 0x19741398a450fdd) (w 0xa5c10f8a3b0486 0xb8e20c870d128a 0x4d40a084490fdd 0x19ac37286ab05c6)) (q (w 0xc3c3aa86970cf6 0x2a2447f808f017e 0x157414b86430746 0xb8e48e8b9f1872) (w 0x4d40a084490fe1 0x9ce139849287cb 0x28ec1398a450fe1 0x23c171866b07ca)))) (q (q (q (w 0x23e05f8945052e 0x191c3f282690f8d 0x2c5405f4273845e 0x48425c408f811e) (w 0xaba05fc45f15e2 0xc0463881a50156 0x2e5c0bd40ab8e1a 0x14dc1fe840503ea)) (q (w 0x7d62ff86010a72 0x36e1748c2f01b5 0x2d7a157c7970601 0x2e7c386821f017e) (w 0x2fe48e82970c86 0xc0463881fb005d 0x1543a580b301de 0x2e7c386821f083a))) (q (q (w 0x247438582970c86 0x1b9432e81ab08fa 0x19ec34b86bf0d56 0x1c3410f830f05ea) (w 0x190c0678b9f0746 0xa5c121891d052e 0x2e7c61c855d128a 0x22da017c21f123a)) (q (w 0x1d2c0178051118e 0x190c0678b9f0746 0x87c14b8243123a 0xc3c33d402f928a) (w 0x190c5cf83a30d56 0xa4a028c91d052e 0x9dc43441fb88be 0x107401f805100c2)))))) (q (q (q (q (q (w 0x33c51d808f005e 0xa5c121891d0c86 0x23aa017c945043e 0x6460f403f8cde) (w 0x36c08a85f70072 0x14610c8c0b05de 0x2144030cad711ed 0x9dc4848a7d0c2e)) (q (w 0x251431d821f0752 0x71414b86430746 0x33e017891d173e 0x29f430b80610381) (w 0xe8c4a2821f04ee 0x2e7c0e282970c86 0x1a4a030c02f123a 0x90e24180db817e))) (q (q (w 0x33c20c80610faa 0x190c1d181c50e92 0xbc48e8297173e 0x8643fc40618776) (w 0x22342e281410c0a 0x21d42418ad70156 0x15d41d181c50e92 0x247414b8b9f0c86)) (q (w 0x23c1dd8035005e 0x19bc1fe84d900c2 0x2ae3a38c7e80c3 0x273a067c141005d) (w 0x1b8c34981ab0906 0x1d2c4e88af1159e 0x50c09d83a70a0a 0x153c2a1884b110e)))) (q (q (q (w 0x2ac43a80cf0ff2 0x24744a08297043e 0x2ae017808f0e1a 0x242453e80db0381) (w 0xe8c4a2821f04ee 0x2e7c0e282970c86 0x90a067c02f123a 0x71414b86430746)) (q (w 0x36e017891d173e 0x1f1c06d87470fa9 0x2ac3c9808f019e 0x1e4a055c4d9128a) (w 0x36c0e040cf928a 0x13644a2823f083a 0xe8c28c874b038a 0x247414b8643173e))) (q (q (w 0x1fb20a1c21f005e 0x19bc1178c5500a2 0x90c53d81428487 0x18ec13f8643019e) (w 0x1844a2891d052e 0x105405941438156 0x146435f80050e96 0x3942c6867b0d26)) (q (w 0x17dc00c819912fe 0x19bc09a857516d6 0x2fba0ccc7f90432 0x3282121c00505e6) (w 0x16a44438a5b02e2 0x1bf43e0865b028e 0xcf403d80390f2e 0x1b8c05980e5005a))))) (q (q (q (q (w 0xe3c24082430d7a 0x86409a822f04fe 0x1914239804f0ff2 0xc0409081b90332) (w 0x1c344128a510576 0x159411f805b10b6 0x50c4a287df14fa 0x23c01780610156)) (q (w 0x51e48e8297043e 0x1422f85090e95 0x19140a386930382 0xc0409081b90332) (w 0x24744128a510576 0x18426c802f0e1a 0x16c2b28a7d0156 0x251414b821f047e))) (q (q (w 0x51e0a1808f0fbe 0x51a028c66f00a1 0x1fe4028882504d2 0x18431d822f04fe) (w 0x23c0a187df0156 0x6aa028c02f0282 0x267409d89c503f6 0x1a5c37285190e96)) (q (w 0x1c3410f887f1512 0x190c1d1802f038a 0x18ec0288b9f052e 0x2782030c91d011e) (w 0x6ac3ce80b3120a 0x1afc37289b70276 0x29f433d86970382 0x1c344a2821f04ee)))) (q (w 0x190c1d1802f038a 0x271448e8b9f052e 0x1f5413b80ab8aca 0x190c05d8419128a) (w 0x36c48e82970c76 0x14602880610eaa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,218257487577106),(3,105014300442775),(4,110513066680473),(5,16980582641),(6,1121524965579645097),(9,7221379717263090432829185858117660),(14,123156577083445),(16,463924643997802569),(17,185272809914396),(18,1135028616763703469),(23,1878069768050090020),(24,222656339492894),(27,14967062703),(30,1878069770197835800),(31,1085491218006540441),(32,544970193487962153),(34,948296226047458071979697545298),(36,1121524964774281385),(37,116558635663509),(38,72846340961476386118508697),(40,15385670008555235139637),(43,93091900048575592447320089),(49,136904768757973),(50,1121516718034165913),(51,1139541013356257449),(52,1067480119575486633),(54,959378882359926933),(56,1121528264315855017),(57,107603253337730461379420212),(58,1121523315103932569),(59,945901042579061876714667155486),(60,55312820688220437656838164),(61,11437233557518980210713),(63,216059739791394),(64,7527086826525925015688),(65,594268649770232272299077402777),(66,136904701305001),(67,873798943896756375),(68,102767992835182799272714260),(69,1878059873988960291),(71,1878137942200246325),(72,544997683426353208),(73,92367097372725),(74,227806659927695028712764506120),(75,1008916274069856328),(76,1053968771675185248),(81,574473698879455158262861996185),(82,7379508369785925312594),(85,4650222654269168190003072592176653371099750425),(88,4382567438804995756411093536257750656268730396),(90,136355080093915),(91,8892344065607100440745),(92,8892402629997261095101),(93,1135030266031145053),(95,126045163972619602007334949),(96,8458710699116233602757410766962716),(99,107603031922748481235230774),(101,972894630990749849),(103,15385147573951600697385),(105,12986944728738532925465),(106,16711991515),(107,9187559529179648532648),(108,9335137991967163187373),(109,1878069770197622837),(110,1153051811567354044),(111,1794106),(113,74961665948361060144152757),(115,841850007206675450817648435240),(116,1720568578212331551),(117,8892393620598916128926),(118,123159329726664),(121,14094708618988599263263),(123,1121524415018467525),(126,1153044112771252383),(127,1085478022457639065),(128,208922913775708),(130,1080992568463392853),(132,855783446815178909),(134,1585320401322631193),(135,13577312605488443826249),(137,114852564963780600281858075),(142,9335174020761698828440),(143,195720317820963),(147,122609372487854),(148,29621818896383502203658260),(149,128451984121095870547787811),(151,102266259726501),(153,8855256894083771007033),(155,1085496718383702182),(156,881445952768691939758376714258),(158,123157383282747),(162,14499375053308271304738),(164,8892371074559071535267),(165,563010433809350718),(168,113812272791734),(175,31132717844420014532444178),(176,131953945608298),(180,981901280421765192),(183,1135017065582338117),(186,136905372737749),(188,8265096218102433816648),(191,102767992727026588422127636),(193,8389533799),(196,752757008528485587979675664392),(197,9445741893564474196120),(198,130303403532450),(199,14631469139),(200,114852564986300248894201915),(205,136905372786913),(206,123157852536928),(208,1711436585461260333),(213,6369414459848786694579663816376346),(216,115461271264317937359962208),(217,9445818463005819003055),(219,29621708125842119395303462),(222,3320792278522405650501),(224,29017651170518961221894172),(228,633901773527651388358229557400),(229,11476992165),(231,1032518163946088952461987282968),(233,16712081639),(236,8855392020768249675860),(237,633901773859764861819027783832),(239,14094645568593279131684),(240,1711436583582261277),(241,1342104577746755623),(243,1711436585461309485),(244,102761830983068566870712357),(245,13135613054937746448420),(246,25636356143),(248,9445818463007429484711),(249,9445813933015227998368),(250,5192893617573557357058346754425000),(251,8892389116999288594608),(252,229264282435652),(256,72846562137745039782396073),(262,3615985226845528743991),(263,9445818464107210014893),(266,824258248416870548),(276,4427168890484478487884139451902799893477351470),(280,15385147566257502584885),(281,69823288358016634351583384),(284,107598013890386547947511829),(285,12765570287955625025562),(290,210012828319775),(295,13135135721761327120452),(296,102814538612760),(299,104576178997238185388007450),(301,16980025508),(305,855784545655709849),(306,8855446078258770772049),(307,12482764855),(313,819747501359177781),(337,6247289200000490015721345511735332),(339,9445746387818185621663),(340,13208922725544896036974),(343,6369414465592881451719680963493925),(345,1035947775290556499),(347,57491646398704556843010645620465221707),(350,210013633601583),(352,210014304657455),(354,36573142359167619555549221),(362,210019204644958),(364,69823288430074228389511320),(366,563010433809391707),(367,131953879056552),(370,1121528813870391509),(378,229253677752355),(380,13135613073079688339529),(381,229260322119787),(382,99514191913067),(383,810731503931039785),(384,11585118262331840045098),(385,873797844385079445),(388,138553499222109),(389,841837009003611811611706408985),(391,208915598319661),(393,544985588395778121),(402,8154433775210545561748),(403,210022425305150),(404,16107151469),(406,117110606307485),(408,7748752007702514537558450356060184),(409,9335137999113653026997),(415,569512871003840212754898788434),(416,1139509673045942312),(418,1486240109874995269),(419,831994842449487004186045874184),(420,1711436584387567645),(421,1720571877149917263),(422,9298240003519054299231),(423,954865387798429759),(424,563003835665784909),(425,14021128846213328314451),(428,7822234731155253559447),(429,873798943896707223),(430,14094393438491462467694),(431,8671014676764122529950),(432,102266796671027),(433,8302034753246813823129),(434,1080992561818746972),(436,138553499271261),(437,127558852468899),(440,8043591147641564397653),(441,1711436585461620813),(447,8781650092016235233475),(454,8560329682332012576933),(456,129206844031034),(457,1040444776372428953),(460,1585320401457225797),(466,16712081627),(469,8892344075504718577821),(473,77380144857966264375173321),(476,594249001847615632919595925564),(478,9445746397716005126303),(479,1657386792527847503),(480,208915598368813),(481,1324112719359836199),(484,954852741670437013),(485,215509514051643),(486,1711436585461571669),(487,837768498012176421),(488,1008921229187940551),(489,1860040527677186083),(490,851249056432504924),(491,1040445327000658083),(492,15384967409075583623204),(493,12544200348022960529433),(499,1878059875398467634),(500,126034501655466357584994332),(501,136905372639433),(504,7140240110045289805723028951760968),(505,6936790977129120153673),(506,210021686665271),(508,11363577186163292930067),(516,1085498367181136041),(517,1925178),(518,1697995614091690170),(520,37783396357874051482624025),(523,9445818464107209818285),(525,77380587593328782959149225),(527,1697925786579460155),(528,762600988545306953025147281458),(534,114856808255410536155144250),(535,1878047777616207907),(536,227054654545955),(537,1053968769125048378),(549,136904768757961),(551,16712081609),(552,102261695660090),(563,810733705035440277),(566,1085491219281576092),(567,8633760840166997958697),(572,11437526317883642535977),(578,481938492147515469),(580,299610809352771441897492545570),(591,13825925270),(592,6936790982076922478665),(593,139103053766828),(594,100616455348376),(597,123709890928812),(601,139103053717676),(602,1053952271551668296),(603,127005875265688),(605,8892344074954157187225),(613,3542202753600092225566),(616,15034212570),(617,210013029621815),(618,1711436585461620827),(622,120410751189076),(625,16711950420),(626,14094897792715554684959),(627,1585326998728319008),(628,1085491218006483097),(629,8634085149369223168093),(630,1603350194001715241),(637,14094708654722727190559),(638,5192910949640395843681501152805016),(647,1008905833139126424),(648,210014305083454),(650,563016479579480093),(661,4464593996081776746537),(662,1612349146919657510),(663,196819494158374),(664,1085491218946179253),(665,9187564044874708656182),(666,4868347817744526730097136465829973),(669,954873082366435352),(670,139103322218685),(681,1035928530884771999),(682,1135035764393869423),(683,881446859462953055844200333340),(688,8892344074404938490016),(694,1135039062929571936),(695,7343049350197241128486661276581930),(696,563009333156814868),(700,13577366650333441122352),(701,13577312605488443662409),(705,139104395952301),(712,37480832969676653955743772),(713,16913350765),(716,871582331471207837581767057492),(717,15533293540329473605652),(719,8892344074403931488409),(720,138554573168874),(721,4612194985665668710460),(723,138554371817629),(725,1630435021939368010),(731,1612347497383321641),(734,1008927826593300680),(735,11363577185613537116185),(738,132507192090782),(739,1085494515132055688),(741,1153060608667254971),(743,1058473471284469929),(744,195720250826797),(745,140754200305817),(746,563016479982395465),(748,508965587268436018),(749,6247190154822971281194417232568344),(751,107602220184906511168380982),(752,8855491124142595883056),(754,132506654990537),(757,1860040527677186101),(758,14094645568593681834025),(759,8080633281518480228505),(760,1135009372893577279),(761,4612231004015783723081),(762,1711436583984865309),(763,1085497267669508265),(764,136905372639385),(765,213862461562910),(776,237501088940082),(783,846776243869024354),(784,8117540287063193460908),(789,9187564039926034366633),(803,819754098428944425),(804,31132976170904537451110420),(806,123708883976353),(807,13356577748428912558122),(817,124835942883499305475727394),(825,213859441066002),(826,1603340847549161545),(827,216058464321554),(828,495226794768022015288283668530),(829,220457182003228),(830,224855362748446),(831,544986138151632969),(832,128658296258598),(833,1661881595122647120),(834,3615976216347537866802),(835,14500852278518685851676),(836,9445872508398558576800),(837,127007418933406),(838,54500619694764619603040166026785554456),(839,213310356422684),(840,563012082338586697),(841,217708402933788),(842,210014304608303),(843,222656205258780),(844,37782916783066031587999818),(845,213860246470686),(846,77380550470135612657893532),(847,217708537167902),(848,233103042428978),(849,231453774987314),(850,1135039062928752751),(851,1603350193397997645),(852,3252501),(854,3252503),(855,210014304690223),(856,131945355190313),(857,70126184012814281074090120),(858,12483739699),(859,7822320306145646018642),(860,4612231004014105788445),(861,3219739),(864,37782510954696409239478325),(865,196270409736286),(866,139103925256250),(867,3318049),(868,16108044399),(869,208915598680141),(870,544982289659535380),(871,22971509232241996432949276),(873,3252519),(875,4612194984565418975305),(877,7748821409414879239963415163658268),(878,3481897),(879,3186987),(880,3219755),(886,102767550005180365070360661),(887,140754200305865),(888,3449141),(889,139104932864153),(890,136903762026520),(891,544968543952085028),(892,3383607),(893,16980025381),(894,3449143),(895,9334867706711361863753),(896,3547447),(901,1711436583582212125),(902,3416379),(903,15772418143),(904,3383643),(905,229256563843149),(907,2877975834164675854366),(908,71334925378498971968291012),(909,1603340847884378153),(910,3416411),(911,544997684567212080),(912,16711950537),(913,3252549),(914,195719647174733),(915,117110606307481),(916,140754200305877),(917,3481929),(918,873797844787806359),(919,3187019),(920,3219787),(921,9445813933015496458400),(922,235231277369251942769885536290),(926,1085496718316200105),(928,93693817303195486557331478),(929,3449173),(930,100067638714425),(932,14697865325),(933,229254751731762),(934,3136315827835799674905),(936,117111680049321),(937,136904701452441),(939,2892123),(942,196819493969961),(943,3514721),(944,1697910392007295008),(946,544994935116857380),(947,3449189),(948,1085498367583641769),(949,1724947384008187989),(950,9445818464107210006697),(951,1878069771674017845),(952,1603343596931948585),(953,1008908583193346144),(954,3383659),(955,3416427),(957,3481963),(958,112162334122140),(959,136904701550793),(960,33854018603831621241389086),(962,12987232960764153913429),(964,202867143884836),(965,3481969),(966,99517077930132),(967,1711436584052023349),(968,8855491066420986871864),(970,127007418933417),(972,762626076966171254961583095862),(973,3136257265096450080786),(976,68727597834332),(977,65289853509024612403929224),(981,131957099831405),(983,563016481123041336),(984,1153045212282880153),(988,103366241099939),(990,1085491217872265376),(997,524947029663407551148345409590),(1083,127005875314751),(1090,874061837441627045458747236434),(1101,544989436484976690),(1103,4612194975768520573001),(1104,215509513912350),(1105,2877989338365145890834),(1106,210014103363639),(1107,544992186270965845),(1109,75264229467180991491211424),(1110,2804202360970796040210),(1111,13135613063733839470612),(1112,167680623869980),(1113,216059135492124),(1114,2878034374362090684444),(1116,93695551328666912121307177),(1118,3984978655114875707442),(1119,12544632746364417777715),(1120,3481959),(1121,3088693),(1122,66527030706212),(1123,26106159122),(1125,1630363545428901930),(1127,1603391426090852437),(1128,1630371791967707210),(1129,132507192058014),(1130,1630365194897940522),(1132,26374594578),(1134,9335137989766126370969),(1135,195720318345252),(1136,1603335349118509092),(1138,4464598508477295796265),(1140,15704383591),(1142,544997684231520312),(1143,16712081640),(1144,195718640336932),(1145,4464440851153048338457),(1146,544996034964029478),(1148,16980582632),(1149,195719982514212),(1150,8892344074404938457247),(1152,3088753),(1153,1139540463198109884),(1154,3383679),(1155,544987235918217271),(1156,4464494904794943995929),(1157,3416405),(1158,116556621914203),(1159,16980582616),(1160,12282355881),(1161,16980213949),(1162,27918278712),(1163,1153054008375845024),(1164,127005875314838),(1165,210013231210558),(1166,3416445),(1168,563016480049299512),(1169,15385147558010427162674),(1170,140754200354985),(1171,990910679573176515),(1172,14094708618988599263279),(1173,4464607518428148195369),(1174,1139540463198109877),(1175,1153054008510062752),(1176,1153060605579927712),(1177,25636233278),(1178,9335137998564702724284),(1179,68727597793340),(1180,3449209),(1181,990910679573176521),(1182,9445746396615688134809),(1183,139104396091548),(1184,3416421),(1185,66527836225592),(1186,3416373),(1187,25636249679),(1188,15704399981),(1189,1720433887635169342),(1190,113262516822174),(1191,1071984270166646953),(1192,12550856854),(1193,196820165517350),(1194,1139543211976859801),(1195,1153054008040349856),(1196,136904298897561),(1197,77380587593332631518388400),(1199,10182981076687983411221),(1200,4612194978517769429065),(1202,11363446581224343371796),(1203,1135039062929473620),(1204,230905831366748),(1208,12550840484),(1209,131952670105653),(1211,136355146301539),(1212,3137917),(1213,9298194909241751248990),(1216,8120942654),(1217,3407993),(1218,3121273),(1219,544982289659494420),(1220,66527702040612),(1221,1153054008510218409),(1222,199019188805706),(1223,16980025492),(1225,121510263562434),(1226,1080992565509857332),(1228,8560329682332281020552),(1231,9445872508951267614880),(1233,32342123319906909152313362),(1234,856686849419560108617013616683),(1235,3984960641266122113097),(1237,136355549888580),(1238,4612172463818167459913),(1239,210014305001551),(1240,1697907642758479892),(1241,208915598762076),(1242,1531274456948449300),(1245,196819762864166),(1246,11363460092572981239833),(1247,66527702081572),(1248,13135216819544397938756),(1249,4058725100662133579829),(1250,208915598762044),(1252,195720251088973),(1253,1085491217872322713),(1254,1711436585126076501),(1256,1603350193397932105),(1258,13577312605488510935113),(1259,25637150830),(1263,544994935116832809),(1264,210013230948383),(1265,3984938119419493163028),(1266,195720318378020),(1267,1080992566852051016),(1268,210014305083486),(1269,11364045560524539576356),(1270,8892393620595224207441),(1271,1531277205727518793),(1272,66527030820914),(1273,11363464596172608708628),(1274,126037194979183609986588754),(1275,227055728476210),(1277,2804179850670448672796),(1278,3449191),(1279,20871626814),(1280,12987016787982040137801),(1281,13208364209366475661353),(1282,93090424309049696622772249),(1284,9298212978621948969053),(1285,544994384287301682),(1286,563016481123303480),(1290,7969952806079697199240),(1291,208919893876844),(1292,563016481458847800),(1293,9298240005711365873700),(1294,1711436585461702748),(1295,3357681261968605069340),(1296,1720478423561011294),(1297,9445818463005818880111),(1298,2877899259225504448536),(1299,140754200436967),(1300,107603032030833776471711840),(1301,25637543998),(1304,1657393389933281360),(1306,1891580569482674205),(1307,16712081624),(1309,11363464597822077575204),(1310,1085498367583789254),(1312,15705358435),(1313,1531274456948449353),(1314,140754200436905),(1315,12282224793),(1317,139103322218668),(1318,131957302050973),(1319,1085491219281715381),(1320,1414163272303042586),(1321,1711436585461522509),(1322,127006345191593),(1323,107606351922296704683540516),(1325,8892402627797768020144),(1326,1139543209628106921),(1327,9298240000219713241181),(1328,66527836250203),(1329,210013902397534),(1330,563009333357953084),(1331,1711436585126076507),(1333,1053958868621434964),(1334,25390246441303527272054812),(1335,2804125800877313556508),(1336,1711436585126076493),(1337,9445818464106941358256),(1340,1878060424416108612),(1343,1053968770869878868),(1344,210013230915615),(1345,8892393620048757522607),(1348,1711436584387518493),(1349,14021128846211247677481),(1350,132507057873052),(1351,77380144799411771899748512),(1354,614091105568215151004823978184),(1357,208922913775676),(1358,89464975092337560468619289),(1359,13135135722857952739382),(1360,819747501359702073),(1361,14295670941),(1364,15034171487),(1365,104575551794423932041486355),(1366,1053968770064572488),(1367,1396148323836420118),(1368,152287461081116),(1369,98967321780281),(1371,132504977023134),(1372,1603350193733214249),(1373,1884259),(1374,126458065084500),(1375,1531274456545771597),(1376,199019188805674),(1377,1878054926186668085),(1378,14093744867360509378590),(1379,441404446032224311),(1382,1085498367583527078),(1384,1531292598890307604),(1385,1117021365884354671),(1386,206716306628649),(1387,2878034383708946268188),(1388,1711436583985127484),(1389,9445818460807668277424),(1390,114859537981652103437107245),(1391,181974275031068),(1392,1612347497383387177),(1394,544994385696899128),(1398,1878059874593038386),(1399,195717969240100),(1400,218259165700130),(1401,213860716535842),(1402,210013902397502),(1403,1720437186975195191),(1404,16712007905),(1405,11363739317399145783337),(1406,1720437187243630647),(1407,1085496718383702214),(1408,1531273906789957709),(1409,15033401439),(1412,104575662488404121520398365),(1415,900822185760301114),(1416,1711436583984922653),(1417,11363865416539444756521),(1418,16711950549),(1419,1387139475112747028),(1421,1917027),(1422,107603031922717144818294820),(1423,1720568578212331599),(1424,4464364296557258154004),(1425,127006143865001),(1428,2804202359321729925138),(1429,181974409265182),(1430,128654940856372),(1431,9445818463007429755053),(1432,72846304040963891955007624),(1434,544968544220520489),(1435,139100368937117),(1436,846776247292068002),(1437,4464548965033305374775),(1438,63477776516424547395729029021087006744),(1440,1139515721300426910),(1442,1135006073419169829),(1443,6936791017816621072532),(1445,66526963785790),(1447,544997684500004920),(1448,8892344074404938457248),(1452,4464553468634677575730),(1453,15906611389),(1456,139104932913353),(1457,954870333856481429),(1458,1035928530884771990),(1459,1139543212849496237),(1460,1044962119962255526),(1461,9445818464107210014889),(1462,114856217842503288603115616),(1464,1711436585126027349),(1465,9335137999664952705249),(1467,12147990681),(1468,195721459228708),(1470,66528037658660),(1471,25637544127),(1473,92365486776373),(1474,837759151493054619),(1475,4464548965035050205204),(1476,94569275646117),(1477,12147204133),(1478,12544200348022960726045),(1479,563010432735363132),(1480,1121528813400260667),(1481,210030746722351),(1482,12147204117),(1487,1711436585125765173),(1488,117110136406169),(1489,210013633912911),(1490,69521056871586679282237592),(1491,1585335794821455952),(1492,1396148323836420134),(1494,1135039062929260602),(1497,195720318345284),(1498,102265051635863),(1499,1080966173539803194),(1501,837761893560393765),(1503,123157786034344),(1505,8376912496917237589239450678476830),(1506,1121528814340202662),(1507,4058725100662133604402),(1508,33249076024624198285975602),(1509,1071984270166646959),(1511,563008783803654212),(1512,1135039062929211444),(1513,1008908583193346100),(1514,1711499814493986876),(1520,8892344075504450142361),(1521,8892402629997261234345),(1523,1053968768722395188),(1524,72846562340430114972893340),(1525,107212988154007),(1529,1153033666941026464),(1530,210568624447595),(1532,14966267966),(1533,114857251076368393546211388),(1534,4021732515179359797276),(1535,115456548321307236879417374),(1536,13691756725),(1538,1013427025690697876),(1540,8781695141206379913374),(1541,13825990839),(1542,15435964527),(1543,131957100691567),(1544,127558852468905),(1545,132506654793897),(1546,1697945576715042896),(1550,918833841128571028),(1552,112162334146713),(1556,1531343726248108100),(1558,9445746394416463519904),(1560,16712081577),(1561,29017651170518961557438492),(1562,195729177788484),(1563,66527634685988),(1564,15704498285),(1567,1080990364607684632),(1569,202872043053163),(1570,8892389100502520152220),(1574,16108011645),(1575,1080992567657357396),(1576,1720507014756221022),(1577,76168968220261088685293666),(1580,237712598388891330330897981468),(1582,139104932913321),(1586,1711499815500619836),(1587,13422469189),(1588,7379454280955094016037),(1589,13691691172),(1590,1053968770869780564),(1591,1053968767917088808),(1593,106663500767381),(1595,594271671346753880898440675381),(1596,1116992771199557683),(1597,544982289659494429),(1600,102265185853589),(1601,959378882963988629),(1602,959373385405841557),(1603,16913400038),(1604,8892402629996791333040),(1605,138554573144173),(1606,14094393464880010543198),(1608,8855491099960051826794),(1609,9335137999664952508592),(1613,954862088324022309),(1615,16711950489),(1618,9298239993616536404052),(1619,9445809449759787311264),(1622,860289795624386711),(1634,70126220865768382243831944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2438535 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36c13b89090155 0x87c02888910fba 0x23c4a2891d052e 0xa5c5ea40518ede) (w 0x1dbc06d8873123a 0xb407782ae80c3 0x27140d580470166 0x19ec35f870d043e)) (q (w 0x190c1d186970dca 0x24745cf81c5052e 0xafc059402d805e 0x409082870516) (w 0x14643a580db005a 0x1c3410f867b0d7e 0x190c1d1802f038a 0x648e8b9f052e))) (q (q (w 0xae410c803f10c1 0x31406782890fda 0x190c0308001091a 0x1c3448e8297043e) (w 0xae434e400180a2 0x21fc144866f0236 0x9fc05e848d018a 0xa5c31d821f045e)) (q (w 0x23c3b788910e1a 0x1d2c20e895e807f 0x50428c827d047e 0x2344a2821f0576) (w 0xfc33d87070d56 0xe8c0e280510002 0x24745cf82970c86 0xb43a54047805e)))) (q (q (q (w 0x1a4c10f8519017e 0x190c1d1802f038a 0x48448e8b9f052e 0x190c01f80470602) (w 0xbc386891d052e 0x24ea000c00100a2 0x260a016c02b0956 0x1714644402f8002)) (q (w 0x81a01fc11509ea 0x46c50a40478d2a 0x11d420789b080a3 0xc7c21a40618c2a) (w 0x2ae2078884811f 0x3012059c99f16a1 0x2f60378ba1029a 0x11cc1db8a23171d))) (q (q (w 0x3163b08614817f 0x5cc52a854916d1 0x106c2ce8912819f 0x129c2b040db8bee) (w 0x50e2478abe8243 0x206a0a3c961102d 0x153c5b5414d914a 0x20ec56c882e82e3)) (q (w 0xa0c32c41999056 0x242c05841ab88ca 0x2c635d840f0e3a 0x11a417b89b306f9) (w 0x7c06680c30852 0x242c45087310162 0x71c23e840f0e3a 0x1e7c48e8b7115b2))))) (q (q (q (q (w 0x7e26384c90c2e 0x2c652388d31811 0x1402028c44300a1 0xc8c21d40fd81fa) (w 0x32e22380ca8373 0x1fb20e2c11b0b3d 0x1d2431f41fb8012 0x2cc3444243923a)) (q (w 0x2ce08d80090cce 0xbac0a8810709ad 0x113408d866f17c2 0x9f65bc882084d3) (w 0x241438889e9056d 0x161c34c863f0f5a 0x206a141c47d081e 0x7ee0fd828784de))) (q (q (w 0x2d42059c44d0165 0x113408d84050976 0xa2e15d8ac48513 0x241422d82251252) (w 0x185c3ce882d0df2 0xa4c35a80f28527 0x1e7448286f90c6e 0x136440d81fb0c2e)) (q (w 0x219c1e6886a8527 0x1e7c48e884f10be 0x9461042978c2e 0x46c0fd829716a2) (w 0x113460087270526 0x218c5728864804b 0xe41ef83b30c6a 0x7ec15282eb0596)))) (q (q (q (w 0x140425f893d076e 0x941ff811b089a 0x21aa144c2890166 0xa2413482911242) (w 0x24f4239829303f6 0x9a6059802507fe 0x1ccc30b82a50819 0x46c0fd800904d2)) (q (w 0x2cc01280290526 0x30c00f823a84d3 0x217c4338bfd0582 0x21ac31f884f1242) (w 0x24143cf871d123a 0x103413f86170f3a 0x8bc23984a70c2e 0xe3c149881b03f6))) (q (q (w 0x9a433780b3004a 0x24141528a20803f 0x86c30b879d081a 0x7c1b184bf006e) (w 0xa41ff82690cde 0x46c14980b3004a 0x308200fc1fb0012 0x96223806f0372)) (q (w 0xba414882a50331 0x19c448386590572 0x241c41640378c26 0xdc31880b39552) (w 0x1e7c3ce891d120a 0x21c201bcaa90c2e 0x73c31a846513d2 0xa3c31880a90176)))))) (q (q (q (q (q (w 0x1c7448282c903de 0x1e7c3ce82a50436 0x63c30b80b3006e 0x7ec004808d004a) (w 0x9600f8aa91036 0x2cc01b81cd12e1 0x7ec01282ad0e4e 0xcc2012c01f1036)) (q (w 0x21b201bc1ed146a 0x21ac01b8853007a 0x24143af86590586 0x1e7c3ce87a71272) (w 0xde55480bb0c32 0x20bc41587851061 0x196415c86311262 0x1e743d389050ebe))) (q (q (w 0xdc3328619120e 0x940658aa9011a 0x9600f881b03f6 0x1f43a040378c5e) (w 0x21ac491841300fe 0x1a7c45086ad0fda 0x1e9c3af879f163e 0x241437c892901e6)) (q (w 0x1f643086190f3a 0x18643cf890b117e 0xa94321883a80ff 0x1f4112807f0522) (w 0x18643cf891d109e 0x2404680370612 0x7e00f881b03f6 0x7c2f782ad0e4d)))) (q (q (q (w 0x31e441c401f804a 0x9742e98006804b 0x10fc310400784c2 0x30e450640378956) (w 0x1fe2d483d480fb 0x2a63f981830fed 0x119423184d30225 0x2ce3a787b30f82)) (q (w 0x25606480590129 0x70205dc247033d 0x12c43a840c981a2 0x19e15880670ca2) (w 0x194425982170315 0x1a0c4ea4113927e 0x321421c419987da 0x32142a98bea8373))) (q (q (w 0x4740c981c8839f 0x64e005825b0cc2 0x72625f84711551 0x240a0f7c0f905cd) (w 0x1d5c06941fb9226 0x9b445c421b9612 0xa26296886484d3 0x23e2147c0d705bd)) (q (w 0x2e5432141938326 0xa5e31a8c388527 0xe2152c5b11141 0x32241fe8403054e) (w 0x5d42e98ba4854f 0xdb20bac6690336 0x27ca157c33907f6 0x9d459042b78522))))) (q (q (q (q (w 0xb2623981008587 0x15602a805d1159 0x177202ec6e11141 0x219c43286c91886) (w 0xdec14883b88597 0x20fc07c857b05ce 0x116c032877f17d6 0xbcc43383bf1552)) (q (w 0x35c082826480cb 0x97c0bb872d00ca 0xf2c15c873104ba 0xefc518814d0a22) (w 0xbec10187870f7e 0x1b242c3813d0596 0x2aa400688650a0e 0x37c433818310c6))) (q (q (w 0x2aa2032c70f1552 0x92a032c065074a 0x37e0158c0101c2 0x20ea096c12d02f9) (w 0xc6c291414d8c6a 0x996463852282fb 0xa3c024c6330091 0x11844c6428f8c6e)) (q (w 0x1bba165c77513ee 0x22b2171c86b0cbe 0x8ac1bc83750346 0x1dd44fb85670ad2) (w 0x196c26488a085e7 0xa1611682850cee 0xf2c45084c9178d 0x22cc23f83da85ef)))) (q (q (q (w 0xa144fb873f05ee 0xdd40d281a70346 0x159c2b4837706f2 0x8b402c82f28347) (w 0x1cc45e89e30ec6 0x103c4068b2d132a 0x1fd42bb88bc80e7 0x219c039821f0e9a)) (q (w 0x2c31686c9081e 0x4a20d2c62f10be 0x2494520807300b6 0x1b2432f8317034a) (w 0x217c207800b0c5a 0x1dec0d140738c5e 0x21141f386a10f7e 0x141c33c840f124a))) (q (q (w 0x200442384b5043e 0x1b2432f80731092 0x217c207800b0c5a 0x87c2ec40738c5e) (w 0x1f243ed87dd0a76 0x1bcc005840f00e6 0x213c317885f0c5a 0x1ce32f8729105a)) (q (w 0x20fc58d83f3109d 0x1cc58a82b1031e 0x21ac171862f0c5a 0x21aa039c86b0c62) (w 0x39c3f441298c62 0x68e14d8ad681cf 0x1efc48e84d510cd 0x18d426082d4834b))))))) (q (q (q (q (q (q (w 0x30c40d286550d92 0x696430885f0982 0x206c26985870ed5 0x20b40328c3110ce) (w 0x69643081a50c6e 0x69e430848706c9 0x35c142c635177d 0x106403281d3034e)) (q (w 0xa0c43341a5834a 0x69e06a885f0982 0x69a16ac6350201 0x6960d28861089e) (w 0x218424382430f7d 0xd744528146834f 0x69c0e986330d92 0x121c06a8637105a))) (q (q (w 0x1bb20a3c1a510c2 0x1efc3a1891d09aa 0x1d0c05941a78f82 0x103c24386ed1046) (w 0x18d413340b38982 0x1edc3af8a01102e 0x69c32c80b309aa 0x121c11781d306ca)) (q (w 0xa0c37640b38982 0x90e26087b30e86 0x208c39f8a811785 0x157412184d50dda) (w 0x103c24381a706ca 0x15ca0d3c5270982 0x7c4076817b0262 0x30c42e181370bfe)))) (q (q (q (w 0x14fc31f81010aea 0x30c414240ed8cd6 0x5ee52188168263 0x158c34f82290d45) (w 0x19640f68bc3078e 0x5ec54084d305ba 0x1c4423181311872 0x1ecc3d68743120a)) (q (w 0x2cc0d385d701da 0x103c0d284870a4e 0x21840a3885f0982 0x18d45218aac8167) (w 0x134c4168655090e 0xb52076c8610982 0x20b407687430f66 0x2184260848709a6))) (q (q (w 0x2b1c10e82a081db 0x1a5c28287150d46 0x30c0e38a43108a 0x190c2318465072e) (w 0x1d0c48e871d0c7e 0x121c07687c10f7e 0x30e43084c1081e 0x7b423280ef1141)) (q (w 0x241438888b30cb2 0x28d4010858d0b1e 0x14144d6873f0e86 0x30c40b881f02f6) (w 0x217c20784c10166 0x6944308487028e 0x200402d87ce8167 0x3b660686548187))))) (q (q (q (q (w 0x1efc2cd891d0525 0x218431d84870f82 0x219a098c41901aa 0x3b6032813101da) (w 0x4c615c835904bd 0x2e9a0a3c659096e 0xcec1f083e30156 0xd6c42f84d10716)) (q (w 0x9741c981770c66 0xae42d486c904be 0x21840a386590caa 0x35c07680b300ca) (w 0x1eaa0a3c4190c76 0x92c02780890c66 0x247431f86430522 0x51c3e087bf0e86))) (q (q (w 0x214430863b090e 0x14da044c0b301da 0x26c19d808300fe 0x20b44a8839306b6) (w 0x5dc3138455027a 0x121c032808504ba 0x2cc20c88610112 0x219c2c3837080ff)) (q (w 0x22403f8753051e 0x18d416f407f8832 0x4140598089010a 0xb7a03fc07f0a8a) (w 0x2cc0448085058e 0x1c5a03fcc4d00fe 0x118c23280ef078e 0x1c4432c865503da)))) (q (q (q (w 0x166c3d94083920a 0x934148804f15b2 0x35442f863b0492 0x106403f88ef0a7e) (w 0x108c28b863e8113 0x1efc3a1891d13ea 0x97415c86590f82 0x42c4ab8089025a)) (q (w 0x18ec24380ab09c2 0x103c2a58c310cd6 0x14fc06a885f0982 0x218403f80b311de) (w 0x20c3d682d48113 0x1304044813d105a 0x14fc06a885f081e 0x218424388ef1862))) (q (q (w 0x1fe03f80b304a6 0x16fa041c63506c9 0x1f4c3f6881b0282 0x11f443389690de2) (w 0x1c8403f408990be 0x241445287988137 0x2ae3d987ad0de2 0x1fc3368a2701a9)) (q (w 0x14a45e2833e8167 0x16a43cc8ba902aa 0x2ac37886fd0d46 0xd84416809b0f66) (w 0x146436c81888157 0x1a5c34289230dd6 0xa642c683170022 0x20043e487e30536)))))) (q (q (q (q (q (w 0x2ac3c7864316e2 0x26c2eb882d06c2 0x2ae42f847d081e 0x3b629f85c303e9) (w 0x19b40768505067d 0x404207809b0c56 0x217c5b8857508fa 0x280a082c07f0166)) (q (w 0x3cc073833f0aae 0x1d8c39f88c10e02 0x27dc35086110f82 0x1c2c3e5821d0d46) (w 0x2544fd41478832 0x1f243f1858d0022 0x41407681471002 0x2dc456c8575038e))) (q (q (w 0x11f4207866d0202 0x2cc055827f10be 0x25604d807f0c56 0x2384055c13f0615) (w 0x89c40087c90fc6 0x106435187cb043a 0x3b620787430ece 0x1f8c28580ab03d5)) (q (w 0x2ae23e88010f92 0x39c0a085bf0fa5 0x2ac20784190f96 0x1d9c3a186f101da) (w 0x1fc31580950f66 0x256059885f0136 0x25432382730fc5 0x25604d807f0c56)))) (q (q (q (w 0x222052c09b0149 0x20144b9882d0c6e 0x24946434089812a 0x19b431d80950112) (w 0x1fc33685d300fe 0x25664f807e8113 0x1d0c3d9878f0815 0x16c2b8817f1872)) (q (w 0x30fc5e8840f08fa 0x18ec024808510be 0x26c04a80890832 0x22644f8c768093) (w 0x11f4207889f101d 0x12404a809b0112 0x22642f847d081e 0x212406185870ae1))) (q (q (w 0x26c04a885f0112 0x22431b82de8113 0x22605980498092 0x19a452280950149) (w 0x217c207804900fe 0x4e442240498112 0xc5c02980590fd2 0x108c29d83110632)) (q (w 0x15c43d987670e86 0x11f4207841916e2 0x205c113879a8113 0x163c02980590d46) (w 0x108c29d8517062e 0x26c20c8743084a 0x25642f847d081e 0x29627b840317e5))))) (q (q (q (q (w 0x29430285750111 0x291404d8a370422 0x35442f86690ba6 0x2ae024807f0336) (w 0x9743d989fd0551 0x17140fe81ff0202 0x11f401980ab0b52 0x29140cd80d510be)) (q (w 0xd62019c07f0cd2 0x5d40968261000e 0x19a42e98a450336 0x12fc2fe88aa800f) (w 0x46407081ab05e2 0x19a431a83c9105a 0x28ac64440ab8522 0x85c29880a50572))) (q (q (w 0x2ac59c40a58052 0x2b6414880a50496 0x2543a787b30f82 0x1c04485751872) (w 0x26c0198623146e 0x103c33485d3148a 0x66c06a885f08fa 0x1e20c804900fe)) (q (w 0x229440d89d70465 0x3544928c9f0f82 0x20b4024807f0cda 0xd72019c4190c6e) (w 0x1c62044c8a5018e 0x22416c838107ee 0x300432087ad120a 0x2c7409a82490522)))) (q (q (q (w 0x30e42d080330ece 0x327c003809b0c76 0x3544928af901ee 0x20b4024807f0cda) (w 0x18cc36484190c6e 0x319c6144033800e 0x2dc2024c7b30e86 0x217c23e80490652)) (q (w 0x1e04d80070066 0xce406805b0fb5 0x128a024c359093d 0x1fe33280b5041e) (w 0x220c42b88a710e1 0x160c03684388113 0x46c25484430242 0x25610c87b080db))) (q (q (w 0x2f9c04a89df18dd 0x7ec2ba8a4112aa 0x2c56986651226 0x144c02a409b981e) (w 0x2bec0918c6d10ca 0x25145618a3b047e 0x87c13a861b0f3e 0x864219818f18de)) (q (w 0xa4415580b517ce 0x19445b9892d1926 0x26c1c7859d0806 0x2c56986650b52) (w 0x2d9a04dcc0f00da 0x16a404d8a4b09de 0x2d9c525409b981e 0x2ae2028b51014b)))))))) (q (q (q (q (q (q (q (w 0x303c059c665133d 0x290433a40c38236 0x30c2b081fb0aea 0x2ab430c879f1282) (w 0x16a408d809b0156 0x2ae607800b15a6 0x29044ef8b771019 0x244c01586510aea)) (q (w 0x10ca061c5830cca 0xac41558be7003a 0x604061859d0ca2 0x303c0058ad30cca) (w 0x2d45a588708187 0x237415c891314e6 0x30c6378219125e 0x2b4c04c86650b52))) (q (q (w 0x1582061cc0f0016 0x2e0c04c811b0136 0xac41558be70866 0x303c332859d0ca2) (w 0x2f9c13a80aa8137 0x2544aa8a7f18de 0x45c15a80c300da 0x2c5698665127e)) (q (w 0x2ae43185b5181e 0x30c2608c150c29 0xf8c20188710132 0x8645b58605016a) (w 0x2ac32889130136 0x19942d488630b6a 0x26e607800b15a6 0x324c04c82191705)))) (q (q (q (w 0x2f9c1d784ad0866 0x16a415889130556 0x1222055c64b181e 0x2242e8842f07b2) (w 0x31bc5f382750282 0x29fc30a879f1282 0x303c0058ad30132 0x103c2da88708113)) (q (w 0x92c02784250566 0x18543cf890b0112 0x1fc23984b114fe 0x26c05585a90c96) (w 0x226607800b15a6 0x2d606f872701b1 0x2f9c00e86310865 0x192c03f8089016a))) (q (q (w 0x2c04d80ab0b52 0x42c062401d981e 0x86430282f107c6 0x19942d48099003a) (w 0x11cc607800b15a6 0x7604d80ab0c96 0x26c00e811b133d 0x14c200ecc0f0cca)) (q (w 0x1fe20183fd1816 0x1d7c3ce890501d1 0x11ec23140898f4e 0xc4375409986ea) (w 0x26e31a88828063 0xd54015838307c1 0x2a342e285ff082e 0x4644a680808157))))) (q (q (q (q (w 0x2dc600891701f6 0x2061fe84030cde 0x190c36d839d17f9 0x1f0451a84df0c7e) (w 0x243a05ac75b0f66 0x7dc3a840c388aa 0x2c7c38b40c58432 0x31e3d3875f0112)) (q (w 0x17e2138c7b00bd 0x36608f822704a9 0x190206fc2191395 0x39e29080e1846e) (w 0x3a6282834b0181 0x110c0908c010e4d 0x249c0dc40ed8236 0x143c07c849e81ef))) (q (q (w 0x2a3207ccc0b05ce 0xdea082c2a70232 0x144c1ca83c515be 0x1c5a085c5690ad6) (w 0x2bd4531811f81ea 0x16dc286834b15c2 0x48e10e89288243 0x4b63378a8f03f5)) (q (w 0x7fc08383df0071 0x12bc08c82ed09fe 0x19bc2ce893f1226 0x6e209cc5e70bd2) (w 0xf04060408f811e 0x161414c87ae828f 0x2474482807682eb 0x1203bc79f0f3a)))) (q (q (q (w 0x1aa402f40058446 0x261a02fc6930f36 0x29c20bdc60b0a36 0xc2b7417f89ce) (w 0x213a092c163024a 0x66e4358163800e 0x1c4b341a58c62 0x1b0c27641a790d6)) (q (w 0x7ae58a81a48357 0x7c623b84c106c9 0x218441f86d710cd 0xa5c0e9877f10be) (w 0x20a0fac1eb034a 0x217c1a6856d08ee 0x20e0fa81eb0c76 0x94c04186350a65))) (q (q (w 0x20e31b8129034a 0x141c0f5c2cb0ec5 0xda408041ab8356 0x19543df891d001a) (w 0x18c0328c310d92 0x151c31a8c5d10d6 0xda450e400d834a 0x1efc48e886510ce)) (q (w 0x21ac03286c90caa 0x18dc42f41f58c6a 0x89e5fa886a841f 0x21ec1138aa90ca9) (w 0x18dc42f8c3905ba 0x21ac31a81d30d92 0x89e0d28b150c62 0xc1c3fa8b13086d)))))) (q (q (q (q (q (w 0x18fc239824f0462 0x1efc3b386f1123a 0x8a610e84190f82 0x1fb443381eb0ee1) (w 0x8a432a8b1b10ca 0x7ae402885f043a 0x25640d2422984e6 0x8a432387e28467)) (q (w 0x20c40d823303d6 0x110426c8227001a 0x69417286c900e6 0x6aa0d2c6370c6a) (w 0x20243f88a29043a 0x21ac0f8887b10fa 0x34041881b0c62 0x83c31a81a5044e))) (q (q (w 0x6ac00583688357 0x20120f5c45b034a 0x19f43c185c109da 0x2a040f687ed163e) (w 0x20c40d84c105ba 0x1d9c2eb800d0a4e 0x1d7c3d689050f66 0x21ac0f5863f0f6e)) (q (w 0x7c611381ab0016 0x21ec40484ed0fe1 0x340f8800b10d6 0x18fc3d98767034a) (w 0x6ac005886b03d6 0x361078635044e 0x3431a8c390251 0x1c603881f4801b)))) (q (q (q (w 0x16aa02ec05d0351 0x1c271412988c2 0x58c03941a580e6 0x6a6394884e82c7) (w 0x18d43188c3100e1 0x5743404071834a 0x21ac03288630fda 0x340d280710c62)) (q (w 0x36041881b0c6a 0x2efa038c63310bd 0x18bc42f4083801a 0x2d920d5c40f034b) (w 0x2c0a0e7c78d039e 0x243c64341eb80ca 0x7c63bf844507d6 0x20fa0fac0730279))) (q (q (w 0x2d840cd41f183e2 0x30c447c81a6844f 0x35a114c2270aa2 0x7d206bc229089e) (w 0x20b42a581a70c76 0x69e11380d7001a 0x20b40d3844b0279 0x7c411480d7001a)) (q (w 0x16bc022865481af 0x217c04b847502d2 0x210c00588490c5e 0x20f4003886b00e6) (w 0x92a022c1f101ae 0x1a2422a809d813a 0xac402288450a8e 0x1cc33088f90c4a))))) (q (q (q (q (w 0x20f4003886b0016 0x4f2022c1f101ae 0x1c039886b18ba 0x35c02281f1107a) (w 0x270a0d3c00d105a 0x69c42285af0a0a 0x5a404b80451002 0x2c317884910be)) (q (w 0x20f4003886b00e6 0x3441681f101ae 0x1d645008866808b 0x21ac0058a431216) (w 0x13040228475000e 0x1c039886110be 0x218204bc8610352 0x201204bc0970cda))) (q (q (w 0x20b443383ed0d82 0x11dc2608045001a 0x21ac5c8809710be 0x25c26c800d105a) (w 0x219c087886481af 0x130462887c30f16 0x2c31686c910be 0x35406b8045012e)) (q (w 0x1efc0008804812f 0x194006882d09a6 0x3458a8bbe81ab 0x43e3c489d481af) (w 0x21aa0b4c18b0ca1 0x3174031881b01aa 0x25c06b8547010a 0x2160e9809680c7)))) (q (q (q (w 0x1942cc89e909b9 0x216400087590f7e 0x20b443580071006 0x18c0228343001a) (w 0x317404140d5810a 0x762041c0d5012e 0x2143368097124a 0x20c0398063000e)) (q (w 0x1d7c0864063801a 0x22cc32c88a10f8a 0x3441683490322 0x19640698ad680e7) (w 0x1eb43db89050ebe 0x274455c875d00e6 0x8405a876713fa 0x1141a180c28043))) (q (q (w 0x58c427800710d6 0x1c04e8688800f 0x66c158890f0cc2 0x11d429a400780c6) (w 0x151c1f9850510f2 0x63c4278aa9000e 0x18bc47c82b110be 0x18c02283430336)) (q (w 0x2c0cd400782c6 0xcbc2974007800e 0x129434781550ce6 0x2ae44e8822b045a) (w 0x1d9c4fe86a3039e 0x2b1c05a821b1036 0xda437a87ed1576 0x8bc006882d10c2))))))) (q (q (q (q (q (q (w 0x1142fc866b148a 0x2c54005886b00ca 0x18c0e9885f146e 0x1ce0e98863000e) (w 0xda437a80210fd9 0x1cc305886310c2 0x114006882d10be 0x74c3358a45045e)) (q (w 0x2c54005886b00ca 0x860318a37000e 0x21ac00386330a65 0x9a2010c0210016) (w 0x2c435806513fe 0x20b401082bb162a 0x1f4c3078007001a 0x29143f680070bf2))) (q (q (w 0x74c431400b8cd6 0x9b455d81b680cb 0x3441682bb03a6 0x84032815d0016) (w 0x1c2fc87d28017 0x8400587ec8043 0x64a005c66b148a 0x860318007162a)) (q (w 0x1960038b1503d5 0x218415d83ed0bc1 0x84101881b10ce 0x34416862d023a) (w 0x18c0038b15008a 0x2c643400d8016 0x234293800d0043 0x1bd44878020801b)))) (q (q (q (w 0x218c2938007001a 0x168c5c5810e801b 0xfb403185ad0a0e 0x18bc4358587008a) (w 0x21aa010c63310ca 0x19543df888b05f6 0x2c31780630d92 0x86319802100ca)) (q (w 0x1b2443d8bf50ca9 0x18bc43580210c66 0x1c032800b162a 0x2c54430402180c6) (w 0x322c16e4073800e 0x8442f866110d6 0x20e039800b0d92 0x1d40058b1503b5))) (q (q (w 0x1e0318007001a 0x322c23b819910cd 0x217c032800710d6 0x1cc00586c90042) (w 0x20c4928083008a 0x1a444334007801a 0x217c005804500e6 0x1c316886b0042)) (q (w 0x109402c879a800f 0xb44100400b8846 0x277c406400d835a 0x1e7c3bb85690fea) (w 0x21a2010ca410c2e 0xeac0554045800e 0x6e2031c3fd09f2 0x1562032cc85064a))))) (q (q (q (q (w 0x1c2ad4073800e 0x20e003881080eb 0x115a042c00710b5 0x1c22c4097800e) (w 0x2ae0038894813b 0x2092061c0071121 0x1c44640d3800e 0x35e003887e81ab)) (q (w 0x114a086c0070ff1 0x1c4d5410f800e 0x5760038a94823b 0x13f2071c00701c5) (w 0x1c4bb4163800e 0x1e00380248317 0x96449897b0155 0x1da20c7c47110bd))) (q (q (w 0x1d14022419191a6 0x36e33380da8327 0xeca06ecb5b01b9 0x150415741998b92) (w 0x69e60583928337 0x262026c5490099 0x10fc0164099881e 0x6a662980aa805b)) (q (w 0x212055ca1b0155 0x150405841ad994a 0x68e14c81a28163 0x48a0dbc63b17f5) (w 0xebc05f412384d6 0x6e61c0885e817f 0x217a0e7c49510bd 0x126442f41d3892e)))) (q (q (q (w 0x76e24d885e83b3 0x217a0f5c4cd10bd 0xe1442f41f1899e 0x80624e885e83eb) (w 0x18e2101c38910bd 0x1834210421b88b6 0x8a611085da844f 0x1f82023c0470415)) (q (w 0x82e13b882d0002 0x864488864d05dd 0x8ce53588588457 0x2f2211bc6311059) (w 0x19942e5423f800e 0x9862fd86568487 0x2d2133c9331141 0x79402e42698982))) (q (q (w 0xff40f584fe80bb 0x15c458818884d7 0x9b608a88d280af 0x9ce1b683dd0d65) (w 0x9d60e981db0055 0x198a141c20f1059 0x26d40ec428587a6 0x9dc3e941d988e6)) (q (w 0x292c281428f808a 0x172402642938cce 0x153c10c81fd0146 0x49c096404d81fe) (w 0x14f420181510366 0x244c15a82ab127e 0x2fe427f40a38cde 0x185448089d481ff)))))) (q (q (q (q (q (w 0x84c0eb87b0824f 0x29bc0df8640825b 0x1e7c246848b123a 0x185438f85b30f42) (w 0x14920fec3ed024e 0xc54373850b028a 0x6fc537804713a2 0x16941d88292828b)) (q (w 0x39a096c667025a 0x1682073c941123a 0x81a096c11b025a 0x38429242078b66) (w 0x1b3a070c941123a 0x147c292850b0386 0x19544f684de8427 0x13602681708527))) (q (q (w 0xb0454082a50ca9 0xa5e2d982a482e3 0x10d2141c0010505 0x6ca150c443185a) (w 0x54416986510b7a 0x13a2152c66505ae 0x28e08d80df0146 0x180c20083af01c5)) (q (w 0x8643b685430cde 0x1ee464242a78642 0x65c2a780188553 0xfc1784195832a) (w 0x9d460082170b2e 0xb6c5f4403f83a6 0xc9c43341978232 0x199c08d82a0855f)))) (q (q (q (w 0x8fc41642a18962 0x5ac252423f81a6 0xb2e04e80f70567 0x2622168c3331269) (w 0x246c43042d99482 0x1954260886085b7 0x17602e88d485bf 0x2082002c2210009)) (q (w 0xb8e40b88230bbe 0x16b41df80f500b9 0x2c0202ec9e90a22 0x7c401c42e5881e) (w 0x24142e8805c85cf 0x25043bb82f50f16 0x1763cf87a50f3a 0x14aa176c94910cd))) (q (q (w 0x141c42b42f1881e 0xc064948bfe85ef 0x152011c0590045 0x76421181b50622) (w 0x2e3202cc4731496 0x1a3a0ecc40f08fe 0x764172830b8ba2 0x1b7c0f188ca8637)) (q (w 0xc6c11189bb1346 0x10bc46085d103b2 0x250448587770e96 0x103c30d879f0f4a) (w 0x7643cd41e38b6a 0x250448585d10a46 0x282c3cf82210446 0x50420785070c36))))) (q (q (q (q (w 0x1e6c0f4852283b3 0xbcc3b141e98446 0x269c28f822d08fe 0x103c28688bd062e) (w 0xc2e4e4830a85e7 0xfc209fc13f0a41 0x1e7c485847513de 0x4fa18dc7a70ebe)) (q (w 0x30da09fc5070b02 0x88c3cd8427046a 0x141c2178af30e96 0x250418585d11216) (w 0x1540bd8240846b 0x5ee57e881a80ab 0xc2e30e879d120a 0x2a84433882d10ca))) (q (q (w 0x18c415880670e4e 0x20b218fc62d0cce 0x219c43281930616 0xc2e318862d063e) (w 0xac449685750c3d 0x18b41858a410952 0x218c57b882c863f 0x1e74482881b10ce)) (q (w 0x18c418f81930c36 0x1d41c6430b8616 0xdc16c825b00ce 0x96c2ba813503aa) (w 0x18b433384a9125a 0x2eec5be40378616 0x2462033c9731922 0x7e4183843d08ce)))) (q (q (q (w 0x110c09641d58f3e 0x752096ca4d03aa 0x19440fd82b50542 0x18b44028067025a) (w 0xc2c33384a90c62 0x19e30a8867006e 0x241432a812910c9 0x1e7c3ce89f10eee)) (q (w 0x303c4168615043e 0xdc0338a41100a 0xde0d2862d0c62 0x250442788cf10c9) (w 0xdc43386150f3e 0x5ec43240678c5a 0x20b430a879d120a 0x4a6316863110ce))) (q (q (w 0x13d44c9833906cd 0xd64496849f09e2 0xf245b18017031a 0x33c0f981190236) (w 0x19c094898f04b6 0x19e01b86670562 0x874096cb1b13e1 0x6944278805081e)) (q (w 0x5ee03380371036 0x1abc37c80f30515 0x75630c879d120a 0x5ea0fcc40f109d) (w 0x27ac328417b8c5a 0x1720fdc5750a3a 0x8cc40185070bd6 0x172119c79d10ae))))))))) (q (q (q (q (q (q (q (q (w 0x15d44ef405d8aee 0xaac59186510fea 0x183410f805d106a 0x162096c615025a) (w 0x47448582f50632 0x4b430a879f0466 0x199c0d281f9100a 0xdc033817b10ce)) (q (w 0x7ec29040678c5a 0xbb446f8862823b 0x4d430a879f1282 0x1b12096c06704b6) (w 0x1763cf8ac300ba 0x290402e81f90349 0x4b44338615100a 0xde3168067006e))) (q (q (w 0x17642b834f0a21 0x19e01986cd108d 0x22ba096c2ff0fd9 0x6f20bdc8470066) (w 0x15dc4d784c1024e 0x27a42d6898d169e 0x1e7c3bb87f10fea 0x49e30b879d120a)) (q (w 0x21820dec2810a21 0x21dc1574233806e 0xa2e30a879d120a 0x1cdc432812512a5) (w 0x1a7c33e88630da6 0x241435789e1135e 0x1e943ce87771182 0x290430a8a610f3e)))) (q (q (q (w 0x4f40c0828b181e 0x4a41298037046e 0x219201bc2330c5a 0x96c09a862d16fa) (w 0x29a01bc867006e 0xdba053c11700d6 0xb3c1774125887e 0x90c4194129822a)) (q (w 0x10bc2f5805903c6 0x242c172879d081e 0x287a02cc61b0f3e 0x244c11e838f0276) (w 0xdc022413b8522 0x21844748a6083c7 0x304c0d2804510c6 0x186a119c1e30c5a))) (q (q (w 0xa2446087a5051e 0x54c0ca815511d2 0xb420a9c2b3100a 0x54c431423d8562) (w 0x12a40368583047a 0x8643168c130466 0x29720a9c04503c6 0x8e2121c2ab058e)) (q (w 0x17ac02c86490ec6 0x16437f880480b3 0x20b441f82f30aea 0x7e4520824310ca) (w 0x8cc06d81a5109e 0x11431681e31826 0x1bfc033405982a6 0x16400e85b5155a))))) (q (q (q (q (w 0x69442781f91482 0x78c609823301b6 0x218c0a980450c5a 0x5a200ec1e31826) (w 0x153c4ad804d1226 0x24fc15282190cca 0x262c59b863101f6 0x13633282b1122e)) (q (w 0x16641089071069 0x218440d8b3b1059 0x78c0268193008a 0x13631881a5003a) (w 0x45449f81b31681 0x245c4c58b370102 0x218a033c6650562 0x24d40af8139159a))) (q (q (w 0x2bb40fc894b0276 0x1ec0aa8043034a 0x17444de8ba9155e 0x25143a589050df2) (w 0x186c3cf879d1282 0x2c6c40287d30576 0xd8440d8865105a 0x19c0c9862d008a)) (q (w 0x13406d80a30032 0x76318801d03c6 0x1c5c30780ef08d5 0x24142bf891b0546) (w 0x16e42af89450e3a 0x1e7c3ce89df0b76 0xf3c30b85071286 0x2e0c26087e7106a)))) (q (q (q (w 0x10e00e80930c76 0x1a5c00886eb0311 0x94c0218772809b 0x11400e81a50c5a) (w 0x10e318801d17a6 0x44a033c2b91695 0xac433287271546 0x29840308a7e80f7)) (q (w 0xdac024406190c2 0x742a080b10bca 0x214c25088428093 0x85c5c440a390f6) (w 0x199400e825d05d2 0x19c06dc25b0562 0xac403080490146 0x7e44c7804f0c5a))) (q (q (w 0x78c02181a500f6 0xe641514043808a 0xec1bc88a28093 0x8ec23180890116) (w 0x11d42078b87018e 0x7b448d879f0e3a 0x1e7448286550b72 0x250a030c4c10c32)) (q (w 0xf62033c4c30b72 0x122045c7ed0282 0x30dc4c489450ebe 0xf3c283879f0f4e) (w 0x13045c180590c32 0xd840c9801d0c76 0x18b400e886117a6 0x1140218631034a)))))) (q (q (q (q (q (w 0x17ec39c831a8093 0x298424280890b72 0x130423a840f0c2a 0x28e40e88211032) (w 0x214c43d82f11061 0x164030834e81df 0x3bc2608b4b09a6 0x9bc30e879d120a)) (q (w 0x141c10640598146 0x1f943f587e70982 0x7402c87f10fea 0x18c431681a50bae) (w 0x4aa02cc043006e 0x2b44518b2902ae 0x118c2328379015e 0x1d3c04c8b09134a))) (q (q (w 0x1a8c35085bb0b72 0x1304003882d047e 0x6943188475081e 0x74086804301a6) (w 0x35402c808501ae 0x1e31680590316 0x1c024807b006d 0x143744007808a)) (q (w 0xc340ee82090546 0x14844798a9d062a 0x7640a08523107a 0x1b744a285070c76) (w 0x1e7c4a0813f0f4a 0x7643e440438c3a 0xc5402640498fa2 0x10c291883d137a)))) (q (q (q (w 0x2514283814103b2 0x250409f87a50dba 0x109a021c61d0f3e 0xc5c00883470046) (w 0x200c400840f1392 0x242c395813f0086 0x18743cf87a51282 0x29b2011c01d025a)) (q (w 0x15fc10f89bd15da 0x76429185211056 0x4fc4a285070282 0x201430e879f1282) (w 0x1c26c80230686 0x18c400e812d0bae 0x8e00e812d0092 0x87c30d88c31409))) (q (q (w 0x203441a87db0282 0x4b4318802310ae 0xd0444d4023803a 0x1fd43f58507081e) (w 0x8e00e812d0046 0x20ac10f80b303f5 0x5040ec85230a42 0x1e7c4a08945100a)) (q (w 0x141c08d86670c3a 0x8c00e8ab3000e 0x87c58d8b588047 0x215c40688350126) (w 0x1fb4318801d0046 0x2ac44af4023803a 0x28ec1208315052a 0x25044a2813f0a46))))) (q (q (q (q (w 0x148a021c1410a0e 0x1264a08945023a 0x18b402280230349 0x1d8c2f582368047) (w 0x6ac00e810d0ee2 0x62c01b80c301aa 0x8c01b80850106 0x282c43240238c5a)) (q (w 0x166316821f009b 0x10f4328804f056d 0x148c29083070aea 0x18743cf8941128a) (w 0x18b402c88350a0e 0x1c33384a90c62 0xdc036812d0282 0x245202cc01d000e))) (q (q (w 0x164305860f0092 0x4b425486670282 0x74003803700da 0x201400e80230fda) (w 0x1bec2904023808a 0x7e4316804d0c1a 0x18743cf8941034a 0x1c011892d0aea)) (q (w 0x2942e48b648093 0x302c1e48b630e5a 0x7406d898f00fe 0x13202cc4af12aa) (w 0x12402c81f90d6a 0xdc31881a50c5a 0x1fb2024c0070046 0x9e43e9401d803a)))) (q (q (q (w 0xdc4aa801d0092 0xdc11e8023000e 0x1e02280070046 0x7c408a827502c5) (w 0x1fec01c821703b2 0x30e40cc8a830c12 0x10142a0866f0aea 0x88c3cd401d800e)) (q (w 0x8e44d84110442 0x7428388e50fd9 0x1834161401d819e 0x1fd40198c3911ca) (w 0x33c096801d111e 0x15f4472401d800e 0x1fac42b82f710ba 0x33c0968805003a))) (q (q (w 0x150c4cc401d800e 0x8d40bd40338432 0x242c09687af053e 0x30e430a879f1282) (w 0x1fac2768856806f 0x18543cf8941006e 0x64019886b100a 0x97a00ec007003a)) (q (w 0xcdc0bb835f010e 0x28f409b8bcb1816 0xde2e185410bca 0x18543cf808b0d6d) (w 0x4402b4049825a 0x326c41e830f1516 0x201402487eb0fa2 0x250448e89450dba))))))) (q (q (q (q (q (q (w 0x21ac30a879f0f4a 0x7439e812d006e 0x64200ec0070bae 0x12633782190252) (w 0x21aa00ec01d0089 0x89c011404d800e 0x16c58b8af3084e 0x18643cf89451216)) (q (w 0x123c34787d30047 0xa7c3cf891d0202 0x64c3d78619053a 0x2014427804d1872) (w 0x242c568807080af 0x16c0c986190f3e 0x7402b804d0fa6 0x76022884f100a))) (q (q (w 0x204c61c8b2d0ce9 0x8c3474057800e 0x41c888568047 0x1c202cc79f0462) (w 0x1863cf805b807a 0x2004036c4730389 0x250448e80570202 0x185400388130f3e)) (q (w 0x1240494057803a 0x1b408040498326 0x7430c879f123a 0x2c74634824e80db) (w 0x30e430d879f1282 0x1ebc14880de80f7 0x74036807b1872 0x1e7a036c04d00ae)))) (q (q (q (w 0x124036407b807a 0x18430a405780ae 0x204c02b801d011a 0x23402d4061800e) (w 0x15c00e861b0f3e 0x76030804d0092 0x12609185ed0fc9 0xfe4347879b04c9)) (q (w 0x10bc187870b1516 0x1e7c4a0891d128a 0x213a02bc14115aa 0x185200ec045003a) (w 0xb14462405b80f6 0x2bcc4f882230f36 0x250428a86a70d1e 0x18543cf891d061e))) (q (q (w 0x248c01187d880c3 0x182c30685050286 0x242c28a842f00c2 0x18543cf891d061e) (w 0x201400e804d051e 0x7145ad85f68047 0x1022036c09301be 0x1fcc2a7801504e6)) (q (w 0x18200ac44d080a 0x10bc02b80150a0a 0x18200ac6170f3e 0x15e30e879f085e) (w 0x1b400e80150099 0x20fa00ac8050046 0x1cac03082f50026 0x1e7c3d289411216))))) (q (q (q (q (w 0x218c28286150a2a 0x201400a8013809a 0x16430a4015803a 0x200c003885d09b2) (w 0x1c2c0f44015802a 0x2474217874b061e 0xd4200ec9411216 0x540224023891e)) (q (w 0x183400e886a802b 0x1c30c879f0c1e 0x50c02a4059900a 0x1c408040558a12) (w 0x24743a58309081e 0x142c02a4061800e 0xc3c03080558c16 0x24744a28059009a))) (q (q (w 0x201430c879f1216 0x183c00e4059802a 0x7630c879f0c1a 0xc3c00e805500ad) (w 0x15602c884e803b 0x24142c78ba30181 0x1e7404483e91182 0x185428a879f0f4a)) (q (w 0x33c430848710c6 0x5440281930126 0x156427804d00aa 0x242c4a2891d0039) (w 0x7602686190f3e 0x30409e873d1015 0x163c58f80cd13f6 0x1d7c011842b0c86)))) (q (q (q (w 0x247453c88c1120a 0x224305880d1216 0x1e7c3d2879d0f4e 0xc5c30a867f179e) (w 0x204c4048801090e 0xb3c1314023800e 0xcc00c81730322 0x15401180930026)) (q (w 0x213c00a80590326 0x744024013808a 0x64c0678092802b 0x38200ec805002a) (w 0x1340008bb7161e 0x24c59186150f3e 0x201400980150326 0x1c0098c87003a))) (q (q (w 0xec264846a8027 0x213a00ac2c306fa 0xbc41640138026 0x1c643401d9646) (w 0xa5c4a38a308047 0x3cc160802f9142 0x4c0224055843a 0x10142a085fe8027)) (q (w 0x66c55b8a5a80af 0x71447e801711a6 0x316202cc541087e 0x18606885210e4a) (w 0x1b615d80f30601 0x59203dc0711871 0xaec5d4892901b2 0x22cc4fd86d1044a)))))) (q (q (q (q (q (w 0x1be4482879f1282 0x2aaa041c6170f3a 0xf0c12a82590ca6 0x1cc446c86d306fa) (w 0x1424079802f0d3e 0x1d942ee860b0c1a 0x161c0e181bf16f2 0x1e2c3cf871d1282)) (q (w 0x241416086f90f4a 0x286424086170f3a 0x34404884810106 0x185c3cf891d0c82) (w 0x492017ca190b0e 0x27da041c541080a 0x4400282a30086 0x3c041884d15de))) (q (q (w 0x1bac2918189060e 0x164434b86930a0e 0x224c4a289410832 0x2cbc2554005800e) (w 0x19bc2a08059080a 0x246c0f680c6801f 0x10e31a87e68023 0x8a42858a9d02f9)) (q (w 0x8240c381670006 0x10c001c14103be 0x1a4c36a86eb0e46 0x163c2c680010d2e) (w 0x241402685f51872 0x250448e89450dba 0x185c3cf87a50f3a 0x201429380130832)))) (q (q (q (w 0x18d42f8408384a6 0x142bf888f17fe 0x1fec3d286dd0a4e 0x241437c84fb0246) (w 0x1bdc06681c70f3a 0x185c3cf894512ca 0x2f0a002c007104e 0x15fc1d083a311e2)) (q (w 0x4f444082a30982 0x209c10e84fb000a 0x1be44828527168a 0x1e7c4a089450f3a) (w 0x2f0a002c0070c2e 0x18f44508af1098e 0x61c37b84fb02ae 0x25144a081410006))) (q (q (w 0x1be448287a50dba 0x1b54459857d0f3a 0x1bac10486930e46 0x24742fa858d0d2e) (w 0x10c2c786170f3e 0x1461c80010092 0x1e7436e89050df2 0x185c041879f0f4a)) (q (w 0x201429380130832 0x131c12b8942800b 0x13ec4b288a10076 0xc0ef860b118e) (w 0x1c744a2814113be 0x1be448287a50dba 0x1b5434788b30f3a 0x1a4c39186970dd6))))) (q (q (q (q (w 0x2504240891d061e 0x283424186170f3e 0x1f9c31a87f48007 0x11dc00082310006) (w 0x106430b8a0d0f3e 0x4c002804d0a4e 0x170c5f14003900a 0x162a185751872)) (q (w 0x20da01dc40b10c9 0x8c401d404382c2 0x1e7c00080130832 0x15d4149403b89b2) (w 0x1e7c48e8a6708ee 0x1e9c3af879d120a 0xb7c16d865310c2 0x150c01d879d120a))) (q (q (w 0x2c7c45040498432 0x208c0f688b309f6 0x2c8c23b84c10d96 0xec024883710fa) (w 0x1be448280010006 0x17d43d3875f0f3a 0x20143cf891d061e 0x1e7a001c617009a)) (q (w 0x201402686190506 0x50410340038006 0xfbc52b8a310bc6 0x1a4c375873b0e46) (w 0x286424086971166 0x1e2c4a080910b0e 0x24740d085f50f4a 0x1a6a01dc6170f3e)))) (q (q (q (w 0x182c30688c7002a 0x5044ef81df15de 0x24143d286dd0e3a 0x185c3cf89410f3a) (w 0x1a3c3f680158e5e 0x286401d84810462 0x24426c84190b0e 0x1e7c48e81a10bea)) (q (w 0x120450640498c2e 0x12400940838b12 0x1260268003100a 0x21641a8b231041) (w 0x13ec4168b231035 0x1b9c02385dd052e 0x1e943c585871166 0x43ce86f9120a))) (q (q (w 0x1e7c48e81a10bea 0x13404188050c2e 0x12602481810006 0x1fc201dc4d50075) (w 0xec118868f002a 0x17d40d0858709aa 0x244041879f123a 0x15440e40158c2e)) (q (w 0x6845b688b31646 0x24743c589050df2 0x120c3cf87a50f3a 0x286430b808308ee) (w 0x12402680150b0e 0xc40280130832 0xd1407a8b2a802b 0x27a428881e5078a)))))))) (q (q (q (q (q (w 0x223c4e0864f131a 0xee03880070bae 0x25043bb879d120a 0xc00a86170f3e) (w 0x3241cf824e8093 0x10646458c650202 0x6844a085d70026 0x1c30b879f123a)) (q (w 0xc40284d900e2 0x139202ac049002a 0x295c45a83ed098a 0x2504093814103be) (w 0x1e9c3af87a50dba 0x1e7c48e8a890342 0x185c3ce8905135e 0x2a2424586930e46))) (q (q (w 0x10646458a290202 0x6844a085d70026 0x12430b879f123a 0x1c02a88050006) (w 0x15400a807080ab 0x11c079803080ab 0x178c04285b30b62 0x8c4306839b1462)) (q (w 0x68463280610192 0x43c589050df2 0x1e943ce8941123a 0x60450c86170f3e) (w 0x106400385d71916 0x5400188050026 0x1c426c80550092 0x253c40d4085802a)))) (q (q (q (w 0x177426d85a902e2 0x22cc37580470bc6 0x152443086cb0d2e 0x190414f81a10302) (w 0x13ec018408b8b0e 0x20742d985b1008e 0x30cc5918a310bc6 0x6842c3818116da)) (q (w 0x178c26d81708063 0x1bac5918047102e 0x7f434b88b31052 0xa7c04580310d96) (w 0x241437c81a10c82 0x1e7448e80010f16 0x286430b879f0f4a 0x2140c084190b0e))) (q (q (w 0xc00a804900aa 0x2cd2001c013100a 0x45407e4015852a 0x75c0e8860711a6) (w 0x101402c800f0956 0x1c5a007c43f0a82 0x195c50180f50082 0xd2c5c985551286)) (q (w 0xc600388890a0a 0x53400a8afb0b21 0x23ec1d088130bae 0x157444487fb168a) (w 0x47c4a14015800e 0x1ac435288ed1256 0xd2c01880151126 0x251446089051726))))) (q (q (q (q (w 0x1e7c3d2879d1282 0x1fec40986170352 0x1c00188890a0a 0x195c1408734802b) (w 0x2ecc38d864111a2 0x250448e8777120a 0x1e7c3ce815b02b2 0x185c47a89430042)) (q (w 0x202c40687e317ce 0x1fd2010cc390006 0x185c4ef879f0462 0x10640108c391482) (w 0x5400184d90026 0x1e7c000840a8043 0x5401088050c2e 0x20141188864802b))) (q (q (w 0x4c20c86170f3e 0x218a010c04d09b2 0x2b5c12240318006 0x14141a587130182) (w 0x1ae2020c91d0782 0x23043cf80410536 0x185c3ce89050f4a 0x19040e18520808f)) (q (w 0x41417740498b1e 0x19bc416881b001a 0x171432c82b90432 0x30407284c909f6) (w 0x1be402388050bea 0x24143d288c10696 0x250448e80490f3a 0x1c428286170f3e)))) (q (q (w 0xc40108015009a 0x404d8bac801b 0x136430b879f0462 0x58200ac0070832) (w 0x8c40008bad0306 0x106426c86170f3e 0x345e88007002a 0x1c0018013009a)) (w 0x1b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229256563482677),(1,127005673594936),(2,8892371098748327010413),(3,253),(4,110513066680473),(5,841827035144225535294028587026),(6,123707138711608),(7,77380144826435018461618344),(8,945900134851620948070915063862),(9,1736884),(14,8523220013702743793717),(15,905323592807555193),(17,1966310),(18,1135039062928752734),(22,1013427027637010588),(23,2535600816101883814782599040499752),(24,98964167508024),(25,1085494516071604360),(27,1085496718316347575),(29,14094942971100597723226),(30,1878069770197835800),(31,77380144844449417507807322),(32,1032557458388212109712470532124),(33,131948912394298),(34,120),(35,4612231010613255954488),(36,1711563579859943469),(37,116558635663509),(38,124),(40,1013427026294677640),(43,77380144857966264375320777),(45,563016479982395416),(46,115461049804288970053263444),(47,462804125310120418611111156828288617480210),(48,881445952584314585860524376125),(49,5192893616666457118935708467798174),(50,7969952816527339593890),(51,544994385294123064),(52,1067480119575486633),(54,7748648025273129156071132108349490),(56,1925210),(57,128108541313192),(58,131957033337000),(59,113945870666635719855218718),(60,55312820688220437656838164),(61,8389501018),(62,1053911040402358328),(63,1085491219281666229),(64,8892344068355275432072),(65,4612231016110814240824),(67,873798943896756375),(68,207264452149279),(71,8117540287063193460898),(73,92367097372725),(74,9445818456957162692761),(75,119311240331416),(78,123159866572952),(83,972877035851686024),(84,1080990365681426472),(85,1135039063197188132),(88,1085494517279678617),(90,15495828025202067603508),(91,8892344065607100440745),(92,8892402629997261095101),(93,70124671222156655263391880),(94,1013427026294808729),(95,633898146049130697424772775996),(98,72846451646458172703940777),(99,945900134851611924926527094830),(100,29017651170518961222033452),(101,117111478722713),(103,127007083389097),(110,140753394966718),(111,1085491217872265369),(113,8265132254051312369845),(115,15385147566807392395317),(116,1032557458388212109709316177948),(117,8892393620598916128926),(118,1085491219550085273),(121,14094708618988599263263),(123,8117540287063461896354),(124,67707446803754949526552728),(127,77379554481075714448629822),(128,208922913775708),(132,855783446815178909),(133,60149798141751235689260992635097923612),(135,123159866671304),(144,14094924819811480846377),(148,1153045211947335839),(151,102266259726501),(152,64079820763150226358992959),(153,8855256894083771007033),(162,520010609836575018498472009660805673189404),(163,69293758101699968143107341175495049244),(164,8892371074559071535267),(165,563010433809350718),(168,113812272791734),(174,72846082666534654858363080),(177,633898146196781235403209572504),(183,1135017065582338117),(186,4612231012810131701805),(188,8265096218102433816648),(191,14021110831814080569376),(198,130303403532450),(199,999920077112557658),(201,12215287865),(202,8892123369982295048344),(203,72846562340430114973016225),(204,9445818463007362638025),(206,123157852536928),(209,4612037340983993016379),(211,127007418933401),(214,1135039061720531028),(216,115461271264317937359962208),(219,14020579461491594338364),(220,113813212455002),(222,14093821437899956510763),(224,29017651170518961221894172),(228,1008927276367298655),(229,11476992165),(231,123709890928730),(233,123709890863194),(234,299615645203646358357822332978),(237,123709890469978),(240,1711436583582261277),(243,1711436585461309485),(245,123710025097306),(246,25636356143),(247,855787295105867927),(248,123710024704090),(249,9445813933015227998368),(250,112713566543962),(251,8892389116999288594608),(252,14227824723),(254,37783396483989137451982888),(256,121510330736730),(257,113813078171738),(261,126039814691591342772396085),(263,1531994),(265,881445951772531728233001189404),(266,824258248416870548),(269,138554170097755),(277,77380144799402973793280169),(280,15385147566257502584885),(290,210012828319775),(296,102814538612760),(304,1752110268949184542),(307,1765621064811266078),(308,15495828025201933377588),(309,77380144799410671515336794),(310,1085498917339799713),(314,123709890592858),(318,13135135722857952624676),(322,124835942883499306549526587),(323,100063678767145),(339,4888650045273899125586748323045545),(340,7859186777094219964565),(345,100616656674968),(350,210013633601583),(352,210014304657455),(356,208922914562173),(357,4543804509218123702654907308122264),(362,208919759659100),(365,210021754036286),(366,563010433809391707),(369,107603253436816251594129462),(371,1013432525530710106),(374,16108044397),(380,13135613073079688339529),(381,229260322119787),(382,99514191913067),(385,873797844385079445),(393,544985588395778121),(406,117110606307485),(420,1711436584387567645),(425,14021128846213328314451),(428,7822234731155253559447),(429,873798943896707223),(437,127558852468899),(441,1711436585461620813),(447,8781650092016235233475),(478,9445746397716005126303),(480,208915598368813),(488,1008921229187940551),(491,1040445327000658083),(506,210021686665271),(516,1085498367181136041),(523,9445818464107209818285),(527,1697925786579460155),(534,114856808255410536155144250),(536,227054654545955),(552,102261695660090),(566,1085491219281576092),(567,8633760840166997958697),(572,11437526317883642535977),(591,13825925270),(603,127005875265688),(613,3542202753600092225566),(617,210013029621815),(628,1085491218006483097),(629,8634085149369223168093),(648,210014305083454),(664,1085491218946179253),(669,954873082366435352),(688,8892344074404938490016),(694,1135039062929571936),(700,13577366650333441122352),(713,16913350765),(723,138554371817629),(738,132507192090782),(739,1085494515132055688),(743,1058473471284469929),(746,563016479982395465),(754,132506654990537),(760,1135009372893577279),(761,4612231004015783723081),(763,1085497267669508265),(765,213862461562910),(806,123708883976353),(826,1603340847549161545),(831,544986138151632969),(835,14500852278518685851676),(837,127007418933406),(838,54500619694764619603040166026785554456),(839,213310356422684),(843,222656205258780),(845,213860246470686),(855,210014304690223),(858,12483739699),(867,3318049),(869,208915598680141),(878,3481897),(892,3383607),(902,3416379),(905,229256563843149),(911,544997684567212080),(914,195719647174733),(915,117110606307481),(917,3481929),(933,229254751731762),(936,117111680049321),(943,3514721),(955,3416427),(958,112162334122140),(960,33854018603831621241389086),(965,3481969),(966,99517077930132),(968,8855491066420986871864),(970,127007418933417),(976,68727597834332),(977,65289853509024612403929224),(983,563016481123041336),(990,1085491217872265376),(1083,127005875314751),(1104,215509513912350),(1106,210014103363639),(1113,216059135492124),(1120,3481959),(1129,132507192058014),(1154,3383679),(1157,3416405),(1158,116556621914203),(1160,12282355881),(1164,127005875314838),(1166,3416445),(1172,14094708618988599263279),(1177,25636233278),(1179,68727597793340),(1180,3449209),(1184,3416421),(1185,66527836225592),(1190,113262516822174),(1195,1153054008040349856),(1212,3137917),(1216,8120942654),(1217,3407993),(1218,3121273),(1221,1153054008510218409),(1239,210014305001551),(1247,66527702081572),(1248,13135216819544397938756),(1253,1085491217872322713),(1254,1711436585126076501),(1264,210013230948383),(1266,195720318378020),(1267,1080992566852051016),(1268,210014305083486),(1277,2804179850670448672796),(1284,9298212978621948969053),(1286,563016481123303480),(1291,208919893876844),(1298,2877899259225504448536),(1312,15705358435),(1315,12282224793),(1319,1085491219281715381),(1320,1414163272303042586),(1321,1711436585461522509),(1322,127006345191593),(1325,8892402627797768020144),(1327,9298240000219713241181),(1329,210013902397534),(1330,563009333357953084),(1335,2804125800877313556508),(1337,9445818464106941358256),(1344,210013230915615),(1345,8892393620048757522607),(1348,1711436584387518493),(1350,132507057873052),(1357,208922913775676),(1358,89464975092337560468619289),(1359,13135135722857952739382),(1360,819747501359702073),(1361,14295670941),(1374,126458065084500),(1376,199019188805674),(1378,14093744867360509378590),(1384,1531292598890307604),(1387,2878034383708946268188),(1389,9445818460807668277424),(1390,114859537981652103437107245),(1407,1085496718383702214),(1416,1711436583984922653),(1423,1720568578212331599),(1432,72846304040963891955007624),(1438,63477776516424547395729029021087006744),(1443,6936791017816621072532),(1453,15906611389),(1464,1711436585126027349),(1468,195721459228708),(1471,25637544127),(1474,837759151493054619),(1481,210030746722351),(1488,117110136406169),(1489,210013633912911),(1492,1396148323836420134),(1494,1135039062929260602),(1497,195720318345284),(1498,102265051635863),(1499,1080966173539803194),(1512,1135039062929211444),(1521,8892402629997261234345),(1523,1053968768722395188),(1525,107212988154007),(1536,13691756725),(1541,13825990839),(1544,127558852468905),(1545,132506654793897),(1550,918833841128571028),(1561,29017651170518961557438492),(1562,195729177788484),(1564,15704498285),(1567,1080990364607684632),(1570,8892389100502520152220),(1575,1080992567657357396),(1586,1711499815500619836),(1589,13691691172),(1591,1053968767917088808),(1593,106663500767381),(1597,544982289659494429),(1600,102265185853589),(1601,959378882963988629),(1602,959373385405841557),(1604,8892402629996791333040),(1606,14094393464880010543198),(1619,9445809449759787311264),(1622,860289795624386711),(1634,70126220865768382243831944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2438535 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x250c3ff863517cd 0x230407484c513c2 0x1243ce89050f4a 0x185c3cf8941123a) (w 0x1ffa00ac8090a0a 0x541a4848d05aa 0x185c3cf891d009a 0x3440480310006)) (q (w 0x8c40ce88308007 0x185c3cf80010832 0x860388864802b 0x298c32c80c708ee) (w 0x1314540879d120a 0x2e4c00a8a8901d2 0x1e94460800d0026 0x2474024879d120a))) (q (q (w 0x1e7c00085051282 0x13401880030c2e 0x36003883a8007 0x12f200ac0070ff5) (w 0x1c4264031800e 0x166003889280ab 0x1f82042c00710b9 0x1c413408b800e)) (q (w 0x26600385a68123 0x270204dc0070be1 0x1c52f40a3800e 0x2b60038a08814b) (w 0x2f42057c0070ad9 0x1c05540b3800e 0x30600381ac8157 0x164a061c00702dd)))) (q (q (q (w 0x1c5d640c7800e 0x960038024819b 0x86a069c0070415 0xc0224007800e) (w 0x130423b801081ab 0x2d2008c79d120a 0x22458f878100ee 0x24e4260865503da)) (q (w 0x1e9c3af879d120a 0x302c177407788ee 0x20b2044c66f04d6 0x3a205ac81b114a) (w 0x35e48e834913c2 0x10406cc29b1621 0x83c008886081b7 0x430a8253105a))) (q (q (w 0x64c02686150f3e 0x386022880501aa 0x329c2818b5b1911 0x302c1fe80130886) (w 0x64c27480950236 0x256337821901aa 0x1364069823104a1 0x10644c182770116)) (q (w 0x35404980950026 0x256022880501c2 0x4008820f0199 0x2bc30a879f009a) (w 0x46402809504a6 0x4600881930005 0x1e7c11880010085 0x136400986150832))))) (q (q (q (q (w 0x604a880f0022 0x14142c380e71305 0x25405980030002 0x22ca000c04d10c6) (w 0x464d788a106e6 0x81432081c31539 0xafc12240138b16 0x24c00e80008087)) (q (w 0x13440280030326 0xe15c814a8003 0x8bc000c0010089 0x417d8450803b) (w 0x21ec02480d68127 0x24744a082fb1106 0x2560388a410002 0x20cc3f3812108a1))) (q (q (w 0x11dc13440b3812a 0x1fc423c881c81a7 0x35648e83c101ae 0xa1201dc03b00b1) (w 0x324188868f06a6 0x28343208bb30536 0x141448e80490f3a 0x1ec30b879f1282)) (q (w 0x17143024047808e 0x4a403dc5751872 0x386000807f0cde 0x2b4421880530015) (w 0x132a005c40f08fa 0xef403d405381e6 0x30e410c8081007e 0x14a01fc0010cde)))) (q (q (q (w 0x1be426989291266 0x14e15d8225120a 0x241406b8713008d 0x1243d288c10f3a) (w 0x1e7c48e89410a0a 0x11e431882d0c2e 0x23e000843f011d 0x132029c0531035)) (q (w 0x740694047808e 0x14c41358c0a81a7 0x19bc013811903b6 0x5d441040278002) (w 0x35e32b88a515ae 0xd40f58b85031d 0x7402489fa81cf 0x3be14d864481d3))) (q (q (w 0x3ce00082fb1069 0x17940a781cd01f1 0x15041b58c110492 0x2e207ac0010162) (w 0x10042ba8c390b86 0x3d41488c010f5e 0x99a05cc0010a82 0xd2415d89291166)) (q (w 0x1ad41e089e10d96 0x1e7c48e88611036 0x18643ce86f9120a 0x2e602380b9105a) (w 0x66207ac36b0f19 0xd64124849f031a 0x42a0836b0162 0xdc61c87af0522)))))) (q (q (q (q (q (w 0x11c33780cf001e 0x1a42fb40f98172 0x2062007c001001e 0x11f40b1882b07ea) (w 0x2a3431f811908e6 0x170c03880570aea 0x1ef202bc66f001e 0x58a07dc40904da)) (q (w 0x3f6337811503e2 0xac01c83b51989 0x296c04c8211042e 0x2662a088d301d6) (w 0x215c34785fb0169 0x39407e847d0902 0x5c41682990132 0x11cc068829101f6))) (q (q (w 0x15c61c81010f5e 0x1e7c48e879d120a 0x7c337800f0c32 0x402380b901f2) (w 0x2e620f885880af 0x219c072c41f1059 0x1c4075c0570c2e 0x20c420f887c81f3)) (q (w 0x2b02082c93901a6 0x20b405284eb037a 0x42a052c10118ca 0x16b44f485110502) (w 0x1e7c3bb88650217 0x34430c879d120a 0x319407988670532 0x1e7c48e8c390202)))) (q (q (q (w 0x15c07c810d8c32 0x2e605c882a80af 0x1b202bc0eb00ad 0x3ae411806d844a) (w 0x84a07cc22503a9 0x20ac5298113862e 0x190406888371052 0x4665db801d0c7e)) (q (w 0x16545468c010659 0x47e005805a823b 0x31600085430189 0xac64283870ae5) (w 0x2a0c20b878d035e 0x19bc076807f096e 0x4860008aa30b86 0x149c30b807710c1))) (q (q (w 0x48402385d700e2 0x206a03bc047018a 0x11c293882d00da 0x185c3ce86f9120a) (w 0x1de03b85d70aba 0x7dc30183d115fd 0x170c2a1821917c6 0x213c2f9883e8247)) (q (w 0x1c402b807703f2 0x476000811d00ef 0x1e7c48e8b71109d 0x1dc2ba811d0c36) (w 0x3ac41b407780e2 0xaca075c0470a4e 0x15cc09781af1742 0x1d442e680290706))))) (q (q (q (q (w 0x403487951222 0x149c01788148053 0x185c20f801d008e 0x2414038855d01d6) (w 0x1dc30b879d0df2 0xbe02380290302 0xbc08c841f10cd 0x24744a080710302)) (q (w 0x15c03b86170f3e 0x6d420f89fa805f 0x120c1488249029e 0x20c2c38a0d0c82) (w 0x2474038836b10ce 0x1d402386170f3e 0x7403b8057005e 0x39430b402f8002))) (q (q (w 0x1c42ae802f01d6 0x185c3ce86f9120a 0x1754415402f80ee 0x2de441a40779052) (w 0x20c5d4827c8107 0x1e744a086f9005e 0x55409a86190f3e 0x86401985c7033e)) (q (w 0x15c00c80470a86 0x141c39280e88067 0x40432080d1106a 0x1e43fa40839872) (w 0x13c5bc88470fb6 0x4124824b026a 0x1b60368820809f 0x19c34785fb01ad)))) (q (q (q (w 0x141c030872513c2 0x24143cf894101a2 0x1b414c86170f3a 0x1be448280470a4e) (w 0xbc61c86170f3a 0xa44393803280db 0x185c3cf891d0c82 0xce000802f1872)) (q (w 0x1e60008727009d 0xbc61c806d1419 0x1ebc041829100f2 0x1e7c4a0891d0832) (w 0x15c0178c390c36 0xce2eb803300db 0xcc003c02f000d 0x1a3c0d182608067))) (q (q (w 0x184392806713c2 0x5e405685070cea 0xa6c4a0879d120a 0x1e7c48e86410532) (w 0x1a2a033cc390c2e 0x1fc0ae81f103d6 0x1ac23640ad8002 0x40c0f8809f02ba)) (q (w 0x85c13582eb0072 0x19bc4e5811b0422 0x2b4029409f8002 0x1f4239806709b2) (w 0x2474041879d008e 0xbc30b879f1282 0x1f4486803300ae 0x21ea019c033005e))))))) (q (q (q (q (q (q (w 0x30e4445884703fa 0x38c1838c34808f 0xbc61c8a0d08e6 0x15c30b879f1282) (w 0x2029c0010066 0x3e454f40678ea2 0xe7c033807900da 0x14c26c80c9071e)) (q (w 0xa6461c8291141a 0x1e7c4a0891d0106 0xbc02b87910c2e 0x1e00384190066) (w 0x313c4f382f90225 0xb8a029c01d1872 0x14c452865710ee 0xbc08640578302))) (q (q (w 0x11f405c406d8066 0x283430b800700da 0x1e0178c390066 0x27ea017c48301dd) (w 0x7441487e70026 0x1e7c3bb810a8027 0xce068879d120a 0x3a003c0070099)) (q (w 0x2b5c130400f8cde 0xa644f0806d8d1e 0x40432084eb0916 0x21e203ccc390692) (w 0x9e43eb407d8082 0x1c403c40d78fe2 0x3a65d1814681cb 0x278448e83490fb2)))) (q (q (q (w 0x9c4074881e81d7 0x24741a489e101d6 0x207413887d681d3 0x230448280e901d7) (w 0x18543cf87a50f3a 0x1fc4137881c81d3 0x4440bf868681df 0x1d7c41689e10692)) (q (w 0x1e743d3891d120a 0x1c2430a86c70f3e 0x1c046827b0e0a 0x3e600e818104a6) (w 0x127c60581ef0071 0x7d44888305066a 0x804191843d0552 0xc12081c0010ea2))) (q (q (w 0xd5c0b58c8503ea 0x40c12380bb032a 0x153c191843d086a 0x43a882010432) (w 0x43a882010596 0x27345d188548177 0x1e7c48e8c3900f2 0x1854038879d120a)) (q (w 0x218407c80bb105a 0x1e7448280b280f3 0x2ce3cf87a51182 0x1f203cc0790c2a) (w 0x34c48e883101b2 0x1e7449c88c1120a 0x1f630a879f0f4a 0x1e205dc93901a5))))) (q (q (q (q (w 0xaec56e407980fa 0x5fc13d8b3d044a 0x278434d8a250e06 0x2344168349057a) (w 0x1e7c386891d000e 0x218c5d187a70ebe 0x1f600e879d120a 0x3663e682711029)) (q (w 0x2182074c00701d2 0x604074861500fa 0x354416407d80f2 0x1be43d288c10f3e) (w 0x18543ce890510c6 0x215203cc07900fa 0x2dc4241882b0082 0x247446089050c7e))) (q (q (w 0x18543cf87a50f3a 0x1f63be80008083 0x63c0258bb50429 0x864044807d0372) (w 0x1f4203ec001004e 0x18206ac81904e2 0x2dfc17440e9957a 0x74c60040f98c0e)) (q (w 0x86408d80df0112 0x26fc41941038002 0x190406482990386 0xe3c3cf891d0c7e) (w 0x136420c87510c2a 0x326000821901c2 0x3e2085c1eb1815 0x247448286410522)))) (q (q (q (w 0x8aa07cc79f0f3a 0x241432a84bf00fa 0xa4416b86410f5a 0x86404481030cde) (w 0x302c0f5807c8113 0x40c33780891316 0x37203ec4090b52 0x16a403e84730006)) (q (w 0xe33784090bee 0xa440ae810b1315 0x247431f864108e6 0x32400186150f3e) (w 0x864070807f0cde 0x2192001c0790002 0x195c2d485fb032e 0x1a3c3de898b0572))) (q (q (w 0xbc02182910532 0x1e7448e89050c82 0xe3c41686150f3e 0x38403f866f0ea2) (w 0x38402080010432 0xe03c80030432 0x12fc0f8807b14c9 0x30040e9840302ba)) (q (w 0x13a406f82b90522 0x1e4337801f01da 0xbe00080030432 0x20401f81f100f5) (w 0x19bc2ba85f70032 0x148201fc0010432 0x6540cb81351482 0x544169894d03fe)))))) (q (q (q (q (q (w 0xa443de898b022a 0x1e7c4a0891d0c82 0x19bc00c86150102 0xbc01f80030432) (w 0x1932020c00100f2 0x2dc3de815103fe 0x207a03dc0011802 0x185203ec7d904e2)) (q (w 0x104202854f01f2 0x1e4337802f007e 0x16c427402f8432 0x1e404680ed007f) (w 0x36a020c001005e 0x1e7448e88c1120a 0x20b430a879f0f4a 0xbc020807d0113))) (q (q (w 0xb9a001c0070006 0x85c4e5402f83d6 0x13fc0e982751802 0x19bc08d8957005e) (w 0x320a020c00100fe 0x23c21a84390646 0x1f600081cf087e 0x10c413c822d00bd)) (q (w 0x3cc63780490e96 0x195c01780631482 0x123c15c82cd1816 0xa4407482e906a6) (w 0x18fc320847301a2 0x136400380e10252 0x241448e890b0cde 0x18543cf89410f3a)))) (q (q (q (w 0x2d1a024c01d00fa 0x6e40c780e70096 0x58c07e82e10072 0x85c01782750056) (w 0x104013866f0422 0x1f402480278002 0x1902015c00300f2 0x31c520810100c2)) (q (w 0xe620c84d900e2 0x19bc03980e101f1 0xe4013800100fe 0x18543cf8941123a) (w 0x9e00180790056 0x9d404f8a4f02b9 0x3b41088217005e 0x100c07f402b8002))) (q (q (w 0xa4460082b9017e 0x6c01589cb05de 0x9c550801f0236 0xc03c866f000e) (w 0x22443140038002 0x2001c04d0006 0x11bc3fa4027817a 0x1e7c05d82fb00e2)) (q (w 0x22a015c0010c2a 0xac017c01504f2 0x311454d403981ae 0x18541eb879f123a) (w 0x2e843c682910396 0x69c523806f0e4e 0x1260008c131546 0x304c024802b01ad))))) (q (q (q (q (w 0xae0018007009a 0xe3c07981a3036d 0x80c182832b00e2 0x12619d891d0776) (w 0x12e01e80d310a5 0x97c0bb804906b5 0x1260d382b904ba 0x80c1bf80310391)) (q (w 0x12fc1818c810676 0x291c0d3878d0002 0xb22018c001014e 0x2e140e4805f80e2) (w 0x1724523803107ae 0x6c08780a7034e 0x26040008c130162 0x24e448e804b0092))) (q (q (w 0x23405886150f3e 0x2018c02b0006 0x24cc07240498262 0x2ec48e89050092) (w 0x18543cf879d105a 0x1c01884b701ae 0x13401580031826 0x31c50b804e8057)) (q (w 0x2a340904031805e 0x1e7c4a0891d0062 0x3c0768aa30c2a 0xc003802b1826) (w 0xfc026400f8002 0x3c015808d0082 0xc7419b8b308083 0xb3c24f8531010e)))) (q (q (q (w 0x401b8099006a 0xde02f80ac806b 0x9e41e0800b0fd5 0x247401b803f00ee) (w 0x18543cf879d1216 0x12dc00b802f006a 0x1c0158c130082 0x522005c00f0006)) (q (w 0x22a007c00102da 0x242015c09104e2 0x206a00ac01504de 0x2c01ac7d304e2) (w 0x4005801f000e 0xebc1d680e2806f 0x544084403f8002 0xfc60e8407022e))) (q (q (w 0x2d201fc00100de 0xa44020c64112f2 0x16a461c80010e4e 0x1a4062803f0c06) (w 0xdc02682190a86 0xfe000800b0006 0x42405085cf1959 0x48c546806b022e)) (q (w 0x12600082190a86 0x402682fd10c9 0x2c01f810f0092 0x1d4201fc003006e) (w 0x1260008069054e 0xb74033820101ed 0x19461c80490b52 0x205a024c001018a)))))))) (q (q (q (q (q (q (w 0x15d4091404b84e2 0x121c4c281010c7e 0x3ac04e804901aa 0x2c01b804d007e) (w 0x3e0018007001e 0x2b6c469810702b9 0x37c600840314e6 0x150c00480ed09d2)) (q (w 0xde000866f0432 0x102414885a90081 0x1582002c00501f6 0x1a41db8115012e) (w 0x181c30488d300f6 0xac00280190102 0x864007866f006e 0x2c00180070a86))) (q (q (w 0x9bc3f640038002 0xc00580071036 0x130406980248007 0x250404a803a800b) (w 0x24143d288c10eee 0x24e43cf80050f3a 0xc06680af0c2a 0x2e2888020800b)) (q (w 0x1e74482886705b6 0xc52a82b90c2a 0x24140524005800a 0x1e74038891d0eee) (w 0x3e30a81050f3e 0x2784261806d008d 0x20c64683490782 0x1a00cc0030d96)))) (q (q (q (w 0x4002801f006a 0xc00c81b0804b 0x6408280708033 0x250448e879d120a) (w 0x13400186150f3e 0x160c08005004a 0x1a00cc0030045 0x24dc055402381b2)) (q (w 0x92c1268291026a 0xacc5f582ed18e6 0x1400180270052 0x6452a82cf1232) (w 0x124402b40258002 0x1c40808c65189e 0xae432b8867083e 0x242c0c0891d0232))) (q (q (w 0x25043ce890514aa 0x9406786150f3e 0x9602680190006 0x107c0e0838f0ea1) (w 0x1e8449b829b0532 0x8c09985870c2a 0x1c20c80270056 0x9400284d90006)) (q (w 0x15c63240278002 0x216401e81e100e2 0x2414485808d0032 0x60448e81190f3a) (w 0xc30a879f1282 0xa600080270012 0x31940f080531149 0x107c038805d05c6))))) (q (q (q (q (w 0x247448281190052 0x1e7c3ce89411216 0x9c01281810c2a 0xa600080030012) (w 0xbe41e081e10d19 0xd64248859062e 0xa6c0a28c330e3d 0x30441e8587126e)) (q (w 0x1e7c48e81e71282 0x107c3ce89050d5e 0x294201bc01d0c2a 0x3c418b85870426) (w 0xaec2698ac5107e 0x78434b870904f6 0x1abc20f803714a6 0x24744a0803503ce))) (q (q (w 0x24143d2872b0e1a 0x18543cf890b0f3a 0x6ec5284035803a 0x1a6c22e868f051a) (w 0x10c189867f18f6 0xb044998071081e 0x250438689050146 0x18544c0879f0f3a)) (q (w 0x30c02c8055044a 0x34048809b010a 0x2401280270052 0x14ea004c0010006) (w 0x250410983170096 0x1e7c49b8491091e 0xac30a85870f42 0x3600e813301aa)))) (q (q (q (w 0x1c7c39d85b107dd 0x1abc53788b30bba 0x123c3c589050532 0x1e741a189370922) (w 0x342c387a10f4a 0x35401181330c2a 0x9401380090056 0x1c0c0800509b2)) (q (w 0x32c00040058006 0x185408280b28013 0x2006c003000a 0x79c008402381ea) (w 0xd244f088670d5e 0x34011882d01de 0x1e7c48e807500de 0x2430a879d120a))) (q (q (w 0x40018005000e 0x144000400d809a 0x14004801b001a 0x30fc13c80a88013) (w 0x13d40f9400d805e 0x31ac19b87a309e6 0x23c01684a7055a 0x460008aa3087e)) (q (w 0x120420f80130f99 0x161c3d089370906 0x1b74018807110ce 0x1e7c3d28941123a) (w 0x1e3464280110c2a 0xc0068039096e 0x24550802f002e 0x260008005000e)))))) (q (q (q (q (w 0x1340048003001d 0x15e40c289e4801b 0x1fac2c38857189e 0x1e7c4a0885900e2) (w 0x3e30a87a50f16 0x2a008c00310cd 0x24c0f081e715ae 0xeec007801114a6)) (q (w 0x247400c8007034e 0x18543cf879d120a 0x2e0048003000a 0x1854005805b0171) (w 0x13404680030012 0x7c14380348017 0x234005882d002a 0xc0028009000e))) (q (q (w 0x6000800d09b2 0x10b405c83c1023d 0x1e7c48e890b0f3a 0x1fda005c0030c2a) (w 0x82006c7dd04f2 0x161c3d089370066 0x2c04983c1001a 0xbc30a879f123a)) (q (w 0x1400180070002 0xe10780018012 0x27ea002c6350001 0x2de44324007803a) (w 0x34424080070386 0x1e7c4a0891d0202 0x24dc000827f0c2a 0x13400280031872)))) (w 0x8a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h43 h44 h50 h52 h58 h59 h61 h63 h64 h92 h107 h114 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u96 := (R (R (R Z4092 u32 32) u43 43) u107 107)
  have good : Claims4 f s2438535 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4051,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1158,Z2049,Z2907⟩,⟨⟨Z501,Z4145,Z501,Z501⟩,Z1430,Z2337,Z3333⟩,⟨(R u71 Z726 71),(R u65 Z1673 65),Z2486,Z3579⟩,⟨Z951,Z1880,(R u50 Z2760 50),Z3824⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4072,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u57 Z1225 57),Z2135,(R (R Z3099 u122 122) u123 123)⟩,⟨(R Z576 u92 92),(R Z1502 u32 32),Z2362,Z3386⟩,⟨(R u1 Z798 1),Z1724,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3633⟩,⟨Z1009,(R u6 Z1924 6),(R Z2800 u114 114),Z3860⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4104,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1293 u58 58),Z2261,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u6 Z638 6),(R u63 Z1552 63),(R u63 Z2385 63),Z3469⟩,⟨(R u50 Z860 50),(R (R Z1798 u67 67) u107 107),Z2679,Z3708⟩,⟨(R u6 Z1073 6),(R u7 Z1968 7),Z2829,Z3883⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R Z4124 u43 43) u107 107),(R Z443 u2 2),(R Z443 u2 2)⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),Z2287,(R u96 Z3303 96)⟩,⟨(R u70 Z677 70),(R u96 Z1627 96),(R (R Z2458 u44 44) u64 64),Z3519⟩,⟨Z916,Z1841,Z2707,Z3763⟩,⟨(R u7 Z1120 7),Z2005,(R (R Z2884 u52 52) u64 64),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4055,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1187 u8 8) u32 32),(R Z2061 u72 72),Z2911⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z4156,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R Z1451 u61 61),Z2342,Z3341⟩,⟨Z735,Z1694,(R u57 (R u50 Z2496 50) 57),Z3586⟩,⟨(R Z975 u52 52),Z1889,Z2767,Z3828⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4078,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1232 57),(R Z2142 u58 58),(R (R Z3103 u92 92) u123 123)⟩,⟨Z580,(R u96 Z1510 96),Z2367,Z3415⟩,⟨(R u1 Z811 1),(R (R Z1744 u66 66) u114 114),Z2607,Z3654⟩,⟨(R Z1025 u5 5),(R u70 Z1940 70),Z2806,Z3866⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4109,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),Z2265,(R u125 Z3187 125)⟩,⟨(R u6 Z647 6),(R u96 Z1562 96),(R u63 Z2398 63),Z3477⟩,⟨Z873,(R (R Z1824 u44 44) u52 52),Z2683,Z3715⟩,⟨(R u70 Z1086 70),(R u7 Z1976 7),Z2838,Z4016⟩⟩,⟨⟨⟨Z457,(R (R Z4129 u43 43) u107 107),Z457,Z457⟩,Z1378,(R Z2301 u61 61),Z3307⟩,⟨(R u7 Z694 7),(R u96 (R Z1635 u92 92) 96),Z2466,Z3547⟩,⟨Z925,Z1848,(R Z2722 u61 61),Z3780⟩,⟨(R u7 Z1127 7),Z2023,Z2889,Z4036⟩⟩⟩,⟨⟨⟨⟨Z161,Z4060,Z161,Z161⟩,(R u96 Z1198 96),(R u57 Z2072 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z551 u44 44),Z4162,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1481,Z2348,Z3373⟩,⟨(R (R Z760 u8 8) u32 32),(R u50 Z1701 50),(R u57 Z2503 57),Z3596⟩,⟨Z984,(R u6 Z1909 6),Z2777,Z3835⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4082,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1274,Z2158,(R u125 (R u121 Z3138 121) 125)⟩,⟨(R Z601 u5 5),(R u96 Z1520 96),Z2372,Z3433⟩,⟨(R u65 Z830 65),Z1752,Z2627,Z3663⟩,⟨(R Z1054 u69 69),(R u70 Z1947 70),(R u63 Z2814 63),Z3875⟩⟩,⟨⟨⟨Z424,Z4114,Z424,Z424⟩,(R (R Z1321 u92 92) u122 122),Z2269,(R Z3210 u122 122)⟩,⟨(R u6 Z653 6),Z1571,(R (R Z2429 u107 107) u127 127),Z3500⟩,⟨(R (R Z895 u66 66) u114 114),Z1830,Z2693,Z3746⟩,⟨(R u70 Z1099 70),(R u71 Z1991 71),(R Z2853 u127 127),Z4021⟩⟩,⟨⟨⟨Z466,Z4135,Z466,Z466⟩,Z1385,(R Z2324 u105 105),(R Z3311 u127 127)⟩,⟨(R u7 Z701 7),(R u96 (R Z1639 u92 92) 96),Z2474,Z3566⟩,⟨Z931,Z1852,(R u125 Z2735 125),Z3787⟩,⟨(R u71 Z1142 71),(R Z2034 u8 8),Z2896,Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4066,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u96 Z1207 96),Z2117,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z557,Z1490,Z2358,Z3380⟩,⟨(R u96 Z781 96),(R u50 Z1710 50),(R u50 Z2548 50),Z3611⟩,⟨Z1000,(R u6 Z1918 6),Z2787,Z3841⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4087,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1283,(R (R Z2166 u105 105) u122 122),(R (R u125 Z3155 125) u127 127)⟩,⟨(R Z628 u69 69),Z1534,Z2378,Z3441⟩,⟨(R u50 Z849 50),Z1778,(R (R Z2642 u113 113) u123 123),Z3689⟩,⟨(R u6 Z1063 6),Z1952,(R u63 Z2820 63),Z3879⟩⟩,⟨⟨⟨Z434,Z4119,Z434,Z434⟩,(R Z1346 u59 59),(R Z2274 u107 107),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨(R u70 Z670 70),(R u96 Z1617 96),Z2435,Z3509⟩,⟨Z902,Z1836,(R Z2697 u114 114),Z3759⟩,⟨Z1105,(R u71 Z2000 71),Z2862,Z4026⟩⟩,⟨⟨⟨Z474,Z4141,Z474,Z474⟩,Z1395,Z2333,Z3320⟩,⟨(R u71 Z717 71),(R u1 Z1650 1),Z2482,Z3572⟩,⟨Z942,Z1869,Z2755,Z3805⟩,⟨(R u71 Z1150 71),Z2040,Z2902,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4052,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1163,Z2051,Z2908⟩,⟨⟨Z503,Z4153,Z503,Z503⟩,Z1431,Z2339,Z3335⟩,⟨(R u71 Z729 71),(R u65 Z1679 65),Z2487,Z3581⟩,⟨Z952,Z1881,Z2761,Z3825⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4073,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u57 Z1226 57),(R (R Z2138 u44 44) u58 58),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨(R Z577 u92 92),(R Z1505 u32 32),Z2363,Z3388⟩,⟨(R u1 Z802 1),Z1730,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3635⟩,⟨Z1013,(R u6 Z1925 6),(R Z2801 u114 114),Z3861⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4105,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1294 u58 58),Z2262,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u6 Z641 6),(R u63 Z1553 63),(R u63 Z2390 63),Z3470⟩,⟨(R u50 Z863 50),Z1799,Z2680,Z3710⟩,⟨(R u6 Z1074 6),(R u7 Z1971 7),Z2833,Z3884⟩⟩,⟨⟨⟨Z450,(R (R Z4126 u43 43) u107 107),Z450,Z450⟩,(R (R Z1373 u92 92) u123 123),(R Z2297 u61 61),Z3304⟩,⟨(R u70 Z679 70),(R u96 Z1628 96),(R Z2459 u64 64),Z3521⟩,⟨(R Z919 u3 3),Z1843,Z2712,Z3775⟩,⟨(R u7 Z1122 7),Z2011,(R (R Z2885 u52 52) u64 64),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4057,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1189 u8 8) u32 32),(R Z2062 u72 72),(R u57 Z2926 57)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4158,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R Z1453 u61 61),Z2343,Z3351⟩,⟨Z739,Z1695,(R u57 (R u50 Z2497 50) 57),Z3589⟩,⟨(R Z977 u52 52),Z1890,Z2768,Z3829⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4079,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u57 Z1234 57),(R (R Z2143 u44 44) u58 58),(R (R Z3104 u92 92) u122 122)⟩,⟨Z590,(R u96 Z1511 96),Z2368,Z3417⟩,⟨Z814,(R (R Z1745 u66 66) u114 114),(R (R Z2615 u52 52) u59 59),Z3656⟩,⟨(R Z1027 u5 5),(R u70 Z1941 70),Z2807,Z3868⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4110,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),Z2266,(R u125 Z3192 125)⟩,⟨(R u6 Z648 6),(R u96 Z1563 96),(R Z2404 u43 43),Z3483⟩,⟨Z876,(R (R Z1825 u44 44) u52 52),Z2690,Z3733⟩,⟨(R u70 Z1089 70),(R u7 Z1977 7),Z2839,Z4017⟩⟩,⟨⟨⟨Z459,(R (R Z4130 u43 43) u107 107),Z459,Z459⟩,Z1379,(R Z2302 u61 61),(R u96 Z3308 96)⟩,⟨(R u7 Z695 7),(R u96 (R Z1636 u92 92) 96),Z2467,Z3550⟩,⟨Z926,Z1849,(R Z2724 u61 61),Z3782⟩,⟨(R u7 Z1129 7),Z2025,Z2890,Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4061,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u96 Z1200 96),(R u57 Z2074 57),Z3052⟩,⟨⟨(R Z552 u44 44),Z4163,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1486,Z2351,Z3375⟩,⟨(R u96 Z771 96),Z1704,(R u57 Z2505 57),Z3602⟩,⟨Z990,(R u6 Z1912 6),Z2781,Z3837⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4084,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1275,Z2161,(R u125 (R u121 Z3148 121) 125)⟩,⟨(R Z602 u5 5),(R u96 Z1522 96),Z2374,Z3434⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z1768 u3 3) u43 43),Z2630,Z3665⟩,⟨(R Z1056 u69 69),(R u70 Z1949 70),(R u63 Z2815 63),Z3876⟩⟩,⟨⟨⟨Z425,Z4115,Z425,Z425⟩,Z1322,(R Z2270 u107 107),(R u63 Z3231 63)⟩,⟨(R u70 Z661 70),(R Z1586 u127 127),(R (R Z2431 u107 107) u127 127),Z3501⟩,⟨(R (R Z896 u66 66) u114 114),Z1831,(R Z2694 u114 114),Z3756⟩,⟨(R u70 Z1100 70),(R u71 Z1993 71),(R Z2854 u127 127),(R (R Z4022 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4136,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1389,Z2329,Z3317⟩,⟨(R u7 Z704 7),Z1640,Z2475,Z3568⟩,⟨Z933,Z1858,(R Z2749 u113 113),Z3789⟩,⟨(R u71 Z1144 71),(R Z2035 u8 8),Z2897,Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z4067 u43 43) u107 107),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1212 u72 72),Z2122,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨Z560,Z1491,Z2359,Z3382⟩,⟨(R u96 Z784 96),(R Z1715 u2 2),(R u50 Z2551 50),Z3613⟩,⟨(R Z1001 u92 92),(R u6 Z1920 6),Z2788,Z3854⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4088,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1286,(R (R Z2167 u105 105) u122 122),Z3158⟩,⟨(R Z631 u69 69),(R u63 Z1547 63),Z2380,Z3443⟩,⟨(R u50 Z854 50),Z1784,(R (R Z2644 u113 113) u123 123),Z3690⟩,⟨(R u6 Z1065 6),Z1958,(R u63 Z2821 63),Z3880⟩⟩,⟨⟨⟨Z437,Z4120,Z437,Z437⟩,Z1365,Z2276,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨(R u70 Z673 70),(R u96 Z1621 96),Z2437,Z3510⟩,⟨Z905,Z1837,(R Z2699 u114 114),Z3760⟩,⟨(R u7 Z1113 7),(R u71 Z2002 71),(R (R Z2880 u52 52) u64 64),Z4027⟩⟩,⟨⟨⟨Z480,Z4142,Z480,Z480⟩,(R Z1396 u32 32),Z2334,Z3321⟩,⟨(R u71 Z720 71),(R u1 Z1653 1),Z2483,Z3574⟩,⟨(R Z945 u67 67),(R Z1874 u5 5),Z2756,Z3806⟩,⟨(R u71 Z1153 71),Z2043,Z2903,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z4053 u43 43) u107 107),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1176,Z2054,Z2909⟩,⟨⟨Z506,Z4154,Z506,Z506⟩,Z1439,Z2340,Z3337⟩,⟨(R u71 Z730 71),(R (R Z1687 u105 105) u113 113),(R u57 (R u50 Z2490 50) 57),Z3582⟩,⟨Z962,Z1883,Z2762,Z3826⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4074,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1229 57),(R (R Z2140 u44 44) u58 58),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨(R Z578 u92 92),(R u96 Z1508 96),Z2365,Z3390⟩,⟨(R u1 Z804 1),(R (R Z1742 u66 66) u114 114),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3645⟩,⟨Z1019,(R u70 Z1935 70),(R Z2802 u114 114),Z3862⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4107,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1295 u58 58),Z2263,(R (R Z3183 u58 58) u61 61)⟩,⟨(R u6 Z642 6),(R Z1555 u32 32),(R u63 Z2392 63),Z3472⟩,⟨(R Z866 u2 2),Z1800,Z2681,Z3712⟩,⟨(R u6 Z1076 6),(R u7 Z1973 7),Z2835,Z3885⟩⟩,⟨⟨⟨Z451,(R (R Z4127 u43 43) u107 107),Z451,Z451⟩,(R (R Z1374 u89 89) u123 123),(R Z2299 u61 61),(R u96 Z3305 96)⟩,⟨Z686,(R u96 Z1629 96),(R (R Z2460 u44 44) u64 64),Z3524⟩,⟨(R Z921 u3 3),Z1846,Z2713,Z3776⟩,⟨(R u7 Z1124 7),Z2019,Z2886,Z4033⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4058,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u96 Z1194 96),(R Z2063 u72 72),(R u57 Z2927 57)⟩,⟨⟨Z527,Z4159,Z527,Z527⟩,(R Z1454 u61 61),Z2345,Z3352⟩,⟨Z746,(R u50 Z1696 50),(R u57 Z2499 57),Z3591⟩,⟨Z978,(R Z1901 u69 69),(R u50 Z2770 50),Z3830⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z4080 u43 43) u107 107),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1235 57),Z2154,(R u125 (R u121 Z3136 121) 125)⟩,⟨Z596,(R u96 Z1518 96),Z2369,Z3425⟩,⟨(R u65 Z821 65),Z1746,(R (R Z2616 u52 52) u59 59),Z3658⟩,⟨Z1045,(R u70 Z1944 70),(R u63 Z2808 63),Z3873⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4111,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),Z2267,(R u125 Z3193 125)⟩,⟨(R u6 Z650 6),(R u96 Z1565 96),Z2410,Z3489⟩,⟨Z882,Z1827,Z2691,Z3735⟩,⟨(R u70 Z1095 70),(R u7 Z1978 7),Z2844,Z4018⟩⟩,⟨⟨⟨Z460,Z4132,Z460,Z460⟩,Z1383,(R u125 Z2305 125),(R u96 Z3309 96)⟩,⟨(R u7 Z697 7),(R u96 Z1637 96),Z2468,Z3563⟩,⟨Z928,Z1850,(R Z2725 u61 61),Z3784⟩,⟨(R u7 Z1130 7),Z2028,Z2892,(R (R Z4038 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨Z187,Z4063,Z187,Z187⟩,Z1202,(R u57 Z2081 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z553 u44 44),Z4165,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1487,Z2356,Z3376⟩,⟨(R u96 Z775 96),(R u50 Z1705 50),(R u57 Z2506 57),Z3603⟩,⟨(R Z998 u92 92),(R u6 Z1914 6),Z2782,Z3839⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4085,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1277,(R (R Z2164 u105 105) u122 122),(R u125 (R u121 Z3149 121) 125)⟩,⟨Z610,(R u96 Z1523 96),Z2376,Z3437⟩,⟨Z845,Z1773,Z2639,Z3668⟩,⟨Z1057,(R u70 Z1950 70),(R u63 Z2817 63),Z3877⟩⟩,⟨⟨⟨Z431,Z4117,Z431,Z431⟩,(R Z1344 u59 59),(R Z2271 u107 107),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨(R u70 Z664 70),(R u96 Z1615 96),(R (R Z2433 u107 107) u127 127),Z3505⟩,⟨Z898,Z1833,(R Z2695 u114 114),Z3757⟩,⟨(R u70 Z1102 70),(R u71 Z1994 71),(R Z2856 u127 127),Z4023⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4137,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1390,Z2330,Z3318⟩,⟨(R u7 Z706 7),(R u1 Z1644 1),Z2476,Z3569⟩,⟨Z937,Z1860,Z2753,Z3801⟩,⟨(R u71 Z1146 71),Z2038,Z2898,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4069,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 Z1220 57),Z2124,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨Z566,Z1499,Z2360,Z3384⟩,⟨(R Z787 u72 72),Z1720,(R u50 Z2560 50),Z3620⟩,⟨(R Z1002 u92 92),(R u6 Z1921 6),Z2793,Z3858⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4102,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1291 u58 58),(R (R Z2168 u105 105) u122 122),Z3178⟩,⟨Z633,(R u63 Z1549 63),Z2381,Z3445⟩,⟨Z856,(R (R Z1794 u67 67) u107 107),(R (R Z2646 u113 113) u123 123),Z3696⟩,⟨(R u6 Z1067 6),(R u7 Z1965 7),(R u63 Z2823 63),Z3881⟩⟩,⟨⟨⟨Z440,Z4121,Z440,Z440⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),Z2280,Z3301⟩,⟨(R u70 Z674 70),(R u96 Z1622 96),Z2439,Z3512⟩,⟨Z907,Z1839,Z2700,Z3761⟩,⟨(R u7 Z1116 7),(R u71 Z2003 71),(R (R Z2881 u52 52) u64 64),Z4028⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u43 43),Z4143,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R Z1400 u32 32),Z2335,Z3328⟩,⟨(R u71 Z721 71),(R u1 Z1655 1),Z2484,Z3575⟩,⟨(R Z947 u67 67),(R Z1875 u5 5),(R u50 Z2758 50),Z3817⟩,⟨(R u71 Z1155 71),Z2045,Z2904,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4054,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1184 u8 8) u32 32),(R Z2059 u72 72),Z2910⟩,⟨⟨Z512,Z4155,Z512,Z512⟩,(R Z1450 u61 61),Z2341,Z3339⟩,⟨(R u71 Z732 71),Z1693,(R u57 (R u50 Z2493 50) 57),Z3585⟩,⟨(R Z973 u52 52),Z1884,(R u50 Z2764 50),Z3827⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4075,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1231 57),(R (R Z2141 u44 44) u58 58),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨(R Z579 u92 92),(R u96 Z1509 96),Z2366,Z3413⟩,⟨(R u1 Z806 1),(R (R Z1743 u66 66) u114 114),Z2594,Z3651⟩,⟨Z1022,(R u70 Z1938 70),(R Z2804 u114 114),Z3863⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4108,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1312,Z2264,(R u125 Z3186 125)⟩,⟨(R u6 Z644 6),(R u96 Z1561 96),(R u63 Z2396 63),Z3473⟩,⟨Z872,(R (R Z1823 u44 44) u52 52),Z2682,Z3713⟩,⟨(R u6 Z1077 6),(R u7 Z1974 7),Z2836,Z4015⟩⟩,⟨⟨⟨Z453,(R (R Z4128 u43 43) u107 107),Z453,Z453⟩,Z1377,(R Z2300 u61 61),(R u96 Z3306 96)⟩,⟨(R u7 Z688 7),(R u96 (R Z1634 u92 92) 96),(R (R Z2461 u44 44) u64 64),Z3546⟩,⟨(R Z924 u3 3),Z1847,(R Z2721 u61 61),Z3778⟩,⟨(R u7 Z1126 7),Z2022,Z2888,Z4034⟩⟩⟩,⟨⟨⟨⟨Z141,Z4059,Z141,Z141⟩,Z1196,(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨⟨(R Z550 u44 44),Z4160,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1475 u89 89),Z2346,Z3372⟩,⟨Z752,Z1698,(R u57 Z2502 57),Z3593⟩,⟨Z981,Z1905,(R u50 Z2771 50),Z3833⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4081,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1269,Z2156,(R u125 (R u121 Z3137 121) 125)⟩,⟨Z599,(R u96 Z1519 96),Z2371,Z3427⟩,⟨(R u65 Z824 65),Z1749,(R (R Z2618 u52 52) u59 59),Z3661⟩,⟨(R Z1051 u69 69),(R u70 Z1946 70),(R u63 Z2811 63),Z3874⟩⟩,⟨⟨⟨Z421,(R (R Z4113 u43 43) u107 107),Z421,Z421⟩,(R (R Z1320 u89 89) u122 122),Z2268,(R u125 Z3194 125)⟩,⟨(R u6 Z651 6),(R u96 Z1566 96),Z2412,Z3491⟩,⟨(R (R Z894 u66 66) u114 114),Z1828,Z2692,Z3737⟩,⟨(R u70 Z1097 70),(R u71 Z1988 71),Z2845,Z4020⟩⟩,⟨⟨⟨Z463,Z4134,Z463,Z463⟩,Z1384,(R u125 Z2318 125),(R u96 Z3310 96)⟩,⟨(R u7 Z700 7),(R u96 (R Z1638 u92 92) 96),Z2472,Z3564⟩,⟨Z929,Z1851,(R Z2726 u61 61),Z3786⟩,⟨(R u71 Z1139 71),(R Z2033 u8 8),Z2893,Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4065,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u96 Z1204 96),(R u57 Z2083 57),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨Z554,Z1488,Z2357,Z3378⟩,⟨(R u96 Z777 96),(R u50 Z1707 50),(R u50 Z2547 50),Z3610⟩,⟨(R Z999 u92 92),(R u6 Z1915 6),Z2783,Z3840⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4086,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1280,(R Z2165 u105 105),(R u125 (R u121 Z3150 121) 125)⟩,⟨(R Z627 u69 69),Z1532,Z2377,Z3439⟩,⟨Z847,Z1775,(R (R Z2641 u113 113) u123 123),Z3670⟩,⟨(R u6 Z1060 6),(R u70 Z1951 70),Z2819,Z3878⟩⟩,⟨⟨⟨Z433,Z4118,Z433,Z433⟩,(R Z1345 u59 59),(R Z2273 u107 107),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨(R u70 Z667 70),(R u96 Z1616 96),(R (R Z2434 u107 107) u127 127),Z3508⟩,⟨Z900,Z1834,(R Z2696 u114 114),Z3758⟩,⟨(R u70 Z1103 70),(R u71 Z1997 71),Z2859,Z4024⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4138,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1391,Z2332,Z3319⟩,⟨(R u71 Z714 71),(R u1 Z1647 1),Z2479,Z3570⟩,⟨Z939,Z1866,(R u50 Z2754 50),Z3803⟩,⟨(R u71 Z1148 71),Z2039,Z2901,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4071,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u57 Z1223 57),Z2126,Z3095⟩,⟨(R Z574 u92 92),Z1500,Z2361,Z3385⟩,⟨(R u1 Z795 1),Z1721,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3632⟩,⟨(R Z1003 u92 92),(R u6 Z1923 6),Z2794,Z3859⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R Z4103 u43 43) u107 107),(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1292 u58 58),Z2260,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u6 Z635 6),(R u63 Z1550 63),Z2382,Z3446⟩,⟨(R u50 Z858 50),(R (R Z1796 u67 67) u107 107),Z2678,Z3707⟩,⟨(R u6 Z1071 6),(R u7 Z1967 7),(R u63 Z2824 63),Z3882⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z4123 u43 43) u107 107),(R Z442 u2 2),(R Z442 u2 2)⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),Z2283,Z3302⟩,⟨(R u70 Z676 70),(R u96 Z1623 96),(R (R Z2456 u44 44) u64 64),Z3517⟩,⟨Z913,Z1840,Z2703,Z3762⟩,⟨(R u7 Z1118 7),(R u71 Z2004 71),(R Z2883 u64 64),Z4029⟩⟩,⟨⟨⟨(R (R Z500 u3 3) u43 43),Z4144,(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,Z1428,Z2336,Z3331⟩,⟨(R u71 Z723 71),(R u65 Z1670 65),Z2485,Z3577⟩,⟨(R Z950 u67 67),Z1879,(R u50 Z2759 50),Z3823⟩,⟨(R u71 Z1156 71),Z2048,Z2906,Z4049⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
