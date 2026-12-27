import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2304538 : Store4 := (node (node (node (node (node (lf 286739) (lf 417811) (lf 990910679573217428) (lf 3473717)) (node (lf 10330428896601853558792) (lf 11584834533905444192282) (lf 15772442819) (lf 3424627)) (node (lf 12013854883) (lf 106115288670369) (lf 132507057873101) (lf 1638472)) (node (lf 129205167055019) (lf 181426532745291) (lf 16980476092) (lf 129205167055019))) (node (node (lf 630813) (lf 34638307581975) (lf 14832787659) (lf 3408193)) (node (lf 102815008776339) (lf 8389107771) (lf 62129454243881) (lf 3473789)) (node (lf 56628003282983) (lf 15235342531) (lf 7449960551) (lf 131956831289446)) (node (lf 11879686309) (lf 7315628109) (lf 3449251) (lf 11879686309))) (node (node (lf 82814444134824463330082835) (lf 35737953558569) (lf 2072797) (lf 3391829)) (node (lf 14832345243) (lf 864795044787617948) (lf 132506789159081) (lf 131951596797976)) (node (lf 819750800968704162) (lf 1630279) (lf 1085497268139327664) (lf 819750800968704162)) (node (lf 7449600047) (lf 62127843418185) (lf 3260687) (lf 7449600047))) (node (node (lf 85772108734610) (lf 106115288719513) (lf 14765719760) (lf 3408231)) (node (lf 10805829785) (lf 106115691372703) (lf 129207851638955) (lf 126456051843126)) (node (lf 101716705222793) (lf 12101532530700077023240) (lf 206716307046456) (lf 101716705222793)) (node (lf 97318524526761) (lf 680003) (lf 3178789) (lf 97318524526761)))) (node (node (node (lf 1335443) (lf 12282388627) (lf 188021991850006) (lf 3424567)) (node (lf 101715631349909) (lf 855787295844221098) (lf 13208364209916567371846) (lf 3408249)) (node (lf 8338730055520019054755) (lf 869299194305052832) (lf 139104396091597) (lf 138551887888456)) (node (lf 1417261) (lf 13893198019) (lf 909375) (lf 1417261))) (node (node (lf 1679517) (lf 105015777091751) (lf 14765670602) (lf 3490115)) (node (lf 837756402579759250) (lf 4362575901) (lf 66528037642313) (lf 3408255)) (node (lf 10846928735012546469922) (lf 1613893) (lf 1974385) (lf 136355548954736)) (node (lf 15906218149) (lf 14027432133) (lf 3383707) (lf 15906218149))) (node (node (lf 12013756563) (lf 66524279136297) (lf 14832803997) (lf 3408215)) (node (lf 12684861589) (lf 35738356244535) (lf 1080992019110232232) (lf 109962437656616)) (node (lf 1035927981531652258) (lf 1468229558448218178) (lf 811091) (lf 1035927981531652258)) (node (lf 12819226795) (lf 14027448521) (lf 3178773) (lf 12819226795))) (node (node (lf 1677910035) (lf 136901614297241) (lf 14497218720) (lf 3391851)) (node (lf 12953329817) (lf 864796144030826654) (lf 1062978719843958954) (lf 105565599039546)) (node (lf 8560118005452542083208) (lf 128107132035269) (lf 16712007864) (lf 8560118005452542083208)) (node (lf 132503030849705) (lf 14295916691) (lf 3309863) (lf 132503030849705)))) (node (node (node (lf 40134926082057) (lf 1387141674337452068) (lf 136903762026697) (lf 3359035)) (node (lf 7969822190145161560200) (lf 855786745484361882) (lf 127558852821190) (lf 3506553)) (node (lf 1315075283132653602) (lf 4765294659) (lf 1080994218401956012) (lf 136353669906516)) (node (lf 3288703013) (lf 1679437) (lf 3195139) (lf 3288703013))) (node (node (lf 1433759) (lf 828762948696850582) (lf 14094516378) (lf 3342661)) (node (lf 2214830101) (lf 8389107741) (lf 136905372803303) (lf 92369177608216)) (node (lf 127004935774371) (lf 1459208065542299714) (lf 13577312605488510992432) (lf 127004935774371)) (node (lf 3288719399) (lf 15906480325) (lf 3195149) (lf 3288719399))) (node (node (lf 1946361877) (lf 8120705081) (lf 16980353237) (lf 3195229)) (node (lf 10671579287) (lf 4228341815) (lf 61030211084331) (lf 128654135607336)) (node (lf 26940786647049) (lf 127007486173379) (lf 1859795) (lf 26940786647049)) (node (lf 35737416622121) (lf 132505178579145) (lf 3424537) (lf 35737416622121))) (node (node (lf 100615582834835) (lf 136901614182553) (lf 6913024067) (lf 3309933)) (node (lf 6644080675) (lf 11806208975238779568160) (lf 62129722712141) (lf 116561118134336)) (node (lf 10994520702001000833058) (lf 8560262142083443769540) (lf 136904768684216) (lf 10994520702001000833058)) (node (lf 132504104607917) (lf 51132995624981) (lf 3162411) (lf 132504104607917)))) (node (node (node (lf 11275534473) (lf 1387141674337337364) (lf 14564270233) (lf 3277119)) (node (lf 87421711769747) (lf 35738222026781) (lf 127008761233574) (lf 3375485)) (node (lf 11544076450) (lf 13356277955) (lf 7584211051) (lf 1966192)) (node (lf 11879686315) (lf 6241787981) (lf 3293443) (lf 11879686315))) (node (node (lf 1543675923) (lf 4362543159) (lf 1567303803253391388) (lf 3162443)) (node (lf 6241624093) (lf 139100906021037) (lf 136904835915945) (lf 116558433779736)) (node (lf 100617059360931) (lf 112163609419970) (lf 132507057856721) (lf 100617059360931)) (node (lf 4228243499) (lf 14027448519) (lf 3326221) (lf 4228243499))) (node (node (lf 10182981046451145187346) (lf 66524816023593) (lf 139103053717661) (lf 3514795)) (node (lf 1318945) (lf 106115691405495) (lf 13355938164705535475754) (lf 102266795671606)) (node (lf 89464347826477860678582280) (lf 126457663250626) (lf 2039929) (lf 89464347826477860678582280)) (node (lf 62126769446957) (lf 1728595) (lf 3277083) (lf 62126769446957))) (node (node (lf 100065759912082) (lf 34638710399019) (lf 13060772241828601151522) (lf 3457393)) (node (lf 6644129827) (lf 106115691389105) (lf 68727060930637) (lf 131954281152576)) (node (lf 129204227498147) (lf 8560262142083443769480) (lf 208915598770236) (lf 129204227498147)) (node (lf 1466419) (lf 1531270608053633044) (lf 3178801) (lf 1466419))))) (node (node (node (node (lf 548883) (lf 3959873587) (lf 990909030104334484) (lf 3506485)) (node (lf 10330428900450345598984) (lf 103916399648923) (lf 15772442787) (lf 3473779)) (node (lf 15235080355) (lf 7121298999747529801888) (lf 132507057873069) (lf 126457259802696)) (node (lf 129205167022243) (lf 13893214411) (lf 16980345020) (lf 129205167022243))) (node (node (lf 630829) (lf 11437260579666835947558) (lf 14832787611) (lf 3440961)) (node (lf 10671579283) (lf 68723570860077) (lf 66527500755017) (lf 3539325)) (node (lf 56628540153895) (lf 14161633475) (lf 61030076833839) (lf 138553901154406)) (node (lf 12685025453) (lf 13758980293) (lf 3482023) (lf 12685025453))) (node (node (lf 10134659219) (lf 35737953558553) (lf 1810589) (lf 3424597)) (node (lf 10805813397) (lf 1135011022429847708) (lf 136904835670185) (lf 138548666662936)) (node (lf 1035923583082487970) (lf 4899528771) (lf 132506990543024) (lf 1035923583082487970)) (node (lf 11879702695) (lf 184723389907016) (lf 3293455) (lf 11879702695))) (node (node (lf 116558702747794) (lf 136902151184567) (lf 120960776274080) (lf 3424615)) (node (lf 12953329823) (lf 105015911309487) (lf 129758144512202) (lf 128655075131446)) (node (lf 6789194545579406164104) (lf 12101532530700077006856) (lf 206716307046456) (lf 6789194545579406164104)) (node (lf 106114751783085) (lf 679955) (lf 3195173) (lf 106114751783085)))) (node (node (node (lf 1597587) (lf 12550824099) (lf 14564368585) (lf 3473719)) (node (lf 101715631349897) (lf 855787295844221082) (lf 13208364209916567371814) (lf 3424633)) (node (lf 1351717) (lf 869299194036617376) (lf 139104396091565) (lf 1736788)) (node (lf 3020251173) (lf 15772278987) (lf 25636487230) (lf 3020251173))) (node (node (lf 1679533) (lf 105015777091735) (lf 14765670554) (lf 3178821)) (node (lf 1286173) (lf 8389140541) (lf 66528037642281) (lf 3441023)) (node (lf 10847144907794660253730) (lf 46734143692867) (lf 62129856946281) (lf 138554572243056)) (node (lf 15906349229) (lf 14832771277) (lf 3178761) (lf 15906349229))) (node (node (lf 7748434236364146507923) (lf 66524279136281) (lf 16980353229) (lf 3424599)) (node (lf 14832607389) (lf 4362592315) (lf 1117020816129196200) (lf 116559507521576)) (node (lf 1384489) (lf 113812943986883) (lf 811059) (lf 1384489)) (node (lf 12819226791) (lf 132505178595529) (lf 3277077) (lf 12819226791))) (node (node (lf 3691192343) (lf 106115288604825) (lf 120960776274080) (lf 3441003)) (node (lf 864779649745649816) (lf 1581121) (lf 129207784521898) (lf 116560715481146)) (node (lf 8560118009301034123400) (lf 128107668906181) (lf 16711876792) (lf 8560118009301034123400)) (node (lf 132504104607919) (lf 1728707) (lf 3408169) (lf 132504104607919)))) (node (node (node (lf 145140366901257) (lf 1387141674337452052) (lf 119311307448473) (lf 3391803)) (node (lf 1269787) (lf 1548349) (lf 127558852821158) (lf 3539321)) (node (lf 95119098552483) (lf 5033730115) (lf 1135037413930401964) (lf 138552693194836)) (node (lf 4094042157) (lf 5167996997) (lf 3219847) (lf 4094042157))) (node (node (lf 1695903) (lf 855785096552431766) (lf 1810525) (lf 3227975)) (node (lf 6241394717) (lf 106115557187757) (lf 132506789404873) (lf 100065759117336)) (node (lf 100617059377319) (lf 1459212463857246274) (lf 13577312605488510795824) (lf 100617059377319)) (node (lf 4228259887) (lf 15906611405) (lf 3244301) (lf 4228259887))) (node (node (lf 46731190542357) (lf 3825541145) (lf 14832803997) (lf 3277149)) (node (lf 12819095707) (lf 4228341807) (lf 59930565173291) (lf 131952670539816)) (node (lf 57728186064937) (lf 113263121064130) (lf 1859763) (lf 57728186064937)) (node (lf 62125695688745) (lf 16174948557) (lf 3490073) (lf 62125695688745))) (node (node (lf 100615985504407) (lf 864792845495894168) (lf 6913024035) (lf 3285391)) (node (lf 2886000675) (lf 11806208975238511067168) (lf 62129722712109) (lf 1572928)) (node (lf 10994736874783114616866) (lf 7969930299079227113608) (lf 2072701) (lf 10994736874783114616866)) (node (lf 132504104607913) (lf 51132995510293) (lf 3195179) (lf 132504104607913)))) (node (node (node (lf 13423018121) (lf 1499191) (lf 16711884953) (lf 3309887)) (node (lf 10671595675) (lf 68723839311931) (lf 1908841) (lf 3391869)) (node (lf 11544101029) (lf 13624713411) (lf 62129856929839) (lf 2031736)) (node (lf 11611234469) (lf 7315529805) (lf 3326211) (lf 11611234469))) (node (node (lf 1812111379) (lf 3825655849) (lf 1567320846287601692) (lf 3342667)) (node (lf 10805813403) (lf 139100906021021) (lf 128108608430249) (lf 1245208)) (node (lf 127005338427555) (lf 116561655931074) (lf 132506789224625) (lf 127005338427555)) (node (lf 7449468971) (lf 13893198023) (lf 3162383) (lf 7449468971))) (node (node (lf 117108257235091) (lf 66524816023577) (lf 14832836817) (lf 3162467)) (node (lf 158331889221656) (lf 106115691405487) (lf 13355938164705535279146) (lf 105565330604086)) (node (lf 89464347826477860678565896) (lf 1646665) (lf 25233924200) (lf 89464347826477860678565896)) (node (lf 62126769446953) (lf 696403) (lf 3178785) (lf 62126769446953))) (node (node (lf 100066162573463) (lf 11584834534455804051498) (lf 15772475619) (lf 3482023)) (node (lf 11208532131) (lf 106115691389089) (lf 68727060930605) (lf 136352327729216)) (node (lf 129205167038635) (lf 8560262142083443753096) (lf 208915598639164) (lf 129205167038635)) (node (lf 450611) (lf 12544200348022960848916) (lf 3375413) (lf 450611))))) (node (node (node (node (lf 548899) (lf 12550856883) (lf 680007) (lf 3359031)) (node (lf 10330428900450345582600) (lf 103916399583387) (lf 1053968771877191842) (lf 3252619)) (node (lf 12013887651) (lf 869299194305118384) (lf 139104127639757) (lf 131954818023496)) (node (lf 837765199746654370) (lf 13758980291) (lf 139104060407996) (lf 837765199746654370))) (node (node (lf 147339658756124) (lf 11437260579666835947542) (lf 14832722075) (lf 3522881)) (node (lf 12550660251) (lf 68723570860061) (lf 66527500754985) (lf 3359103)) (node (lf 56628540137507) (lf 15235375299) (lf 7449960495) (lf 131957099724906)) (node (lf 15906250925) (lf 14832738507) (lf 3514795) (lf 15906250925))) (node (node (lf 10403094675) (lf 66524816023607) (lf 14832804045) (lf 3490133)) (node (lf 12684894365) (lf 1135012671898615964) (lf 1117024664621465800) (lf 100066832859176)) (node (lf 1035927981128999074) (lf 6912811079) (lf 132506722107568) (lf 1035927981128999074)) (node (lf 12819243183) (lf 184725470322764) (lf 3326223) (lf 12819243183))) (node (node (lf 116558702772373) (lf 101717107875993) (lf 14765719712) (lf 3457383)) (node (lf 10805813401) (lf 105015911309471) (lf 129758144512170) (lf 131953610063926)) (node (lf 8560118009301034123428) (lf 128106595147973) (lf 136904835801273) (lf 8560118009301034123428)) (node (lf 132503030849709) (lf 1745107) (lf 3227941) (lf 132503030849709)))) (node (node (node (lf 1597603) (lf 12550824083) (lf 16711885013) (lf 3506487)) (node (lf 7969714099905612644488) (lf 855787295844155546) (lf 13208337187768711561254) (lf 3449251)) (node (lf 2751766563) (lf 869298094524989600) (lf 1135039063399416012) (lf 126458065109076)) (node (lf 4094009387) (lf 15772246211) (lf 3162371) (lf 4094009387))) (node (node (lf 13691617436) (lf 855785096552530086) (lf 14765605018) (lf 3227973)) (node (lf 1946378261) (lf 68723839311901) (lf 62129453998121) (lf 3473791)) (node (lf 96218610196643) (lf 46734412128323) (lf 62129856913457) (lf 138555109113976)) (node (lf 8707709976289488486564) (lf 15906513101) (lf 3227913) (lf 8707709976289488486564))) (node (node (lf 1220629) (lf 4362543145) (lf 16980353181) (lf 3490135)) (node (lf 10805829787) (lf 4362592311) (lf 1117024664621220008) (lf 1376296)) (node (lf 26940786663461) (lf 127007083520195) (lf 679987) (lf 26940786663461)) (node (lf 855780697969082534) (lf 16174948559) (lf 3277079) (lf 855780697969082534))) (node (node (lf 3691175955) (lf 136902151184553) (lf 1859683) (lf 3457387)) (node (lf 2617548835) (lf 35738356260913) (lf 1941613) (lf 1523770)) (node (lf 8560118009301034107016) (lf 128106595131529) (lf 136904768684216) (lf 8560118009301034107016)) (node (lf 106114751766697) (lf 1728659) (lf 3424553) (lf 106114751766697)))) (node (node (node (lf 145140367032329) (lf 1387139474911428628) (lf 136903762026649) (lf 3440955)) (node (lf 155033018785810) (lf 4362575931) (lf 1044962122311188646) (lf 3187075)) (node (lf 94569275629730) (lf 6644342851) (lf 1135039063399170220) (lf 1884262)) (node (lf 7315267629) (lf 6241755211) (lf 3227907) (lf 7315267629))) (node (node (lf 1695919) (lf 855784546461073558) (lf 68725718556749) (lf 3424585)) (node (lf 4093878293) (lf 106115557187741) (lf 132506789404841) (lf 105563317338136)) (node (lf 127005338443943) (lf 117111478853827) (lf 13577312605488242360368) (lf 127005338443943)) (node (lf 7449485359) (lf 8707854109071898132676) (lf 3260685) (lf 7449485359))) (node (node (lf 5704458261) (lf 8120639529) (lf 16980353181) (lf 3342685)) (node (lf 12819095703) (lf 4228309039) (lf 61030076801067) (lf 136350717116456)) (node (lf 89464347826477860678582308) (lf 126457260597442) (lf 1728691) (lf 89464347826477860678582308)) (node (lf 62126769446959) (lf 16174948553) (lf 3162395) (lf 62126769446959))) (node (node (lf 100615985488019) (lf 1116998273120665752) (lf 7181459523) (lf 3408241)) (node (lf 3422871587) (lf 11806208974138999439392) (lf 68726792478797) (lf 126456722931776)) (node (lf 102816082665643) (lf 8560226109437932765320) (lf 68726792364093) (lf 102816082665643)) (node (lf 864788446912544936) (lf 1531274456545771588) (lf 3244331) (lf 864788446912544936)))) (node (node (node (lf 13423149193) (lf 34638441930791) (lf 136903761928345) (lf 3350935)) (node (lf 10537361555) (lf 4094124077) (lf 66528037642343) (lf 3416479)) (node (lf 1368103) (lf 15235326147) (lf 7584211047) (lf 2064508)) (node (lf 12684992683) (lf 6241755205) (lf 3350935) (lf 12684992683))) (node (node (lf 5570207763) (lf 3825655833) (lf 1810645) (lf 3178833)) (node (lf 10537361557) (lf 139101174472877) (lf 136905372803273) (lf 126454038577176)) (node (lf 127005875298467) (lf 116561924366530) (lf 132506990739664) (lf 127005875298467)) (node (lf 4228243495) (lf 114363102478534) (lf 3211535) (lf 4228243495))) (node (node (lf 117108525670547) (lf 66524279021593) (lf 14832836769) (lf 3195235)) (node (lf 158333969637404) (lf 106115691405471) (lf 13355938164155175485482) (lf 116560447045686)) (node (lf 101716705222823) (lf 40136939708425) (lf 206716307046456) (lf 101716705222823)) (node (lf 11215908654132681343016) (lf 5704933443) (lf 3211553) (lf 11215908654132681343016))) (node (node (lf 100066162565266) (lf 11584834534455804051482) (lf 15504007363) (lf 3359091)) (node (lf 11476967587) (lf 106115691323553) (lf 13429734148749316948012) (lf 138551351017536)) (node (lf 102816082649251) (lf 1663051) (lf 1711436585126035516) (lf 102816082649251)) (node (lf 483379) (lf 990910679573217476) (lf 3391797) (lf 483379))))) (node (node (node (node (lf 141841429446674) (lf 12282388643) (lf 581655) (lf 3408183)) (node (lf 88520954912905) (lf 102816351084699) (lf 61029808365607) (lf 3375481)) (node (lf 15235113123) (lf 869299194305118368) (lf 139104127639725) (lf 136352864600136)) (node (lf 1053937981860438178) (lf 15772262603) (lf 139104060407996) (lf 1053937981860438178))) (node (node (lf 1417373) (lf 11437233557518980268054) (lf 14161633435) (lf 3547567)) (node (lf 12550627475) (lf 4362575917) (lf 57731273269289) (lf 3383707)) (node (lf 56628540203047) (lf 8338874188302428700867) (lf 7449927727) (lf 138554169589866)) (node (lf 12684992677) (lf 15906480331) (lf 3547567) (lf 12684992677))) (node (node (lf 10403111059) (lf 31339772715033) (lf 16980353237) (lf 3359063)) (node (lf 14832378013) (lf 1564735) (lf 1117024664621465768) (lf 105564391079976)) (node (lf 1035927981531660455) (lf 6912794691) (lf 1085497268139327664) (lf 1035927981531660455)) (node (lf 11745452199) (lf 14027448525) (lf 3522835) (lf 11745452199))) (node (node (lf 1237015) (lf 136901614297257) (lf 14765654176) (lf 3539303)) (node (lf 12953329821) (lf 864796144299262110) (lf 129758144315562) (lf 138550679928886)) (node (lf 8560081976655523119240) (lf 114912455614601) (lf 16712007896) (lf 8560081976655523119240)) (node (lf 106114751783081) (lf 14295916739) (lf 3227943) (lf 106114751783081)))) (node (node (node (lf 13020446866) (lf 4093943829) (lf 14564368537) (lf 3522871)) (node (lf 7969822190145161576584) (lf 846779546229620890) (lf 13208364209916567142438) (lf 3473785)) (node (lf 3020234789) (lf 1597507) (lf 1135039063399415980) (lf 131955623329876)) (node (lf 7315234859) (lf 1053955576194228418) (lf 3187075) (lf 7315234859))) (node (node (lf 2211886) (lf 855785096552530070) (lf 120960373571738) (lf 3260741)) (node (lf 6241361947) (lf 8389107757) (lf 66527500509225) (lf 3539327)) (node (lf 100616656707747) (lf 46734412161093) (lf 13577312605488510992464) (lf 100616656707747)) (node (lf 1433647) (lf 14832738501) (lf 3178765) (lf 1433647))) (node (node (lf 5704425491) (lf 4362543129) (lf 14832804045) (lf 3539287)) (node (lf 12819112095) (lf 4362592303) (lf 1925227) (lf 126455112319016)) (node (lf 31339370061863) (lf 127007486189767) (lf 203416228479026) (lf 31339370061863)) (node (lf 1450033) (lf 14027432137) (lf 3408153) (lf 1450033))) (node (node (lf 1252030384833749010) (lf 136902151184537) (lf 7181492323) (lf 3195245)) (node (lf 2885984291) (lf 11806208975238779568176) (lf 68727060930667) (lf 109964048269376)) (node (lf 1400875) (lf 128107668971721) (lf 136904768684216) (lf 1400875)) (node (lf 132503030833321) (lf 1744981) (lf 3457321) (lf 132503030833321)))) (node (node (node (lf 110512261243017) (lf 1387141673934684180) (lf 16711885001) (lf 3522875)) (node (lf 155035032059931) (lf 35738222026797) (lf 127558852591782) (lf 3219847)) (node (lf 11275640994) (lf 97322144410151951708749891) (lf 62129856929895) (lf 1917034)) (node (lf 7315234853) (lf 5436448837) (lf 3260675) (lf 7315234853))) (node (node (lf 13825851550) (lf 1515577) (lf 68725718556701) (lf 3457353)) (node (lf 6241361941) (lf 139101174472891) (lf 136904835915977) (lf 109961363914776)) (node (lf 127005875314855) (lf 117111747322053) (lf 13577312604388730732592) (lf 127005875314855)) (node (lf 3154468903) (lf 14027448523) (lf 3293453) (lf 3154468903))) (node (node (lf 5704491029) (lf 8120639513) (lf 139103053717709) (lf 3318163)) (node (lf 855771900802187414) (lf 11732417495893935570990) (lf 13355938164705535475786) (lf 138549740404776)) (node (lf 89464347826474012186542088) (lf 126457663258823) (lf 15168323762) (lf 89464347826474012186542088)) (node (lf 62125695672361) (lf 1080978823360118984) (lf 3195163) (lf 62125695672361))) (node (node (lf 86871620378770) (lf 1531963) (lf 7181459491) (lf 3441009)) (node (lf 6644097059) (lf 106115691421881) (lf 68726792478765) (lf 128655746220096)) (node (lf 102815948431523) (lf 8560262138234951729288) (lf 208915598770268) (lf 102815948431523)) (node (lf 1080969475564880044) (lf 1531274456545771540) (lf 3309867) (lf 1080969475564880044)))) (node (node (node (lf 368669) (lf 31339772698647) (lf 1117012018828214424) (lf 3375425)) (node (lf 12550643867) (lf 4094124061) (lf 62129454243913) (lf 3441021)) (node (lf 56627600613411) (lf 13624729795) (lf 7584210991) (lf 128658296356966)) (node (lf 15906218155) (lf 7315497029) (lf 3416479) (lf 15906218155))) (node (node (lf 5570256915) (lf 8120639543) (lf 1810637) (lf 3342673)) (node (lf 12684861595) (lf 139101174472861) (lf 136905372803241) (lf 128653061865496)) (node (lf 127005875364007) (lf 116561924391109) (lf 132506990739632) (lf 127005875364007)) (node (lf 7449468967) (lf 1712209) (lf 3244303) (lf 7449468967))) (node (node (lf 117108525703317) (lf 106115288719529) (lf 14564335777) (lf 3359079)) (node (lf 106113677910169) (lf 106115691372719) (lf 130307900137643) (lf 1490998)) (node (lf 101716705222821) (lf 12101532530700077023300) (lf 25233924152) (lf 101716705222821)) (node (lf 11216124835161333661736) (lf 5704933395) (lf 3277089) (lf 11216124835161333661736))) (node (node (lf 18143619768341) (lf 11584825526706189451290) (lf 15504007331) (lf 3391859)) (node (lf 11476983971) (lf 106115557171377) (lf 139104396091627) (lf 116561655005256)) (node (lf 129204361715875) (lf 181424519471170) (lf 16980476124) (lf 129204361715875)) (node (lf 417827) (lf 8117540287063797563540) (lf 3424565) (lf 417827))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c62397c0bd0059 0x1cc638d8715093a 0x1572399c1370929 0x9940474735893a) (w 0xc7418d84e28e6f 0x1cee2d0869e8e73 0x16f4017473d8aee 0x164434b85bc8e7f)) (q (w 0x49c3a0c007005e 0xe241934125824a 0x1d0e1558578824f 0x1cca3a2c2d10b15) (w 0x141401647338aa6 0x1a9c30245058a0e 0x1d1e11186870a0f 0x16ba3a4c6950b19))) (q (q (w 0x1c012858d0d2a 0x3a3a6c0570e97 0xe34274474f8906 0x163400347518902) (w 0x1d4e2c7804f0b1b 0x16c23aac5170915 0x16f42c9c0250b26 0x1d5e1c3802c8b63)) (q (w 0x13ac0d583a70059 0x834007475989ca 0xae4016475b8416 0xaec282475d8576) (w 0x1d86225802c8ebf 0x1d8e1f683eb001d 0x84a3b2c47b0aad 0x8923b3c59f0bfa)))) (q (q (q (w 0x29c215476980d6 0x199633d86648ed7 0x1b4092460b8c16 0x1db634e8688824b) (w 0x10aa3b7c1750519 0x15fa3b8c5550506 0x67c0164773874e 0x60c0074775874e)) (q (w 0x12523bcc38d0eef 0x13aa3bdc1310972 0x1a54315477d8306 0xe4c1bf83310c72) (w 0x1fc112477f8626 0x187c304821305e2 0x1aac2d485a10bf6 0x1dca03fc1fb0d4a))) (q (q (w 0x1a9c32f4773874a 0x7f415082108cbf 0x1db63b685fc8f03 0x1aaa319c6850c65) (w 0x98c2b547838d1a 0x16a62d486108f0b 0x98c2b4461184f6 0x179e34285e68f0f)) (q (w 0x1e2631b867b0d1d 0x1e2e345868d0ced 0x197e244865f0d0d 0x1a1c352c6a70d49) (w 0x19023c7c58b0f1b 0x196430147918d3a 0x16962d286448f27 0xb23c6c78d0abd))))) (q (q (q (q (w 0x1a242af4795857a 0x19042cfc59f0f2f 0x1e6621e842a8c83 0x1e622cfc59f0bf9) (w 0x1a7434d479987ca 0x15ec3cec6890f37 0x1e8613685688f3f 0x168c2f747a38972)) (q (w 0x17be14d857a8b47 0x8ba3d2c3db07f1 0x7cc18547a7840a 0x175e34b85d68f53) (w 0x16f601780950b7a 0x1eae345868d0c45 0x1a2a2eac6950ba9 0x1a9c30f45a18b42))) (q (q (w 0xcdc1fe46058c0a 0x1ebe25e85668f5b 0x162a3d8c51d0b15 0x14743c747838f06) (w 0x19642e947b38e6a 0x1ed6285802c8ba7 0x159a3dbc69d0bf9 0x72c01b47b98962)) (q (w 0x173e3db85ce8f77 0x1e9a3dec1370925 0x1cec32147a785b2 0x1cee39d85fe8f7f) (w 0x17b23dac5090f69 0x15341fc45ed8d1a 0x1f0e2a984e48f83 0x17123e2c2a104f9)))) (q (q (q (w 0xc0a2cec02f0b3a 0xd1424445c583ce 0x1f261e383b48f8f 0xb5c2e086730c31) (w 0x1a9c3234619805e 0x192e346864a8c8f 0x1a622f5c69d0bd5 0x11ec24847cb8d4a)) (q (w 0x11b408e84928f9b 0x1f46166858a8f9f 0x156a3e9c7910d11 0x19ec31b47d58f1e) (w 0x1f5e2d0855a8c6f 0x9142af47d98d56 0x1f76128855e8fb7 0x12422f5c5eb0bf9))) (q (q (w 0x106423445fd869e 0x1d8622687608fbf 0x94c3f0c0110109 0xaf615e87608fc7) (w 0x160a3f2c57f0b02 0x1d8401687e7857e 0x1fa63f2850b0a12 0x1c6438084ad0d99)) (q (w 0x1fb61d7833c8fd7 0x1e523f7c13b0925 0x4dc0b54795857e 0x1ed23f9c25f0fe3) (w 0x1fd62c1858108b2 0xcf23fbc3e50855 0x18e23fcc31b0746 0x15410946398d2a)))))) (q (q (q (q (q (w 0x1ff6155857a8ff7 0x1ffe34885a507ed 0xfda2c6c58f0b19 0x1a2a2c7c3db00aa) (w 0x95c2af468b8e7a 0x20062d780248e7b 0x84a3d2c0550f49 0x14843e8480380a2)) (q (w 0x201e0fd8224900b 0xba404c06b0811 0x1a5c2c845b18b62 0x10241ae80808b23) (w 0x88c3c1860886bb 0x202e25885688f07 0x122a406c25d0ac5 0x1484244480f8a42))) (q (q (w 0x169e2d386249023 0x167c10c462585e2 0x20561c784309027 0x125240bc4410b05) (w 0x4f424c4819827a 0xdfc31c85ae9037 0xf6c1fb45af804a 0x207613382308c73)) (q (w 0xfd240fc3ed0151 0x12bc2b0482187b6 0x209632386869047 0x209e004800b0909) (w 0x20a632686590c19 0x138a12dc25b0abd 0x1ffc2b0482b88f6 0x19041fb47ff80aa)))) (q (q (q (w 0x198e34686628c83 0x1a34304482d8d56 0x20be091848a8c13 0x20c628b846f0911) (w 0x15ea345c68b0ab9 0x1d242ed48338f96 0xa842bd4749800e 0x1d441438430906b)) (q (w 0x205241bc555071a 0x156a40ac00b014e 0xd14204465f8cbe 0x16fe2df802e9073) (w 0x49611281250445 0x1582110c221091d 0xb2c2c5483b8d12 0x19143c98212907b))) (q (q (w 0x1e4e3e983f48c8b 0x19ec33c483f8ab6 0x21063ad85568cf3 0x2a2421c25f0619) (w 0x199424440498092 0x183e313860e908b 0x10c231ac68d0c69 0x2114356484789c2)) (q (w 0x174634685d0908b 0xd82424c2050aad 0x1a34321484b880e 0x213621085568c87) (w 0x1f2427c1db0a6d 0x1f604780910086 0x1732428c1fd0421 0xbc03785c10ce6))))) (q (q (q (q (w 0x173606487b480df 0x16ea429c31b071d 0xc8c1c745bb8d2a 0x1b62191c42b085a) (w 0xb0242ac1fd03f6 0x19fc2a748578346 0x80c16482228cff 0xb0242dc24110b3)) (q (w 0xb242ec0290056 0x150242fc45908ae 0x162a430c3530772 0x2062422c54b108a) (w 0x1dcc016481988fe 0x1fdc21481ab017e 0x218e1f284470b06 0x219601480270a21))) (q (q (w 0x1d142c582cb0db5 0x21a609b822c90cf 0x17e601785bb0bf1 0x1436286802b0a1d) (w 0xa4414480bf0eb1 0x15e43cd86748a1f 0x140427147598a62 0x21b61ea854490d7)) (q (w 0x21be24485490811 0x21c607180a501ad 0x15e2439c1830511 0xa2234dc69d0d36) (w 0x15c243ac10101fe 0x160243bc4c3083a 0x1a143164879856e 0x1f0e3e182888c5b)))) (q (q (q (w 0xb22c8c591000d 0xeb42a2487b818e 0x117c2a3487d8a7e 0x21fe27785788a8f) (w 0xa2a050c0a1001d 0x195c2db48818aaa 0x28414545b7804a 0x2dc10940a18eb6)) (q (w 0x14415882129107 0x7040df822280a3 0xd8c18883328383 0xd14437433386c2) (w 0x22160cf818690df 0x15ea2ddc5bb005d 0x5ec1444887816e 0x1404281802c9113))) (q (q (w 0x22361e984669117 0x19a234dc69b0d11 0x38c01b46698d3a 0x17fe34685fe911f) (w 0x242447c88f060d 0x16842af4891802e 0x157a44ac69f1127 0x19ec33648978d36)) (q (w 0x19ee11e87688cdb 0x20aa44cc38b0779 0x5c047482b8716 0x227610288689137) (w 0x1dea429c3a310a5 0x11ec275477b88fe 0x1fbe23f87ee913f 0x205243bc27110ed))))))) (q (q (q (q (q (q (w 0x95c3ff481587da 0x1fe11e807e8fff 0x1a3bec4830ef9 0x165c00345958b2a) (w 0x16662cc80068b2f 0x92003c59b000d 0x16cc012459b8b6a 0x962dc80248b67)) (q (w 0xba2dac5c1005d 0x171c020402f8b86 0xc5e31483168083 0x11e22dcc65b08f1) (w 0x1a0c2a744798cba 0x170e33e854e8b83 0x19322a7c6810a9d 0x196418b45c78cb2))) (q (q (w 0x185e3138616862f 0x170a020c6270081 0x1a7430945c38d4e 0x189e34e867e8c27) (w 0x17c22a7c68d0a9d 0x1a542dc45f18d2a 0x178e34b85e28b73 0x19422f9c6970be5)) (q (w 0x1a5c33746298d2e 0x11e634b84788c9b 0x17922d6c6850b59 0x1a142ca45e58d0a) (w 0x18be339862e8b2b 0x166a2cbc6730b2d 0x19cc2da459b8ce6 0x166632b85988b6b)))) (q (q (q (w 0x1a017c657005d 0x187401240078c3a 0x88c30282ee804b 0x80c16482410246) (w 0x1876104800e8c0b 0x13aa08ac19b0229 0xc9a0cdc4e3033e 0x9a435d4327871a)) (q (w 0x12ac2ae46518dbe 0x3f607e81148caf 0x456271819b0a29 0x15e232cc19909c9) (w 0x13bc38b465b8542 0x19be255871a8cbb 0x19ce1f384810aad 0x3a32ec65d0e31))) (q (q (w 0x135a33ec47f08fa 0xb4436d467f8a2e 0x11bc40746818596 0x1a1625984908d07) (w 0x1392346c88b09c5 0x126234ac1831116 0x440ad46978276 0x60c287469d84ba)) (q (w 0x95411f86c48d4f 0x228616586f2901f 0x1b1e12882550d8d 0x1ba451c2550d99) (w 0xafc28248a585a6 0x229e2bf8583057f 0x189a454c26f0ad5 0x1c31848ab83fa))))) (q (q (q (q (w 0x76c30240078662 0x14143ca85808c0b 0x115e453845908ae 0x22a2453c4b70acd) (w 0x9a42b548a9882a 0x22be12a855e915b 0x14d2458c2d30b61 0xb4411248b383a6)) (q (w 0x15c61378570916b 0x22de0ed824d05dd 0x84245cc1230d05 0xbba14ec29d021e) (w 0x22dc39448bb83b6 0x47c3a046d58daa 0x12bc38048bd8242 0x160c22c8504917f))) (q (q (w 0xf7c2c644598b02 0x7f414e48c187ba 0x1aba461c255053b 0x218c2bf46178c2e) (w 0x185c13e4863888e 0x16f60dd85bc8c2f 0x2521b1c01106c5 0x17cc0b9827f0076)) (q (w 0x179408848c58bae 0x232602b8212918f 0x153a465c1fd053e 0x5e427248cd87b6) (w 0x11d42a748cf8906 0x11343f348d187ba 0x234e28c87168fcf 0x147437a48d58e32)))) (q (q (q (w 0xf7419683f491af 0x6d40df8154865b 0x236e2d6801291b3 0x1f9230ec2070c39) (w 0xda46ec7e70a0a 0x3fc0c248df85be 0xf741ef859091c3 0x238e1ce83f887bb)) (q (w 0xcb42c848e58c72 0xd041af432d9002 0x16ec196873e8b23 0x170633285c0865b) (w 0x239e1ef804f07ed 0x85c1fb810d07b9 0x84c027809491d3 0x85a475c1fd1196))) (q (q (w 0x23ac13e48ed80ae 0x1a7c34c85ff0b52 0x18442fd48eb83fa 0x2004308c29d031e) (w 0x20d42bc8435086e 0x16d42dd85d911d6 0x85a475c1fd0542 0x7c0878095009e)) (q (w 0x9ec07c84d502e6 0x17fc2a785a904fa 0x13560fe869f0d32 0x2522cfc59f1185) (w 0x23be2cd803b0bb2 0x23c60fe829d0426 0xa74479c10d0e95 0x19c427e48f590a2)))))) (q (q (q (q (q (w 0x134c0b948f78b6e 0x18460fe861091f3 0x15aa47dc8c70b65 0x17ac0ad4415882a) (w 0x17ae087829d032a 0x23f621c859b0ca5 0x2dc02885cf0109 0xe842f588fd0166)) (q (w 0x7f415088350af2 0x84c2ff8614810b 0x23f405780b704fa 0x20d42bc83a10c22) (w 0x15722e7c1fd0542 0x17ae25281230e8e 0x1cfa308c2031169 0x147c459474785a6))) (q (q (w 0x15e40c7827a9167 0x9542cf48b58546 0x23fe18f800e8b3f 0x200a480c16f09c9) (w 0x852401c1fd053e 0x5cc1404903821a 0x241e2f98172920b 0x14bc484c3a10b25)) (q (w 0x220a485c5890e8e 0xcbc1a4429f853e 0x102431383f508e6 0x164c002863307b6) (w 0x1d1c452832d0b7e 0x1616982d10f22 0x1d1c48583990b25 0x9ec02785bc8693)))) (q (q (q (w 0x18ce0fe821304fa 0x161a14fc1fd053d 0xa4c1c788a58a0a 0xc6c1d182130066) (w 0x13405e80450152 0xff420087f70852 0x182485c3e5088e 0x1c5a486c0bd008a)) (q (w 0x202487c7150f9a 0xcd4007491180ce 0x245609e800e9227 0x14ba48bc4830aad) (w 0x19f248cc3c109e2 0x8242ab491b80b6 0xeec1c7420987da 0xc641b28338923b))) (q (q (w 0xfa61f4800e923f 0x22de1658295116d 0x94c401829d0b25 0x9fc08681729243) (w 0x75c27d85309247 0x1e044788922924b 0x249e39d82129247 0x23b2494c2530ff5)) (q (w 0xf7c1ee8095021a 0x1cfc2fb85d909aa 0x1a7c2ff802f0b6a 0x16a413d81bb04fa) (w 0x241a1efc1fd0d32 0x6ec26ac73f0a32 0x248a0ddc58b021a 0x16dc2fb82a103fa))))) (q (q (q (q (w 0x12b41e1853291db 0x22c449284fb03ae 0x16ec31e8435086e 0x17fc10941d785a6) (w 0x23e607c88f8920f 0x100a491c1b302b1 0xe8c19c492b921a 0x122a497c31b125b)) (q (w 0x237a08fc473023e 0x65c2bc48df85c2 0x24ce27d85789263 0x95432b42a38546) (w 0x1b5249ac72d0e56 0x1236ac6fb052a 0x7f4465834911ce 0xc0a002c7b70f22))) (q (q (w 0xd2629a8293039e 0x55c04a80f71209 0x23940fe820f009e 0x232c31985c30b26) (w 0x230c12a81fd07b6 0x55e39f85f30bae 0x22ea107c40b1215 0x18ce37985f3852a)) (q (w 0x21440ddc1bb04f5 0x17fc30986a5053a 0x239631186210c3e 0x55a473c6d5052a) (w 0x1bea0abc5bf11b6 0xd8a46dc255049a 0x22c41e0852f073e 0x212c04149058b12)))) (q (q (q (w 0x177c49080dd0782 0x162c28f85b50e7e 0x200c008829d120a 0x177e12a84ab0107) (w 0x1341df83490425 0x103c21e809108c6 0x14373871304c2 0x7f416382d10b12)) (q (w 0xd2636180e90f6e 0xe2c425c38707ad 0xf9421e842908c6 0x3e41404937881e) (w 0xd0c0278479012a 0xf04197835f07f2 0xf6c46586270b26 0x1cfc2ec89370e26))) (q (q (w 0x146428f87270b6a 0x7f41a4858b0f66 0x1e4439584ab0e12 0x9543db829d0c26) (w 0x174c2ef86c301d2 0x19e431b86470d4a 0x1a3c34386910f6e 0xa0649a87090d12)) (q (w 0x162c01d80ad0b79 0x1a94109827d04f6 0x1a2434387b70c26 0xb2c14a84af0aba) (w 0x7f439486f90e0a 0x241437740ad91b6 0x1bba1a1c4ab0596 0x200c1a185f30106)))))))) (q (q (q (q (q (q (q (w 0x1a942e985a7053a 0x1a4c3db86790c6e 0x1a2434786870d22 0x13521a1c4ab0cae) (w 0x9ec2c5810d037e 0x1a940ad8159053a 0x187c2f685ff0c26 0x4436a86230c42)) (q (w 0xb2c14a81db095a 0x7f41a186fb0e0e 0x242a0adc0ad11b6 0x9dc00286f1081e) (w 0xb2c35a81fd0f6e 0x191c2d3829d0c66 0x1a1c34987b70cf2 0x12ac32b86890d1e))) (q (q (w 0x1bec16588e68687 0x2b6056815b0686 0x163c1ed88e31161 0x18fa0adc70b00aa) (w 0x1c2a1a1c3c3004a 0x1edc0fe8277041e 0x83e12a86570d12 0xcc421d862f0ca5)) (q (w 0x163c1fc8315073a 0x4a1a4c3db00aa 0x147c0ab44798b56 0x1e4425580050b16) (w 0x1a3c2d186790c26 0x230c34386a50c8e 0x95432b86890f6e 0x135628c858a82af)))) (q (q (q (w 0x19e4255800502ae 0x1a1c35286470d1e 0x195c34487b71186 0x232c3c8834904aa) (w 0x7f41ed86270f6e 0x83c12a86570d12 0x11442c1415786b6 0x1c6c0ab871c841f)) (q (w 0x1eac2f941578e32 0x1cac37e89350596 0xd7e197835e8693 0xf0419785910921) (w 0x11b438a873f0b26 0x1c2c1ed88cb0c4e 0x18dc255851d0a3e 0x1edc46181fd0d1e))) (q (q (w 0xf0612a86570d12 0x16460748261060d 0x232c3c8815b0009 0xf042c5870b0f6e) (w 0x191c34786790956 0x1edc46186870d4a 0x218c12a86570d12 0x162a002c4cd0e02)) (q (w 0xf06169815b8a3e 0x1c6a13cc2790b15 0xa043964005800a 0x741758719000a) (w 0x23942f9400582ae 0x236c0fe80ac8503 0x55c00288db0692 0xeec1a940058d9a))))) (q (q (q (q (w 0x1a447940ad863e 0x200c14e832f062a 0x153c1fc8081042a 0x7f432185d10bfe) (w 0x441ed805504a6 0x11841d6879482af 0x85622087e50b06 0x246218ac8dd0e2d)) (q (w 0x1cfc49081570cee 0xf0435d870b0e02 0x55c38043498a32 0xd2435586bb0e16) (w 0x1f8c059843a82af 0x1542c789190c52 0x1aec38587010e7e 0x1a942d285d30782))) (q (q (w 0x18042fd86030cf2 0x106c18a851902ae 0x1fac10a8417081a 0x55e38c8215082e) (w 0x8561f2843d0801 0xb020abc1570e39 0x160c06283158356 0x9dc22084650afe)) (q (w 0x119c1db83d68693 0xb0405f80c5085a 0x15fc2c1885d0356 0x9dc1a484170882) (w 0xa5412682808693 0xd2439586fd0596 0x1600281fd02ae 0x1fea0abc3db0d95)))) (q (q (q (w 0x3a42324281849e 0x1600286cc8693 0x16d621b84351161 0x22c22dec8350546) (w 0xe843db8255053e 0x1e6c41a82a10af2 0x13442c545df8d12 0xa7c47644d184f6)) (q (w 0xa8c1e084f909de 0x184c35288350af2 0x1a24343879b0f6e 0x1c6c15082550cae) (w 0x54c29945ed8e32 0x3e413f41538a5e 0xfec02788c5012a 0x175c0fe8021072e))) (q (q (w 0x22c402b88e88a67 0x23aa2ebc74703fa 0xf022f9c6a50782 0x7f447588f10c2e) (w 0x1cec2de46178542 0x18be02b88b08c3f 0x17da2f6c5ed0009 0xfc42a74633805e)) (q (w 0x17fc08680f9042e 0x185435584d081f3 0x194e02788f489a3 0x1b7a32bc8a90de5) (w 0x19de16888a10f0a 0x175a299c0230a65 0x75c1e184ad124a 0xb4c2dd863d0542)))))) (q (q (q (q (q (w 0x11dc02785948baf 0xe5c29983fb11a2 0x190c1ed854f0bae 0x17fc2c481d70e8e) (w 0xb4c2df81fd0542 0x20a0a9c58902a6 0x17fc31a86790d4a 0x1a7c35086990ba2)) (q (w 0x1bfc2568011010a 0x1efc19640838d72 0x43402785b50b7a 0x232c3c08213053a) (w 0x187c16982a103fa 0x18ba041c2cb0106 0x24940a988e909f2 0x17fc33c85a903ae))) (q (q (w 0x1a7c35086990c86 0x1adc2de8747095a 0x105c04182530d72 0x162433b841b081a) (w 0x20e38c82a103fa 0x1a943c0829d0375 0x1a7c34c85ff0b52 0xa840fe85cf010b)) (q (w 0x10dc21a8616821b 0x17cc2fd810d106a 0xa840fe8085021a 0x1aec32b870a810b) (w 0x123c1a283c2821b 0xc2dc84a10a6a 0x9f407c81b7012a 0x153c309867904f6)))) (q (q (q (w 0x1aac35486ad0cc6 0x1cfc28f81d30782 0x20042ec863f07b6 0x13bc2cd80250b26) (w 0x15e41518435086e 0x43415081fd106a 0x3e6042824d04a6 0x1a6435283df0b15)) (q (w 0x94c08682a101f2 0x1c640418085049a 0x442002c0050bda 0x62c0b9408381e2) (w 0x1db4109408581de 0x3e602a873d01e3 0x150a086c0050d99 0x7c4184415383e2))) (q (q (w 0x1b7c2c886ba8317 0x1fa437941bb8de6 0x1ed42bf41d38596 0xa76206878483af) (w 0x74e08681d30e39 0xf06109804d0429 0x1c6c457859f0bbd 0x11bc3aa41d383a6)) (q (w 0x4dc133816887bf 0x14ce486842a87f7 0x14d22c8c54b0421 0x118a255c1db0956) (w 0x1e2c2ae459f819a 0xa6c30245a98a5e 0xa2c0ce82908b6b 0x16e63b38606833b))))) (q (q (q (q (w 0x11aa2dec19f051d 0xc641ac45cf87aa 0x15432283f886b3 0xec42bf45d187b6) (w 0xae415d885f005a 0x177e1a387408baf 0x144a2f6c4bd06f5 0x16522f9c029004e)) (q (w 0x48c238822700da 0x185e2e186988c0b 0x20c230fc4c30ad9 0x171c404462f868a) (w 0x10cc06c84668c6b 0xd841fb87e3077e 0x180c31b85a50ba6 0x126c02a83db0c02))) (q (q (w 0x15aa1b0c3450022 0xb3411143f784e2 0x18060c084e48b4b 0x18fe16a81c10b15) (w 0x195e155804f0425 0x18e233bc2a1112d 0x18e205ac0b9016a 0x2d417880b30162)) (q (w 0xe5c1cc88208163 0x18e612b80f8872f 0x183235bc5c30d0d 0x183c11346358c6a) (w 0xc4e189837e8c1f 0x15da0dbc1b70b75 0xf94201437f886a 0x1bee41284088dab)))) (q (q (q (w 0x126237fc2af1265 0x12f42b747078282 0x154322858e8e53 0x191c2e9835c8c8b) (w 0x174410985fb0c06 0x15b21aec3db00aa 0xaa446445d18972 0x61e0c3828e8c07)) (q (w 0x534396c2ab05dd 0x18242d382110446 0x8e435586af0bfe 0x53615582cd03f6) (w 0x10239dc43308c9 0x6441774041809e 0x1d2a0c8c2a70422 0x3b410840398072))) (q (q (w 0x80431340ed81ea 0x7de0e281f68423 0x14f21fdc4b907f5 0x73c2a0474b879a) (w 0x1d9e290858a8eab 0x1da3b6c4b50f79 0x11ec300478181a2 0x1fee25f856e8f57)) (q (w 0x229a3e9c7d307f1 0x105c2b34803882e 0x2272418c4bd104b 0xc5a44ec25f05b2) (w 0x15f218bc3470702 0x11ec24c43818556 0x30e06183088afb 0x156a453c4510afd))))))) (q (q (q (q (q (q (w 0x7642d848c38d6e 0x8c406a8076918b 0x88a464c555045a 0x2452468c1fb0472) (w 0x236e2498491069a 0x6d62c581b50e7d 0x1182471c1350925 0x1ed2472c3d50816)) (q (w 0x239e2c1857f0576 0x1d843da82b90b01 0xb222ac8e708aa 0x2002474c3b30196) (w 0x15dc2bd84f9054a 0x56e0d9815a854b 0x24b2475c18309d1 0x99c2b448ed8e72))) (q (q (w 0x7cc29f48f1897e 0xbc2f4812891e7 0xde41ac837a91eb 0x242e0988166920b) (w 0xce2481c1ff1205 0x29c2174915863a 0x249618e833c9243 0x1e6c15888870431)) (q (w 0x29c14748878f6e 0x3e402a87c0925b 0x12a42ad40f984ae 0x24ce1c684288f83) (w 0x15e249ac2cd0ed1 0xfb43b549378536 0x24e612f88688ed7 0x162a49dc0550431)))) (q (q (q (w 0x24d249ec51f05aa 0x15415581fb0b72 0xfac2ab493f8486 0x13ec0ec85309283) (w 0x23160ea88c49287 0xcbe21a832f07e9 0xab41fac4370af5 0x20fe1ed883e928b)) (q (w 0x15fa4a3c0b305e1 0x9a403b494989fe 0x17b41ac83789297 0x20ce419858a86b3) (w 0xd4a33dc1fb0cf5 0x7ec113494d801a 0x2546097822c929f 0x5224a9c18309c9))) (q (q (w 0x183c33341018202 0x15411e82128c1f 0x225644a85768ccf 0x1824aac00b0151) (w 0xadc2c140618012 0x1e060238780856f 0x23822fec5fd006d 0x63c47c48e1838e)) (q (w 0x23ae24188ea91f3 0x18ba34bc47f0d2d 0x11bc408462f893e 0x1a76257869c9023) (w 0x24d20e9c14b03a5 0x52c00242438486 0x24d600b816a800b 0xddc1bc83a90679))))) (q (q (q (q (w 0x16e62dc876886ef 0x255e14880ff0285 0x4cc116495984ce 0x257602380a892b7) (w 0x185e1ed86170aed 0x1fb24afc3a5071d 0x642f683790632 0x1ca4230826f04da)) (q (w 0xc6625e83d5082e 0x17b61c5838d06a5 0x24da4b0c13f0925 0x6249bc83d0f96) (w 0xda0b0c35902c2 0x35402543598276 0x25963ca858492c7 0x257249ac4c11269))) (q (q (w 0x82c007495d81a2 0x25a625c849292cf 0xb4221809b0855 0x9b43fd496b870e) (w 0x48c253848c8ff7 0x120c0e4818492db 0xb20c2c4e309ce 0xce2227c44f08a6)) (q (w 0x139e20084030816 0x13924aec0c112b9 0x107400c496f8a0a 0xdc625b837506e2) (w 0x119423483ab07ad 0x25c616686f886eb 0x1cd24b9c1a70231 0x94439a49758d6e)))) (q (q (q (w 0x12cc1a7849692ef 0x25ee04f802c92f3 0x25f6144828b02f6 0x1ade1ed86b70abd) (w 0x25fe36684a50e29 0x217a4c0c1770511 0xe9c28a49838572 0x1df4272875f0356)) (q (w 0xacc01649858aa2 0x11bc4ba42b5856a 0x5fe0bf803692eb 0x3b405b83a10071) (w 0x1ff43a181910426 0x1e6c2d38223044a 0x1aa435785ff0c12 0x8e40fd858b0d56))) (q (q (w 0x10443d740398556 0x2324097800e8323 0x222615c88888823 0x1544275819b11c1) (w 0x153c23881249193 0x36439d41258c12 0x188c34f82f10ffa 0x2cc48440d98556)) (q (w 0x1d0c3fe8195036a 0x1a7c355872d05e2 0xe20cac2ab0c46 0xe6166848708e2) (w 0x10ac214809f0ead 0xbc609b8230836b 0x121e1ed86fb0ab5 0x16ea1afc39706bd)))))) (q (q (q (q (q (w 0x7b443d46238a4a 0x1bee1368305060e 0x1d6239dc3b906a5 0xe34271475783b6) (w 0x17962f285b290f7 0x151429e81a503e9 0x261e0e285429213 0xbc24c4c2d90515)) (q (w 0xb9401b498b84be 0xd34399498d85c6 0x22fc36647338976 0x96612c88ba917f) (w 0xc2a3efc3d50fbd 0x122a0f3c1e705be 0x24ca291c1210a46 0x83414848bb87d6))) (q (q (w 0xa401582c2931f 0x26460e582e88587 0x1a3601683870d19 0x23f21d9c3b309c5) (w 0x1d742c349938732 0xdac1d48460932b 0x344cbc33b067a 0x266e23f85569333)) (q (w 0x26644cec3e50851 0xce41b584609333 0x344cc8383076e 0x1c5c23787149333) (w 0x26860a38108933f 0x1aac2d0855b0e35 0x1b1c2b149a38b16 0x1c5c2908714934b)))) (q (q (q (w 0x162a4d1c9a3134f 0x203c2ae49a9934e 0x1c041a28810901f 0x198c4d5c7170e2a) (w 0x1c3e1ed870e935b 0x1f123e9c7d30ab5 0xdac20047c583fa 0x26c605e80a8935f)) (q (w 0x72421785550211 0x2401b87bb0152 0x26d6069842c9367 0x3419d49b39366) (w 0x268e24d89a2936f 0x130c08d49b9858e 0xdc27186971372 0x26d401489b30056))) (q (q (w 0xd94006833d0ff2 0x13924d9c999136e 0x1fe421449b78392 0x22e24d9c9b30aa2) (w 0x1c5c36f8767105a 0x130c416c6cd0e2a 0xdc17186971346 0xb1c24d842d014a)) (q (w 0x1fe419d836511d6 0xd964d98999001a 0x26da4d1c17d0211 0xa8437649b38906) (w 0x26ee32e871c9373 0x1fda4dec1db0de5 0x82c4cd49bf81a6 0x270e15586f29383))))) (q (q (q (q (w 0x2716354879b0af2 0xf944e3c8530851 0xdc4d9899906ca 0xd964cc8365137e) (w 0xea61b483a9067d 0x26c24ccc65d0af1 0x1d8c2144045808a 0x26ce3fc83651363)) (q (w 0x3a4e4c7f91361 0x12e438349cb814e 0x1a3c33289aa8e0f 0x11c03b49cd8ab6) (w 0x271e01a89c6939f 0x1b7a4e8c92f0851 0x10c00749d3847e 0x275e1e6803693ab))) (q (q (w 0x267442983b708c1 0x27641b589d093b3 0x3a4d9c9b307ca 0x1d9c37a49d98636) (w 0xa5413e49db8dee 0x18bc37c49dd83fa 0x1b5a377c6ef0dea 0x1c9c37387231172)) (q (w 0x24861f6892093bf 0x27663b589d90851 0x1aea0c2c02b0309 0x26ba125c6df0496) (w 0x10a4215892f008a 0x61419c49e187ca 0x2454271418591da 0x24bc21780a90052)))) (q (q (q (w 0x27244df83e51226 0x612476c3651366 0x2c3fb8045135e 0x27244df83e511da) (w 0x10aa0c2c3651366 0x23b6069800f07da 0x22ec489c76b001d 0x6160c289b306ca)) (q (w 0x30606080d30151 0xd963cd85770e39 0x15dc34c86a51351 0x11a417d856a922b) (w 0x2c060843085f7 0x6143f683eb0ff2 0x1c2c41f871a8183 0x34c4298430907f))) (q (q (w 0x26ec1b249a98066 0x26be025800e86cb 0x3060c2843d0181 0x26ce37685ef0de5) (w 0x1caa4dfc899006d 0x1c9c38487230c5e 0x1bae08686ea8e13 0x6124e4c4430059)) (q (w 0x272c14749e38fda 0x154c24189ae93cb 0x279e1058116935f 0x278e0c2843d13c5) (w 0x1bca274c17b09d1 0x126c41f49e98ffa 0x6144f5c4330652 0x61a4f6c185087a))))))))) (q (q (q (q (q (q (q (q (w 0x6b20c3c2e3040a 0xce24f7c1c9038a 0x19fc38a49f1897a 0x1a8433687170e32) (w 0x10f419e49f3933e 0x61c41649f5875e 0xb1c016809f0196 0x27bc4f3855693ef)) (q (w 0x212443c82b905d2 0xd9433089de90f3 0x212443c89bb122a 0xfac4fb8433058e) (w 0x130c25b849b001a 0x6141d7833f097a 0xfac4d4831d13da 0x10f406089e30e72))) (q (q (w 0x148439240c1830a 0x146438f41858e42 0x1bca0c2c1850a3a 0xebc214431d8592) (w 0x1bb219cc92f0672 0xda4230471f9142 0xce44fa873986d6 0x22860f5803690f3)) (q (w 0x167e216859f0151 0x8b40078139006d 0xdac014859e922b 0xcf419d83a90ff2) (w 0x21e41f283ed0fda 0x17602e800e8b3f 0x21e601688cf001d 0x21e202ec05d0059)))) (q (q (q (w 0x139243cc09b0146 0x9fa0bfc48302fe 0x38c2e749a98542 0x1ba416686d893bf) (w 0x8d413289ce8db3 0x4224e7c133045a 0x1e9436149e38226 0x1d1436f49ed8e26)) (q (w 0x27d635287458dda 0x3a078c0f10ab9 0x1b3234bc0370d2e 0x27de29889bd937a) (w 0x30a4fcc0550fa5 0x4e411a40c38192 0x6e40b949fb8aaa 0x3a0b9c27f04fa))) (q (q (w 0x10a24fdc03713f6 0x2fc02449fd8716 0x235e46b86f88093 0x138a0f1c1e30359) (w 0x33423349ff8716 0x21e643c87f69403 0x10b2500ca010859 0xb343744a0381a2)) (q (w 0x11e023800e940b 0x14c2503c3ed13f5 0x1e241b14a0989de 0x1e2605982f486c7) (w 0xda505c53b0615 0x48c42d4a0d80e6 0x17bc3e5883c90b7 0x1bcc2da86de8bdf))))) (q (q (q (q (w 0xcc02245b58d9a 0x283e08686ec8f97 0x1da09fc13f0459 0x23ac0074a039406) (w 0x268e4d180369423 0x10b228bc5170ead 0x1eac01b4757814a 0x285616686f29427)) (q (w 0x1b7a50bc67d1081 0xb344164a19942a 0xa42416c6df0de6 0xaac43f4a1b8306) (w 0x287e33484d8943b 0x1b8637a82cd0dc1 0x265a4b8c9710dc9 0x7ec36f4a2187ca))) (q (q (w 0x289625b833a9447 0x268a513c1770211 0xd66105847f06b2 0x265c3fb80a7142d) (w 0x155a4cbca210b3e 0x28a60078a17841a 0xdc515c0a50521 0x1b8c16686f6945b)) (q (w 0x10ac1d1897a8dc7 0x28844ec497b8852 0x27cc4cc4a2f8b3e 0x15724f9c9bb0e3a) (w 0x8dc4dd871d0d36 0x126c2ab810302c6 0x131c08984c506da 0xa4c15c81a30e36)))) (q (q (q (w 0x82c4bd81770512 0x28840608997145e 0x68c2a1436d8b3e 0x25ec1b481770512) (w 0x82c51080c10672 0xce61b6859f145e 0x5ec3b5874f09c9 0x28842cf836d836a)) (q (w 0x286a19cc3390d37 0x82c439474f8416 0x25ec105898090e7 0x28842cf80c113b2) (w 0x265e42489a09303 0x20be36f882f0d99 0x266c15c89f113e5 0x25ec3b8837d0746))) (q (q (w 0x2604149842913b2 0xce4510859f0d36 0xe8e0e184988673 0xacc0f1c17503c5) (w 0x78c4f382888b3f 0xc7618e86ec83c7 0x1c6438b8a1d0de5 0x1bbe37786f68d37)) (q (w 0x10a237bc40d08c9 0xc6e19c83eb0636 0xcfa19cc2b50519 0x12dc19f497b897a) (w 0x7c415a81ac9303 0x279e21e831a9343 0x1b724f8c3cd0779 0x6724f9c6cb0246)))))) (q (q (q (q (q (w 0xb250dc5550846 0x62e221845d0316 0x27ae18d89e713d5 0x7340e785310e31) (w 0x198433a848b023a 0x267c1b281850e2a 0xef401b81751376 0x110c052802d09d2)) (q (w 0x10cc060849b0862 0xea449287f9123e 0x27ac4bd833d07d6 0x3064f3831b075e) (w 0x110c05480cd08d1 0xdac1d487f90862 0xcfc19e83eb0016 0x3044f3831b075e))) (q (q (w 0x304220831a8183 0xdc05284308183 0x10f44c0436587d6 0x3044f5831b075e) (w 0xdae0d382c48637 0x1c8a1d7c1950e4d 0x276c1d78767032a 0x269434385a10d4a)) (q (w 0x10f41fe44e98d8e 0x247e21f89c88e4f 0x20e2492c5550521 0xdbc232483987b6) (w 0x21d4513436f88ce 0x247c1b749818566 0x1dac0ce891e9393 0xe1401649db814e)))) (q (q (q (w 0xfac2158429013e 0x24b6106892c870b 0x22e40fd860b0b49 0x113c3fb460b8246) (w 0x262610289889173 0x279e159819f0511 0xa3a4f5c1850b15 0x6d4216855509be)) (q (w 0xfac3bb828e943b 0x1dde490842f0aaa 0xe34147892d12cd 0x137e15a877709be) (w 0x248a3bbc2b51311 0x7f413d49218242 0x11cc47a49238542 0x1e3c3e3848f05a6))) (q (q (w 0x259e1a2868f0cca 0x185630a890104f5 0x8861a2822110dd 0xa8432d84ed0c29) (w 0x1856344879b0b42 0x3a437c4710911 0x10d4400490180e2 0xcc1914989886e)) (q (w 0x1c8434187249443 0x3d410085de8e4b 0x20440de84050c4e 0x1a3c33286890d06) (w 0x8624d2c715134a 0x267c4d243f387e6 0x13a624d871709d2 0x19944cf8521105d))))) (q (q (q (q (w 0x203e38a880f0d1e 0x1a0c40883471179 0x1adc34782010cca 0x1b3438582550ab6) (w 0x1d9c0e98618905f 0x1a1c33286a50a46 0x1b3412a855d0d1e 0x1c54407821b133e)) (q (w 0x13a4175849b0e2e 0x218c4cf882e89d3 0x3aa274c4e90936 0x1c5205dc0cd0176) (w 0xf7410844e989d2 0x122c344873f117a 0x15743478665023e 0x13a438b421184aa))) (q (q (w 0x13a607487de87bb 0x164c21b80b50af5 0x25142d847678e7e 0xf9420587268fbf) (w 0x4841a382108e4f 0x8462c4848b0912 0x1d9c01084350659 0x15ea010c79b0f22)) (q (w 0xabc087831707e6 0x18ec01085950046 0x16fc2ce81ff0402 0x162c29383db0d6e) (w 0x1a4412a84cf0422 0x199434487b70f36 0x86385855b0d1e 0x18142ca865705ad)))) (q (q (q (w 0x74c01785bf0c36 0x8e23984710a96 0x5ec4e480e70d19 0x1b7c10282d90a1e) (w 0x18542f586f30dda 0x8462d08255032a 0x10216bc2b107e9 0x1062ea858d012e)) (q (w 0x200400984350b1d 0x43c20380410b56 0x6cc490848f02aa 0x16240e980230242) (w 0x1a4c12a835b0422 0x19942d187b70f22 0x11b434385070d1e 0x11cc238854b0a92))) (q (q (w 0x156c344879b05ae 0x1c2c24d80210936 0xe7c2bb40138e3a 0x1d9c21a883f0043) (w 0x8e3cd87910e16 0x4a04bc3870769 0x126c2ad86870d4a 0x84622089488027)) (q (w 0x132c38a86cd0026 0x251c2bd401387ba 0x169c344879b055a 0x10fc1da43178d26) (w 0x2722196c501070e 0xc9a1f9c02d01ce 0xc6c19643278902 0x6f40aa43f58a02))))))) (q (q (q (q (q (q (w 0x55646c858b0366 0xed202dc05b001d 0xe1c1e88337088a 0x1c9c26543d18a02) (w 0x27c26f450f8636 0x143e287801289bf 0x196c37984df0dd9 0x1574344879b0e86)) (q (w 0x222c38e844f04aa 0x143c27684ff0a06 0xf7400983d10d9a 0xda009c4cb0936) (w 0x1f7a1e8c2db05ba 0x1a7c0ca83dd859e 0x143e10689da89bf 0x23ac43983870569))) (q (q (w 0x120c10586a68b2b 0x16ae240887a8b3b 0xcb2009c0130e35 0x15444a9432d87a6) (w 0x186e04f84308bd7 0xe344ff860106c9 0x258c01b46018902 0x139232bc20d13b6)) (q (w 0x44c007468d8aa2 0x1bcc14989a1125a 0xdb2089c7fd0af6 0x5ec34681130866) (w 0x17ac00741138c02 0x44c48f876b036a 0x1e6c38e8601065a 0xc6c24d855b0d12)))) (q (q (q (w 0x31423341138026 0x27c48f8a1d065b 0x10cc1498a1c86db 0x1c7427685770af2) (w 0x27c2ad86890f36 0x126c08985031116 0x9ac074830c8227 0x21e402284e68bd7)) (q (w 0xac21e87991176 0x10d447b460187ca 0x1e6c41a865b05ae 0x1804385855b0d12) (w 0x62426785290936 0x1806089871d0dda 0x3c24189ff02fd 0xe1c016809b013a))) (q (q (w 0xb444b3409b8852 0x170c23686150b12 0x156c34381fd07b6 0x1c540a5849b0e16) (w 0x1c7400984c10e02 0x22e204ec1130dda 0x2741f2844f0136 0x107a04dc6010b56)) (q (w 0x247c230846701ca 0x2f449786d4813b 0xf9422788b90852 0x14e4281888b013a) (w 0x273400984c10136 0x1c6c00984c10936 0x2761e983f48137 0x254205ec2b512f9))))) (q (q (q (q (w 0x24c4ee4113840e 0x26e108809a8127 0x4c260849b1399 0x285a009c71b0136) (w 0xb6c184409b904e 0x2fc3fb4207856a 0x111c3fa857f0f6a 0x10a440f842c87eb)) (q (w 0x111e1c183bc883f 0xacc15a891f1119 0x170e0e4828a8b13 0xcb629c832d0f69) (w 0x289a300c20b051d 0xb6411946158416 0xf3c230423384be 0x8a3b3c43f0d4f))) (q (q (w 0x1a944a1858b059e 0x1a2434786870cf2 0x1c74379851d0ab6 0x4c38d849b0e32) (w 0x1ce439347df8e2a 0x4c26287df087a 0x1f7e24181088e73 0x1c9a3fac1830211)) (q (w 0x3d447a480f866e 0x207e2c58627037a 0x10461f583ed0821 0x10ee01286550875) (w 0x16c232ac2df139d 0x14bc0c9815b0732 0x14d20c9c0b90a62 0x110c0ad8463077e)))) (q (q (q (w 0x1a3c33c80630046 0x20be344879b0dfe 0x10ac15a80d10089 0x17c01681ed0606) (w 0x20bc1f2843d101e 0x3a4048808f0086 0xb1c1358419002e 0x1f6424d855b0b16)) (q (w 0x10e38e851d0936 0x10d4068c3430a69 0x8c16b858f02b6 0x1a3c33c87910e16) (w 0x1e6c37f86870d4a 0x8e12b855d0d12 0x13b42bb81930af1 0x10ac48683ff0182))) (q (q (w 0x8c1f2843d0816 0x1a1c3cd86790d4a 0x95c2ae86890d1e 0xd6c24d80430d76) (w 0x1c7438a87190a3a 0x131c262871b0e72 0xf3c04b40238026 0x69c0d181628087)) (q (w 0x3060978162812f 0x58e22080e906dd 0x64e225875d0b01 0x207a1ffc17b1259) (w 0x24343fb444b83f6 0x1d7e3af85828e73 0x26523ecc505089a 0x1d7c220831b0086)))))) (q (q (q (q (q (w 0x1a94407c83d0dda 0x58c37989770d0e 0x1c6438a84410a3a 0x1c6428e880e905f) (w 0x2592407c4410e2a 0x10e220831b0086 0x39c3a281cf1085 0x14143ec82bf0a62)) (q (w 0x203c379804309da 0x1a3c34386790d4a 0x20bc35d82570aba 0x1c5438c851d0936) (w 0x2014202881e8087 0x1994352881107be 0x25dc344868f0d0e 0x52c24d81630de6))) (q (q (w 0x112c4ba41638a3a 0x1a9440883df080a 0x1a2434786870cca 0x58c35d82570aba) (w 0x126c021899f0e2e 0x1c5438c851d0296 0x131c26280230e36 0xfac19340138026)) (q (w 0x13942a982908047 0x138c082884c8087 0x24b20b1c48309ca 0xafe2a880a7108e) (w 0x3a193c0450da9 0x39c23343df8b3a 0x112e44589fe880b 0x10c2193c3270fed)))) (q (q (q (w 0x33402243a5874a 0x119c0668036808b 0x163c38944c58856 0x1fde11b82308dab) (w 0xc0a193c9e1064d 0xe1c1d9430383da 0x20161c581148767 0x19fa0cdc38b0335)) (q (w 0x25ac214467f88de 0x231c2fa480f923e 0x204612886f28beb 0x2c1c480a90861) (w 0xecc08a400b8066 0xece2a884210153 0x1086214895d0861 0x103437b80450801))) (q (q (w 0x1161f2843d0f32 0x18a37bc69f0af1 0x1194038881f8886 0x3a420d808f0122) (w 0x98c25e84bf003a 0x1f406a8a0a905f 0x3a420d808f08d2 0x12f425f801d04de)) (q (w 0x20fe20d88ac906b 0x20d21b0c3611251 0x11c4329482f905e 0x153c19782131196) (w 0x9340ca86430bfe 0x1aec41786f30e3e 0xf6c0fe82a106c2 0x1c0438586ed0d9a))))) (q (q (q (q (w 0x11400984bd097e 0x11638a871d0026 0xe1c21f880f083d 0x9ea1b0c0290056) (w 0x184c400848f036e 0x1aac35484370cc6 0x17bc42284fb09f2 0x1c7c14d8937107a)) (q (w 0x6de28e86ed0de6 0x494204821f091d 0x12a092c64b0cc6 0x9e426c407b80f6) (w 0x1e6c33486ad10fe 0x11bc31786610cca 0x10f420683fc843f 0x16d4376427987ca))) (q (q (w 0x8c005835684f7 0x13ee0228a0e8017 0x26fa2dac6d50d85 0xc2c00582e106aa) (w 0x116c22e841103ce 0x110c0f6856b107e 0x13ec13384c3123e 0x5e44f141e78026)) (q (w 0xfb41f5800f025e 0xb9a0bcc5510aaa 0x8bc11880a30266 0x1c3a051c4210862) (w 0x1a940fe854f0f62 0x1bb44d9869f0d32 0x7840e682c70e3a 0x12c03a80370266)))) (q (q (q (w 0x28c1c5842509c2 0x120c007883f00ca 0x2c30e855708da 0x79c48f844302f2) (w 0x130c219804504ce 0x1a62005c01309f6 0x28e38e89b313ea 0x25c4db81630291)) (q (w 0x6c186830b0356 0x7b42b5841b08ba 0x58e00984c3123e 0x1caa0f0c51d0e31) (w 0x78405141e78a3a 0x25c0e581488147 0x117400d830d0616 0x58c241856b0836))) (q (q (w 0x4c26180a303da 0x2c48f80450866 0x2c051826d09f6 0x10cc022801309f6) (w 0x1bb40fe86168017 0x26ec4cf870b0e3a 0x2e0058433008a 0xf5c26280310ca9)) (q (w 0x10441b0842b13fa 0x6da051c267107e 0x1c643858701068a 0x1874051871d0293) (w 0x4c26180450936 0x49435540a39176 0xb441a286df0e8a 0x1c0436f81e107b6)))))))) (q (q (q (q (q (q (q (w 0x126c092c6ed0e16 0x2a0b1c04510aa 0x130c0518361067e 0x1c02005c01309f6) (w 0x61438b8719043e 0x5e448f41b79376 0x2e27d80a30016 0x2c38e81b70dd9)) (q (w 0x4c27d84c3008a 0x13ec26181628017 0x9e2005c00b0026 0x1161f2843d13a2) (w 0xc9a051c00b0026 0xda42338799019a 0x28c005843d0e4e 0x28e2e087c68017))) (q (q (w 0xcc03e40cd88de 0x106c074826f06ea 0x1b2406686d082c7 0x94c35940cd82ae) (w 0x2c38a41578476 0xeb4500841e8017 0x11043f387950ee6 0xdbc1eb4179902e)) (q (w 0x31421684670716 0x21741608511017e 0x15fc19681ab02f2 0x2e0058441102e) (w 0xc8c21683b708cd 0x1b320dbc0bf018a 0x2c2b4421f894e 0xb9e138856c85c3)))) (q (q (q (w 0x154193c9070329 0x153c0ca432d849e 0x8e411e86b486c3 0xc340d4854686d3) (w 0x5b407d89730232 0x1512186c1f302d6 0x31c075803302c2 0x31e1ea846908c2)) (q (w 0x1aec1a286350ed1 0x58620b841b0e02 0x10241a280c70e01 0x1ac3b4860d0b8e) (w 0x8dc1ed81610d76 0xdbe3048194818f 0x31c13886cd10b6 0x1bcc36f82c90406))) (q (q (w 0xb8438582370016 0xcb2063c6ed0e2a 0x1bcc32881fd0e3e 0x31c150821b0e16) (w 0xd72063c6ed05c2 0x1aec380806b0542 0x9bc42a86ed0dbe 0x1c2c06382630632)) (q (w 0x283a063c2e1046e 0x7f419642c984ce 0x31c0a4429b8536 0x36630480d88293) (w 0xc7413886bb0ed2 0x1bb436f827b0406 0x15bc16482370de6 0x31c38c87150016))))) (q (q (q (q (w 0x1c0424f814884f7 0x1c5438c827b082e 0x106c2b84149818e 0xb26136810c84f7) (w 0x492170c4170ade 0x127c37686df0406 0xb843c387010e32 0x2c0a487150dda)) (q (w 0x15a2063c71d018e 0xb2c14d412584e2 0xa6e276853e8293 0xb8602a823d0b71) (w 0x1043c8832f1001 0x11c423986490c9e 0x28c40482af0562 0xf6c24f834506ba))) (q (q (w 0x106035823d0a3a 0x163a1aec39d0875 0x128436443758f7e 0x127c36943b78e0a) (w 0x14fa1dbc3b7094e 0x1ed42c0841f8346 0xc8a210c44d0ec2 0x31405f8467079a)) (q (w 0x205c2bf885d0f6a 0xc8e06387e90882 0x2c19184211291 0x6dc1604323818e) (w 0x15fc0d5817910ba 0x31c0dbc441102e 0x11361d385108877 0x119c20b838b07ad)))) (q (q (q (w 0x2fc0628567085a 0x205c2bf885d0a0a 0xc8c21d88dd0882 0x5ca005c00b018e) (w 0x6ac47440c78076 0x126141804882e7 0x1a52141c3930625 0x95448143138906)) (q (w 0xe4e23f881a8647 0x148a1ebc1fd1351 0x82c4d1443b88de 0x127e1f58a0688d3) (w 0x2612253c551135d 0x10fc0c544c58306 0x138610589808317 0x9ea27dc24d0c15))) (q (q (w 0x9c1b64523906a 0x151e053865686db 0x129a2b8c99b132d 0x7ec17044a78902) (w 0x15962b2846085c3 0xa92110c4a30441 0x11cc30242a58546 0x15c610585708b1f)) (q (w 0x1f92196c2ab0659 0x2c38d417982f2 0x16e625f853e8017 0x1076137841d0e51) (w 0x1aea2dcc1e90b71 0x14f2140c6f30502 0x12f625e85c187aa 0xc36136830d0ff5)))))) (q (q (q (q (q (w 0x18c0f582df0185 0x2440478071006e 0x107425f801d00fa 0x9ec074826f0836) (w 0x23e0fe828080c7 0x1692048c4bf05cd 0x9b430f40398072 0x1f620d807c8187)) (q (w 0xb7e1c5861b0895 0xd8220ec4811281 0xd860fd82cd0472 0x81411789590469) (w 0x171e1c684ea8897 0xb9a2f7c38d06c9 0x64c2bf42e78986 0x7560ea85308327))) (q (q (w 0x2072104c8270411 0x1e6c1c04605840a 0x27cc0fd85a48703 0x182e365824d0dba) (w 0x7ec11c803906c1 0x183604f82908073 0x8b21a3c34710dd 0x12844164617840a)) (q (w 0x186e38a87190d9a 0x145a317c385001d 0x1b3438e87170942 0x1e82250c7150de6) (w 0x249c2bd4517897e 0x190e3ec81928c6b 0x46a324c1ab0589 0x8e4403464b834e)))) (q (q (q (w 0x814171895a8c9f 0x10c44af842a8ca3 0x1b3c25687028ca7 0x187a1dbc3b70e42) (w 0x184450244ad84ce 0x18c41984225844a 0x82c48b4611804a 0x170e2e1828e8c3f)) (q (w 0x19560f4813302d5 0x3a32bc441056d 0x15410b46618c3e 0x26ec25087188d2b) (w 0x1d5c20d80ea8943 0xeb43b9846708c2 0x64c15b82bb0eba 0xb120c9c441102e))) (q (q (w 0x280c3bc8a210052 0x143c1458073123e 0xb942258291033a 0xa60528031040a) (w 0xaee01880330bdd 0x294287874f001d 0x8e431a45ef8576 0x1b2e37986c983f6)) (q (w 0xcc4da884b08c5 0x13436546cf819e 0x3c49685470526 0xecc48f861f02f6) (w 0xc420d86cf0866 0x1c7401486df0066 0x1b460c985ef0576 0x155436ac4c5051d))))) (q (q (q (q (w 0x26d421588ed0ef2 0x1c0e15d80a50ed6 0x187c00780650a8d 0x1b4438183b30886) (w 0xc40c982bb0bde 0x6143e843b38066 0x1a6433186a50dde 0x7ec2a745478d3e)) (q (w 0xb1c2c5854f8d56 0x10ac1ec85550516 0x26642bb82930866 0x19744cf81850a8e) (w 0x29436f871d0766 0x1e021d9c1930052 0x24544fd854784d2 0x1d0c38446d18aaa))) (q (q (w 0x1aa4331879b0dde 0x1bbe0c2858b0d56 0x143c218838b1319 0x107430f800f014e) (w 0x19245084705840a 0x1d3c439809f084e 0x162a384c3ed001e 0xe2c275470f938a)) (q (w 0x3c0c18709131a 0x1074382855107da 0x1e02384c2050326 0x1c86133822f107e) (w 0x1c84393c3b71355 0x10cc2bb869f0cc6 0x26ec19284310852 0x8d42a386168e43)))) (q (q (q (w 0x3c08381030522 0x64c102871d0e42 0x26e42487090136 0x26c083c2c70ddd) (w 0x26e38481931376 0x19e41db852f0e49 0x1a8408e812f0cc6 0x69c4cc86150d3e)) (q (w 0xb40bb82890526 0x1b441de83bf078e 0x614102842d013e 0xfac1aa83ed0aa2) (w 0x112c4a58616876f 0x814148817d01fe 0x109c21183b6877b 0x3c08383ed077a))) (q (q (w 0x26ec04d83eb07da 0x64c38e83b30e12 0xe3405488ba8137 0x162a054c00f0902) (w 0x1824352864f11ae 0x19c2bd869f0d32 0xa4c365804d0096 0x155c1638433057e)) (q (w 0x834053850f0ed6 0x12e38e861f0152 0x13ac26284270b85 0x3c0c1859d05d2) (w 0x15442aa83eb07da 0x1bba025c6df0096 0x1b7c02589bb142a 0x12e1d981930136))))))) (q (q (q (q (q (q (w 0x132204dc91f0369 0xb6413187870226 0x8360fd8666820f 0x106c35d86f70bfe) (w 0xeb4276829308c2 0x1c7405e859510e6 0x22ec007820b0e16 0xe2c3be42bf8ed6)) (q (w 0xb7416d8037075b 0x3c08386df057e 0x64c025876b1176 0xffc43980a8820f) (w 0x120c05442bf923e 0xb7416d8037100a 0x247c15a83ff057e 0x12c0c98107087e))) (q (q (w 0x106c1fb84c88153 0x1e04215410784f6 0x10215fc4110f4e 0x1aec380871903f6) (w 0xafc020c6df0e2a 0x1c2c38e827704da 0x9b602581070326 0x9b426487870081)) (q (w 0x1c740258277020e 0x1c9a020c1930e16 0x1a944f582c70df6 0x15dc34f86990cc6) (w 0x104219843f056a 0x12c05489bb0e3a 0x13242b340418326 0x1f2025c41b07ee)))) (q (q (q (w 0x2a03ec26f01d2 0x18ba020c5590082 0x2a63b5817d02ea 0x3ac21580c51101) (w 0x14f2083c4670176 0x117c5008a21074e 0x1e406b856708ba 0x494478850f0bde)) (q (w 0x1b0a0bec0a5097e 0x1af2136c71305c2 0x7ec0b086f5065a 0x58636f826d0e16) (w 0x15442aa87790211 0x203c3b5875711da 0x7bc0af815d123e 0x10425f85690a7e))) (q (q (w 0x57e020817d0576 0xa4c2b4823702c1 0x203c2328a1d07b2 0x11540af8503123e) (w 0x29425f812511e2 0x1040be80cf058e 0xafe25f856682bf 0xcb61e9845b1441)) (q (w 0x14f42a281a5123d 0x57c15f832d08ce 0x12fc052817d019e 0x404144415f8082) (w 0x67c0d4864902ce 0x110c48f81ef0a7e 0xba401b83cd020e 0x6c478845502be))))) (q (q (q (q (w 0x40602084bf024a 0x57e05489250855 0x57c48f81730edd 0x1ac35a417d8b72) (w 0x189c30385a5044e 0x1c2c36f899f07b6 0xa240e681f9023a 0x19242a2845b0152)) (q (w 0x5f404f85b91116 0x11542b38569046e 0x7a425f812511e2 0x159a0bec0410202) (w 0x28741ec829302c2 0xb4289809f036a 0x5ac0d48237123e 0x26442dc887d02ce))) (q (q (w 0x23c422a817d058e 0xc425f81250036 0x406020810103d2 0x4620b0c91f0709) (w 0x68c144417d8352 0x159a196c1f50332 0xf3448443b38836 0x11540808029006e)) (q (w 0x9cc2b443b78082 0xede08083b3076e 0x150c0a1817310e9 0x1dc1e68235020e) (w 0x20fc014832d006e 0xef622a850f040a 0x14841e3c3db0145 0xfae4cf86e10dc6)))) (q (q (q (w 0x270c1f589a71065 0x10cc48f819d03f2 0x126c20d80e108ca 0x11542f780a50e3a) (w 0x150c1d38a2081c3 0x15ac22f845d1402 0x384139807901ae 0x2942f787010e16)) (q (w 0x1041de850f076e 0xdb444540e18202 0xdb61aa89f0833b 0x22143ba800d006e) (w 0x1bcc27d86de87d7 0x1b843718521019a 0x269c4e18832819b 0x1182066c433019a))) (q (q (w 0x334083c1070836 0xfac14481f9019b 0x150c0ce85f30c92 0xa321fbc9d70e3a) (w 0x3840fa81a30332 0x332070c101014a 0xcb40cc81f90f86 0x7d40d2853b0346)) (q (w 0xef438e80e107ee 0x115408083b70936 0xc841aa40cd8082 0x109421189f11092) (w 0x386075828f08ce 0x6742f983eb0c92 0x1154014883f040a 0x66407040eb879a)))))) (q (q (q (q (q (w 0x150c0fa81a3004e 0xa401b83cd01d6 0x38622a8205107e 0x150c075c19d1059) (w 0x1de4346432d8936 0x1dac3ab8a210856 0xf6c1b043bd814a 0x1b2437843618de6)) (q (w 0x13414986df06c2 0x11b42a984a7051e 0x20b438e817b09ca 0x14e41de8433123e) (w 0x354052849b07a6 0xedc07080cd05d2 0xef6080804108aa 0xa3c2a984e51059))) (q (q (w 0x247c0d281a30332 0x33c1de8467065a 0x126c07082e9014a 0x3340208101076e) (w 0x14fc04f8648819b 0x71c0e182890522 0xb8c2878077046a 0xc422a8205107e)) (q (w 0x79448f810681c3 0xcb60188545038a 0xede2ce8023001d 0x73432488750289) (w 0x27c01681e50a7e 0x159a0afc0a902be 0x11540af83bd88b6 0x57e19683d301c2)))) (q (q (q (w 0x3c08d848308d1 0xc401a80230a06 0x10464cf836087ef 0xfdc22183ed0369) (w 0x1c2a1f6c88b0a06 0x14fc36f83ed0822 0xcfc0af81c50396 0x38438e832d07a6)) (q (w 0xd5c080804108aa 0x512070c0cd006a 0x5cc43a8289040a 0x5d40f28543039a) (w 0x41e0188107123e 0x10cc2bd89ad0d3d 0xc9414484290526 0x21240e38139090a))) (q (q (w 0x1c7403b849f046a 0xc401a8205107e 0x10422a850f019a 0x41c1d483b7105a) (w 0xd5c08080410a1e 0x38424d80cd006a 0xb8c0758986820f 0x1bc406c860a81d7)) (q (w 0x15ac11b83610e1a 0x3c236876b08b6 0xc40bf802309ca 0x1b7c416803506ae) (w 0x1c7407583a90a72 0x41c16382e30392 0x10422a80e10936 0xeda011c0cd0202))))) (q (q (q (q (w 0x222c19f809f131e 0x29c1db40cd8a02 0x274066897b0086 0x11b41b040438302) (w 0x1c5206cc4e5019b 0x49400d40e1843e 0x14f2075c4bf061a 0x17bc01b83cd033a)) (q (w 0xe141c1836c8203 0x7c448f8513020f 0xdc1e685450a7a 0x143c080807910e2) (w 0x40622a827b0f0e 0x1e9c116878112ad 0x4961028263107e 0x155416f85ef006d))) (q (q (w 0x27604e80bd0aa6 0xd5407384470059 0x54c48f838508ce 0x10fc0834139879a) (w 0x269c1e341078056 0x1c2c4cf87010e2a 0x41c15a828903f2 0xdc09c85f307d6)) (q (w 0x148c287807910e2 0x40424d8125013a 0x10422a802301d6 0x119c1808568813b) (w 0x28a080c1f1123e 0x1b7c38a83db03f6 0x159a051c701133e 0x21f42a2820708be)))) (q (q (q (w 0x143c03b410783d6 0x28a092c2630f4e 0x126c02180a3934e 0x4943858357020e) (w 0x27401a803100c6 0x1c02021c0410046 0x247c233406381c2 0xf342a281f105fa)) (q (w 0x28e03180a2813b 0xf34051819d0271 0xb6c07580370e16 0x10402182dd05b2) (w 0x8e2ac800b0046 0x10607e860d06d5 0x118c0818a1b0ae1 0x21d407d80ff058a))) (q (w 0x8d404f80bb0286 0xf2428780770896 0x20fc0c98029006e 0xa620b84ad040a) (w 0x1d72021c2930941 0x105c22085830d4e 0x147 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,16106610729),(3,2804229396314603143186),(5,126458065797240),(9,16644907238),(16,1711436584052170821),(17,136904634433736),(18,224855228514332),(20,616563660215203131303159849134),(23,3317806),(28,11437544332283695603767),(32,623979815249787191905031094437),(33,76171182126845788119605416),(34,16711852232),(35,106663500800151),(36,103915862605979),(37,1121528264047263897),(40,11363757330148186365977),(45,959373384130699413),(46,7859231816388424515733),(48,89620667891861),(49,126457260343401),(55,243219670256246802),(61,519989829192404724739403317395),(62,9187347843501601792136),(63,14130498728526183063577),(65,1315105519970877477),(66,1342130966160039973),(71,11364059124102127386683),(72,1121528812863299737),(73,1414215499508072507),(75,6973698017312745242760),(77,129206710657196),(78,1085495067438227647),(80,7158192487895150117023),(81,139104932667579),(84,120958829846699),(86,13624737991),(88,102770500966292360578662429),(90,186922681475101),(93,105563922063512),(94,8670888555083097137330),(96,55617340003330373889319048),(97,1121515067961516201),(99,52178243255081260601996605983754985491),(102,1022422676918673463),(104,7464206541841990516437506886828060),(108,71335294191762360129724471),(117,1121528811789754537),(118,1387141674337361955),(120,4464580473188065361940),(124,12544330952411215003673),(128,9187564043774862041265),(134,16107503675),(137,855785096552456355),(138,9298240006267967471818),(143,13208364209916566904867),(147,8338874191051207770307),(159,8523251547150365376687),(164,562996687028051993),(166,1724947381122162729),(169,1085497266528592045),(170,115463336714093872965558308),(171,100065759141929),(173,210014304608303),(176,13087760556),(177,75264487608992087271481480),(185,15906611389),(188,16980123834),(190,15906152610),(194,131957100691567),(195,579413671530262612657850040474),(197,8892326058355617939644),(200,136905372639433),(201,16980582587),(202,1891580567334928440),(205,129207784562861),(218,1058466872805515436),(219,16980459706),(221,855787287588814872),(224,11437481256048577101871),(233,136343670186025),(234,111225344864161882050142255),(235,139104395952284),(240,16107036775),(241,4787126568747871626573612152340648),(243,1135039055815106663),(251,1080969476504428716),(260,128658296987795),(262,1387155418501275673),(263,16980287676),(264,16980517099),(266,14497259668),(272,886468435750516846048680861751),(274,93698835407558386215436310),(281,7121285486198861906070),(289,1396151622304153625),(293,100065759666233),(300,96718530190178667869995049),(301,206716306726937),(310,76170148739824208098852919),(316,16711852228),(317,136904768495769),(320,11364059124102127386674),(321,22146539589),(333,132506721845357),(334,136903493427383),(335,1387159816480686109),(337,1711436585461309485),(338,14316384837784073633851),(346,112163139592379),(347,139102986444987),(349,129205704024223),(350,139103053553853),(351,136905372663977),(353,138552223965370),(356,1121528261564112955),(363,208915598581789),(368,382840057213935641),(371,1121515067961319577),(376,8523224525002509721750),(381,1121515068431278271),(385,58337681405931763935813792),(393,1085496715363246236),(394,1067458677488173212),(395,13909408017268712341533),(396,1121528812595126465),(397,15839600837),(398,105565599031351),(401,1387175208435343380),(403,37781330218942909955588116),(407,12544348966810664149065),(409,812186592599899358982828531720),(412,7527140881267734954138),(417,364833356091064348),(419,1612349146718330947),(420,120960776151193),(428,8523323606392395554974),(430,558497485715505180),(431,102770796199776928974577734),(433,113945095781774238230585369),(434,927852587000488110),(436,105563317280823),(439,1400688207951544376),(440,75264155603631956639121576),(442,209463139803161),(443,70125667485961969869537416),(447,1711436585125978189),(448,1878069771338743873),(450,120959366815916),(457,127006882062499),(459,186922681638989),(465,1040455772025528495),(466,121510129410202),(470,129206509330595),(471,126946509272449804241715256),(473,16712007833),(478,136904768725201),(480,11364167244026611171378),(488,113262651236539),(491,1414199006430838810),(494,114852564932255953115930668),(495,1058452577812177042),(500,117112149917858),(505,1049450876853821612),(506,16980517077),(509,9187518980837935972488),(511,1058449279075852435),(514,120960239280285),(522,136903493353625),(526,15772180658),(527,1085497268139172013),(528,139104396050653),(541,13208350699117684842537),(550,1080994218401947820),(551,14832804012),(554,16980517051),(555,139103993241793),(556,139103993241788),(564,68311909709049317496742046),(572,213310087823369),(579,544992735221301270),(592,76171182126845788119433276),(597,111225640025578958186094633),(598,1121515067961434281),(606,136905372827849),(616,126941232931663381042520114),(618,210014305083454),(623,126941823128402244862935084),(624,68311430107225745406591139),(627,8117526774615245340820),(628,132504641609881),(642,139104127639708),(643,3383607),(646,138554573168874),(647,12752216211),(651,136905372475561),(665,120960373162133),(679,210563054059575),(690,1121524415085543609),(702,129208120033446),(708,1085473625753477280),(710,213859441066002),(711,983018086744087238368238649385),(712,1387163115082678308),(713,216059135492124),(715,220456510832658),(716,222655534088210),(717,220457182003228),(718,129205368479907),(719,8707732500335073534116),(720,3449209),(721,3481897),(723,3547457),(724,36574175502958530512158776),(725,15839617219),(726,3252489),(727,342314807795744796),(728,41784529223708),(729,217708402933788),(730,12544920993787026571356),(731,222656205258780),(733,3186734),(734,8744603470484557111450),(735,3244078),(736,132506990739657),(738,58337681405931764070031520),(739,129207784464554),(742,1139543212782231701),(743,1085488470972506272),(744,1121523315305283753),(745,3514649),(746,3186971),(747,1139527816935088315),(751,463909797369233426),(753,3219749),(754,161083554103324),(755,3252519),(757,869298093988061337),(758,129206241001671),(759,129205368479903),(760,3186987),(761,138554371817629),(762,1346600480524247074),(764,2498606),(766,8560329705973458780318),(767,3449141),(768,846779545692692634),(769,11363577191111296696349),(770,9187320822454331687062),(772,3449143),(775,13245014476742516326422),(776,2804229396314603225116),(777,3416379),(778,8338770589565932830883),(779,855786745887121574),(780,288265014660743214),(781,8855491124150113058984),(782,13020618931),(783,129206710657187),(785,26106257515),(786,15975173135897138233376),(787,229254751731762),(788,3219805),(790,3252549),(793,2449454),(794,4612100382582213328916),(795,3481929),(796,544982288182951961),(799,14094708618988599263279),(800,4464526443738177142804),(801,16980467899),(802,3394583748519991328793),(803,3383639),(805,12684951717),(806,3219821),(808,842274297670394025),(809,1053957775351627930),(810,72846340749794557503545480),(811,16980123835),(812,1062978719843754157),(813,208915598770235),(814,131957099831405),(815,4464607518978239905862),(816,1058461374173634706),(817,3449191),(818,3481959),(820,3416427),(822,3481963),(823,136347026006057),(825,129206912049330),(827,563016481123033144),(828,3481969),(829,170428463505433),(830,15504007314),(831,13355951675504417628234),(832,105565330595899),(833,1612347497450889254),(834,1085494518957547718),(837,4612231013362907709496),(842,11363577188362114859033),(843,8523323612441722732690),(845,1711499815501168765),(846,89464975092337560468619289),(850,3383679),(859,544989436686303282),(867,105564391546937),(871,72544220137503072672276639),(872,5050842464272682268677419922841746),(874,594282251034253161519287394458),(876,864793395250847802),(885,1080980471285088340),(895,208915598811181),(897,8855495622252115222687),(898,129206710657207),(899,616564568016525613482655465634),(903,864759855314731070),(911,12886425663),(918,11806479192865823457328),(919,112161730027669),(920,136355549855849),(921,8523301092793580413097),(922,1693419987928932408),(923,65288746528717261354745992),(924,120960574488725),(925,114912388505794),(926,25233924121),(927,3211310),(928,36286971002898),(929,208915598770241),(930,210019204644974),(931,26307190843),(932,158883859677202),(933,132506990739663),(934,25692477869171840758489106),(936,129758144258218),(937,1751946988720766997),(938,1085497268139327537),(940,37783101322573159686701104),(941,13020651699),(942,139101912670395),(943,1139541013625012411),(944,16980353196),(945,1728674),(946,129208120131762),(947,14497194185),(949,14765482131),(950,1085494518957400233),(952,120958964162739),(953,16980222155),(955,918840439406518426),(957,1121523314097201315),(958,129206173786275),(959,5033754693),(961,4058562950183015301158),(962,136903694753975),(963,136904768495799),(964,96717496956335008839499805),(965,3088753),(966,25703686200),(967,25300942910),(968,3416405),(969,1697907642758479940),(970,139101912703165),(971,27918278712),(972,1745050),(973,3416445),(974,3121529),(975,207266331197500),(977,136904701386921),(978,186922681532441),(980,8892199942722040438944),(981,1062978720179380399),(982,8117540287063797637321),(983,136905372664009),(985,544997684231520312),(986,139104396091548),(987,3416373),(988,136905372786904),(989,113262516822174),(990,1044962122311065769),(992,206716307120201),(994,1414199006632304666),(995,13208364209916567371849),(996,8707854108522142318788),(997,113811936993429),(998,129208187412678),(999,127558851780647),(1001,4464580486933705687060),(1002,66527836307518),(1003,28253823080),(1005,206716306726967),(1006,25233924161),(1007,8670771448846790983843),(1008,84627500849882925092773908),(1009,10330505466592283009044),(1010,16980476097),(1012,16980517057),(1013,131954818482281),(1014,121510263562434),(1015,127558852403363),(1016,70126220762173494508462216),(1017,70126220802705891154796680),(1018,71032730672951778725888163),(1019,824256599484973113),(1020,14228742341),(1021,1121528812863496361),(1022,208915598639169),(1023,4464580490782197825561),(1024,213310356422684),(1025,16711999689),(1028,1540276157235519513),(1029,136905372786872),(1030,1693419987324444697),(1032,12885893177),(1033,544968544019054612),(1034,1053955576194097299),(1036,1044962120432017571),(1039,121510263169170),(1040,186923151433796),(1041,1693419985244192809),(1042,16712007881),(1044,2810167),(1045,129758144553167),(1048,16712081609),(1049,563010432735363132),(1051,1062978717763461299),(1052,1540287703114391574),(1053,228706539601976),(1055,16711606425),(1056,124258908389563),(1060,124258908332215),(1063,111225344855152482161532969),(1064,1387141674538827812),(1065,128656686538949),(1066,12483739699),(1067,864795044787658908),(1068,11437274092115052650534),(1070,112712828297402),(1071,139103053717676),(1072,72846488539929276753395888),(1073,2072789),(1074,131957302050973),(1075,1720480622986510395),(1076,8523251547150365376681),(1077,1085496717980836042),(1078,132506722050224),(1080,869299194237804694),(1081,1058450378654703779),(1082,855787295844130979),(1083,136902687924377),(1087,1711436585461702716),(1089,11363613217159536590877),(1091,1878069767848624157),(1092,9335110951675620638893),(1093,132507057873052),(1095,7600927857562640384174),(1096,65289410679062857581273236),(1097,28253823032),(1098,563016481123303480),(1099,563016481123041336),(1100,129206576603334),(1101,65289410679062857581273238),(1102,1040437629345521833),(1103,129208120066218),(1104,1085480772847411358),(1105,11275280441),(1106,1139539913106489500),(1107,16980476117),(1108,136903493427353),(1109,229254751731771),(1111,25233924137),(1112,342308210256216092),(1113,13577312602188096593961),(1114,114859537981652103437107245),(1115,1441214007528087593),(1117,15772385475),(1119,109962438058089),(1120,213860716535842),(1121,544992736093814834),(1122,508948543697199132),(1124,1058461924466311335),(1126,231453775011890),(1127,129758144077987),(1128,1396151622773956646),(1129,15704399983),(1130,16108044399),(1131,1080990367291924544),(1133,8560329705973458854034),(1134,16980467905),(1135,113262651236535),(1136,102266125508775),(1137,1044962122311000233),(1138,132505916842185),(1139,139104395952315),(1143,342297762815238165),(1145,1085497268139204777),(1146,243219671330119714),(1147,4132561623149539852316),(1148,1342132618984276011),(1149,2804103279580172009500),(1150,418880949934456860),(1151,111613786210450),(1152,873798943896707223),(1154,70126184012814281074090120),(1156,8892375593003649450152),(1157,70126220726137000102748296),(1158,10403119253),(1159,127556637245542),(1160,10330856755609085313032),(1161,120959299707042),(1164,111225344864161332294426697),(1165,1040456322787778709),(1166,1053954476615459010),(1167,1810604),(1168,732891939128568139848995905544),(1169,1414199006632304682),(1172,11363577188362114899993),(1173,8117526774614708150424),(1175,13624737989),(1176,1711436581904424997),(1177,129207381934275),(1178,72845197051658138817970329),(1179,563010433809129531),(1180,8523265061247782371497),(1181,11363577188362517512217),(1182,210014304657455),(1183,562996687028019225),(1186,1711436583582310429),(1190,113263121064099),(1191,1396146674501730326),(1194,878304192523108507),(1200,1044962122311065775),(1204,1121523315976249510),(1206,108202661326181395658629161),(1207,1139539913508995228),(1208,1080969475899916351),(1212,1085494517682479270),(1215,126455112474729),(1217,1139532216055341243),(1220,1747465381138309164),(1221,8523265057399156056214),(1222,113262516986039),(1225,418880950270001180),(1228,1711499815500619836),(1229,127007687327907),(1230,14765695178),(1231,15705358435),(1235,15705358447),(1237,1612417324895764584),(1240,14765605026),(1241,1711473424000327772),(1243,1062978719843868847),(1244,12483272765),(1245,138554573144173),(1246,105564391481393),(1248,127007687401635),(1249,12885925949),(1251,1053963273178226863),(1253,106665178579099),(1254,1053968770064654440),(1257,12214804537),(1258,106663500767381),(1260,990907379964403874),(1263,8892321554206771650719),(1266,7158183480145535647906),(1267,8744625990132565426349),(1268,208920095203420),(1269,1720507014756220990),(1270,12544920993787026571332),(1271,8707723493685574607012),(1275,111228259710937055728861288),(1276,4464580486933705687065),(1278,129207381934287),(1284,111225787599531549674766384),(1286,927842140230459543),(1287,16107651240),(1289,8707921675710759395486),(1290,12885418039),(1292,12886392895),(1293,995411528877826221),(1295,15385080012813586153514),(1297,1490995),(1298,9187528014428355731650),(1300,1017928977527300258),(1301,855786745484361887),(1302,7600914345113819660458)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2304538,get4 s2304538 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2304538 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4405386d10cc1 0xd41028181083a 0x10c14440e18062 0x12b41028235038e) (w 0x1da021c0e1082e 0x28c07080430412 0x8c0148031107e 0x3c1a588988053)) (q (w 0x10408440438792 0x82c43981830906 0x17bc01b850f0086 0x267c2a789ea8083) (w 0x1bf4166826c8087 0x386412802280ef 0x130c0a380410c35 0xa401180a301c2))) (q (q (w 0x143c45d83de8083 0x286c3a8866081c3 0x604070891f02e6 0x154c2e340e18a1e) (w 0x3844398289001e 0x1c52070c1810a1e 0x3f630486f30072 0x28541ed80e10085)) (q (w 0x104014870b0dbe 0x1aec50a82e08053 0x1d8a020c6df0e16 0x10e382838b0efa) (w 0x26ec0c2870f0e39 0xb8c021803681c3 0x8c05180e105ca 0x27b2021c029058e)))) (q (q (q (w 0x181c3c885b506ba 0x1dc33d82a9054e 0x1de37e86e70d86 0x8e40fd81230f05) (w 0x1bf437386d703ce 0x270c02041038e46 0xb1c01180a300ee 0x362020c0430052)) (q (w 0x3f434f407789da 0x5ec03b85770147 0xba43818433123e 0x3344db407787b6) (w 0x28c3a140cd89da 0x1dc066870f11ae 0x1b7c385810307b6 0x10443b82c70c86))) (q (q (w 0x10601180290086 0xb1c020819301c1 0x11bc26c40298052 0x105c3d780288083) (w 0xdd42bb40298046 0x10e385871d0d76 0x20dc137843309da 0x21cc007856b1176)) (q (w 0x143c3b382b5017a 0x8c01484170cae 0xdc05481e280ef 0x10cc43884610792) (w 0xfcc137804300f2 0x26ec3c285670ad6 0x195c28780770a1a 0x105c3b382b50186))))) (q (q (q (q (w 0xbea021c0290046 0xb7416d80370792 0xa401184170086 0x2c01180290632) (w 0x10fc0da400b8ab2 0x1e6c34d40238056 0x15435d40298d52 0x1de1dd84908087)) (q (w 0x1e61a9877b001d 0x126434b80ff1455 0x4ec07f8a2c8147 0xee424840a98926) (w 0x124c43a82b5076a 0x3361a88126817b 0x124206cc34f06e1 0x23fc24840e18962))) (q (q (w 0x1eec24940fd8852 0x41e05286d48207 0x2a092c3a51029 0x272a093c20b1336) (w 0x1dc248843106a2 0x4ee0a6858a8273 0x49605381250ed5 0x4520a1c2bb1451)) (q (w 0x1eaa0a2c00f071a 0x1dac1ff803702e6 0x8c04d8143028a 0x8e3b1800b0326) (w 0x41c081409b824e 0x40e0c1820b0b3a 0x1c2c36f82e10d75 0x1b3c40f808c820f)))) (q (q (q (w 0x1e400e81070836 0x33c06a82c70016 0x1b7c09d86cc811b 0x40c04d40cf8de6) (w 0x23204dc00b0046 0x24052828f0526 0x26340c1820b001a 0x8c04d84b70b3a)) (q (w 0x12dc1a986970016 0x8c004800d0136 0x26f43ac40238016 0x155a046c0cf12e2) (w 0x143408b81ad0092 0x5d401881c3026a 0x124249800a8093 0xc7c48f83650862))) (q (q (w 0x1244092800f01fa 0x8c0c9800b0ec6 0x33c4fb89708093 0x15ec350867911aa) (w 0x8143b884330e3a 0x12e424d82930aae 0x64c00580231376 0x5d44f7828c8137)) (q (w 0x10ac18f891f0e0e 0x45c0c9850d0862 0x40e092800f0972 0x10a40d6831f0745) (w 0x23542984107870a 0x4d62bb86a10cf2 0x1b4c37282410e59 0x169c09a89710df2)))))) (q (q (q (q (q (w 0x15dc0d686a3039e 0xdc0838433123e 0x1c7408180a5050e 0x126c04d8557040a) (w 0x12e408b850d1376 0x8c092800f0092 0x40a04dc1930016 0xacc01b80a50eee)) (q (w 0x26c0b0802b0b3e 0x12e40928117001e 0x8c00580490a1a 0x25a2024c7630326) (w 0x2354067409b8262 0x236c067c2c70e3a 0x82c004809b0152 0x64c006849106a6))) (q (q (w 0x26e00580490046 0x33a054c0fb0931 0x82c00480a30726 0xd4c01181930972) (w 0x34005809b096e 0x105c1a940238092 0x33e248809b8ace 0x3400482dd0145)) (q (w 0x2a41ac40a38416 0x33c25b83530146 0x2c024800d0046 0x5ec28184e48047) (w 0x1240b0809a8093 0x8a04dc4b10f9a 0x1512051c00b01c2 0x2a625881e5077a)))) (q (q (q (w 0x2a41b2831f0145 0x494007816101fa 0x8c258809b0ec6 0xbdc139409b8016) (w 0x206407f828f0522 0x106c03c8353092a 0x2942b48567082e 0x3410587ef006e)) (q (w 0x8c258809b0012 0x247c21440098016 0xeb41c5819b0ec6 0x243b181388047) (w 0x33442040798016 0x64c03c850d0636 0x2c00487630046 0x26e1e480d880f3))) (q (q (w 0x62051c12700f1 0x15b41bb84630116 0x22e20b834f0792 0x26ec38e88d50119) (w 0x22c046c7eb0526 0xba414888750846 0x124c098813d01fe 0x8c01a80330326)) (q (w 0x82c006800b0012 0x1852045c0a300f2 0xa3c17481a7027a 0x247c21181771436) (w 0x23443a40a98416 0x109c3e4802c811b 0xa241458177013e 0xeec24c40cd8416))))) (q (q (q (q (w 0x192c0848285085a 0x82c174808d019a 0x3451284b70972 0x64c011808b0a1a) (w 0xd403c80a30152 0x23600580090066 0x185c1c983b90ac9 0xa42c540cf827a)) (q (w 0xa616388d50e3a 0x8c0c9808d019e 0x1e405180a90116 0x2c0048033006a) (w 0x2361c187c88117 0x1dc270891f0179 0xb2054c49301f6 0xa3c48f809f011a))) (q (q (w 0x2a417b82f9035a 0x3fc20b833b0a1a 0x124c2b4856701f6 0x2a6105800d0016) (w 0x33205eca1b123d 0x23605e808d056a 0x2f636f867b0d75 0x234c2c586ab0c12)) (q (w 0xb1c16c807d0e32 0x2894286801d011a 0x22c3d180a9096e 0x64c03c800d0146) (w 0x2c00480230066 0x106c08080ba8047 0x247c2338461085a 0x1dc2a2853d034a)))) (q (q (q (w 0x2401184b1079a 0xa428740098016 0x11ec23f847d001e 0x8e0c9800b0012) (w 0x1ea014c1250cf9 0x26c00e816300ca 0x1dac16c84430fda 0xcc00780a70a1e)) (q (w 0x8c3d180290016 0x11fc23e85530aa2 0x76005800908f6 0xba4114822b0c09) (w 0x3c1e6850f1212 0xa42588033006a 0x11ec23f847d0aa2 0x143a011c4b10ad2))) (q (q (w 0x3a014c00f013a 0x12c40118029024a 0x11f423f847b003a 0x2600580090aa2) (w 0x25b200ec1c30925 0x48c123806b0c1e 0x15244044023868a 0x2672011c023068a)) (q (w 0x1282014c3fd125e 0x12e42b440339386 0x1de25c856680cb 0x1c0203cc2b50511) (w 0x219418a407b8952 0x5b40d4854080fb 0x128c380408b83de 0x26e2078348811b))))))) (q (q (q (q (q (q (w 0x2f2051c4bb02c9 0x124a053c6df063a 0x5bc26d40a988fe 0x33e135889a819b) (w 0x3661dd831f0ca5 0x2412070c5050afd 0x1cf435d40fb802e 0x36606c843081fb)) (q (w 0x1f62c1807d0afd 0x164a07fc08d0e29 0xa5c1774101852e 0x2c4081c8c50b26) (w 0x1ee03d871a820f 0x19bc36641098e32 0x1ada092c719022f 0x13cc298412783f6))) (q (q (w 0x25413f413183b2 0x49e11f8126826b 0x4e615189890549 0x4ee31387cf0445) (w 0x16ca0a1c4f906fd 0x14fa0a2c4f509ee 0x1bb20a3c5030cb2 0x914449414d8012)) (q (w 0xdbc121415f8d56 0xb20b0c24f059a 0xf9c1f441638352 0x1c2c243871a82db) (w 0x5d646a874482df 0x5de23d84b90f79 0x189a0bfc2ab064d 0x66e0ff84fd08ee)))) (q (q (q (w 0x67643386d90b15 0x1b620d6c01d0a89 0xa6408041b58d02 0x70e20682148203) (w 0x30a0e2c79f0ab9 0x11d431340c3882e 0x5ec4b741c787c2 0x114420041c9804e)) (q (w 0x8e40fd817e8397 0x20a44a7417f859a 0x8ec0fd806b0046 0x130443640238246) (w 0x13041bc41cd83e6 0x9440ca41d987aa 0x163423c892083c7 0x884035806d0bbe))) (q (q (w 0x123c08f86470b46 0x152c113822308e2 0x1a3c33284a50916 0x1a1c28381230492) (w 0x10041d8872e80db 0x9ac3d4411f87fa 0x12c425c810c83cb 0x7e620781ca83cf)) (q (w 0x76620c801703b1 0x1a12103c47b0925 0x1e541834209869e 0x87e20d87b8842b) (w 0x88609b84b5040d 0x33e0748419019d 0x8a628083d30a79 0x59625a81f302c9))))) (q (q (q (q (w 0x1afa115c1090ab5 0x60c300422d8a32 0xa2406982e88477 0x61c14540d3851e) (w 0x906155893a830f 0x28c1b3817d0a81 0x25e401b81e90caa 0x28e09b84b5092e)) (q (w 0x6c045811902d1 0x125c03880a30e76 0x354249867d08fe 0x4dc25a886905e2) (w 0x28e39d854480e3 0x11cc31380f50919 0x3a420c846a81ab 0x5f61d5853c81eb))) (q (q (w 0x32c0be841f0059 0x3a065c57f0b02 0x13fc0db407580ea 0x32e21088e70196) (w 0x32c25883f50015 0x218c004807c8197 0x218c00481790196 0x1e8c00541798882)) (q (w 0x235449b86ec82fb 0x26ec004871d0de6 0x15120dbc17d02f2 0x1ee20aec49302ba) (w 0x7a60db800b082e 0x1bcc35d893f0dbd 0x1ae40b086dc848f 0x215438e82470de2)))) (q (q (q (w 0x2a40d0811882c3 0x99c09b83fb0fe2 0x5e40f4801b02c2 0x145c00584b90012) (w 0x19400540a9836e 0x1ce2054c0a904e2 0x1b6a08cc1c3087a 0x5861b486b3049e)) (q (w 0x15b203bc40d00ed 0x4620dbc0a9081a 0x6de05481b704e2 0x14340db831b04f1) (w 0x6da0e1c0a902f2 0x23420dbc1c3097e 0x7042df41c386de 0x141c4b6854b0b1e))) (q (q (w 0x1a3c343806d0cca 0xcc41fc406d8492 0xf6c3c9855e8383 0x91e47185fc83d3) (w 0x3a124c0170e6d 0x23740bc400f8132 0x98e399861c8133 0x902136c76313b1)) (q (w 0x15641154241849e 0xce2b980328457 0x27520e1c2390385 0x162a127c47d08fe) (w 0xa1e28f8285859e 0x7a2142c5270509 0x1a243cd84350042 0x14c32040218abe)))))) (q (q (q (q (q (w 0x98c11a4053886e 0x984185428d826e 0x10342b3429181d2 0xa6620687b8852f) (w 0x78a151c0e903c9 0x220c0e242a5859a 0xa9e0fd823f0562 0xace2ad879d05ad)) (q (w 0x94e35d82530d99 0x8dc15dc4150015 0x94c36682550e36 0x26ec12a871b1016) (w 0x173a129c6cd046e 0x247c20242c58832 0x13dc2d842db805a 0x7ac29f42df8e2e))) (q (q (w 0x1d1c26841eb806e 0x19142ff84370b26 0x13dc15081fd1252 0x15cc129871709ea) (w 0x3ac0a682e38d9a 0xba6385865d06b6 0x1aec17488030e01 0x162a14bc27b052e)) (q (w 0x152c31184dd0372 0x18e407c82df0506 0x1e4433486a50c76 0x1a1c01288010aea) (w 0x1cf402986410d12 0x13d427b825700aa 0x7aa07cc3db0e2e 0x1d4c10941eb8e96)))) (q (q (q (w 0x1edc15081fd038e 0x7ec31f82de838f 0x1bb416e82b50376 0xf6c07c819b038e) (w 0x1a241e982eb0a52 0x1a1c28386a51002 0x94c36684af0ac2 0x19741ea87010ae6)) (q (w 0x13d405585b70ce2 0x1aea07cc71709ee 0x114c008819b8136 0x18b407c870b0666) (w 0x2ac34781450c6e 0x7c4257802d0ac2 0x23cc29f82530d9a 0xf4c1df871709ea))) (q (q (w 0xa5c38d83d50e02 0x15cc276865d03d6 0x51615d871a81f3 0x1bcc36f8a190385) (w 0x1b7c0a2812304de 0x48e366871b0e2a 0x48a0a2c2690575 0x197420d81450122)) (q (w 0x12f438040918ab2 0x1aec38a84ed0046 0x1fec366829d0dbe 0x2c048865d081a) (w 0x8c25882968047 0xb8c35d40238cba 0x24614c821f0e16 0x197425984ed0b81))))) (q (q (q (q (w 0x74416f41238e02 0x1bb4165831705de 0x15d434985a70de6 0x1a243cd89b30742) (w 0x68c0cc89e4828b 0xb1c396419983ea 0x3620d1c137046a 0x4dc24b81a3008e)) (q (w 0x11f423f85530aa2 0x1b340cc8144808f 0x154c23f847d008e 0x1a4c2d381cf006a) (w 0x1bcc38d82510abe 0x51430e8198808f 0x1244366813d06a2 0x157c023876d0926))) (q (q (w 0x1c6c128865d006a 0x99c03240478de6 0x12d409b849680cb 0x11c133807081b3) (w 0x154c23e886106a6 0x13b425a876d01b2 0x11e091835b0cba 0x1bb432e82990011)) (q (w 0x19740238091028b 0x162c29282de8123 0x16842b98317075e 0x1ff41d086870d4a) (w 0xcca0ccc6890f36 0x2cc1e282f502a2 0x18ac31e8945110e 0x197429485bb05be)))) (q (q (q (w 0xaac34985a70c6e 0x1ff41d084af0d1e 0xb3c41186890f36 0x1c5a0a8c8230332) (w 0x54438d419989ea 0x11c36682530122 0x11e2b981230de6 0x7cc06c847d10c1)) (q (w 0x1622048c4b50eda 0x4435d81bb01d2 0x6cc0de86ed02b2 0x188c2c582c71162) (w 0x5540cb88010e2e 0x1a3c34385a30d4a 0x66432e84af1046 0x1e1a0a8c2eb0436))) (q (q (w 0x556023865d0962 0x2dc04d87e30d75 0x71438584330166 0x26e25782b10566) (w 0x54441186910ba6 0x94c36681550e36 0x48c1ad80470122 0x5462b984ed0cba)) (q (w 0x1a442e9809b05bd 0x94c36681991046 0x48c1ad80470122 0x5442b984ed0cba) (w 0x1c5a023c1550e36 0xb542c580918a4a 0x66415382de8137 0x1a9404d86890f6e)))))))) (q (q (q (q (q (q (q (w 0x12d4129855d0d0e 0x11c36f849b0cba 0x3e429e409b8ae6 0x26e04d865d09da) (w 0x162c048819905bd 0x57c04d80471432 0x26c37980470dbe 0x1abc05986248123)) (q (w 0x3e6156858b1066 0x286404883170fb5 0x1bcc02386df048a 0xb8436f40918136) (w 0xa8414c870b008e 0x26e048871b0cba 0xb4404d821f0d75 0x24438d80470dbe))) (q (q (w 0x24438d81450cba 0x24607f89cc808f 0x26e32e84e9008e 0x19740f984ed0a85) (w 0x51602387148247 0x199438b85210f8d 0x1c0407f85630d1e 0x11c4cf812307aa)) (q (w 0x1aec12b865d028a 0xa6c32e41238136 0xb405585b082a3 0x48429e819707a6) (w 0x73c0f8869d02b2 0xd6c00884cb02a2 0x19742ac819909da 0x168c366809b0d76)))) (q (q (q (w 0x94c2ae868f028a 0x2ae023897f0ae6 0x14a090c44f11c9 0x1974090870b07b6) (w 0xb7c21d87168243 0x4840a8c1450332 0x1994366809b0d76 0x15cc129855d0d1e)) (q (w 0x2ac380804712fe 0x1c041ea81530246 0x197427681230156 0x2ae27688f28137) (w 0x8e04d80230e35 0xd6c02380450015 0x12340df84888137 0x26c048871a8243))) (q (q (w 0xb2048c35b008e 0xf5444880e50116 0x19740488701002e 0x20cc07c88fc8117) (w 0x269c37981991432 0x270c38b84f7008e 0x7bc49a409b8046 0x17c02d802d025e)) (q (w 0xcdc04d82650116 0xfbc00b837b066a 0x244380865d07aa 0x8c3ee86f28117) (w 0x3e601188108137 0x118c3cc808b0175 0x15ec38584330816 0x1e6c1ea82ad128a))))) (q (q (q (q (w 0x8c379809b0d12 0xb7c04887010cba 0x1a1c35282850332 0x51401186f30136) (w 0x1d5417a408b81f2 0x13b4156857b0166 0x1a243cd80230de6 0xf5404d86930b4e)) (q (w 0x94c04887010cba 0x25fc0a8808b0ae6 0x1994023808b0d9a 0x11c009809b0d1e) (w 0xfbc00540138ab2 0x8e009871b008e 0x197404881910e01 0x8c38580130e36))) (q (q (w 0x8e0f386ec8027 0x31a045c4bb0f79 0x2032048c0590002 0x12ec3f8409b895e) (w 0xc0c09980968177 0xff204bc8df006e 0x24c42c840c78aaa 0x4b423440f9855e)) (q (w 0xa841064123806a 0x4ce0348740825b 0x2a0a2c98d0511 0x120c272415190c6) (w 0x4fc506822e82a7 0x5563af857e827f 0x5560aa898308b1 0x5662ad878b0a6d)))) (q (q (q (w 0x85c12680ef11f5 0x1edc15088ef0426 0xe8449181fd116a 0xb2c3e280af0e86) (w 0x57e3cd87fd0c26 0x10c10941918de6 0xa840fe823704de 0x42c1fd86cc8087)) (q (w 0x1a54494801b0dbe 0x15bc35d8417025a 0x79c15081fd04f6 0x64400587b70086) (w 0x8f435840438e16 0x22a41e081570d8a 0xa840fe829d0ff6 0x1bcc021840d0f6e))) (q (q (w 0xb242b5412d82be 0x644021812d081a 0x65c2f280828087 0x744a681408107) (w 0x124c24883cd07aa 0x1c6a00ec53d0a7e 0x6e4042412d8086 0xa840fe827d07ae)) (q (w 0x55e04a87c4810b 0x57e16988f90269 0xfc4027862702ae 0x172c2fb809102af) (w 0x2dc2cd85b70bb2 0x7f4428821704ae 0x1bfc43f86130f6e 0xa842bd865b0742)))))) (q (q (q (q (q (w 0xfc04a40918f36 0x17642fb8627010a 0x7f42cd85b70106 0xe8437f887f0c26) (w 0x1e6c32d82a10af6 0x21407785f4807f 0x21601f80af07ae 0x15ec3098091000a)) (q (w 0x14a437f82a110fe 0x55c10b40958f36 0x1edc0fe8005007e 0xa842bd865b0c26) (w 0x4e42f885d505ae 0x10c04a85290e22 0x184c04240058f36 0xa842bd86ff10fe))) (q (q (w 0xfe09680910f36 0xfc12a829f11f9 0xe8437f87b7025a 0x1e6c150857b0cb6) (w 0x1c6a002c00507de 0x1438c403f84ae 0x17642fb815e810b 0x11cc23885970b32)) (q (w 0x88413f87150076 0x274c0c788b50d9a 0x184c38d88f704aa 0x21442880050086) (w 0x85c2bd80b70742 0x4c26787b70542 0x7f4313879b0cb6 0x166c0c781348077)))) (q (q (q (w 0x7f42e485cb0baa 0x15ec32d83a10c26 0x162048c79b0542 0xfc401e8091007e) (w 0x2dc42880430076 0xa8410b879b0af6 0x92a01dc7b703fa 0x1b3411f86db0546)) (q (w 0x134c491403d84aa 0x184c0fe862703a6 0xfe3cd865b0086 0xfc02cc3f111f9) (w 0x954109829f11ee 0xe8400287b703fa 0x196c0cb82a10af6 0x84a01fc03b0f36))) (q (q (w 0x189c0cb87b700b2 0x15ec32d83a10106 0x7f401d879b0542 0x14447b4059853e) (w 0x143db81fd04ae 0x15ec1d0803b032e 0x1aec3cd865b0542 0x196c00984cf025a)) (q (w 0x230447e40058f36 0x794163892301de 0xfc04186270d9a 0x1430981fd01d2) (w 0xe840cb8801010a 0x1e6c32d82a10af6 0xe8447d40518076 0x196c0cb82a10af6))))) (q (q (q (q (w 0x4d2041c03b0f36 0x6041800101de 0xb1c0f982910079 0xa7c01f827d0d9a) (w 0x15ec0428051015e 0x1edc3cd82a103fa 0x4b400282eb0c26 0x166c2ec8000800b)) (q (w 0xec0cb861303fa 0x196c150857b0742 0x1c7c13e40018f36 0x9dc0a58001015e) (w 0x142bd861303fa 0x162000c79b0542 0x15ec3db86c7007e 0x4b43cd82a1000a))) (q (q (w 0xd8c04d40018002 0xb422787ac800b 0xf60f6802c8077 0xfe00082551075) (w 0xff2028c15b03b9 0xcd40634059866a 0x67c08f40838c3a 0x246004819c810b)) (q (w 0x24435480430299 0x25607482c48123 0x26e25d847b048d 0x1c72023c0471129) (w 0xe2057c7190196 0xe611c81950c12 0x1f7a063ca1f0ce9 0x4c2bb40ef8306)))) (q (q (q (w 0x4b605c88fc823f 0xd412f88df0b89 0x14c40d88682806b 0x4d628e86790cca) (w 0x56c0dc80c71411 0x147409a86ad09aa 0x14743ea40c788de 0xe542c94135893a)) (q (w 0x15e42bb80b9031a 0x3cc0a781288273 0x1a0c2ae8531043a 0x1a8433185a10cf2) (w 0x19fc02081390d3e 0x16fc2f3873f0a3a 0x10624e80c7026a 0x127402087d70cd5))) (q (q (w 0x31e28485848083 0x5aa079c2651121 0x922094c1690342 0xf2c1bc407380e6) (w 0x24041184135869e 0x1544200413984ca 0x55e00b890a829f 0x2a027c04f0e99)) (q (w 0x4bc077406580ca 0x1c74401815081df 0x12c0c9802282bf 0x1bca011c0cb0766) (w 0x1c72025c71d0132 0x5dc05340998326 0x22dc366817902a2 0x17ec3db85070c42))))))) (q (q (q (q (q (q (w 0xbac011870b0502 0x218c376829503fa 0x26438e815f015e 0xfbc00440238096) (w 0x12c0618a0e8097 0x1aec0a486f28133 0x2643768a0f05ce 0x12e41884170096)) (q (w 0x1bb413981e70ad1 0xfbc00580090152 0xfbc10f800a8133 0x24204cc099014f) (w 0x2461f7809911aa 0x88c086811d12d1 0x6d402186070dbe 0x2423d86ed10aa))) (q (q (w 0x10e1f781610016 0x283c13885d10015 0x244021841b07de 0x29c021c3ef0012) (w 0x247c45d873a8133 0x1f34139814702ba 0x2c23d84b11016 0xfbc04880430132)) (q (w 0x17b444f40438096 0x81c3e6814711c2 0x62c233409188f6 0x28c04e82ff0602) (w 0x10b204cc3530e76 0xc40d6895508b6 0x264006831f0282 0x1244249801d0be6)))) (q (q (q (w 0x12c43dc80911016 0x266009865a803b 0x1a7c00e846d1199 0x1bb442a80910132) (w 0x15cc00580090962 0x12c1f7804301d6 0x266086814c803b 0xfbc0be801d07de)) (q (w 0x10e41f801d8086 0x26400e83ef00c9 0x17fc047406587de 0x26e4009865b0d3e) (w 0x12c437687870122 0x12c1f7800b0012 0x76032801d0086 0xf6420040438e16))) (q (q (w 0xb340bf8039009a 0x12e03189aa8073 0x198c02588310065 0x6dc00987430d3e) (w 0xe621e80388067 0x162a025c0450085 0x1aec166807f03c2 0x12c25688770dbe)) (q (w 0xaac021840d057e 0x187c4e587988097 0x1bb401982050ce6 0xf94021804b021a) (w 0xe436f40338086 0xce021840d0066 0x10c01988310089 0x54a019c6f30e2a))))) (q (q (q (q (w 0x7cc2f540398306 0x12e1568788808b 0x172001c0030c21 0x5b41fe8401066e) (w 0x18e10587f480bb 0xb5c032c0210b61 0x1edc3cd862701f2 0x141c352863f0d12)) (q (w 0x1fe0fd855f0d0e 0x157c1cf83810d11 0x23e21a825103d2 0x1ca048c0130e85) (w 0xf3c07a407381be 0xc14073803c8133 0x16ba01ec795042a 0x136426d8475072a))) (q (q (w 0x188c39f858b0372 0x984102813e813b 0x29e1f186268147 0x1660b6805900b9) (w 0xbd42f081db0221 0x190419580b30b1a 0x15340ff82010fa6 0xaa430180571026)) (q (w 0x169c34487b7003e 0x176128855d0d26 0x29a054c1bd0c31 0x752053c5df0402) (w 0x217c02c40af8a36 0x10e021871c80b3 0x18a059c2050ec9 0x18a061c4830236)))) (q (q (q (w 0x46400440638906 0x1c2c00e80228013 0x9e44e0826c81bf 0x3ae06f83e5087a) (w 0x5c2021c0cb0085 0x22a438540cb8c66 0x8c00e80eb0066 0xcc01140098012)) (q (w 0x4fe0048a0e81d7 0x1de09f807701d5 0x8c03b82990065 0x22a408c403381be) (w 0x2e00580778066 0x1baa021c0770085 0x10c019800b0f46 0x240118077003a))) (q (q (w 0x3ea005c71b0013 0x9ac00d401d8982 0x24398402382ce 0x10e00484c68067) (w 0x9d203bc0090999 0x2408b40df8012 0x1ee004807a81d7 0x42207dc00902dd)) (q (w 0x2409241098012 0xc842a980708013 0x1c625a80d90f7a 0x2ec09481f710d1) (w 0x5c25d813704c6 0x3664e9800a8177 0x512018c0310245 0x12cc09a4117840a)))))) (q (q (q (q (q (w 0x28e46f80a28233 0x17f2077c20b01dd 0x12bc002412388f6 0x49630e8138800b) (w 0xea09ac25d0fc1 0x97c04b403b8816 0x3ee01980fa812f 0x172020c4ef0081)) (q (w 0xd14036405d8952 0x14602881de80db 0x4e6298839b0a69 0x156c3448791072d) (w 0x1bb400086c2827f 0x4c38e414184ae 0x52620987ac828b 0x53642987cb0855))) (q (q (w 0x592065c1b90195 0x2472011c1f30046 0x15542154151863e 0x119a0a9c0a50516) (w 0x11044d8415d879a 0x16140f6876082bf 0x147c39f41618bd6 0xdc15a80a082cb)) (q (w 0xe2c1c6838707a2 0x1eac23d803909c6 0x59e1c583d08143 0xaf407a83cf0f29) (w 0x5741e840f582c2 0x272a0b0c43f0586 0x5a604f85ab0626 0x161a0b5c92f0805)))) (q (q (q (w 0xb442f84010192 0xb3426a416d8a22 0x5c61c4842882df 0xf94214814d07f9) (w 0x10ba0a6c3e50802 0x1d743b985d71256 0x5aa0bbc3e508a2 0x11442158429121a)) (q (w 0x14cc0e5416b87ca 0x102c0bcc45107ca 0x9c02c416b82d6 0x162013c8a50476) (w 0x9c06482b900c2 0x16f42c34027921a 0x1663ae875b02da 0x103c22883e50051))) (q (q (w 0x271c069417d82d6 0xcd42c3819f0eb6 0x5241fe875d02da 0x5f40b5840f08a2) (w 0x103c228814d07ca 0x55c00440d382d6 0x215c078849b0066 0x22940d3805b0526)) (q (w 0x13402f802d066a 0x11440fc814907fa 0x55442a83e5081e 0x5f40b580d901a6) (w 0x3940eb40d38016 0x5f406983d508d6 0x34e228816b081e 0x45c486817109cd))))) (q (q (q (q (w 0x814016819f051e 0x2434030818681cb 0x39401583b10806 0x34c2288177040a) (w 0x5dc2c3402b90ca 0xae22883e50056 0xae015845100f9 0x2fc201892f085d)) (q (w 0x114422c80e10192 0x45a015c3e50056 0x2122030c587010a 0x1144014407d9236) (w 0xa61f2802b081e 0xcdc013890d00b1 0x10a013c3fd066a 0x22404383790182))) (q (q (w 0xf24214846302a2 0x5b403081a9034a 0x55402d807d00b2 0x72c3ae8587004e) (w 0x102c1fe8335066e 0x102c069814d08a2 0x233a013c02908a2 0x16c01d80270a0a)) (q (w 0xcd40e5817900be 0xa4228840b07fa 0xa613280ba804f 0x229a013c3e5004d) (w 0x100c22885830b9a 0xb02015c02708a2 0x160c45380bf0a16 0x24bc22a8451085e)))) (q (q (q (w 0xae1f280270056 0x9c015845111c9 0xe1c0b4842e804f 0xee16580928057) (w 0x1c5c38c816f0dbd 0x4c42d840438de6 0x235448c828700ba 0x1c5c38087190e16)) (q (w 0x1a9434786790de6 0x2c084855b0d0e 0xd7c0814059804e 0x57a02dc0b1080e) (w 0x27c11d405d8efa 0xe343ae802d1226 0x176220805d070e 0x18623d805f8392))) (q (q (w 0x89203ec51d0e2a 0x1b7c101824500b6 0x1f40b286ed0e02 0x1a3c31b86890f22) (w 0x1a4c2d386870a0e 0x4dc03b407d8ab6 0x1c54267890f0afa 0x16c08287f680ef)) (q (w 0x10a427588c900ce 0xd04056848702be 0x1104376816500ee 0x1c0438a847b00be) (w 0x1e4431b85a700fa 0x156c344868f0d26 0x1c64385851d0212 0x1f0202dc02700b2))))))))) (q (q (q (q (q (q (q (w 0x1c6402d87010f1e 0x814444805c80b7 0xb2c16386ed0dbe 0x1bcc02c805b059a) (w 0x16e122885880b3 0x244202cc0590015 0x1aec146801500aa 0x561ad814b0052)) (q (w 0x16b400a800913ed 0x135414385bf058e 0x19e435285d30086 0x157c34786870d22) (w 0x1c5c38588d51022 0x5600586f30e32 0x204405382ed01d9 0x2bc26a865f0916))) (q (q (w 0x14c437987170e2a 0x1edc33c86650d4a 0x156c344868f0d0e 0x614019899f0e32) (w 0x44200ac0150016 0x8640ff83c30956 0x180c02b85e30c7a 0x16c439f85bb016a)) (q (w 0x235427984f1050e 0x1a243db87910e2e 0x1a1c352868f0cf2 0xd6c38c800b0abe) (w 0x2c408870b0de6 0x560138059002a 0x91435d80290dbd 0x10e32180148053)))) (q (q (q (w 0x1761cf83a11041 0x17e2c581270151 0x4aa03bc13901a1 0x80c02d862701ee) (w 0x213c4de808b0dbe 0x1bcc02e813f02b2 0x1a243c8871507b6 0x1a1c283868f0cf2)) (q (w 0x914083405b8ab6 0x964366808b0dbe 0x1e442d3805b0202 0x1bcc2ad86890d26) (w 0xbe01785e90e2a 0x2c412180db05e5 0x1a4c3c885070b4e 0x80c2af86890d0e))) (q (q (w 0x14b404586df048a 0x16ec2ed802f0012 0x1bb438f86f302ca 0x11ec38a87190a3e) (w 0x9c38581e10e2a 0x56021801500b2 0x157c01980290011 0x1aac2d0855b04b6)) (q (w 0x54379871f0b16 0x22a00ac04300b2 0x54005402788f6 0xa61cb8342802b) (w 0x10aa017c4550029 0x21740634043814a 0x10ac01d86ec80b3 0x10b40ae838e8077))))) (q (q (q (q (w 0x343da80bf018a 0xec3b1857f0b06 0x110402c86890c26 0x1bcc01787dd002a) (w 0x3600580150422 0x83c0d5844d0851 0x114422b83e50fca 0x93c0a74015801a)) (q (w 0xbe041808b1316 0x20406e80690e91 0x32008c011026a 0x1a940ba803b856e) (w 0x36408485610d0e 0x16e46e800c80b3 0xadc0ba405980b2 0x342af86870d4a))) (q (q (w 0x12ec09d405d81b2 0x1b7c37682d1021a 0x1c2c51183db00c2 0x157c34486870a0e) (w 0x17402c80d9002a 0xe9c0af40598882 0x97c01e81130afe 0x162c163803b141e)) (q (w 0xf6220800d11aa 0x157c34386a511ba 0x144202ec059001a 0x26400b80f50252) (w 0x1684115800d0976 0x95c35581370d76 0x8dc02d803d1146 0xf602c844100ba)))) (q (q (q (w 0x22ac220803b0dd9 0x1a244cf870b07b6 0xf401980150ab6 0xda00ac00d11ba) (w 0xee4fe842b014a 0x2a001c003000d 0x1fa40064015802a 0xf61e8888e801b)) (q (w 0x514006c00d0029 0x1dfc31180cc802b 0x81416c82890f4a 0x1bb43c886691002) (w 0x19dc3448293055e 0x22bc1ed889700a6 0x1c7436686bb0042 0x340e6835b002a))) (q (q (w 0x1c2c0e688a30e2e 0x7cc25a87f2802b 0x15406e813480b3 0x1b3435d87010bba) (w 0xac415784350b26 0x1a442e988a3112e 0x1c2c45f80130ab6 0x16438e88a3008e)) (q (w 0x3417580150036 0x6e006871c802b 0x3c03a80e301ad 0xd3409e81231116) (w 0x81c4b0853d11be 0x12cc1ea82090d0a 0xcac008400f88f6 0x1c0402a87a50646)))))) (q (q (q (q (q (w 0x1e4415986cd0d76 0x1a442e986890f6e 0x228c38e88bf0ab6 0x3c3858011801a) (w 0x3e17580150442 0x2a00ac25f00e1 0x24438e400f801e 0x1e6c023c00d0de6)) (q (w 0x166408855f0d12 0xb1c17281e30dd1 0x48c30e8075045e 0x81c4b0834d027a) (w 0x16e23d84b30d0a 0x904047810f11ed 0x4436686bb0e86 0x133c2d0852900b6))) (q (q (w 0x6c16b800101be 0x1a243cd87b70442 0x1c2c02c88110abe 0x1fa007c00f0016) (w 0x36402dc6df07b6 0x3e007870b0036 0xf54114814705b5 0x2a02ec47b0966)) (q (w 0x4f4031400f801e 0x5445140618236 0x27408f406381b2 0x19a435285931002) (w 0x1a1c15782b10f36 0x842af88970d12 0x1c600d80130e2e 0x1c4031c0631021)))) (q (q (q (w 0x18743b1876480e3 0x1a14103834d027a 0xcf203ac47b0966 0xdec1a687f910d6) (w 0x12cc23d801703b2 0x3e1ea800f0832 0x168402e82a50de5 0x3c36686df115e)) (q (w 0x3e00d807100ea 0x2cc02480610ec5 0x158434480010dda 0x1c423d8221117e) (w 0x16c007801b00c6 0x3e38580630036 0x2a024c43302b9 0x13a4408400f801e))) (q (q (w 0x6240a580c280b7 0x16c408e88f51226 0xd1c090848d134e 0x10cc003830f0622) (w 0x95c3ff89f90042 0x1a3c33282b30e2a 0x156c34480010dda 0x230c10081ff024e)) (q (w 0x17600683db0e3a 0x1a24053806f090d 0x8040ff81270ab6 0x122a030c3db1186) (w 0x184142852700be 0x1a24000871500ba 0x1a1c352868f0cca 0x176006871d0ab6))))) (q (q (q (q (w 0x84001c0f90005 0xacc1ed825713f2 0x156c34487b70f36 0x13c31881c080bf) (w 0x16c01080f9004a 0x11c4239805f0d76 0x1e443cd87b700ba 0xf6c2ad82b30d12)) (q (w 0x341ad871d0e2a 0x3bc0858240804b 0x4bc11980590de6 0xc4420480671226) (w 0x7fc1008007061e 0x8409386270dbe 0x15432084330f6e 0x1e443d2825707b6))) (q (q (w 0x1c7400086ed0d76 0x11cc0014007801a 0x191c3d2800708e2 0x843c8879b0f6e) (w 0x95c02986890d0e 0xf6c38e86bb01fa 0x5a43764003801a 0x4023842d0762)) (q (w 0x7343f6833d0f36 0xdec1dd834b0d12 0x5c0ec801d0abe 0x1c54001841900b6) (w 0x126c1ea835b0e3a 0x34007802512fe 0x200407c81208007 0x1a4195858d0266)))) (q (q (q (w 0x1e6c159825713f2 0xd1434786650f6e 0xcbc34386471072 0x156c344879107b6) (w 0x760908060800f 0x98402482930079 0x1b7c3458897035e 0x3e403688f700ca)) (q (w 0xacc29488a30d9a 0x437687b70f36 0x3a400e8791065e 0xd1406a80070d76) (w 0x156c344868f0cca 0x86006871d07b6 0xa8c02281610569 0x437680e90042))) (q (q (w 0xd1406a80070d76 0x156c344868f0cca 0x86006871d07b6 0x1bcc40880f909bd) (w 0x354003801d0042 0xf6c1a284cf065e 0x1e442d087151356 0x199434487b70f36)) (q (w 0x1c74380855b0d1e 0x5a2003c00d01fe 0x1a00ec09f1116 0xe385800f0006) (w 0xac421b80570c69 0xe001800a800f 0x1b0411686a90b15 0x24e409282c70282))))))) (q (q (q (q (q (q (w 0x4dc013847f08fa 0x95c44e808b04c6 0x3e00680d91146 0x1e4401488b300c9) (w 0x157c34786790d12 0x1bb444e86cd0012 0x1e6c00082d70dfe 0x1c741ad855f0d12)) (q (w 0x16c2004c00d0e32 0x1a9437f8143127a 0x1c7434486870f36 0x288c003855f001a) (w 0x1c7438c80090dbe 0x1e0068003001e 0x13b441580a30021 0x2824298889d0e2e))) (q (q (w 0x59449e815b0dbe 0x1a3c33c82eb00ca 0x437686870d4a 0x1e6c37f81430b26) (w 0xacc38c87c10d12 0x1c7400181090e02 0x228a004c007001a 0x1bb400480d9113a)) (q (w 0x1c643e086890002 0xc003871d0e02 0x32401a4007801a 0xf3c01b8097005a) (w 0xd0419483730792 0x1341ed80fb0fa6 0x33c00b80f300ce 0x1aec20c80e900e6)))) (q (q (q (w 0xcc06c88a304ae 0x1da004c003000e 0x7842c9873f02b6 0x1a9416b86ff0286) (w 0x1c6438a879b0cf2 0x1a2434786870e3a 0xcc1ad80090aba 0x260068003000e)) (q (w 0x162c0de8345091d 0x1a9437f81430b62 0x1a3c343879b0cca 0x1f040f082b30d12) (w 0x1c7438087190e2a 0xc00380330012 0x50c1ee4007801a 0x16843cd81950dfe))) (q (q (w 0x1bcc38c871d0d12 0x1c408855f001a 0xe005870b0006 0x6408c88a110d9) (w 0x12cc205809513be 0x2dc05c8218800f 0x4625a80aa8013 0x5e27680a10025)) (q (w 0x264c1ce80050335 0x15e415782b1025a 0x1bb43cd80170d16 0x22fc411803f0d12) (w 0xfbc21e80070e02 0x1c6400686cd0e3a 0x58c01140058006 0xc2408e81eb01ce))))) (q (q (q (q (w 0xb1c1c8822702a6 0x1aec05e812d00d6 0x1e6c28385eb0aee 0x1a1c14982af0dda) (w 0x157c44b86770d12 0x1b7c0f984b507de 0x1c7400880151446 0x34001843d039a)) (q (w 0x244a002c0050e32 0x284a003c5ab0072 0x5602180119056 0x4c00080070dd9) (w 0x157c44b868909da 0x1c744e18003087a 0x16a2002c005001a 0x47c158899311aa))) (q (q (w 0xc1f789bb1332 0x1a243cd86ff0a52 0x1e00680eb0aba 0x14541c583d113cd) (w 0x1bcc0968391022a 0x13b43a1868b0af2 0x1bb4021875b0022 0x1e6c37f8529021a)) (q (w 0x11ec075855d0d12 0x10f40038933001a 0xc1f2800507de 0x17e402840078036) (w 0x4b44cc40178a3e 0x1a241cc879b0dfe 0x26ec2ae868b0b52 0x5d200cc00d0a52)))) (q (q (q (w 0x32a010c71f005e 0x135c26d84770dfe 0x157c344879b0cd2 0x8413b842906fa) (w 0x26ec21e83e509aa 0x6403d840b0e2e 0x6c003852911aa 0x3400183ef000a)) (q (w 0x5c29b40198f1a 0x15e415889930b52 0x44276868b0e86 0x1a9437f86ed0086) (w 0x1a1c3cd80010cf2 0xfbc2ae86890d1e 0x52c00d83e5000a 0x64001843d000e))) (q (q (w 0x1c7c01787448023 0x13b4295858b002a 0x1ec205843d07ca 0x5e33b801a802b) (w 0x10f41f280430135 0x1aa400a40218006 0x843768001002e 0xc00c801100f6)) (q (w 0x16003801b000a 0xaa003c75b00f1 0x10ba008c4450a02 0x1d6c016838d0892) (w 0xad419c828b02f6 0x10ba008c011003a 0xf9400e801102ce 0x4447289aa8023)))))) (q (q (q (q (w 0x1a3c00086650dda 0x10f438e855d0d12 0x7340464011801a 0x1c54001801112fe) (w 0x7c21c4011800a 0x1cfc314864d09fa 0xe8434386a5050a 0x157c3cd87fd0e86)) (q (w 0x1438a800307de 0x44379871d0a52 0x10a200ac00d099e 0x1e5a00bc3e5087a) (w 0xdf400b4015802a 0x11c350866d09ae 0x269c4cf87170026 0x1c740018011002a))) (q (q (w 0x1a008c00d000a 0xec1c683870302 0x1bb41f2843d002e 0x1ecc16386890002) (w 0x1c7439a80410e2e 0x1e00687150e32 0x26f408584830061 0xe3402580091396)) (q (w 0x5c47e803b0856 0x1d0c21984f907ca 0x1c5c00386f313d2 0x1edc00183ef0082) (w 0x1e6c37f86930b4e 0x1cd434480010dda 0x1438a80110e32 0x2c002c00d0e3a)))) (q (q (q (w 0x11ac0b98542800f 0x237c1e68003081e 0x364151804501d2 0x204435d81f3000e) (w 0x2c00382571146 0x1a2400086ec800f 0x1c38c40018ab6 0x2424e80008013)) (q (w 0x10f4328803a801b 0x104001871707ca 0x344518009046e 0x6c38a800501b2) (w 0x1c08480008007 0xc00788a3113a 0x6c00280d9000e 0x204400240018016))) (w 0xb0002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h47 h50 h58 h59 h61 h64 h90 h107 h114 h119 h122 h123 h125 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R (R (R (R (R Z3258 u111 111) u119 119) u123 123) u125 125) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u26 := (R (R (R Z4056 u50 50) u90 90) u114 114)
  have u43 := (R (R (R Z4125 u50 50) u107 107) u114 114)
  have u63 := (R (R (R Z4152 u50 50) u114 114) u127 127)
  have u48 := (R u63 (R u47 (R u43 Z2388 43) 47) 63)
  have u45 := (R u63 (R u47 (R u43 Z2394 43) 47) 63)
  have u39 := (R u63 (R u47 (R u43 Z2399 43) 47) 63)
  have u15 := (R u63 (R u47 (R u43 Z2401 43) 47) 63)
  have u109 := (R (R (R Z4133 u45 45) u50 50) u114 114)
  have u112 := (R (R (R Z4140 u48 48) u50 50) u114 114)
  have good : Claims4 f s2304538 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 (R u26 Z1226 26) 57),(R Z2166 u122 122),Z3568⟩,⟨(R Z551 u44 44),(R Z1454 u61 61),(R u121 Z2531 121),Z3837⟩,⟨(R u65 Z832 65),Z1630,Z2782,(R (R Z4106 u50 50) u114 114)⟩,⟨Z1045,(R (R (R Z1876 u5 5) u39 39) u45 45),(R (R (R Z3206 u122 122) u125 125) u128 128),Z1045⟩⟩,⟨⟨(R u6 Z262 6),Z1339,(R u109 Z2307 109),Z3615⟩,⟨Z618,(R u26 Z1488 26),Z2654,Z3877⟩,⟨Z905,(R u65 Z1682 65),(R u63 Z2817 63),Z4154⟩,⟨(R u70 Z1095 70),(R u6 Z1925 6),Z3333,(R u70 Z1095 70)⟩⟩,⟨⟨Z391,Z1380,(R u112 (R u109 Z2358 109) 112),Z3708⟩,⟨(R u70 Z668 70),(R Z1528 u90 90),Z2692,Z4028⟩,⟨(R Z945 u67 67),Z1746,(R Z2908 u119 119),(R Z945 u67 67)⟩,⟨(R u7 Z1130 7),Z2023,Z3386,(R u7 Z1130 7)⟩⟩,⟨⟨(R (R Z468 u66 66) u90 90),Z1407,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3786⟩,⟨(R u112 Z772 112),Z1566,Z2745,Z4071⟩,⟨Z994,(R Z1824 u44 44),(R (R (R Z3076 u44 44) u58 58) u59 59),Z994⟩,⟨Z1190,(R u57 (R u43 Z2078 43) 57),Z3488,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1258 121),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3575⟩,⟨Z565,(R Z1476 u125 125),(R Z2615 u59 59),Z3859⟩,⟨Z840,(R Z1637 u128 128),Z2793,Z4111⟩,⟨Z1057,(R u109 Z1889 109),(R u63 (R u47 Z3231 47) 63),Z1057⟩⟩,⟨⟨(R u70 Z278 70),Z1353,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3629⟩,⟨(R Z627 u69 69),(R u26 Z1493 26),Z2664,Z3882⟩,⟨(R Z919 u3 3),Z1693,Z2859,Z4162⟩,⟨(R u70 Z1102 70),(R u70 Z1944 70),Z3341,(R u70 Z1102 70)⟩⟩,⟨⟨(R u65 Z411 65),Z1384,(R u109 Z2362 109),Z3718⟩,⟨(R u70 Z676 70),Z1535,(R Z2696 u114 114),Z4036⟩,⟨(R Z950 u67 67),(R (R Z1769 u3 3) u39 39),(R u57 Z2926 57),(R Z950 u67 67)⟩,⟨(R u71 Z1150 71),(R u112 Z2042 112),Z3412,(R u71 Z1150 71)⟩⟩,⟨⟨(R u43 Z478 43),Z1411,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3803⟩,⟨(R u112 Z784 112),(R Z1585 u127 127),(R Z2751 u125 125),Z4077⟩,⟨Z1001,Z1837,(R (R (R Z3100 u122 122) u123 123) u128 128),Z1001⟩,⟨Z1196,(R u121 Z2100 121),Z3505,Z1196⟩⟩⟩,⟨⟨⟨Z161,(R (R u26 Z1291 26) u58 58),Z2263,Z3589⟩,⟨Z579,(R Z1480 u125 125),(R (R Z2641 u119 119) u123 123),Z3863⟩,⟨(R (R Z868 u2 2) u50 50),(R u1 Z1644 1),(R Z2802 u114 114),Z4120⟩,⟨(R u6 Z1069 6),Z1905,Z3319,(R u6 Z1069 6)⟩⟩,⟨⟨(R u71 Z311 71),(R Z1372 u123 123),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3641⟩,⟨(R u6 Z644 6),(R u26 Z1500 26),Z2678,Z4015⟩,⟨Z928,(R (R Z1716 u2 2) u50 50),(R Z2881 u64 64),Z928⟩,⟨(R u7 Z1116 7),(R u70 Z1950 70),Z3373,(R u7 Z1116 7)⟩⟩,⟨⟨(R u26 Z433 26),(R u26 Z1388 26),(R u112 Z2367 112),Z3743⟩,⟨(R u71 Z723 71),(R u63 Z1547 63),Z2704,Z4043⟩,⟨Z963,Z1784,(R u121 Z2942 121),Z963⟩,⟨Z1168,Z2049,Z3434,Z1168⟩⟩,⟨⟨Z503,Z1421,(R u57 Z2502 57),Z3816⟩,⟨(R u1 Z802 1),(R Z1610 u64 64),Z2756,Z4091⟩,⟨(R Z1025 u5 5),Z1846,(R (R Z3104 u122 122) u128 128),(R Z1025 u5 5)⟩,⟨Z1204,Z2124,Z3517,Z1204⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R u26 Z1295 26) u58 58),(R u112 Z2267 112),Z3610⟩,⟨Z607,Z1484,(R (R Z2646 u119 119) u123 123),Z3873⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R u65 Z1670 65),(R u63 Z2808 63),(R (R Z4149 u50 50) u114 114)⟩,⟨(R u70 Z1086 70),(R u6 Z1920 6),Z3325,(R u70 Z1086 70)⟩⟩,⟨⟨(R u1 Z370 1),(R u26 Z1376 26),(R (R Z2351 u45 45) u48 48),Z3661⟩,⟨(R u6 Z653 6),Z1516,Z2682,Z4021⟩,⟨Z935,(R (R Z1742 u66 66) u114 114),Z2897,Z935⟩,⟨(R u7 Z1124 7),(R u71 Z1991 71),Z3380,(R u7 Z1124 7)⟩⟩,⟨⟨(R Z443 u2 2),Z1393,Z2374,Z3763⟩,⟨Z739,Z1561,(R Z2722 u61 61),Z4063⟩,⟨Z976,(R (R Z1798 u67 67) u107 107),Z3052,Z976⟩,⟨Z1178,Z2064,Z3446,Z1178⟩⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z1430,(R Z2511 u50 50),Z3829⟩,⟨(R u1 Z811 1),Z1618,Z2767,Z4098⟩,⟨Z1037,Z1850,(R (R (R Z3180 u58 58) u61 61) u64 64),Z1037⟩,⟨Z1216,(R (R Z2141 u44 44) u58 58),Z3545,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z1229 57),(R Z2168 u122 122),Z3569⟩,⟨(R Z552 u44 44),Z1460,(R u121 Z2532 121),Z3839⟩,⟨(R u65 Z834 65),Z1634,Z2783,Z4107⟩,⟨Z1048,(R u109 Z1880 109),(R (R (R Z3207 u122 122) u125 125) u128 128),Z1048⟩⟩,⟨⟨(R u6 Z263 6),(R Z1344 u59 59),(R u109 Z2309 109),Z3616⟩,⟨(R u109 Z619 109),Z1490,Z2655,Z3879⟩,⟨Z907,(R u65 Z1684 65),Z2819,Z4156⟩,⟨(R u70 Z1097 70),(R u70 Z1938 70),Z3335,(R u70 Z1097 70)⟩⟩,⟨⟨(R u65 Z396 65),Z1381,(R u112 (R u109 Z2359 109) 112),Z3710⟩,⟨(R u70 Z670 70),(R Z1532 u90 90),Z2693,Z4030⟩,⟨(R Z947 u67 67),(R u43 Z1748 43),(R (R Z2909 u119 119) u128 128),(R Z947 u67 67)⟩,⟨(R u71 Z1142 71),(R (R (R Z2033 u8 8) u39 39) u48 48),Z3388,(R u71 Z1142 71)⟩⟩,⟨⟨(R (R Z472 u66 66) u90 90),Z1408,(R u112 (R Z2483 u111 111) 112),Z3787⟩,⟨(R u112 Z775 112),Z1571,(R (R Z2747 u119 119) u125 125),Z4072⟩,⟨Z998,(R Z1825 u44 44),(R (R (R Z3078 u44 44) u58 58) u64 64),Z998⟩,⟨Z1191,(R u57 (R u43 Z2080 43) 57),Z3489,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1260 121),(R u112 Z2260 112),Z3577⟩,⟨Z570,(R Z1477 u125 125),(R Z2616 u59 59),Z3860⟩,⟨Z845,(R Z1638 u128 128),Z2794,(R (R Z4116 u50 50) u114 114)⟩,⟨(R u6 Z1063 6),(R u109 Z1892 109),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u6 Z1063 6)⟩⟩,⟨⟨(R u70 Z279 70),Z1354,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3632⟩,⟨Z633,(R u26 Z1494 26),Z2665,Z3883⟩,⟨(R Z921 u3 3),Z1695,Z2860,Z4163⟩,⟨(R u70 Z1103 70),(R u70 Z1946 70),Z3351,(R u70 Z1103 70)⟩⟩,⟨⟨Z417,Z1385,(R u109 Z2363 109),Z3719⟩,⟨(R u70 Z679 70),(R u63 Z1538 63),(R Z2697 u114 114),Z4037⟩,⟨Z951,Z1773,(R u57 Z2927 57),Z951⟩,⟨(R u71 Z1153 71),Z2043,Z3417,(R u71 Z1153 71)⟩⟩,⟨⟨(R u43 Z484 43),Z1418,(R (R u112 Z2487 112) u128 128),Z3805⟩,⟨(R Z786 u72 72),Z1587,(R (R Z2752 u119 119) u125 125),Z4079⟩,⟨Z1002,Z1839,(R (R (R Z3101 u122 122) u123 123) u128 128),Z1002⟩,⟨Z1198,(R u121 (R u109 Z2107 109) 121),Z3509,Z1198⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R u26 Z1292 26) u58 58),Z2264,Z3591⟩,⟨Z580,Z1481,(R (R Z2642 u119 119) u123 123),Z3864⟩,⟨Z872,(R u1 Z1647 1),(R Z2804 u114 114),Z4121⟩,⟨(R u6 Z1071 6),(R u6 Z1912 6),Z3320,(R u6 Z1071 6)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1373 u123 123),Z2329,Z3645⟩,⟨(R u6 Z648 6),Z1509,Z2679,Z4017⟩,⟨Z929,(R (R Z1718 u2 2) u50 50),(R Z2883 u64 64),Z929⟩,⟨(R u7 Z1118 7),(R u70 Z1951 70),Z3375,(R u7 Z1118 7)⟩⟩,⟨⟨Z434,(R u26 Z1389 26),(R u112 Z2368 112),Z3746⟩,⟨(R u71 Z726 71),(R u63 Z1549 63),Z2707,Z4044⟩,⟨Z969,(R (R Z1794 u67 67) u107 107),(R u121 Z2943 121),Z969⟩,⟨Z1170,(R u112 Z2051 112),Z3437,Z1170⟩⟩,⟨⟨Z506,(R Z1422 u90 90),(R u57 Z2503 57),Z3823⟩,⟨(R u1 Z804 1),(R Z1612 u64 64),Z2757,(R (R Z4095 u50 50) u114 114)⟩,⟨(R Z1027 u5 5),Z1847,Z3158,(R Z1027 u5 5)⟩,⟨Z1207,Z2135,Z3519,Z1207⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1322,(R u112 Z2268 112),Z3611⟩,⟨(R u109 Z610 109),Z1485,Z2647,Z3874⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R u65 Z1673 65),Z2810,(R (R Z4150 u50 50) u114 114)⟩,⟨(R u70 Z1089 70),(R u6 Z1921 6),Z3327,(R u70 Z1089 70)⟩⟩,⟨⟨(R u1 Z373 1),(R u26 Z1377 26),(R (R Z2353 u45 45) u48 48),Z3670⟩,⟨(R u70 Z661 70),Z1517,Z2683,(R (R Z4025 u50 50) u114 114)⟩,⟨Z937,(R (R Z1743 u66 66) u114 114),Z2904,Z937⟩,⟨(R u7 Z1126 7),(R u71 Z1997 71),Z3382,(R u7 Z1126 7)⟩⟩,⟨⟨Z451,Z1394,(R u112 Z2472 112),Z3765⟩,⟨(R (R (R Z761 u8 8) u15 15) u48 48),Z1562,(R Z2724 u61 61),Z4064⟩,⟨Z977,Z1799,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z977⟩,⟨Z1181,(R u57 (R u43 Z2067 43) 57),Z3469,Z1181⟩⟩,⟨⟨(R (R Z525 u67 67) u107 107),(R Z1450 u61 61),(R u121 Z2525 121),Z3830⟩,⟨(R u65 Z821 65),Z1619,Z2768,Z4099⟩,⟨Z1039,Z1851,(R (R (R Z3181 u58 58) u61 61) u64 64),Z1039⟩,⟨(R u57 (R u26 Z1220 26) 57),(R Z2142 u58 58),Z3563,(R u57 (R u26 Z1220 26) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z1255 121),(R u47 (R u43 Z2181 43) 47),Z3572⟩,⟨(R Z553 u44 44),Z1462,(R Z2537 u114 114),Z3854⟩,⟨(R u65 Z835 65),(R Z1635 u128 128),Z2787,Z4109⟩,⟨(R Z1051 u69 69),(R u109 Z1883 109),(R (R Z3208 u125 125) u128 128),(R Z1051 u69 69)⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z1345 u59 59),(R u109 Z2311 109),Z3619⟩,⟨(R u109 Z622 109),Z1491,Z2656,Z3880⟩,⟨Z913,(R u65 Z1685 65),(R u63 Z2821 63),Z4158⟩,⟨(R u70 Z1099 70),(R u70 Z1940 70),Z3337,(R u70 Z1099 70)⟩⟩,⟨⟨(R u65 Z399 65),Z1382,(R u109 Z2360 109),Z3713⟩,⟨(R u70 Z673 70),(R Z1533 u90 90),(R Z2694 u114 114),Z4033⟩,⟨(R Z948 u67 67),(R u43 Z1754 43),(R (R Z2910 u119 119) u128 128),(R Z948 u67 67)⟩,⟨(R u71 Z1144 71),(R (R (R Z2035 u8 8) u39 39) u48 48),Z3390,(R u71 Z1144 71)⟩⟩,⟨⟨(R (R Z473 u66 66) u90 90),Z1409,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3789⟩,⟨(R u112 Z778 112),Z1572,(R (R Z2748 u119 119) u125 125),Z4073⟩,⟨Z999,Z1828,Z3098,Z999⟩,⟨Z1193,(R u121 (R u109 Z2096 109) 121),Z3491,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z1261 121),(R u112 Z2261 112),Z3578⟩,⟨Z575,(R Z1478 u125 125),(R Z2618 u59 59),Z3861⟩,⟨(R u26 Z847 26),(R Z1639 u128 128),(R Z2800 u114 114),Z4117⟩,⟨(R u6 Z1065 6),(R u109 Z1895 109),Z3317,(R u6 Z1065 6)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1370 u123 123),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3635⟩,⟨(R u6 Z638 6),Z1497,Z2666,Z3884⟩,⟨Z925,Z1698,Z2866,Z4165⟩,⟨Z1105,(R u70 Z1947 70),Z3353,Z1105⟩⟩,⟨⟨Z421,(R u26 Z1386 26),(R u109 Z2365 109),Z3722⟩,⟨(R u71 Z714 71),(R u63 Z1541 63),(R Z2699 u114 114),(R (R Z4041 u50 50) u114 114)⟩,⟨Z952,Z1775,(R u57 Z2928 57),Z952⟩,⟨(R Z1158 u119 119),(R u112 Z2045 112),Z3427,(R Z1158 u119 119)⟩⟩,⟨⟨(R u43 Z490 43),Z1419,Z2488,Z3806⟩,⟨(R u1 Z795 1),Z1589,Z2753,(R (R Z4083 u50 50) u114 114)⟩,⟨Z1003,Z1841,(R (R Z3102 u122 122) u123 123),Z1003⟩,⟨Z1200,(R u121 (R u109 Z2109 109) 121),Z3510,Z1200⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R u26 Z1293 26) u58 58),Z2265,Z3593⟩,⟨(R (R (R Z602 u5 5) u15 15) u45 45),(R u26 Z1482 26),(R Z2644 u123 123),Z3866⟩,⟨(R (R Z892 u66 66) u90 90),(R u1 Z1650 1),(R Z2805 u114 114),(R (R Z4147 u50 50) u114 114)⟩,⟨(R u6 Z1073 6),(R u6 Z1914 6),Z3321,(R u6 Z1073 6)⟩⟩,⟨⟨(R u71 Z313 71),(R Z1374 u123 123),Z2346,Z3654⟩,⟨(R u6 Z650 6),Z1510,Z2680,Z4019⟩,⟨Z931,Z1721,(R Z2884 u64 64),Z931⟩,⟨(R u7 Z1120 7),Z1952,Z3376,(R u7 Z1120 7)⟩⟩,⟨⟨(R u26 Z437 26),(R u26 Z1390 26),(R u112 Z2371 112),Z3749⟩,⟨(R u71 Z729 71),(R u63 Z1552 63),Z2713,Z4045⟩,⟨Z973,(R (R Z1796 u67 67) u107 107),(R u121 Z2944 121),Z973⟩,⟨Z1172,(R u112 Z2054 112),Z3441,Z1172⟩⟩,⟨⟨Z512,(R Z1427 u90 90),(R u57 Z2505 57),Z3827⟩,⟨(R u1 Z806 1),(R Z1613 u64 64),Z2761,Z4096⟩,⟨Z1032,Z1848,Z3178,Z1032⟩,⟨(R Z1210 u72 72),(R (R Z2138 u44 44) u58 58),Z3521,(R Z1210 u72 72)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1327,Z2269,Z3613⟩,⟨(R u109 Z613 109),(R u26 Z1486 26),Z2652,Z3875⟩,⟨Z898,(R u65 Z1676 65),(R u63 Z2811 63),(R (R Z4151 u50 50) u114 114)⟩,⟨(R u70 Z1091 70),(R u6 Z1923 6),Z3328,(R u70 Z1091 70)⟩⟩,⟨⟨(R u1 Z377 1),(R u26 Z1378 26),(R u112 (R u109 Z2356 109) 112),Z3689⟩,⟨(R u70 Z664 70),Z1522,Z2690,Z4026⟩,⟨Z939,(R (R Z1744 u66 66) u114 114),(R (R Z2906 u119 119) u128 128),Z939⟩,⟨(R u7 Z1127 7),(R (R Z2005 u111 111) u119 119),Z3384,(R u7 Z1127 7)⟩⟩,⟨⟨Z454,Z1395,(R u112 Z2474 112),Z3767⟩,⟨(R (R (R Z763 u8 8) u15 15) u48 48),Z1563,(R Z2726 u61 61),Z4066⟩,⟨Z982,Z1803,(R (R (R Z3074 u58 58) u59 59) u64 64),Z982⟩,⟨(R Z1184 u8 8),(R u57 Z2072 57),Z3470,(R Z1184 u8 8)⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),(R Z1451 u61 61),(R u121 Z2528 121),Z3833⟩,⟨(R u65 Z824 65),Z1621,(R Z2776 u50 50),Z4100⟩,⟨Z1041,Z1852,(R (R Z3184 u58 58) u64 64),Z1041⟩,⟨(R u57 (R u26 Z1223 26) 57),(R Z2164 u122 122),Z3564,(R u57 (R u26 Z1223 26) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u121 Z1257 121),(R u47 (R u43 Z2188 43) 47),Z3574⟩,⟨Z564,Z1471,Z2607,Z3858⟩,⟨(R u65 Z837 65),(R Z1636 u128 128),Z2788,Z4110⟩,⟨(R Z1053 u69 69),(R u109 Z1886 109),(R (R Z3209 u122 122) u125 125),(R Z1053 u69 69)⟩⟩,⟨⟨(R u70 Z277 70),(R Z1346 u59 59),(R u109 Z2320 109),Z3620⟩,⟨(R u109 Z625 109),(R u26 Z1492 26),Z2657,Z3881⟩,⟨Z916,Z1687,(R u63 Z2824 63),Z4160⟩,⟨(R u70 Z1100 70),(R u70 Z1941 70),Z3339,(R u70 Z1100 70)⟩⟩,⟨⟨(R u65 Z405 65),Z1383,(R u109 Z2361 109),Z3716⟩,⟨(R u70 Z674 70),Z1534,(R Z2695 u114 114),Z4035⟩,⟨(R Z949 u67 67),(R u43 Z1760 43),(R Z2911 u128 128),(R Z949 u67 67)⟩,⟨(R u71 Z1148 71),(R u112 Z2039 112),Z3410,(R u71 Z1148 71)⟩⟩,⟨⟨Z474,Z1410,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3792⟩,⟨(R u112 Z781 112),(R Z1584 u127 127),(R (R Z2750 u119 119) u125 125),Z4075⟩,⟨Z1000,Z1832,(R (R (R Z3099 u122 122) u123 123) u128 128),Z1000⟩,⟨Z1194,(R u121 Z2098 121),Z3501,Z1194⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u26 Z1286 26),(R u112 Z2262 112),Z3579⟩,⟨Z578,(R Z1479 u125 125),(R Z2619 u59 59),Z3862⟩,⟨(R u26 Z856 26),Z1640,(R Z2801 u114 114),Z4119⟩,⟨(R u6 Z1067 6),(R Z1901 u69 69),Z3318,(R u6 Z1067 6)⟩⟩,⟨⟨(R (R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15) u39 39),(R Z1371 u123 123),(R (R u109 Z2327 109) u125 125),Z3637⟩,⟨(R u6 Z642 6),(R u26 Z1499 26),Z2667,Z3886⟩,⟨Z926,Z1704,(R Z2880 u64 64),Z926⟩,⟨Z1110,(R u70 Z1949 70),Z3372,Z1110⟩⟩,⟨⟨(R u26 Z431 26),(R u26 Z1387 26),(R u112 Z2366 112),Z3724⟩,⟨(R u71 Z720 71),(R u63 Z1543 63),Z2700,Z4042⟩,⟨Z956,Z1778,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z956⟩,⟨Z1163,(R u112 Z2048 112),Z3433,Z1163⟩⟩,⟨⟨(R (R Z495 u3 3) u15 15),Z1420,(R u57 Z2499 57),Z3811⟩,⟨(R u1 Z798 1),(R Z1609 u64 64),Z2755,Z4090⟩,⟨Z1004,Z1842,(R (R Z3103 u123 123) u128 128),Z1004⟩,⟨Z1202,Z2117,Z3512,Z1202⟩⟩⟩,⟨⟨⟨Z187,(R (R u26 Z1294 26) u58 58),(R u112 Z2266 112),Z3596⟩,⟨(R (R (R Z604 u5 5) u15 15) u45 45),Z1483,(R (R Z2645 u119 119) u123 123),Z3868⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),Z1661,Z2807,(R (R Z4148 u50 50) u114 114)⟩,⟨(R u6 Z1076 6),(R u6 Z1918 6),Z3323,(R u6 Z1076 6)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1375,Z2348,Z3656⟩,⟨(R u6 Z651 6),Z1511,Z2681,Z4020⟩,⟨Z933,Z1730,(R Z2885 u64 64),Z933⟩,⟨(R u7 Z1122 7),(R u71 Z1988 71),Z3378,(R u7 Z1122 7)⟩⟩,⟨⟨(R u26 Z440 26),(R u26 Z1391 26),Z2372,Z3756⟩,⟨(R Z735 u111 111),(R Z1555 u15 15),(R Z2721 u61 61),Z4046⟩,⟨Z975,(R (R Z1797 u67 67) u107 107),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z975⟩,⟨Z1176,(R Z2060 u72 72),Z3443,Z1176⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z1428,(R u57 Z2506 57),Z3828⟩,⟨(R u1 Z808 1),Z1614,Z2762,Z4097⟩,⟨Z1035,Z1849,(R (R (R Z3179 u58 58) u61 61) u64 64),Z1035⟩,⟨(R Z1213 u72 72),(R (R Z2140 u44 44) u58 58),Z3524,(R Z1213 u72 72)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),Z1330,(R Z2273 u107 107),Z3614⟩,⟨(R u109 Z616 109),(R u26 Z1487 26),Z2653,Z3876⟩,⟨Z902,(R u65 Z1679 65),(R u63 Z2815 63),Z4153⟩,⟨(R u70 Z1093 70),(R u6 Z1924 6),Z3331,(R u70 Z1093 70)⟩⟩,⟨⟨(R u1 Z386 1),(R u26 Z1379 26),(R u112 (R u109 Z2357 109) 112),Z3696⟩,⟨(R u70 Z667 70),Z1523,Z2691,Z4027⟩,⟨Z942,(R (R Z1745 u66 66) u114 114),(R (R Z2907 u119 119) u128 128),Z942⟩,⟨(R u7 Z1129 7),Z2011,Z3385,(R u7 Z1129 7)⟩⟩,⟨⟨Z460,Z1406,(R u112 Z2479 112),Z3784⟩,⟨Z771,Z1565,Z2736,(R (R Z4070 u50 50) u114 114)⟩,⟨Z988,(R Z1820 u44 44),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z988⟩,⟨(R Z1189 u8 8),(R u57 Z2074 57),Z3472,(R Z1189 u8 8)⟩⟩,⟨⟨Z528,(R Z1453 u61 61),(R u121 Z2529 121),Z3835⟩,⟨(R u65 Z830 65),Z1624,Z2781,Z4102⟩,⟨Z1043,(R (R (R Z1874 u5 5) u39 39) u45 45),(R (R (R Z3205 u122 122) u125 125) u128 128),Z1043⟩,⟨(R u57 (R u26 Z1225 26) 57),Z2165,Z3566,(R u57 (R u26 Z1225 26) 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
