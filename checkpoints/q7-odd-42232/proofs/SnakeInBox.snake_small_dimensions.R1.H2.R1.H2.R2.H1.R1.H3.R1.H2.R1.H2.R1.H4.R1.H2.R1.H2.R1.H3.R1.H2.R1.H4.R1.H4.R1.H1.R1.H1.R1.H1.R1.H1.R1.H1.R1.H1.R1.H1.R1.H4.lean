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
private def s2304538 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3162439) (lf 548883) (lf 548883)) (lf 129205167055019) (lf 13356277955) (lf 6913024067)) (node (node (lf 1677910035) (lf 3424627) (lf 1677910035) (lf 1677910035)) (lf 450611) (lf 58829979607107) (lf 1941613)) (node (node (lf 1286299) (lf 126456051843126) (lf 1286299) (lf 1286299)) (lf 136902151184567) (lf 1728595) (lf 1728691)) (node (node (lf 8338730055520019054755) (lf 2080894) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356244527) (lf 16980386011) (lf 3162391))) (node (node (node (lf 630813) (lf 3211601) (lf 630813) (lf 630813)) (lf 15906218155) (lf 117111478853827) (lf 1612345848116068390)) (node (node (lf 18143619768341) (lf 3416479) (lf 18143619768341) (lf 18143619768341)) (lf 3825623061) (lf 7315529805) (lf 139104396091565)) (node (node (lf 10805829787) (lf 139650460008506) (lf 10805829787) (lf 10805829787)) (lf 94902964506261946789871642) (lf 186922681647172) (lf 25502392428)) (node (lf 56628003266595) (lf 96114251527134608856825886) (lf 1135030266031145116) (lf 3178789))) (node (node (node (lf 1812111379) (lf 3490139) (lf 1812111379) (lf 1812111379)) (lf 11879702695) (lf 6912860231) (lf 62129453998121)) (node (node (lf 7969714099905612644488) (lf 109961363914776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015777091751) (lf 6375989319) (lf 15772475599)) (node (node (lf 53330676293657) (lf 126457259802696) (lf 53330676293657) (lf 53330676293657)) (lf 846779546229620890) (lf 188022797156374) (lf 3162371)) (node (lf 819750800968704162) (lf 140200551833759) (lf 69825364451407) (lf 3522863))) (node (node (node (lf 1677893651) (lf 3539303) (lf 1677893651) (lf 1677893651)) (lf 11215908654132681343016) (lf 12101532530700077006856) (lf 1117020816129196200)) (node (node (lf 102815008776339) (lf 119858042454056) (lf 102815008776339) (lf 102815008776339)) (lf 66524816023607) (lf 62128917192781) (lf 1657386792259289136)) (node (node (lf 2885984291) (lf 126458467762266) (lf 2885984291) (lf 2885984291)) (lf 8389107757) (lf 1558297154224275530) (lf 3227913)) (node (lf 8560118009301034123400) (lf 106115691389089) (lf 1843297) (lf 3440955)))) (node (node (node (node (lf 1597587) (lf 3375433) (lf 1597587) (lf 1597587)) (lf 1053944579064430763) (lf 13624729795) (lf 13060772241828601151522)) (node (node (lf 30238650327059) (lf 3252619) (lf 30238650327059) (lf 30238650327059)) (lf 3959873587) (lf 129206375243971) (lf 68726792478797)) (node (node (lf 12684861589) (lf 138550679928886) (lf 12684861589) (lf 12684861589)) (lf 106115288604825) (lf 5704933395) (lf 206716307046456)) (node (node (lf 1315075283132653602) (lf 139653412798566) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 35738356211743) (lf 14698586269) (lf 3375385))) (node (node (node (lf 1679517) (lf 3424597) (lf 1679517) (lf 1679517)) (lf 12684992677) (lf 112163609419970) (lf 15504007367)) (node (node (lf 10330428900450345598984) (lf 3539325) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1387139474911428628) (lf 13758980293) (lf 1135037413930401964)) (node (node (lf 10671579287) (lf 123158187999296) (lf 10671579287) (lf 10671579287)) (lf 11584834533905444192282) (lf 14564368581) (lf 208915598770236)) (node (lf 10847144907794660253730) (lf 140200686117051) (lf 6510338139) (lf 3227943))) (node (node (node (lf 3422740499) (lf 3408225) (lf 3422740499) (lf 3422740499)) (lf 12819226795) (lf 127007486189767) (lf 132506789404873)) (node (node (lf 7969822190145161560200) (lf 1245208) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855785096552530086) (lf 14966989007) (lf 17114652879)) (node (node (lf 106113677910169) (lf 139651399532616) (lf 106113677910169) (lf 106113677910169)) (lf 35738222026797) (lf 123709622493337) (lf 3227907)) (node (lf 1384489) (lf 9371806279240076607646) (lf 105785658228184424664121374) (lf 3391797))) (node (node (node (lf 1946361877) (lf 3441003) (lf 1946361877) (lf 1946361877)) (lf 106114751783081) (lf 128106595131529) (lf 1630362445917470794)) (node (node (lf 837756402579759250) (lf 128654135607336) (lf 837756402579759250) (lf 837756402579759250)) (lf 4362543145) (lf 12396716473473078771788) (lf 16175145169)) (node (node (lf 6644097059) (lf 1835104) (lf 6644097059) (lf 6644097059)) (lf 139101174472891) (lf 12765570287405265141786) (lf 3260685)) (node (lf 32438747488291) (lf 869299194305118384) (lf 193520556818464) (lf 3277119)))) (node (node (node (node (lf 40134926082057) (lf 3490121) (lf 40134926082057) (lf 40134926082057)) (lf 3288703013) (lf 8338874188302428700867) (lf 15772442819)) (node (node (lf 100615582834835) (lf 3449251) (lf 100615582834835) (lf 100615582834835)) (lf 3959840787) (lf 129207314800843) (lf 13429734148749316948012)) (node (node (lf 2214846491) (lf 116560715481146) (lf 2214846491) (lf 2214846491)) (lf 864792845495894168) (lf 6107586627) (lf 136904835801273)) (node (node (lf 11544101029) (lf 138554572243056) (lf 11544101029) (lf 11544101029)) (lf 34638576148527) (lf 16980386005) (lf 3162395))) (node (node (node (lf 647215) (lf 3408215) (lf 647215) (lf 647215)) (lf 1433647) (lf 1630279) (lf 66528037642343)) (node (node (lf 101715094462601) (lf 3441023) (lf 101715094462601) (lf 101715094462601)) (lf 31339772698647) (lf 1679557) (lf 16175161551)) (node (node (lf 14966579351) (lf 131954281152576) (lf 14966579351) (lf 14966579351)) (lf 103916399648923) (lf 6376022087) (lf 25636626526)) (node (lf 127004935774371) (lf 140200686117039) (lf 6510338127) (lf 3457321))) (node (node (node (lf 12013707411) (lf 3514795) (lf 12013707411) (lf 12013707411)) (lf 1564847) (lf 126457663250626) (lf 128108608430249)) (node (node (lf 50029859659795) (lf 136349643374616) (lf 50029859659795) (lf 50029859659795)) (lf 855784546461073558) (lf 14966972615) (lf 1080992568866095278)) (node (node (lf 123708011454617) (lf 126458065109076) (lf 123708011454617) (lf 123708011454617)) (lf 8389107771) (lf 136904298930377) (lf 3350935)) (node (lf 89464347826477860678582280) (lf 96716463925156082222497824) (lf 140202833862863) (lf 3359031))) (node (node (node (lf 10182981046451145187346) (lf 3285391) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 132503030833321) (lf 8560226109437932765320) (lf 15906726091)) (node (node (lf 1946378261) (lf 139649252048936) (lf 1946378261) (lf 1946378261)) (lf 8120639529) (lf 132506252353743) (lf 132506789224625)) (node (node (lf 11476967587) (lf 136354475212896) (lf 11476967587) (lf 11476967587)) (lf 139101174472861) (lf 14698569931) (lf 3211535)) (node (lf 10994520702001000833058) (lf 869298094524989600) (lf 15101321433) (lf 3408193)))) (node (node (node (node (lf 110512261243017) (lf 3342667) (lf 110512261243017) (lf 110512261243017)) (lf 7315365933) (lf 46734412161093) (lf 56631493189671)) (node (node (lf 100065759912082) (lf 3187075) (lf 100065759912082) (lf 100065759912082)) (lf 12550824099) (lf 5436448843) (lf 132507057873069)) (node (node (lf 2080595991) (lf 128655343566906) (lf 2080595991) (lf 2080595991)) (lf 33539064487979) (lf 14698569923) (lf 136904768684216)) (node (node (lf 30239724216359) (lf 139654889193596) (lf 30239724216359) (lf 30239724216359)) (lf 69823216705567) (lf 16980287693) (lf 3178785))) (node (node (node (lf 1695919) (lf 3539287) (lf 1695919) (lf 1695919)) (lf 3154468903) (lf 56630151028807) (lf 66527500754985)) (node (node (lf 119309428007061) (lf 92369177608216) (lf 119309428007061) (lf 119309428007061)) (lf 11437233557518980268054) (lf 5436465227) (lf 16175128751)) (node (node (lf 53330676293663) (lf 116561655005256) (lf 53330676293663) (lf 53330676293663)) (lf 102816351084699) (lf 188022797254726) (lf 210015244501054)) (node (lf 100617059360931) (lf 140200551866551) (lf 69825498701855) (lf 3260715))) (node (node (node (lf 12013756563) (lf 3408231) (lf 12013756563) (lf 12013756563)) (lf 62126769446959) (lf 40136939708425) (lf 136904835670185)) (node (node (lf 10404368998033204142098) (lf 102265856147496) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825655833) (lf 62127843434569) (lf 1974385)) (node (node (lf 1008911880453079192) (lf 138552693194836) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 4362575901) (lf 1008925627771322520) (lf 3514795)) (node (lf 6789194545579406164104) (lf 11806208974138999439392) (lf 1144037465621479630) (lf 3506487))) (node (node (node (lf 116558702747794) (lf 3457393) (lf 116558702747794) (lf 116558702747794)) (lf 1080961229026328744) (lf 1663051) (lf 15772442795)) (node (node (lf 4093878293) (lf 116560447045686) (lf 4093878293) (lf 4093878293)) (lf 66524816023577) (lf 132506252353737) (lf 679987)) (node (node (lf 12013854883) (lf 1917034) (lf 12013854883) (lf 12013854883)) (lf 1135011022429847708) (lf 120410684874907) (lf 3326223)) (node (lf 102815948431523) (lf 6644342851) (lf 123709622460577) (lf 3547567))))) (node (node (node (node (node (lf 548899) (lf 3211591) (lf 548899) (lf 548899)) (lf 129205167022243) (lf 13624713411) (lf 6913024035)) (node (node (lf 30238650343447) (lf 3473779) (lf 30238650343447) (lf 30238650343447)) (lf 483379) (lf 12175256455500821782594) (lf 68727060930667)) (node (node (lf 10805813397) (lf 128655075131446) (lf 10805813397) (lf 10805813397)) (lf 101717107875993) (lf 696403) (lf 15168323762)) (node (node (lf 1351717) (lf 128658296356966) (lf 1351717) (lf 1351717)) (lf 35738356244511) (lf 15101288605) (lf 3211543))) (node (node (node (lf 630829) (lf 3342673) (lf 630829) (lf 630829)) (lf 11879686309) (lf 117111747289283) (lf 1612345298024710182)) (node (node (lf 18143619768329) (lf 3441021) (lf 18143619768329) (lf 18143619768329)) (lf 4094058517) (lf 7315497029) (lf 1135039063399416012)) (node (node (lf 10805829783) (lf 109964048269376) (lf 10805829783) (lf 10805829783)) (lf 11584834534455804051498) (lf 186922681647124) (lf 208915598770236)) (node (lf 56628540137507) (lf 106115691405495) (lf 1135030266031079580) (lf 3195173))) (node (node (node (lf 3422724115) (lf 3318163) (lf 3422724115) (lf 3422724115)) (lf 12819243183) (lf 12027736546106405347394) (lf 66527500509225)) (node (node (lf 7969822190145161576596) (lf 116558433779736) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107859607) (lf 12322848423588720623686) (lf 15772475567)) (node (node (lf 10625612834976808796184) (lf 128656283091016) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 855786745484361882) (lf 1540282755110715414) (lf 3187075)) (node (lf 1035923583082487970) (lf 7084410014100092207262) (lf 69825364451359) (lf 3178801))) (node (node (node (lf 46730922074131) (lf 3309929) (lf 46730922074131) (lf 46730922074131)) (lf 11216124826914795126824) (lf 119311039013063) (lf 1925227)) (node (node (lf 120407194820755) (lf 123156577386536) (lf 120407194820755) (lf 120407194820755)) (lf 31339772715033) (lf 62128917192777) (lf 13577312604388730732592)) (node (node (lf 6644080675) (lf 131956025983066) (lf 6644080675) (lf 6644080675)) (lf 8389107741) (lf 12765570287405265141786) (lf 3178765)) (node (lf 8560118009301034107016) (lf 106115557171377) (lf 53332689952801) (lf 3522875)))) (node (node (node (node (lf 1597603) (lf 3408201) (lf 1597603) (lf 1597603)) (lf 1417261) (lf 14161600707) (lf 15772475619)) (node (node (lf 3691175955) (lf 3375481) (lf 3691175955) (lf 3691175955)) (lf 3691405347) (lf 129207314784459) (lf 68726792478765)) (node (node (lf 1286293) (lf 139650191573046) (lf 1286293) (lf 1286293)) (lf 136902151184553) (lf 745555) (lf 25233924152)) (node (node (lf 95119098552483) (lf 131957099724906) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956087) (lf 16980336845) (lf 3424537))) (node (node (node (lf 1679533) (lf 3490133) (lf 1679533) (lf 1679533)) (lf 15906218149) (lf 116561655931074) (lf 15503777959)) (node (node (lf 10330428900450345582600) (lf 3359103) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1387141673934684180) (lf 1679563) (lf 1135039063399170220)) (node (node (lf 12819095707) (lf 1572928) (lf 12819095707) (lf 12819095707)) (lf 105016045559987) (lf 14564368533) (lf 16980484285)) (node (lf 10847144912193109418018) (lf 106115691372719) (lf 53332690034767) (lf 3309863))) (node (node (node (lf 82814444134824463330082835) (lf 3440993) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1433771) (lf 127007486173379) (lf 132506789404841)) (node (node (lf 1269787) (lf 126454038577176) (lf 1269787) (lf 1269787)) (lf 855785096552530070) (lf 1712335) (lf 17114652847)) (node (node (lf 123705863954585) (lf 119860995244116) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311931) (lf 136903762026697) (lf 3260675)) (node (lf 26940786663461) (lf 1581121) (lf 123710025195727) (lf 3424565))) (node (node (node (lf 46731190542357) (lf 3457387) (lf 46731190542357) (lf 46731190542357)) (lf 132503030849705) (lf 119311039013001) (lf 1630362445917470762)) (node (node (lf 981871590655615122) (lf 131952670539816) (lf 981871590655615122) (lf 981871590655615122)) (lf 4362543129) (lf 114912858317001) (lf 16175145137)) (node (node (lf 6644129827) (lf 126458870415456) (lf 6644129827) (lf 6644129827)) (lf 139100906021037) (lf 14967070931) (lf 3293453)) (node (lf 58827026554915) (lf 869299194305118368) (lf 1585320401457250336) (lf 3309887)))) (node (node (node (node (lf 145138219417609) (lf 3162443) (lf 145138219417609) (lf 145138219417609)) (lf 7315267629) (lf 1613893) (lf 15772442787)) (node (node (lf 100615985504407) (lf 3473785) (lf 100615985504407) (lf 100615985504407)) (lf 12550856883) (lf 129207314768067) (lf 13429788191944845393964)) (node (node (lf 2214846487) (lf 123157785346106) (lf 2214846487) (lf 2214846487)) (lf 1116998273120780456) (lf 14698586323) (lf 16712007896)) (node (node (lf 1368103) (lf 139654083887216) (lf 1368103) (lf 1368103)) (lf 34638576148511) (lf 15101239453) (lf 3195163))) (node (node (node (lf 148439304618014) (lf 3424599) (lf 148439304618014) (lf 148439304618014)) (lf 3288719403) (lf 4899528771) (lf 62129454243913)) (node (node (lf 119307280507017) (lf 3473791) (lf 119307280507017) (lf 119307280507017)) (lf 30239992635415) (lf 15906480325) (lf 16175161519)) (node (node (lf 14966841503) (lf 136352327729216) (lf 14966841503) (lf 14966841503)) (lf 105015911276715) (lf 6376022039) (lf 25636626494)) (node (lf 100617059377319) (lf 140200686117023) (lf 8523620447) (lf 3522857))) (node (node (node (lf 10403111059) (lf 3539297) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 1646665) (lf 136905372803273)) (node (node (lf 50031738740763) (lf 138548666662936) (lf 50031738740763) (lf 50031738740763)) (lf 1515577) (lf 1695943) (lf 1144046262452601006)) (node (node (lf 864779649745649816) (lf 128657088397396) (lf 864779649745649816) (lf 864779649745649816)) (lf 68723570860077) (lf 123709622395033) (lf 3416479)) (node (lf 101716168335497) (lf 11806208975238779568176) (lf 140202833862815) (lf 3408183))) (node (node (node (lf 117108257235091) (lf 3375473) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607917) (lf 8560262138234951729288) (lf 15906726059)) (node (node (lf 4093878299) (lf 102266795671606) (lf 4093878299) (lf 4093878299)) (lf 8120639513) (lf 123709085556937) (lf 1085497268139327664)) (node (node (lf 12013838499) (lf 138553498501216) (lf 12013838499) (lf 12013838499)) (lf 864795044787617948) (lf 14698569883) (lf 3244303)) (node (lf 10994736874783114616866) (lf 1597507) (lf 123710025179297) (lf 3440961)))) (node (node (node (node (lf 11275534473) (lf 3375437) (lf 11275534473) (lf 11275534473)) (lf 90673421238059478307651620) (lf 1459208065542299714) (lf 1612345848116297798)) (node (node (lf 100066162573463) (lf 3219847) (lf 100066162573463) (lf 100066162573463)) (lf 12550824083) (lf 5167996997) (lf 139104127639757)) (node (node (lf 4228112411) (lf 131953878499386) (lf 4228112411) (lf 4228112411)) (lf 33539064487963) (lf 14698569875) (lf 136904768684216)) (node (lf 56628003282983) (lf 69823216672815) (lf 16980287645) (lf 3211553))) (node (node (node (lf 13825851550) (lf 3359067) (lf 13825851550) (lf 13825851550)) (lf 4228243495) (lf 6912811079) (lf 57731273269289)) (node (node (lf 101715631349897) (lf 100065759117336) (lf 101715631349897) (lf 101715631349897)) (lf 11437260579666835849238) (lf 5436465223) (lf 17114734799)) (node (node (lf 35736342732825) (lf 119860189937736) (lf 35736342732825) (lf 35736342732825)) (lf 855787295844221098) (lf 1540282755110715414) (lf 210015244501054)) (node (lf 127005338427555) (lf 140200551866543) (lf 6376087631) (lf 3309867))) (node (node (node (lf 14161240211) (lf 3424615) (lf 14161240211) (lf 14161240211)) (lf 62125695672361) (lf 12101532530700077023300) (lf 1117024664621465800)) (node (node (lf 10404369013426501156891) (lf 105564391079976) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8120639543) (lf 62128917192783) (lf 1657386792527921232)) (node (node (lf 1008911880453062808) (lf 139652204838996) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 8389140541) (lf 1117015867454554264) (lf 3547567)) (node (lf 8560118009301034123428) (lf 106115691421881) (lf 1008928926708908190) (lf 3522871))) (node (node (node (lf 116558702772373) (lf 3482023) (lf 116558702772373) (lf 116558702772373)) (lf 1080969475564880044) (lf 58829040083011) (lf 15772246187)) (node (node (lf 10805813403) (lf 119858981978166) (lf 10805813403) (lf 10805813403)) (lf 66524279021593) (lf 1008921229322191048) (lf 203416228479026)) (node (node (lf 15235080355) (lf 1966192) (lf 15235080355) (lf 15235080355)) (lf 1135012671898615964) (lf 999919527894007962) (lf 3522835)) (node (lf 129204227498147) (lf 5033746499) (lf 1013431976446263456) (lf 3178821))))) (node (node (node (node (node (lf 141841429446674) (lf 3227975) (lf 141841429446674) (lf 141841429446674)) (lf 837765199746654370) (lf 14161584323) (lf 7181459523)) (node (node (lf 2080579607) (lf 3506547) (lf 2080579607) (lf 2080579607)) (lf 417827) (lf 12175328513094859710530) (lf 62129722712141)) (node (node (lf 12684894365) (lf 131953610063926) (lf 12684894365) (lf 12684894365)) (lf 136901614297257) (lf 6107603027) (lf 2039929)) (node (node (lf 2751766563) (lf 131956831289446) (lf 2751766563) (lf 2751766563)) (lf 69823350956091) (lf 14698586317) (lf 3277079))) (node (node (node (lf 147339658756124) (lf 3375445) (lf 147339658756124) (lf 147339658756124)) (lf 12685025453) (lf 117111747322053) (lf 15638257863)) (node (node (lf 10330428900450345598996) (lf 3473789) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1387141674337452068) (lf 12249124497688531386436) (lf 1135039063399415980)) (node (node (lf 12819112095) (lf 116561118134336) (lf 12819112095) (lf 12819112095)) (lf 11584834534455804051482) (lf 1531270608053633044) (lf 25502392380)) (node (lf 56628540203047) (lf 106115691405487) (lf 1135030265628426396) (lf 3227941))) (node (node (node (lf 5570207763) (lf 3342687) (lf 5570207763) (lf 5570207763)) (lf 1450159) (lf 113812943986883) (lf 13282196226605860044872)) (node (node (lf 7969822186296669536392) (lf 119856968712216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015642841255) (lf 14027448523) (lf 17114685647)) (node (node (lf 10625756950164884652056) (lf 131954818023496) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1548349) (lf 123709622493385) (lf 3195139)) (node (lf 1035927981531660455) (lf 9371810785588751483038) (lf 8523604047) (lf 3309873))) (node (node (node (lf 46731190509587) (lf 3359083) (lf 46731190509587) (lf 46731190509587)) (lf 11216124835161333678124) (lf 128107132035269) (lf 59930565173323)) (node (node (lf 120409073901723) (lf 1376296) (lf 120409073901723) (lf 120409073901723)) (lf 66524279136297) (lf 12396644407632502292552) (lf 16175177961)) (node (node (lf 2886000675) (lf 136354072559706) (lf 2886000675) (lf 2886000675)) (lf 106115557187757) (lf 1558297154224275482) (lf 3195149)) (node (lf 1400875) (lf 106115557171361) (lf 193520556818512) (lf 3211583)))) (node (node (node (node (lf 13020446866) (lf 3424585) (lf 13020446866) (lf 13020446866)) (lf 3288703019) (lf 15235342531) (lf 15504007363)) (node (node (lf 3691241495) (lf 3408249) (lf 3691241495) (lf 3691241495)) (lf 3691405331) (lf 120410416439491) (lf 68727060930637)) (node (node (lf 1548445) (lf 105565599039546) (lf 1548445) (lf 1548445)) (lf 136902151184537) (lf 680003) (lf 206716307046456)) (node (node (lf 11275640994) (lf 138554169589866) (lf 11275640994) (lf 11275640994)) (lf 69823350956079) (lf 16980336797) (lf 3490073))) (node (node (node (lf 13691617436) (lf 3539285) (lf 13691617436) (lf 13691617436)) (lf 15906349229) (lf 116561924366530) (lf 1044962122311188646)) (node (node (lf 101715094462613) (lf 3383707) (lf 101715094462613) (lf 101715094462613)) (lf 1387141674337337364) (lf 14027432133) (lf 16175161575)) (node (node (lf 14966579355) (lf 126456722931776) (lf 14966579355) (lf 14966579355)) (lf 105016045559963) (lf 14295802005) (lf 16980476092)) (node (lf 96218610196643) (lf 106115691372703) (lf 69825498701915) (lf 3408169))) (node (node (node (lf 10134659219) (lf 3473761) (lf 10134659219) (lf 10134659219)) (lf 12819226791) (lf 113263121064130) (lf 136904835915977)) (node (node (lf 32437539397651) (lf 128653061865496) (lf 32437539397651) (lf 32437539397651)) (lf 828762948696850582) (lf 13893198023) (lf 1144046262452797646)) (node (node (lf 123708011454623) (lf 123159530176596) (lf 123708011454623) (lf 123708011454623)) (lf 4094124077) (lf 119311307448473) (lf 3293443)) (node (lf 57727649128485) (lf 35738356260913) (lf 140202833862875) (lf 3506485))) (node (node (node (lf 5704458261) (lf 3309933) (lf 5704458261) (lf 5704458261)) (lf 132504104607919) (lf 8560262142083443769540) (lf 1630362445917274154)) (node (node (lf 981886983818403986) (lf 136350717116456) (lf 981886983818403986) (lf 981886983818403986)) (lf 8120705081) (lf 123709085573321) (lf 16174948529)) (node (node (lf 87650737709102135901454371) (lf 128657893703776) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100906021021) (lf 14967070923) (lf 3326221)) (node (lf 58827831894059) (lf 869299194305052832) (lf 1585320401457250336) (lf 3350935)))) (node (node (node (node (lf 145140366901257) (lf 3195211) (lf 145140366901257) (lf 145140366901257)) (lf 4094009381) (lf 46734143692867) (lf 1053968771877191842)) (node (node (lf 100615985488019) (lf 3506553) (lf 100615985488019) (lf 100615985488019)) (lf 12282388643) (lf 981897982156300482) (lf 139104396091627)) (node (node (lf 4228128799) (lf 1523770) (lf 4228128799) (lf 4228128799)) (lf 1116998273120665752) (lf 14295916739) (lf 16712007864)) (node (node (lf 30239321546787) (lf 138555109113976) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705591) (lf 16980385997) (lf 3244315))) (node (node (node (lf 1433759) (lf 3473751) (lf 1433759) (lf 1433759)) (lf 3288719399) (lf 56629748359235) (lf 62129454243881)) (node (node (lf 119309428007063) (lf 3506559) (lf 119309428007063) (lf 119309428007063)) (lf 11437260579666835947558) (lf 1941709) (lf 17114734823)) (node (node (lf 8191210140627843104918) (lf 138551351017536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911276699) (lf 5570617367) (lf 210015244501054)) (node (lf 127005338443943) (lf 105015911309487) (lf 6510338079) (lf 3195179))) (node (node (node (lf 12013723795) (lf 3309923) (lf 12013723795) (lf 12013723795)) (lf 35737416622121) (lf 44535120453701) (lf 136905372803241)) (node (node (lf 50031738707987) (lf 139648178307096) (lf 50031738707987) (lf 50031738707987)) (lf 4362543159) (lf 1827023) (lf 1144046262184165550)) (node (node (lf 1008894837821505688) (lf 131955623329876) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 68723570860061) (lf 136904298930329) (lf 3449251)) (node (lf 101716705222821) (lf 11806208975238779568160) (lf 140202699612367) (lf 3424567))) (node (node (node (lf 117108525703317) (lf 3408241) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607913) (lf 8560262142083443769480) (lf 130307900334251)) (node (node (lf 2214830101) (lf 105565330604086) (lf 2214830101) (lf 2214830101)) (lf 35737953443865) (lf 132505178579145) (lf 811091)) (node (node (lf 15235063971) (lf 139653010145376) (lf 15235063971) (lf 15235063971)) (lf 1135012671898730668) (lf 14698504347) (lf 3260687)) (node (lf 102816082665643) (lf 4765294659) (lf 15101272273) (lf 3506497)))) (node (node (node (node (lf 13423018121) (lf 3539279) (lf 13423018121) (lf 13423018121)) (lf 11879686315) (lf 1459212463857246274) (lf 1612345848116297766)) (node (node (lf 100066162565266) (lf 3375485) (lf 100066162565266) (lf 100066162565266)) (lf 837769598262853778) (lf 7315497035) (lf 139104127639725)) (node (node (lf 4228112407) (lf 136351925076026) (lf 4228112407) (lf 4228112407)) (lf 34638576115755) (lf 981901281160872082) (lf 136904768684216)) (node (lf 56628540153895) (lf 69823216672799) (lf 1135030266031145164) (lf 3277089))) (node (node (node (lf 1204243) (lf 3391835) (lf 1204243) (lf 1204243)) (lf 11142112670088899674150) (lf 5302181955) (lf 66528037642313)) (node (node (lf 119307817394313) (lf 102264782405656) (lf 119307817394313) (lf 119307817394313)) (lf 11437260579116744491030) (lf 6376005711) (lf 17114734767)) (node (node (lf 53328528777241) (lf 123158724870216) (lf 53328528777241) (lf 53328528777241)) (lf 855787295844221082) (lf 188022797254678) (lf 17114587327)) (node (lf 127005875298467) (lf 140200551866527) (lf 8523604059) (lf 3440941))) (node (node (node (lf 7748434236364146507923) (lf 3457383) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446957) (lf 12101532526851584983048) (lf 1117024664621465768)) (node (node (lf 102814874558611) (lf 109962437656616) (lf 102814874558611) (lf 102814874558611)) (lf 35737953558569) (lf 53331750395977) (lf 1657386792527921200)) (node (node (lf 1335331) (lf 123159932829786) (lf 1335331) (lf 1335331)) (lf 68723839311917) (lf 1794139) (lf 3383707)) (node (lf 8560081976655523119240) (lf 106115691421857) (lf 1144037465621479582) (lf 3359035))) (node (node (node (lf 1237015) (lf 3359091) (lf 1237015) (lf 1237015)) (lf 1080969475564880040) (lf 58829979623499) (lf 129207851638955)) (node (node (lf 10537361557) (lf 123157516910646) (lf 10537361557) (lf 10537361557)) (lf 106115288719529) (lf 1080978823360118984) (lf 1859795)) (node (node (lf 12013887651) (lf 2031736) (lf 12013887651) (lf 12013887651)) (lf 1564735) (lf 15101288661) (lf 3178773)) (node (lf 129205167038635) (lf 6644359235) (lf 1859683) (lf 3227973))))) (node (node (node (node (node (lf 1335443) (lf 3342663) (lf 1335443) (lf 1335443)) (lf 1053937981860438178) (lf 15235326147) (lf 7181459491)) (node (node (lf 3691192343) (lf 3539315) (lf 3691192343) (lf 3691192343)) (lf 417811) (lf 120410416455883) (lf 62129722712109)) (node (node (lf 1319069) (lf 136351656640566) (lf 1319069) (lf 1319069)) (lf 136901614297241) (lf 5704933443) (lf 25233924200)) (node (node (lf 3020234789) (lf 138553901154406) (lf 3020234789) (lf 3020234789)) (lf 35738356211759) (lf 16980336853) (lf 3326231))) (node (node (node (lf 1417373) (lf 3391829) (lf 1417373) (lf 1417373)) (lf 15906250925) (lf 954875284611965122) (lf 15638257831)) (node (node (lf 10330428896601853558792) (lf 3506557) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1387141674337452052) (lf 14027432139) (lf 1080994218401956012)) (node (node (lf 14966595743) (lf 119859653066816) (lf 14966595743) (lf 14966595743)) (lf 11584825526706189451290) (lf 1531270608053633044) (lf 208915598770236)) (node (lf 10846928735012546469922) (lf 106115691405471) (lf 1826911) (lf 3211559))) (node (node (node (lf 1812127763) (lf 3375457) (lf 1812127763) (lf 1812127763)) (lf 11745452199) (lf 127007083520195) (lf 136905372803303)) (node (node (lf 7969822190145161576584) (lf 123155503644696) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015642742935) (lf 14027448519) (lf 17114685615)) (node (node (lf 10625756967207516225564) (lf 138551887888456) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 4362575931) (lf 136904298930389) (lf 3219847)) (node (lf 1035927981531652258) (lf 9371810785588483047582) (lf 8523603999) (lf 3375413))) (node (node (node (lf 5704425491) (lf 3391851) (lf 5704425491) (lf 5704425491)) (lf 106114751783085) (lf 128107668906181) (lf 58830516477995)) (node (node (lf 120409073868947) (lf 126455112319016) (lf 120409073868947) (lf 120409073868947)) (lf 66524279136281) (lf 12396716465226540220488) (lf 16175177905)) (node (node (lf 3422871587) (lf 139652607492186) (lf 3422871587) (lf 3422871587)) (lf 106115557187741) (lf 1558295504352788506) (lf 3244301)) (node (lf 58827831877675) (lf 7121298999747529801888) (lf 1585320401457250336) (lf 3244351)))) (node (node (node (node (lf 1122313) (lf 3457353) (lf 1122313) (lf 1122313)) (lf 3020251173) (lf 15235375299) (lf 15504007331)) (node (node (lf 10256632915856673923090) (lf 3424633) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3959840803) (lf 129206509461699) (lf 68727060930605)) (node (node (lf 1302559) (lf 109963645616186) (lf 1302559) (lf 1302559)) (lf 136901614182553) (lf 679955) (lf 206716307046456)) (node (node (lf 11544076450) (lf 139653681234026) (lf 11544076450) (lf 11544076450)) (lf 69823350956063) (lf 15101239501) (lf 3522841))) (node (node (node (lf 647199) (lf 3359063) (lf 647199) (lf 647199)) (lf 8707709976289488486564) (lf 116561924391109) (lf 1908841)) (node (node (lf 119307817394327) (lf 3408255) (lf 119307817394327) (lf 119307817394327)) (lf 1499191) (lf 1712333) (lf 17114734827)) (node (node (lf 12819095703) (lf 128655746220096) (lf 12819095703) (lf 12819095703)) (lf 103916399648939) (lf 972894631594852500) (lf 2089087)) (node (lf 100616656707747) (lf 140200686117047) (lf 53332690034719) (lf 3424553))) (node (node (node (lf 10403094675) (lf 3490145) (lf 10403094675) (lf 10403094675)) (lf 1433767) (lf 126457663258823) (lf 136904835915945)) (node (node (lf 50031738724379) (lf 131951596797976) (lf 50031738724379) (lf 50031738724379)) (lf 855785096552431766) (lf 1695947) (lf 1144046262452797614)) (node (node (lf 106113677893785) (lf 1736788) (lf 106113677893785) (lf 106113677893785)) (lf 4094124061) (lf 136903762026649) (lf 3326211)) (node (lf 57728186064937) (lf 35738356162593) (lf 123710025195679) (lf 3522869))) (node (node (node (lf 5704491029) (lf 3342701) (lf 5704491029) (lf 5704491029)) (lf 106114751766697) (lf 7969930299079227113608) (lf 1630361895557480490)) (node (node (lf 2214830107) (lf 138549740404776) (lf 2214830107) (lf 2214830107)) (lf 3825541145) (lf 132505178595529) (lf 132507057856689)) (node (node (lf 11208532131) (lf 131956428636256) (lf 11208532131) (lf 11208532131)) (lf 139101174472877) (lf 14967070875) (lf 3162383)) (node (lf 58827831861283) (lf 869299194036617376) (lf 193520556703776) (lf 3375425)))) (node (node (node (node (lf 145140367032329) (lf 3244363) (lf 145140367032329) (lf 145140367032329)) (lf 7315234853) (lf 46734412128323) (lf 1892455)) (node (node (lf 86871620378770) (lf 3539321) (lf 86871620378770) (lf 86871620378770)) (lf 12282388627) (lf 1053955576194228418) (lf 132507057873101)) (node (node (lf 6375612447) (lf 126456320278586) (lf 6375612447) (lf 6375612447)) (lf 1531963) (lf 14295916691) (lf 16711876792)) (node (node (lf 56627600613411) (lf 139654620758136) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705583) (lf 16980385949) (lf 3277083))) (node (node (node (lf 1695903) (lf 3490135) (lf 1695903) (lf 1695903)) (lf 4228259887) (lf 5302198343) (lf 66527500755017)) (node (node (lf 101715094446217) (lf 3539327) (lf 101715094446217) (lf 101715094446217)) (lf 11437260579666835947542) (lf 1695823) (lf 16175128783)) (node (node (lf 1318945) (lf 139650862661696) (lf 1318945) (lf 1318945)) (lf 105015911211163) (lf 6375923735) (lf 210015244501054)) (node (lf 127005875314855) (lf 105015911309471) (lf 69825498701903) (lf 3244331))) (node (node (node (lf 14161207443) (lf 3359079) (lf 14161207443) (lf 14161207443)) (lf 62125695688745) (lf 57729259987013) (lf 132506789159081)) (node (node (lf 10404224882845128286226) (lf 100066832859176) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825655849) (lf 1712209) (lf 1144042963649282222)) (node (node (lf 1008911880453079196) (lf 136353669906516) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 4362575917) (lf 136903761928345) (lf 3482023)) (node (lf 101716705222793) (lf 11806208975238511067168) (lf 140202699612319) (lf 3473719))) (node (node (node (lf 85772108734610) (lf 3441009) (lf 85772108734610) (lf 85772108734610)) (lf 864788446912544936) (lf 8560262142083443753096) (lf 15772442827)) (node (node (lf 4093911069) (lf 109963377180726) (lf 4093911069) (lf 4093911069)) (lf 66524816023593) (lf 132506252353741) (lf 811059)) (node (node (lf 11476983971) (lf 1884262) (lf 11476983971) (lf 11476983971)) (lf 1135012671898730652) (lf 122610245066907) (lf 3293455)) (node (lf 129204361732267) (lf 5033730115) (lf 15101272225) (lf 3522881)))) (node (node (node (node (lf 13423149193) (lf 3178833) (lf 13423149193) (lf 13423149193)) (lf 12684992683) (lf 112713432342723) (lf 13208337187768711561254)) (node (node (lf 1253401) (lf 3391869) (lf 1253401) (lf 1253401)) (lf 4094107699) (lf 5436448837) (lf 139104396091597)) (node (node (lf 6375858207) (lf 138550948364346) (lf 6375858207) (lf 6375858207)) (lf 34638576050203) (lf 1744981) (lf 2072701)) (node (lf 30239724199971) (lf 96111964126363120197550110) (lf 1008926177527169180) (lf 3457315))) (node (node (node (lf 1543675923) (lf 3440987) (lf 1543675923) (lf 1543675923)) (lf 11879702699) (lf 6912794691) (lf 66528037642281)) (node (node (lf 6789122479188201341064) (lf 105563317338136) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107957927) (lf 5302214727) (lf 17114685671)) (node (node (lf 53330676293661) (lf 1638472) (lf 53330676293661) (lf 53330676293661)) (lf 855787295844155546) (lf 188021991850006) (lf 17114579134)) (node (lf 127005875364007) (lf 140200551833775) (lf 6376087583) (lf 3522861))) (node (node (node (lf 1220629) (lf 3506535) (lf 1220629) (lf 1220629)) (lf 62126769446953) (lf 12101532530700077023240) (lf 1080992019110232232)) (node (node (lf 120409073885339) (lf 116559507521576) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558553) (lf 62127843418185) (lf 1657386792527724592)) (node (node (lf 2617548835) (lf 1785946) (lf 2617548835) (lf 2617548835)) (lf 68723839311901) (lf 52232909840411) (lf 3178761)) (node (lf 8560118005452542083208) (lf 106115691389105) (lf 1144037465621381278) (lf 3391803))) (node (node (node (lf 30238247673875) (lf 3391859) (lf 30238247673875) (lf 30238247673875)) (lf 1466419) (lf 58829979639883) (lf 1062978719843958954)) (node (node (lf 12684861595) (lf 1490998) (lf 12684861595) (lf 12684861595)) (lf 106115288719513) (lf 1080987069898670284) (lf 1859763)) (node (node (lf 15235113123) (lf 2064508) (lf 15235113123) (lf 15235113123)) (lf 35738356244535) (lf 15101288653) (lf 3277077)) (node (lf 102816082649251) (lf 6644392003) (lf 7181492323) (lf 3342661))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25f44bb863112f5 0xb6c17688f49337 0x25443188954933b 0x26863188706933f) (w 0x1c224d1c1b70c59 0x6c431649a58c62 0x26a618180c6934f 0x1c2c31882e11261)) (q (w 0x22b444549ab8e0e 0x1d5445149ad90fa 0xca4d8c721135f 0x226c3b849b38ee2) (w 0x26d600280330e8a 0x10424dbc1a3034a 0x26ee22289b9891a 0x1cca4dec35b0e45))) (q (q (w 0x1bfc4d149bf872a 0x1a7434d802c9347 0x270e42b861a9383 0x27163ae888b0e0d) (w 0x222c4e3c8ad0fa1 0x22643a049c9856a 0x1d0444c87629397 0x1bc4e6c005004a)) (q (w 0x1844309800c939f 0x1844249867e93a3 0x27563a0800493a7 0x1d1e01287470ec9) (w 0x1b1401d47658ee2 0x324ebc6c70ee3 0x276e14c89d98536 0x27761b6836b0059)))) (q (q (q (w 0xb24efc36d1381 0x146400649e18b16 0x20924f2c51b13c7 0x182c38149e78eba) (w 0x1d4c3e482a693d3 0x175c2ea803a93d7 0x27be339872c93db 0xad24f8c9e7105d)) (q (w 0x21c15b49f3833a 0x27de0ad813493eb 0x1f5c42ec87b10b9 0x23404589b68faf) (w 0x27ee450888c93f3 0x27f61de83bb0075 0x324ffc0e50075 0xea500c4930406))) (q (q (w 0x22b44324a0384a2 0x1adc01d4865913a 0x6c4327862c940b 0x2826269803a940f) (w 0x134c5014a0b8d96 0x204c44c87fa9407 0xfdc24d84830836 0xf5405082b6941b)) (q (w 0x1f1c3f787d5054e 0x22ac458875d0eaa 0x155438b4a0f8502 0x12ac25a867e9423) (w 0x215a509c10d0b46 0xd441524a15915a 0x21c43dc4a178506 0x27ec3e447b98f2e))))) (q (q (q (q (w 0x16ec220853893f7 0x22244024a198a16 0x286e44888b0900b 0x14e439d8a1d9066) (w 0x2886220861a943f 0x1c5a408c7591021 0x1d743ee4a238602 0x289618087148fbb)) (q (w 0x186a3d4c8890f51 0x224443b4a278872 0x28544454a29911e 0x22b44554a2b8c36) (w 0x1ccc517c88b145b 0x28ce45088269463 0x21443e64a359016 0xaa451cc82b146f))) (q (q (w 0x28f63ac882a9477 0xb251fca2f0e15 0x1af401d4a4186de 0x2916446870a9487) (w 0x782523c8270ea6 0x1f3a524c30b04ea 0x9d41f847cf8eb6 0x29363a988589497)) (q (w 0x1d4e3a9889f0e49 0x223444fc8a1113d 0x1cc2528c725149f 0x1f1c529c75d1156) (w 0x295e185871494ab 0x12442bd4a598c9e 0x1d5e3ab87b094b7 0x14923d8c34b0e49)))) (q (q (q (w 0xa4c1654a5d8a06 0x298613a83ee94bf 0x298e3ae88ab0e69 0x299614983690679) (w 0x1fca3c9c89b0f25 0x1e42533c88f1122 0x29a63e187919132 0x1fba535c755111d)) (q (w 0x1c4a536c7d1115a 0x286c3994a6f8ca6 0x29c651889a49437 0xb23c6c8510f19) (w 0x22843e44a738d42 0x29d62db87308f93 0x1cea53bc7c90fe1 0x191c3894a798b82))) (q (q (w 0x279e4f388aa94f7 0x20ac3928759114d 0x1d563aa884a8eb3 0x211a53ec24d0075) (w 0x2a063988a7f945a 0xcf2541c5b30e69 0x297a542c2930772 0x26bc4144a5f8746)) (q (w 0x26be4d787ca950f 0x1eba539c69f14e5 0x1d6c3d947af9122 0x2a2607383428f67) (w 0x209e41388a11091 0x1592545c0e70af5 0x2022546c50b0b52 0x17b2404c857115a)))))) (q (q (q (q (q (w 0xd441924a8f89c6 0xcc3a887789523 0x1de613483e68ea3 0x186a549c4bd0e61) (w 0x17fc3188a958876 0x1dd443887e8952f 0x20ba3f4c033073e 0x27c429c4a99915a)) (q (w 0x20ce44888329537 0x2a0c54eca1d0a71 0x1cd254fc43b0b66 0x2a8e2d98aa18716) (w 0x1c84552ca2d1139 0x2aa60c982cc954f 0x2232555c38b0e65 0xe545414aad9466))) (q (q (w 0x2ac6556870e955f 0x203a559c5a90bd1 0x29ac383480f90f6 0x22343834ab59162) (w 0x2ae6170870a956f 0x29ca55dc2ed0e15 0x1ae45024abd820e 0x2b06364803a957f)) (q (w 0x1cfa561c5530bf5 0x16344f04ac5875e 0x48c09783ec93c3 0x2ae00880aa8247) (w 0x2b1e396836f13c1 0x2b2656386a113c1 0xec31a86c91281 0x2b044c24acb928a)))) (q (q (q (w 0x2b2e56586410c76 0xec31986c911cd 0x2b2e56588eb11ba 0x25ec49f864111c9) (w 0x2b3e258842c959b 0x1aa2213c4b1084d 0x1aa625a802d0b2e 0x2b4639f83b31405)) (q (w 0x2902569c2fd0591 0x6dc0f0437186e2 0x29ca56ac2fd1483 0xdc256bc72d0b36) (w 0x2b6e56b8ad98b32 0xdd61bb802706e9 0xdde20184a90859 0x1cda409c8991025))) (q (q (w 0x11f44e64737870a 0x33c56ec0d50902 0x79c0f785650ac2 0x2b8603682a695bf) (w 0x148a571c35b0e49 0x14e2572c895147a 0x1d0c4ea4ae78876 0x275603685228e87)) (q (w 0x26c44474ae98a06 0x2bae179870a9363 0xa923b1c7630049 0x2bb61768283068e) (w 0xf52577c1930c39 0x271442b4af1868e 0x29760368a5c938b 0xf5a579c069054d))))) (q (q (q (q (w 0x120a57ac1390712 0x120e337866b093a 0x270a57bc281056d 0x138c36d8873115a) (w 0x21c15c49c38876 0x85410883d895f3 0x2bf6043853e95f7 0x1d123b2c7650065)) (q (w 0x1a405247459136 0x1164053413b8276 0x286c3ea44598a7e 0xe2c57fc2b51437) (w 0x2c0e14486fa9603 0x1e263e888ad0f11 0xada3e8c6470e29 0x2c1e0438b0586fe))) (q (q (w 0x187a584c50d0e85 0x138c3714b0b8876 0x2c3627186da8dc7 0x1c9a587c289056d) (w 0x2c462818523150e 0x1fda589c5b30e61 0x125c2bd475b8eb6 0x2c5631784708fef)) (q (w 0x1c3258bc1bd0c59 0x148a4d6c6fb135a 0xc141664b198a06 0x2c7621884709637) (w 0x179258fca990f8d 0x140c2904b218b52 0x2c9612f86dc9647 0x14f258fcb1f054d)))) (q (q (q (w 0x2094043875d105e 0x2ca6043853c964f 0x222a595c05b01d5 0x211c2f44b2d9532) (w 0x14f43aec82f0eba 0x2c62417c0870282 0x1d544474a9b9536 0x223e38585e90eab)) (q (w 0x2cbe41888a110fd 0x2cc600380090c29 0x2e605c80b500b9 0x2cce41b88510fb1) (w 0x1c3259ac2f90e15 0x148a572c06d15ca 0x224442d4a47948e 0x1f5259bc8b110b7))) (q (q (w 0x2ce645887d59122 0x2cee1c58aa1056a 0x1bec30e8a4d10fd 0x179259ec19d149b) (w 0x67430e4b3f89c6 0x2d0e03682a89683 0xd0a3aac7550e0d 0x2cc43814b458cf2)) (q (w 0x2d2614082a4968f 0x1d5631e8755167d 0x21225a5c5ff0c35 0x17a43928b4d913e) (w 0x2d464d88708969f 0x1c845a9caa50e61 0x2d5e552872496ab 0x22ac439c8ad10e5))))))) (q (q (q (q (q (q (w 0x22725acc6db1157 0x272c3cc4b5b942a 0x2a6442349cb800a 0x2d7e1a8872496bb) (w 0x15ea5b0c50b1651 0x1c0424989d30672 0x2d96527872896c7 0x1fda5b3c8650cd5)) (q (w 0x1c823fbc00901ce 0x21444274b698d06 0x29fe53f85e8909f 0x1c1a5b5c71107dd) (w 0x10ec29f4a2b9456 0x2dbe4d8870696db 0xad23b9c7730065 0x14725b8c2b713f2))) (q (q (w 0xada28ec0070016 0xb7c594838b1666 0x2a743984b73810e 0x1cca5bbc43b16eb) (w 0x28dc1534b79870a 0x2ab4290482b9056 0x21e25bdc707146f 0x10c429c4b7d90f6)) (q (w 0x2e0614e870296ff 0x1c1c5c1ca2f0e61 0x2e1e42e8834970b 0x10ec5c4c5390c36) (w 0x2e364ed87029717 0x186a5c7c05901d1 0x1fe43ed4b9190ba 0x228c3ea82b68fb7)))) (q (q (q (w 0x2036448880c9727 0x2e4a5cac1750c29 0x2e5e1408ae305aa 0x22ca33ec67d0af5) (w 0x22443c54b919722 0x2e6645a87308f17 0x1c0a5cdc83710a2 0x22444144b9d8526)) (q (w 0x1c8454385209053 0x2e8614982d0973f 0xad25d1c0a11631 0x13404e4ba58fae) (w 0x14e25d3c0c70192 0xee41684ba9970e 0x2eb614182a49757 0x23c3ba88710f09))) (q (q (w 0x2cbc29c47858066 0x100c24b4baf8df6 0x1dbe44c876e9763 0x2c0e5818b2f1651) (w 0x23ca597c3b10075 0xea5d9c2830502 0xf0439f4bb5877e 0x2ee61d9803a976f)) (q (w 0x11542f24bbb8e7e 0x21fe43f86fa977b 0xa245dfc37f0569 0x24c1654bc185ba) (w 0x1a0c36d4bc3875a 0xdca5e2c4e30c66 0x14e25e3c0290056 0x165c0164bc98976))))) (q (q (q (q (w 0x16640164bcb8b2a 0xedc5014bcd8b36 0xd041db8b2a979f 0x2cae14987030676) (w 0x2e4637b8b910e65 0x1cd258bc60f162d 0x17a25e8c39d0b8e 0x212c39280f781ee)) (q (w 0x2cb42a04bd39146 0x9c3534bd58e16 0x6f416846a78052 0x2f661c288f497af) (w 0xb225edc9bf0e66 0x22644004bdd836e 0xcc3b787c29003 0x16e02d8b4697bf))) (q (q (w 0x1a8e351802b0d49 0x1a96019876f0ebd 0x21d25a3c07d059d 0x1b743918be1913e) (w 0x2f9637a853e97c7 0x5525f3c50b1295 0x2fa61f783e9020a 0x1b6c42bc87310ad)) (q (w 0x2f965f2861a90e7 0x2fae0a680e50269 0x2fb609080fb02a9 0xea5f7c16f031d) (w 0x80c19d4bf189aa 0x2fd62d68b8497e7 0x2fde0d186030c39 0x230a5fcc12702a9)))) (q (q (q (w 0x155c0634bfb810e 0x22ac36e4bfd8032 0x5e40bb833a97ff 0x300e2ab871c9803) (w 0xda43964c058cb2 0x302637c8b28980f 0x123fec8890ff9 0x6c40c747458e8a)) (q (w 0x3036083802c9817 0xfa41f58227096a 0x30461b4872d181f 0x1c94609c89f1061) (w 0xae45998540982b 0x305e140808705b2 0x213260cc12707dd 0x2c4a43cc87910f6))) (q (q (w 0x1bca5acc4e316b2 0x1a0c39145f98bf2 0x386070800c9837 0x16f460ec50b0a71) (w 0x94421876a983f 0x1a41b182a68ed7 0x30861b1872480d3 0x2f92611c43b1695)) (q (w 0x1dbc0194be58876 0x30960fe833a8edf 0x1a5e34b86990059 0xea55ecabd0e59) (w 0xcf2613c6b30d62 0x40419e4c29825a 0x3ee07d83ea9857 0x1f2a433c8a110cd)))))) (q (q (q (q (q (w 0x28fc58947cb9122 0x30be00c80c8985b 0x228c618ca6b0e15 0x30d65b2870a9867) (w 0x27d2435c87b10d5 0x132c3794c3785b2 0x7841158bee9873 0x2af41f84bef83c6)) (q (w 0x30ee0b781c6957b 0x31a61ec4910cfd 0xac1bd4c3f8032 0x310e08685a51883) (w 0x31160a082eb07a9 0x1e82623c29317b9 0x140c487411132 0x2ec23a0c6010c06))) (q (q (w 0x183c50347a18952 0x2ec617f8bc2940f 0x2f5a5e1c30f17f9 0xc3c6024bd7852a) (w 0x30162ff862297fb 0x1fda09dc2eb0275 0xbcc57247f78a36 0x16e02c805a95cb)) (q (w 0x12507c2d9141d 0x1d2c00247498e92 0x1d363a680048e97 0x92002c74f0009) (w 0x1d9c012474f8ed2 0x963b680248ecf 0xca3b4c7750065 0x1dec02540338eee)))) (q (q (q (w 0x5b63cf816c8097 0x86a3b6c7bd0435 0x1f0411e421b8f7e 0x129640d84a4847b) (w 0x1822261c81d0985 0x220c37d460990aa 0x1dde43e86fa8eeb 0x1bea3bdc8810df5)) (q (w 0x221c37d479f910a 0x5b643d816c8df7 0x21023dec851106d 0x1fe43c747bf90a2) (w 0x1f063fc87e28f1f 0x86a025c7f90095 0x1fe411e421b8ff2 0x1f8e456883a847b))) (q (q (w 0x1f7a3bbc8ad0eed 0x228441e47df9142 0x206e450887e8ff3 0x1e023bdc8910ef5) (w 0x226c3d147819132 0x1ed644d87b48f47 0x1d8240ac89b1029 0x22243d247619112)) (q (w 0x1d2644487488f4b 0x1d3a3a5c8710e95 0x21c43b4474f90e2 0x1d36421874c8ed3) (w 0x1e1a019c8430065 0x1fb400247878fda 0x963f68024800b 0x523f6c3a314c9))))) (q (q (q (q (w 0xb740ce81d11652 0x20de53683d2903b 0xdfc16e819d056a 0xa5c006483b8512) (w 0x50417a83d8907b 0x210e24984109083 0x21461bf82dd07a5 0x152c42ac64d0e31)) (q (w 0x23fc18388c890e3 0x21f631f870890f7 0x1c8a29ac5350571 0x42c297487f86a2) (w 0x231404388fa9103 0x221634189789107 0x221e17a82dd1175 0x221c46b82df1171))) (q (q (w 0x222631f897c910f 0x11ba448c1310139 0x109423748998842 0x228609880969137) (w 0x22b628a86110e05 0x17662ee80370bb1 0x1b542eec0350bbd 0xe5439a4a6589aa)) (q (w 0x2216442897a9893 0x312e4868aa111e5 0x3136307860d0019 0x2f6639a8c4917b1) (w 0x313e1c2839511e9 0x1872625cbd91895 0x13442284c518bfe 0x3156098809a98a7)))) (q (q (q (w 0x233c4658bc51181 0x3166307800c98af 0x1d9262dc0870a81 0xf4a62ec4e109b6) (w 0x11d262fc37f0696 0xad2264c4c909a2 0x16a44b34c618512 0x16f44ae4c6392ea)) (q (w 0x235a631cc630b66 0x24aa46bc2f105b6 0xbc446d4c65870a 0x142c29e4c6785da) (w 0x31ae5c1870a98d3 0x31ac636c2f111c9 0x31c63c989b298df 0x15942918829107d))) (q (q (w 0x1e740a180ef01ea 0x17942f48a930ed2 0x31bc4be4c738a0a 0x25a263ac98118c6) (w 0x252a63bc95f0b52 0x205a63cc94d0b52 0x31d240bc4850e92 0x144034c758e7e)) (q (w 0x1e7263dc4bf0886 0x31fe0a18c7d8e9e 0x320625584b10821 0x70a641c81b115d) (w 0x64c0e84c85852a 0x1c5416782530c5e 0xc041f782ef0146 0xe1447f892b18e6)))))))) (q (q (q (q (q (q (q (w 0x1f409b8113072e 0x14f42f487351892 0x1eb44188849115e 0xe5c3c240a38a16) (w 0x28b439a8c490f5b 0x12fc22a85e5108e 0x31ca643c5390a7a 0x211c39a8397070a)) (q (w 0x31ce3de8a99116a 0x20043a186030885 0x12fc644c41b0ff6 0x31cc29c8c871917) (w 0x1b403380d30936 0x2c642b2856107f2 0x28cc3fc881b0a42 0x26044af850b0146))) (q (q (w 0xa0c63188e512d2 0xc1c38a40a3929e 0x11c07780d698e7 0x1d243ca4c878226) (w 0x1cfc0518914991b 0x19c64540a398ea 0x15842f2849b08aa 0x148458c853907fa)) (q (w 0x20cc3bd87f9109e 0x22c445788b51052 0x25a44c082830e6a 0x1c5a63ac95f0a06) (w 0x318c63a4c8b861a 0xa0c40d4c75929e 0x31d663a8914991f 0x19c22a849f1911)))) (q (q (q (w 0xff425d85230a42 0x2cfc3038c7a9913 0x1ad435f897b12f2 0x205a648c3fd12ee) (w 0x324440bc6030bfe 0x15942b080d50932 0xff464488250fc6 0x5b2648c5e50976)) (q (w 0x12140cc818503d6 0x204c3b78743011e 0x127c20d87fb0f02 0x1b403383f508aa) (w 0x1efc29185210ac2 0x1ddc3cf8775104a 0x17a425d81131922 0x212429c853d0bca))) (q (q (w 0x5b628182831062 0x199463d84570db5 0x1afc4bd89790c0e 0x205c1ff89770d6a) (w 0x322425f884d16fa 0x148c03383ff1922 0x1ffa0f5c5210936 0x181c22bc41b000a)) (q (w 0x1afc4bd8979167e 0x205c4bb46658d6a 0x211c2f284b90cca 0x126c0f585391532) (w 0x14842b083ff00ce 0x28cc3fc881b0a46 0x257c141850302da 0x5b64a788e512d2))))) (q (q (q (q (w 0x17920f5c25f1075 0x126e42785391912 0x5b2332c5a912bd 0xdf463a891518ee) (w 0xdc439640a38146 0x5b62cd85991382 0x322a3c0c64d0e25 0x3544e648178a9e)) (q (w 0x9fc03e82ca9077 0x31d61838716909b 0xc1c45f4c918a9e 0x1c2a649c7170602) (w 0xe5c3b24c9585e2 0x95c3704c978732 0x25ec3b984e304af 0x24fc3178647086e))) (q (q (w 0xc043a488710e2a 0x14f447f8081010a 0x205c4648b290a72 0x17fc302860712ee) (w 0x1c5a438c16d12f2 0x72c2a782b510f6 0x31145d683d31192 0x24ac1c282e9068e)) (q (w 0x1dec5be875b10e2 0x22dc3e587d51066 0x25f439888b11166 0x257c141850b18de) (w 0x25fc47289691302 0x318c2ec83170146 0x21c62a6846c8147 0x1132637cb291209)))) (q (q (q (w 0x22bc3984c9989a6 0x32762ff881b1937 0x1c7264fc395056d 0xba41e9471d861a) (w 0x2ce46304ca184be 0x31241ca82d7033a 0x32963ad88b69947 0x2dda653ca83188a)) (q (w 0x2d7459f4ca98a06 0x32b6086859e9957 0xc8a657ca81167d 0x32c63f0883f15be) (w 0x20a4419849b0ef5 0x126e28188b1116a 0x2102659c19d18a1 0x20043fd4cb584be))) (q (q (w 0x32de0c382a49003 0x97c1e94cb9869a 0x32f626e85e49977 0x26d265fcb830e11) (w 0x206a660c19b032e 0x330e30285118a22 0x24fa662cadb1255 0x166c4e046438c86)) (q (w 0xc344644cc78e5a 0x2752664c7171256 0x32e251dc06d1476 0x332e1788cb98506) (w 0x253a666c9c10e59 0x28e051897f0b0e 0x25f2667cc3112f9 0x442304cd185e2)))))) (q (q (q (q (q (w 0xc9c02080d888c3 0x334e3c987b503e6 0x19be335849d0cdd 0xa9a66ac12707d9) (w 0xa0c1a78cd780de 0x336e281877a99b3 0x33761a3813907a9 0xa9a66fc5030a79)) (q (w 0x29de0368c4514ee 0x338628386050ef5 0x1e02671cc7f0bd1 0x213c2f44ce58aae) (w 0x33a624d873099cf 0xc0445d4ceb8506 0x16cc6754ced861a 0x3643dc81f299d7))) (q (q (w 0x33be03385248f73 0x1482678ca930bc9 0x291a20bc507082e 0x1cca679c50900ce) (w 0x28c43854cf5945a 0x20f614a883c99ef 0x242a67cc82b1631 0x29da67dc93706fe)) (q (w 0x33ac4c04cfd868e 0x16344e08ac699d7 0x28e67580a299ff 0x1eb2675c3ab0075) (w 0x1e5406c47ad8732 0x1d12680c7490232 0x25a2283c5070a12 0x16cc66f40a38146)))) (q (q (q (w 0x1d8c20b87449a07 0x33c220bc76f1366 0x32243bb4cf18b6e 0x16cc28185e50a72) (w 0x228c41988290506 0x2d7c44e88a7109e 0x341e2e28b749a0b 0x1dd2684c5c50e61)) (q (w 0x34144b44d0b90ba 0x19c2914d058146 0x6142834d0d8a12 0x1d8a155c2ab0a46) (w 0x34144c04d0f8f22 0x143c023853c9a0b 0x344e0c289cc9a23 0x74268acbad1972))) (q (q (w 0x228a0d5c6450356 0x2c4a322cb5f199e 0x21b43484ccf9162 0x540d54d178ed6) (w 0x317426e85ff04ca 0x50c02285ef0ef6 0x1d843a38cd300e2 0x1e743d587c510c6)) (q (w 0xcc3b989b30efe 0xa9c65c87af0ed2 0x1f2c5d681850506 0xe541cc8cf106a2) (w 0x28b43ee8385072e 0x2d7c453884f113a 0x3d42d985e8808b 0x2d7c453884f008a))))) (q (q (q (q (w 0xa0c15387050aba 0x19a2022c7cb06a2 0x334c23d86890c0a 0x1dcc4d987490e8e) (w 0xe6414183510b6e 0x1f745168731072e 0x2d7c452889d10d6 0x1a45d681851972)) (q (w 0xa0c3e582a700c2 0x1574667804506a2 0x341466880458c8a 0x9cc37940698146) (w 0xfc287853c8357 0x324c2a788c884cb 0x205c45d447b870a 0xe54177847b189e))) (q (q (w 0x28c0228069129e 0x339c45340459a0a 0x11602288e480d3 0x2d7c23dccf51139) (w 0x191644f8b5e89bb 0x16cc39a87af915e 0x218e2a787168f8b 0x25a405180450f89)) (q (w 0x47c2d889b2808b 0x11602289808f8b 0x2eb608c804701b1 0x257c649c5ad0e61) (w 0x2d7c44e8a2d19a3 0x346655287349a0b 0x346e3e788a916bd 0x25a40228d050145)))) (q (q (q (w 0x17a40508c68808b 0x34165a98b5e8147 0x1144c04d1d8b66 0xd2c0a083d4808b) (w 0x6744e487089a3f 0x12843b249c98c72 0x1c842f28cf106a6 0x1cd41cb83990e4a)) (q (w 0x34861c28d1e99e3 0x26ca64fc289193d 0x33f2691c399072e 0xd3c5794d258506) (w 0x614154434f8506 0x180c20c844295e7 0x140c29f881b0a42 0x1dcc3a38003100a))) (q (q (w 0x28cc69187ad082e 0xe1cb83950732 0x13e07e804f00ed 0x17207ec07d014d) (w 0x108400647ad825a 0x34a606785649a4f 0x1c0a695c6c30075 0x34be14a8d2d8c26)) (q (w 0x34c626f86850db5 0x3112699c39513e9 0x34d61c28c45868e 0x44c0a184e118f9) (w 0x1c0a63ec5e90bca 0x187269bc51b052e 0x293c5af4d398bfa 0x3269ec70b1a77))))))) (q (q (q (q (q (q (w 0xd1c65045178a2e 0x1d1a69fc3851943 0x3506177834f1972 0x110a6a1c7e3108d) (w 0x155c42a4d4587fa 0x351e281853890ab 0x24fa692c2eb1a49 0x1dac3dd4d49967e)) (q (w 0x2d7c5a685e48f77 0x96c34786dc969b 0x353628685389a97 0x2b824d7c9af054d) (w 0x1f2c1534d4f85de 0x74611b81d09aa3 0x1b6a219c4331a99 0x17aa6a9c4e10946))) (q (q (w 0x12a421445eb909e 0x65c30e44a98806 0xeb46754d558c06 0xbd40a083d699d7) (w 0x356610b87229aaf 0x20cc4148ba319bd 0x357634787229ab7 0x1ff43b3435386a6)) (q (w 0xd54392441d883a 0x1ff6346872086ab 0x357e1a983550ec6 0x1c6217ac2f51a41) (w 0x1bd429c4d218c8e 0x358e21d8d618c36 0xa0c66c8d0d0005 0xe2e287c91466)))) (q (q (q (w 0x1fba6b2c3471975 0x128c23047ef99ea 0x1ccc64b84df0db6 0x33d61a78cb90b8a) (w 0x1cd26b3cb8310f9 0x35a61c28d65194a 0x359a6b5cae9129d 0x1a1c10d4d6785e2)) (q (w 0xd340c3825b03ce 0x1394012882283cf 0x25ec6b3897c8437 0x359e2ff881a84b7) (w 0x253c6b6c58712bd 0x2a6400187329adf 0x1f24665888b145a 0x2ba4178887d111a))) (q (q (w 0xbc443e888d1466 0x2f2a001c5bd1ade 0x35c66668d6f86de 0x25ec4be800312fd) (w 0x106422d400384b6 0x35ce1cb873284b7 0x35c23f7c7ef1ac9 0xc4724d658b2e)) (q (w 0x35c62a387168007 0x288c4bb8ca311fd 0x3322651c5510f02 0xe5416b82b7010e) (w 0x288c1e5828311fe 0x20430387489993 0x20cc2818cdf0ef6 0xbbc1a7876719c2))))) (q (q (q (q (w 0x24fc464894f1a62 0x15542a3897903ce 0x1f2c3ea8b7d1992 0x1cc445888b3116e) (w 0xa0c6518acd1aca 0xc022897b12fe 0x328e4198d6283cf 0xba46b44cc990b6)) (q (w 0x35d64bd892b1ad3 0x10641fc80811a25 0x29c154834f1972 0x1e2c3e5877b0a4a) (w 0x1b417782831052 0x35d21a7c0110a06 0x160447d41e783ce 0x35d66b2897887f3))) (q (q (w 0x1dec6ba86051369 0x14cc0458199032a 0x22c43ea82b718c2 0x16f41fc8395137e) (w 0x288c14185c70b8a 0xfe651188ff05ae 0x35041a788771a61 0x23244a7893f1366)) (q (w 0xd3c49f45339ae6 0x14cc45888c9129e 0x28f46b588c8869f 0x17146ba834f0f9a) (w 0x15442a385550b8e 0xfe42a88acd07f2 0x1fba1a7c97f12f6 0x249c1fcc38505d2)))) (q (q (q (w 0xb4c38b45338b7a 0x25ec2c085328fdf 0x26441fc89348a67 0x1140f3834f0a66) (w 0xbac57040038006 0xd3e51e879e83cf 0x1c2001c00311c9 0x22a21fcc0d5019e)) (q (w 0x35065af85338f82 0x21f26b9c7e30ac1 0x25ec4be82f11a76 0x1b6c0e786de90fb) (w 0x3640b58326839f 0x127c293806719a6 0x863c982830042 0xa0c64b806f0555))) (q (q (w 0x1bc64b416b9a46 0x21f643e8002992f 0x1cc2669c22504f1 0x1e3c41c4d759162) (w 0x35e645887329aef 0x23e268ac0671a29 0x24aa6bdc9251446 0x288c47d4d7d902e)) (q (w 0x288c47f4d7f924e 0x826c0c39518ca 0x352c0b540218046 0x207c1a884e50c82) (w 0x8e1cb83990ede 0x338430380670e91 0x8c24f80210a4e 0x348c41485030ef6)))))) (q (q (q (q (q (w 0x1dcc14183510f96 0x2a4c2de8399072e 0x28b467a4021839e 0x22743e5880d16fa) (w 0x19045af88a3114a 0x105a011c8c31272 0x6140338b5f150e 0x336450b82a71972)) (q (w 0xe5c1cc83510506 0x8e01185c51a36 0x84155868d192d 0x2df43ee8a2d1a96) (w 0x229444e88290f96 0x2d7c69186411146 0xbbc46188c10b8a 0x15542a385510046))) (q (q (w 0xd4414185e11b02 0x21f426e897b1a0a 0x622001c003008a 0x10dc5ba402182c6) (w 0x5ae4fd82a68047 0x23920e7c06d15d6 0x33144bf40038006 0xaae4a783850006)) (q (w 0xfb226ec5050ac9 0x29cc396452784e6 0x27ee4bf859710fb 0xe1450bcd6f1255) (w 0x894086837896eb 0x234c0a882ff07de 0x73c5ba8909126a 0xc5c17889fb068a)))) (q (q (q (w 0xe141ca837d0506 0xc02282ab12fa 0xaae2de895e839f 0x17dc1f682731795) (w 0x1cc24fdc92b06fa 0x16446bd4b758556 0x142c64e8950992f 0x252c32389530b7a)) (q (w 0x24945648a251aca 0x325e64b854711f2 0x11f4337831f0acd 0x1fbc65c8cd90e8e) (w 0x1f1c41f88691a46 0x32743bb877b0b82 0x35fc48185050bfe 0x288c4808ac91aca))) (q (q (w 0x29ec1c283950506 0x325c4fd83851256 0x285c1c283950506 0x151c5114567870a) (w 0x73c2b3897e8cdf 0x32520e7c003008a 0x73e0e7897d1a76 0x159e0308287054d)) (q (w 0x1fbe0db830503bd 0x21a615b823b0571 0x13044fdc11f1365 0x28e651c8522942f) (w 0x285a64ac351054e 0xa1440d4c978e8e 0x33161dc833a9973 0x1dba67ac6f70549))))) (q (q (q (q (w 0x346e15b88690712 0xe2c1408b931379 0x97c31f86e09727 0x8e40b281f08c7f) (w 0x1b6c514870883e3 0x34ee1a581ea8473 0x352e19e821f0685 0xadc4f5c9eb0fa5)) (q (w 0x35fe20084509af7 0x14926c0c4f908e9 0x360e281806d1056 0x1bea6c2c50513a9) (w 0x11044da4d878fb6 0x194c23b4d89887e 0x2026404845e9b17 0x14fc6c6cb870c3d))) (q (q (w 0xae404587489b1f 0x55a6c8c19d0c02 0x27c44ea4d93824e 0x22726cac5031652) (w 0x196438c4d978eee 0x366e1d4873e9b33 0x2ba46cec8270bd1 0x32ac5734d9f8282)) (q (w 0x2c7c5944da18a06 0x2bf258fc50300da 0x97c4284da38f7a 0x1b42818a3890a3) (w 0x35de6bb80a69473 0xcfa6d2c30f0e2d 0xad26d3c133025a 0x293c5714da98716)))) (q (q (q (w 0xe6c3994dab8e16 0xd6c03382a69b5b 0x6cc1d582ce9b5f 0x36ce2d48b3e9b63) (w 0x8a6dac5cd0e7d 0xcbc10240238b8a 0x1b841e785ee840b 0x2254427889316fa)) (q (w 0xf3e07c8b18865f 0xf3c1ea80f51631 0x36e624f8b229b6f 0x9e266ec38319b9) (w 0x17fc59e4dbb848a 0x36f61b4833a967b 0x1cfa6dfc7771115 0x271c15c4dc18ba6))) (q (q (w 0x3716046853c9b87 0x1f626e3c30d1421 0x1f6c15c4da39b46 0x2cb6596853e9b93) (w 0x20c15b4dcb8e16 0xd846ae4083873a 0x37361a287249abb 0x2c9a6e7c6530e35)) (q (w 0x2c9e2828ae90b7a 0x20ae036882b15d1 0x11626e8c6550621 0x1f1c3e68a990f1a) (w 0x140c0368d83054e 0x360e4518ae288b3 0x1b41538dd38f96 0x193c38c4dd586b6))))))))) (q (q (q (q (q (q (q (q (w 0xb541bf8af09baf 0x1c2c53383d495e3 0x335e1ac8cd694cf 0xada689c1871a25) (w 0xa0416a8389011a 0x376e1ad83d29bb3 0xa9415a81cb8396 0x22dc3e587d50eb6)) (q (w 0xe2c14082d51162 0x9441e34ddd86b6 0x378644f8ae29bbf 0x130430d4de38fe2) (w 0x379e10083429bcb 0x37a61ac813f14cd 0xf4a6f5c0670095 0xd5c15282118422))) (q (q (w 0xd5e1ab8cb69bdb 0x97c65bc4e30dc1 0x37c628285229bdf 0x206a6f9c4151399) (w 0x14fa146c28d0a12 0x8d41e94df59666 0x59c0af82a4846b 0x8d611d823482bf)) (q (w 0xf9a6fbc2871035 0x1fc26fcc2ff02a2 0xd6c5f14dfb913e 0x9340e14dfd84be) (w 0x38065c3853e9bff 0x1cd213dc24304f5 0x206a08bc115022e 0x193c3f74e038a06)))) (q (q (q (w 0x142c2d4853c8fdf 0x381e2de87349c0b 0x2752704c38f0ec9 0x14f2705cdd50df2) (w 0x1f45544e0d8b7a 0x38362858e0c9553 0x1c92707c24f0385 0x1f4168435f86be)) (q (w 0x142c2d485389c23 0x1cc270ac43b1c27 0x4a404b4e178b7a 0x386e32a871a9c33) (w 0x149270ec5511b9d 0x15443c04aad955a 0x194c2a887129c3f 0x388e04380a49c43))) (q (q (w 0x38961d782fd059d 0x389e17e83a3188d 0x38a629f84c10a79 0x38ae27c864908e1) (w 0x1ce2716c5b30bc9 0x27ea39cc5c7071e 0x41c0aa49fb897a 0x38c608183ec9c5f)) (q (w 0x299e17c814114cd 0x1c1a102c21f0409 0x40419f4e339b7e 0xfd46a64e35821a) (w 0x38de12e87649a9b 0xb42213c467084d 0x25a71cc73f1142 0x1c0416482cd025e))))) (q (q (q (q (w 0x38f609f85e89c77 0xad2270c4e11c59 0x228271fc28105aa 0x209c58c4e4180ae) (w 0x1d22721c06f1c7a 0x2422146c28d0516 0x391649a891f177e 0x1cfa723c2750de5)) (q (w 0x14144d64e498766 0x29cc1b5872c9c97 0xb22cbc5971796 0x33b2726c4b5021a) (w 0x2a646b04ced95d2 0x8dc3994a15942a 0x3586101867e846f 0x393e1668dff0595))) (q (q (w 0x1c5229ac6f90a69 0x394e32a8e51860a 0x395601987ab034d 0x395e23a8d7f08ed) (w 0x1c0a579c28515e5 0x70202ac05700aa 0x320c7034e599802 0x1f4c4fa4c838a16)) (q (w 0x342a72ec81b1cb7 0x101c2144e5f8512 0x398e59b87329cc3 0x1ea732c4070859) (w 0x2e2a733c5570a96 0x22cc5894e698a06 0x1a0c5cf4e6b90ba 0x1bfc17e82ca973f)))) (q (q (q (w 0x39be07383409cdb 0xf4a4e2c9c5152d 0x10342284a978426 0x18cc2ff8b8a881b) (w 0x39ce31e87069ce3 0x1b6a73ac38b13e9 0xd2c39144bd897a 0x39e65168d089cef)) (q (w 0x30d273dc2fd17b9 0x172273ec35d0d1e 0x39d22e4c751108a 0x1b41ad828113d6) (w 0x1464381484585be 0xb2c64282ce9cff 0x1a3c12e86dc990b 0x38de12c8e369d03))) (q (q (w 0x1482741c3070e31 0x140c5bd4e858832 0x1cd408e853c9d0f 0x142c2de8ae6823b) (w 0xd6c14082a69d13 0x332666488b09d17 0x337a746c5ad1541 0x382a747c8b11066)) (q (w 0x8641ec4e0b85d6 0x35fc23a4e918426 0x2d5c3994d7f9b16 0x3a5600480769d27) (w 0x30da74bc81700ed 0xebc5694c378502 0x3a6e14082b89d33 0xb22587c37f161d)))))) (q (q (q (q (q (w 0x5e40e34e9d835e 0x3a866e488609d3f 0x70229ac5351651 0x11344d34ea382f2) (w 0x3a961a58850934f 0xb22753c6411619 0x2d22754c2930772 0x3aae1ad8b4985aa)) (q (w 0x3862756c39518c1 0x131c23b4e1980a6 0x5f410244c788e6 0x33161498cc4840b) (w 0x35826d8c2fd1b61 0x18cc6114d618c26 0x31ee1fd8c7a9d5f 0x37521abc2e906ad))) (q (q (w 0xb6458f4dd585d6 0x2e4e16a8b92963f 0x32524e2c6371389 0x7240e74c958506) (w 0xa3637b828c839f 0x1682758c5050ac1 0x1b3a2cec59d0052 0x2c7a2d0c6cd0072)) (q (w 0xb7c73a46cd8502 0xe39780028d9f 0x2cf258fc5051929 0x1bd46444b3d8c6a) (w 0x3256127803a9913 0x78a73ac01903c1 0xf045da4eb38032 0x3ad60978a02976b)))) (q (q (q (w 0x2924f5c9eb13e9 0x1b40a089f50f12 0x1e2616a8281010e 0x325275bc2510da1) (w 0x1f6c5b84eb98262 0x2ebc37d8441087e 0x5dc0e14ebb8a06 0x3afe1828ebd8686)) (q (w 0x312760c10906f5 0x55c0ac81030032 0x3b0e0d982c882b3 0x36760a08d9d13a9) (w 0x1692762cd0b1695 0xddc2bd81010962 0x131425384fe9d8f 0x1316363803a894f))) (q (q (w 0x3b2616f837f1a3d 0x1692765c05301d1 0x4040744ecd804e 0x4bc1e14ecf8af6) (w 0x3b4e6cb87209da3 0xb545824ed58a06 0x3b6625584969daf 0x362c23a8401159d)) (q (w 0x373c186830b0036 0x3b6e32984f90aa2 0xea76ecaa50e6d 0x134453e4edf8b96) (w 0x206c457873a89a3 0x2de45528e769dc3 0x35fc0eb801a9dc7 0x6ee0dd803a83af))))) (q (q (q (q (w 0xfc26bfc12f00b9 0xecc5974ee584e6 0x3b9e32b86f2965f 0x1ec22adc0190ab5) (w 0x17ea774c88d113e 0x9741e94eeb82a2 0x136c36d435d86ba 0x39d632b8e749ddb)) (q (w 0x3bbe12881330075 0x3b2a778c183045d 0x2404b4ecb8252 0x194066804a9de7) (w 0x1eb2025c7470e8a 0x19637f86fd0262 0x10ec7578b870a81 0x1eb61858e1a819b))) (q (q (w 0x2e1e0ce863b0c3d 0x386e1bf82e116e1 0x2dca77ac0990269 0x164c0164b738b66) (w 0x93c0e04ef78b1e 0x3bee37f8ef98c5a 0x3b2a614c1331851 0x2f8436d4efd8202)) (q (w 0x3bfe4cd870697c3 0x3ad61668eb50c59 0x6a780cee91571 0x1934238846d0aae) (w 0x222c5168b129e07 0x37ec73b4f058e0e 0x3ba677487089e0f 0x13f62fd84af09f9)))) (q (q (q (w 0x24c2774c2e11dd1 0xb42784c9930716 0xa141ab4f0b992a 0x1cfa786c7450e8e) (w 0x175c01d4f0f8b4e 0x159e17585669e23 0x2692789c229031d 0x3c5614182ed1b7e)) (q (w 0x3c5e2c485850059 0xcf40fe80df0059 0x36fc3854f198676 0x18e44bb4dbf8a06) (w 0x7e419d4f1b91ca 0x3ac016812b06d6 0x84610a82109e3b 0xb2210ac219152d))) (q (q (w 0xdac5e64a978746 0xd9c1b2802c9e3f 0x3c8e110872c9e43 0xec6e0c3b31b81) (w 0x3c9e35e86bb1e4b 0x18b2794c6bb0075 0x97c6ab4f2b9932 0x164e2c986969aaf)) (q (w 0x82234bc64d0e29 0x282c4d14209843e 0xebc7128ad30126 0x37844574ad3836e) (w 0x245a796c7331c4b 0x3cbe1a28347150a 0x32798c54b14dd 0x23d2799ce3b035e))))))) (q (q (q (q (q (q (w 0x22ea79ac2f905ce 0x3cd679a88bf05c2 0x19642a583050e31 0x30961b58c249e6f) (w 0x3ce618383050035 0x1f543bd860116e1 0x3cb61c58f2c9e77 0xb3253fca7f1505)) (q (w 0x1af47944f3d836e 0x140c59687069e7f 0x96e6dc825a965b 0xfa41f5826f1819) (w 0x1a541034c0d8616 0xcf411f829904f2 0x89c01681011c6a 0x16040754f41896a))) (q (q (w 0xcec5f681210536 0xc340168221067e 0x3d041f683e9020e 0x140c5d74f41896a) (w 0x3d16365803a9e87 0x227c3904f478d92 0x2f8e12f8be29e93 0x11ba3d2c7a50ecd)) (q (w 0x13547774f4b8996 0x3d3675a8e7a9ddf 0x3d3e1398bf907d9 0xea7a8c3a30679) (w 0x24d27a9c3b5076e 0x3d56036890d163e 0xf047abc093059d 0x268a7adc3031eb3)))) (q (q (q (w 0x1da7aec651088e 0xea7afc52f1102 0x3c6c3874f618782 0x3d963c880d69ec7) (w 0x1cfa7b3c5330649 0x190c4724f69976a 0x3dae3418dfc8c87 0x11c27b6c06d1175)) (q (w 0xbdc65d4f6f86ee 0x20ee067883a85ef 0x14d2561c4f91585 0x55229ac8310fa6) (w 0x3941f483ed05fe 0x16342c087ed0746 0x78265dc9e106de 0xfba7b8c2750c96))) (q (q (w 0x3dd61348f738756 0x1872762c5ff1d89 0xe4c4d94f778336 0xac1bc43918722) (w 0x14c04e43798052 0x4a41a143938252 0x30dc4684f79825e 0x1f4c4468707120e)) (q (w 0x272614089c89ef7 0x240c4808bc511f9 0x26027bec8f7120a 0x16cc4b44f7f8e6a) (w 0x1c0a7c1c9811f03 0x2ad439a4f858c1e 0x18bc55ac98112fa 0x2ad27c3c5a706fa))))) (q (q (q (q (w 0x3e261be862f1f06 0x256a7c5c5b312e1 0x25da7c6c7311646 0x6027c7c9790bfe) (w 0x16cc4b741c5838a 0x16cc4b94f919326 0x3abc49f4f939332 0x22c442d897912ee)) (q (w 0x3e564bd89810e62 0x29ac7cbc70712f9 0xdf44c087331162 0x2dec4ad4f998c5e) (w 0x319c3874b7b932e 0x235e46b87089f37 0x24fa55ac5a71569 0x3e764bc89771846))) (q (q (w 0x140c4884f9f90b6 0x254c2ff89509f43 0x3e9628189549f47 0x314063810300f1) (w 0x2ab655687068207 0x2a427d3c1790e05 0x3eae48a8fa98506 0x2c2e4c48b0b1291)) (q (w 0x24527d6c045123d 0xd2c60d4faf808a 0x25e44bf892b12f6 0x32ca7d8c89f122a) (w 0x25e447f8733166e 0xea59bc8e512ee 0x7fc0c04fb3877a 0x3ede1a889149f6b)))) (q (q (q (w 0x22144bf4fb98e46 0xbd665282f49f77 0x3327dec25f1255 0x234c48480cd810e) (w 0x251c4c689871322 0x3f0614c8f849f7f 0x24aa7e1c35b1869 0x227c3918fc586b6)) (q (w 0x12b42174fc7915e 0x2214391446588ca 0x3d0e21d8f429f93 0x24ca7e5c6591f5d) (w 0x3f364ce890705aa 0x23227e7c0e70019 0x23fc4bc8977019a 0x3e727e8c97b127e))) (q (q (w 0x3f4e383889310ba 0x14c04b4fd592fa 0x3f66200844c9faf 0x25a446482f50e6d) (w 0x2454495898111ca 0x3f6e16d88fe85eb 0x23944b48ea712f5 0x32753cb7d127e)) (q (w 0xe41e14fdd8806 0xa0c1a383249fbf 0x24b475789309fc3 0x2ca445e4fe39246) (w 0x22c47bf4fe59f42 0x194c32686d49eff 0x40409580e89fcf 0x3fae390897e9fd3)))))) (q (q (q (q (q (w 0x20a45914fed913e 0x146439e857a9fdf 0x26027f8c0091fd2 0x1c8444e8a2d0e66) (w 0x26527facfbb1fe7 0x1c5a7fbc9591d0e 0x15ea7fcc5fb07c2 0x3ff60048ffb9fd2)) (q (w 0x3ffe567851906ee 0x40063908d191301 0x2ad43298ff512fd 0xdf43178ff11ffe) (w 0x12c42178acf06ee 0x253c743897c956b 0x17545da8b809fe3 0x3fd628c800b0012))) (q (q (w 0x288c1e44f879f0e 0x400e2ef8039078a 0x15ec0998ff51f0e 0x119c7f48ab50b02) (w 0x399421780090a32 0x2ad62588377159e 0xdc09587a10af5 0x3fb27fac03b1f0f)) (q (w 0x401655b8fed9f76 0x18bc35d900792fa 0x15ec02d80e8a013 0x3fd4804864d099e) (w 0x1624258842904a2 0x2ad42898f870b0e 0x242018ffa9feb 0x3fd655a85131fea)))) (q (q (q (w 0x23ba804c0c10621 0x24d44c3899103d6 0x3fd2805c91f1212 0xe41e44ff58e7a) (w 0x2ad42be8f88a01b 0x1740064f899fea 0x12a47fe8428a01f 0x12c455a8ffd8a26)) (q (w 0x2ad42be8f891f96 0x40044bf50119fea 0x400c7c450019f76 0x14a47fa90110266) (w 0x10ba55acab50afa 0x24aa7c4c4b11ffa 0x228c7fac9150f62 0x319c44389329ffb))) (q (q (w 0xf041df8770910f 0x1c9444f8f7aa007 0xd6c5334f7b86a2 0x244c48688bd123a) (w 0xd1c533491d9ef6 0x25cc49a899511a6 0x494060891d123e 0xdf412883c31da2)) (q (w 0x402a48ec5870afa 0x4948044a67868e 0x9441e18ed10e2e 0x18bc801891d0cb2) (w 0xecc1d88770923b 0x11a4233891d1ef7 0x2ad47c48fff0a5a 0x3414b805c923b))))) (q (q (q (q (w 0x402e697812f0256 0x404632b857d1f5d 0x7ec01d86131879 0x18743998988987b) (w 0x224c445885d145a 0x19fc0c985fd1f2e 0xfc4114821f03b2 0xbf476580c517da)) (q (w 0x124432e857b04de 0x9441e2803b0d82 0xb32809c37d0c5e 0xc046ff857b1d96) (w 0xf1461e8491107a 0x196432682511fce 0x24526ffd00b2026 0x223444f900b96be))) (q (q (w 0x24245578998a027 0x28b4809891f12e6 0x161c3178f971116 0x40446ff8fcb0afa) (w 0x14b478b8421123a 0x3ffc289857d0b12 0x2ad47c4846708d2 0x2ad60998bf0923b)) (q (w 0x2c8a48eceef1239 0xf842fd4ab19562 0x261c757899087c3 0x22f26ffc98d128e) (w 0xdc8064f89810e 0x2444001895a9fff 0x40462c1802ca01b 0x256c49b8d9d11a9)))) (q (q (q (w 0x114490501592ea 0x242498ffaa02f 0x14a42134ffb8a32 0x406626a86d4884f) (w 0x8ba80dcab51ff5 0x2412195c3330656 0x1b5280ec9030d06 0x7f480fc67f0922)) (q (w 0x2724472502184a2 0x2e5a4e4c8ff12ee 0x241c49988d1010e 0xc4c06488871392) (w 0x221e324865712fe 0x18bc4438771200d 0xef41d483bb06fa 0x12c421484690772))) (q (q (w 0x55c2c3852d084e 0x24741d48589077a 0x632213cacf0afa 0x109c7cc48878532) (w 0x23460998f86884f 0x25fa4e4c6570851 0xef47944f879fe6 0x24747cc90238776)) (q (w 0x40960fe867e9f33 0x1c22813cae31255 0xeec56050299fb6 0x104c3178ff0a057) (w 0xcdc55a857aa05b 0x100c28c867f04a2 0x1c844b94ab5880e 0x1c1c44685b3113e)))))))) (q (q (q (q (q (q (q (w 0x40ac800898112fa 0x161c2108fbb0cb6 0x18bc7cc902d0afa 0x146455a88d106fa) (w 0x8ba213c91d084e 0x10a2124c2490486 0xcb42bd4f998ca6 0x7e44fe822f0baa)) (q (w 0xcae19587030c2a 0xcac4438b950e05 0xcae1dd83a904fa 0x18567dd837d1f0d) (w 0x2294435866912f1 0x25fc23c87211f1e 0x19347dd86150656 0x144c2c38f170cb2))) (q (q (w 0x3e6448e842d0852 0x15ea195c4b1084e 0xef43b84479866a 0x2a2c00646158776) (w 0x221e1288fe709aa 0x25fc545ce931301 0x221c2ba8341068a 0x185481086ff0c26)) (q (w 0x161c78b864d03fa 0xdf421684290a26 0x12c42138f99123a 0x135423c432b8656) (w 0x100c128803b0e06 0x2ad428c88d1080e 0x24aa195c91d0656 0x245447f842786fe)))) (q (q (q (w 0x221e35e89ec88f3 0x2ad6195891d8e7e 0x2b3a5cac57d159d 0x12c42144e938b0e) (w 0x319663289149f0f 0x3e1c32b8b951f5d 0xe5448a4ab5956a 0x2e144be4fe791fe)) (q (w 0x40062d3862f1302 0xea815c39511f1 0x40be164800d0372 0x24a2818c32b0e7d) (w 0x32fa819c9371626 0x7ec33f503598ce 0xe2c47950378c26 0x1b2c4f65039921a))) (q (q (w 0x2ad43179006a077 0x3b7e2e78edea07b 0xfa281fc4cf0f41 0xc0c7eb504184d2) (w 0x3f5e0d982c905a2 0x223444f8fb912fd 0xea7dccfbb0e0e 0x1afc7d74fd79fae)) (q (w 0x410e81e8ab50cba 0x24aa822c6511f0d 0x411e48a88ff1dd2 0x223444f900b12fd) (w 0x404e8098706a017 0x602824c0350da9 0x3c144cc504b8316 0x18bc4be901312e6))))) (q (q (q (q (w 0x175c262504da062 0x23fc16d82a6a09f 0x6b60d68180a0a3 0x40f4362904f2099) (w 0x413e362904ea07b 0x6b60fb81ad0019 0x28b40fbc7311301 0x299282ac88b20a7)) (q (w 0x410c822904d207a 0xdc8244ab5956a 0x410e4df88fea07b 0x41264c09045922a) (w 0x92c33f504d945a 0x415682a8706a0af 0x2ad67498b951569 0x23ca82cc37f1249))) (q (q (w 0x140c5944fe59fca 0x5ae0b58708a0b7 0x206a82ec08b1b11 0x418647f905f8512) (w 0x1b747decfbd11c9 0x416682c88f8a0c7 0xfa41f6830917d9 0x419e0368aaca0cb)) (q (w 0x24e2718c1091c61 0x231a834c95115ce 0x6e4168506b810e 0x2b9c480506d8e02) (w 0x10ec5c3506f91ee 0x3ee07f80faa0e3 0x230c46f8cb51249 0x1b8410986daa0e7)))) (q (q (q (w 0xec836800c8427 0x41d659e88b8a0db 0x232a83bcb291199 0x325416750799652) (w 0x2e3e07f8b8ea0f7 0x8ba83ec5b31225 0x2c4c489426784ce 0x256a83fd03316f2)) (q (w 0x3e2c4cb50818a06 0x2dee8408b7a9f17 0x2482585c85d1615 0x14c0064cfb99f6) (w 0x4216001891aa107 0xfba843c6830db9 0x2c2c3ba46f18de2 0x4204144819d0bfe))) (q (q (w 0x263c4c488f11216 0x24c01d4b0b9242 0x370e6e18824a113 0x24925e0c19d1781) (w 0x2a945bc508b9d0e 0x3b743d8508d8f62 0x299e53389348f63 0x228a76ec8750db9)) (q (w 0x253c4bf8ff51fde 0xfb41868154a11f 0xde42eb8dbb07d2 0x194c32c908f0e7e) (w 0x10b421580290056 0xcac55a8db50826 0x23cc066891886f3 0x9f411740cd917a)))))) (q (q (q (q (q (w 0x423e81f86c70cf6 0x243c48b80cd1235 0x24ac69d88fe819b 0x5cc3814d3b91ca) (w 0x423c0c6903f0cee 0x20f433c8702a11f 0x40dc13e818d045e 0x37f449550918d8e)) (q (w 0x34ec8488fbb11ca 0xdd44bb897b0c5e 0x144c78b908f122a 0xcac1bc891d06ea) (w 0xde64bf8ab50cb2 0x13144bc8cb311c9 0x2d7c451885b11fe 0x17544bf891512ee))) (q (q (w 0x1c5c180873f0bae 0x3e1c233865906f2 0xde61958ab50c5e 0x3a4c1bc864d1f0d) (w 0x2d6c5b44379956a 0x37f6001891496b7 0x194c1bc908f9302 0x15f455a842b0cb2)) (q (w 0x6fe0df82c88857 0x10ac1bc8fcb1569 0x26047c08f948857 0x10ae2158f86956b) (w 0x1b522eec0390bb9 0x35840064f95a0ae 0x3ed67da803a9f97 0x1b4a848d03512f9)))) (q (q (q (w 0x3fb476e5093806a 0x25ec472892b04be 0x7e40064edd9f76 0x425e1c5892aa12b) (w 0xe2c59b509991fe 0xd0a59bc8ff1256 0xd6c60d509b8406 0x3c267848904a13b)) (q (w 0x206c84fc28111fd 0x428e384888d2143 0x2d9e3418b671835 0x260260dc2811679) (w 0x7e40c050a5966e 0x183c0dd8fb4a14f 0x2ffc39841bb8532 0x42a614d870297ff))) (q (q (w 0x414c44e50ab801a 0x426e14c909aa0a7 0x1c0a5f9c29917e5 0x35d2856c67f0672) (w 0x2e740e24d759f3e 0x23fc5a088e4838b 0x25a2857c9771f3f 0x42c64c08f9d1cd6)) (q (w 0x25544828d95119d 0x2fc635c8bf0a167 0x22fa85ac50315cd 0x2a8447f50b7a0b6) (w 0x7d413350b99256 0x3eba85dc36504cf 0x1ae401d50bd8c96 0x109e2138914a17f))))) (q (q (q (q (w 0x2be647c8af91185 0x24fc4a78f4312ed 0x3a5e7188e96a183 0xfb25abcb570e61) (w 0x8fc1f450c384da 0x4274495423f8676 0x227c4bf897b12f2 0x43162d381f7115e)) (q (w 0x2e24863c43b127d 0x3f8e7f1892ea193 0x1b4a865c5cf0075 0x2d6448950cd89aa) (w 0x405c0229085121e 0x36ec1f650859f76 0x421631790849b77 0x433e14c81f90685))) (q (q (w 0x276686789d91a95 0x12c4216856f1e2e 0x265a868c32b0856 0x29ac51687070e62) (w 0x265e7fa88a3113a 0x266449a82ed197d 0xfb44cbc997132a 0x49c2d3832b0c5e)) (q (w 0x3c5c10e821f03fa 0xec2eb858713a6 0x15b4203905709aa 0x213c59f50d3a1a2) (w 0x1c1c5918956a1ab 0x1cc4458882914d6 0x434c2eb85a716f6 0x18bc26a90570076)))) (q (q (q (w 0x4344203856d0826 0x227c7fa897e92af 0x221c8004b7b911a 0x255c3178587200e) (w 0x332448b4957a05a 0x405c022907f121e 0x244c3d889289993 0x2f04491500192e6)) (q (w 0x243c46e894111ee 0x49c1f68cc8a1a3 0x1bac0fe821f0bbe 0xcac31789d309aa) (w 0x19547cc86470b4e 0x194c217857d1e2e 0x3d3a664c9570962 0x260459b8f21102e))) (q (q (w 0x18bc6648faf173a 0x3984323856b0656 0x15f478b85890caa 0x255c2588653085e) (w 0x27642154cc9910e 0x1cc47f688ae9e9f 0x101c76f90571302 0x33242b685a7172a)) (q (w 0x15bc1958f4ea1a7 0x434c6648a649e9f 0x251c59f899094cb 0x22d4427900105ea) (w 0xfb417ac98120fe 0x177c09881270182 0x13540fe821f043a 0x33242d3832b13a6))))))) (q (q (q (q (q (q (w 0x193c00f852d0a52 0x3d3c210895714ca 0x332486690d31e2e 0x4062532d0d30bba) (w 0x29947a7c42f0c9a 0x255c25890d30bba 0x17747a74a659992 0x12c453285810b0e)) (q (w 0x30a532ccc912ae 0x3c846c98fd1061e 0x197c01d81f5067e 0xa6c14988910b4e) (w 0x10844ed48919a96 0x352c37f90251122 0x25a459f897a9123 0x3fb44248f4f927e))) (q (q (w 0xec36385a72003 0x12c444883790842 0xcac6da856f0ada 0x14a44ab85d70baa) (w 0x299478b852d0b12 0x1afc80048919992 0x33242d388910c9a 0x299419589571b6a)) (q (w 0x36ec82b8edc9123 0x399421786590076 0x16940138107021a 0x15b4258862f1122) (w 0xcac4ab8db51992 0x224653285d70baa 0x253c5918503069d 0x40ec381827f1f1e)))) (q (q (q (w 0x87c1bc89d3080e 0x27842c3872d06d6 0x15ac2098a651122 0x15ae790833e86f3) (w 0x10ba448c4b1085d 0x193421749578ca6 0x9cc790822e94cb 0x19fc2ba89d89993)) (q (w 0x63466449d99e2e 0x36ee79081fd17e6 0xcf419d80e72129 0xcac2158f2113b6) (w 0x419276ecf170962 0x3f5413989d3043e 0x100c210857b0cc2 0xde4195862f1dba))) (q (q (w 0x3b762be8f170a26 0x1bfc3098fcf1a95 0x276678b81fd13b2 0x433c6a5829b1fb9) (w 0x3e0484850018af6 0x12c431789c91302 0x26624e4cedd0afa 0x227c5168ff520fe)) (q (w 0x3e2c383888d1116 0xd2c4904997932e 0x100c8128996a033 0x27242108fd5080e) (w 0x15f478b862f1dba 0x276480349c98b0e 0x272432d84210856 0x27262c3832b0c5e))))) (q (q (q (q (w 0x27264e483792061 0x405c7fa8aa520fd 0xc9c4904aa59f5a 0x227451687dd20fe) (w 0x406481947dd8e4a 0x227c7fa4edda0fe 0x1f7476e88af1f5b 0x4841f68aa48fbb)) (q (w 0x1ac4375821f0076 0xcac4e99057204a 0x3e642be85871e2e 0x15ec25886551cc2) (w 0x194c254851306f2 0xc345f64aa59392 0x9cc79083ed07d2 0x2a947d78b9d214a))) (q (q (w 0x144c195862f0af6 0x3984254857d1e2e 0xde425886530caa 0x7f44e949c99392) (w 0x1cc24eccf1713b2 0x26047f688af1f06 0x161c19589d9154b 0x42c24ecc57d1392)) (q (w 0x15ec07480371f2a 0x2420184070842 0x144c31789d90856 0xde42be89c90b12) (w 0x27261bc832b0e7e 0x276638085731a95 0x160c2fb85270059 0x313e6278cfa8a4f)))) (q (q (q (w 0x168276ec9c92059 0x3b1c2c1802d204a 0x1464732837706f2 0x12c476e8957085a) (w 0x4842fd49579392 0x3b1c2bd858301d2 0x119c232837706f2 0x10bc21685190012)) (q (w 0x11964ab89c90962 0xcac2328db51d8d 0x2724216851906f2 0x2e7485244658962) (w 0x2784732862f204a 0x1194563865906ee 0x10bc21685191dba 0x16047d789c90962))) (q (q (w 0x2724258842f0cb2 0xcac39f84651dba 0x3eec5b7446586f2 0xb4812897d08cf) (w 0x14647638ff70b06 0x3994217842d0c92 0xde4209862f06ee 0x42e2216c4b108ca)) (q (w 0x222c51689579f02 0x377455149c98e0e 0x26544b88933120e 0x2812476c9c911da) (w 0x6344768f2104ce 0x3e1c730800b173a 0x18bc324864b1302 0x1194258857d1e2e)))))) (q (q (q (q (q (w 0x144c1bc857b01ca 0x40948034267885a 0x101c62c48ed8c5e 0x15ec073826711da) (w 0x144c23283791e2e 0x15d48004267885a 0x10b42898f1704ce 0x401a133c3790656)) (q (w 0x18bc816857d217a 0x15f41f68996880f 0x274c10f821d205a 0x3a40168121080e) (w 0x1464201857b0202 0x18bc133842b0012 0x11941bc84b10656 0x99c2c3902c84cf))) (q (q (w 0xec072857a84cf 0x1cfc13344078a32 0x2292133c32b06f2 0x42b47dd8feb1d4e) (w 0x15f42c3864f0c8e 0x398425483790af6 0x12c453285130c9a 0x4212215c46504ce)) (q (w 0x10b6323864f0c9a 0xfb417a87dd1f25 0x274c0f2821f043a 0x3c5c323832b085a) (w 0x9fc065857d0b0e 0x4840608e610e06 0x14a4214800901d2 0x15ec2158ecb0a5a)))) (q (q (q (w 0x162428984a906f2 0x193c00f84b114ca 0x1cfc23282670c9a 0xdea10fc3790656) (w 0x28c47cd42678452 0xcae0158ecc85eb 0x1c921bccd4b1e2d 0xe94861442986c2)) (q (w 0x10b62bf90108857 0x429a232c50316d9 0x32296c3651802 0x12ac2d247dd9376) (w 0x15ec78b842d021a 0x23b60738d4b067a 0x39ba499caa70e65 0x12342bd49978536))) (q (q (w 0x104400649bb866a 0x28166098ae29393 0x3c84553c2931ea1 0x117c24f84e896df) (w 0x66c0e8445d88ba 0xd44141832283a3 0x304e0bb8e0e89d3 0xe5c1cc86031ca9)) (q (w 0x21745188a950c42 0x11721cbc43b1126 0x407a1ccc7511046 0x6e67078c130372) (w 0x130443b885b1695 0x180430d445d897a 0x3166048800c9827 0x268272ac34b17c5))))) (q (q (q (q (w 0x3622737c8a314d6 0x14c440d8167050e 0x2d2c81a823b023e 0x224c42e888d18a2) (w 0xbd47c789771f36 0x3e7a17ac62f12f2 0x235c449885d1f1e 0x73c3f448d792ee)) (q (w 0x3ddc39984c1023e 0x222c42e8a2d1696 0xbc43848cbf1126 0x235c1578f8f11ca) (w 0xf2c317897912ee 0xa0440d42f585ea 0x33042838df691af 0x1ccc260811f142e))) (q (q (w 0x222c516888d197e 0x21746aa861b0c3a 0x130617887091126 0x1c926fbc1511585) (w 0x171c4d98747079e 0x38261af8e089d4f 0x186c0cd843f0981 0x1c1c449885d0c3a)) (q (w 0x36bc1cf44c1929e 0x1dcc3f58d910e92 0x1bdc0e7811f0066 0x37aa6d7c6030c02) (w 0x3b2e3c8874301b6 0x3b2c3af8ae90029 0x66c0e886210a6e 0x73c08f8d091b5e)))) (q (q (q (w 0xbc4229855d0e66 0x1d5c3e48a33112e 0x222c4e3889310ba 0x180c30086f70dea) (w 0x1c1c446889f1842 0x253c31784c10c5e 0x128c390401592fe 0x253c7538ff103a3)) (q (w 0x52260c89f1466 0x18bc383888b145a 0x1d5e2c08f80802b 0x19844bb88e5002a) (w 0x223444f835e802b 0x3a9e4e9800c9b5f 0x2e12421c6111085 0x5600a8ecb8c5e))) (q (q (w 0x3622766c0730019 0x409c4bf4edd8522 0x1c244468f51913e 0x3e5631788e505e2) (w 0x1ccc1be8dbb1e2d 0x11448a85851f2a 0x28b417a80150afa 0x239417887091116)) (q (w 0x36ee00a85870c5e 0x546dd86991e2d 0xe9c01d401585ea 0xe3470442f5874a) (w 0x23b26ddc8a31af2 0x122c7904e098536 0x25f2245cd6117e6 0x15c48124015802a)))))))))) (q (q (q (q (q (q (w 0x1acc2034f958dfa 0xea7ccc4930d62 0x23b614d88ed1afe 0x33244cb818b0019) (w 0x2b8c392892b068a 0x15fc2168f9903fa 0x3e04446889f12fe 0x542d3862f0e0e)) (q (w 0x25fc34087209993 0x3324383888d113e 0x5441f84cc98c5e 0xe541cb4d7f8612) (w 0x18bc38385c51462 0x195c49f89770392 0x3f4c6648915002a 0x25f400a86570c5e))) (q (q (w 0x222c54c90b4872f 0x25dc49f894f0e0e 0x3c667908f189993 0x222a7ccc2930746) (w 0x10ec7eac707142a 0xe5e1cb8eca9fef 0x25f274ec2951d39 0xa0c4894397872e)) (q (w 0xd1c17683d29d97 0x1d5e3ab8396a003 0x195c31785871991 0x25f43ab8397002a) (w 0x20540f88482802b 0xe941f641f18f6a 0x7d419d43979e42 0x1ed61b2842c8eaf)))) (q (q (q (w 0x3352664c2830eed 0xa641a04cd58266 0xc9c1c180d8a00f 0xa6485343838646) (w 0x40663e48b48a023 0x130200ac0151301 0x3a043988733071a 0x222c5be8a2d1cf2)) (q (w 0x24ac383888d1126 0x25f4317897b12fe 0x2e12260c57d002a 0x18bc2608b859f02) (w 0xb6c57b44c192fa 0x146428d8f329d03 0x407e2c180789e67 0x324063804d0afa))) (q (q (w 0xc242a9801902a2 0x35ae5198d6a809b 0x15f41798709111a 0x1304317804d1192) (w 0x5432e865b12fa 0x26044be862f170a 0x136176892c802b 0x1306114822503b1)) (q (w 0xfa232dcc8f1935 0x1cb264dc9e104de 0x265a816c58b13ba 0xe245b8503183fa) (w 0x16344e0503385c2 0x41967c08730a06b 0x25f42c0862f1709 0x28b48324015802a))))) (q (q (q (q (w 0x31f663e8cde970b 0x1cfa00ac0151301 0x41fe36290659e22 0x3e6a421c5191085) (w 0x19f44cb4f9b96f6 0x98a33ec6fd01ce 0xfba534c0d914d2 0x1abc00a50858612)) (q (w 0x24ac5e088fea123 0x3eb4446509591ca 0x3d82852c62f0e0e 0x42b639f90a78d7a) (w 0x2eca852d0a512fd 0x1aec85650b9976a 0x2c2078b80a15b 0x125c861c009217b))) (q (q (w 0xec09583c10af6 0x42e43bb50d38b16 0x1cfc35e90d30a02 0x42447c7888b0d76) (w 0x54852862f0e0e 0x243c7d08ae6a173 0x140c66450d3922e 0x42d44a750d79272)) (q (w 0x434c86b90d992ee 0x42447c790b90b4e 0x18bc383888b1532 0x253a85cd0a50b0e) (w 0x319c48a82831b7e 0x42e432b85871f1e 0x24aa633d0a52122 0x15bc1bc50a59bc2)))) (q (q (q (w 0x434e86c893ea173 0x319c86bd0230e7d 0x319e00a8887002a 0x3e7a86dd09112f1) (w 0x221c449885d158a 0x2174611893f0cae 0x437631787071126 0x308e449885d1845)) (q (w 0x25da86fc3b31e7d 0x42447c790db21ba 0x319e4be801518ce 0x15ea848c29b2171) (w 0x146c70450db8956 0x43761de800d1c13 0x43865e087d7170d 0x2ba44ac50e38876))) (q (q (w 0x140c1448776a1cb 0x439e48f89591212 0x2412874c26f07cd 0x380a875cfa520be) (w 0xd2c4954e038512 0xa2470d50ed922a 0xecc1e090469c37 0x18bc23350ef8076)) (q (w 0x119c36290ee88cf 0x54317873f04a2 0x1cfa233c97f18ce 0x17fc33450ef965e) (w 0x36243e28538a1e3 0x1f1630086030e8a 0x1b42879c5ff1991 0x272287ac037006a)))))) (q (q (q (q (w 0x24c24e4c4d3099e 0xbb449550f7868e 0x23e44ea88baa1f3 0x8cc08887b8a1f7) (w 0x24ac3dcc3d307aa 0x5ac0b0804101e2 0x11e41928323054a 0x3da45d98fcd122a)) (q (w 0x225c3e487df0eb6 0x33343838345111a 0x1b14331862f0aba 0x2784105858d002a) (w 0x343c5d650fd88ce 0x1b1c5dd90fc975b 0x15ea87ec0150d8a 0xdc004848d01d2))) (q (q (w 0x3f7e01b8fde81d3 0x332487fc503129d 0x1c1c4458f8f122a 0x119c31785872203) (w 0x418448a4467a1fa 0x43f64fa88cca0c3 0x22fa881c4cf092d 0x262a882c9251686)) (q (w 0x43ce4c28fa521e6 0xd2c73b837f1ecd 0x19c6bd4f678512 0x119c4be4d7b8116) (w 0x15c434e903688cf 0x824791510793c2 0x23a104c1af2096 0x1e0c06c868f1ece)))) (q (q (q (w 0x1d243a287950ece 0x2ba403787770c06 0x228c414889d0506 0xfc281834b0e4a) (w 0x442630087489e47 0x2e1a77ecefd0af5 0x524469510b9a16 0x1c3416982e707de)) (q (w 0xec597885d1126 0x4342886c6bb152a 0x438c484510f952a 0x247c4a388ef126a) (w 0x1f5442d910ea1c7 0x25dc7c790e31ffa 0x1af401d83c10766 0x194c317873f0d76))) (q (q (w 0x21627fec4670caa 0x3e7428190e3991e 0x18bc7c7894f122a 0x119c7ff866f0ca6) (w 0x398c54a510f9ffa 0x140c72f8cb2a223 0x250c49c890f11ee 0x3e3c585911111ba)) (w 0xdf467589771cbf 0x19547fe857d221e 0x443e31784670ca6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,131952670662715),(2,224854557343762),(10,1144050660432199899),(16,1315105519970877477),(17,69824491937865),(18,224855228514332),(25,222656339492894),(34,139653010489403),(37,589434359556566214159681816629811368706070),(38,1035933475532488761),(39,10403119253),(42,15167840403),(45,128658296758419),(50,1022439721631121555),(52,209463475421216),(65,93696436745360302324047897),(81,106398090135934631716003861),(85,84627500849882925092773908),(92,65591974179868388673921171),(102,4868357730335400622956250915389498),(112,873801142920011931),(116,67103463608385938268831900),(123,1585320401457094685),(125,869299194036461723),(126,10330856755609085313032),(129,65289816507423682427240584),(139,210015244001311),(142,14094852773211955413023),(145,869298093987979415),(157,1261043631738003478),(172,4543794602070552273357612181078166),(175,1387141674337361955),(181,4464580473188065361940),(182,139103993241793),(213,8892393620597372362925),(214,4766925864395369621936667918368914),(220,42207857228854686786719678551595221159),(221,8523323606392395554974),(223,8523251547150365376687),(226,38219889223378096973251574478927069347),(229,792319406472862316645365112869),(231,9372062951975256809513),(232,208915598516293),(235,338961285152716275955120182048623160598680),(243,11363577191111565131801),(245,34155954726159423440871465),(248,65305667790159304571510178310860931111),(251,25637666910),(258,103915862737067),(260,42041582010150338531376133829685485731),(264,11806208975238511042597),(265,1657386792259289133),(266,11806407135271785529389),(269,29017208394613598349262876),(271,129758010237125),(282,11806208974138999431207),(283,210015244132399),(284,4464621031976212234296),(286,15975159617400802197542),(287,58337681405933413941526703),(292,8707723493685574607012),(299,13577312602188096593961),(301,102770796199776928974577734),(306,188022796754963),(307,1135012671898558620),(317,1080969476504428716),(326,15386372533259505950771),(341,14630772831),(378,113262651236539),(379,96718530190178667869995049),(405,138553499222189),(407,113945427931267151004442687),(423,187473309876274),(425,1711436585461309485),(426,208915598368797),(427,1387144422713827369),(430,96718677764131257546375213),(431,208915598417949),(440,139101912703165),(442,138551351550138),(443,14228742341),(444,8080633275471568978074),(449,52177918696915032112346196160568066066),(456,1765453939111059511),(457,12215083159),(459,7527140879617729355936),(460,54500619714577705045194296600331272200),(487,186922681475101),(496,68010268680583499793031353),(508,83419239239165634297397269),(515,67103463590368790980288686),(518,126459072594119),(523,6896229738623997239905925789351954),(526,3099395315892465532956),(531,105565599031351),(532,25502392365),(533,8892199941622730186912),(534,15101288620),(537,188022797180995),(555,2804229396314603143186),(556,25692367161692398880497686),(558,34156139382775537094877263),(560,99135754491495030840434713),(562,1540287703114391574),(563,9150634525731852083386),(572,105565600006207),(573,25569517630),(577,896368328770778159954463834154),(581,71335294313372198815359139),(589,1724931989905776690),(594,15200603549482059644996),(595,131956429430987),(596,13624737989),(606,13577312604388730855503),(608,6973698017312745242760),(609,15938410262035792740422),(610,140203504812190),(611,8560262141533687939208),(612,8560293671679284551816),(616,1004412131129745566),(622,1558297154224300058),(624,1585336895406874701),(628,1414199006632304682),(638,72543851211628798138712224),(643,216059739791394),(648,1878054926790713394),(651,117112149917858),(654,119860996235427),(659,596755109093557912959517704380),(662,559607235438393309120177668259),(665,3121467),(666,125731753547593655125327897),(685,74961665934849711573115017),(691,1387144423384752147),(693,7527140881267734954138),(713,1085497818096607445),(715,139104395993275),(718,138553499271380),(720,139654084772070),(740,38084705520614419095470110),(748,139653010940122),(750,139653010940079),(757,1932097572764778528),(764,72846488539943021856555169),(772,14905446649199556313122),(778,140203504689339),(799,13577348635932918030377),(801,109962438058089),(802,27985420347),(813,572011035054719035),(818,14630527071),(823,1121520016569147575),(830,71032767724088454567911571),(843,136904701452472),(849,138554573168874),(850,145690525548574),(851,131957302050973),(852,130307833209004),(870,423385098243989529),(871,11437553318590417354777),(881,111225344855152483302449200),(888,72846377755878194171805856),(893,237501088940082),(910,1121523865061171353),(923,1720444882952659003),(924,210015244263455),(928,3800475159739217780754),(929,213859441066002),(930,216058464321554),(931,216059135492124),(932,218257487577106),(933,220456510832658),(934,222655534088210),(935,220457182003228),(936,224855362748446),(937,27985420348),(938,544997683829129289),(939,7010609527555859275949),(940,22885146684),(941,3547457),(942,188572754493472),(944,3252489),(945,213310356422684),(946,2878034374362090684444),(947,217708402933788),(948,220457316237342),(949,222656205258780),(950,126941195826498353548836900),(951,213860246470686),(952,140203504550046),(953,217708537167902),(954,233103042428978),(955,227055728476210),(956,58337681405931764070031520),(957,231453774987314),(960,136904701575369),(962,23576045938027306682605586),(963,3350807),(964,3579051192006268608537),(965,3449113),(966,3514649),(967,3547417),(968,3186971),(969,3219739),(975,235302065684530),(976,128656686538949),(977,3219749),(978,161083554103324),(980,3252519),(982,1121528812863496361),(983,25703718971),(984,572025878461554747),(985,3547433),(986,1013430325635162299),(988,29231214808626033813761762493379106538569716686866),(989,164382088986652),(990,3514711),(991,3514715),(992,3547451),(994,6936839130021457146468768034308114),(996,3416373),(997,3449141),(999,3547445),(1000,136905372786872),(1002,3449143),(1003,2941239),(1005,3547447),(1006,559615094194180651796669939858),(1007,3416379),(1009,3383643),(1012,23576414949485369715179550),(1014,1139516821147672730),(1015,9187518980837935972488),(1019,70730351788226115544768659),(1020,3416411),(1022,208915598811213),(1024,2679109),(1026,3252551),(1028,13245230663270069223432),(1030,3449161),(1031,3481929),(1032,3514697),(1033,3187019),(1034,3219787),(1035,136903493427353),(1037,229254751731762),(1038,3813830367137804434888412914847395948651741225),(1043,2892117),(1044,3449173),(1045,382838957433831449),(1047,3579091733748965105689),(1049,3449175),(1051,11474167581912007639088),(1053,27505866598602031528951835),(1054,13020618931),(1056,96717644530287597978984473),(1057,1058466322244468931),(1058,4686035991409254129689),(1062,855785096551489559),(1063,3514721),(1064,96718234826097957422948393),(1066,1121523314298650777),(1067,3023207),(1069,3449191),(1070,3481959),(1073,136903493353625),(1074,3121515),(1075,3416427),(1076,11437233557518980341782),(1077,3481963),(1080,70125556787483129102762137),(1081,1616854395881586768),(1084,3023201),(1085,136901613240344),(1086,139104395690140),(1087,208915598770235),(1088,972894631594852509),(1089,981884784526180375),(1090,131957099831405),(1091,140203907604699),(1092,136347026006057),(1095,544988887534469152),(1096,14228717765),(1100,65289853509024612403929224),(1101,65289853509026811628535944),(1103,3416445),(1104,122605748281490),(1109,3137905),(1110,129206912049330),(1128,8634062630276407222431),(1131,229254751731767),(1142,41875185104438074080731194292605976723),(1166,140203907571902),(1177,69827377856574),(1195,1720498215844233343),(1227,986391685037899923),(1229,136355549855849),(1230,105565331071033),(1231,8855473099851233566804),(1232,206716307120231),(1233,8560329690579088072873),(1234,1693419987928932408),(1235,574474002033355365192171856035),(1236,65288746528717261354745992),(1237,13873032512901389017143),(1238,4464580494080531169330),(1239,1715904447135498260),(1240,25301065836),(1241,215509513912350),(1242,2877989338365145890834),(1243,31132717844420014532444178),(1244,68312389428000567644946627),(1245,549711573879897606298606723251),(1246,208915598770241),(1247,210015244214327),(1248,139104127639708),(1249,34156139369264188121423945),(1250,544997684500291657),(1251,3383607),(1252,8338874191051073274002),(1253,158883859677202),(1254,2804202360970796040210),(1255,25692477869171840758489106),(1256,15772442770),(1257,1062978719374139562),(1258,186922681647129),(1259,17114685598),(1260,986404329623085229),(1261,13020651699),(1262,139101912670395),(1263,1139541013624758459),(1264,16980336812),(1265,120410684539026),(1266,14698569890),(1267,3137877),(1268,129208120131762),(1269,18740564065547416412299284),(1270,140202699612334),(1271,139103993036971),(1272,2810197),(1273,93695551328666912121307177),(1274,11437260579666835947545),(1275,4543809454630866704214562509619350),(1276,3800380596242677555223),(1277,1765463286167887918),(1278,140201558532283),(1279,986401580642582683),(1280,8670956114574864375954),(1281,13356228766),(1282,23019364417),(1283,1121523314097201315),(1284,13356089502),(1285,140203236319390),(1286,405366852450582597),(1287,14130498728526183063577),(1288,136904298659993),(1289,76170997623372957215072426),(1290,1860043827621642310),(1291,1765463285496799278),(1292,188023401308239),(1293,20871897150),(1294,3137879),(1295,572008835226058814),(1296,1612345848116297807),(1297,136903694753975),(1298,136904768495799),(1299,13208337187768711635017),(1300,3088753),(1301,544992736429490246),(1302,3383679),(1303,3137913),(1304,25301082174),(1305,3416405),(1306,2793801),(1307,207263646761028),(1308,20737335321),(1309,3136315818489749471257),(1310,3514709),(1311,25703686200),(1312,70126220762173494508462216),(1313,140203907465374),(1314,27918278712),(1315,544982289659396116),(1316,75264524646595421894131848),(1317,8892199941622528811168),(1318,3837386691974778994726),(1319,3121529),(1320,25301065788),(1321,27717001310),(1322,20737679454),(1323,136904768495785),(1324,136904701386921),(1325,8670969634171383308442),(1326,186922681532441),(1327,869297544769233046),(1328,8892199942722040438944),(1329,227057674731582),(1330,9187528014428355788997),(1331,5111761500859396944701738441474107),(1332,18611017479185178991377928238252908562),(1333,3449209),(1334,2629943),(1335,136905372664009),(1336,4686017992406457630776),(1337,139104396091548),(1338,210015244525647),(1339,240186059693386569948638625817),(1340,1720444882751447102),(1341,136905372786904),(1342,113262516822174),(1343,572010485298741280),(1344,23690469470),(1345,210015244525630),(1346,1148521271623344282),(1347,3121493),(1348,8080529691030267969683),(1349,139646365843516),(1350,190222021910554),(1351,12987016787982039982112),(1352,11585118262331840020506),(1353,210015244394575),(1354,1612345848116297801),(1355,7121285486749557342374),(1356,3383639),(1357,423385099720507412),(1358,210562785624134),(1359,4685936918815662743614),(1360,1720444882952658999),(1361,1720444883153985591),(1362,1144052859925250272),(1363,869298094726373530),(1364,828762948695810071),(1365,210015244263479),(1366,4464580486933705687060),(1367,1720444883153936439),(1368,544992735221284920),(1369,193520556793888),(1370,9372026982013318463688),(1371,27918278760),(1372,206716306726967),(1373,25233924161),(1374,9335137974922719461552),(1375,16175128734),(1376,140203236114590),(1377,8892344075503443116185),(1378,140202632290487),(1379,139104060399809),(1380,139104395944129),(1381,77077876338403584733593705),(1382,131954818482281),(1383,14228693186),(1384,140202632339649),(1385,77077581330120440196440217),(1386,70126220802705891154796680),(1387,139104395894972),(1388,139102516682941),(1389,139104395894977),(1390,264946674236744959268122492955),(1391,104576031423285595711430699),(1392,11363577188362517626905),(1393,25502392385),(1394,544992735221399577),(1395,1540287703718445129),(1396,22817710105),(1397,25233924121),(1398,1387175210046152740),(1399,1612380482799722594),(1400,1441187618846335008),(1401,1387139474307440660),(1402,96717644530285399425548319),(1403,1396149973103861782),(1404,767586904140674781940600422438),(1405,11806208971939237896224),(1406,1540276157235519513),(1407,4685752248689140056102),(1408,4685765759488022167590),(1409,3615985221895981555737),(1410,93694149362606511313272854),(1411,93694149362606511313272857),(1412,213860581916690),(1413,42207735519534831974824978701903446120),(1414,13577312604388730871881),(1415,11437274092115052650518),(1416,563009332753956884),(1417,25636626529),(1418,7674750867053080543337),(1419,1044962120432017571),(1420,22817710100),(1421,9187302805307043135638),(1422,8560226109437798056007),(1423,4612095892726682681364),(1424,193520556793936),(1425,22817710148),(1426,13577312604388730609705),(1427,572007186159820825),(1428,1540282755110592537),(1429,68312352435422232300568732),(1430,544992735221301270),(1431,140201558548671),(1432,128658297348243),(1433,2810167),(1434,206716306726937),(1435,70730646814520908402647144),(1436,3137847),(1437,38386863053415099488682022),(1438,34156102471260893316792361),(1439,1585329197751713865),(1440,13208337187768711438377),(1441,11363577186163091603481),(1442,8670992136225057816730),(1443,855785096552431639),(1444,1387144423384997924),(1445,1612347497450889286),(1446,563003286044147771),(1447,563003286043983904),(1448,563016481123401784),(1449,25569517662),(1450,69827377856606),(1451,69827377741884),(1452,4685981960860726992969),(1453,197370726719595),(1454,2892119),(1455,25502392379),(1456,1540282755714572313),(1457,71335294326897291684176051),(1458,207266331328572),(1459,4612194984015730016298),(1460,208915598811243),(1461,75264229431136249540116640),(1462,1540287702913064982),(1463,918840439406518426),(1464,767553957074780194301421215794),(1465,38386973810445683213615129),(1466,25637372031),(1467,572013783833788489),(1468,210015244263483),(1469,207274854842554),(1470,3481969),(1471,188029843783762),(1472,8338874179505261658258),(1473,25301082206),(1474,27717795967),(1475,108202661326181395658629161),(1476,3837386691975584563270),(1477,3837386691975584563273),(1478,124258908389563),(1479,851282596168188059),(1480,4685941425713019600947),(1481,4686036004053637849110),(1482,123709756580034),(1483,562985691710414870),(1484,28723634270),(1485,23019380830),(1486,124258908332215),(1487,4612194984014857781316),(1488,855786745819873430),(1489,1531270604764946455),(1490,13245041498890372005926),(1491,65288783480752204265234568),(1492,197368646090822),(1493,9408681751339450286230),(1494,3320756231030534529047),(1495,441404446032314418),(1496,869295345343127705),(1497,12483739699),(1498,140201558532279),(1499,140202632208543),(1500,1148531167630713006),(1501,1148539964596166830),(1502,12986944728737325310021),(1503,93694149362606511313272870),(1504,11437445232199628939305),(1505,9187383865151929393302),(1506,111225787599529900138831945),(1507,112712828297402),(1508,1540282755110805583),(1509,16980385964),(1510,16980287660),(1511,109414226288823),(1512,210015244181535),(1513,1891580569482674205),(1514,544987236656414742),(1515,1040435979809480854),(1516,14094177263506634293307),(1517,1720480622986649659),(1518,8523251547150365376681),(1519,167680758104094),(1520,1715933587683737680),(1521,37783101313563758791458857),(1522,13209409045030117122070),(1523,119860995194963),(1524,67706967197416781753073816),(1525,557140121141952939102823506070),(1526,123156108107928),(1527,8744801627218759721096),(1528,132506655121566),(1529,1058450378654703779),(1530,572023680109650011),(1531,1612345848115945507),(1532,1008928922883293336),(1533,954846689523851287),(1534,136902687924377),(1535,4685981960860726968368),(1536,855787295844130979),(1537,1121523864054464665),(1538,1612347497383510054),(1539,139104060186811),(1540,1540282753298620441),(1541,1040426083265339557),(1542,9187397389146964590761),(1543,1067459227311112376),(1544,1139516821349032120),(1545,1612345848116068419),(1546,23019364412),(1547,423376851571097625),(1548,8228117156068496638111),(1549,4169446102448839516201),(1550,188022797328454),(1551,188025011920966),(1552,25502392349),(1553,1697915890370928713),(1554,9335110951675620638893),(1555,16175161502),(1556,1004406083547447455),(1557,855787295844221085),(1558,69827109331000),(1559,65289410679062857581273236),(1560,28253823032),(1561,25569468472),(1562,563016481123041336),(1563,170428463505433),(1564,1085497268139319472),(1565,1035927981531652261),(1566,71335294313361752313847966),(1567,65289410679062857581273238),(1568,1135019818925662364),(1569,1135030265628328125),(1570,11806353092076257107993),(1571,8523251548799699968169),(1572,1720444882952609847),(1573,14094177265709348806750),(1574,15504007314),(1575,9371810782839703068731),(1576,1612347497450889254),(1577,126458804101314),(1578,122607761555607),(1579,7464521014883285708631071437627416),(1580,873798943896707223),(1581,1540282754305286169),(1582,34155733437280435375947804),(1583,96718677547955176495046704),(1584,11437260581316170539046),(1585,139653010899039),(1586,105565599555647),(1587,1117025214377279707),(1588,188022797328406),(1589,69827109306424),(1590,11275280441),(1591,103372012833922886163644441),(1592,155586130198558),(1593,136904768413849),(1594,136903694672025),(1595,15034171487),(1596,1008926177526276180),(1597,3763473600595984924690),(1598,58492968678424516077044824510010982424),(1599,22971951954095916701679640),(1600,1017928978265587907),(1601,572011034853228594),(1602,69520245219352135603650710),(1603,1270046982970499095),(1604,1531278304836460615),(1605,136903694753945),(1606,155585324793874),(1607,229254751731771),(1608,136903493345433),(1609,210015244525659),(1610,13825794206),(1611,28714792440736857998065692),(1612,13423403202),(1613,76472638633828774388891817),(1614,4685954936513512489010),(1615,11437553315291949621270),(1616,11806425149670295035945),(1617,15533770855911558725705),(1618,3137857),(1619,4685909879624370192409),(1620,572013783833813065),(1621,1544796801105379401),(1622,1008926177527169213),(1623,572019281593352265),(1624,8518876981115223087131133028556850),(1625,13208350699117684908073),(1626,96718234970215894344867865),(1627,13577312602189237657648),(1628,229254751731747),(1629,9335038895730850193584),(1630,1585320401457225801),(1631,572023680109625400),(1632,31132717844412317951049746),(1633,1878059874593038386),(1634,1148521271623344298),(1635,139103993241788),(1636,227055728476219),(1637,1387175209643384873),(1638,139103993036956),(1639,28186763361),(1640,210021351678049),(1641,1080967826297438376),(1642,1004408832393609375),(1643,11363577191111296696349),(1644,1387155418434175005),(1645,231453775011890),(1646,11806353092076055756831),(1647,188022797279254),(1648,1896074272699867186),(1649,7139648369265570307300319761235992),(1650,136904701452441),(1651,235851754487840),(1652,572010485298929714),(1653,113262651236535),(1654,12544907472544998268982),(1655,1531270608053633043),(1656,7748821409414953153042148969898012),(1657,66526158192659),(1658,1387163115082678308),(1659,69827109044280),(1660,382838957433831444),(1661,9371810782839703584831),(1662,240186059693386569398882811929),(1663,139103993290945),(1664,27203266064684668397215762),(1665,1540300898059329558),(1666,69827377741883),(1667,69824491937862),(1668,25636626511),(1669,197368914526258),(1670,22817710099),(1671,155585995964444),(1672,188022796804115),(1673,2804202359321729925138),(1674,51177002030722406960059082515440435221),(1675,4132561623149539852316),(1676,209465488687166),(1677,963211045193030827897044484118),(1678,69827377766459),(1679,792319407653467451461401509913),(1680,1121528813870317752),(1681,1765480878152605755),(1682,3579051192006268641305),(1683,959377234770280594),(1684,12765570287405265018909),(1685,129208120098974),(1686,129206710583459),(1687,129206710624419),(1688,13577312603838974894153),(1689,93696436758871651297673241),(1690,11806488217657465593881),(1691,124259512279187),(1692,1612413468148555814),(1693,58035154713018495121809467),(1694,68727597391928),(1695,11806488226453558616105),(1696,21140316219),(1697,2892123),(1698,12027736557651680100423),(1699,188022797279302),(1700,1585377027581288542),(1701,855786745484386458),(1702,188022797148227),(1703,11363577188362114899993),(1704,1896048432230318100),(1705,13577312602189237690437),(1706,1612345848115830819),(1707,96718234970215894479085593),(1708,1711436581904424997),(1709,1896067125874008089),(1710,208915598811181),(1711,1747605571018563643),(1712,1062978718233223331),(1713,13209409045030117294153),(1714,139103993340097),(1715,1878059875398467634),(1716,4685981953161528041513),(1717,27986133017),(1718,16980287578),(1719,139103321989309),(1720,136904298897592),(1721,1860038329258098762),(1722,8634112164370051825758),(1723,12654718649889257062408),(1724,28186763326),(1725,25691961333322777606111251),(1726,136903493099584),(1727,8301904131263286288537),(1728,72846340934460285912662152),(1729,28186746945),(1730,186923084324889),(1731,170980635459634),(1732,3800349060048760324114),(1733,75264524574546076341141640),(1734,12654934865557425012774),(1735,31435871780657390866972694),(1736,8052884166607562656712611015761954),(1737,1008928924963709084),(1738,51682751209497),(1739,209463542431794),(1740,1121515067961442473),(1741,140202632290491),(1742,3579091735399373479961),(1743,436900846606229529),(1744,4169428084752600703049),(1745,1400664568787034137),(1746,136903694557337),(1747,1004406083547381919),(1748,93696436785893249061896230),(1749,68727597441080),(1750,210015244181551),(1751,207266330976285),(1752,869295345141883030),(1753,1585329197751689289),(1754,140202833830078),(1755,102770500966292360578662429),(1756,186922681638989),(1757,126941897095523625045860396),(1758,9334921800491271078058),(1759,544989436686303282),(1760,140202833617055),(1761,12580931690088972468246),(1762,1540282755110592543),(1763,136904298733721),(1764,15975132599651529965590),(1765,544980639586648086),(1766,25502916733),(1767,1121528812863561912),(1768,75264524651098472839561368),(1769,20737663041),(1770,562996687027978265),(1771,1121523315305283753),(1772,170428664832031),(1773,11806479192865823457328),(1774,14130777986338031853609),(1775,1144019871287656606),(1776,27985420353),(1777,21542969409),(1778,13208337187768711766095),(1779,8670825501388973662362),(1780,4464548950739855540253),(1781,130869356289098797765804051),(1782,96725429056287803458338861),(1783,111225344837134234891591721),(1784,186923084324884),(1785,210472778962622732014591377426),(1786,170979561619478),(1787,8892344075503443386521),(1788,68009198652322638539915417),(1789,3121473),(1790,131953878958207),(1791,108208159095515029616263292),(1792,197367840686102),(1793,1878054926387994679),(1794,188022998654998),(1795,210015244476478),(1796,9298158932676165722259),(1797,1531292598487490585),(1798,188025011920918),(1799,126455112851618),(1800,855784546461073431),(1801,188022998655046),(1802,1540287703919845449),(1803,25636626523),(1804,10403119255),(1805,767559398163359709213340688439),(1806,1121528813467541688),(1807,136904701649097),(1808,136905372737737),(1809,10330428913095199105044),(1810,25703718977),(1811,1040437629345521833),(1812,188021991923734),(1813,72846304040963891955007624),(1814,193522570109008),(1815,123156108132504),(1816,869299193499590805),(1817,544992736093814834),(1818,104466155389085),(1819,34155032438498081972142108),(1820,77076031587437219002122386),(1821,7785354762053322211474),(1822,1585320401457127453),(1823,1396151622773956646),(1824,122609707712663),(1825,436900846606229533),(1826,6288170956947120013103123057229862),(1827,8892393620597372362921),(1828,140202632290463),(1829,36573843407512661087682610),(1830,15906349228),(1831,69520023853916902279889046),(1832,136904768413865),(1833,136905372393641),(1834,37783101313563758791450665),(1835,70126184012814281074090120),(1836,57430913249739798144680103),(1837,15347970323293260890137),(1838,29621708125840470060711961),(1839,345765769376029343537766225525991554211902),(1840,124808261599429),(1841,24093122622),(1842,124808798503109),(1843,1121515617717026965),(1844,3837386691975584587849),(1845,24093122657),(1846,8375691108658105884822),(1847,209465086189671),(1848,4169446102449645043785),(1849,206716307120201),(1850,72845197051658138817970329),(1851,1711436585125814331),(1852,27717001295),(1853,8523265061247782371497),(1854,4612231016109069238317),(1855,124259512377522),(1856,1396182409099534358),(1857,1121523865061089433),(1858,1531270608053706825),(1859,66527433498692),(1860,1540300898462031945),(1861,11363757335096391557140),(1862,14093884482799194873911),(1863,210562785648662),(1864,11806407135271382786080),(1865,139102919368898),(1866,107212853936277),(1867,75263491453285259893973138),(1868,9408708772937214533798),(1869,1396146674501730326),(1870,855785096552456355),(1871,1035927981867253927),(1872,13245014476742516326422),(1873,819753550150434983),(1874,96718677764131257345040425),(1875,8707921669111273504914),(1876,1148520721666203814),(1877,1387177409069375524),(1878,11437553315291949621286),(1879,1612350796187099209),(1880,1558297154224300106),(1881,70125113957525223174865049),(1882,574474002033287802400930152614),(1883,1080992568866095295),(1884,122609372291223),(1885,255045270243739620958341095474),(1886,569509848947590641309227212954),(1887,41376886793488085464959554867162308762),(1888,1135012671898615957),(1889,7010591510958326538409),(1890,3948071662765442908210),(1891,76170591776986187913904325),(1892,96718677692073663307112473),(1893,123157785346099),(1894,959373384130699413),(1895,67103463608383188885553298),(1896,7084410014100092207255),(1897,563009333626552370),(1898,563009333626576946),(1899,11437274092114985500694),(1900,128656686538946),(1901,9187564039926839845057),(1902,31132459558475586653667358),(1903,123710025195694),(1904,4685914399168258359346),(1905,572025879401078843),(1906,8892199941622528843936),(1907,8892393607402762928297),(1908,4612231011161266937911),(1909,8302034751047790502041),(1910,13577312604388730871887),(1911,1827007),(1912,8707709976289488486437),(1913,107212988154007),(1914,549702808134476043133176184978),(1915,15101239468),(1916,70126220951332925597876386),(1917,70126220825223339737153698),(1918,8191340772507713486999),(1919,1693489815441162361),(1920,563016478237351991),(1921,75264155603631956639121576),(1922,69827109388385),(1923,1445724207110955067),(1924,9372026958920352137279),(1925,7600914342914796273814),(1926,973113960970621595033301909522),(1927,17114316895),(1928,1148540515224502446),(1929,12684927138),(1930,36574175471427834085908539),(1931,14698586284),(1932,71032472495104188405473458),(1933,126455112474729),(1934,5131989433243117727418520215707794),(1935,139102516650171),(1936,112163139592379),(1937,1393950399653648283599367055688061737297436693),(1938,1148541613863608494),(1939,140203907621057),(1940,140203907203230),(1941,8560329705973391835302),(1942,69827377504311),(1943,77077507326949917331038269),(1944,136905372639433),(1945,8080624264973510844568),(1946,864791194214801465),(1947,1121513418693992617),(1948,136901614297225),(1949,1042376645943762611114231652402),(1950,8523224525002509721750),(1951,17114734750),(1952,626472924255299419897714925736),(1953,3800470683630401298482),(1954,140203236376734),(1955,17114652830),(1956,27985420396),(1957,7969925795479599743112),(1958,4706091024656767464244714648445094),(1959,1585399025263771742),(1960,27986460864),(1961,113262516986039),(1962,623979815101771830469128028185),(1963,7010591510957521100953),(1964,9408668240539762811033),(1965,9408663729243554046105),(1966,8523301092793580413097),(1967,7969952822025031712914),(1968,1148531167496429742),(1969,1693479915003781176),(1970,14351828114618972332050),(1971,4612172442925231693850),(1972,140202632396983),(1973,4612194984016132710441),(1974,819738700769837077),(1975,70125519893996081396629640),(1976,72846303896839356083912840),(1977,7121271975400449630368),(1978,7121271975400382472352),(1979,13208337187768711372841),(1980,842270998262964375),(1981,140203504705727),(1982,7464521016093318657190533075542070),(1983,230914488254526),(1984,15033426015),(1985,17047486559),(1986,127007687327907),(1987,13423386818),(1988,837753097467387927),(1989,1144050659827318879),(1990,14094843835839607980100),(1991,15705358435),(1992,1144046261780742239),(1993,1144052858850607199),(1994,8707921669114025173165),(1995,25234964584),(1996,8670956115125022974135),(1997,9298023806543925813352),(1998,1612417324895764584),(1999,13208688504274177286242),(2000,116560715472954),(2001,1053968770869780564),(2002,131955623329875),(2003,124258908168355),(2004,1414199006632304666),(2005,1414232545964834842),(2006,229261060817021),(2007,139653010636968),(2008,15385719596536963793082),(2009,1148531167496462510),(2010,559611164336586053228418064542),(2011,12483272765),(2012,9298240005715526623336),(2013,138554573144173),(2014,105564391481393),(2015,5111761502069724779916363251548254),(2016,127007687401635),(2017,563016481123082296),(2018,12885925949),(2019,210569362645100),(2020,1711499815500619836),(2021,8707921659767035486354),(2022,136352328237113),(2023,986394983572717723),(2024,72544183289042124225577054),(2025,1053968770064654440),(2026,544992736429457478),(2027,62266690297158011813347483),(2028,113263121064133),(2029,12214804537),(2030,111613651992722),(2031,932350688801276086),(2032,1414166021283471386),(2033,108207716346633461786214464),(2034,103370979834307643737620538),(2035,102266796236863),(2036,105015843971218),(2037,25503432812),(2038,229265087791338),(2039,28253528132),(2040,136353669775428),(2041,139646366220350),(2042,208920095703165),(2043,544992736429457481),(2044,75263934305761713915961535),(2045,8670969634170376544442),(2046,5172638443557390547238173997228218),(2047,1144028117624897718),(2048,11806461178467313999920),(2049,140203504689335),(2050,1135039063197163624),(2051,846779545692692634),(2052,4381475899283380926310305544437896),(2053,25302106298),(2054,9372026969915737309268),(2055,63475763668198435427893396),(2056,8338770589565932830883),(2057,102262970982504),(2058,628941247625155860835183870034),(2059,1144037463138041982),(2060,1878036782768381988),(2061,8670956110177086423214),(2062,8855491097757337100342),(2063,1013430326909902994),(2064,42207857228854686786719678552132247725),(2065,140203907342523),(2066,8707921672961711890605),(2067,25502941309),(2068,206720400826472),(2069,7822239212209657339963),(2070,139104060399803),(2071,510089936098419493731738828946),(2072,8670956106328527184019),(2073,6287846589754242737875686651215903),(2074,139104127639771),(2075,1062978718233108643),(2076,7084387493899240202298),(2077,140203236516059),(2078,139654084739231),(2079,15705137349),(2080,7121298999747529793705),(2081,210018935758907),(2082,210019204644991),(2083,7084387493899106459752),(2084,210023768080566),(2085,68310876628332994337489059),(2086,227066198311094),(2087,140203504951515),(2088,11364014071061745647636),(2089,25570558046),(2090,139646097752158),(2091,1062978719843958959),(2092,7822284278442500808763),(2093,1540282755311919129),(2094,31132459540458438559776791),(2095,1878054926186668087),(2096,1878103311409496146),(2097,13577668421745246044264),(2098,1148538315328700590),(2099,4464580486933705687065),(2100,103371644034197779305365586),(2101,1008889885857603607),(2102,522472963416333114554352582802),(2103,103371643980144688172253238),(2104,13208332681418627276841),(2105,6490896017779829669019916712968252),(2106,3407821181341525858087600866607128),(2107,103371791337882714293026871),(2108,103371643763927925593358391),(2109,7600914343464887632022),(2110,1008908579635978298),(2111,1148547112294138030),(2112,139652204838995),(2113,106663500800151),(2114,7121298993149453271193),(2115,13577366650333239771184),(2116,927842140230459543),(2117,7822284244908738379840),(2118,69827377504315),(2119,139654084378792),(2120,8228234262303594733715),(2121,1144046262452600991),(2122,11437846116895210397755),(2123,105561639608375),(2124,105565331120191),(2125,1058450378587398298),(2126,1711436585461702721),(2127,1490995),(2128,229260389007442),(2129,6715159835566370603064),(2130,27985969277),(2131,1148550409956614327),(2132,124258908332179),(2133,1017928977527300258),(2134,140203907596471),(2135,13208904684757167439970),(2136,9371999958216128135272),(2137,8855392018567346913374),(2138,1540287703718469705),(2139,103370241811373925016797239),(2140,8228234262303594733746),(2141,8707732500335073534116),(2142,7748546848897235337362),(2143,132506654982302),(2144,8486457146985136504882),(2145,945867535265775798),(2146,9372081028507650220224),(2147,13422616647),(2148,7379166060476493447250),(2149,1013432526403387566),(2150,1144046262452740270),(2151,855786745148760218),(2152,767592344971126034494074978376),(2153,1540357530626621534),(2154,1932106369059242057),(2155,140203907596475),(2156,1540357530625753161),(2157,999919527894032538),(2158,631425590553520425547173478559),(2159,140203907358911),(2160,255045269468908817517598138409),(2161,197368914526267),(2162,1531362425999163417),(2163,124830888989088999701184610),(2164,58337681405931763935813792),(2165,126039372086843656125562939),(2166,105565599539261),(2167,140202632396993),(2168,1630362445917511754),(2169,124830446366334613743075387),(2170,131957100691615),(2171,1080969471201878075),(2172,12885893177),(2173,12544740833309256990774),(2174,767593552125670840301001302066),(2175,1736787),(2176,8634112170971081154664),(2177,128656552321218),(2178,762635144352468131320078680100),(2179,1139539913039569059),(2180,1787985683558973458),(2181,255045269800963724391762772009),(2182,23295492566920553024704981253575335729585919172663),(2183,343044673596339788596087360484546692243642)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2304538,get4 s2304538 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2304538 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c2a815d02b1221 0x14fa585ce5f1fce 0x253c281881b109a 0x2a5442c885f0f7a) (w 0x24fc1808f8f0876 0x443c2be89771616 0x119c32a86530c5e 0x2e4440d484d9ffa)) (q (w 0x3194281843b10b2 0x253c7c789811f3a 0x3ff4329862f127e 0x15f44bb8467109a) (w 0x194c31790b0909b 0x21364268ffd08ce 0x212c4588bd319e1 0x43644188833113e))) (q (q (w 0x24fc48a89691f02 0x1ec2585c4670ca6 0x407a5c8c92b1f02 0x155406380c90122) (w 0x194c32a801f02a2 0x4bc3784cf18602 0x155406385fb174e 0x195400f830d02a2)) (q (w 0x1ef43cf46f18ca6 0x3ff62aa8c749cbf 0x1bc251cca391a9d 0x180468a46f199e2) (w 0x1dec74282a719b2 0xba46bc88290f96 0x2324378892b18ca 0x140c14183511472)))) (q (q (q (w 0x24fc4a7891511ca 0x119c3298b0b0caa 0x1abc32a8fae8de3 0x119c42686f10afa) (w 0x2134357898112fe 0x3e046d046f192ee 0x24fc4bd894f12d2 0x28e67bd873e909b)) (q (w 0x24aa585cbe10e41 0x18825f0c915211a 0x216c79d853f0562 0x202430d42b19066) (w 0x33c6801873e9013 0x245268ac54b0e2d 0x3f7c75b4d3b9a76 0x3a42274f7b8e7e))) (q (q (w 0x1bc4847508d9086 0x255441588cea21f 0x256c41588d4a223 0x21364268980a227) (w 0x213288ac4b50d55 0x445e23386590de2 0x3eac872d0e511a5 0x187442c8a330fbe)) (q (w 0x1c0c02e85fd0196 0x64c16282c7001a 0xeb411684c1187a 0xfbc1f8908d06fa) (w 0x74799807b1eea 0x9bc38b8ffd0bee 0x18bc88b842d0b06 0x119c88783050cb2))))) (q (q (q (q (w 0x6bc0fd904a858b 0x1c0428d8519001a 0x6cc1e241fb8dfa 0x15ec16582cd01c6) (w 0x184c00686771dfa 0x7ec846883d0e06 0xb14426842d0b06 0x443c32c86f1060a)) (q (w 0x91436a41fb88ce 0x5e433f84cf03b2 0x2272162c17d02e6 0xf164bf8ff5209a) (w 0x8b436a8fff07d2 0x62c81b81ad044e 0x146c28c8571001a 0x62e21686fd0e02))) (q (q (w 0x130412882c5038d 0x741f883ef045a 0x1c0c38b85550bee 0x1964378842d04de) (w 0x9340e341ad88ce 0x741f883ef0982 0x184c38b85550bee 0xf14137818b035a)) (q (w 0x10b437884670cb2 0xc2c88781fb222e 0x119c88781fb078a 0x24541418ed48317) (w 0x3eec7c7894f12fe 0x26020c5c18b0de2 0x8c15841ad97c2 0x10ec47f90451162)))) (q (q (q (w 0x23fc4c08503072a 0x8e48a894f127e 0x119c88786591099 0x10bc0c541fb8de2) (w 0x119c88786590afe 0x1804791418b83f6 0x1dec58c825b0a7e 0x16d4414880d1066)) (q (w 0x10ec1418da11146 0x25a44958ff50a06 0x25ec4a78915127e 0x936317897f03f7) (w 0x328466e83810f89 0x33e4419875b00ce 0xba445188a90ef6 0x3fd41a882830a06))) (q (q (w 0x245447289691256 0x25fc32c897b129e 0x1dc44bc424d849a 0x10ec14185031d8a) (w 0xefc4a78915127e 0x33c444242b18782 0x2454472892b1caa 0x19644bf862f12f6)) (q (w 0x2b141268db50562 0x119c378862f0aba 0x21c22c424d8316 0x49427e85551192) (w 0x36d47ef86c70786 0x28e449582d503f6 0xd442818ec512f2 0x245449f88ff0876)))))) (q (q (q (q (q (w 0x119c317855d129e 0x1bc41268bb30316 0x28e469d42c592fe 0x23fc2818b3d12f2) (w 0x2ecc4bd894f11ca 0xb144bf84670cb2 0x62e126818b0de2 0x25ea126ca67123d)) (q (w 0x328c45842c59a76 0x3e044b48b131cd6 0x18bc2be893f1302 0x2bbc26043c58316) (w 0x9bc45183f110b6 0xecc7178f1716be 0x205c185873f003a 0x21622b8c57d0c5e))) (q (q (w 0x3bf416746779f5a 0xa5c00684932036 0x64c38186c7052a 0x2a5431085fd1f1e) (w 0x18bc56283050cee 0x119c21d865f0a26 0x3e3c2b847c5927e 0x15c648a84671472)) (q (w 0x227479d85b11429 0x2a5437a8ff51146 0x24ac21382d50cee 0xa0c3e288ff0ae2) (w 0x245449f89690876 0x15f4378865f0c5e 0xf164bf818b078a 0x21ec29784690191)))) (q (q (q (w 0x210402f81371192 0x1f2c3ad82a707b2 0x228c45482e904be 0xabc5628ff51256) (w 0x1964472854b0a26 0x11a648a83510506 0x3adc00d821f1e95 0x2b4440b873f0d46)) (q (w 0x25a42348d3b1472 0x15f47d7854b12f6 0x119c1e286590316 0x2a520c5c97f0de2) (w 0x20dc71f43c59a16 0x1f04454872488d3 0x25da2b8c3511522 0x2b14496418b8316))) (q (q (w 0x19de16b82e91202 0x1bc60c585811f5d 0x31d21a7c34f0a41 0x319454f47c58aae) (w 0x42c44b48cff0a06 0x25dc49f8981129e 0x1bc432c818b0c5e 0x329469a46f188ce)) (q (w 0x23241c28d24901b 0x24544c0894f12d2 0x49453e48379256 0x1bc2426c3f11ffe) (w 0x41ca378c18b0b02 0x440c2bd4a158eb6 0x1562533c0090a36 0x402253ec717017e))))) (q (q (q (q (w 0x299c03c8a7d0e22 0xf0c76881250256 0x7c2c5858d176a 0x194c3578ac90d76) (w 0x119c378873f04a2 0x155c0aa4a918316 0x3a2577c71707e2 0x11bc5f0cacf0a32)) (q (w 0x2bbc388830d0036 0x132c4f0872b044e 0x163467f83b31d6e 0x119c39f8ac715a2) (w 0x2a4432f86f10316 0x64c871861c95df 0x3fa42bd85011c76 0x16e02d8a66987b))) (q (q (w 0x232c33b828314ed 0x30f4473896b125a 0x162c02d8f8f0c5e 0xdf44a78eb7099e) (w 0x197c3e28cf10e7e 0x119c3788a9115de 0x3cbc49646778316 0x18bc48a8c3d0cee)) (q (w 0x162c02d8fe91f1e 0x1f146788eb7099e 0x1cfc5488aef0cbe 0x19de378818b08ce) (w 0x43dc17482832221 0x29de475891b1262 0x3a4c33b871108dd 0x16c7f4857b0a32)))) (q (q (q (w 0x3adc26784cb0b16 0x1f14501801b19e2 0x2a4432f873f0782 0x19de378818b08ce) (w 0x24ac47281eb11fd 0x30f648a897b12ee 0x3dec2c68ccd068a 0x1bc45488aef0cee)) (q (w 0x29344bb46778316 0x2f428081d90326 0x8ac7f483f10af6 0x2784395805b04de) (w 0x3adc2ac84cf096a 0x33fc5d987171f1e 0x18bc5628ac70616 0x1bc432c818b0e7e))) (q (q (w 0x2f623386770caa 0x27920ecc2510ee1 0x15ec37e87010412 0x3adc02d84cf1fd2) (w 0x9442c589e103b2 0x62c39f83c10caa 0x406440541d988ce 0x3c404845f0e82)) (q (w 0x35ec67c805f14fa 0x23fc21d84e305aa 0x24fc4a7892b12d2 0x8261a2820b0392) (w 0x24ac4b48d251191 0x8241878915129e 0x2784666897712f6 0xf0c76881250b1a))))))) (q (q (q (q (q (q (w 0x2f40ec8bb31ef6 0x18bc33b86590caa 0x1bc439f825106fa 0x62c2c0818b08ce) (w 0x138c0088808817b 0x236448788bd0876 0x62c2c380bc83b3 0x62e31d88e4817b)) (q (w 0x1c52104c4af0de5 0x12d41044467817a 0x19de1858fae8413 0x24544bf8b911301) (w 0x22f42d98d9e8de3 0x405c4888913121a 0xc147d74771808a 0x24d46cf88d29013))) (q (q (w 0x2a1c7054a4d9f26 0x2bbe6c485389523 0x119a5c8c30f0e31 0x35e233bc6f10cee) (w 0x1bc6175806d1aa2 0x1dea651c77b1af1 0x2ed45d988a321fe 0x1aec3578f8f1fea)) (q (w 0x2cbc4bf86770e7e 0x342e33b873f0d76 0x34967fa8cdb1145 0x253c69282831229) (w 0x7ec319893e9a4b 0x23244bd855d1806 0x349437b892b1baa 0x25dc68580bd129e)))) (q (q (q (w 0xc3c1838d3a83f7 0xd44141882b1192 0x253c169897b122a 0x7ee68581fb12ee) (w 0x25fa162c2c512ed 0xd4457041fb83f6 0x23fc630819d1172 0x228c3e587d512ee)) (q (w 0x253c48a8bb316be 0x119c169830b061a 0x7ec39f837d158a 0x22fa0fdc97f0cee) (w 0x17e233bc2d505b2 0x3c4c0c783f10456 0x9d40f081e302de 0x1bcc34c86d683c7))) (q (q (w 0x54c01b803503ae 0x13e42fd8107085a 0x11d42008b9483af 0x13e456180bb1b16) (w 0x10ec6d189f48803 0x15442aa893f1192 0x10ec0eb893e8bf3 0x1ef47c7853f0d5e)) (q (w 0x27d43e987d91036 0x140c2fc88c9010e 0x1abc4c041d785a6 0x43846bc8f8f15c3) (w 0x24fc5e0843b0faa 0x75c187840111ca 0xdfc14485030bf2 0xb4c05e892b11fe))))) (q (q (q (q (w 0x25dc0fd8467129e 0x319437841d7922a 0x1ddc7c786af1302 0x140c1418d4f0f8e) (w 0x253c495887b11ca 0x75c1a88305055e 0x11620ebc91508ce 0x232449f808706a2)) (q (w 0xc345d9891511fe 0x253c0eb83011db6 0x75e0fd846705a6 0x100621884d708d9) (w 0x116614482df160d 0x119e1a582830de1 0x6b40fd82b11b69 0x27d43ea8d82835b))) (q (q (w 0xa24213830f1192 0x24ac48a88ff1a76 0x374c6a742b185a6 0xc1443d88e50506) (w 0x2f438d82b1055e 0xd2c0eb897b12ee 0x17e2158c9151256 0x2454144842705be)) (q (w 0x2c1e2aa88c91256 0x18cc58381ad11fd 0x140c1588551127e 0x7ec4a7897712f6) (w 0x13b401d41ad83ae 0x36d472483b107c2 0x1c72158c5510e36 0xc2c00143e18aaa)))) (q (q (q (w 0x1544158871b1302 0x3b1451c89788563 0x245447f82890046 0x25ec319894f0a06) (w 0xac4512893f0876 0x2f40d68977122a 0x8e4bf81d703f6 0x2a0a0d6ca6d08b1)) (q (w 0x230c1c28d35194a 0x2534492895b03af 0xac6187871483f7 0xa0c03682eb19f1) (w 0x3c58e471d868e 0x2c8c054853f0826 0x1f64519878d0f7a 0x21c16f84590fa6))) (q (q (w 0x119a007c5030282 0x15545c84467870a 0x2abc59c8c36960f 0x253447c902b1186) (w 0xb644f54b1d92b6 0x2a1c57449eb80da 0x2c22652cb5f172b 0x18d446e4b098a1e)) (q (w 0x18cc4754d0b928a 0x125a685cd0b0c76 0x15ec2c5805b217a 0x27aa692c6bb0d5e) (w 0x34ee5fd88c9068e 0x23e447e8cfd1175 0x34ec6c382b699fb 0x361c61b4d3b99fa)))))) (q (q (q (q (q (w 0x34ec45f88f51a9f 0x22f43c488f29a77 0x34ec4888913121a 0x239269dcbb31f1e) (w 0x25dc37d87db1782 0x24ac47f8f8f1766 0x79a6a8c30f122a 0x35ee1a38cc90f8e)) (q (w 0x34942808d511a75 0x9441be83c30256 0x2f438a82d30e7e 0x16040118ac90d5e) (w 0x8c39f86bb176a 0x3a4c28c857a976b 0x1564238805b1fd2 0x132c26784b50036))) (q (q (w 0x2b1c185830d15a2 0x1cfc2c08f7b1d6e 0x2f43898bb50e2a 0x29b461b4d258046) (w 0x24944618a6d988a 0x232269dc8f9129a 0x33f447a4d5193d6 0x34ee5d98d3b1aa2)) (q (w 0x34ec4888d5111e5 0xc3c61e4d3b9766 0x160466683451a76 0xdf46928cff0b1a) (w 0x2ed438a82d30e7e 0x2f8261ec023017a 0x156426584710b1a 0x1c4c5da85811d6e)))) (q (q (q (w 0x2f438a8f3918e6 0x1cfc61e83c11406 0x2ed661e8cf10046 0x248445e8b7311e5) (w 0x2dce4898fa1121a 0x1ccc5f0ccdb1161 0x93c0ed82d32226 0x30e41a282290dae)) (q (w 0x278453982710e5a 0x2b240fd8f8f0b1a 0x2f45b98c4f008a 0x8c5d98bb51592) (w 0x1bcc61c84fa83f7 0x2dce5fe804489f7 0x29cc396822509f5 0x30f62c5858d13c2))) (q (q (w 0x23cc2d9838b1d75 0x245c488890d1242 0x1c6c1698bb316e6 0x30f44b48f8f0aae) (w 0x2b245da80bd03f6 0x20ac45e41fb8046 0xb4413f80451222 0xd4128824f012e)) (q (w 0x89461c86d700b6 0x2784539872d068a 0x31cc729858b0b1a 0x2f40fd871505a6) (w 0x8c2c08bb50046 0x441c3098fa683f7 0xc4423581dd038e 0x8a456487150e26))))) (q (q (q (q (w 0x30f411286b30de6 0x1a5439689e10b02 0x11ae2ab8712838f 0x71e2c08c3d038e) (w 0x71c7298c730ee1 0x2f456481fb0b02 0x20da0e3cbb50046 0x21340ed41fb976a)) (q (w 0x162c1b8830b1936 0x278456382270456 0x8c05e81fb211e 0x3eba0e3cbb5038e) (w 0x2ed405e81c70562 0x71c4048714838f 0x2ed401180bd0b02 0xa246c384588047))) (q (q (w 0x235449b90811216 0x116447c41c79242 0x24020edc9251186 0x3e4463741fba0f2) (w 0x206a3b8cfa5119e 0x32a449f48099f1e 0x3142426c94f1f02 0x68430e4b73834a)) (q (w 0x2ed609c85e88343 0x178c5774c3d8b6a 0x1bc58c4aef8272 0x326e6a9841a98df) (w 0x2d7a654c3091d65 0x1d0a66dc2831b2e 0x1d1c3b189b30342 0x34961168e4c99e3)))) (q (q (q (w 0x19da5c7c331171d 0xc5c6274d3b8796 0x2bce1788af2989f 0x37a2284c5091bd5) (w 0xa0476b4d5185da 0x365e0058efa9b07 0x3ed26d1c5ff1eed 0x27943ee4dd38532)) (q (w 0x68630181a08fbb 0x149a395c72b1e81 0xa6429645278afe 0x8fe1d2823e8a5b) (w 0x73a683c4411a0d 0x3c7407641cf8e5e 0x11a616a846881db 0x712476c0e711d9))) (q (q (w 0x2b9c40e41c59f0a 0x12e283804a903b 0x32ca284c2870a11 0x1cac6034dd58c6a) (w 0x27ae14089ea8e57 0x3eba076c00701d9 0x180c6c84de98e5e 0x71614c81c49b23)) (q (w 0x148a378c35b0de1 0x5241f74deb80de 0x38ee011897c9c17 0xa72726c50319b5) (w 0x11aa759c0090016 0x19541584ed18ca6 0x3b5e4438e3a8563 0x394c0e38be11895)))))))) (q (q (q (q (q (q (q (w 0x1141588283008a 0x38ec4a785a71dae 0x196472841c7922a 0x2f842ac871697c3) (w 0xbac45d4ed7860a 0x24ac38e88c89df7 0x368449f4efd929e 0x2392789cbfd12d2)) (q (w 0x3c8e1a38f1d83d6 0x3c4e4bd8f1311fe 0x1f440d883119bd 0xec1df81b3059e) (w 0x1f14639865f0a06 0x24ac1418f13060e 0x169c2ea85d71dfa 0x71e71d81c7129e))) (q (q (w 0x177c09881271785 0x155c00c86590992 0x140c32d89809dfb 0x38ec4a785a7038e) (w 0x394c02241c7922a 0x242a58ecb1d1e27 0x2352797c8d51652 0x39344bf4f3395d2)) (q (w 0x2b265648887163a 0x13542ef81331c15 0xc34443804504ea 0x373e2ab8dce963b) (w 0x3d0c4a34f41861a 0x2b227a1c2831c9a 0x2d1a564c915163a 0x20c44848cdf0602)))) (q (q (q (w 0x234c64a881b1606 0xa0c2818e4d165e 0x91469283ec963b 0x2fe401d8ac70762) (w 0x17542d38b1d0b1a 0x18bc8644b1d8bae 0xc3438b85570e2a 0x253c2d38b1d0a06)) (q (w 0x3b5c6424b1d922a 0x196c7974b478602 0x140c40d8831168e 0x3bf47a1465b8506) (w 0xfaa5a3c5a7008a 0xc345a38ac71a4a 0x4cc09881270cb6 0x253c58e85dd0b4e))) (q (q (w 0xf2476b908e968f 0x20c466f807d0cb6 0xf2614185031036 0x1143988efd1291) (w 0x22c441890b50b4e 0x2d1c1e4877b1036 0x177456485a70506 0x24544a78503163a)) (q (w 0x25020e3ce3b038e 0x71c4bb43c997fa 0x17763578f8e838f 0x175401d86c71f1d) (w 0x33fc7c7465b8bae 0x3bf442689809593 0x245432d8045106e 0x25fc65288c8909b))))) (q (q (q (q (w 0x177c0998c18963b 0x2d1e185827509aa 0x434c652c3511829 0x169c58e8efd12fe) (w 0x245432d8045129e 0x71c4bb884d1592 0x79c46441c79c76 0x78c3d641e79256)) (q (w 0xeac71841e38616 0x24401d807904da 0x7c5d380c9018e 0xc342aa8f410caa) (w 0x395a048c3e102a2 0x194c49f40c98036 0x213614181e68cb7 0x25fa564c6551721))) (q (q (w 0x1cc4457889f16be 0x2c762d385cd1302 0x3b5e37a8b77127d 0x366258ec5811639) (w 0x2c7448a4f438616 0x25f40e3ce3b038e 0x1a60a08068963b 0x1a9640e8af50d49)) (q (w 0x116214bc297012d 0x314240ecb291666 0x207447f4af593f2 0x21645c3481d9192) (w 0x3d2e41485229c77 0x3dd644390df0e7d 0x41727bbc555174d 0x3ecc39f4fa1811a)))) (q (q (q (w 0x3c4635d8f110d7a 0x1c1458e8fa78d7a 0x256c7128aa29f57 0x2534492895911f2) (w 0x125c00582069c4b 0xd0408588ed1402 0x12ac621832b0b4a 0x125e01a80e50af6)) (q (w 0x328a500c6111cfd 0x1002651c2810716 0x179420986530aae 0x213c59190d30a72) (w 0x228c45388291066 0x3e046ce8ae31192 0x2604281892b12d2 0x39fe4bf894f1f56))) (q (q (w 0xa4c1658ebf05a1 0x352c760805c9d7f 0x21f2760c29b1852 0x21f62c5858d13ba) (w 0x39fe3828b1d1cfe 0x43c27d5c32b2229 0x25e44428bc5141a 0x2d4c5714a0d92f6)) (q (w 0x26044958f81178b 0x14e41328d889f67 0x3ffe24984069f6b 0x4372804c6591721) (w 0x405e01a85d71ffe 0xc42d882851f69 0x25dc7c78a0d0ef6 0x426c80b4a0d9066)))))) (q (q (q (q (q (w 0x27f42628fb581ca 0x213c61e8a0ca02f 0x22944538b7d10d6 0x28364bd8979213a) (w 0x2c4280cc6c5202d 0x26f45cf88a3141a 0xd6c80c888512f2 0x24ac4b4897b0a06)) (q (w 0x1c1458e855d129e 0xef47da4a0d9cfe 0x28344bf4b118076 0x28347d9897e941b) (w 0x2e7e12c86dc941b 0x1e246ca837d1e1d 0x3c3e5988d368f13 0xa4c1dc87c51c72))) (q (q (w 0x1e244644fb38326 0x1e265f08bfd11fe 0x138c757863310e5 0x18747d98f9e90e7) (w 0x18d4592887710b6 0x21cc49f878911ca 0x253c495896912f6 0x40d47c7897912ee)) (q (w 0x1c1458e902d0d02 0x2dc23c4ca0d1cfe 0x3ece140838b05aa 0x232209ec13d0bd1) (w 0xc1438c85571b3e 0x110421f8fb311fe 0x20cc86985390cb2 0x333c28189770faa)))) (q (q (q (w 0x1a4c1438c9c9f67 0x1dac3b1886d0e86 0xe341438aee8d27 0x1a4c10a8e9106ae) (w 0x1d6c37086dd09c2 0x22d445b8b7d109e 0x355421f87311166 0x1f2c419885b0a72)) (q (w 0x18d41748e430a06 0x3ecc4728ccf04be 0x24ac4b48f8112f6 0x1c7c4a7898112ee) (w 0x85673f8789141a 0x1cfa349c89f1379 0x21b62eb8789877a 0x304a506c1931a71))) (q (q (w 0x38dc3704aef887e 0x327614982c89827 0xf5a609c4e31825 0x81a12cc38704b2) (w 0x3ed401d43d79a96 0x3c3269cc6c70d8a 0xa1422b4e7f882a 0x32de3198cb69d23)) (q (w 0x22e22bac575067d 0x248a786d0771baa 0x21cc4c64fb390e6 0x3ed64c38991128e) (w 0x434a54dc5031535 0xee474e501b9066 0x25fc31a8be2a057 0x2f8e4bb892b11ca))))) (q (q (q (q (w 0x25fc4bc8b5b1ba9 0xea5adc8ff11ca 0xc04754503790da 0x412e1868558a08b) (w 0x20cc667504d8e26 0x1f44c08d0320bb 0x340e4b4830114be 0x16cc58982810935)) (q (w 0x2c74681898111fe 0x8544b4894f0e0a 0x2c7467f90191a07 0x29fa67fc2150e0a) (w 0xdf409b8a7f8b66 0x41ce1b483e907e2 0x356c6768f0d0ee1 0x22c4414883310b6))) (q (q (w 0x16cc2818a8314fe 0x7ea3b8c30d0616 0x2a0c3b888b11066 0xc2c186872b06fa) (w 0x260428185b320e6 0x27841138cbb19fe 0x8543828b1d158e 0x33fc5528969129e)) (q (w 0x29fe606872a8ee3 0x2b1e1d483690b16 0x23dc65dc2811da9 0x554734897f0aae) (w 0xfa41f7862f06ce 0xea47c787150e2e 0xc2c5ad41559f76 0x5560aa830d2166)))) (q (q (q (w 0x5544c38cbb1201 0xea439f85a71f1e 0x914563894f1f76 0x175464a86d1208a) (w 0x1dc41d4873f21ea 0x8543828b1d19fe 0x856589898082ab 0x195452b4367945a)) (q (w 0x2c747d38d028ee3 0x1c920aac1550e0a 0x15d48124ac7935e 0x2d6e81a902c8aeb) (w 0xdea259c4b3085d 0x19643894cbb845a 0x33fe115819099db 0x327424882510da9))) (q (q (w 0x6420dcc1b91ac2 0xb5457b41918452 0x340e7318b4a95ef 0x398e14983b51d85) (w 0x1ea761ced90af5 0x19044a04ed58216 0x342e685898511ce 0x245276cc3051b31)) (q (w 0x12b427f4f0da12a 0x2422239c47508e6 0x1ffc20d44ad95c6 0x2a44571502d804a) (w 0x34b614c8d2c9523 0x9da548ca911175 0x1d4a13bc6f3048a 0x12ac2b54753868a))))))) (q (q (q (q (q (q (w 0x3940068407040e 0x2d0a81ac037006a 0xa0448488d305b2 0x34b40064b439212) (w 0xa401386aaa08b 0x9b41d58be88d57 0x24945cb89588757 0x3eec5f1897a97d3)) (q (w 0x41ce6a5842c97c7 0x41e60728293076e 0x3ffe01a80371ffd 0x394704909b0019) (w 0xb54563508d9ffe 0xa043bd50b38502 0xc1c70c50bd9162 0x40be380902f20da))) (q (q (w 0x227c7f189bd1bfd 0x1ccc45888af10b6 0x15ec2488f52a0db 0x34b400680e71c12) (w 0x3f2a864c2931402 0x2fcc06f85791976 0x437e28d800d2136 0x26047e3cfc70e65)) (q (w 0x12447e5868121c3 0x146c86f837d1ea6 0x16044bf8a012192 0x3e7286fc29302aa) (w 0x437c2d050e39a16 0x210c4e4844e8b43 0x34308857f085e 0x43de1a28a8aa1bf)))) (q (q (q (w 0x3824381837d0cfa 0x25fc69690df0536 0x28b484b87328cfb 0x1a044c08723113a) (w 0x2fcc2bc83451f96 0x377c28d85192136 0x19f428c851b001a 0x41b22bcc8ff12fe)) (q (w 0x15e47dd8981212e 0x5542c085a111fe 0x276486f4579a07a 0x1686216903117e6) (w 0xdf481086811fe5 0x1bf430990de8cfb 0x3c8481885a10cfa 0x16044bf857f085a))) (q (q (w 0x438a2d0c57902aa 0x28b4399837d181a 0x1c84451889d10b6 0x26044bf857f1e42) (w 0x16042bc85a11f76 0x39a44bb457982aa 0x1dec76b89768b43 0x1cc445885030502)) (q (w 0x1c4a33ec8ff129e 0x3b5e2aa8da50cbe 0x19f41498f531a95 0x169c2b7842d1302) (w 0x15e60aa85790b96 0xfbc64e82410075 0x288c1d183010be6 0xc340a88f768cfb))))) (q (q (q (q (w 0x408618590409eef 0x15e63828579038d 0x256c48586cd11a9 0x410684686d6a063) (w 0x41b64ac89eb11a5 0x17e449686f11195 0x5542fa86f28bf3 0x1bc4138842c8de3)) (q (w 0x5542bc86550e26 0x1bc434c842c8de3 0xdc36b81550af2 0x77474f833a8d33) (w 0x30e4110822b1976 0xec2c1842d04e2 0x394c2cb8699078e 0x15e432a8b07003a))) (q (q (w 0x37c133469982aa 0x32541a1833b03ba 0x99e01a80390496 0x2d0c882838b0bf1) (w 0x23fc28187770f8e 0x60c4c08f8f129e 0x325413381dd04fe 0x1954583801d0d66)) (q (w 0x9ac01a803902aa 0xae404388be84cf 0xb4c133426b9b52 0x394c2cb87130e2a) (w 0x15e434c81550caa 0x1a6401a8e531bbe 0x8ac0c742678af2 0x17e601b90408457)))) (q (q (q (w 0x55434cc5550e25 0xdec11286f28de3 0x37c60084f11976 0xb4475f81c30076) (w 0x41e41498e09012e 0xdf47e28a8a9687 0x99c378897f1686 0x2d0e2bc81550b2e)) (q (w 0x1bc45a183110e29 0x5ec0e146f184ce 0x3ff45ce809705a2 0x1ac459b4b438526) (w 0x27645a189810076 0x18bc70485f9085a 0x165c1338edf0de2 0x328a5a1c1550af2))) (q (q (w 0x8ba651c92b0a06 0x393c0b7817721ee 0x25c2fd8711059a 0x160c216805b02a6) (w 0x25fc01d86b10afe 0xdf41498ffd20f2 0x1b9437586e91686 0x165c1338edf0de2)) (q (w 0x3202dc1550af2 0x3e54696826791da 0x160c216855500f6 0x49436b85fb1ffe) (w 0x1b9402d83c7006e 0x3b7c3788b430dd2 0x16e0aa85790b2e 0xd0a374c5f50e25)))))) (q (q (q (q (q (w 0x3ff416886f19c32 0x328c47f48ed8526 0x3e3c4768981129e 0x1acc1258251049e) (w 0x16e02d857902aa 0x720c5c18b12ed 0x78e32a81e3160e 0x297c1648e191d79)) (q (w 0x23b614983011ffa 0x25dc47f907111c9 0x149c3894b43927e 0x15e40aa805b0f6a) (w 0x140c14083c48a4f 0x24fc7c788ff12ee 0x149c317894f1947 0x3b7c2fc803b0d62))) (q (q (w 0x165c02d81e311da 0x25a293c57902aa 0xc0433e8a5f1c12 0x62e0c5893e8bf3) (w 0x253c359867d9946 0xd404881e30bf2 0x165c02d85270072 0x19f2048c57902aa)) (q (w 0x78c01d894f0d62 0x2441d383a3074a 0x71c02d857902aa 0xa6c544405b8e0a) (w 0x149e2e7908c8123 0x7122bcd0b711e9 0x5dc1bd817b13b2 0x37c0e18c0102de)))) (q (q (q (w 0x382404b8ebf05a2 0x160483c803b0b96 0x154476c82931ffa 0x7161a28be281bf) (w 0xd0c073902f2089 0xe414982011402 0x71419d45f9806a 0x3b6414982d1048e)) (q (w 0x19f62fc81550aa2 0x17e433e8f0f012d 0x37c01a8ffd0b02 0x41b206fc15500b6) (w 0x24aa2fcc9350716 0x260447f897f1e5a 0x232484b89ea8cfb 0x19f2476c8ff129e))) (q (q (w 0x37e0aa80df0b02 0x6e434090e112fd 0x6e686486fd13ca 0x2a267dd8fc712fd) (w 0x3f2c1018cff0301 0x1bf428d89e50582 0x280486484910372 0xed401d829306fa)) (q (w 0x2a244c041b9876e 0xec2e581b90583 0xedc1da8ed90b02 0xdf40aa805b0aa2) (w 0x28cc87241b981be 0x24244698c370fa6 0x23541ad89ea9403 0x2a264ad89371216))))) (q (q (q (q (w 0xa04651c19d15fd 0x2a247e288ec99ff 0x19f274fca0111db 0xb020dcc1b916b6) (w 0x37c1be81b90b02 0x16c2a88a6f02aa 0x2e5439040df82aa 0x6e64a7897f1192)) (q (w 0x1c5c5b1830d0d02 0x3c8478c8bf3001a 0x3d0c3958e090afe 0x55402d80df0aa2) (w 0x2442458ea68583 0x1c5c18681b88917 0x80424586810373 0x149c16085cb0076))) (q (q (w 0x16c2a88f430e56 0x2322160c0df02aa 0x3eec0dc448b8d9a 0x15447a1872b0582) (w 0x6e606f815500b6 0x15447a183e10191 0x172c2768ff88193 0x6e41d383a50076)) (q (w 0x55406f805b0aa2 0x55402d80df1db6 0x11b202dc705038e 0xc1473140df899a) (w 0x71e32a8b068373 0x60c5a48f6d0559 0xb061e98253045e 0x2fa2293cd3b1df5)))) (q (q (q (w 0xb0233ec8f917f6 0xb061be8337065a 0x29be291806d1191 0x19f4160857b0a02) (w 0x20a43e5875b0a4e 0xd6c4de88a31152 0x1a8c495897f085a 0x27f436284cf1f76)) (q (w 0x3b5c1dc85cd06fa 0x8c2c08db51b36 0x3e9c0aa805b0b9a 0x55402d85cd0046) (w 0x54c05d846e8583 0x17ec3518583043e 0x194c4fe84ed0d8a 0xb042a887130e2e))) (q (q (w 0xef45018d9b0b02 0x5542e680231b6a 0x134c316402380b6 0x27645ce8e5880b7) (w 0x2ee2c589e113ba 0xb062268a070019 0x2d8a2c1cc950c59 0x3e046a3467d9382)) (q (w 0x2a8a5b1c94f1302 0x25a44c08f810936 0x2a745514b95929e 0x24ac5ca88fe97d3) (w 0x2e743818b9584fe 0x311a72cc9e113b2 0x16cc5f44c47860a 0x231c1c589ea9cc7))))))))) (q (q (q (q (q (q (q (q (w 0x23e2753c97511fa 0x3af64a6895b1cc6 0x23d445f85b30d99 0x3b6e4928929126e) (w 0x3b7e4c08e6311fd 0x398e1408e632225 0x16344e081fd0ae9 0x15d62c589dd13c2)) (q (w 0x182c2c587f71899 0x39660118e591df7 0x8c7b6d08d1a55 0x18b412786d29f2b) (w 0x39647ca8aa49f4f 0x3e563608aa49cb3 0x1c0c14c829b1391 0x162c4f0842f13b2))) (q (q (w 0x396401186c1154a 0x3f2e12f84689393 0x25a47c0849b12ad 0x34ec5804957929e) (w 0x34ec0438dc29603 0x24dc48588d51646 0x1f74209895712b6 0xe4c13f829b1786)) (q (w 0x311c50387030af6 0x278405d815713b2 0x64c26784490b1a 0xdc4e4864d00b6) (w 0x2ee0118e590072 0xe4e4f28ec70fb9 0x2c5038acf1e05 0x132c05d8e090726)))) (q (q (q (w 0x396401189c90892 0x38246a589e08177 0x1834307800d01ce 0x2ee01180bb0dfe) (w 0x3e4c48486cd11a5 0x1b36589893c8727 0x3db43eeca590e55 0x2a924abc0230176)) (q (w 0x255c01180bb0fba 0x2726626802292af 0x255a4dcc44b1371 0x8c05d87dd1f2a) (w 0x394621833e8177 0x18b435c8c95040e 0x21f419580230c8e 0x102435c840692af))) (q (q (w 0x8c7b6800d12ae 0x27da4abc87d1c12 0x4341bd49f78132 0x3946a5833d06f7) (w 0x255c14c86b90076 0x42fa4abc87d0046 0x8c7b6832b206a 0x3bd269dc87d1c12)) (q (w 0x289438a830d07ca 0x1ae401d80e5067a 0x191c4ab8d3b0532 0xf9643e8e090046) (w 0x25cc49a8be91211 0x20cc5b149579f26 0x313435b83e496c7 0x2ec43e8e090046))))) (q (q (q (q (w 0xf9628d90a88177 0x1b4a33ec67d0019 0x163433e8be984a2 0xf944f183e50e06) (w 0x242c7e588f08cfb 0x2fa24f1c993126e 0x19f414c8f85220e 0x8c77d80bb0046)) (q (w 0x280e50185828cfb 0x1694128810b04cd 0x2ec2bd84ab0926 0x3eac4e9410b8cfa) (w 0x42c0738337001a 0x2a944f2867d0176 0x12b447a410b8cfa 0x99c84f82b484cf))) (q (q (w 0x22c445787d5113e 0x281c0c989e30e66 0x398c54842678c5a 0x3b6c75e83931d4e) (w 0x99c218844d0aae 0xb4c38985010016 0xd041a280230e2a 0x3d4c14c837d0406)) (q (w 0x8c50180e5074e 0x280c1d3849717d2 0x42c14c867d0046 0x6440c042678176) (w 0x34ac07283410c4e 0x193c08582990406 0x19f4552802304ce 0x39c86d87f68217)))) (q (q (q (w 0x1bf430589c90323 0x32085c0230216 0x27941f287031376 0xd02133c0bb0216) (w 0x27844ee83e583f2 0x15cc256c2990b16 0x99e13382990e06 0x19f614c8f850045)) (q (w 0x8a3fbc30d10a9 0x99e08582671f2a 0x3407384cf0af5 0x8c307860d1377) (w 0x42e08582670dfa 0x1694103810d132d 0xedc5ca849684cf 0x8c3238a03074e))) (q (q (w 0x1adc085887d0176 0x1696011810b13ca 0x265e4958edf12d1 0x31024e4cddd0e65) (w 0x409c4ab49e38052 0x1ccc457889f1302 0x5dc31684311302 0x3941be8c430682)) (q (w 0x280c1d384970a02 0x21f414c80230c8e 0x169405d8f530216 0x2ee011810b0d6e) (w 0xcac01c848704cd 0x313407381910af6 0x2ec37e860f0c16 0x2ee011810b10fa)))))) (q (q (q (q (q (w 0x8c6958fff2155 0x27ac464410b93ca 0x302133c94f11fe 0x7c1338555203e) (w 0x4bc1be80230582 0x427c1524267824a 0x2a2439988b10f96 0x2f0c0c08a010306)) (q (w 0x272447241818362 0x121e495898111fe 0x1c64169818112fe 0x2c00382670aa2) (w 0x280c092812f06fa 0x3941a083450046 0xa6450183b7074e 0x16040858f6d0406))) (q (q (w 0x99a0c0c0230176 0x1c0728341068a 0x3d4c10182990016 0x60432685811eda) (w 0x34ac01180bb0216 0x2e3c381410b8046 0x1a8c0c6822f0303 0x7d401a8241036a)) (q (w 0x60601a81808483 0x2422133c30f1421 0x1f2c15244978bf2 0x125c2d2c7251146) (w 0xe2c5004497a226 0x17e64cc8909126a 0x78416984971f8a 0x60c0c68267003a)))) (q (q (q (w 0xcec117827f0526 0x10b40fa89e50302 0x2ec2c086a3048a 0x3c84606818c8303) (w 0x90435181812176 0x101c2bd80351406 0x1024223857f085a 0x27947d38191001a)) (q (w 0x42c05d85810046 0x121c8318f088303 0x25fc39288a516fa 0x18bc1a287030526) (w 0x8c0858fbb0c9e 0xcfa120c0bb0b02 0x10b436981f50492 0x193c0c685810d46))) (q (q (w 0x22945be86dc83eb 0xb746ed42498e42 0x3c2449888eb120a 0x22a4129875b0492) (w 0xce42168721045e 0x1c0c149897f03ea 0x1a8c7dd862f0482 0x42c0c0864f031a)) (q (w 0x90605d85810046 0xd9401d80e503e9 0x634120842d2176 0x8c0c086a30c9e) (w 0x279405d85810216 0x6ee84981ba8303 0xa640b88be90675 0x8a421641f58376))))) (q (q (q (q (w 0x8c08581bb0176 0x42c01181f50302 0x1ba4379410b8302 0x2ec21682251a4a) (w 0x606011810b0c8e 0xedc0e081c71d3d 0x23b20ddc33d06fa 0x17e404c813506fa)) (q (w 0x3a8c38981c70bee 0x1ae407281bb0526 0x6442c085830c5a 0x191c4f280bb0d5a) (w 0x10240c080230216 0x64400686b9080e 0x8c08586ad13ca 0xe9c0918bea8303))) (q (q (w 0x3c8413986b90076 0x42c216857f0302 0xc42091c0230176 0x5dc1a0834307b6) (w 0xb04226862d162e 0x1c5438985510aaa 0xa6435c803b01ca 0x191c09180070016)) (q (w 0x42e05d80230216 0x48e4a7909f03cd 0x1c620c0cf3312b5 0x10bc2a8847503a6) (w 0x6ec5ce81c08377 0x3422584110996 0x133c2bd857f01ce 0x42c4f2803900b6)))) (q (q (q (w 0x2e320ddc0bb0046 0x6ec351821f1372 0x279405d86c10b02 0x19f40ddc0230216) (w 0x8a40de901083a7 0x7e44ec8341078e 0x74c14c842d0ae6 0x42c01b80390376)) (q (w 0x10b20fac0230176 0x7e602d816f0a5a 0xf6c1ef822f0859 0x5bc0bb86a303f2) (w 0x16e011805b0e2a 0x23520b7c9d90859 0x23220fcc90b186e 0x1f54120c8ff186e))) (q (q (w 0x260439982499162 0x5bc1be83a31eee 0x296402d864d003e 0x16040dd81d303ea) (w 0x2ec08586c1006e 0x8c08586b70046 0x183437e89ba80b7 0x2ee011805b0c1e)) (q (w 0x1bf405d81911899 0x16e011805b0c16 0x414c7f540bb89aa 0x42e7dd805b0b4e) (w 0x2ec02d90cb0d86 0xf5c1a1416f8046 0x3e320e9c9db0377 0x228c44e8829145a))))))) (q (q (q (q (q (q (w 0x29344b941f5a04e 0x38942178efd03ea 0x169c42184130962 0x4c40998ec083eb) (w 0x8c0fa8d9684cf 0x10c4281899683eb 0xcf41498e2503ea 0x4cc133800d1886)) (q (w 0x42c0b7805b01ca 0x5bc05d805b0bbe 0x5be862805a8217 0x16c0b786c32195) (w 0x210a0fac0230176 0x347d5821f0c4a 0x1b0c01d80e504ce 0x16c08581f502de))) (q (q (w 0x8c7e080230176 0xd0a0b7c9e50217 0x7d601d81ff04a2 0xd4099909b0da5) (w 0x1c042bb816f03ea 0x42e05d805b0216 0x5be02d85810bbd 0x1b4a0ffcfa50a71)) (q (w 0x5bc01a81330aea 0x2ee08580bb00b6 0xcac62182071b4d 0x16c5f880350b9e) (w 0x42e01180bb10fa 0x5be49a838b1211 0x8c05d86ad0215 0x173c6218c288217)))) (q (q (q (w 0x42c14c86b90076 0x8c05d887d09aa 0x42e3da80bb80b6 0x42c1f685f30e25) (w 0xec12280bb0bbe 0x8c02d84d51406 0x3412580908217 0xec85d842c84cf)) (q (w 0x1a8c05d805b0b96 0x8c085864f031a 0x42e0118fc1154a 0x340fa85cb1549) (w 0x1c0428c851b0aee 0x4332085c05b0216 0x8c08587dd074a 0x34aa085c0bb00b6))) (q (q (w 0x8c02d810b09aa 0x7d6360803a8217 0x2ec3ee85cf1549 0x16c08580230266) (w 0xe9610e82068657 0xf1e3988fef1161 0xf1c4858d9511a9 0x12c45b787f7129e)) (q (w 0x169c22384110826 0x42c01180bb01ca 0xf1e195849300b6 0x26043988b631161) (w 0xf6e54d895887af 0xf6c5ab8a9b12b5 0x2b3c2578f030862 0x4241a2807b1dfa))))) (q (q (q (q (w 0x1746148f1900be 0x169c1e3800d0536 0x8c3ee85cf0262 0x4cc072832b2136) (w 0xf1e02d810b0176 0xf6e24988910821 0x2c641efc827167d 0x26444a38973085f)) (q (w 0x264c21789488897 0xd142258b5712ea 0xa6c02e8c2900be 0x169c4a783db001a) (w 0x426c01187dd0262 0x2ec09980e50656 0x16c08585cf078e 0xf1c21883d6878f))) (q (q (w 0x16c08585cf0b4e 0x4cc195909b13ca 0x42e02d810b01ca 0x177c26a86b92195) (w 0x42c195c05b09aa 0x412c38a43c78046 0x704316844714f6 0x74a0e0c6470016)) (q (w 0xe4c4ac41d3806a 0x3d041c9d03116ae 0xd140bb862d089a 0x74c14c8c290686) (w 0x70426a887d0b4e 0x4cc3238b47173a 0xd402d85cf01ca 0x8c05d810b078e)))) (q (q (q (w 0x706011810b0d5a 0x30a418683450725 0x7043808a250e2a 0x191c43e83c70b9e) (w 0x169c01180bb0216 0x99c86640bb80b6 0x183402d84d517d2 0x8c05d860b0c1e)) (q (w 0x7063ea8af68217 0x42e011832b0215 0x42c072813303a5 0x2ec306860f0c16) (w 0x27f202dc02300b6 0x12bc27f40bb8d92 0x8c7a3805a8217 0x2412133c05b10da))) (q (q (w 0x2492195c91b18c2 0x3dac48f43938af2 0x243448d88d91232 0xc1475a8bdc878f) (w 0x175c72443d7836e 0x21c7508b8687b7 0x10be21d819d05c6 0x112e1d783011909)) (q (w 0x205c210854b1ebd 0x3439f85a71fa2 0xf6c40b803b0762 0x2fe2243c5131eea) (w 0x9a439f83ef020a 0x41618583b12042 0xebc18088a120f5 0x2bf224bc3db158a)))))) (q (q (q (q (q (w 0x14b6217843b0dea 0x205c24b84c5090d 0x366c767448787b6 0x121c2ea800d091a) (w 0x296a243c3db0a26 0x1236363803b0baa 0x13162978e2f16d5 0x13142b9c6a3043d)) (q (w 0x152c7e844c58a26 0x9142bac4c50e26 0x3b0c1d885a70b9a 0x247ba88170076) (w 0x12342c380511a6e 0xf6c243870300b2 0x161453340518a26 0x16424680510baa))) (q (q (w 0x144c38183db090e 0x15d4718807680a3 0x36d439f85a7048a 0x1c7ba88170762) (w 0x144c3818587052a 0x1661ed805113ae 0x175403bc4cf1d9d 0x1c14c80590076)) (q (w 0xf6c289870300a2 0x131202cc9d100a3 0x3f442a584731d2e 0x6c2d38245081a) (w 0xec1d881050e7e 0x3dd41ed8817092e 0x16402885870afa 0x17546cd807680b3)))) (q (q (q (w 0x1661ed851300b2 0xf6c01d86c71661 0x244a02cc05900a2 0x241203bc57103b2) (w 0x23ac4678945085e 0x245a03bcbb300ee 0x1de5d980770ae2 0x251c484842f11a5)) (q (w 0x2b2c03b898711de 0x2ecc185854b0196 0x133c38a87130af6 0x2b1439f80bd06fa) (w 0x16401c85d51b36 0x205c28980510bfa 0x161c2be8f7507b6 0x1b2c1ed803a80a3))) (q (q (w 0x144364805100b3 0x24b47d9892880a3 0x1c542a5865e80ef 0x231a082c3110e2e) (w 0x2e5c87e80a118ae 0x2bc416a90b306fe 0x2df43ad8fe31efa 0x229445487d510b6)) (q (w 0x3efc1a88ff51146 0x152c67640a1819a 0x9fc08280a1019b 0x161c59887031a6e) (w 0x169c02885130122 0x169c7e841058e7e 0x87c085846e83b3 0x1a8c0ec854b08e6))))) (q (q (q (q (w 0x282243c40d0036 0x42e42d380511766 0x161c39f86ff1c72 0x94464a824b020a) (w 0x38e424380cd006a 0x4142c3873f0dfe 0xd41288c950496 0x121e1ad82a48143)) (q (w 0x2f8a0ecc1d90e7d 0x342c1e3897f06a2 0x76414982cf060a 0x4142c3873f1142) (w 0xd41288c950496 0x144c050870300a2 0x1a8c10f8f5e8143 0x161c050854b0e26))) (q (q (w 0x92c1288513020a 0x161c2b9852e8143 0x13fa082c7130a26 0x87c78b846f0056) (w 0x76620686a30cbe 0x2c14e81c5067d 0x15bc27f846f18a6 0x197c351821f0b0a)) (q (w 0x369428981d90e06 0x1c5c05b8c910e26 0x161c2a7810500e6 0x944125873f0142) (w 0x196418840a180a2 0x2820e2c7130e2e 0x3b0a050c57d0d7a 0x1cf4095857b2186)))) (q (q (q (w 0x144c83281d98786 0x28481b80a100a2 0x10347b0891c881b 0x28605086d10142) (w 0x37ba206cd411f51 0x251c4b98dff10ae 0x10344c8893511de 0x152c1828d0b078e)) (q (w 0x3dec05e87130e2a 0x15ec065873f06fa 0x1aec28984cf0afa 0x2842ea858700a2) (w 0x24c403b892e878f 0x8bc0ba818c80ef 0x5d62c386a304fa 0xf4c5a482531de1))) (q (q (w 0x1f2c5be875b1efa 0x26f445188a51152 0x25ca0c6c35b0a4e 0x152c03b818d1f6a) (w 0x369203bc04f020a 0x5d403b81058a9e 0xcdc7dd86a30e06 0xf1c1dc8335065a)) (q (w 0x133c2bd8f170afa 0x1aec39f858706fa 0x144c05080390baa 0x286357807780a2) (w 0x2842c382c50499 0x2d6c80c40a180a2 0x41fa050c0770142 0x1dc05086c72006)))))))) (q (q (q (q (q (q (w 0x242453688d28143 0x5d648f893512e6 0x1fc20c6d04f00ed 0x121a126cddb1f5a) (w 0x3fd45d988a30f96 0x934129822f0306 0x19c433d892b06ea 0x4ac2bd8f1702ea)) (q (w 0x1c541e1854705a6 0x2f41be86c70e26 0x144c2c3818d0e7e 0x284082807700a2) (w 0x60e5ae85ec82eb 0x2d6c69c861500ed 0x27b405e418d80ee 0x5d436383050e2a))) (q (q (w 0x1de03b80a1031a 0x25bc48d81ad1d91 0xea050c8cf120a 0x3f145f14175848a) (w 0xa0416a89ae831b 0x42ca122c35b137a 0xb16482824d86b6 0x42e21e3c2e91171)) (q (w 0x3864168440d8526 0x189c7ac803a890f 0x2372246c6cb0d92 0x3da224bc8e3167e) (w 0x418a262c0770d92 0xa547c24527959a 0x1dc81d84c4852b 0x15c67b0873e898b)))) (q (q (q (w 0x24ac293869310e9 0x149c16289308a4f 0x14bc7dd805f12fe 0x153c6908dd70b0e) (w 0x131403b80510a26 0xef407289f6858b 0x26c295805c8a4f 0x2414d80e721ba)) (q (w 0x193c38a405d8a26 0x14ae36490368537 0x15d603b85738d96 0xa74006860d0e05) (w 0x23dc752890e8aef 0x1d6c24b825f0dc6 0x229c4548b7d109e 0x125e7fa8969114a))) (q (q (w 0x229c49490d51245 0x125e4bf8ff5092e 0x2864c880a11261 0x234c1bf81ad1aad) (w 0x25cc48488ef123e 0x2df459288e4835b 0x15e65668ff5114a 0x3eec050892b12fe)) (q (w 0x13141628d710b0e 0x15d403b87d100a2 0x2304764890e858b 0x50446445cb91ee) (w 0x172c27185ef0b9f 0x213c3ad892b12d2 0x172e7fa88a71152 0xb1603b829b0589))))) (q (q (q (q (w 0xb1616285290e2d 0x25fa2f9c64f0e25 0x153c2c380a10b96 0x15d42be84c500a2) (w 0x3eec56684968b97 0x1442d385f30142 0x15d42be84c500ee 0x3b0a24bc5cb0b0e)) (q (w 0x1b247af804f0012 0x172c2978077092e 0xd47a244978a26 0x5cc117827d0072) (w 0xdd42bb8f8502fa 0x3c5c24b830f00e6 0x172c2c3852f0d46 0x131403b80510a26))) (q (q (w 0x1dc35a8575058a 0x160a039c52900a3 0x161c73086a3043e 0x17542eb8fd90b0a) (w 0x101a0b9c05100ee 0x5cc3658f870d92 0x29ec02884a900ee 0x2e02039c07700e6)) (q (w 0x3e1c004800b0c1a 0x14426280770a26 0x14603b86bf00e6 0x3427f844708d9) (w 0x1da039cd270b0a 0x146028854b0f02 0x25f449f875512d1 0x25fc7e2905080ef)))) (q (q (q (w 0x5ce385888d0f92 0x87e1dd90910019 0x26444b98b0d128d 0x224c44f8b7d0e42) (w 0x8be4be8707111a 0x26444778b251269 0x31344d3800c84fb 0xdd67ed870a858b)) (q (w 0x125e451840794d6 0x25ec254c63d127d 0x1447dd897d045e 0x1afc2be85870d6a) (w 0x13160718ec2845f 0x25ec49f8eaf12f1 0x3c044c3457592ee 0x18dc7ea4577925a))) (q (q (w 0x25dc49f85cb8876 0x1444be85a7045e 0x17e61dd873e8bef 0x2fa33ec637127d) (w 0x1c846ff46a3803e 0x2234449889f10ba 0x8bc4cd8fbb0e0e 0x2232369c0510b0e)) (q (w 0x25fc4ce870b214a 0x1af435d89fe8dc7 0x1b8c374c2931a96 0x1ed41dc86e28f6b) (w 0x366c2c38f170da6 0x29ac77f46e38bee 0x308c55d47b59146 0x251c4c689350c6e)))))) (q (q (q (q (w 0xbb449147dd930e 0x1c1c385804d0c6e 0x1f747fa88a314d6 0x18dc2ff910c809b) (w 0x261c4a3898d1212 0x1c823eecac50d7a 0x13ec3408497892e 0x1341398ac50fba)) (q (w 0x2f42c28f170da6 0x161c371822f0bee 0x3eec3da8720809b 0x17de1dc86e8817b) (w 0x134369c05112f9 0x1b8e527909c809b 0x2f92374c389136d 0x18dc54a47b5810e))) (q (q (w 0x1323eec977127e 0x18dc4a2404d8afa 0x1aec5dd47f78c62 0xd4c6fd835c904f) (w 0x8be117897686bb 0x1072421c6c70099 0x1b14588441d86a6 0x210c02688578b0e)) (q (w 0x245c2bb89009087 0x2bbc20e845a8aef 0x138c36d868d0876 0x224c42e880f16fa) (w 0x1c1c446889f06aa 0x24543fb896912f6 0x8bc4bf893f0a3e 0x13435788430b0e)))) (q (q (w 0x3ee2026c6d30afa 0x109c120422f9336 0x17f4381441d91fe 0x127e24f85e488b7) (w 0x4012369c17f0e05 0x186c4c347f79336 0x10c444f885d0e52 0x1c24208888d1126)) (q (w 0x1bfc4ce800d068a 0x10342b590cf067e 0x3c5c28980912172 0x8bc2b6856f0b0a) (w 0x266c7c785871f76 0x81b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,131952670662715),(2,224854557343762),(7,4706034071855631743377242430300185),(10,1144050660432199899),(16,1315105519970877477),(17,136904634491092),(18,224855228514332),(25,222656339492894),(34,139653010489403),(37,71952436469305585431718450693019025430),(38,140202431127752),(39,10403119253),(40,140204444442837),(42,15167840403),(44,1148544913271013569),(45,1144051209248342203),(46,347129889444461672922601269521727754535059),(50,1022439721631121555),(52,1715924790650871833),(57,326709624541769969262948128554989126959250),(59,1117015866312892510),(65,93696436745360302324047897),(72,986392784549527699),(80,623994323614014674716771680368),(81,106398090135934631716003861),(85,84627500849882925092773908),(92,65591974179868388673921171),(93,140203236253883),(94,76171477301774766809522297),(100,616564265748172723577484288193),(102,136903493492905),(111,70125667467950870230540484),(112,873801142920011931),(116,67103463608385938268831900),(118,76472601789873624123146395),(123,1585320401457094685),(125,869299194036461723),(126,10330856755609085313032),(129,65289816507423682427240584),(130,136903493230745),(133,131956429430990),(139,210015244001311),(142,14094852773211955413023),(145,11364149218091417665596),(157,1261043631738003478),(158,1585320401456832537),(170,1121522766086627540),(172,4543794602070552273357612181078166),(175,1387141674337361955),(181,4464580473188065361940),(182,139103993241793),(183,9298023804342151118911),(185,76169411005167598867726356),(186,13825876126),(192,1531363525511020670),(193,1544788004810915872),(197,126457260343401),(198,76171182126845788119433341),(200,70730351788228314702241939),(208,1612345848115879971),(213,8892393620597372362925),(214,5111721873479586780809257636732993),(220,1121499123834806441),(221,70729171052474814881349786),(223,8523251547150365376687),(224,1896051181412081686),(226,9187451436740673716376),(227,1121528813467279513),(229,792319406472862316645365112869),(231,1116962530804588585),(232,208915598516293),(233,70729318639943150436868250),(235,64078676821784238590795835),(236,42373888991772661353137736653359988910),(237,93699573304412208104112187),(241,9187564039926034473129),(243,11364059124102127386674),(245,34155954726159423440871465),(248,65305667790159304571510178310860931111),(250,129208119836830),(251,25637666910),(252,11438125340071033815102),(253,103371643899063402742136914),(255,12618653926883651731526),(258,103915862737067),(260,132506722082992),(264,11806208975238511042597),(265,1657386792259289133),(266,25637666913),(269,29017208394613598349262876),(271,631416825730620733445635432610),(277,15906152610),(279,76171477301774766810022009),(282,11806208974138999431207),(283,210015244132399),(284,4464621031976212234296),(286,15975159617400802197542),(287,7121289991998519263407),(288,170436517363774),(290,563009331411738644),(292,210568691777598),(294,68723839262740),(299,13577312602188096593961),(300,96718234826095758131191840),(301,102770796199776928974577734),(306,188022796754963),(307,136903896236219),(309,767580858404659458988239634470),(315,72846488539933674329964712),(317,1080969476504428716),(318,911200040095977542840100946024),(326,15386372533259505950771),(330,127007687368867),(331,824257148703932567),(333,136904701313193),(341,14630772831),(344,136905372278937),(352,75264155594624207359910034),(354,70126220861262033367408786),(378,113262651236539),(379,96718530190178667869995049),(405,767595366769121160316886384678),(407,113945427931267151004442687),(423,441399498229973042),(425,1711436585461309485),(426,208915598368797),(427,1387144422713827369),(430,37783101119885884667658285),(431,208915598417949),(435,27718041697),(440,139101912703165),(442,25234423929),(443,14228742341),(444,8080633275471568978074),(445,138551351550124),(449,52177918696915032112346196160568066066),(456,1765453939111059511),(457,103370979861329241501843520),(459,7527140879617729355936),(460,54500619714577705045194296600331272200),(466,1053939631262097570),(469,596754805902723687135543804056),(482,3837386691974779183154),(483,756688304644497432),(484,9187514469540652957768),(487,186922681475101),(491,75264192600716638376313001),(493,140202430963871),(495,1535789601850638409),(496,1121523865665151129),(498,6936818042713255731354),(508,83419239239165634297397269),(512,8560262138234816569415),(515,28254322809),(518,337599989572097870310111955708579669164153),(523,6896229738623997239905925789351954),(526,1396221450084860056),(531,105565599031351),(532,25502392365),(533,8892199941622730186912),(534,15101288620),(535,31133455745708161044389913),(537,188022797180995),(549,631424684154186520116147323030),(555,2804229396314603143186),(556,1396151622572630041),(557,14094319715),(558,34156139382775537094877263),(560,99135754491495030840434713),(562,1540287703114391574),(563,4686035991409254162457),(564,2398355985748178894886),(565,136904768561305),(569,594281344819634416248291901576),(572,105565600006207),(573,25569517630),(577,896368328770778159954463834154),(579,7010587004609114628248),(581,684598826111565879),(582,9408888943310991188121),(587,100063947726956),(589,1724931989905776690),(591,1585320401457225797),(594,15200603549482059644996),(595,131956429430987),(596,109959283875945),(598,1139531114798669978),(601,130306356609221),(606,13577312604388730855503),(608,6973698017312745242760),(609,15938410262035792740422),(610,579423041849166354041235824787),(611,8560262141533687939208),(612,8560293671679284551816),(616,1004412131129745566),(622,1558297154224300058),(624,1585336895406874701),(628,1414199006632304682),(637,72846488539942471228522672),(638,72543851211628798138712224),(643,216059739791394),(644,1950105369640615955),(648,1878054926790713394),(651,117112149917858),(654,119860996235427),(659,347125237146476418160300480383108611506322),(661,1148544913270857902),(662,103366957935122991328600089),(665,3121467),(666,125731753547593655125327897),(685,74961665934849711573115017),(691,1387144423384752147),(693,7527140881267734954138),(696,1148539964596084910),(697,140203236483259),(698,1612420623699329224),(699,76170813002788939651555430),(700,4868273538927417340828384756596801),(705,8560329705973794521246),(713,1085497818096607445),(715,139104395993275),(718,138553499271380),(720,8485970702150018965577),(722,562982942528651300),(740,38084705520614419095470110),(741,66527366463561),(743,83569393803297),(748,139653010940122),(750,140203907661923),(757,1932097572764778528),(761,136904701575337),(763,9408924965511141712045),(764,140202632241327),(772,14905446649199556313122),(778,140203504689339),(799,13577348635932918030377),(801,109962438058089),(802,27985420347),(813,136905372803144),(818,14630527071),(823,1121520016569147575),(827,105563317280823),(830,109959283810407),(841,229256563884097),(843,136904701452472),(844,136904768757913),(849,60453080139243292447654036),(850,2096693379371736322952818771661231999622719710857624141865),(851,131957302050973),(852,130307833209004),(853,138554573168797),(870,1720498216380653640),(871,11437553318590417354777),(873,115460667695267),(881,1697925786579591233),(884,255039224581533808241873838098),(888,7010605019007892521111),(893,237501088940082),(910,46733606739993),(917,9335174003719872667816),(923,1720444882952659003),(924,210015244263455),(928,3800475159739217780754),(929,213859441066002),(930,216058464321554),(931,216059135492124),(932,218257487577106),(933,220456510832658),(934,222655534088210),(935,220457182003228),(936,224855362748446),(937,27985944701),(938,544997683829129289),(939,7010609527555859275949),(940,22885146684),(941,3547457),(942,188572754493472),(944,3252489),(945,213310356422684),(946,2878034374362090684444),(947,217708402933788),(948,220457316237342),(949,222656205258780),(950,126941195826498353548836900),(951,213860246470686),(952,136905372475561),(953,217708537167902),(954,233103042428978),(955,227055728476210),(956,58337681405931764070031520),(957,231453774987314),(960,136904701575369),(962,23576045938027306682605586),(963,3350807),(964,140202632241311),(965,3449113),(966,3514649),(967,3547417),(968,3186971),(969,3219739),(975,235302065684530),(976,128656686538949),(977,3219749),(978,161083554103324),(980,3252519),(982,1121528812863496361),(983,25703718971),(984,572025878461554747),(985,3547433),(986,108211478896886719464267801),(988,29231214808626033813761762493379106538569716686866),(989,164382088986652),(990,3514711),(991,3514715),(992,3547451),(994,136902688039065),(996,3416373),(997,3449141),(999,3547445),(1000,136905372786872),(1002,3449143),(1003,2941239),(1005,3547447),(1006,1612415123858595938),(1007,3416379),(1009,3383643),(1012,23576414949485369715179550),(1014,1139516821147672730),(1015,9187518980837935972488),(1019,9298276037814302589049),(1020,3416411),(1022,208915598811213),(1024,2679109),(1026,3252551),(1028,1878129702909657138),(1030,14130777970944869097497),(1031,3481929),(1032,3514697),(1033,3187019),(1034,3219787),(1035,136903493427353),(1037,229254751731762),(1038,6715299441656187068475),(1043,1148550411030372526),(1044,3449173),(1045,382838957433831449),(1047,3579091733748965105689),(1049,3449175),(1051,9371954912322102182040),(1053,27505866598602031528951835),(1054,13020618931),(1056,96717644530287597978984473),(1058,4686035991409254129689),(1062,11364059124102127386683),(1063,3514721),(1064,96718234826097957422948393),(1066,1121523314298650777),(1067,9408897943915122352302),(1069,3449191),(1070,3481959),(1073,136903493353625),(1074,3121515),(1075,3416427),(1076,11437233557518980341782),(1077,3481963),(1080,70125556787483129102762137),(1081,4169450608248899772489),(1084,3023201),(1085,136901613240344),(1087,208915598770235),(1088,972894631594852509),(1089,981884784526180375),(1090,131957099831405),(1091,140203907604699),(1092,136347026006057),(1095,544988887534469152),(1100,65289853509024612403929224),(1101,65289853509026811628535944),(1103,3416445),(1109,3137905),(1110,129206912049330),(1128,8634062630276407222431),(1131,229254751731767),(1177,69827377856574),(1229,136355549855849),(1230,105565331071033),(1231,8855473099851233566804),(1232,206716307120231),(1233,8560329690579088072873),(1234,1693419987928932408),(1236,65288746528717261354745992),(1237,13873032512901389017143),(1238,4464580494080531169330),(1240,25301065836),(1241,215509513912350),(1242,2877989338365145890834),(1243,31132717844420014532444178),(1246,208915598770241),(1247,210015244214327),(1248,139104127639708),(1249,34156139369264188121423945),(1250,544997684500291657),(1251,3383607),(1253,158883859677202),(1254,2804202360970796040210),(1255,25692477869171840758489106),(1257,1062978719374139562),(1258,186922681647129),(1259,17114685598),(1261,13020651699),(1262,139101912670395),(1263,1139541013624758459),(1264,16980336812),(1265,138552223989949),(1266,14698569890),(1267,3137877),(1268,129208120131762),(1270,140202699612334),(1271,139103993036971),(1272,2810197),(1273,93695551328666912121307177),(1274,11437260579666835947545),(1276,3800380596242677555223),(1277,1765463286167887918),(1278,140201558532283),(1281,8560329705973794463902),(1282,23019364417),(1283,1121523314097201315),(1284,13356089502),(1285,140203236319390),(1286,1612413472376422503),(1287,14130498728526183063577),(1289,76170997623372957215072426),(1290,8782808302992468426925956108288060),(1291,1765463285496799278),(1292,188023401308239),(1293,20871897150),(1294,3137879),(1295,572008835226058814),(1296,1612345848116297807),(1297,136903694753975),(1298,136904768495799),(1299,13208337187768711635017),(1300,3088753),(1301,544992736429490246),(1302,3383679),(1303,3137913),(1304,25301082174),(1305,3416405),(1306,2793801),(1307,207263646761028),(1308,140203504943297),(1309,3136315818489749471257),(1310,3514709),(1311,25703686200),(1312,70126220762173494508462216),(1313,140203907465374),(1314,27918278712),(1315,544982289659396116),(1316,75264524646595421894131848),(1317,8892199941622528811168),(1319,3121529),(1320,25301065788),(1321,27717001310),(1322,20737679454),(1323,136904768495785),(1324,136904701386921),(1326,186922681532441),(1327,869297544769233046),(1328,8892199942722040438944),(1329,227057674731582),(1330,9187528014428355788997),(1331,8634076146023561117843),(1332,18611017479185178991377928238252908562),(1333,3449209),(1335,186927177965650),(1336,4686017992406457630776),(1337,139104396091548),(1338,210015244525647),(1339,72543371461158397644308592),(1340,1720444882751447102),(1341,136905372786904),(1342,5050874652527313751881152891879560),(1343,76473745488014442264756411),(1344,23690469470),(1345,210015244525630),(1346,1148521271623344282),(1347,3121493),(1349,139646365843516),(1350,190222021910554),(1351,12987016787982039982112),(1352,6715299458698818625590),(1353,210015244394575),(1354,1612345848116297801),(1355,7121285486749557342374),(1356,3383639),(1357,51682751332372),(1358,210562785624134),(1359,4685936918815662743614),(1360,1720444882952658999),(1361,1720444883153985591),(1363,869298094726373530),(1364,828762948695810071),(1365,210015244263479),(1366,4464580486933705687060),(1367,1720444883153936439),(1368,544992735221284920),(1369,193520556793888),(1370,9372026982013318463688),(1371,27918278760),(1372,206716306726967),(1373,25233924161),(1374,9335137974922719461552),(1375,16175128734),(1376,140203236114590),(1377,8892344075503443116185),(1378,140202632290487),(1379,562982942528651284),(1380,1121528812863299737),(1382,131954818482281),(1383,14228693186),(1384,140202632339649),(1385,77077581330120440196440217),(1386,70126220802705891154796680),(1387,139104395894972),(1388,139102516682941),(1389,139104395894977),(1390,264946674236744959268122492955),(1391,104576031423285595711430699),(1392,16175161470),(1393,25502392385),(1394,544992735221399577),(1395,1540287703718445129),(1396,22817710105),(1397,25233924121),(1398,1387175210046152740),(1399,196819561537603),(1400,1441187618846335008),(1401,1387175208435343380),(1402,886397410731393649136785350679),(1403,1396151622773956630),(1404,767586904140674781940600422438),(1405,11806208971939237896224),(1406,1540276157235519513),(1407,4685752248689140056102),(1408,5608382191298199044134),(1409,3615985221895981555737),(1410,93694149362606511313272854),(1411,1121523865664954521),(1412,26106028066),(1413,563012083076890704),(1414,13577312604388730871881),(1415,11437274092115052650518),(1417,25636626529),(1418,7674750867053080543337),(1419,1044962120432017571),(1420,22817710100),(1421,9187302805307043135638),(1422,1035948325047058552),(1423,4612095892726682681364),(1424,193520556793936),(1425,22817710148),(1426,13577312604388730609705),(1427,572007186159820825),(1428,1540282755110592537),(1429,68312352435422232300568732),(1430,544992735221301270),(1431,140201558548671),(1433,2810167),(1434,206716306726937),(1435,70730646814520908402647144),(1436,3137847),(1437,38386863053415099488682022),(1438,34156102471260893316792361),(1439,1585329197751713865),(1440,13208337187768711438377),(1441,13208904694653712138338),(1442,8670992136225057816730),(1445,1612347497450889286),(1446,563003286044147771),(1447,563003286043983904),(1448,563016481123401784),(1449,25569517662),(1450,69827377856606),(1451,69827377741884),(1452,4685981960860726992969),(1453,139103993290939),(1454,2892119),(1455,25502392379),(1456,1540282755714572313),(1458,207266331328572),(1459,4612194984015730016298),(1460,208915598811243),(1462,1540287702913064982),(1463,918840439406518426),(1464,767553957074780194301421215794),(1465,13208350699117684908079),(1466,25637372031),(1467,572013783833788489),(1468,210015244263483),(1469,207274854842554),(1470,3481969),(1471,188029843783762),(1473,25301082206),(1474,27717795967),(1475,108202661326181395658629161),(1476,3837386691975584563270),(1477,3837386691975584563273),(1478,124258908389563),(1480,1121523865060974745),(1481,4686036004053637849110),(1483,562985691710414870),(1484,28723634270),(1485,23019380830),(1486,124258908332215),(1487,13577312604388730609711),(1488,855786745819873430),(1489,1531270604764946455),(1490,13245041498890372005926),(1491,65288783480752204265234568),(1492,197368646090822),(1493,9408681751339450286230),(1494,3320756231030534529047),(1495,441404446032314418),(1496,869295345343127705),(1497,12483739699),(1498,1585320401457127455),(1499,140202632208543),(1500,1148531167630713006),(1502,12986944728737325310021),(1503,93694149362606511313272870),(1504,11437445232199628939305),(1505,9187383865151929393302),(1506,69827377741889),(1507,112712828297402),(1508,1540282755110805583),(1509,16980385964),(1510,16980287660),(1511,109414226288823),(1512,210015244181535),(1513,1891580569482674205),(1514,544987236656414742),(1515,1040435979809480854),(1516,14094177263506634293307),(1517,1720480622986649659),(1518,8523251547150365376681),(1519,167680758104094),(1520,136902688039081),(1523,119860995194963),(1524,1144046262452601023),(1526,123156108107928),(1527,8744801627218759721096),(1529,1058450378654703779),(1530,572023680109650011),(1531,1612345848115945507),(1533,954846689523851287),(1534,136902687924377),(1535,4685981960860726968368),(1536,855787295844130979),(1537,1121523864054464665),(1538,1612347497383510054),(1539,139104060186811),(1540,1540282753298620441),(1541,1040426083265339557),(1542,9187397389146964590761),(1543,1067459227311112376),(1544,1139516821349032120),(1545,61146779975912190292852171955702579228),(1546,23019364412),(1547,423376851571097625),(1548,8228117156068496638111),(1549,4169446102448839516201),(1550,188022797328454),(1551,188025011920966),(1552,25502392349),(1554,9335110951675620638893),(1555,16175161502),(1557,855787295844221085),(1558,69827109331000),(1559,65289410679062857581273236),(1560,28253823032),(1561,25569468472),(1562,563016481123041336),(1563,170428463505433),(1564,1085497268139319472),(1565,1035927981531652261),(1566,193520556580895),(1567,65289410679062857581273238),(1570,11806353092076257107993),(1571,9187518984687434784937),(1572,1720444882952609847),(1573,14094177265709348806750),(1574,15504007314),(1575,1144019870682701883),(1576,1612347497450889254),(1578,122607761555607),(1580,873798943896707223),(1581,1540282754305286169),(1582,34155733437280435375947804),(1583,96718677547955176495046704),(1584,11437260581316170539046),(1585,139653010899039),(1586,105565599555647),(1587,1117025214377279707),(1588,188022797328406),(1589,69827109306424),(1590,11275280441),(1591,22817710109),(1592,155586130198558),(1593,136904768413849),(1594,136903694672025),(1595,15034171487),(1596,1008926177526276180),(1597,3763473600595984924690),(1598,58492968678424516077044824510010982424),(1599,22971951954095916701679640),(1600,1017928978265587907),(1601,572011034853228594),(1602,69520245219352135603650710),(1603,1270046982970499095),(1604,1531278304836460615),(1605,136903694753945),(1606,155585324793874),(1607,229254751731771),(1608,136903493345433),(1609,210015244525659),(1610,13825794206),(1611,28714792440736857998065692),(1612,13423403202),(1613,911221796074861255639658176578),(1614,855786745887121574),(1615,11437553315291949621270),(1616,11806425149670295035945),(1617,38387195081297627378499625),(1618,23019364411),(1619,4685909879624370192409),(1620,70125113998057619821199513),(1621,1544796801105379401),(1622,1008926177527169213),(1623,572019281593352265),(1624,8518876981115223087131133028556850),(1625,13208350699117684908073),(1626,96718234970215894344867865),(1627,13577312601639481843760),(1628,229254751731747),(1629,1135037411111706780),(1630,1585320401457225801),(1631,572023680109625400),(1632,31132717844412317951049746),(1633,1878059874593038386),(1634,1148521271623344298),(1635,139103993241788),(1636,227055728476219),(1637,1387175209643384873),(1638,139103993036956),(1639,28186763361),(1640,210021351678049),(1641,1080967826297438376),(1642,1004408832393609375),(1643,11363577191111296696349),(1644,1387155418434175005),(1645,68726054076475),(1646,11806353092076055756831),(1647,188022797279254),(1648,1896074272699867186),(1649,7139648369265570307300319761235992),(1650,136904701452441),(1651,235851754487840),(1652,572010485298929714),(1653,113262651236535),(1654,136903694819497),(1655,1531270608053633043),(1656,487301631484059932586579860380762268467218),(1657,66526158192659),(1658,1387163115082678308),(1659,69827109044280),(1660,382838957433831444),(1661,9371810782839703584831),(1662,37222684203469734474816235675532574770),(1663,4685936899572464279593),(1664,27203266064684668397215762),(1665,4685954937063872184382),(1666,69827377741883),(1667,69825901248591),(1668,25636626511),(1669,1080990367829262441),(1670,22817710099),(1671,155585995964444),(1672,188022796804115),(1673,2804202359321729925138),(1674,136903493492920),(1675,4132561623149539852316),(1676,209465488687166),(1677,963211045193030827897044484118),(1678,69827377766459),(1679,792319407653467451461401509913),(1681,1765480878152605755),(1682,1941693),(1684,12765570287405265018909),(1686,129206710657187),(1687,129206710624419),(1688,13577312603838974894153),(1689,93696436758871651297673241),(1690,11806488217657465593881),(1691,124259512279187),(1692,9408974513905283350715),(1694,68727597391928),(1695,11806488226453558616105),(1697,2892123),(1698,12027736557651680100423),(1699,188022797279302),(1700,1585377027581288542),(1701,855786745484386458),(1702,188022797148227),(1703,3615931167705068355609),(1704,544988885588361245),(1705,13577312602189237690437),(1706,1612345848115830819),(1708,1711436581904424997),(1709,1896067125874008089),(1710,208915598811181),(1711,1747605571018563643),(1712,1062978718233223331),(1713,13209409045030117294153),(1714,139103993340097),(1715,1878059875398467634),(1716,4685981953161528041513),(1717,27986133017),(1718,16980287578),(1719,139103321989309),(1720,136904298897592),(1721,1860038329258098762),(1722,8634112164370051825758),(1723,12654718649889257062408),(1724,28186763326),(1725,29621818896381852936192025),(1726,136903493099584),(1727,8301904131263286288537),(1728,72846340934460285912662152),(1729,1396151622572630038),(1730,186923084324889),(1731,170980635459634),(1732,3800349060048760324114),(1733,75264524574546076341141640),(1734,12654934865557425012774),(1735,31435871780657390866972694),(1736,983018086744087238368238649385),(1737,1008928924963709084),(1738,51682751209497),(1739,70126220825230486764150952),(1740,1121515067961442473),(1741,140202632290491),(1742,3579091735399373479961),(1743,436900846606229529),(1744,4169428084752600703049),(1745,13208350699117684842537),(1746,136903694557337),(1747,1004406083547381919),(1748,93696436785893249061896230),(1749,68727597441080),(1750,210015244181551),(1751,207266330976285),(1752,869295345141883030),(1753,1585329197751689289),(1754,140202833830078),(1755,102770500966292360578662429),(1756,186922681638989),(1757,126941897095523625045860396),(1758,9334921800491271078058),(1759,544989436686303282),(1760,140202833617055),(1762,1540282755110592543),(1763,136904298733721),(1764,15975132599651529965590),(1765,544980639586648086),(1766,25502916733),(1767,1121528811856789657),(1768,75264524651098472839561368),(1769,68311909709049317496742046),(1770,13208377722364716572713),(1771,1121523315305283753),(1772,170428664832031),(1775,1144019871287656606),(1776,27985420353),(1777,21542969409),(1778,13208337187768711766095),(1779,8670825501388973662362),(1780,123157785935999),(1781,186922681647133),(1782,96725429056287803458338861),(1783,111225344837134234891591721),(1784,186923084324884),(1785,210472778962622732014591377426),(1786,170979561619478),(1787,8892344075503443386521),(1788,68009198652322638539915417),(1790,131953878958207),(1792,197367840686102),(1793,1878054926387994679),(1794,188022998654998),(1795,210015244476478),(1797,7121298997547969536153),(1798,188025011920918),(1799,126455112851618),(1800,855784546461073431),(1801,188022998655046),(1802,1540287703919845449),(1803,25636626523),(1804,10403119255),(1805,767559398163359709213340688439),(1806,1121528813467541688),(1807,136904701649097),(1808,136905372737737),(1809,10330428913095199105044),(1811,1040437629345521833),(1812,188021991923734),(1813,72846304040963891955007624),(1814,193522570109008),(1815,123156108132504),(1817,544992736093814834),(1818,104466155389085),(1819,34155032438498081972142108),(1821,125732085710593518691868713),(1822,1585320401457127453),(1823,1396151622773956646),(1824,122609707712663),(1825,436900846606229533),(1826,6288170956947120013103123057229862),(1827,8892393620597372362921),(1829,36573843407512661087682610),(1830,68726054101051),(1831,69520023853916902279889046),(1832,136904768413865),(1833,136905372393641),(1834,37783101313563758791450665),(1835,70126184012814281074090120),(1837,15347970323293260890137),(1838,29621708125840470060711961),(1839,188572821504050),(1840,124808261599429),(1842,124808798503109),(1843,1121515617717026965),(1844,3837386691975584587849),(1845,24093122657),(1846,8375691108658105884822),(1847,209465086189671),(1848,4169446102449645043785),(1849,206716307120201),(1850,72845197051658138817970329),(1851,1711436585125814331),(1852,27717001295),(1853,8523265061247782371497),(1854,4612231016109069238317),(1855,65304572485564695933512841149601251346),(1856,1396182409099534358),(1857,1121523865061089433),(1858,1531270608053706825),(1859,66527433498692),(1860,1540300898462031945),(1861,11363757335096391557140),(1862,14093884482799194873911),(1863,210562785648662),(1864,2804229396314603282450),(1865,139102919368898),(1866,107212853936277),(1868,9408708772937214533798),(1869,1396146674501730326),(1870,855785096552456355),(1872,13245014476742516326422),(1873,819753550150434983),(1876,1148520721666203814),(1877,1387177409069375524),(1878,11437553315291949621286),(1879,1612350796187099209),(1880,1558297154224300106),(1881,107214867447987),(1882,574474002033287802400930152614),(1883,1080992568866095295),(1884,122609372291223),(1885,255045270243739620958341095474),(1887,616563659809352239834249511062),(1889,70730351788228314702299290),(1890,3948071662765442908210),(1893,123157785346099),(1894,959373384130699413),(1895,67103463608383188885553298),(1896,136905372541081),(1897,563009333626552370),(1898,14228324501),(1899,9187559539076863951001),(1900,1121515067961434281),(1902,31132459558475586653667358),(1904,4685914399168258359346),(1905,572025879401078843),(1906,8892199941622528843936),(1907,8892393607402762928297),(1908,4612231011161266937911),(1909,8302034751047790502041),(1910,13577312604388730871887),(1911,1827007),(1913,107212988154007),(1915,15101239468),(1916,70126220951332925597876386),(1920,563016478237351991),(1921,75264155603631956639121576),(1922,69827109388385),(1923,1445724207110955067),(1925,7600914342914796273814),(1926,11437846119095173709927),(1927,1053968771340230803),(1928,1148550410828996782),(1929,9372067518257852506171),(1930,36574175471427834085908539),(1931,14698586284),(1933,126455112474729),(1934,50779053851881583470403639),(1935,139102516650171),(1936,112163139592379),(1937,6198614972153513599031),(1938,1148541613863608494),(1939,140203907621057),(1940,140203907203230),(1941,8560329705973391835302),(1942,69827377504311),(1943,103372529342778942411227218),(1944,136905372639433),(1946,864791194214801465),(1947,1121513418693992617),(1948,136901614297225),(1949,1042376645943762611114231652402),(1950,8523224525002509721750),(1951,17114734750),(1952,1121528811856863385),(1953,1121515067961516201),(1955,17114652830),(1956,27985420396),(1957,231452902572052),(1958,4706091024656767464244714648445094),(1959,1585399025263771742),(1960,27986460864),(1961,113262516986039),(1962,623979815101771830469128028185),(1963,7010591510957521100953),(1965,9408663729243554046105),(1966,8523301092793580413097),(1967,7969952822025031712914),(1968,1148531167496429742),(1969,1693479915003781176),(1970,14351828114618972332050),(1971,4612172442925231693850),(1972,140202632396983),(1975,70125519893996081396629640),(1976,72846303896839356083912840),(1977,7121271975400449630368),(1980,842270998262964375),(1983,230914488254526),(1984,15033426015),(1985,17047486559),(1986,127007687327907),(1988,837753097467387927),(1989,1144050659827318879),(1991,15705358435),(1992,1144046261780742239),(1993,1144052858850607199),(1995,25234964584),(1996,8670956115125022974135),(1997,9298023806543925813352),(1998,1612417324895764584),(1999,13208688504274177286242),(2000,3800349064997367988247),(2001,1053968770869780564),(2007,139653010636968),(2008,15385719596536963793082),(2011,12483272765),(2013,138554573144173),(2014,105564391481393),(2016,127007687401635),(2017,563016481123082296),(2018,12885925949),(2019,864760955832991806),(2020,1711499815500619836),(2022,136352328237113),(2023,986394983572717723),(2025,1053968770064654440),(2027,62266690297158011813347483),(2029,12214804537),(2030,111613651992722),(2031,932350688801276086),(2032,1414166021283471386),(2034,103370979834307643737620538),(2035,102266796236863),(2036,105015843971218),(2037,25503432812),(2038,229265087791338),(2040,136353669775428),(2041,139646366220350),(2042,208920095703165),(2043,544992736429457481),(2044,75263934305761713915961535),(2045,8670969634170376544442),(2046,136904298651801),(2047,8670969634170376511647),(2048,11806461178467313999920),(2049,140203504689335),(2051,846779545692692634),(2052,1121515067961319577),(2053,25302106298),(2054,9372026969915737309268),(2055,63475763668198435427893396),(2057,102262970982504),(2058,628941247625155860835183870034),(2059,9408974513905283481787),(2061,1896141901188890718),(2062,8855491097757337100342),(2065,140203907342523),(2066,8707921672961711890605),(2067,25502941309),(2068,206720400826472),(2069,9408681751889541669027),(2070,2804229396314603225116),(2073,6287846589754242737875686651215903),(2075,1148538315328676014),(2076,7084387493899240202298),(2078,139654084739231),(2079,15705137349),(2081,210018935758907),(2083,7084387493899106459752),(2084,210023768080566),(2086,75264192569183745544298681),(2090,139646097752158),(2091,1062978719843958959),(2092,7822284278442500808763),(2093,1540282755311919129),(2094,23019380833),(2095,1878054926186668087),(2096,1878103311409496146),(2097,13577668421745246044264),(2099,4464580486933705687065),(2100,103371644034197779305365586),(2101,1008889885857603607),(2103,103371643980144688172253238),(2105,8302021225953847820442),(2106,3407821181341525858087600866607128),(2107,103371791337882714293026871),(2110,1008908579635978298),(2112,139652204838995),(2113,106663500800151),(2114,7121298993149453271193),(2115,13577366650333239771184),(2116,927842140230459543),(2117,7822284244908738379840),(2119,139654084378792),(2122,11437846116895210397755),(2124,105565331120191),(2125,1058450378587398298),(2127,1490995),(2128,229260389007442),(2129,6715159835566370603064),(2130,27985969277),(2131,1148550409956614327),(2134,140203907596471),(2135,13208904684757167439970),(2136,9371999958216128135272),(2138,1540287703718469705),(2142,210563054059575),(2143,132506654982302),(2144,8486457146985136504882),(2147,13422616647),(2151,855786745148760218),(2152,767592344971126034494074978376),(2153,1540357530626621534),(2155,140203907596475),(2156,1540357530625753161),(2163,124830888989088999701184610),(2164,58337681405931763935813792),(2165,126039372086843656125562939),(2166,105565599539261),(2167,140202632396993),(2168,1630362445917511754),(2169,124830446366334613743075387),(2170,131957100691615),(2172,12885893177),(2173,12544740833309256990774),(2174,767593552125670840301001302066),(2176,8634112170971081154664),(2177,128656552321218),(2180,1787985683558973458),(2181,255045269800963724391762772009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2304538 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15bc78b90cf043d 0x1cf42068421045e 0x1b2c125804d0b0e 0x175c2ea803b00a2) (w 0x388a10fc05112fa 0x3f22117c14105be 0x1fda16fc66910ca 0x15cc206c58700a2)) (q (w 0xef40728d4a8adb 0x1442b6897c8adf 0x1534003805c8adb 0xeec3ab405d809a) (w 0x17561848c3e8ae7 0x87c2b68fe90e7d 0x1ca40718ac08e53 0x6c58a40e38d96))) (q (q (w 0x1232394c54d0e0e 0x22647af8073016e 0x3fb444687290a5e 0x111c381829d1eba) (w 0x13400680e90c1a 0x129c2b685870b12 0x87c28980e30af6 0x2de005910280e7)) (q (w 0x161405b8a6700e5 0x87c28980e30af6 0x10247614073881a 0x1cc4be40b7899a) (w 0x234439f407380a2 0x144c36480e38076 0x3a610f86cb00e6 0x10267f6888d2051)))) (q (q (q (w 0x3c3c87a903f1d9d 0x161c074899b0812 0x15b410f80510a26 0x15f4028897d00e6) (w 0x1cc42b86c700e7 0x266c8058f9681d3 0x3a402886bf0b0e 0x2104495407380e6)) (q (w 0x25a446488e51f7a 0x427c0b940e992f6 0x87e78d8f9a82e7 0x1ca204c64918cd) (w 0x26740b9440d910e 0x87e10f897c82e7 0x37a246c6bd00e5 0x5cc4be40df89de))) (q (q (w 0x17c04e80c282e7 0x11dc00c81730626 0x15340ab803b09de 0x3c5c2fb85890b0e) (w 0x1340288409091a 0x37c2bd40c380e6 0x30a06fc19101ce 0x144c2a680df0f12)) (q (w 0x14402680730812 0x81c66240c3881a 0x144c02e80de81cf 0x1760398587009a) (w 0x17435d85270075 0x30c2c48f170bee 0x14402680730812 0x10346cd848d081a))))) (q (q (q (q (w 0x30e57588c880bb 0x1cfa06fc0b70af5 0x1cc28986bb03b2 0x55e02e848d081a) (w 0x11b400c8449043d 0x55c2b884ef08ee 0x14403984090b0e 0x153402e848d081a)) (q (w 0x2dec061404d809a 0x1742c3805112fa 0x131401d404d809a 0x1234413804c80a3) (w 0x38a026c40d00e6 0x144c02686bd0d76 0x142026c40d00e6 0x1abc02640518012))) (q (q (w 0x24f2026c57d00e6 0x1764b5894d216a 0x1dc4a28bbd03fd 0x225454c884f12d2) (w 0x1ce3838ff11116 0x27e40c98ba111fd 0x3144220843f00fa 0x253c4bb8d4719be)) (q (w 0x222c54c889310ba 0x1de1dd89790e0e 0x169c061c99b2202 0x33ba071c6cb009a) (w 0x37643fd8d891936 0x140c16a8d1b0346 0x25f20abc43f0882 0x1344a740e381c6)))) (q (q (q (w 0x23cc5108af482e7 0x1ba45b841ff922e 0x87e28786f905c2 0x8a189c34708d1) (w 0x38c02684098d96 0x1036873888a81c7 0x36aa246c67d12ed 0xa0c40444cd85da)) (q (w 0xe0a293c88d122e 0x1be42878b0903de 0x1af407143838f22 0x245c21f81fe81c7) (w 0x43ac48d41ff9992 0x38e36380e28adb 0x27b22b8c4db0c7d 0x68422b40e381c6))) (q (q (w 0xf4c10683208343 0x27e429e420d8692 0x87e21f8441043e 0x3b72190c4a71edd) (w 0x14c4241881b03de 0x219c42e8b4b15de 0xd26383888d1126 0x21744e38aef1c35)) (q (w 0xb8438788931116 0x271c14681568a63 0x2bbc445888d1466 0x224c5be853710ba) (w 0x16d43b988ff0e0e 0x186c510896912f6 0x21744bb861d152a 0x55e7c787071126)))))) (q (q (q (q (q (w 0x2c432e84730fb9 0xd0c04b8fd7016a 0x55c1498ea905a2 0x1dc4bb861b0862) (w 0x217464a824b0122 0x266c7c787071126 0x13411880350072 0x5cc1dd86c70d96)) (q (w 0x1ffc64d8e8680ef 0x25f2048c5b50ea2 0xd2448a407780ee 0x30c2da87511032) (w 0x21747c78a210462 0x25a44cd87071126 0x1dc58e855d12ee 0x1b1c4bc804d0d96))) (q (q (w 0x26cc2b881a880ef 0x181430387450f4e 0xadc40d808b011a 0xb841bf8289177e) (w 0x271c4498b7d111a 0x43cc44540979116 0x38c2fc40b1809a 0x2b1482f88fc8187)) (q (w 0x20220abc9291226 0x2b1448083498512 0x7fa29bc92d122e 0x244495853d158a) (w 0x28844e28b4b15de 0x8c407181570a6e 0x2234449885d16fa 0x2c74383888b1532)))) (q (q (q (w 0x55e7c78503009a 0x24bc0ffc3b10e7d 0x1dc36380e302ae 0x5cc06186bd1336) (w 0x1b1c05840778d96 0x266c38380771236 0x1340618b1d0d7a 0x16d46e240778d96)) (q (w 0x372c159861e8163 0x24ac266897e82af 0x14de170892a8463 0x26442ff840d1341) (w 0x156c236440d931a 0xc861bb84a70642 0x1a2c1928bad056d 0x30d43ef89c70d12))) (q (q (w 0xb84446888b1b5e 0x23e41a58ab90512 0x25644888953124a 0x134204807686ef) (w 0x9646378c5c80ef 0x28cc427875b0bde 0xb6c4468895112e 0x1f474042598e0e)) (q (w 0x4dc2f18135065e 0x222c47f89c704b2 0x24ac4be870700e6 0x25ec4b4810f129e) (w 0x25ec254897c80e7 0x2784105807304b3 0x1dc026803b01ca 0x1ce36486b501c6))))) (q (q (q (q (w 0x25a46a9806f2059 0x1c1c523889316fa 0x253c4be8503133a 0xcbe229862f1fe2) (w 0x25ea190c3211b2d 0xfcc1058321065e 0x3b0c05b89e10e06 0x2b040728c4d0af6)) (q (w 0x64435a804d00ee 0x1ce03980e30d92 0xec07284ad03a5 0x1b24039851900ee) (w 0x25ec44488e480e7 0x64603b8ac0816f 0x2782039c073077a 0xa4c364803b0ade))) (q (q (w 0x23f2039c07700e6 0xca2190c9131c06 0x7b40cf86051a02 0xad404b8dbf0116) (w 0x140c6db8289056e 0x245447f896908f2 0x28cc3ef89c70eb6 0x1c2c446888b112e)) (q (w 0x23fa04bc6170aba 0x25e4495809705c2 0x25e0268073129e 0x25f20cfc5b11a8d) (w 0x25e35a897b012e 0x1dbc3a1808b1c51 0x1e0c0478e28865f 0x19c3a487450ee6)))) (q (q (q (w 0x332415386050c0e 0x140c14183470e3a 0x222c54c888d0f92 0x102615783810e16) (w 0x25e2254c1b71eb5 0x2392204c10f0812 0xd1c65081e70952 0x1d6c44687c90506)) (q (w 0x253c204870b112e 0x1dc364803b122a 0xbb4026809700e6 0x1ad44bd897d1256) (w 0x1cfc3648bb880e7 0x1dc0718073012f 0x10261408dbe80e7 0x1b7436d8db91c6d))) (q (q (w 0x1b6403b86d08953 0x694048821e895b 0x23fc6288aef1696 0x2df44b48977138a) (w 0x2a644e3889310ba 0x12b425b87071116 0x1cc495804d129e 0x87e36c80731336)) (q (w 0x97612e86870db9 0xc864b585ff0641 0x6944fc809119bd 0x28845778c51138a) (w 0x17fc4458a9910ba 0x246383889316fa 0x25e20cfc441033d 0xe0c3e1421f843e))))))) (q (q (q (q (q (q (w 0x37b480081a504c6 0x2f0466483471aa2 0x435c488837f18c2 0x1f243ef89c70eb6) (w 0xa04446888b112e 0x255447c82e10e16 0x25344a88fa3124a 0x98e071804d0aba)) (q (w 0x14221c1cf111309 0x1e4c06dcc6f01b6 0x15744d989f9136e 0x31445778a33062e) (w 0x223444b889310ba 0x2a640cf85030162 0x21745b9870b1116 0xa32256c70b1126))) (q (q (w 0x142631182b5087e 0x25a425690d71335 0x1cc10f838304c6 0xe0e4ce80e300ee) (w 0x1dc1c18f111209 0x149c3854383843e 0x12b6281892d05c2 0x26742ff8bb31b7d)) (q (w 0x12b613184ad0a4f 0xe0c25685271201 0x25e410f807304c6 0x213c61e421f92fa) (w 0x36a131c70b112a 0x1a1467887630f22 0x28cc44b8c6f0952 0x2df412e8aef111a)))) (q (q (q (w 0x2684449885d0bfe 0x1f40b982630c62 0x64c75482d105a6 0xa4c18b855d18a2) (w 0x224c42e86d1096e 0x25a44bb86311342 0x87c03b83b90db2 0x36e495897900e6)) (q (w 0x69a131c6d90da1 0x7b418c831d05ee 0x143d388190906 0x314457781a78e8a) (w 0x21743ad8291051e 0x224c44b881b10ce 0x140c38385ff111a 0x2534489896d1252))) (q (q (w 0xa3c0d341ed8c62 0x2bbc48a87770522 0x18c428185ff18a2 0x224c42e88671116) (w 0x268444688970eb6 0x25e42ae82af096e 0x25dc03b826302e6 0x69e10f807301b6)) (q (w 0x143ff8c9b2115 0x2bbc3bb8291051e 0x24bc48685ff138a 0x222c5be885d034e) (w 0x5cc28189a11126 0x18c413184b703da 0x13403b855d12ee 0x1cc06d821f055e))))) (q (q (q (q (w 0x69e35d8f6081b7 0x38c03b90ad0da1 0x98e35d897a83db 0x1cc10f80db03da) (w 0xc844a640db92fa 0x253c04888fe83db 0x25e4383888d03da 0x266c6cd8b1d12ee)) (q (w 0x38c06d8ac50db2 0x2ada048c04d00e6 0x7b67c7899b0ada 0x366c58e8091104e) (w 0x38c03980db158a 0x8c4039c04d00ee 0x244482c83768123 0x87e1dc873e81b7))) (q (q (w 0x25f2147c07312fd 0x22c43440918122 0x1d9c3b18749065e 0xbde16d84088523) (w 0x1cc35a8fbb092d 0x38c562428f851e 0x1cfa147c091051e 0xc761d4831981c6)) (q (w 0x223444f8b6912f1 0xc8636c899b0e0e 0x261a18ec31d0121 0x7b4190832f881a) (w 0x23241d98e0a83db 0x23fc35d82e70076 0x1c1c1698f1b04ea 0x418444642e78e16)))) (q (q (q (w 0x32a2173cf8f05ce 0x140c17343219876 0x13403b81ed02e6 0xa3c18e80730122) (w 0x25f404880e3158a 0x1ca048cb5b00e7 0x1b144fe80911a72 0x364106409180e6)) (q (w 0x22c3a582910f2e 0x14c206cc289056e 0x1c1c4458a99033e 0x24ac4bb8969122a) (w 0x266c048817311fe 0x43bc03986af0d7e 0x3d8418c409181c6 0x1b14048807702e7))) (q (q (w 0x3b0a039c97d00e6 0x1ef429f409181ca 0x2fec6fa81da833f 0x24aa0edc91111f2) (w 0x23fc007c8c9001e 0x76c231891512d2 0x1b2428c844d19ca 0x1c4c09580df0a02)) (q (w 0x1afc50583c10c4a 0x38c568873f0046 0x13403982670862 0x1cc0c8802283b7) (w 0x1dc0ec4191809a 0x1afc364826700ef 0xf041ed804d0046 0x38c039873f0322)))))) (q (q (q (q (q (w 0x23fc7de831283db 0x1c44316819312f6 0x1e453e83110182 0x494097837d0b1a) (w 0x2454495801f0dfa 0x340ed8a0704ce 0xf6c0f6851b0a32 0x1cfc0c883c10d6a)) (q (w 0x134039802301c6 0x162c74984ff1e06 0x146428d800d140e 0x8c36486b503da) (w 0x1e60ed804d00e6 0x21d413e857912f5 0x2b344958fbb1f62 0xdc1e0807683b7))) (q (q (w 0x644071873f07b6 0x1de026807304ce 0x146428d82c103b5 0x99c1ed803700ee) (w 0x8c35a80790322 0x33f20edc04d00e6 0x2ecc2318915001e 0x33944b48781140e)) (q (w 0x193438a82d31256 0x347c464400f929e 0x3fd4454875b122a 0x25a4050800f035a) (w 0xb4c35a892b19ca 0x1dc4f2864d0e2a 0x1cfc1be83c103b6 0x134133802301c6)))) (q (q (q (w 0x1cc0c883db00f2 0x13403980230d7e 0x1ce2eb8bb6801f 0x30d203bc1492109) (w 0x3eec4bf90ed0a6e 0xb845a8407991fe 0x24944cf89550d06 0x2864ac895311f2)) (q (w 0x180c148802f2065 0xbe2818dbf0c02 0x227c2ff8b690ad9 0x24ba071c9ab111a) (w 0x38c48c81919e02 0x40747378e7681c7 0x38c47a88f3120a 0x3ba2071c32f0aee))) (q (q (w 0x6b648888f9133e 0x3da20edc581001d 0x13420641ed8072 0x26540f686bd130e) (w 0x173436580c303b6 0x7fc071420d801e 0x1c7c02680c30db2 0x3c2e686cb041a)) (q (w 0x38c35e897a81c7 0x1b2c02680c3163a 0x30e00785cd03da 0x2682071c1db12fd) (w 0x7b634189011362 0xa3437b843f02ad 0xd7c2818767005e 0xb840f6402f913e))))) (q (q (q (q (w 0x14ac10f86e30e16 0x359a0abc00f0b9a 0x140c4d0888d0502 0x1c7c050892d11ea) (w 0x1340ab8d9b0db2 0x14ac00785cd043e 0x10fc1598dca8143 0x55e281828d0a12)) (q (w 0x1c84344868b0ecd 0x30c81b41ed86be 0x30c07180a104c6 0xb843fe802e8143) (w 0x224c42e888d113e 0x2ae44458a99138e 0x2844bc402f8c62 0x1e638f80788143))) (q (q (w 0x1cfc35a8f610796 0x38c050800f0b9a 0xd2448b41ff8186 0x17fc0ab8d66841b) (w 0x21744e381ed041a 0x2234449888b113e 0x23fc28182e11572 0xf2c2ae80db06fa)) (q (w 0x173439f804d0e3e 0x30c0ff8173001e 0x249206dc0e30142 0x1e20abc03b1b82) (w 0x38c35a80a11e4a 0x30c0b9800f0186 0x1c1c31b892280f3 0x359c79a888d1586)))) (q (q (q (w 0x49414485ff1b7e 0xec486892d11ea 0x1b4439f8f250a06 0x3c2e6817302ae) (w 0x1e406180db009a 0x64448140798142 0xec48c80731b82 0x284061800f00f2)) (q (w 0x1aec05e407381c6 0x1cc36480e30e3e 0x18641c882bc80e7 0x1ce039897c80f3) (w 0xbe1708e7d005d 0x2bbc06c84a31561 0x36246a385c9097a 0x6940d1808d0116))) (q (q (w 0x1d6c6db8e45056e 0x2df442e89c71532 0x222c44b8a330fbe 0xb84144888d1126) (w 0x18c428189a106fe 0x261c49a8959123e 0x18c482340a19212 0x11c3dc40bd922e)) (q (w 0x36bc191832502ca 0xdfc1ae8bbf160a 0x22343ef80bd0696 0x225c3ad888b138e) (w 0x245a05ec2e10e16 0x6b405e8289005e 0x12c7148078805f 0x180c3a1808b165a)))))))) (q (q (q (q (q (q (q (w 0xd4c6af87fd0c02 0x227c40d89c71532 0x2684446888b112e 0x24b428182890c62) (w 0x23fc017890d124a 0x198c2f0872f0142 0x12e0ed9016805f 0x3c9203cc6c702e5)) (q (w 0x76c03c802f0d8e 0x3c36c86bf0096 0xbe039855d009a 0x12e113822d07d9) (w 0x1cc01786af12f5 0xbe4be80730d8a 0xbc02682671229 0x3ec443a906280e7))) (q (q (w 0x1ad4317864f1f76 0x8c35f82670b02 0x1e6026800f005e 0x25ea050ce5511c9) (w 0x13401186b500f2 0x1b240ec4079805e 0x8c35f8db50d96 0x3c026802f04ce)) (q (w 0x228c3ea832a817b 0x64c4958e770142 0xb142268acd0c5a 0x1c5438982d30aa2) (w 0x2f437e85190a36 0x1afc2c086b51f76 0x38c039837d0d92 0x36d402682670046)))) (q (q (q (w 0x1ce03c800f005e 0x13401186c900b1 0x3da40394059805e 0x173402680230d92) (w 0x3e02c802f001e 0xbe45882e11861 0x22c2026c00f1301 0x1b3a02cc731080e)) (q (w 0x36a2039c38b1436 0x1f543ad82a50396 0x2b8c6bc88a90f96 0xf4a03cc35b0716) (w 0x2861ad825f1bc6 0x14342d8843d0a71 0x1e9c3d587450066 0x18cc3da40338352))) (q (q (w 0x30e28a8516817b 0x36626584d50bf5 0x11c204ec0090139 0x9a40f040db89d6) (w 0x2cb44be40e3836a 0x3c00a4157929e 0x53e0a78c2e802b 0x177a0b9c4b50b3d)) (q (w 0x7820c8c5db001e 0x6b618480190642 0x107c01d844501b5 0x1bfc380841081b7) (w 0x3dc46058ca8836b 0x72e00c82750612 0x5240e5822907e1 0x38c13a8ca90076))))) (q (q (q (q (w 0x63a071c0190612 0x72e0f081df04de 0xf5a0ecc1310321 0x181c40d41db8c9e) (w 0x7fe142869103db 0x2f2a106c6050d21 0x3672114c72d06d6 0x257c4b482638a0a)) (q (w 0x10d421c89b484d3 0xa3634e8bca84fb 0xf92147c0871c09 0xe2c57b42b38532) (w 0x23ca15ec92911fa 0xb0645d88f51a6a 0xb165ed90390e65 0x22c2160c2c111f9))) (q (q (w 0x706550838b0382 0x1882173c1b31d31 0x2f9a189c19d0872 0xe2c49343198a06) (w 0x1cc418ec5bd11f6 0x3e2415d43218e66 0x313c81c42bb98c2 0x3c18c432599f6)) (q (w 0x351a197d0810657 0x302436743498b7a 0xd2e45887d51066 0x23241a9c5b31546) (w 0x3e4c1a58aa086bf 0x234c49a89091332 0x23240348ff48697 0xa3c46440699256)))) (q (q (q (w 0xe0e1a28b5686ef 0x257a1c8c0270b45 0xf6e4c083d7801e 0x23ea1f2ce6b1529) (w 0x16cc2d4890b001e 0x34340ff8742880f 0x7fe51985210946 0xa8c0ff820d1035)) (q (w 0x128c3b1802510de 0x1c84290821901f2 0x227c51985050e4a 0x836528870883ff) (w 0x1c1a204c5511e85 0x2e0c4d0440d96ca 0x107e7838c5e8823 0x206a21cc6a702e5))) (q (q (w 0x188221ec7490c06 0x181440d444593f2 0x13cc44d44838a1a 0x15443298d80892f) (w 0x14b45998e9a8953 0x67416b8281010e 0x13fe32a8a48895b 0x397a284c5a91b29)) (q (w 0x16a4417450d8502 0x145e1d782ce8a2b 0x146628585bd16ed 0x149e70685bd1735) (w 0x2db2295cba90c41 0x18c4285843b088a 0x195c23a44459432 0x141451d452d89f2)))))) (q (q (q (q (q (w 0xa3614682288a63 0x187229bc5451b01 0x156e37b82871982 0xb96172819d1d59) (w 0x14822b6c0110731 0x16b439b456f893e 0xf7e1ef85228ae3 0x25222bbc58700b5)) (q (w 0x264c4c7898910e6 0x20146d984428af3 0xfec0a08795119e 0x15842f484bb01ae) (w 0x38f45908c3d0aca 0x3f7c26a873e8b63 0x24ac40e89148b6b 0x17363ea8f0c8b93))) (q (q (w 0x175e1a381e7129d 0xcbc3bb87c71256 0x177e2de8b888bb7 0x178e28285bd1715) (w 0xf122f7cdc113ad 0x138c58545f78a16 0x17ee1848a608bf3 0x1896323864f0005)) (q (w 0x383231bc7e31139 0x17a451e87bd1746 0x2e6445f85b3124a 0x20a44ea46918b66) (w 0x140c45f86911096 0xf045604691924a 0x149236dc3bf0d9f 0xfd63a2850707ea)))) (q (q (q (w 0x141e49b800f124d 0xb9665987d705c9 0x1b8e2de8a9d1c0d 0x1ba67038a1d1c19) (w 0x3832394c5051da5 0x64296474b9666 0x31dc034452d8aa6 0x14e2034c96912fe)) (q (w 0x318c2e447519066 0x6044f88f2e8eaf 0x154c2ea4181865e 0xe9c1f645d582a2) (w 0x142c37147839e42 0x1c1a3c4c95f0dc7 0x1084236479384b2 0x180428847ab888e))) (q (q (w 0x1ed610190068a23 0x3a1403580631be5 0x18e2828df10a42 0x2482035ca871be1) (w 0x24dc48588f11782 0x337a3dccc4b1312 0x2c9c4b047c39aee 0x2d523eec02312a2)) (q (w 0x3c8453f47f78b5a 0x2cfc1e488ca900b 0x22d4414884f1b0a 0x26142d687351162) (w 0xf264b589611312 0x2076631901b1efd 0x30341be83a917fa 0x296460384b506d2))))) (q (q (q (q (w 0x209e46482670b3a 0xea47bf88291b09 0x12d41b48c0d06fa 0x209c133859d180e) (w 0x30341d48c63129e 0x167460384b506d2 0x3654462482784ce 0x2df465b893b17fa)) (q (w 0x318c4b187351166 0x209c4b3895d11f6 0xfc412982750792 0xdf41d183a9020e) (w 0x12d46068a590b3e 0x253c1858369180e 0x31da1e4c2670b3a 0x21e42f2482784ce))) (q (q (w 0x25746ce88c4905f 0x16c429c4841924e 0x1fe442784dd1a22 0x22c445788b51066) (w 0x231a2d8c6911542 0x405442085b1164e 0x16c61338319062e 0x167c4ee86a70e59)) (q (w 0x183422387011902 0x16762ce81d30376 0xa6614c851d1f09 0x1b240c8812d0b3a) (w 0x1afc05d873f0d96 0x1c4c18785590b62 0x99c30b864f0536 0x16764a788270792)))) (q (q (q (w 0x23222d8c9ef1b4d 0x253c41386919b2a 0x25ec6d089769083 0x2ff44b48843927e) (w 0x253c413859d1082 0x253c41388428b3b 0x22ec6cf88f49083 0x1562421cbfd17c2)) (q (w 0x193c14d8713061e 0x209c1e488431082 0x16764b4859d129e 0x9a646482691255) (w 0x98e47d82631175 0x1dbc06b84b90ac5 0x18400b875f0f22 0x376443485e708a6))) (q (q (w 0x156411780a90276 0x1fe43c787db1096 0x20c441c88330e26 0x230c5fd8b290282) (w 0xac416a8281129a 0xc5c492894b11f2 0xc6432a8e530392 0x99c1e488270b3a)) (q (w 0x4ee158859c8153 0x12e647a8d95117d 0x4ec25c869104c5 0xf24413859d1ca6) (w 0x2a64b480a904ce 0x25ec45a884f1a91 0x98e15589808277 0x10ec75780871c01))))))) (q (q (q (q (q (q (w 0x25dc464897911fe 0x3cf21e4c97b127e 0x114423945639346 0x2f0c0048159006e) (w 0x155c00c86590206 0x5666558e148207 0x2a82239c3b51bcd 0x133c33f459da17a)) (q (w 0x1a4c457475f8dfa 0xa246c38c608d27 0x11ec340887e904f 0x3f1c1be83a7122a) (w 0x1ac401d868106fa 0x25fc35789810d66 0x183c795447b8d2a 0xc0c7ab46b18016))) (q (q (w 0x3cf40978abe8d67 0x67c3cf484197ba 0x210e2e9803a833f 0xfac1f8824304f1) (w 0x9e6346883a8487 0x43d442bc4d50321 0x149a436c73f10cb 0x19046f7486f80fa)) (q (w 0x210e2e888428c83 0x3682439ccad0e59 0x7bc41d487d8b52 0x221e2e8803a83df) (w 0x5120b9c1730e59 0x21e43204889813e 0x59c30f46419b66 0x5d243cc6031036)))) (q (q (q (w 0x5d65628dc10ba2 0x221e5628dc1110d 0x3b92136c26d1ee5 0x221a1b7cbcb06de) (w 0xd41d548918d7a 0x226608384fc8757 0xf8c13b80a906e5 0x8242ca8599095e)) (q (w 0x9de38a810d0056 0x1ae4626806500a1 0x21cc0aa86ad157e 0x17d427d854b1cce) (w 0xb411286f31872 0x43437e871304ee 0xaec16043738e5a 0x22c445b87d50eb6))) (q (q (w 0xc942d389810e76 0x3c69b851b00a2 0x5e414e40518326 0x2c5c1884179857e) (w 0x5e438189e5140e 0x1ab435c862d00a2 0x152c231887302aa 0x30e42fa84fb0aae)) (q (w 0xdc44ee82250de6 0x1c4c13b82d3005a 0xdcc396810d0e2a 0x4362e6897680a3) (w 0x6020aac6a30ab1 0x5e687d8fe51892 0x1f6c0bc8f410f71 0x1bec4588a3d0f7a))))) (q (q (q (q (w 0x3e3c5d9877b0f3e 0x8963ee88ca82f3 0x3acc795824f1d45 0x147477c42778dfe) (w 0x2e4006429d8e06 0x326414e86fd0c1e 0x1c0c2058ef88173 0x2e605c800b0c1a)) (q (w 0x4d41be8a1f1301 0x1ad455f8c630bb2 0x9dc7e08ef90862 0xc6405c86ff0e02) (w 0x1c4c38a8ce5016a 0x604124873a8173 0xfb41be86b518c6 0x1aa469280b90622))) (q (q (w 0x1a845e689e10d2a 0x14453981070202 0xedc55f40b98e2a 0x320c0c293067a) (w 0x1ad47d74095812a 0x40405c81810d52 0x1a543508d2514e6 0x9a44a740b980a2)) (q (w 0x1aa45128c7318c6 0x1a543508bcd13c2 0x1014381418180a2 0x11c413f8e65159e) (w 0xec27784d31dc2 0xfb41cb878306fa 0x260400d831102f2 0x1a7c2ab831918c6)))) (q (q (q (w 0x41c4f086a91a4a 0x1c543508bcd14e6 0x5e634a8f8f0e26 0x318c47f82812181) (w 0x2784354818102f2 0x2e47c786a1179a 0x81a0bcc0510d2a 0x40471a833d02fa)) (q (w 0x434485a897682fb 0x3e3c40d87d31062 0x169c099817d0303 0xef463b818082fb) (w 0x1cbc197817d0e7e 0x2f344f08281129e 0xc1c35e803b11fe 0x34945398559061a))) (q (q (w 0x1a845e686950d52 0x2e4389871500a2 0xfb20bec1790d76 0xa0c2ed41818766) (w 0xc445428249922a 0x41c0808d250302 0x1cbc34a8f8f14e6 0x3b4452186a1179a)) (q (w 0x2e40bc86bb02fa 0x220a05cc71500a2 0x41dc587866b15be 0x3f820bcc3931fca) (w 0x220c7c486690abe 0xdf415b892b21fa 0x43ec0bc85a70e7e 0x1f04435883f147a)))))) (q (q (q (q (q (w 0x1dec3cf87d31062 0x3e3c40d86fb0eea 0x1a04397832f0d6a 0x2ecc3b882b105a6) (w 0x2e40548715060a 0x1a844f08bcd0d52 0x1d5a0bcc0510d2a 0xc143b881790632)) (q (w 0x1c5405c82b10152 0x2f344f086950d52 0x14437380510d42 0x2e6421873e80a3) (w 0x1af442141798d7a 0x1960328c4c82fb 0x5e2134ca8312d1 0x260413bc6bb214e))) (q (q (w 0xac6282894e853b 0x172415dc50b12bd 0xb0678f8ad6857f 0x191c1b9c5870045) (w 0x36443b3439380a2 0x1bc12d83571686 0x1f24407885d0fb6 0x20d441c8a9b1466)) (q (w 0x434c16b843b1062 0x239447f892b12ee 0x191c32a862f213e 0x194c49f80510ca6) (w 0x25a21cbc94f00a2 0x1ef470a83e38b22 0x257c4bb90950fb2 0x1443238655122a)))) (q (q (q (w 0xe5c231c2c10726 0xe5e0288653127e 0x2b6c18c843b0a55 0x23fc49f8977033a) (w 0x191c32a862f11ca 0xe5c1c980510ca6 0x23ec21789608abf 0x142c49d88e1118a)) (q (w 0xaea2cac6f90dea 0x98c1cb45c98726 0xa0c2eb42638726 0x20c43e489151256) (w 0x17364bb851f15ce 0x16f42e68ffd1f5d 0x191c13185c90caa 0x39fc4d9426380a2))) (q (q (w 0xe3c0338b2304b6 0x28cc3e4880f071a 0x2a7c6838e431536 0x25a421d8831106a) (w 0x2394495897721b2 0x18bc131859718c6 0x147c2e483930caa 0x257c4c080510c8e)) (q (w 0x144329893f0726 0xb2c0988f3e84b7 0x87c18382930772 0x176e1bf882684c7) (w 0x25da2fac65b00a1 0x1abc7c7865b878a 0x144323862f1766 0x69c39f46a38b92))))) (q (q (q (q (w 0x18bc73485a7034f 0x177237ac6bd12ee 0x21ca2eec0510c8e 0x1bd237dc72d178e) (w 0x14432386a30bba 0x435a37ac5f504b6 0x1bd413183970b4e 0x169c2d0426384b6)) (q (w 0x177438b8311043e 0x195431785970ab2 0x147c02886530c8e 0xe5e13185f504b6) (w 0x14432385a70b99 0xe5c13185f50b92 0x1a8c12d86bd034e 0x69e12d85f5072e))) (q (q (w 0xecc39f85a70abd 0x96e35e8f29034e 0x224422586bb03b1 0x195435e825b158a) (w 0x96e0d380510c8e 0xec04983ad1909 0x9b405782ce84c7 0x1cea136c251049e)) (q (w 0x2bc1f7837d1d1e 0x17c7a540af80fa 0xf7439d8a7d1162 0x26040578c8506fa) (w 0x1b94375872d04da 0xc042e48655003e 0xe4c12d8c630c8e 0x144329851f0ab2)))) (q (q (q (w 0x2af2057c1a71446 0x9b634f86ef06e2 0x9b43968d6f015d 0x2be0d3830100a2) (w 0x96c1c98c630abd 0x2164857425b815e 0x35945d98f8f1012 0x69c057825b0b2e)) (q (w 0x14432386550c5e 0x69e4a780af8b92 0x96e0578adb129d 0x24fc12d8463034d) (w 0x2b9a0d3c0510ca6 0x11212dc43b1b1a 0x9b602886550b22 0x1cfc7c785a71711))) (q (q (w 0x3cfc21d83c10d5e 0x17d40d3862f04da 0x25dc02886470b92 0x2bc4a780510c8e) (w 0xb044a74051922a 0x232a028c0af00a2 0x2df43ba40af93aa 0x254459e88f8834f)) (q (w 0x9b64aa88df12a6 0xe4e46690751195 0x238c4b68c1b12dd 0x3d54493439791fa) (w 0x22fa1eec925117e 0x1c5a231c92513aa 0x22e22afc7131ba2 0x54a2d0cc451942))))))))) (q (q (q (q (q (q (q (q (w 0x236a2e4c4fd1132 0x22fa2e6c2ef05d6 0x76a1e3c5cd078e 0x13f20edc7010dfa) (w 0x17262e484fd824a 0x2b8a2e6c6370ac9 0xba403c406b80d6 0xdb402980ea80f3)) (q (w 0x3c2c1258cc50686 0x87c26a90f50da2 0x3b5a029c2930772 0x12d440245dd97fa) (w 0x2ca22facc070752 0x1cfa31bc5ed16ba 0xc3c14d40bb8176 0x15de00785768d3f))) (q (q (w 0x1a8e007805b1f5d 0x3c2c3805b106d 0x1bae1828dd68da3 0x3c02d869f1f5d) (w 0x1bbe2c085870046 0xfc41f481251c5d 0x8c52c86a2824b 0x1b421f8c5810b0e)) (q (w 0xfc61f885810dde 0x146c00480370989 0x146e52c8022898b 0x26044958ee31229) (w 0x3eec007805b12fe 0x29ea28dc51b07e2 0x3c02d88370aa2 0x23fa351c51b0046)))) (q (q (q (w 0x1b4649588c9108a 0x2494461807311f1 0x26045d9897f0da2 0x1b46111818e80e7) (w 0x6dc3f78a410d62 0x1a8c00e8073060a 0x193c007805b07e2 0x1b44520405b8046)) (q (w 0x1dc402d40738fde 0xa6c011405b8a36 0x375a02dc05b061e 0x3d7a28dc54f061e) (w 0x144c262857b1fba 0x101e20388fc898b 0x2c4c351cb391d35 0x22fc49480870da3))) (q (q (w 0x151c4c082811602 0x23d2377c8ff001e 0xbae33b88bb05d6 0x146c0c981b70dde) (w 0x1ca33bc5f300b6 0x2272039c64f060a 0x26047dd8721170a 0x13ea377c00f0696)) (q (w 0x754115818f0056 0x7741388f16831f 0x1bbc0c786ef003a 0x19dc35880730536) (w 0x742a3864f07e2 0x16c28d85f30a96 0x75635881ca831f 0xb6439880870d45))))) (q (q (q (q (w 0x151c4648f8111fe 0x7540c9800f1302 0x146c00e818f0616 0x193c02d85f30a96) (w 0x63c18581d5036e 0x17cc2a5801d0c9e 0x1c620c7c05b0a36 0x1320eac05b0a8e)) (q (w 0x3c55a41dd9726 0x8ac2a5871a8457 0x75602d818f03aa 0xd2c04381dd1255) (w 0xc3c464830b1f76 0x3c0ea830511fe 0x75602d857d07e2 0x24fc1f28b591309))) (q (q (w 0x7767dd8f8f0af2 0x3c1f8857d12d2 0x16c0ea862f0cb2 0x4fc2f641d5831e) (w 0x9c62be805a8457 0x280a1a5c1d50cbd 0xdf453145798266 0x3c41fb89cc8bdb)) (q (w 0x32522f9c5650ac2 0xee439f85d30ba2 0x286c71f46779d52 0x1bbe00789628d47) (w 0x142c2ff8d671c75 0x106c29246f58876 0x16a43778f908eaf 0xe8c60846ef8bc2)))) (q (q (q (w 0x1ee637c85228eeb 0x1f062818a370e15 0x1f6639f86c71085 0x21c46047dd8c2a) (w 0x7ec837853d15ce 0x15602a809883f7 0x1fbe5868b251245 0x25420b7c16f1331)) (q (w 0x18cc6b140af815e 0x14562858514900b 0x16fe2df808d19bd 0x221a41bc0191351) (w 0x328445e48458d8e 0x21ae46788bf1172 0x262003c00701d5 0x2407540998012))) (q (q (w 0xf601e800c8013 0x3202bc0570019 0x3d7441e400d81ba 0x3ae149847281bb) (w 0xb920e9c0e103a5 0xa2469942e58c72 0xd2e1a5801488e7 0x1e4a050c2e90141)) (q (w 0x1c7c0c646398e0a 0x1e4e31989c2831b 0x21b22efc5ff0bbd 0x1bdc6c8487380a2) (w 0x175e1e585d69107 0xb7a029c00f00a5 0x30c38142df8cc6 0x226e2858b029133)))))) (q (q (q (q (q (w 0x13a222ac4550a41 0x1f62299c87f0a66 0x7fc6f848a1a006 0x45c2f441ff9466) (w 0xe3439948a98b72 0x227c0e887c0871b 0x2520e8c70b111a 0x1a8435448bb837a)) (q (w 0x195c37986a98d2a 0xb4245ec27509f2 0x3c92462c1b701ba 0xbfc1f748d18d92) (w 0xe2c65148d982a2 0xae2470c2e90502 0x1c62476c6f70c32 0x155c64548ef8a9e))) (q (q (w 0x2864042839891e3 0x142c40588310a7e 0x1d7470a40858876 0x2aa460243998b52) (w 0x22c4419885b0a82 0x152c3c0475d8e62 0x202e2a387128f03 0x2152479c54714f5)) (q (w 0x1b2c46848f7860e 0x23e60a885fa91a3 0x23ee16d83630419 0x24063838a4f1841) (w 0xb22484c117028d 0x3794398490b9d6a 0x24460be8eea921b 0x220c0c14d0301)))) (q (q (q (w 0x1a489d0830252 0x2392489c9130252 0x24aa48cc8c905de 0x96a174c8e505d2) (w 0x1d243038977032e 0x25e463b868b0ece 0x3434742806f082a 0x434a0cbcdf10a42)) (q (w 0x209454c891b98ee 0x257c18c8dc7032e 0x3d0449f818b0046 0x25f41698863129e) (w 0xba47dd88e505e2 0x25f43e8897f1232 0x23941698fbb05e2 0x1e7c3de891a832f))) (q (q (w 0x472178c31905d3 0x215c562411d8b8e 0x25e434587648b8f 0x24667c08c6a8f3f) (w 0x20aa0f6c28b03d9 0x1c7c0cb83510506 0x24761808a5e8517 0x1f0c593807d11fe)) (q (w 0x99c4c0895f0556 0x4414589150d6a 0x114c0f1819711ca 0x253c442806d0e3e) (w 0x247c70f893e923f 0x202e1f0880b1192 0x85248fc28b1229 0x384c1ed4921801e))))) (q (q (q (q (w 0x179427384bb1526 0x1b645e980251046 0x25e4344868b110a 0x16cc0268c769047) (w 0x24ee35a8980924f 0x3eba4a4c8851232 0x16e007826700b6 0x18bc6b388591f3d)) (q (w 0x96a38dc71b213e 0x155c63b893f0316 0x23fc0ce871b0aaa 0x25dc7c788e512f2) (w 0x25f443180230632 0x31dc734893e84b7 0x3e3c38b85550aae 0x218c4a7802312ee))) (q (q (w 0x18bc601818a8e37 0x59c311471b8e36 0x1fe442e8b230be6 0x20c441a80431466) (w 0x257c48d82f11536 0x24fc49385030876 0x155c4b4894f0046 0x1a2434585550a9e)) (q (w 0x10e4bb8f8f12f2 0x147c01181ff12bd 0x42820b3c8850db2 0x59c4a78863060e) (w 0x2e440c541679f1e 0x59c42c861f0c5e 0x10c4bb8f8f0876 0x62c7cf4167927e)))) (q (q (q (w 0x25dc7c7830f060e 0x1c6c4be42f190b2 0x25f402188851592 0x59a178c97d05e2) (w 0x25f443180230632 0xaee00782ba82cf 0x427c59b8d671302 0xc3418783070316)) (q (w 0x25dc4bc82f102ce 0x4264351416792fa 0x2b8a178c92b11fe 0x3cc418c8777113a) (w 0x427c1788981001e 0x67418681671256 0x3e3c44288ff04b6 0x59e472897d12ee))) (q (q (w 0x10c4428ac90e35 0x2b240b3425b860e 0x1c14442804304b6 0x59e44287d10087) (w 0x96e3178e471e35 0x2602178c8911109 0x387449f82f10bc6 0x25dc7c788850602)) (q (w 0xbc64a7802312be 0x13e425484d30191 0x25dc256893f0ca6 0x239433788ff1192) (w 0x22142a387ad0036 0x78c0c540c98086 0x221418082f11c3a 0x20946f842f18192))))))) (q (q (q (q (q (q (w 0x1b4178909f0eee 0x253c011895f0632 0x3e3c02188c90192 0xbc6323880a8193) (w 0xc62064c8850192 0x33444c0462380b6 0xd4448a86b504ce 0x20b451687cf054e)) (q (w 0x1b416c89d5104a 0x23fc442909f0c46 0x188e0648969129e 0x188c464830d02cd) (w 0x22143238a2502cf 0x10c482e8c5a8c47 0x191c0e9860d1df2 0x1b42351c8ff110a))) (q (q (w 0xe9c35186b10326 0x23fc04381970c8e 0x1c7c44286b51302 0x1b4659c8aae8d47) (w 0x142c3bd86b51f1d 0x257c39288a3110a 0xd461a88283001e 0xd461a88d1d1301)) (q (w 0x1c4a38dc00f0089 0x10c464480b8a9e 0x1c6e38d895e906b 0x3932431cc390dad) (w 0x73c48a48919f1e 0x39483941cf8e0a 0x747b849278526 0x23942fd82fd036e)))) (q (q (q (w 0x249c63281cf029a 0x1cc41be82ab1f02 0x22144458a2d0e66 0xbe47b8892a839f) (w 0xb4c44288c9003a 0x43e217cc71f032e 0x6dc17c86b3075a 0x114c0e7870b032e)) (q (w 0x37442041cf8e3e 0xc14266897c85f3 0x221417c82fd1256 0x249e55f888485f3) (w 0x257c4be8d1500b5 0x3e045c185270e16 0x104c3e049579302 0x38ac4be87c1929e))) (q (q (w 0x19244ab84a90a6e 0x1ad4161807d110a 0x25400d860d0c5a 0x192458b89270126) (w 0x1c7c17c8197110a 0x2afc45d82c8812b 0xb0e675883d0602 0x1ad44c08f8117a9)) (q (w 0x257a45dc07d110a 0x9cc4c0842d0a4e 0x22ec27c86f30d6a 0x192434082c312fa) (w 0x1c7c17c8197110a 0x111c224843100fa 0x15f44af42c3812a 0x140c285894f1177))))) (q (q (q (q (w 0x256604990be92af 0x3c4c089571f01 0x142c54c895f0a82 0x1f43858dcb1116) (w 0x99c2898ec292af 0x142c502853a92b7 0x24544ad895f0b52 0x1f44b481d906a2)) (q (w 0x23cc5678d8a8a77 0x14ec4adc55109f2 0x6c70c895712fa 0x111c161892b12b2) (w 0x221404a84310892 0x25638f82f9032e 0x2604168837d19ed 0x65c44286b50c56))) (q (q (w 0x25f404a871f05f2 0xbe400d883d12b6 0xd2449d42c3910a 0x27544af88251532) (w 0x22144a782670a06 0x14e21a4c351122a 0xd22224c50b140a 0xd264b488851e62)) (q (w 0x3c4c08f811045 0x2a644278e1312be 0x222c44a8a6b145a 0x25a41a4897d0e16) (w 0xbe40cb88c90586 0xb0e218893f0e3e 0x20f404a862b0599 0xd6c1e08a8a8693)))) (q (q (q (w 0x221455f837d1256 0x14ec31582d08a77 0x254161834905fe 0x14ea161c83d127e) (w 0x1334495434999d6 0xbfc183897d0a77 0x25441e83490596 0x208e5178e168693)) (q (w 0xedc0e949578e16 0x25664428649162e 0x12a448a835112d1 0x65c4a4495b910a) (w 0x253a4a4c71f05f2 0x25f44a48537123e 0x2214324895912b6 0xbe41a4801b1192))) (q (q (w 0x221449f82c3157e 0x104c52e894e8587 0x2c4c4b48e2b0a6e 0x22344458a33145a) (w 0x65c04f870b0036 0x1ad44c0897d05f2 0x1c7c44284470c92 0x11b43d587c08693)) (q (w 0xbe40cb84f90aa6 0x1c7c44284470c92 0xd244648c2d12d2 0x260417c819712fa) (w 0xd2638f88850d6a 0x11b625488f70035 0x227c1658301204d 0x24544578293076e)))))) (q (q (q (q (q (w 0x11b44b480451626 0x160c35a89810692 0x1924161860d088e 0x24fc04a82f9110a) (w 0x2d5a04ac8850d6e 0xa2c48a82670556 0x25f2145c94f1192 0x260455f8095039e)) (q (w 0x22120e7c8850d6a 0x52c06342c385e2 0xa2c0498555060e 0xa6a0a5c453003e) (w 0xd6c0a5828b860a 0x25447982c31256 0x73c35a8981157e 0x28948134095910a))) (q (q (w 0x25a458988af113e 0x73c32386b51302 0x25e204ac095110a 0x1ae4442414b8d12) (w 0xb0e35b8884839f 0x17046d688fb0f3d 0x23fc0a586b51302 0x1c244458a2d012a)) (q (w 0x18bc442864b032e 0xec087871f12be 0x32fa0e7c1cf0586 0x221432582c3832e) (w 0x24ec0e7871f0c5e 0x32fc4c041cf910a 0x192c0cb81cf001e 0xbc638f862f110a)))) (q (q (q (w 0x43c47d85c50f3d 0x26046d6814b124e 0x222c51681cf001e 0x221432581970e12) (w 0x1c7c04a88ff0c5e 0xb6c38541cf85e2 0x1bb427b878285e3 0x3e43cf42f9829a)) (q (w 0x253c4af8df10b82 0x9cc3928ef7085a 0x24541cd82f90de6 0x28b44df87310e66) (w 0x22344458a33113e 0x2214087814b0d02 0x73c04a88ff05e2 0x221435a8981124e))) (q (q (w 0x73e04a837481f3 0x16dc1cd8c210f3d 0x227c51687310e66 0x43c0a5888d1116) (w 0x249c04a88ff039e 0x25a444286b51302 0x426439940f981f2 0x23fc01780f9012a)) (q (w 0x24ec07c892b012a 0x153c53d402f910a 0x73e796898081f3 0x25447f88850d6a) (w 0x24ac07c816685e3 0xbc4be888505e2 0x188c4be42f9812a 0xa3c4b44349805e))))) (q (q (q (q (w 0x23fc419834911e6 0xbc4be8885012a 0xd244588e168693 0xbc449582f91192) (w 0x221435a898112be 0x24547c086a285f3 0x260455f8f31008a 0x23cc4b480950d6a)) (q (w 0x59c442802f12fa 0xbc449582f9031e 0x25604a802f12fa 0x23241f080f900b5) (w 0xbe4178892b012a 0x2214017897d0c8e 0x16e28589ac805f 0x14146f882a31c65))) (q (q (w 0x28cc7c7895f0e4a 0x1234383888d113e 0x12347e94095805e 0x59e4428df7005e) (w 0xbc62d3800f20a9 0xd141698a4b032d 0x227444587250e12 0x154c488898114a6)) (q (w 0x1c7c178809509f2 0x59c2d38151110a 0x94439e86d6812b 0x3c6c12d85fb0996) (w 0x1a040b3809505e3 0x2560a88885005e 0x22c453582db0e11 0xdf4675873511fe)))) (q (q (q (w 0xbc42d385fb09aa 0x1a04442802f02a2 0x1c7c4c082c31302 0xbc0a882f10b4e) (w 0x22140be8681110a 0xd140cb820c82cf 0xec1d981810bf6 0x3bdc13981510d7a)) (q (w 0x12342a48eeb09e2 0x22140b38df7005e 0x5f638f8095129e 0x218c1a2825107d9) (w 0x1c7c0cb8661041a 0x123438288850d02 0xb6c10642c3805e 0x35fc675834511fe))) (q (q (w 0x12340be82c30bf6 0x3bdc775827309e2 0x253c2a481671bee 0x22140178151012a) (w 0x544ab895e812b 0x1c1401786810de6 0x5644282751302 0x2a520b3c02f12ed)) (q (w 0x1c3c0bec89310ba 0x5427c893f091a 0x22140b3802f1f1e 0x5604a88c905e6) (w 0x25e2161c4f91dcd 0x59c0a5879f1b46 0xbe608f873285e3 0x66c17883550fd1)))))))) (q (q (q (q (q (q (w 0x1ccc30e8b4105f2 0x2174516890d197e 0x2234449888b113e 0x23940cb8f1b0e12) (w 0x3e3c38f8981002a 0x561e58167005e 0x602161c2750585 0x1af435d803b1b9a)) (q (w 0xbc62828ae48303 0x6041398ef7129e 0x65c384888d113e 0x1a0427c825b0586) (w 0x2544648885005e 0x1c7c00a800f12be 0x2560be8706802b 0x3e3c00a893f0cfa))) (q (q (w 0x3d9200ac167005e 0x44c02487630636 0x3dc2f4881b0aca 0x8643fc850b0a7a) (w 0x227c54c884f0e4a 0x16a4446888b112a 0x21243a983e88093 0x135c27785e5165e)) (q (w 0x3c6c12d82d304ea 0x16a402487070e16 0x2214340800f12be 0x25a40178f8f0296) (w 0x3e045ab417d802a 0x60600a817d1302 0xf9c27384b719d5 0x17a43a381371042)))) (q (q (q (w 0x6041a280f71c5a 0x22d4169884f1fb6 0x25e43458731185a 0x221436c8f1b04ea) (w 0x25a4229802f0296 0x540be89811f02 0x260400a89691e0a 0x3b3406240f782fa)) (q (w 0x285c1aa81f0818b 0x2fd411d8435192e 0x31445a587310e66 0xbc7c7814b144e) (w 0x2234433889f02ce 0x222c516889310ba 0x26044bc868b0e0e 0x19f400a8969127e))) (q (q (w 0x257a0bec16701ee 0x52c0be800f0092 0x25a4383802f1f1e 0x59c07b867d002a) (w 0x1260178042802b 0x25a207bc00f0cc9 0x25f407b80c98192 0x16cc4c040f7802a)) (q (w 0x544be80c901ee 0x1cc44f38a6e8193 0x1414064804301ef 0x25f4017802312be) (w 0x431a021c94f002a 0xa044648baf1e82 0x4b475f88ff1b2a 0x366c35d8a4303b2))))) (q (q (q (q (w 0x224448a86bd0752 0x22140b38f8f0bc2 0x8c4af85050192 0x10c4c0894f005e) (w 0x366a0a5c01512fa 0x24520bec6bd1086 0x52c4b4817d19b6 0x3e3c44280431302)) (q (w 0xbc011895f0a0a 0x10e4a7801512fa 0x25f40218f311109 0x12b441a414b802a) (w 0x52c49f8167005e 0x288c47f87ad11ca 0x5f600a897d110a 0x305c472819309fd))) (q (q (w 0x23240648885095a 0x5f421d854f003a 0x24fc00a897d0086 0x15020c0c1670296) (w 0x327403e81931b1a 0xe8c1d58c850316 0x60447f83011ca6 0x25a421d8351122a)) (q (w 0x24fc0be85470a9e 0x25f406480430296 0xbc7c78885002a 0x227c813801582ce) (w 0x10ec7c7861f10b2 0xbc229818b02ce 0x3c1f289808087 0x5041cc895f0193)))) (q (q (q (w 0x24ac0b3802f1f1e 0x34242b6414b802a 0x21741c788111166 0x10ec5a58d0310be) (w 0x1af4421821e82fb 0x21440d8283122a 0x2604007895f0a16 0x25e40a5896902fa)) (q (w 0x66c02488c90022 0x1b64472818b0086 0x24ac0178f8f110a 0x394c0b38453002a) (w 0x16a41ed4043910a 0x24ac22480858b66 0x52e0b3843b002a 0x71c464850d15f9))) (q (q (w 0x10ec0178f8f110a 0x142c02188ff02ce 0x21620a5c14b12d2 0x52c4728b8711ae) (w 0x10ec0178f8f0a16 0x52e02188ff02ce 0x8c551857d12d1 0x24ac0078981005e)) (q (w 0xd4c41a417d802a 0x2e1c472827112d2 0x26040be88b110b6 0x23fc0a5895f001e) (w 0xbc7c7843b0086 0x10e00a892b02ce 0x12340b38f8f0129 0x114c017804312fa)))))) (q (q (q (q (w 0x25600a853a8087 0x54495806d00d5 0xbc28f802312be 0x24fa00ac09512fa) (w 0x25f444280431e62 0x5600a894f012a 0x25f400a80491191 0x324447f4015812a)) (q (w 0x2b1426a81d88087 0x191c18083ab0896 0x2c944558e168093 0xec7bc8bd6812b) (w 0x358410184cf1ea6 0xa4c5ce86c30186 0x1544676414b8c16 0x2ec365884282cf))) (q (q (w 0x2e636580b882fb 0x1cfa0c0c19d0bb5 0x1bc478541978be2 0xee41e441c78526) (w 0x151c2aa872f065e 0xeec01d86bb0fba 0x15440be8197077a 0x11642f7892a83e3)) (q (w 0x20c441c88090fb6 0x232421d828915fa 0x155449f897711fe 0x1cbc2a3832f0aa2) (w 0x15d212dc1f1122a 0x154435d8fb110b2 0xec45083af03e2 0x65c12d83bf0782)))) (q (q (q (w 0x3e8c14185f685f3 0xc6e4a889391296 0x20aa1a4c2830789 0x17fc466892f068e) (w 0xd261e383490dee 0x250c2ff82831af5 0x25dc1a488c11246 0x15540078d0b0636)) (q (w 0x1cbc2a3832f0aa2 0x22841d781f1122a 0x65c12d82f900a2 0x230438e892285f3) (w 0x3e3c141865a8693 0x1c54317831b0692 0xebc45082f9060a 0x15442aa800f04b6))) (q (w 0x65c3978547065e 0x232212dc1f1122a 0x35ac3e942f98aaa 0xbe447f82d913ea) (w 0x2ecc0cb837d0a8e 0x96c0cb86db03e2 0x32f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,131952670662715),(2,224854557343762),(3,981874339568910491),(4,981891931754954907),(6,873801142919995547),(7,2089179),(10,15704498285),(16,1315105519970877477),(17,136904634491092),(18,224855228514332),(23,128658363621485),(25,6936836653535033908841005980041234),(30,13020446739),(33,136903493099574),(34,139653010489403),(36,5172631015917117900915636954267800),(37,1067459227310989472),(38,1794174),(39,10403119253),(40,16980582641),(41,77078356133926475786576055),(42,124257028997271),(43,116011497177239),(44,100064081944670),(45,4464580494081135149106),(46,103371644088247579017216094),(49,102762052357510998442393625),(50,1040456323458916500),(52,9298167939325798858904),(53,562999986905161748),(57,9187518980837935956104),(59,7121298993149453263001),(60,4686035980413466722345),(65,93696436745360302324047897),(66,794719),(72,579423041849166354041236054175),(74,38387564223371075123683369),(75,1148544913472233646),(76,107214598766743),(78,107214598815895),(80,563012080190865449),(81,106398090135934631716003861),(84,1121519466746175657),(85,84627500849882925092773908),(87,12544821914595224240210),(88,1540284404378034207),(91,136355549347945),(92,140203236532414),(93,140203236507835),(94,108211478937419116110602265),(97,14295916706),(98,534854479429344209761427701896),(100,8080142335277456433225),(102,136903493492905),(108,123709555335328),(109,70125261608049452212535432),(110,1040442027123564713),(111,8634076146023964139674),(112,873801142920011931),(113,596757225156414555084433989785),(115,631420149132809441467375648930),(116,96722921015237595484061756),(117,1058448729051619482),(118,76472601789873624123146395),(123,684616968657608786),(124,1121528813870293145),(125,869299194036461723),(126,10330856755609085313032),(129,338961118958637127143677166570144519102614),(130,136903493230745),(133,131956429430990),(134,15533194443543337681064),(139,210015244001311),(142,1720563082667376671),(145,11364149218091417665596),(146,8265010643116404113560),(157,1725010612100800606),(158,1585320401456832537),(165,8707921675711229157559),(167,534850852614991881575043637396),(170,4543797081275471995963021739606164),(171,1117009262800322582),(172,4169428084752600752201),(175,1387141674337361955),(179,136904298799273),(181,4464580473188065361940),(182,139103993241793),(183,9372081002115880681535),(185,9335061427474560155804),(186,1148541612991111345),(188,140203907621054),(190,140203236532411),(192,255045269800927689547497005097),(193,1544788004810915872),(197,126457260343401),(198,8855491124150112944253),(199,1121524965579645097),(200,123160269275294),(203,140204444491993),(207,441397848157077526),(208,7261360160768113455343310830166034),(211,202866472665138),(213,8892393620597372362925),(214,4706088541220902511881684694409369),(218,909835989534924979),(220,1121499123834806441),(221,70729171052474814881349786),(223,8523251547150365376687),(224,572008834085085206),(226,9187451436740673716376),(227,62266690315175159169007768),(229,70124818809616195329998984),(231,139646365868087),(232,563016479579676728),(233,8633950029289935356063),(234,1121528264315855017),(235,64078676821784238590795835),(236,123160269275287),(237,1121523314969731241),(238,628949711139100025437410885729),(241,9187564039926034473129),(243,11364059124102127386674),(245,34155954726159423440871465),(246,1878059873988960291),(247,264946674273669980859941609499),(250,129208119836830),(251,25637666910),(252,11438125340071033815102),(253,103371643980144692064665682),(255,1878069771607171157),(258,103915862737067),(260,132506722082992),(262,563016480854605880),(264,11806208975238511042597),(265,1657386792259289133),(266,25637666913),(269,29017208394613598349262876),(271,140202632241335),(274,75264118728131264929120311),(276,139104060448955),(277,12986944728737795022877),(279,10330613566179022938132),(280,16913006713),(282,11806208974138999431207),(283,210015244132399),(284,4464621031976212234296),(286,15975159617400802197542),(287,7121289991998519263407),(288,170436517363774),(289,72542670466868098928804000),(290,563009331411738644),(292,7822284280646087983202),(294,68723839262740),(299,13577312602188096593961),(300,136355549610089),(302,13577312603838974795821),(305,569514684872257055256409866393),(306,188022796754963),(307,136903896236219),(308,210021754331198),(309,767580858404659458988239634470),(310,4868357730335843326791920290250802),(312,1121524965176991913),(315,140203907621047),(316,2535581007851923488125607714504731),(317,1080969476504428716),(318,31132533399492327435911186),(325,136904701305001),(326,139103993340091),(327,1540284404982013977),(328,3813849392709847104247579809864180945163370524),(330,127007687368867),(331,824257148703932567),(332,1040451374918623395),(333,136904701313193),(334,132506252140670),(341,14630772831),(344,14227824723),(345,846779545894019226),(349,2089043),(350,93700016026269975455727638),(351,8043645209532616081502),(352,139104395894971),(353,8892393616748611903657),(354,1720480623255535743),(367,72540161349343768075649084),(370,38387859366772102945759273),(371,9408708772937214582953),(372,569520125960908634903487856690),(373,105565331324985),(376,544992735624077337),(378,113262651236539),(379,66527030845495),(393,108202698242190839950794793),(396,14631469139),(398,8043645207329901371455),(400,1720494917309350015),(402,1144019870952112191),(405,17114497107),(407,14228111443),(420,7379562404180864335931),(421,8855491125801930940616),(423,441399498229973042),(425,572010483352526873),(427,1387144422713827369),(430,37783101119885884667658285),(431,684616968858771511),(435,27718041697),(439,9335137992515241050272),(440,139101912703165),(441,139104932905179),(443,1540314641954725943),(444,8080633275471568978074),(445,138551351550124),(449,103912372674654),(454,210015244263471),(456,1135030266031079597),(457,4746653350453054897094785000423448),(459,594281949282391080278250225746),(466,1053939631262097570),(483,105564391800889),(487,186922681475101),(491,2089050),(493,1032282),(494,623987674079284936485267570744),(495,34155733495848673558994964),(497,16980287584),(504,16980582619),(506,118789505945952442181124114),(508,83419239239165634297397269),(512,8560262138234816569415),(515,123157516902454),(516,1121520015763841193),(518,563016481123401788),(520,572023680713678942),(523,6896229738623997239905925789351954),(526,1396221450084860056),(527,37782916652443498103365680),(531,105565599031351),(532,25502392365),(533,8892199941622730186912),(534,15101288620),(535,31133455745708161044389913),(537,188022797180995),(540,8855504637150166204628),(542,126045163873535462872596498),(546,7261949425668344683305132152602679),(548,563001636575297601),(549,631424684154186520116147323030),(554,12544168821176234745927),(555,2804229396314603143186),(557,14094319715),(558,34156139382775537094877263),(560,99135754491495030840434713),(561,12544740838806815129664),(562,1540287703114391574),(563,4686035991409254162457),(564,2398355985748178894886),(565,136904768561305),(569,11437553315291949621273),(572,105565600006207),(573,132507057873087),(577,229255355588658),(579,7010587004609114628248),(581,684598826111565879),(582,126457259958377),(587,68010047306142167665787016),(589,1724931989905776690),(591,1585320401457225797),(594,15200603549482059644996),(595,131956429430987),(598,463910897484898329),(601,130306356609221),(604,7084369463005841891392),(606,13577312604388730855503),(608,6973698017312745242760),(609,15938410262035792740422),(610,4746633558828592164742293596881048),(611,8560262141533687939208),(612,8560293671679284551816),(614,8389599297),(616,1004412131129745566),(622,1558297154224300058),(624,1585336895406874701),(628,1414199006632304682),(637,72846488539942471228522672),(638,594279229125663114352330793119),(643,105561572720704),(644,436899197338705945),(648,1878057675569782834),(650,436899195996528665),(651,9408708773487305867414),(652,69825901322313),(653,1121523315103834265),(654,119860996235427),(659,8523571222),(661,3837386689775755903014),(662,8892344063958369771673),(664,3357690258173146202137),(665,563009331210444842),(666,125731753547593655125327897),(685,886396504000022853428724441118),(687,9187564034977695187096),(689,70126220825224439517225110),(691,1387144423384752147),(693,7527140881267734954138),(695,106398016348958336475611213),(696,14093884482799194873915),(697,9408686257138100986029),(699,139104932815035),(700,8560329705974935437503),(713,1085497818096607445),(714,69521278309077307217870931),(715,139104395993275),(718,4685914399168258383927),(720,792332405635386348857050251323),(722,562982942528651300),(728,9335110969817629679775),(730,1148531717319377078),(735,1540281106044477471),(739,1148541063235297438),(740,4868335444997432232774293924602008),(741,66527366463561),(742,1715923141182242842),(743,83569393803297),(746,8301940162808614428822),(747,11364149196093332611122),(748,139653010940122),(750,9187559539076863697049),(751,38387342844427242343907398),(753,38387232159456451680182345),(757,1932097572764778528),(758,227061969969246),(759,140203504967873),(761,57491017589530227693566688098145968146),(762,1148557009912078523),(763,3837386691975383162930),(764,4612194984565888786505),(772,14905446649199556313122),(778,140203504689339),(786,1121524415823077435),(795,29319919482879768483069977),(796,206724293787769),(799,13577348635932918030377),(800,4169401059854892146729),(801,109962438058089),(802,27985420347),(823,1121520016569147575),(827,1148541612588466359),(830,109959283810407),(840,83569192640567),(841,210564866211905),(843,136904701452472),(844,136904768757913),(847,136904701190297),(850,2096693379371736322952818771661231999622719710857624141865),(851,131957302050973),(852,139104396091617),(853,138554573168797),(856,1044962120566096035),(857,7010586999661312336025),(870,1720498216380653640),(871,1148544911391776942),(872,1400689309610631223),(873,115460667695267),(877,140203236253879),(881,69825095843902),(884,69825095778326),(885,1121523315305275561),(887,131948912320607),(890,32342566113838216547549225),(893,76473265962754263735599290),(909,123156577337403),(916,4612172461069321281586),(917,9335174003719872667816),(923,1720444882952659003),(924,210015244263455),(928,3800475159739217780754),(929,213859441066002),(930,216058464321554),(931,216059135492124),(932,218257487577106),(933,170982581690390),(934,222655534088210),(935,220457182003228),(936,231453506551878),(938,544997683829129289),(939,841897152841763201380898062356),(940,22885146684),(941,3547457),(942,455617249380880216671682019398),(943,1062978718837366954),(944,3252489),(945,213310356422684),(946,2878034374362090684444),(947,217708402933788),(948,220457316237342),(949,222656205258780),(950,126941195826498353548836900),(951,213860246470686),(952,136905372475561),(953,217708537167902),(954,1139516821147680951),(955,227055728476210),(956,58337681405931764070031520),(957,231453774987314),(960,136904701550793),(961,7527140879617729233055),(962,23576045938027306682605586),(963,3350807),(964,119855290826814),(965,3449113),(966,3514649),(967,3547417),(968,3186971),(969,4169450606049540972617),(976,128656686538949),(977,3219749),(978,161083554103324),(980,3252519),(983,25703718971),(984,572025878461554747),(985,3547433),(986,1058449279075770522),(988,186922681393172),(989,164382088986652),(990,3514711),(991,3514715),(993,28412892959651640734023688),(994,136902688039065),(996,3416373),(997,3449141),(999,3547445),(1000,136905372786872),(1002,3449143),(1003,2941239),(1004,140203504967870),(1005,3547447),(1006,140203504967867),(1007,3416379),(1009,3383643),(1012,23576414949485369715179550),(1014,1139516821147672730),(1015,911184322289079304227459440681),(1019,572025879401341019),(1020,3416411),(1022,208915598811213),(1024,2679109),(1026,13209409049977919619145),(1029,136904768659609),(1030,14130777970944869097497),(1031,3481929),(1033,3187019),(1034,3219787),(1035,136903493427353),(1037,229254751731762),(1038,76775276056729036514721854),(1041,25301082203),(1043,29621708125842119395303462),(1044,3449173),(1045,382838957433831449),(1047,202866405654608),(1049,3449175),(1051,65289410674559257953902742),(1053,27505866598602031528951835),(1054,13020618931),(1056,8892371076209278599337),(1057,140202833862830),(1058,1148547112696815799),(1062,11364059124102127386683),(1063,3514721),(1064,96718234826097957422948393),(1066,1121523314298650777),(1067,15034212510),(1069,3449191),(1070,3481959),(1074,1080992568866242783),(1075,3416427),(1076,11437233557518980341782),(1077,792354167776207739890258395160),(1078,9408920470160737566910),(1079,10134478939),(1080,70125556787483129102762137),(1081,77078356174458872433213630),(1084,126043725032012859100938275),(1085,136901613240344),(1086,4169428084752399376457),(1087,208915598770235),(1088,972894631594852509),(1089,119997325042002836714872873),(1091,1148541612991111342),(1092,10626013689978462388252),(1095,544988887534469152),(1100,124259109585058),(1101,3615985226843783880729),(1103,3416445),(1104,140203504967863),(1108,1720568580225638431),(1110,129206912049330),(1117,15101239386),(1118,9335137992515777994921),(1122,8523301090044801261718),(1128,140203236532417),(1132,8301904132363267735705),(1136,572013781887410217),(1142,93695551495308344738373654),(1143,1121523864859771033),(1144,136902688120985),(1145,1121528813870391509),(1147,1121523314298642585),(1148,8892344059559786389657),(1152,68727597760541),(1156,115463041669793476415594524),(1157,70126220951325229083672742),(1161,119857237680279),(1164,123153826127928),(1165,12618608897491562299592),(1166,1121502422638190742),(1168,25637380193),(1177,69827377856574),(1195,69827109281848),(1229,136355549855849),(1234,1693419987928932408),(1238,4464580494080531169330),(1241,215509513912350),(1242,2877989338365145890834),(1246,208915598770241),(1248,139104127639708),(1251,3383607),(1253,158883859677202),(1254,2804202360970796040210),(1255,25692477869171840758489106),(1257,1062978719374139562),(1259,17114685598),(1261,13020651699),(1262,139101912670395),(1263,1139541013624758459),(1265,138552223989949),(1266,14698569890),(1268,129208120131762),(1273,93695551328666912121307177),(1274,11437260579666835947545),(1276,3800380596242677555223),(1277,1765463286167887918),(1278,140201558532283),(1281,8560329705973794463902),(1284,13356089502),(1286,1612413472376422503),(1287,14130498728526183063577),(1289,76170997623372957215072426),(1290,8782808302992468426925956108288060),(1291,1765463285496799278),(1292,188023401308239),(1294,3137879),(1297,136903694753975),(1298,136904768495799),(1300,3088753),(1301,544992736429490246),(1302,3383679),(1303,3137913),(1304,25301082174),(1305,3416405),(1306,2793801),(1308,140203504943297),(1310,3514709),(1311,25703686200),(1312,70126220762173494508462216),(1313,140203907465374),(1314,27918278712),(1315,544982289659396116),(1321,27717001310),(1322,20737679454),(1323,136904768495785),(1324,136904701386921),(1326,186922681532441),(1327,869297544769233046),(1330,9187528014428355788997),(1332,18611017479185178991377928238252908562),(1333,3449209),(1335,186927177965650),(1336,4686017992406457630776),(1338,210015244525647),(1339,72543371461158397644308592),(1340,1720444882751447102),(1341,136905372786904),(1344,23690469470),(1345,210015244525630),(1346,1148521271623344282),(1350,190222021910554),(1351,12987016787982039982112),(1352,6715299458698818625590),(1355,7121285486749557342374),(1356,3383639),(1360,1720444882952658999),(1361,1720444883153985591),(1363,869298094726373530),(1365,210015244263479),(1366,4464580486933705687060),(1367,1720444883153936439),(1369,193520556793888),(1373,25233924161),(1374,9335137974922719461552),(1375,16175128734),(1378,140202632290487),(1379,562982942528651284),(1382,131954818482281),(1383,14228693186),(1385,77077581330120440196440217),(1386,70126220802705891154796680),(1388,139102516682941),(1389,139104395894977),(1390,264946674236744959268122492955),(1392,16175161470),(1393,25502392385),(1394,544992735221399577),(1395,1540287703718445129),(1396,22817710105),(1397,25233924121),(1398,1387175210046152740),(1399,196819561537603),(1400,1441187618846335008),(1401,1387175208435343380),(1403,1396151622773956630),(1404,767586904140674781940600422438),(1405,11806208971939237896224),(1406,1540276157235519513),(1407,4685752248689140056102),(1411,1121523865664954521),(1414,13577312604388730871881),(1420,22817710100),(1421,9187302805307043135638),(1423,4612095892726682681364),(1424,193520556793936),(1425,22817710148),(1426,13577312604388730609705),(1427,572007186159820825),(1428,1540282755110592537),(1429,68312352435422232300568732),(1430,544992735221301270),(1433,2810167),(1434,206716306726937),(1436,3137847),(1437,38386863053415099488682022),(1438,34156102471260893316792361),(1439,1585329197751713865),(1440,13208337187768711438377),(1442,8670992136225057816730),(1446,563003286044147771),(1447,563003286043983904),(1448,563016481123401784),(1449,25569517662),(1450,69827377856606),(1451,69827377741884),(1455,25502392379),(1456,1540282755714572313),(1459,4612194984015730016298),(1463,918840439406518426),(1464,767553957074780194301421215794),(1466,25637372031),(1468,210015244263483),(1470,3481969),(1471,188029843783762),(1473,25301082206),(1474,27717795967),(1478,124258908389563),(1483,562985691710414870),(1486,124258908332215),(1487,13577312604388730609711),(1490,13245041498890372005926),(1491,65288783480752204265234568),(1493,9408681751339450286230),(1496,869295345343127705),(1497,12483739699),(1498,1585320401457127455),(1502,12986944728737325310021),(1506,69827377741889),(1508,1540282755110805583),(1509,16980385964),(1510,16980287660),(1511,109414226288823),(1512,210015244181535),(1513,1891580569482674205),(1515,1040435979809480854),(1516,14094177263506634293307),(1518,8523251547150365376681),(1519,167680758104094),(1520,136902688039081),(1524,1144046262452601023),(1526,123156108107928),(1527,8744801627218759721096),(1529,1058450378654703779),(1530,572023680109650011),(1531,1612345848115945507),(1534,136902687924377),(1535,4685981960860726968368),(1536,855787295844130979),(1539,139104060186811),(1543,1067459227311112376),(1545,61146779975912190292852171955702579228),(1546,23019364412),(1547,423376851571097625),(1548,8228117156068496638111),(1550,188022797328454),(1551,188025011920966),(1552,25502392349),(1554,9335110951675620638893),(1555,16175161502),(1557,855787295844221085),(1558,69827109331000),(1559,65289410679062857581273236),(1561,25569468472),(1562,563016481123041336),(1563,170428463505433),(1564,1085497268139319472),(1570,11806353092076257107993),(1571,9187518984687434784937),(1572,1720444882952609847),(1578,122607761555607),(1580,873798943896707223),(1581,1540282754305286169),(1582,34155733437280435375947804),(1584,11437260581316170539046),(1585,139653010899039),(1586,105565599555647),(1588,188022797328406),(1590,11275280441),(1592,155586130198558),(1593,136904768413849),(1594,136903694672025),(1595,15034171487),(1596,1008926177526276180),(1597,3763473600595984924690),(1598,58492968678424516077044824510010982424),(1599,22971951954095916701679640),(1601,572011034853228594),(1603,1270046982970499095),(1604,1531278304836460615),(1605,136903694753945),(1606,155585324793874),(1607,229254751731771),(1608,136903493345433),(1609,210015244525659),(1614,855786745887121574),(1615,11437553315291949621270),(1616,11806425149670295035945),(1618,23019364411),(1619,4685909879624370192409),(1623,572019281593352265),(1624,8518876981115223087131133028556850),(1625,13208350699117684908073),(1626,96718234970215894344867865),(1628,229254751731747),(1629,1135037411111706780),(1630,1585320401457225801),(1633,1878059874593038386),(1634,1148521271623344298),(1635,139103993241788),(1636,227055728476219),(1637,1387175209643384873),(1638,139103993036956),(1639,28186763361),(1641,1080967826297438376),(1642,1004408832393609375),(1643,11363577191111296696349),(1644,1387155418434175005),(1645,68726054076475),(1646,11806353092076055756831),(1648,1896074272699867186),(1649,7139648369265570307300319761235992),(1650,136904701452441),(1651,235851754487840),(1652,572010485298929714),(1653,113262651236535),(1657,66526158192659),(1658,1387163115082678308),(1660,382838957433831444),(1663,4685936899572464279593),(1666,69827377741883),(1667,69825901248591),(1670,22817710099),(1671,155585995964444),(1672,188022796804115),(1673,2804202359321729925138),(1674,136903493492920),(1675,4132561623149539852316),(1676,209465488687166),(1681,1765480878152605755),(1682,1941693),(1684,12765570287405265018909),(1686,129206710657187),(1687,129206710624419),(1688,13577312603838974894153),(1690,11806488217657465593881),(1694,68727597391928),(1695,11806488226453558616105),(1697,2892123),(1698,12027736557651680100423),(1699,188022797279302),(1700,1585377027581288542),(1701,855786745484386458),(1702,188022797148227),(1703,3615931167705068355609),(1706,1612345848115830819),(1708,1711436581904424997),(1709,1896067125874008089),(1710,208915598811181),(1712,1062978718233223331),(1714,139103993340097),(1715,1878059875398467634),(1716,4685981953161528041513),(1718,16980287578),(1720,136904298897592),(1721,1860038329258098762),(1722,8634112164370051825758),(1726,136903493099584),(1727,8301904131263286288537),(1729,1396151622572630038),(1730,186923084324889),(1732,3800349060048760324114),(1735,31435871780657390866972694),(1737,1008928924963709084),(1740,1121515067961442473),(1741,140202632290491),(1742,3579091735399373479961),(1746,136903694557337),(1747,1004406083547381919),(1748,93696436785893249061896230),(1750,210015244181551),(1752,869295345141883030),(1753,1585329197751689289),(1756,186922681638989),(1757,126941897095523625045860396),(1758,9334921800491271078058),(1760,140202833617055),(1763,136904298733721),(1764,15975132599651529965590),(1767,1121528811856789657),(1769,68311909709049317496742046),(1770,13208377722364716572713),(1772,170428664832031),(1775,1144019871287656606),(1776,27985420353),(1780,123157785935999),(1781,186922681647133),(1782,96725429056287803458338861),(1784,186923084324884),(1787,8892344075503443386521),(1788,68009198652322638539915417),(1790,131953878958207),(1794,188022998654998),(1795,210015244476478),(1799,126455112851618),(1800,855784546461073431),(1801,188022998655046),(1802,1540287703919845449),(1803,25636626523),(1804,10403119255),(1807,136904701649097),(1808,136905372737737),(1811,1040437629345521833),(1813,72846304040963891955007624),(1817,544992736093814834),(1818,104466155389085),(1824,122609707712663),(1825,436900846606229533),(1827,8892393620597372362921),(1829,36573843407512661087682610),(1831,69520023853916902279889046),(1832,136904768413865),(1833,136905372393641),(1835,70126184012814281074090120),(1837,15347970323293260890137),(1838,29621708125840470060711961),(1839,188572821504050),(1840,124808261599429),(1846,8375691108658105884822),(1848,4169446102449645043785),(1849,206716307120201),(1850,72845197051658138817970329),(1852,27717001295),(1853,8523265061247782371497),(1856,1396182409099534358),(1857,1121523865061089433),(1858,1531270608053706825),(1860,1540300898462031945),(1861,11363757335096391557140),(1862,14093884482799194873911),(1864,2804229396314603282450),(1866,107212853936277),(1869,1396146674501730326),(1870,855785096552456355),(1872,13245014476742516326422),(1876,1148520721666203814),(1877,1387177409069375524),(1878,11437553315291949621286),(1880,1558297154224300106),(1883,1080992568866095295),(1884,122609372291223),(1885,255045270243739620958341095474),(1887,616563659809352239834249511062),(1890,3948071662765442908210),(1893,123157785346099),(1894,959373384130699413),(1898,14228324501),(1899,9187559539076863951001),(1900,1121515067961434281),(1904,4685914399168258359346),(1910,13577312604388730871887),(1911,1827007),(1913,107212988154007),(1915,15101239468),(1916,70126220951332925597876386),(1921,75264155603631956639121576),(1922,69827109388385),(1925,7600914342914796273814),(1929,9372067518257852506171),(1930,36574175471427834085908539),(1931,14698586284),(1933,126455112474729),(1934,50779053851881583470403639),(1935,139102516650171),(1936,112163139592379),(1937,6198614972153513599031),(1939,140203907621057),(1944,136905372639433),(1947,1121513418693992617),(1948,136901614297225),(1949,1042376645943762611114231652402),(1950,8523224525002509721750),(1951,17114734750),(1952,1121528811856863385),(1955,17114652830),(1956,27985420396),(1958,4706091024656767464244714648445094),(1959,1585399025263771742),(1960,27986460864),(1961,113262516986039),(1965,9408663729243554046105),(1969,1693479915003781176),(1971,4612172442925231693850),(1980,842270998262964375),(1984,15033426015),(1985,17047486559),(1989,1144050659827318879),(1991,15705358435),(1993,1144052858850607199),(1996,8670956115125022974135),(1998,1612417324895764584),(2000,3800349064997367988247),(2001,1053968770869780564),(2007,139653010636968),(2011,12483272765),(2013,138554573144173),(2014,105564391481393),(2017,563016481123082296),(2018,12885925949),(2020,1711499815500619836),(2022,136352328237113),(2023,986394983572717723),(2029,12214804537),(2032,1414166021283471386),(2035,102266796236863),(2037,25503432812),(2041,139646366220350),(2043,544992736429457481),(2044,75263934305761713915961535),(2045,8670969634170376544442),(2046,136904298651801),(2047,8670969634170376511647),(2052,1121515067961319577),(2054,9372026969915737309268),(2055,63475763668198435427893396),(2057,102262970982504),(2065,140203907342523),(2066,8707921672961711890605),(2067,25502941309),(2069,9408681751889541669027),(2070,2804229396314603225116),(2078,139654084739231),(2081,210018935758907),(2084,210023768080566),(2086,75264192569183745544298681),(2091,1062978719843958959),(2093,1540282755311919129),(2094,23019380833),(2097,13577668421745246044264),(2099,4464580486933705687065),(2100,103371644034197779305365586),(2101,1008889885857603607),(2110,1008908579635978298),(2113,106663500800151),(2115,13577366650333239771184),(2116,927842140230459543),(2119,139654084378792),(2122,11437846116895210397755),(2125,1058450378587398298),(2127,1490995),(2128,229260389007442),(2129,6715159835566370603064),(2130,27985969277),(2134,140203907596471),(2136,9371999958216128135272),(2138,1540287703718469705),(2153,1540357530626621534),(2156,1540357530625753161),(2164,58337681405931763935813792),(2168,1630362445917511754),(2170,131957100691615),(2172,12885893177),(2180,1787985683558973458),(2181,255045269800963724391762772009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2304538 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7c6451850b0ef5 0x5f43ee8f8f1f92 0x96e007895f213e 0x3d9c240847d03dd) (w 0x547c782df0a66 0xb544bd835d12f2 0x7cc34687ba83df 0xc8c4de82a701ea)) (q (w 0x1f8445187c715e2 0x1ddc0d281a30fe2 0xd74413881b0ef6 0x9e44de41a385aa) (w 0x9e63f088a31fc2 0xa946c1803f0e81 0x9e43e587d5054e 0xaec0d186010c06))) (q (q (w 0x25dc0f581ef0cc6 0xd74007895f213e 0x96c48a88ff05aa 0x2c1c20e403f92f6) (w 0x228c7de87d50c9e 0x1afc0178fc9083e 0x96c48a8479007e 0x24ac47f82d51f8a)) (q (w 0x1644091403f92f6 0x33847428d128247 0x16444a7806700de 0x1afc70f8979127e) (w 0x3694472909512ee 0xd1c15382a50246 0xb5484f8197122a 0x25fc15d892b11fe)))) (q (q (q (w 0x1f543e58829007e 0x1f747c7877a8347 0xaec84f81a302fa 0x23942ee81228347) (w 0x427c3bb81810f8e 0xfc4bf82bb05aa 0x23fc4bb892b068e 0x17242d382be807f)) (q (w 0x65c00785dd02ce 0x48e35f87d90b6a 0x3ef4188888907a1 0x180c3a2879b0246) (w 0x1afc4bb803f0c02 0x25ec47f82d50bc2 0xd1c3f981970e2e 0x3f8406a80d3019e))) (q (q (w 0x24ac0d187e108f2 0xfe48a800f12be 0x3adc1e18e1f09f9 0x32c42d3873f04a2) (w 0x16d41a3803f12f2 0x24ac0cb891508f2 0x257c0d182bb213e 0x2f449f403f801e)) (q (w 0x21642ee81671192 0x2cf46b388e51062 0x5f43ee897712f2 0x25ec47f909f007e) (w 0x9541e8403f8576 0x1edc344814503e6 0x1d143a487270f36 0x20ec06780d301aa))))) (q (q (q (q (w 0xd5c2748fe102c2 0x1f7c28887f31d56 0x1f4c3ea889f0f92 0x27c4bb88e5212a) (w 0x1c4c2af8a7b0caa 0x3c4af81970bc2 0x24ac47f82d5213e 0xfc028897f1f8a)) (q (w 0x5e205ec479122a 0xfc05e80d5a046 0x174412581c6807f 0x87c18385d31086) (w 0x25fa05ec3b90cee 0x1cbc0c682490b22 0xfc4508f8f017a 0x25ec738893f1db2))) (q (q (w 0x169c42189770d7a 0x65c15d873f0172 0x31d401f88a112f2 0x54a05ec03f032e) (w 0x65c06c81071ffa 0x2f41df83c10076 0x353c464403f807e 0x1b2415d81511f1e)) (q (w 0x23fc01d8a3901b2 0xebc1d98bb31086 0x65c1be83a90762 0x3a845a040bd807e) (w 0x25dc7c78087033a 0x427c47f88e50172 0x18bc169830b1192 0x1c4c38b8dc71446)))) (q (q (q (w 0x2f43ec803f032e 0x2f600489da807f 0x10dc23f85bb0985 0x189448a412389b2) (w 0x58668982a882a7 0x28a0b3c7d713e5 0x1b3c16840a38b52 0x5f621d8c5a82f3)) (q (w 0x141a0c0c6331fed 0x7720cbc5a90b66 0x194452041a3959a 0x43a40d984c0838f) (w 0x33d20eecceb0076 0x4920f5c3611ab2 0x4965e68d25044e 0x7be1478b3313e9))) (q (q (w 0x142c16c82811cb9 0x926406857083e7 0x23ba12ad04d0e29 0x3745ee425b860e) (w 0x25aa13cc6db060a 0x3d4c19d42bb872e 0xbe67108dfc85bf 0x125218dc9e305bd)) (q (w 0x1a1a8c67f099e 0x1d7c18d43558256 0x22b4061820306a2 0x118218dcb9d0526) (w 0x3a4424d4357946a 0x2c8c2708d4d1a1a 0x213c45888331052 0x10046a3435d916a)))))) (q (q (q (q (q (w 0xdd659184130bca 0xaac464905b11fd 0xd421c7c8b11066 0xb2a1cbc00b0c26) (w 0x331a1ccc1bf2112 0x16bc5da43ab9e3e 0xeee44f8c208763 0xefe26d85ab0bc9)) (q (w 0x3862151c2a30f71 0x200422143c18606 0x370461343c38836 0xf2621d875c878b) (w 0xf4622586c503b1 0x821f0c4d50af1 0x10b2010c2170f4a 0xf963088493204a))) (q (q (w 0x244a130c23704c1 0xa4c54b40fb81f6 0xb241e082d087cf 0xf061848e748593) (w 0x4bc77b826f00ed 0xc240a885d5174e 0x9d41e0426f8032 0x24a43b8896e8783)) (q (w 0x107e01f89688803 0xb1619082670589 0xb1616290a5115d 0x2322216cb5712fd) (w 0x111e47f8435964e 0x112e4648afd11fd 0x1c3222cc63d1619 0xe5a230c705016e)))) (q (q (q (w 0x25fa1cbcd610956 0x427c49588e500f2 0xd4c460407991fe 0x65c494446d9246) (w 0x11e617188e4832f 0xd7e4b4835f1255 0x37221a9c35312d1 0x2bf46c788390dee)) (q (w 0x10ec0ce808705c6 0x21c2ff819e85c7 0x67e21d88b911d2 0x12b488585ff1199) (w 0x67e2ca843b033e 0x25dc49588e111c9 0x25ec028897e892b 0x24e431d82e28953))) (q (q (w 0x12a2171c8df1186 0xc3c08144c18e3e 0x172081c981092a 0x1f408190690936) (w 0x22c441983190a7a 0x1764c08c630e62 0x30842148cbd19c5 0x22bc45a889f109e)) (q (w 0x2c628580b10e62 0x2c441988b11925 0x152c2a788c1118e 0x40e1a9892a8163) (w 0x2592187c84f06e9 0x25c47c585a9001e 0xd0c36981d286a7 0xdc048813301ca))))) (q (q (q (q (w 0x23fa048c51313b6 0x403c766898106be 0xedc09785131a5a 0x352c1d3800f0122) (w 0x3942be89db1e2e 0x4be00a87208123 0x161478b81fd0ad5 0x25a20e9c3a701ca)) (q (w 0x4bc4bf41a38346 0x15ac10e878286bf 0xe9c0728f170b0a 0x14ba24dc12706eb) (w 0x25ca056c0b5015a 0x2d64ca8f93111e 0x1c2c4b883530bd1 0x228c4538a6b109e))) (q (q (w 0x68a05ac0b5025e 0x152c38884fb1df2 0x4dc16980b50616 0xdd40a484c507d2) (w 0xd942b58221043a 0x3c5c06f85870b0a 0x6ec37f849b0526 0x144c00783a703a6)) (q (w 0x2c2be80e5006a 0x3f0c49b40b58122 0x25f47e68a3f0e62 0x1cd45178aba81bf) (w 0x4de0b789351332 0x25f409b801501bd 0x4de619812e81bf 0x25f47e680df1f26)))) (q (q (q (w 0x37e007857d016a 0x37c14983b70375 0x24400580e5006a 0x40941168da681bf) (w 0x124c3088f1703fa 0x37c0b7c0911ffe 0x153c056871681bf 0x3c0fb40998132)) (q (w 0x101c1228196815b 0x144c297805f015a 0x4bc44e8a2d002a 0x4d41be89328347) (w 0x540d1854f02b6 0x103c5ce809912fe 0x144c2bd85890f42 0x2d42be8091006e))) (q (q (w 0x5bc06f800f1302 0x2d4c097409181ca 0x22bc44f835e8133 0x5bc04885a7015a) (w 0x33ac3bc40918b0e 0x43c2056c03905fa 0x216c433861b097e 0x117439888b1115e)) (q (w 0x2b6439640b58bfe 0x56e0d886b081bf 0x5be7468b391b51 0x68e49e863b12d5) (w 0xf6a0adc15b0185 0x25a449581030a2a 0x74e0078c768363 0x40c0a089810c6e))))))) (q (q (q (q (q (q (w 0x21aa0fbc9691256 0x87648a83851a6a 0x231c47e80870579 0x257c1bb88fe845b) (w 0x1cc79b801c848b 0x138c4178b0c857b 0x25a427181f686a7 0xee42438a8483ef)) (q (w 0xae015839086eb 0x3ada0b7c19d02dd 0xe4601f887300a2 0x13420b3c1671ba9) (w 0x10ec2ef41338266 0x34a46a1813c880f 0xcec87a80bc827b 0x276a05ec00f0ad6))) (q (q (w 0x60c573440f836a 0x11761d7886c8307 0xf42243c03f00a2 0x3afa1e8c6c7007e) (w 0x1af479f8131025a 0x20cc40244938772 0x28b4551449b90b6 0x76c14a82bc8987)) (q (w 0x1ce14a8072857b 0xa564148833061d 0x297c1d180fb154d 0x1a9c0b940fb8602) (w 0x197c639430f8e5a 0xc0c61744c58f8a 0x64409380c6899f 0x11da063c4c903b2)))) (q (q (q (w 0x7820c8c42509d6 0x3120efc1df0446 0x10840ef81af18b2 0xc0c0c8802d098e) (w 0x24c41b40c58032 0x109425784768127 0xec0d981df005a 0x31600c8303018a)) (q (w 0x6461818c590599 0xaca0a7c309029d 0x2f342c389dd01da 0x6dc7a640ed8b32) (w 0x53a0d9c2fd01ba 0x2fd44b4407580ea 0x1fbc58688dc829f 0x14444e38b7083c3))) (q (q (w 0x1da111c88d1116 0x2ec63140778766 0x74e0e98f828567 0x238a166c08512d9) (w 0x2144b543b3810a 0x131e03389ce88ef 0x25ba264c0ff1225 0xef40dd44d18dde)) (q (w 0x334c1f544d9806a 0xebc01f886c89b7 0x13841e88a3889c3 0x1ecc3ad86a487a3) (w 0xb7442f88610f7a 0x13862ab8e8285bb 0x327a274c54b1b31 0xa2c01144eb8da2))))) (q (q (q (q (w 0x22c414a88b48517 0x7162a881c4852b 0x25dc84f816711fd 0x387c2a8871705a6) (w 0x1544389865911ca 0x23a467f890289df 0x35944bb898109de 0x196438b82d3038a)) (q (w 0x387c2a8803f0e26 0x6741408ba489df 0x262c47589051966 0x35944bb862f09de) (w 0x196438b82d3038a 0x14470f85510e26 0xdf43958fe689df 0xfc4c081c509de))) (q (q (w 0x7162a887130cb2 0x1a0418c81a71649 0x18bc1b982290b22 0x1c4c70f86631f1e) (w 0x1444958dfd0aa2 0x154451187130cb2 0x19a20d3c03f1302 0x219c2ad861b07f6)) (q (w 0x21dc43a85c310b6 0x25dc36e80b517fe 0x245411486811f7a 0x198c7c781a70506) (w 0x387c1b9895f1302 0x1c4c32c862f007e 0xbe205ac5511446 0x196401f8981051a)))) (q (q (q (w 0x25e20d3c5510e26 0x25ec0d381c5016a 0x1964472897f00a2 0x21ea05ac5510e26) (w 0x2d404f830d092a 0x154438987170cb2 0x2d601f89811c3e 0x15dc34082ab17fd)) (q (w 0x54c01f89810452 0x25ec4c08ed71f7a 0x14434c862f1b4a 0x155438b830d007e) (w 0x3324412852282a7 0x137c23e84a4834f 0xfd469141c58832 0x48c39d85390c0e))) (q (q (w 0x28b454c8cc9147a 0x48e3e387cd0f9e 0x1a1423e8d730389 0x33640d386051a26) (w 0x1f0c04081230552 0x2964472801105de 0xa0c036840712ee 0x24fc1558979129e)) (q (w 0x26040a988c90952 0xfc1f8895f1aca 0x25fc512862f016a 0x48e48a892b0cde) (w 0xb6423980870e95 0x260409188c911fe 0xfc1f8895f02a6 0x142c4bf80b5122a)))))) (q (q (q (q (q (w 0x48e4bf83f112be 0x257c0a984351301 0x16444a7803f0aee 0xda407d41a791fe) (w 0x69c49582a98aee 0x48e4bf80b50246 0x1443178e511599 0xa6c28c8976834f)) (q (w 0x25447242d9860a 0x48c4c084a905b2 0x2d40d382290d02 0xfc4bf857712be) (w 0x273204ac0b5127e 0x232449f807f038a 0x141466b881b0c0e 0x22bc4a782811986))) (q (q (w 0x1d6c3e58ded145a 0x1f5457b8281116e 0x1ccc4bc838b1162 0x23fc175897b0716) (w 0x1644340895f012a 0x14414682290aee 0x2d40a9803f1302 0x25609183cb12fe)) (q (w 0xfc482482d912bd 0x1fc469f88e51302 0x79c3e387c9145a 0xf2c0a9893f129e) (w 0x260448a83470506 0xc1447241a7807e 0xf2c15582bf1ad2 0x151c38b8981122a)))) (q (q (q (w 0x54c25481a70b0e 0x25401f897f016a 0x76c03940958246 0xbe35f802e80e7) (w 0x3ae205ac06b12bd 0x87c1f38a5f09aa 0x130c44e41238602 0x74c25c8ae31522)) (q (w 0x54e5fe898112d2 0x54e0a9865914ad 0x1e64c0871f00f1 0x155c14a41a782a6) (w 0x99c0e9864d071e 0x25a44c081531bd2 0x26040e987310a3e 0x76e5298824838b))) (q (q (w 0x3de2d6850501ed 0xe7463f8c5d0bd5 0x1a341b188b50736 0x2d5c3988aff0d1e) (w 0x25dc0ce816f16aa 0x27c4bd88e505ae 0x16b447f828101ee 0x260428f802312be)) (q (w 0x3d041c7873081ef 0x3dc4c0895f0b5a 0x714011896902a6 0x345a07bc1a70a3e) (w 0x31220a9c93f167e 0x147c133891503a6 0x24543d7898111fe 0x26020b7c51f04ce))))) (q (q (q (q (w 0x54a0d3c9691926 0x127433180f30432 0x4bc39285610aca 0x227c3fc884f0e42) (w 0x14140d388af116a 0x257c4b489810b5a 0x35a079c0f702de 0x852078c04101e2)) (q (w 0x2cfc1ae40f78276 0x25ea09dc8b5109e 0x114c398898106ba 0x25a40e9898101ee) (w 0x99c1c180fa81ef 0x2f120a9c51f122a 0x45c63f416f8b5a 0x3a140ff85e9115e))) (q (q (w 0x30841838dcf1246 0x1b640798d8508c6 0x20942d6850501ee 0x147c3928219108e) (w 0x25a44c0889d0e42 0x25a44c085ad14a6 0x24541458044822f 0x45c4af81a784ce)) (q (w 0x69a08bc0f30a3e 0x257a0d3c0f30a3e 0x260408b81a702de 0x1140a9411792d2) (w 0x191c011895f0b5a 0x147c08b8a250ee2 0x3dc07989691302 0x3a142f9852081e7)))) (q (q (q (w 0x20a43f18187030a 0x169445c88c100ce 0x367403588a3113a 0x1ae2828ae306b6) (w 0x1aa07bc493043d 0x17e449f406b8506 0x1d6c7e280e8822f 0x257c2828a6f105a)) (q (w 0xf720a9c0f3001e 0x31d41e3865300d6 0x147c38f8e530e26 0x74c007895f12d2) (w 0x3cc07b80f3122a 0xc140a9406b9446 0x20cc702416f860e 0xb2c03e87251146))) (q (q (w 0x351c6448b20834f 0xee40b781a6838b 0x336c3bb891504fe 0x228c4198829038a) (w 0x1c9444e88a7109e 0x14144b4806b1446 0x3cc007895f03a6 0x1ac5118fc480d7)) (q (w 0x12140f48b6680d7 0x1e44409876f01e2 0x44420d84570ff6 0x127c59f804107ee) (w 0x14842b08565077e 0x20a43f1884f0a46 0x2d3c451889d114e 0xf420b7c5050e4a)))))))) (q (q (q (q (q (q (q (w 0xc0438a8be10ca6 0x79e07b8fb6834f 0x2cfc425883321b1 0x25a428f81e712f6) (w 0x434a0f3c1d301e6 0x74c28f81e7182a 0x155c49f806b0aae 0x194c0a941e780d6)) (q (w 0x15640d38be10e2a 0x3cc0f3851f00d6 0x54c07b806883d3 0x15640d3800f0e3e) (w 0x1ac07981e70a3e 0x3c0a034c1e9060a 0x351c460843104f2 0x148420988331ab6))) (q (q (w 0x3c4af85051052 0x3cc451806909c6 0x74c2f284d70bd2 0x1ae4b488a7109e) (w 0x3cc03586b512f5 0x1a5c2ac406b80d2 0x409a0a9c3011446 0x1a428f815300d6)) (q (w 0x5408b897a80d7 0x215414d87d1159a 0x1ac18389690d7e 0x782034c0f300d2) (w 0x25a439088a516fa 0x33940798acd005e 0x45a017c97b0d3e 0x95431786bf002a)))) (q (q (q (w 0x25a428f897b005e 0x3cc35a80f319ca 0x1a434888fe805f 0xbe017806b83a6) (w 0x1e640b786030e85 0x19c63e814306c2 0x44c6a3843f00de 0x21242f488311c0a)) (q (w 0x2f4c6ae8c7c822f 0x45c29188291146 0x45e28288311092 0x1ff42b083f72059) (w 0x1fe41dd85211aba 0x141408b8a33113e 0x207c3c880f0822f 0x12fc0e284e719b6))) (q (q (w 0x15945908bbd093e 0x213c09c8b230ac2 0x2d3c41488330fc6 0x1124451889d114e) (w 0x1414571835b016a 0x74c079800f12be 0x3d0449540b592d2 0x1abc4bc4153927e)) (q (w 0x3854418909f1ace 0x14144b4815312ee 0xbc079800f12be 0x2d4035897b00d2) (w 0x25dc43e811680d3 0xa1464640b595c6 0x44c3bd8cdb01e2 0x15942f48d4d038a))))) (q (q (q (q (w 0x148c5918d0d1c0a 0x20a441987e3109e 0x2d4451889d114e 0x1ac04f80690a0a) (w 0x3c4af896903a6 0x1372017c02f01e6 0x20cc12240698fc6 0x24aa05ac8a300d7)) (q (w 0x28b470b40f38b9e 0x257c813889d0227 0xfc4c0851f04ce 0x15446454117805e) (w 0x26020a9c02f022e 0xbc01f895f088e 0x5bc2a88a2282df 0x147c133811702a6))) (q (q (w 0x10248474117805e 0x54e017803f022e 0xfc4c084671255 0x423c80488c9005e) (w 0x154408b8153122a 0xbc710802f007e 0x54e0ed8ae8822f 0xbc01f82c51301)) (q (w 0x28b482141db8a3e 0x5443f41e1913a 0x99c48a86ad03c2 0xbc01f89810046) (w 0x12841ab41e18a3e 0x239468b80630946 0x3084301893f1192 0x1b64356818b12ee)))) (q (q (q (w 0x198c0ed811703c6 0x1c843928219025e 0x18e01781e112be 0x427c68b84a3069d) (w 0x18c09786631842 0x1b6439087250432 0x18e0f0895f0a0a 0x18c451882914dd)) (q (w 0x18e0f0895f0a0a 0xc48a826702dd 0xbc28f803f1302 0x1464112406380c6) (w 0x8c49f88ff12be 0x260428f806314b2 0xbc0ed8117007e 0x18e01781db1b8e))) (q (q (w 0x5be0318ffd005d 0x2454495834501f5 0x228c5af8ae30e4a 0x23240368df11052) (w 0x18c28f828b12be 0xaac0a940fb82de 0xbc01f89811192 0x99c6fe415382de)) (q (w 0x260428f80fb02a6 0x2132017c02f007e 0x5443f88a30f96 0x245451286ad1f6e) (w 0x147c01182670c8e 0x3ee017806302de 0x2b8c03e891d1255 0x20a43c788a3014e)))))) (q (q (q (q (q (w 0x2c7c6f88915105a 0x2394008806d05de 0x3ec4af893f1192 0x18c0b7802f1ca6) (w 0x18e4a7802f822e 0x63207dc18b1f39 0x228c42d80fb1c42 0x260207dc015137a)) (q (w 0x3ec138803f16ea 0x544de889d145a 0x45e01f81ce81f7 0xc6a0a9cd051229) (w 0x1f43408b1b141a 0x216c44f85430e46 0x1c7c45888af1066 0xa4c4af850b0876))) (q (q (w 0x257c15581531c2e 0xc1438c862f0afa 0xd6c49f811711fe 0x151c01f898101f6) (w 0x283c399411780c6 0x2ff447f88c90716 0x18c2a381171db2 0x45e01f898106b6)) (q (w 0x257c28585cd15c5 0x22720b7c0cb1f9e 0x3bdc5718d4b0bda 0x5ba0c6c57d0556) (w 0x6344c08fcf0556 0x3ec14988ad1a5a 0x260408b8003122a 0x307a0b7c03f00c6)))) (q (q (q (w 0x32ec595418d943a 0x30c18d82030d56 0x1c7c0b786fd0a26 0x45c001891500c6) (w 0x5be07d803f1302 0xfc0b781cf11fd 0x45c01f807882df 0x22bc155873680f3)) (q (w 0xedc61341178c8a 0x7f4297804f0686 0x2e742c78ef71cc2 0x13e1498ffd0a8e) (w 0x13c37e86e50635 0x1e42be8117122a 0x1c7c0b78e210e26 0x18c2a3803f1302))) (q (q (w 0x13e495897701f6 0x35fa021c0430045 0x28b4454407984ea 0x3ee44a884f1116) (w 0x21a208bc47d0ac1 0x5141ec416f8502 0xf4c08a83d8828b 0x6941c382b4822b)) (q (w 0x6000902c839f 0x7e20edc5b50721 0x22743ea8a2d0e6a 0x7443b241e19146) (w 0x78e385888b1cf2 0x2df425e8bc90471 0x79e4458a991126 0x8cc088804114d1))))) (q (q (q (q (w 0x37b41e981cd01ea 0x1c241918fe107aa 0x1f7c3ad8aed054e 0x22bc45b87cb14d6) (w 0xd1c14182ed1162 0x228405c80528083 0x446264833a81eb 0x3ac19d84c905a1)) (q (w 0x3ae149824b049e 0xcec1a1836d1225 0x1dec1508b18839b 0x52404941e99052) (w 0x153403a80c50127 0xbfc149839880eb 0x7e6287881a818b 0xb7c10ac4c90685))) (q (q (w 0x1be452342198526 0x22343e48cd700de 0x171a114c2ed0e12 0x136211cc5170262) (w 0x3fc003412d825a 0x3b62cd80ec84e3 0x1032090c12107d9 0x1fa2145c3610d1e)) (q (w 0x88405e42958476 0x1cb45e685990b36 0x2b6c1b4816d0752 0x366c2d88856817b) (w 0x1b9c603422186d2 0xea439f885719aa 0x1b2c04b429b86d2 0xad61438748812f)))) (q (q (q (w 0x7e215fc8ed0a7d 0x3bb20fccd89050e 0xd6415342c58c62 0x26041408c8285b3) (w 0xbbe70b898085bf 0xbe6398849b1161 0x25ea18dc05100a5 0x318c70b89690276)) (q (w 0x25fc028809512be 0x18c4bf434f805e 0xd66374898086af 0xd5c38f80950151) (w 0x19d4006834086b7 0x66c11e435d8c22 0x205400280d11366 0x2c9424e84851032))) (q (q (w 0x2394495825f1aaa 0x277c1a0400590b6 0x142b040d18ebe 0x198c06580d103ca) (w 0x70a002c4b706fa 0xa4c0e68c9d0402 0x3bca068c35b04ce 0x1441ad83b7098a)) (q (w 0x66e133851d00ae 0x3bcc23780370215 0x34418387111e72 0x15c20584050336) (w 0xd6c32f871f012a 0xde133851d00a2 0x42e1498e0f05a1 0x307c21f800512f5))))))) (q (q (q (q (q (q (w 0x1fe45be80af0aca 0x22cc45b88291066 0x318c39988b1115e 0xed41dc803b1302) (w 0xc1c085837d076e 0x1c0c28e80371c9e 0x254154895f0526 0x18bc13383190e3e)) (q (w 0x70a002c05106b6 0x333419682d101d6 0xde149900f0202 0x20a442d861b015d) (w 0x42c3f980e88217 0x344388846f0862 0x197c31783190552 0xdc567801b0bfa))) (q (q (w 0x184402884c51daa 0xd6c00286fd0c26 0x167c2578ccd068a 0x34638f809504ce) (w 0x257c1be83b906b1 0x342085c07d04ce 0x420c085833d06da 0xa4c2628ed5006e)) (q (w 0x1bf4028835b04ce 0x1600286110c26 0xde1db83b503e9 0x149a068cc2b02e5) (w 0x1afc4c086271c22 0xa4c133895f006e 0x10c43714005800a 0xedc3608a028217)))) (q (q (q (w 0x3d3a0b9c60b000a 0x1cbc631819b9502 0x1c7c04a826700a2 0x12bc2588f0283eb) (w 0xb4431580d113ba 0x1afc4c081f506b6 0x254149826702e6 0x1afc4c0886f0e3e)) (q (w 0x40f2068c26712be 0x15c72080db043e 0xcf433c89dd0e06 0xa4c70c81cd2136) (w 0x138400d80d100a2 0x99c075835b000a 0x36e28e8d2e80af 0x15e149805705a1))) (q (q (w 0xec2658acf08e1 0x70c02b83b7179e 0x6c13380db01a2 0x18441ad800509c2) (w 0x3ae1da80ea82e7 0x132c2388405159d 0x1c0c1db8bcf0076 0x138400d817300ae)) (q (w 0x3ac0e180050526 0xd6c13380db01a2 0xdf41dc881c80af 0x5ce38f809504ce) (w 0x327418385590e25 0x3ac0e1805702e6 0x1438f809506b6 0x1613380db01a2))))) (q (q (q (q (w 0x260202bc2670531 0x4b442b40d1869e 0xa4c02b80d1043e 0x1438f809504ce) (w 0x318c09d873081a3 0x99c068831b1302 0x14260871f012a 0x1c7c04a8969129e)) (q (w 0x1ad407b400586ae 0x36e3498e1681a3 0x52c00a40eb92be 0x13a07bc0050d02) (w 0x3aa09dc0050cde 0x19bc09d892b01ee 0x27a2075c981000a 0x378442440f78526))) (q (q (w 0x324446481410bd2 0x14631892b12d2 0x420c553413b81d6 0x2274392834517e6) (w 0xa4c04c88ad14a6 0x297c1d18981000a 0x4ec0758c630602 0x25dc31a88e481d7)) (q (w 0x1264687413b8952 0x17a42f280ef190e 0x15842b2884f0a4e 0x142c70b88b50f7e) (w 0x257c18b80ef8b5a 0x25a45e6820b1302 0x3ac4bf8005012a 0x52e28d82bc81d7)))) (q (q (q (w 0x547a487f101d1 0x3aa41838375068a 0x25fc0918293037a 0x3a607580d1007e) (w 0x5ce0bb82151801 0x2fcc30982031425 0x43d40808006839b 0x734074837b150a)) (q (w 0x1414980ed0056 0x3441dc8123007e 0x27a410340d181d6 0x244c16882470386) (w 0xa4c6628a850202 0xfc015837b0772 0x34406180eb0246 0x15cc01d402b800a))) (q (q (w 0xeac26a812d06d6 0x344015821f179a 0xae07580050526 0x311c00283ab0635) (w 0x34607583b90056 0x1c94451883318d1 0x420c0e98a85068a 0x14815803f115a)) (q (w 0xac18282cb00fa 0x25fc07583b90526 0x39a068c95f01a2 0x6ec489802701fe) (w 0x6e481582cb01a2 0x3ac1dc802b060a 0x10c70c402b8526 0x311c74e82cb0376)))))) (q (q (q (q (q (w 0xc140158293055e 0x193c1a540438372 0x77c78b40d18caa 0xf244bc40e7858e) (w 0x3cf40e9893f12ee 0xa4c12d801d01ce 0x1c642a3800f1302 0x3cdc182802b01a2)) (q (w 0x42c2021c043000a 0xac00780430316 0xa4c0df81ba81a3 0xdf468c812e81cf) (w 0x183c3068fcf01ce 0x1c0c007898101a2 0x74c14980050a26 0x15f401583f112fe))) (q (q (w 0x1468a80050056 0x26041be826881a3 0x15f4097889d145a 0xfc44bf800f000a) (w 0x19ac4bc40e78056 0x3f3c3068e0e81d3 0x10c70c82d102f6 0x1c0c068830701ce)) (q (w 0xac14980050a26 0x1414980e706f2 0x329c46440438056 0xd04648837d068a) (w 0x7f449589691a96 0x161478b8fcf1f32 0x10c4568d2f0afa 0xac00785131302)))) (q (q (q (w 0x377c002c293000a 0x15ea015c091001e 0x144c17a84911dde 0x275c6ef402b8056) (w 0x3b340f988c88087 0x26a068c95f06fa 0x17f4068900f102e 0xe9c06189db171a)) (q (w 0x26e00288ff0056 0x1fdc4b485471ff1 0x19fc77784cb0d02 0x22b4308848f0666) (w 0x25fc17a802b12be 0x26c1d4898102da 0x346027897e8137 0x24aa073c24d1255))) (q (q (w 0x23fc807807d172e 0x39a075c97f0186 0x23fc07580ed80be 0x144ed83ab12fe) (w 0x3ba075c09b06fa 0x22c43ea822d0852 0x153c0e9873503c2 0x26044bf83170a8e)) (q (w 0x3b429740ef800a 0x100c24789fd01de 0x257c1be800511fe 0x3ac04d80c30056) (w 0xef47f940ed92fe 0x3b433f80430d02 0x26c1be800512fe 0x3ac45683330c22))))) (q (q (q (q (w 0x34941cb409b8756 0x11ec35540eb8406 0x26c07587b481db 0x14021402b8056) (w 0x3b204dc02b0256 0xa41a8809b02da 0x34b4309851306aa 0xac19a88ad066e)) (q (w 0x23fc1d482de8053 0x3f3c4af837d000a 0xa444c85fd115a 0x4ac021802b066a) (w 0x39a014c02b000a 0x7f478b402b902e 0x142c72f853c8087 0x151c04380b08137))) (q (q (w 0x276c20190248163 0x2d145c640e78dfe 0x149c4c040ed93b6 0x3fe6d9893e81df) (w 0x25a481388a7109e 0x28e4357812392f6 0x1f404e813101de 0x2764bf895f000a)) (q (w 0x1c4c32f830b0245 0x257c35f86af0e2e 0x309c0cd40ef92fe 0x3bc4c085d9026a) (w 0x3bdc08381d3013a 0x9c4408421179a 0x3b4308867f0086 0x4d4504409d8052)))) (q (q (q (w 0x3be2948107081e 0x3ba058c0b10a4d 0x10c45690570bb2 0x153c02a85470cfe) (w 0xa40768611013a 0x14a40da4055800a 0x15435f86c5089e 0x3b4456809d0a96)) (q (w 0x19ec71a40558052 0x23fa02ac02900aa 0x35f404a80051d16 0x1447f8d7d05aa) (w 0xfc4c085bd14aa 0x274a04ec3e512be 0xac4bf40438086 0x23fc02f8e950756))) (q (q (w 0xa40768055000a 0x26040c687308057 0x10c4269844f0d7e 0x14a42d18489081e) (w 0x10c4af81d3115a 0x39c01640ef8a96 0x151c07740e78846 0xac073852f0756)) (q (w 0xa407688ad00aa 0x19cc692833e8057 0x132015c0290056 0x25fc0e985a316aa) (w 0x2d5418e8932809b 0x13401f857d1302 0x484004405592fe 0x89c02a804d0afa))))))))) (q (q (q (q (q (q (q (q (w 0x38d425a89c1005a 0xce401480050d02 0x2601588ad0662 0x14bc02f809d1d29) (w 0x2433f84030a8e 0xac45683390c22 0x1341d585a2809b 0x2433f84890086)) (q (w 0xac45683390c22 0xa445683391c6a 0x27742d140098056 0x10c2cc842c8087) (w 0x10e1a2898118c6 0x164477b836501a1 0x19e44eb833b0086 0x347e780e10c16))) (q (q (w 0xac00489db171a 0x2fca004c0291a5a 0x24061851301d6 0x9144b440098052) (w 0x99c28e8d2c801b 0x341c4fc40298012 0x20cc057826b0a7a 0xbac45888290faa)) (q (w 0x260447f805d0e62 0xd72015cc630632 0x2ff477c40438dfe 0x1360da84b314ca) (w 0xb4c4588f3b0449 0x90c18684b70e76 0x1447f802b0daa 0x318c18c898100a2)))) (q (q (q (w 0x42c026402b84ce 0x1cec45887d50482 0x1a740028c630056 0x2a401480430d36) (w 0x276c1f9827f020e 0x2604128837d0ce2 0x277c339833f0c2a 0x99c4af89c10202)) (q (w 0x19cc1a040298012 0x277c4e080290202 0x362416e8d548053 0xe241c3852b0882) (w 0x67467c846900ce 0x25a44728fbd05aa 0x25ec47f82811256 0x185c18c871f0276))) (q (q (w 0x1cfa015c94f00a2 0x99c2d38c630c2a 0xd1401540438012 0xa460380050e5a) (w 0xae021800904ce 0x1e5407882d901ad 0x11c08c83ff0e92 0x1f2c3fc85650ac2)) (q (w 0x2cec45888af02d2 0xb5455081c10b3a 0x301c49540478502 0xc5c4c080470052) (w 0xc644af800511fe 0xa6021800904ce 0xac01486bf12ed 0xd5a014c0090152))))) (q (q (q (q (w 0x253a014c0290012 0xa404a802f0012 0xbc04a89688013 0x16b40234029929e) (w 0x257c28283170052 0x1447f898104ce 0xc3a014c92b129e 0x99c004802906d2)) (q (w 0xbc4bf8051012a 0x19340aa4029929e 0x315403d87150e2e 0xf7a015cd930622) (w 0x4c47a340438a0a 0x20cc42580fe808f 0x19442b404d9a8e 0x1c4402684311df2))) (q (q (w 0x17c02380c1017e 0x7c49f89690086 0x364c015897b19ca 0x257c002830f06da) (w 0x17d4004805104ce 0x2ec2d3809500ae 0xa44a7802f12fe 0x253c01780950152)) (q (w 0xa62d382b2803f 0x22d44278db312f5 0x23fc4c0832108da 0xfc44af8051000a) (w 0x18411783a08057 0x1e9c3d487450fce 0xfcc0b4810f0352 0xadc0b78e9b10ae)))) (q (q (q (w 0x116c3c787db13b6 0x21c147809b1072 0x72430b83171192 0x56c1f8895f0b22) (w 0x23fc140872f0c9e 0x2ec00f851b000a 0x1e044b480290056 0x164428d800505d6)) (q (w 0x41aa015c3f1003e 0x1f5474d804380d6 0x5439088a305d6 0x2400288ff12fe) (w 0x10c40218542808f 0x142c3bd85fd0c5a 0x20cc0e9864f0502 0x1c8402381931146))) (q (q (w 0x25fc004895f002a 0x23fc00f851b0056 0x10e004818f000a 0xd7a023c009031d) (w 0xc84457889f0056 0xfc4c08009008e 0xae52c80050086 0x257c00280b111fd)) (q (w 0x7a021c97f03a6 0x36c49540478afa 0xaac5b088c8809b 0x156458883312be) (w 0x205c026405796ea 0x7c4c0804712be 0x23fc02b803f012a 0x11c01f8981000a)))))) (q (q (q (q (q (w 0x1362fc8968808f 0xac566893f12f6 0x7c3c0897f008e 0x24fc1a9897a80af) (w 0x1e040148969159a 0xac00f805707e2 0x202c00f4029808e 0x912015c0290c8e)) (q (w 0x228c419855d000a 0xa4028897f0e42 0xae02389690056 0xa400f8091157d) (w 0x7a014c02b12be 0xa400a897f1e3e 0x1cb44bf401f8012 0xa43408009002a))) (q (q (w 0x1441ab401f803e 0xe2c34987328053 0x52015c00511fe 0x25e2015c02b0012) (w 0x22bc28582811ace 0xfc44af838b0e66 0x23fc004802b12fe 0x7c4bb402b800a)) (q (w 0xb5475d402b8056 0xdf47c78c77213e 0x253c017897f10e6 0x2400288ff12ee) (w 0x260401f800f003e 0x7dc46440478056 0x23940668105127e 0x427c28582d502ce)))) (q (q (q (w 0x21cc1be897b12f2 0x7c004800511fe 0xfc007895f0796 0x152c80488e480af) (w 0x216449f88c91baa 0x25ec7a487930362 0x3e3c4bc801512d2 0x2400f800511fe)) (q (w 0xfc1e5805712fe 0x15e023802b1302 0x24fc7a488311c29 0x3cc44bf801512d2) (w 0x257c004805700a2 0xac4c0803f001e 0xae00f8977008e 0x7c00483a910d9))) (q (q (w 0x15e015892a808f 0x7c0278817129d 0x9b202ec095005e 0xc644a882e31c42) (w 0x23fc140800904ce 0x254017801f000a 0x22c45ba405d80ba 0xa040048f8f0ef6)) (q (w 0xfc4c0800511fe 0x15f44af850b003e 0xc2c6b8405d80ba 0x13c017805d129e) (w 0x1c5a02ec01f012a 0xac49580658616 0x248c2858e7080cf 0x65c497892d1262))))) (q (q (q (q (w 0xc2c0928c0680d7 0x1441f8895f00d6 0x174015801f0012 0x1ae033854b0a9e) (w 0x11c4c081d50085 0x19c035892b0ee2 0x2a402e802b0012 0x7147d1402b80ba)) (q (w 0xe4c77082bb102e 0x20cc427850b186e 0x22c445a88290faa 0x318c1be897b0e76) (w 0x17d4395895f1302 0x7c004805107e2 0x17400288ff0502 0x262021c0570056))) (q (q (w 0x15c023898103a6 0x174021897f0012 0x24f421788c6808f 0x238c2ff8f31102e) (w 0x244b5896d129a 0x1447f8281003e 0x25fc017802b00ba 0x19e02b80470086)) (q (w 0x359c45889210b29 0xae429a89430faa 0x240438c17095a 0x74c0158281003e) (w 0x67416b806700ba 0x205c798800511fe 0x67a035c057008e 0x23042ff863b0192)))) (q (q (q (w 0x3cc440b806b119a 0x23fc140801f0012 0x15c023802b000a 0x3d0457c406b80ce) (w 0x206c37a87d31272 0xc644af89531f46 0x240ce806b04ce 0xbc02b8281003e)) (q (w 0xb5c023804312fe 0x31c2035c00511fe 0x5bc08d80f108fe 0x15942b080a7186e) (w 0x20e43fc878f0fb6 0x257c2ca828f1062 0x6544da407b810e 0xa0474d808302de))) (q (q (w 0x18421b87d505ae 0x20cc0538c5b0866 0x3c4c08ccf0f16 0x232c008808700f6) (w 0x254479888171282 0xc5c16b806b1306 0x7c002800911fe 0x25fc0e9802f0056)) (q (w 0x15c023805d0086 0x41744c0406b80ce 0x22e40cf817d001e 0x237c798881711ba) (w 0x7c004806b11ce 0xac00288ff0502 0x10c4bf81d3005e 0x19c02b804700ba))))))) (q (q (q (q (q (q (w 0x252004c1db000b 0x14847401f809e 0x1ebc703402b807e 0x52c192857d12be) (w 0x2540028915003e 0x7e015803f1302 0x25400f88f3009d 0x7c0318094803f)) (q (w 0x7c00286fa803f 0x24fc2d481588057 0x25fa021c00f12be 0x1441a38141169e) (w 0x1448a89451182 0x11244bf40478b52 0x11c21d897b00a2 0x3c4af85a90086))) (q (q (w 0x7c4b4404392ee 0x13e0028fae808f 0x24fc02bc64111c9 0x24ac648804280bb) (w 0x4344514063808e 0x18c35780150e4e 0x147db87130caa 0x1444bf80291e62)) (q (w 0x11c021892a80c7 0xa479880630a9e 0x24543d8892a8087 0x26044bf81d3000a) (w 0x1ebc5ec4063803e 0x7c002891503a6 0x144021806280cf 0x144033897e8087)))) (q (q (q (w 0x19e021814b1302 0x19141c288af1505 0x24540238067124a 0x1444bf802f000a) (w 0x245400f80451302 0x10e02186b5000a 0x1448a801f0089 0x32d467387f480cf)) (q (w 0x24541a380850282 0x23244bd8047000a 0x324449588e50086 0x1ac0a5897680d7) (w 0x2304124892280f7 0x260402385ad05f2 0x18c6b68005122a 0x18e03d806b1e6e))) (q (q (w 0x20e007801f18ed 0x142c27180f30305 0x3c4af8083127e 0x1ac79b804700c6) (w 0x18e035810500f6 0x25ea035c385194d 0x158a031c04300c6 0x175a03dc3050c9e)) (q (w 0x1db2041c2830f96 0x31744668687030e 0x26041c0831f0d7e 0x168466e85651642) (w 0x1fcc41f884b043a 0x390c45c825f0106 0xf1c02183471b3a 0x11c0428005122a))))) (q (q (q (q (w 0x158456e892e8107 0x6143f186bf0aca 0x14c44128981069a 0x118c001813d1056) (w 0x21404188bf11b6 0x10c53b855d0632 0x245414183c7008e 0x23dc0318be1000a)) (q (w 0x214c13c8a148007 0x50403585e91302 0x249463c88c3068e 0x1448a800312aa) (w 0x23dc2ae8043008e 0x2492001c063003e 0xfc44bf406b83ae 0x3c4c0806b005e))) (q (q (w 0x245447b800312be 0xe0318047000a 0x29dc1a480571255 0x2454033800f12be) (w 0x1bac0218047000a 0xc031801f0ab2 0x1a7c02e892a80af 0x25ec023800f12be)) (q (w 0x3fec3c4405d8086 0x11341be83e117d2 0xb3c218862909a6 0x1bac03980b300f6) (w 0x2604033864f036e 0x1402b830700ba 0x18c4a780030086 0x11c6ce88c88007)))) (q (q (q (w 0x18c00180230632 0x18c0238085129e 0x1f1449f40579256 0x10c02b897b10fa) (w 0xc011895f008e 0x253c001897700c6 0x28446f400380c6 0xdfc021802f12aa)) (q (w 0xc47f8005122a 0x25ec791897680af 0x23fc00289150086 0x3edc78e405d8006) (w 0xc47f8005122a 0xbc02b892480c7 0x17602e892a80af 0x7c01586bf0871))) (q (q (w 0x25fc033800f0086 0x24aa015c05d00ae 0x2466383451e3a 0x2454021897b0056) (w 0xc47f8617000a 0x25fc031892a8013 0x25dc021897b0012 0x1e040428d488013)) (q (w 0xac02387f5109e 0x26004804312f6 0xd1c004885111c9 0x2454001897b11fe) (w 0x19c4958043000a 0x24fc24d80328013 0xc8c11a816517fa 0x22c41987df0eb6)))))) (q (q (q (q (q (w 0x22c445788b7011a 0x2abc2758b3b1192 0x7c4bd8f810206 0xdfc00481c91766) (w 0xb540028915068e 0xc47f80470086 0x245fe8d48803f 0x10c4bd80851096)) (q (w 0x1fcc62288c9008e 0x245400188ff06fe 0x18b2015c005008e 0x193c3bd85fd16fe) (w 0x21441980091766 0x3c4af850b008e 0x31840c9801f1302 0xdfc16a802b0faa))) (q (q (w 0x1448a800311fe 0xce274893e8013 0x10e02380850ea1 0x10c3bd861912ed) (w 0x3c4af850b1766 0x1f54630801f1302 0x23fc1bf82d50056 0x2400289150006)) (q (w 0x21cc4c040039256 0xc18580328013 0x21c23c84ea803f 0x1448a89811192) (w 0x3c05a8b5e8057 0x1448a897f0056 0x7bc464402b91fe 0x23fc00289150512)))) (q (q (q (w 0xe54004403392be 0x1e04169803306fa 0xac1f8816d0e2e 0x245400f893f0a96) (w 0x23fc2f08003000a 0x2440b80028013 0xc2a58a228013 0x423a004c009127e)) (q (w 0x152c38b80050616 0x7e20f80031e62 0xe5416986451cb5 0x23fc38b88c11766) (w 0x19bc40b85471302 0x7c49e803f012a 0xc00289150012 0x7e04a80448013))) (q (q (w 0x257c4788435129d 0x23fc4c080030046 0x387c52c80448057 0xac0018005122a) (w 0x1c7c00f402b8012 0x2f84002891506ae 0x2ca200fc0090056 0xbc0e988c3194a)) (q (w 0x11da015c005122a 0xecc1668097167a 0xfc00185a709a2 0x1a444a7403380a2) (w 0x28e418580328087 0x10c4bf85a70e2a 0xfc397832f0056 0xc00289150512))))) (q (q (q (q (w 0x28e4019402b88d6 0x245414480030b4e 0x1cbc1978043000a 0x1964001835711e2) (w 0x26004801f0056 0xc0438a864d034d 0x7c00488ff0006 0x32bc2544009927e)) (q (w 0x26042d6802f0012 0x197c12a401f92be 0x25428f800908a6 0xc017897f00a2) (w 0x3e3c5d982e88057 0x14142298005090e 0xbc4bf80950a3e 0x7c004895f0006))) (q (q (w 0x141422982e88067 0x257c01780950a3e 0x114c48d40438012 0x2401780950a3e) (w 0x50c30189ca808f 0x179c20a897701a6 0x14846868deb09ba 0x20cc51987f91096)) (q (w 0xf2c00289151062 0x11c00485050006 0x1448a82830086 0x114c2ac809f12be) (w 0xbc03280950012 0x28e42d3851f0006 0x7c001802b0066 0x1444bd800909c6)))) (q (q (q (w 0x2544b4802f12fe 0x20c4573401f805e 0x142c4bf81d30c8a 0x24544a6896b02da) (w 0x257c0048003000a 0x3a244af402b803e 0x245404a86451062 0x2401f8981000a)) (q (w 0x205c33781fa8067 0x142c2de803312a2 0x1448a86451062 0x257c00484530006) (w 0xfc4c08095003e 0x238a015c02b0067 0xf2c0d186330802 0x25ac00484530006))) (q (q (w 0x25b4285843b1d8a 0x24002896b1d96 0xae019895f0056 0x261432288491b65) (w 0xac0048005122a 0x329470a403392be 0xcc0048005122a 0x3c4c015895f0067)) (q (w 0x1784002891512fe 0x35d2021c72f0056 0xac0b6895f0b5a 0x2894317800908a6) (w 0x1cc2021c0030086 0x16b4001881700aa 0x10c47f895f0056 0x142c65281fa8087)))))))) (q (q (q (q (q (w 0x242298005122a 0x17840e98003102e 0x11e4af802b12fe 0xc5128e530091) (w 0x260440b80470066 0x25fc2f080030086 0x232a019c95f0056 0x1448a84771136)) (q (w 0xac40b85e112be 0x5b424388ff1f1e 0x10c4c080030066 0xac31985f68057) (w 0x121c7c78bb312f6 0x2604019805102da 0x2400180050086 0x7e00f894f12be))) (q (q (w 0x25fc4c0800502a5 0x74c00f800f07e2 0x7c2be80228057 0x212c6d9401f8056) (w 0x25a44af82451066 0x2541f888171446 0x8e004800312fe 0x1a0c847803f0099)) (q (w 0x114c56680050046 0x288c00640238012 0x20c4007803f102e 0x5b44bf8645211e) (w 0x1448a802312f2 0xd4c00440238006 0xfc406f868118ee 0x189c11c402b8006)))) (q (q (q (w 0x25a2019ca25012e 0x242298acd0056 0x2d32015c0230a8e 0x25fc0e9896909c6) (w 0x245401185470056 0xa011c009000a 0x136c1f7402b8066 0x8e011897a8067)) (q (w 0x245432288310019 0x289407c88f3000a 0x25fc00f80030c8e 0x1c6c2ae802300a2) (w 0x1448a802311e6 0x7c0018a59003e 0xaa011c029001b 0xa6001801f0602))) (q (q (w 0xc019814910ad 0x114c38b85591dde 0x2964365800d0012 0xc00f80970046) (w 0xae35f801e8013 0xc3c4a783450915 0x169c004830d0056 0x3c011800d012e)) (q (w 0xa447f801f0006 0x13a004c00d06ae 0xc00f800914b2 0x7c52c900c8013) (w 0xbc01f80230006 0x140048095001a 0xcec13883428007 0x9c48940059ef2))))) (q (q (q (w 0x25f2004c1bb040e 0x29ac385800d8006 0x25fc00a87211146 0xa4c1dc82cb05a6) (w 0x6ec0048110803f 0x3c0b982c88013 0x30d2011c3b90526 0x34013c97f002a)) (q (w 0xee474e82d3068a 0xa40118a848053 0x223443380e88047 0x3eec0068f8f1ec6) (w 0x4a46e986c90d76 0x5fc01181e502e2 0x5cc75482d3000a 0x3c1dc801f0012))) (q (q (w 0xb4c01340058526 0x3aa4002833d068a 0xee400f800902e6 0xc4be8293001e) (w 0x3c2c1258218800b 0xe41dc8293001e 0x31a002c005006a 0xc4cd40098032)) (w 0x7e001865c801f 0x11c0031329 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2804229396313126699027),(1,249),(2,1148556459149582519),(3,981874339568910491),(4,574471886302535611694217240729),(6,120),(7,16108011625),(10,15704498285),(15,131957033582760),(16,4021836106215918444572),(17,16912449656),(18,224855228514332),(27,1058472918844399799),(30,13020446739),(32,115759111844619221840937019),(34,139653010489403),(37,1067459227310989472),(41,77078356133926475786576055),(44,100064081944670),(45,4464580494081135149106),(52,1860038329258123290),(58,70125556755953532657803417),(59,9408708769088319774873),(60,8892344059559652171929),(73,65289410719602951413031065),(75,140203236507841),(81,12988048112296506105877),(85,84627500849882925092773908),(86,7121289989798891954336),(91,136355549347945),(92,140203236532414),(94,9408979014755729023163),(97,14295916706),(98,69823067010602397412548761),(106,140203907621051),(108,123709555335328),(110,1040442027123564713),(111,139104060350657),(113,596757225156414555084433989785),(120,1270046982769172501),(122,77078356133921525299896503),(123,1058472920119468215),(125,207266465456159),(126,10330856755609085313032),(137,27717001307),(138,11806208974138999439391),(139,12765628835850292445261),(142,1720563082667376671),(151,25503285373),(153,122608902725799),(155,128651250049080),(162,53174961403066621398457646538876485656),(167,1008876143640379483),(171,1117009262800322582),(175,1387141674337361955),(176,6247170344760028152557698151514130),(181,4464580473188065361940),(182,139103993241793),(186,1148541612991111345),(188,77077544220451263722340502),(192,544997684231782473),(200,58639654561374146215035033),(208,7261360160768113455343310830166034),(213,8892393620597372362925),(214,4706088541220902511881684694409369),(217,70126220951334575603638441),(221,70729171052474814881349786),(226,871613163358716644141648535637),(227,69822882502625414641688712),(229,70124818809616195329998984),(231,93695551342177711003418671),(232,563016479579676728),(236,123160269275287),(238,4178654278824748253938819565600904),(239,8560118007651766681736),(241,2576175541246725730971959706239004),(243,933443363796670676404697423928),(244,1896069324897665081),(245,14020912673430610313261),(246,1878059873988960291),(248,209463542505522),(252,126034317165496074863132702),(255,1878069771607171157),(258,103915862737067),(260,132506722082992),(262,563016480854605880),(264,11806208975238511042597),(265,1657386792259289133),(269,29017208394613598349262876),(272,9408979017505246290107),(273,933437922818690540249880649778),(276,544992735221260317),(277,12986944728737795022877),(280,16913006713),(283,210015244132399),(284,77077286146186463891873958),(287,7121289991998519263407),(299,13577312602188096593961),(300,136355549610089),(302,13577312603838974795821),(304,115463631965586241928658984),(305,569514684872257055256409866393),(306,188022796754963),(311,557138307531898618720497770649),(315,140203907621047),(317,1080969476504428716),(318,31132533399492327435911186),(325,563016481458946093),(326,139103993340091),(328,3813849392709847104247579809864180945163370524),(330,23576414949485369715122206),(331,824257148703932567),(333,9408979020803781173435),(334,132506252140670),(337,186922681475123),(344,14227824723),(346,218257487716386),(351,846844682422695422423053295638),(352,139104395894971),(353,8892393616748611903657),(354,111225640025577860218232911),(370,38387859366772102945759273),(371,9408708772937214582953),(375,25637666907),(376,544992735624077337),(379,66527030845495),(393,108202698242190839950794793),(405,17114497107),(407,14228111443),(435,27718041697),(439,9335137992515241050272),(440,139101912703165),(443,1540314641954725943),(454,210015244263471),(466,1053939631262097570),(469,139103993241787),(472,1585320401255800863),(477,27985420317),(479,1585329197751689295),(480,8892235973167320187033),(481,30830486434561701509111874),(482,1148550411903049921),(487,186922681475101),(491,2089050),(493,1032282),(497,16980287584),(499,869297544769233062),(508,83419239239165634297397269),(515,38387342844427242343907401),(520,572023680713678942),(523,6896229738623997239905925789351954),(526,1396221450084860056),(531,105565599031351),(533,8892199941622730186912),(542,126045163873535462872596498),(546,7261949425668344683305132152602679),(549,1540331138320056390),(554,12544168821176234745927),(555,2804229396314603143186),(556,13577348635934797340745),(557,14094319715),(558,77077876491556762148151479),(560,1693485412561920056),(562,1540287703114391574),(577,229255355588658),(582,126457259958377),(587,68010047306142167665787016),(595,131956429430987),(611,3136288802389140717589),(614,8389599297),(615,65289410674559257953902740),(622,1558297154224300058),(644,436899197338705945),(648,1878057675569782834),(659,8523571222),(662,8892344063958369771673),(691,1387144423384752147),(695,106398016348958336475611213),(713,1085497818096607445),(715,139104395993275),(735,1540281106044477471),(739,1148541063235297438),(741,66527366463561),(746,8301940162808614428822),(753,38387232159456451680182345),(759,140203504967873),(772,14905446649199556313122),(796,206724293787769),(799,13577348635932918030377),(801,109962438058089),(802,27985420347),(830,109959283810407),(852,139104396091617),(857,7010586999661312336025),(870,1720498216380653640),(877,140203236253879),(916,4612172461069321281586),(924,210015244263455),(928,3800475159739217780754),(929,213859441066002),(930,216058464321554),(931,216059135492124),(932,218257487577106),(934,222655534088210),(935,220457182003228),(938,544997683829129289),(939,841897152841763201380898062356),(940,22885146684),(941,3547457),(944,3252489),(945,213310356422684),(946,2878034374362090684444),(947,217708402933788),(948,220457316237342),(949,222656205258780),(951,213860246470686),(953,217708537167902),(954,1139516821147680951),(957,231453774987314),(962,23576045938027306682605586),(963,3350807),(966,3514649),(977,3219749),(988,186922681393172),(996,3416373),(999,3547445),(1007,3416379),(1009,3383643),(1014,1139516821147672730),(1020,3416411),(1022,208915598811213),(1031,3481929),(1037,229254751731762),(1041,25301082203),(1049,3449175),(1053,27505866598602031528951835),(1054,13020618931),(1056,8892371076209278599337),(1058,1148547112696815799),(1063,3514721),(1067,15034212510),(1070,3481959),(1074,1080992568866242783),(1075,3416427),(1080,70125556787483129102762137),(1084,126043725032012859100938275),(1089,119997325042002836714872873),(1091,1148541612991111342),(1103,3416445),(1104,140203504967863),(1117,15101239386),(1118,9335137992515777994921),(1122,8523301090044801261718),(1128,140203236532417),(1132,8301904132363267735705),(1142,93695551495308344738373654),(1148,8892344059559786389657),(1152,68727597760541),(1156,115463041669793476415594524),(1157,70126220951325229083672742),(1164,123153826127928),(1195,69827109281848),(1234,1693419987928932408),(1238,4464580494080531169330),(1241,215509513912350),(1246,208915598770241),(1251,3383607),(1253,158883859677202),(1259,17114685598),(1262,139101912670395),(1263,1139541013624758459),(1266,14698569890),(1277,1765463286167887918),(1291,1765463285496799278),(1292,188023401308239),(1300,3088753),(1301,544992736429490246),(1302,3383679),(1304,25301082174),(1305,3416405),(1311,25703686200),(1313,140203907465374),(1314,27918278712),(1315,544982289659396116),(1326,186922681532441),(1333,3449209),(1336,4686017992406457630776),(1338,210015244525647),(1340,1720444882751447102),(1345,210015244525630),(1350,190222021910554),(1351,12987016787982039982112),(1356,3383639),(1365,210015244263479),(1366,4464580486933705687060),(1369,193520556793888),(1374,9335137974922719461552),(1375,16175128734),(1378,140202632290487),(1379,562982942528651284),(1385,77077581330120440196440217),(1386,70126220802705891154796680),(1389,139104395894977),(1392,16175161470),(1394,544992735221399577),(1395,1540287703718445129),(1397,25233924121),(1398,1387175210046152740),(1399,196819561537603),(1401,1387175208435343380),(1405,11806208971939237896224),(1424,193520556793936),(1430,544992735221301270),(1434,206716306726937),(1439,1585329197751713865),(1448,563016481123401784),(1455,25502392379),(1463,918840439406518426),(1468,210015244263483),(1470,3481969),(1473,25301082206),(1474,27717795967),(1486,124258908332215),(1487,13577312604388730609711),(1493,9408681751339450286230),(1496,869295345343127705),(1497,12483739699),(1509,16980385964),(1510,16980287660),(1512,210015244181535),(1515,1040435979809480854),(1518,8523251547150365376681),(1519,167680758104094),(1526,123156108107928),(1527,8744801627218759721096),(1529,1058450378654703779),(1530,572023680109650011),(1531,1612345848115945507),(1536,855787295844130979),(1543,1067459227311112376),(1545,61146779975912190292852171955702579228),(1548,8228117156068496638111),(1550,188022797328454),(1551,188025011920966),(1552,25502392349),(1554,9335110951675620638893),(1555,16175161502),(1558,69827109331000),(1564,1085497268139319472),(1586,105565599555647),(1588,188022797328406),(1590,11275280441),(1597,3763473600595984924690),(1603,1270046982970499095),(1607,229254751731771),(1615,11437553315291949621270),(1616,11806425149670295035945),(1628,229254751731747),(1630,1585320401457225801),(1633,1878059874593038386),(1634,1148521271623344298),(1636,227055728476219),(1637,1387175209643384873),(1643,11363577191111296696349),(1646,11806353092076055756831),(1652,572010485298929714),(1653,113262651236535),(1657,66526158192659),(1667,69825901248591),(1670,22817710099),(1672,188022796804115),(1675,4132561623149539852316),(1681,1765480878152605755),(1682,1941693),(1688,13577312603838974894153),(1694,68727597391928),(1698,12027736557651680100423),(1702,188022797148227),(1710,208915598811181),(1712,1062978718233223331),(1714,139103993340097),(1715,1878059875398467634),(1718,16980287578),(1730,186923084324889),(1732,3800349060048760324114),(1750,210015244181551),(1752,869295345141883030),(1753,1585329197751689289),(1756,186922681638989),(1757,126941897095523625045860396),(1758,9334921800491271078058),(1760,140202833617055),(1772,170428664832031),(1781,186922681647133),(1782,96725429056287803458338861),(1787,8892344075503443386521),(1788,68009198652322638539915417),(1790,131953878958207),(1794,188022998654998),(1795,210015244476478),(1801,188022998655046),(1803,25636626523),(1804,10403119255),(1811,1040437629345521833),(1813,72846304040963891955007624),(1817,544992736093814834),(1827,8892393620597372362921),(1829,36573843407512661087682610),(1835,70126184012814281074090120),(1846,8375691108658105884822),(1849,206716307120201),(1852,27717001295),(1853,8523265061247782371497),(1856,1396182409099534358),(1858,1531270608053706825),(1860,1540300898462031945),(1878,11437553315291949621286),(1880,1558297154224300106),(1922,69827109388385),(1930,36574175471427834085908539),(1933,126455112474729),(1936,112163139592379),(1939,140203907621057),(1955,17114652830),(1960,27986460864),(1965,9408663729243554046105),(1984,15033426015),(1991,15705358435),(1993,1144052858850607199),(1998,1612417324895764584),(2000,3800349064997367988247),(2007,139653010636968),(2013,138554573144173),(2018,12885925949),(2029,12214804537),(2037,25503432812),(2057,102262970982504),(2097,13577668421745246044264),(2099,4464580486933705687065),(2110,1008908579635978298),(2115,13577366650333239771184),(2125,1058450378587398298),(2127,1490995),(2128,229260389007442),(2129,6715159835566370603064),(2134,140203907596471),(2138,1540287703718469705),(2170,131957100691615),(2172,12885893177),(2180,1787985683558973458)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2304538 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xc52013c003120d 0xc0ab40298006 0xbe00182588057 0x24d2001c003016d) (w 0x2f72011c02305da 0x3740e381df04f6 0x2e0c7394033836e 0x643288032806b)) (q (w 0xe67ed800c8067 0x303a01fc545092d 0x19440d940439a4a 0x12606a80f4808f) (w 0xa6a026cceb0189 0x18d4189404f81aa 0x15632880e280a3 0x2aa02bc83d0321))) (q (q (w 0x141408b405d85f6 0x19641e884080c7 0x772033c2ff04c5 0x142c203406b85fa) (w 0xae007802a80e7 0x257a03dc54d04dd 0x15fc4af408393ca 0x21e2c0895e810b)) (q (w 0x257a046c58b12bd 0x16344af409181ca 0x2662c2895e812b 0x122003c55d000d) (w 0x18f411440498772 0x2762d481c48137 0x27e36e84a10dc1 0x28630781bd1215)))) (q (q (q (w 0xbcc48a864511a5 0x384c21b8c128153 0x222c54c889316fa 0x138c11583d7197a) (w 0x22544278a8f0272 0x1592055c63d0e1e 0x201c3c3808f1a22 0x23e25d850b0886)) (q (w 0x2be396808d06e1 0xe92058c08d0059 0xf9c11f83e91802 0x2092059c3a30676) (w 0x14013406980d2 0x2c2013c281122a 0x134c72b40b1812a 0x16f485a40b588ea))) (q (q (w 0x33c0348520816f 0x2ee5c2888a80d3 0x93c0d686b700a9 0x1561e0865704ea) (w 0x84c11b8bdf04c1 0x2fe2dc85b70dc2 0x30613a8c391485 0x3167398a2908b1)) (q (w 0x31e00c865717dd 0x28b473c8bd11365 0x186c0d2827c8193 0x2fdc8848bf70c3a) (w 0x222c51682ee819b 0x28fc6328e06819f 0xc18180a081a3 0xc0c01940a18c5e))))) (q (q (q (q (w 0x33e067870a8067 0x35b2068d0f901a1 0x43e4385888b0226 0x309a069c981001a) (w 0x16a41f140918122 0x2aca06dc0d307ae 0x2ac4bd40e1827e 0xb0406d8969127e)) (q (w 0x24ac2c890f901a6 0x31ec2b440ab801a 0x18340dd803d0196 0xa4c5ce83b917ae) (w 0x35a01ec61707ae 0x31ec3a485690f2a 0x376404581ed1986 0x142c3fc88ff213e))) (q (q (w 0xf422d8cb88197 0x25e407080cb0526 0x185c36586bf1256 0x22343fc8453062e) (w 0x1f444a884f138e 0x14e405589691c0a 0x34c1eb850b01b6 0x43e4385888b1532)) (q (w 0x64c5d5403d8b22 0x206c30e827f213e 0xeac4bb800f1f1e 0x217444682c1007a) (w 0x381403e850b1126 0xf5c385888b1532 0x164406990f912d2 0x6f40bc403d801a)))) (q (q (q (w 0x25e407080ca81af 0x185c36580d71256 0x271c4468453062e 0x1f42d48895109e) (w 0x2a641eb8e131c0a 0x32e87c870b1116 0xd0c1b690f5000d 0xee416881771802)) (q (w 0x427c6b3400787ae 0x1c06bc97712f2 0x223405587010196 0x30c4b48e0500fa) (w 0x34c1eb82c10a02 0x43e4385888b1532 0x1e006803d0b22 0x6bc014801f10e1))) (q (q (w 0x358416882cb094e 0x277c0948451084a 0x426c4eb86c513ba 0x2c16083b9198a) (w 0x73c7d0400b8406 0x23fc84f8e051c26 0x2c495896912ee 0x222c4e38a990d7e)) (q (w 0xf5c2c890f90e16 0x30c0ae870101a6 0x3400380ab007a 0x1c40a085e8800f) (w 0x58c13287430efa 0xd1c6648483054e 0x384285828315da 0x25a448a89790b52)))))) (q (q (q (q (q (w 0x213c4458a991256 0x1c2c44687c9112a 0x43e406983d70a3e 0x1822005c0070b22) (w 0x384c13283fd0e9a 0x2a6457682a702c6 0x223444587c91036 0xd1c385850b0b52)) (q (w 0x24ac4b489150506 0xf5c30b800b0cc6 0x164487c800701a6 0xa62858f14803f) (w 0x1d046c483811941 0x25a42d48e1304ca 0xf657683d702c6 0xc9c3b4877f07f1))) (q (q (w 0x83c1c08141058a 0xf41088afb042e 0x1d6c5768cdd0052 0x1f243ef8b7d1532) (w 0x2234449888b112e 0x3c4bd870902d6 0xa0c1a3800b0d5e 0x24ac4b4891512ee)) (q (w 0x164428f90f9003e 0x3400380d307ae 0x2e14282b4800f 0x7e030807f0149) (w 0x23fa014c7d30839 0xf649589811556 0xe3404d825d0ec9 0x253c69887391cf2)))) (q (q (q (w 0x24ac4bc893f12f6 0x222c516889316fa 0x3401787071302 0x37b41484061800e) (w 0xa042df81ed1986 0x2a644e3888d0f92 0x1c2c44b875b1116 0x1fe003894e80e3)) (q (w 0x39ca04dc21b0dc1 0x2964bd893f1462 0x23fc1498c251795 0xe2c1c2837d122a) (w 0x26044958061014a 0x1b407e4061801a 0xcc46488c5002e 0x418a00bc4530392))) (q (q (w 0xdf43b080170006 0xf4399838d0ee6 0x28b473c878d0e72 0x224c445889516fa) (w 0x25ec4a790f90e16 0x5e00689811256 0x43e40fc83cd02bd 0x1ce43998a2b0c3a)) (q (w 0x1b744958977173e 0x1f245be885d145a 0x1c1c44688931116 0x26040078f8f12f6) (w 0x62200bc017001a 0xab414284e50c7e 0x335c03787a3103e 0x1d944d9876f079e))))) (q (q (q (q (w 0x1a1439c8e79071a 0x1f2451989790d0e 0x28b44498b7d111a 0x25ec006870b1116) (w 0x43e44a7892b08a6 0x17840308017001a 0x23fa00bc981000e 0xce17088c90066)) (q (w 0xa5200bc28d002d 0x140c399811d05ee 0x26e04f809a807b 0x1c2c00780330005) (w 0x22c45358707166a 0x1844958c650e66 0x5e4c0800d002e 0x16ec20b82330dbd))) (q (q (w 0x11f40318db90cda 0x1c46f6808b0d0a 0x219c3fc8a331d02 0x1d6c4e3889316fa) (w 0x222c54c85bf112e 0x1f241408cd703da 0xafa019c70b111a 0x144430187490116)) (q (w 0x2de2030c28105ee 0x36e410d40418082 0xe14020891480e3 0x24ac2cb86d9122a) (w 0x1042cb80d08083 0x14146f54017802e 0x3400b89808083 0x260487c8918802f)))) (q (q (q (w 0x1dba00bc00d002e 0x3c426e40898112 0x141451987f90a46 0x12040058794813f) (w 0x1fe42828561013e 0x7f404a802c813f 0x23414989dd0682 0x16b45c1408d8122)) (q (w 0x29636d80b8812b 0x28c6a68455011d 0x16a47098e051642 0xec4047c5210a46) (w 0x23fc019897a8147 0xf5c28290f912f2 0x2e41be86b51256 0xce00b807f0d7e))) (q (q (w 0x3e3c87c800f2145 0x154c27c80b48157 0x18bc78d848d0032 0x206c44680290e1a) (w 0xcbc05580d51766 0x5c87c872f000e 0x4282014c0331f1e 0x286411140ab8a0a)) (q (w 0x2a6447f8977084e 0x2e6007870d1116 0x2e2061c2b11035 0xa4357828d1766) (w 0xcc00b90f907ae 0x1c061888c8053 0xa0c0528f8f07ae 0xa44508049122a))))))) (q (q (q (q (q (q (w 0x294007870d002e 0x5c87c802904ee 0x28c47e4029801a 0x2a64427828111ea) (w 0x225451987f91036 0xce385888d1116 0x213c024c09d12d1 0x222c44a8a331532)) (q (w 0xcc87c870b111a 0x1cbc003832f129e 0xa487c801707ae 0x35c44640338c2e) (w 0xcc19790f90e16 0xce00b80070e5e 0x36cc6a6856f0785 0xefc29085a91c26))) (q (q (w 0x2a64357897b013b 0x185c44a884f1116 0x223451983d712d2 0xac487c894f0e16) (w 0x144421e40a587ae 0x73c67987730173 0x25ec4bb83b1077e 0x24ac4b4909f11fe)) (q (w 0x213c052894f0a0a 0x22344458895138e 0x1abc87c83d70e16 0xa400b80070066) (w 0x2a6442780a28067 0x222c44a8a330ff2 0x24ac4b4870b111a 0x1c30b832b00fe)))) (q (q (q (w 0xa487c801707ae 0x1e12003c033055e 0x2b9c6a6856f0342 0x141429085a91c0a) (w 0xabc4bd800f077e 0x222c54c889310ba 0x225442783b112ee 0x28cc4b48d8519e6)) (q (w 0x28e1eb870b111a 0x169c664809f1acd 0x1abc85689791f1e 0x25a44bb83b10146) (w 0x2254427888b0066 0x1c2c446807f0a0a 0xf5c01490f9000e 0x1e006892b002e))) (q (q (w 0x272a00bc50b1c65 0x17405381470102 0x359400340118022 0x21c01c89568053) (w 0x255c04340339302 0x29ac2ea863880bb 0x149c46488b100fa 0x21c6fe82f31c2e)) (q (w 0xcc02e82d30eea 0xca2019c981000e 0x20ec23f86671a46 0x18c3038eb10e8e) (w 0x323c24180411996 0x28cc3e487df0ff2 0x16202ec2830b7a 0x2baa02cc0331f02))))) (q (q (q (q (w 0x1fe01988c90176 0x21e4bb8f810821 0x1d5204fc03312d1 0x37436684e3017e) (w 0x7241e5837d1cf6 0x222c516889316fa 0x222c5168a830e0e 0xc38340a38e0e)) (q (w 0x22c44bb8a6b1c4e 0x2967c087310822 0x37400c80a10395 0x6dc051862f005e) (w 0x2454022808705fe 0x1c03f809f014a 0x36f2019c0590066 0x25ea022c0070746))) (q (q (w 0x115a019c9810066 0xddc1eb40018002 0x1c2c44588ff1532 0xcc00388d112d2) (w 0x31449f40598072 0x1fe00380df0d02 0x1fc328854d0011 0x25c4b480590612)) (q (w 0x26019800711a2 0x3c01c805b07ad 0x16605e8bb31f1e 0xcc003816d0012) (w 0x213c04e894e8013 0x222c44a8a331532 0xcbc4b4870b111a 0xf5c397861711a2)))) (q (q (q (w 0x2401c8033000e 0x253c024881a80b7 0x1cbc19782211766 0x126519800707ae) (w 0x3e3c1eb80ab129d 0x2a6444a884f0092 0x3c384888d1116 0x1a024c0330072)) (q (w 0xcbc850407f8bde 0xe4397870d111a 0x12403f8f8f001e 0x2402d80878066) (w 0x6dc11c400992f6 0x16e00382fd158a 0x81433f84ab06e1 0x10c1658e6d07d6))) (q (q (w 0x1b1c4eb81d9024e 0xbf41d78ac509aa 0x2b1402d8865000e 0x236414b4043800e) (w 0x5d46e082e71b62 0x241d78043110e 0x3512004c0070066 0x22c3a28803018a)) (q (w 0x79c60e8e051036 0x23fc4bc8cc303da 0x22344458a9918da 0x25ec4b4850b213e) (w 0x10e63684610006 0x253c4bd850b0139 0x10c340896901be 0x28cc54c884f0d7e)))))) (q (q (q (q (q (w 0x1184446888b112a 0xf5c30b80970b4e 0xcc0048c6d000e 0x1c0b680488087) (w 0x2ecc00b405b8086 0x1c1eb8049017a 0x3e3c01980090006 0x16200bc04300b6)) (q (w 0xcc00b88d100fe 0x5c4688087000e 0x2f3200bc0070066 0xec09380df0096) (w 0x2b141d784d50d96 0x253c0198007002e 0xf5c4b4850b011e 0xec0878617055e))) (q (q (w 0x5c56284d50d96 0x2a6444687f91466 0x118444a884f1116 0x24636800711a2) (w 0x2b9446440438066 0xcbc024c067129e 0xc397816d0d8e 0xcc00b8ac509aa)) (q (w 0x12e0048043000e 0xcc021845d002d 0x118202cc04b000e 0x164402c405b911a) (w 0xcbc40d805a80b3 0x14c48a828300b2 0x5c021804b1f1e 0xcc397800918da)))) (q (q (q (w 0x2c200bc00d0013 0xce00380af0d42 0x10e0a683ad07dd 0x12e00383690165) (w 0x5a029c48d029d 0x24f202cc00715b6 0x16e317865717ea 0xfa41b884f500a5)) (q (w 0x16c61c8e4719d6 0x1ab400382fd04ea 0x3400b80290d2a 0x19c229805280cf) (w 0x3400b80290d5a 0x5c0038695015e 0x14e55e80068053 0x1c029820906e1))) (q (q (w 0x1c17e827500a7 0x1cc02d4067802e 0xcc4bc80670c5e 0x16e0068029002e) (w 0xbf413a864b00a5 0x16c4bb4053800e 0x24fa02dc01700a6 0x253c2468f8f0bc6)) (q (w 0x1c02d88bd0066 0x34014801700a6 0x5c029897700b2 0x14e01980168053) (w 0xa4006803912ae 0xebc60c85c68053 0xbf44c08007215a 0xa400b800704ea))))) (q (q (q (q (w 0x16e01483da80b3 0x1a033c0291301 0x1424464405580aa 0x1544b4894f11fe) (w 0x16402d800715b6 0x12344d64055802e 0x15435a80739f1e 0x34033804f1766)) (q (w 0x2b8428580070072 0x5c014805900b6 0x154014829c80ab 0xf144c04059802e) (w 0x1cc0064067800e 0x260402788d11766 0xe402d850b00ce 0x1c02a88bd0052))) (q (q (w 0x3eba014c059002e 0x5c3578029011a 0xa4636895680ab 0x1abc02a80599302) (w 0x3eba02ac00d002e 0x3c6c024405b8052 0x2b6c35a850b0d76 0x5c014805b0d7a)) (q (w 0x126029800d000e 0xfb40bb8273040d 0x38645f682d10856 0xa4c022804b05fe) (w 0x1241b483a30fda 0x116003801700aa 0x12678d8f8f1359 0x13c3578bb30d6a)))) (q (q (q (w 0xa4003850b00b2 0x11600480450072 0x11602280330011 0x12e2828a330a41) (w 0x22022c0450019 0x18140b0400995b6 0x1f8c66487cf00c6 0x14940348825105a)) (q (w 0x10c40408e2b0826 0x1744188c1f18d2 0x12417886430b7a 0x2454282806d0506) (w 0xa4636801b129e 0x25e446480450b2e 0xdba00dc02911ca 0x6c0a888ff05fe))) (q (q (w 0x6aa00dc045000e 0x13e43248bcb0d52 0x2243a44053800e 0x327c3b387630332) (w 0x332c20c8a791d5a 0x12c51689c70082 0x22344458a330f92 0x181c30283950e1a)) (q (w 0x14c321893f1c96 0x11401482e512ee 0x1042cb89148083 0x1144bc909f129e) (w 0x239400d82af0072 0x2ecc024401b8052 0x1414027827711a2 0x114003894f1302)))))))) (q (q (q (q (q (q (q (w 0xcc014801b18da 0x1c0228d65001a 0x340038009002e 0xbf40218abe800f) (w 0x192c56a400984ea 0x1c4bf401784ea 0x2bcc20a80108037 0x1b452e8503023a)) (q (w 0x240447288c9127e 0x28b444687c91466 0x22543c6888b1532 0x31b44bf86430e0e) (w 0x246364011800e 0x227c09740098072 0xce09b801a8053 0x2232004c00921f1))) (q (q (w 0x24019404183fe 0x4740f140098d5a 0x1c2c4458a99145a 0x26004800c8087) (w 0x23e2020c0410e0d 0x37dc29683c10266 0x115a022d0f918da 0xbcc83381d115de)) (q (w 0x1c1c449885d12ee 0x25fc7198287050a 0x2cb2024c0070a06 0x1c1c44681f90f0a) (w 0x38cc143828505ee 0xf430e404b8a06 0x341c024804b071a 0x2174446864512ee)))) (q (q (q (w 0x2a64516811d1126 0x140c4bf87071116 0x7ac000403d800e 0x140c179906703a2) (w 0x22343e4889f1202 0x1ffc3ab40018e0e 0x7440f58025098e 0x180c00088c9008a)) (q (w 0x227c3e4803d0c02 0x1c1c480888d1466 0x114c4bf89770a06 0x1b45234001800e) (w 0x9646482f30a06 0x942a980190169 0x478d862f09f2 0x186a000c0091302))) (q (q (w 0x10543a1876303d6 0x240417990670102 0x224c42e87c9113e 0x222c54c84650876) (w 0x223451985031d0a 0x345c5a840258e0e 0x240436c8c6d03d6 0x28cc74287c9113e)) (q (w 0x224c42e843b0c36 0x25fc2818707111a 0x214790403d800e 0x191448a803d00f2) (w 0x23244458a99016e 0x217421d8879004a 0x140c383888d1126 0x36ea012c00712fe))))) (q (q (q (q (w 0x9449590f903d6 0x341c3318e850c36 0x25dc7ce85030876 0x1f2444f8a3314d6) (w 0x1c1c449885d111a 0x1c246897f127e 0x600489810002 0x427c14180051229)) (q (w 0x543948025800e 0xf5c3578f8f12fe 0x253c00380090002 0xd8c0378ac68003) (w 0x9d418480c68013 0x1c1418026807b 0x6000800c804f 0xd8433181d11a2d))) (q (q (w 0xeec392812f0e42 0x25fc385888d113e 0x253c022c0070db2 0x11c30680648093) (w 0xa7c3ac87b88097 0x3e04674404f8542 0x1dc060405392d2 0x232401e80531302)) (q (w 0x31b4179865704ea 0x487c897f009e 0xf64a780070092 0x6dc55f83ad0d65) (w 0xf6a00bc017003a 0x5c246804100a6 0xe44bf804f18da 0xf436c804521f2)))) (q (q (q (w 0x64a780070002 0x3200ec2fd0095 0x22bc39940018002 0x15c1be88d50152) (w 0x6dc307860d1cf6 0xbcc713804701ba 0xf6003803918da 0x39e403882570085)) (q (w 0x2234519888b0a06 0xc385889316fa 0x357448a8e2711ca 0x223444f86451842) (w 0x25fc22985e10e16 0x322001c00712f6 0x35743fe8dad0e8e 0x2234445889f145a))) (q (q (w 0x24385800712fe 0x260400188ff213e 0x401e897f12f6 0x1340084003800e) (w 0x421c71389790d82 0x10c6d6823711fe 0x224c5be83cb0a06 0x191448a888b145a)) (q (w 0x39cc446889f1aba 0xbc49f890112f6 0xc003897f0002 0x31b2004c5e11302) (w 0x245400480391c4e 0x25ec739888d0c8a 0x4001897f127e 0x4240564003800e)))))) (q (q (q (q (q (w 0x13cc01d806b005a 0x10c4209846f09da 0x17c281802b155a 0x175400c84cf00fa) (w 0x23242a981510126 0x3c01c8c6d05e6 0x26a004c0010006 0xe7a008c031046e)) (q (w 0x47c3f280110192 0x1ff453887470e62 0x28b43228c211aba 0x26044bb889f16fa) (w 0x224c445897f12f6 0x114c0048709111a 0xc00783cb0bc2 0x1882004c0070002))) (q (q (w 0x46399823b0876 0x14400982db003d 0x27ec3b280cd08be 0x2424008839f142e) (w 0x47c3b087eb0f3a 0x1d9c3b5874f0e8e 0x1e346ae87fd0e66 0x1914407885d145a)) (q (w 0x224c4458895113e 0x39cc2088901111a 0x24fc4bd898112ee 0xc007800912fe) (w 0x1c1e585e10002 0x2a6403088fe8007 0x222c4508767138e 0x1a343478363111a)))) (q (q (q (w 0x2d441068709002a 0x1c4bf83d70a0a 0x3e3c7dd87288013 0x2401c88a1004a) (w 0x25ec468800f12ee 0x400183d712fe 0xdc5f94003800e 0x8c2004c0f70106)) (q (w 0x253c0018011800e 0x4e2fe80468007 0x1cc447f85ad0011 0x29d407d87651b5a) (w 0xd14097888b145a 0x25fc446889f0e4a 0x1afc4c04009800e 0x35743fe812f0012))) (q (q (w 0x223448a889f0776 0x25a44bd870b1a7a 0x18e2004c00712fe 0x228c28181e90026) (w 0x24543228b5f111a 0x2401c8c6d1c4e 0xc4bf84cd1256 0x264a780070002)) (q (w 0x2e2009c3671115 0xf5c009401f8a0a 0x1ff41518767003e 0x28cc44f8d0d0e4a) (w 0x1c1c1458901111a 0x25fc4b4897b12ee 0x4004800f0006 0x2b4a000c94f000e))))) (q (q (q (q (w 0x400640038ca2 0x2600e80168003 0x2462009c8230e11 0x5e00080cf1176) (w 0x260200ec8bb0001 0x1a345a84017802e 0x5c35f8032803f 0x2640488b6e8057)) (q (w 0x25a46168980805b 0x2602019c01d0063 0xb0a009c0330026 0x4c78d867d0b26) (w 0xc401589770002 0x385c01488ae8027 0x25fc4c080330026 0x29140038f51000e))) (q (q (w 0x228c0038fea8027 0x941eb850b0ef6 0x1abc00a802b1f1e 0x4e003897f0026) (w 0x38145598c871519 0x222c54c87f912d2 0x1e5c3228895109e 0x227c6ae8c210e9e)) (q (w 0x7c4bb89a5111a 0xac007801707ae 0x1c4bf801312f6 0x23b403d844a802b) (w 0x111404588e5127e 0x26b428880b91106 0x217400088ff213e 0x222c54c89c71126)))) (q (q (q (w 0x3c00f8c210ece 0x54285889f1aba 0x4c4bd89a5111a 0xf5c4bf802b12ee) (w 0x12012c007002e 0x191448a8025108a 0x4c4bd89a5111a 0x5c4bf802b12ee)) (q (w 0x512012c007002a 0x842b3825f022a 0x2c4d682a50172 0x3f144de850b15de) (w 0x542f080251256 0x30843b3874f0f3a 0x357400b83d7003e 0x227c3e4885d0eb6))) (q (q (w 0x26944468893112e 0x25dc009897b001e 0x2e003802b12fe 0x25ca009c007128d) (w 0x1c4c34015800e 0x7e0038990802f 0x3e4a010c00711a5 0x1c0024029800e)) (q (w 0x8e0038022800b 0x39ea003c0070151 0x2c006403181ba 0xcc17988c88067) (w 0xee32b8074806f 0x10683e85cb121d 0xb404a8e891279 0x1c1c4458a990082))))))) (q (q (q (q (q (w 0x245c089802c8083 0x222c44686450082 0x172c009402d8e0e 0x3e7200bc029002e) (w 0x224c42e8017005a 0x5e4c0848d0e0e 0x400b803b1191 0x31b417990f90072)) (q (w 0x36200bc00d0066 0x54467580010a92 0x2324019803911f2 0xcc1798c6d21f2) (w 0x215a00bc00d002e 0x232413a8ac500ee 0xcc01c82f318da 0x7c2016c00d002e))) (q (q (w 0x43e4011812f004e 0xf5c0198f8f005a 0x5a011c0170d5e 0x3200bc0231e4e) (w 0xcc00b8023a1f2 0xe40048c6c802f 0x8c0068033002e 0x3c78240098066)) (q (w 0x5e004898112d2 0x6c004800f2025 0xa4c5d889d6801f 0x3e00b800f000a) (w 0xdc00780390015 0x5e004897a801f 0x8e00b86312025 0x37e200ec01d001d)))) (q (q (q (w 0xfc04d8f2104a6 0x1f42a184310882 0x175400c8d5d1842 0x24fc419889f16fa) (w 0x60445888af1166 0x232470b85bd0a16 0xe8c00785e10002 0xbcc00e80230072)) (q (w 0x5c318800b18da 0x260442280048003 0xe400780230002 0x600d89770016) (w 0x191483e8035121d 0xf44c0888d002e 0x9401c8c6d1c4e 0x2401e86390002))) (q (q (w 0x39ca002c0250002 0x1c46788c1111a 0xaa003c2f30012 0x3d6c7a3400b8072) (w 0x140128c6d036e 0x3e000800b0002 0x4012803118d9 0x1a002c005075e)) (q (w 0x140158c6d1c4e 0x4005800f0002 0xf40018c6c800b 0x2cfa001c001004a) (w 0x39cc44a884f0052 0x2400f80030026 0xf5a003c005002a 0x225442780071b66))))) (q (q (w 0x5400180131ce6 0xe0048005003e 0xc01082f30055 0x400580050002) (w 0x2401790128007 0x401e8c6d1c4e 0x234400d80250072 0x4400680010006)) (w 0x1a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h50 h58 h59 h61 h64 h90 h107 h110 h114 h119 h122 h123 h125 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u46 := (R u110 Z2329 110)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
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
  have good : Claims4 f s2304538 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1045,(R u65 Z1670 65),(R u57 Z2502 57)⟩,⟨⟨(R u43 Z478 43),Z3837,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u57 (R u26 Z1220 26) 57),Z1869,Z2753⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4071,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1408,Z2064,(R u121 Z2944 121)⟩,⟨⟨Z840,(R (R Z4152 u50 50) u114 114),Z840,Z840⟩,Z1536,(R u110 Z2358 110),Z3422⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3690,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1093 70),Z1721,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z528,Z3875,Z528,Z528⟩,(R u26 Z1272 26),(R u6 Z1921 6),Z2794⟩,⟨⟨(R u71 Z714 71),Z4089,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1449,(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨Z911,Z1558,(R u110 Z2378 110),Z3488⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3739,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1142 71),(R u43 Z1763 43),Z2666⟩,⟨⟨Z575,Z4020,Z575,Z575⟩,Z1353,(R u7 Z1976 7),(R u119 Z2844 119)⟩,⟨⟨Z758,Z4107,Z758,Z758⟩,(R Z1479 u125 125),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3317⟩,⟨(R Z945 u67 67),Z1579,Z2396,Z3543⟩⟩,⟨⟨⟨(R u26 Z424 26),Z3792,(R u26 Z424 26),(R u26 Z424 26)⟩,(R Z1184 u8 8),(R Z1825 u44 44),(R Z2697 u114 114)⟩,⟨⟨Z618,Z4039,Z618,Z618⟩,Z1382,Z2025,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4134,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u26 Z1499 26),(R (R Z2297 u46 46) u61 61),Z3353⟩,⟨Z1002,Z1619,Z2435,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3652,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1054 u69 69),(R u65 Z1679 65),(R Z2511 u50 50)⟩,⟨⟨Z486,Z3854,Z486,Z486⟩,(R u57 Z1229 57),Z1884,Z2761⟩,⟨⟨(R u70 Z676 70),Z4075,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1418,(R u57 Z2074 57),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z4157,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,Z1540,(R u110 Z2362 110),Z3432⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3710,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1100 70),(R (R Z1742 u66 66) u114 114),(R u119 Z2632 119)⟩,⟨⟨(R Z552 u44 44),Z3879,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R u26 Z1293 26) u58 58),(R u70 Z1938 70),(R Z2804 u114 114)⟩,⟨⟨(R u71 Z723 71),Z4094,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1454 u61 61),(R u110 Z2154 110),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨(R Z921 u3 3),Z1564,(R u43 Z2383 43),Z3501⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3759,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1150 71),Z1778,Z2679⟩,⟨⟨Z579,(R (R Z4025 u50 50) u114 114),Z579,Z579⟩,(R Z1370 u123 123),(R u71 Z1993 71),(R u119 Z2849 119)⟩,⟨⟨Z771,Z4112,Z771,Z771⟩,Z1483,Z2262,Z3321⟩,⟨Z951,Z1586,Z2406,Z3564⟩⟩,⟨⟨⟨(R u26 Z433 26),Z3805,(R u26 Z433 26),(R u26 Z433 26)⟩,Z1194,Z1841,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R Z627 u69 69),Z4043,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u26 Z1386 26),(R Z2035 u8 8),(R u119 Z2891 119)⟩,⟨⟨(R u1 Z808 1),(R (R Z4140 u50 50) u114 114),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1511,(R Z2302 u61 61),Z3376⟩,⟨Z1015,(R Z1635 u128 128),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3610⟩⟩⟩,⟨⟨⟨⟨Z161,Z3658,Z161,Z161⟩,(R u6 Z1069 6),Z1687,(R u121 Z2531 121)⟩,⟨⟨Z503,Z3861,Z503,Z503⟩,(R u57 Z1235 57),Z1892,(R Z2776 u50 50)⟩,⟨⟨(R u7 Z688 7),Z4079,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1422 u90 90),(R u57 Z2081 57),Z3098⟩,⟨⟨(R (R (R Z897 u66 66) u90 90) u114 114),Z4163,(R (R (R Z897 u66 66) u90 90) u114 114),(R (R (R Z897 u66 66) u90 90) u114 114)⟩,Z1545,(R u110 Z2367 110),Z3441⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3718,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1110,Z1746,Z2652⟩,⟨⟨Z561,Z3883,Z561,Z561⟩,Z1330,(R u110 (R u70 Z1949 70) 110),(R u119 Z2835 119)⟩,⟨⟨(R u71 Z730 71),Z4098,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1460,(R u43 Z2181 43),(R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64)⟩,⟨Z928,Z1569,(R u43 Z2387 43),Z3512⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3763,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u119 (R u71 Z1156 71) 119),(R (R Z1798 u67 67) u107 107),Z2683⟩,⟨⟨Z593,Z4029,Z593,Z593⟩,(R Z1374 u123 123),(R u71 Z2002 71),(R u119 Z2855 119)⟩,⟨⟨Z784,Z4117,Z784,Z784⟩,(R u26 Z1488 26),Z2266,Z3328⟩,⟨Z976,Z1608,Z2416,Z3572⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3823,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1202,Z1848,(R u119 Z2729 119)⟩,⟨⟨(R u6 Z638 6),Z4047,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u26 Z1390 26),Z2045,Z2904⟩,⟨⟨(R u65 Z824 65),Z4144,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1523,(R u110 Z2307 110),Z3384⟩,⟨(R Z1025 u5 5),(R Z1639 u128 128),(R u110 Z2462 110),Z3615⟩⟩⟩,⟨⟨⟨⟨Z187,Z3670,Z187,Z187⟩,(R u6 Z1077 6),Z1704,Z2610⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z3866,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R u121 Z1260 121),(R u6 Z1909 6),Z2783⟩,⟨⟨(R u7 Z697 7),Z4085,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1433,(R u121 Z2107 121),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z903,Z4167,Z903,Z903⟩,Z1550,(R u110 Z2372 110),Z3469⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3724,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1122 7),Z1752,Z2656⟩,⟨⟨Z569,Z4015,Z569,Z569⟩,(R Z1346 u59 59),(R u7 Z1962 7),(R u119 Z2839 119)⟩,⟨⟨Z749,Z4102,Z749,Z749⟩,Z1471,(R (R (R u43 Z2191 43) u44 44) u59 59),(R (R (R Z3236 u55 55) u59 59) u64 64)⟩,⟨Z935,Z1573,Z2392,Z3522⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3786,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1172,Z1803,Z2693⟩,⟨⟨(R Z602 u5 5),Z4034,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u26 Z1378 26),Z2017,Z2859⟩,⟨⟨(R Z790 u72 72),Z4121,(R Z790 u72 72),(R Z790 u72 72)⟩,(R u26 Z1493 26),(R Z2271 u107 107),Z3337⟩,⟨Z998,(R Z1613 u64 64),(R Z2429 u107 107),Z3578⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z3829,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,(R Z1212 u72 72),Z1852,(R u119 Z2739 119)⟩,⟨⟨(R u6 Z650 6),Z4066,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1394,Z2054,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z832 65),(R (R Z4148 u50 50) u114 114),(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1532 u90 90),Z2320,Z3390⟩,⟨Z1035,(R u1 Z1650 1),Z2479,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3644,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1048,(R u65 Z1673 65),(R u57 Z2503 57)⟩,⟨⟨Z480,Z3839,Z480,Z480⟩,(R u57 (R u26 Z1223 26) 57),(R Z1874 u5 5),Z2755⟩,⟨⟨(R u70 Z670 70),Z4072,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1409,(R u57 (R u43 Z2067 43) 57),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z845,Z4153,Z845,Z845⟩,Z1537,(R u110 Z2359 110),Z3424⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3696,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1095 70),Z1724,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z532,Z3876,Z532,Z532⟩,(R u26 Z1275 26),(R u6 Z1924 6),(R Z2800 u114 114)⟩,⟨⟨(R u71 Z717 71),Z4090,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1450 u61 61),(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z913,Z1561,(R u110 Z2379 110),Z3489⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3756,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1144 71),(R Z1769 u3 3),Z2667⟩,⟨⟨Z576,Z4021,Z576,Z576⟩,Z1356,(R Z1979 u55 55),(R u119 Z2845 119)⟩,⟨⟨(R Z760 u8 8),Z4108,(R Z760 u8 8),(R Z760 u8 8)⟩,(R Z1480 u125 125),(R (R u43 Z2196 43) u59 59),Z3318⟩,⟨(R Z947 u67 67),Z1581,Z2398,Z3545⟩⟩,⟨⟨⟨Z425,Z3799,Z425,Z425⟩,(R Z1186 u8 8),Z1830,Z2700⟩,⟨⟨Z619,Z4040,Z619,Z619⟩,Z1383,Z2028,(R Z2885 u64 64)⟩,⟨⟨(R u1 Z802 1),Z4136,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u26 Z1500 26),(R Z2298 u46 46),Z3372⟩,⟨Z1003,Z1624,Z2444,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3653,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1057,(R u65 Z1681 65),(R u121 Z2525 121)⟩,⟨⟨(R u43 Z490 43),Z3858,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u57 Z1231 57),Z1886,Z2762⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z4076,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1419,(R u57 (R u43 Z2076 43) 57),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z872,Z4158,Z872,Z872⟩,Z1541,(R u110 Z2363 110),Z3434⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3713,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1102 70),(R (R Z1743 u66 66) u114 114),(R u119 Z2639 119)⟩,⟨⟨(R Z553 u44 44),Z3880,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R u26 Z1294 26) u58 58),(R u110 (R u70 Z1940 70) 110),(R Z2805 u114 114)⟩,⟨⟨(R u71 Z726 71),(R (R Z4095 u50 50) u114 114),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1455,(R u110 Z2156 110),(R u110 Z3204 110)⟩,⟨(R Z924 u3 3),Z1565,Z2384,Z3505⟩⟩,⟨⟨⟨Z391,Z3760,Z391,Z391⟩,(R u119 (R u71 Z1152 71) 119),Z1784,Z2680⟩,⟨⟨Z580,Z4026,Z580,Z580⟩,(R Z1371 u123 123),(R u119 (R u71 Z1994 71) 119),(R u119 Z2850 119)⟩,⟨⟨Z772,Z4114,Z772,Z772⟩,Z1485,Z2263,Z3323⟩,⟨Z952,Z1587,Z2410,Z3566⟩⟩,⟨⟨⟨Z434,Z3806,Z434,Z434⟩,Z1196,Z1843,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R Z628 u69 69),Z4044,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u26 Z1387 26),Z2038,(R u119 Z2892 119)⟩,⟨⟨(R u1 Z811 1),Z4141,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1516,(R u110 Z2303 110),Z3378⟩,⟨Z1017,(R Z1636 u128 128),(R (R Z2459 u46 46) u64 64),Z3611⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3661,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u6 Z1073 6),Z1693,(R u121 Z2532 121)⟩,⟨⟨Z506,Z3862,Z506,Z506⟩,(R u121 Z1255 121),Z1895,(R Z2778 u50 50)⟩,⟨⟨(R u7 Z691 7),Z4082,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1423 u90 90),(R u121 Z2096 121),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z898,Z4164,Z898,Z898⟩,Z1546,(R u110 Z2368 110),Z3443⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3719,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1113 7),(R u43 Z1748 43),Z2653⟩,⟨⟨Z562,Z3884,Z562,Z562⟩,Z1336,(R u70 Z1950 70),(R u119 Z2836 119)⟩,⟨⟨(R u71 Z732 71),Z4099,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1465,(R u43 Z2183 43),(R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64)⟩,⟨Z929,Z1570,(R u43 Z2388 43),Z3515⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3764,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1163,Z1799,Z2690⟩,⟨⟨Z596,Z4030,Z596,Z596⟩,Z1375,(R u119 (R u71 Z2003 71) 119),(R u119 Z2856 119)⟩,⟨⟨(R Z786 u72 72),Z4118,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1490,Z2267,Z3331⟩,⟨Z985,(R Z1609 u64 64),Z2418,Z3574⟩⟩,⟨⟨⟨Z451,Z3826,Z451,Z451⟩,Z1204,Z1849,(R u119 Z2730 119)⟩,⟨⟨(R u6 Z641 6),Z4063,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u26 Z1391 26),Z2048,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z826 65),Z4145,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1528 u90 90),(R u110 Z2309 110),Z3385⟩,⟨(R Z1027 u5 5),Z1640,Z2468,Z3616⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3671,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1079,(R (R Z1716 u2 2) u50 50),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z3868,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R u121 Z1261 121),(R u6 Z1912 6),Z2787⟩,⟨⟨(R u7 Z700 7),Z4086,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1434,(R u121 Z2109 121),(R (R Z3103 u123 123) u128 128)⟩,⟨Z905,Z1552,(R u110 Z2374 110),Z3470⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3733,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1127 7),(R u43 Z1754 43),Z2657⟩,⟨⟨Z570,Z4017,Z570,Z570⟩,(R Z1347 u59 59),(R u7 Z1965 7),(R u119 Z2840 119)⟩,⟨⟨Z751,Z4104,Z751,Z751⟩,(R Z1476 u125 125),(R (R u43 Z2192 43) u44 44),(R (R (R Z3237 u55 55) u59 59) u61 61)⟩,⟨Z937,Z1575,(R u43 Z2393 43),Z3524⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3787,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1176,(R Z1820 u44 44),(R Z2694 u114 114)⟩,⟨⟨(R Z604 u5 5),Z4035,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u26 Z1379 26),Z2019,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R Z791 u72 72),Z4122,(R Z791 u72 72),(R Z791 u72 72)⟩,(R u26 Z1494 26),(R Z2272 u107 107),Z3339⟩,⟨Z999,Z1614,(R Z2430 u107 107),Z3579⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u90 90),Z3830,(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,(R Z1213 u72 72),Z1858,(R u119 Z2742 119)⟩,⟨⟨(R u70 Z661 70),Z4068,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1395,(R Z2059 u72 72),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z834 65),(R (R Z4149 u50 50) u114 114),(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1533 u90 90),(R Z2328 u125 125),Z3410⟩,⟨Z1037,(R u1 Z1653 1),(R Z2486 u128 128),Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3645,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1051 u69 69),(R u65 Z1675 65),(R u57 Z2505 57)⟩,⟨⟨(R u43 Z481 43),Z3840,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u57 (R u26 Z1225 26) 57),(R Z1875 u5 5),Z2756⟩,⟨⟨(R u70 Z673 70),Z4073,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1410,(R u57 Z2070 57),Z3052⟩,⟨⟨(R u26 Z847 26),Z4154,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1538,(R u110 Z2360 110),Z3427⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3707,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1097 70),Z1730,(R u119 Z2626 119)⟩,⟨⟨(R Z550 u44 44),Z3877,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R u26 Z1291 26) u58 58),(R Z1926 u46 46),(R Z2801 u114 114)⟩,⟨⟨(R u71 Z720 71),Z4091,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1451 u61 61),(R (R Z2141 u44 44) u58 58),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨Z916,Z1562,(R u110 Z2381 110),Z3491⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3757,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u119 (R u71 Z1146 71) 119),Z1773,(R Z2668 u50 50)⟩,⟨⟨Z577,Z4023,Z577,Z577⟩,Z1359,(R u71 Z1988 71),(R u119 Z2846 119)⟩,⟨⟨(R Z761 u8 8),Z4109,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1481,Z2260,Z3319⟩,⟨(R Z949 u67 67),Z1584,(R u43 Z2399 43),Z3550⟩⟩,⟨⟨⟨Z428,Z3801,Z428,Z428⟩,(R Z1187 u8 8),Z1837,Z2706⟩,⟨⟨Z622,(R (R Z4041 u50 50) u114 114),Z622,Z622⟩,Z1384,(R Z2033 u8 8),(R u119 Z2886 119)⟩,⟨⟨(R u1 Z804 1),Z4137,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1509,(R (R Z2299 u46 46) u61 61),Z3373⟩,⟨Z1004,Z1625,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3608⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3654,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1060 6),(R u65 Z1682 65),(R u121 Z2528 121)⟩,⟨⟨(R u43 Z493 43),Z3859,(R u43 Z493 43),(R u43 Z493 43)⟩,(R u57 Z1232 57),Z1889,Z2767⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4077,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1420,(R u57 (R u43 Z2078 43) 57),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R (R (R Z895 u66 66) u90 90) u114 114),Z4160,(R (R (R Z895 u66 66) u90 90) u114 114),(R (R (R Z895 u66 66) u90 90) u114 114)⟩,Z1543,(R u110 Z2365 110),Z3437⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3715,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1103 70),(R (R Z1744 u66 66) u114 114),(R Z2644 u123 123)⟩,⟨⟨Z556,Z3881,Z556,Z556⟩,(R (R u26 Z1295 26) u58 58),(R u70 Z1944 70),(R u119 Z2833 119)⟩,⟨⟨(R u71 Z727 71),Z4096,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1457,(R u110 Z2161 110),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨Z925,Z1566,Z2385,Z3509⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3761,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1153 71),(R (R Z1794 u67 67) u107 107),Z2681⟩,⟨⟨Z586,Z4027,Z586,Z586⟩,(R Z1372 u123 123),(R u71 Z1997 71),(R u119 Z2853 119)⟩,⟨⟨Z775,Z4115,Z775,Z775⟩,(R u26 Z1486 26),Z2264,Z3325⟩,⟨Z964,Z1589,Z2411,Z3569⟩⟩,⟨⟨⟨(R u26 Z437 26),Z3816,(R u26 Z437 26),(R u26 Z437 26)⟩,Z1198,Z1846,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R Z631 u69 69),Z4045,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u26 Z1388 26),Z2042,(R u119 Z2895 119)⟩,⟨⟨Z814,Z4142,Z814,Z814⟩,Z1517,(R u110 Z2304 110),Z3380⟩,⟨Z1019,(R Z1637 u128 128),(R (R Z2460 u44 44) u64 64),Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3663,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1074 6),Z1695,(R Z2537 u114 114)⟩,⟨⟨Z512,Z3863,Z512,Z512⟩,(R u121 Z1257 121),(R Z1900 u69 69),Z2781⟩,⟨⟨(R u7 Z694 7),(R (R Z4083 u50 50) u114 114),(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1427 u90 90),(R u121 Z2098 121),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z900,Z4165,Z900,Z900⟩,Z1547,(R u110 Z2369 110),Z3445⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3721,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1116 7),Z1749,Z2654⟩,⟨⟨Z563,Z3885,Z563,Z563⟩,(R Z1344 u59 59),(R u110 (R u70 Z1951 70) 110),(R u119 Z2837 119)⟩,⟨⟨Z735,Z4100,Z735,Z735⟩,Z1466,(R u43 Z2185 43),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z931,Z1571,(R u43 Z2389 43),Z3519⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3773,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1168,Z1800,Z2691⟩,⟨⟨Z599,Z4031,Z599,Z599⟩,(R u26 Z1376 26),(R u119 (R u71 Z2004 71) 119),(R u119 Z2857 119)⟩,⟨⟨(R Z787 u72 72),Z4119,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1491,Z2268,Z3333⟩,⟨Z988,(R Z1610 u64 64),Z2422,Z3575⟩⟩,⟨⟨⟨Z460,Z3827,Z460,Z460⟩,Z1207,Z1850,Z2733⟩,⟨⟨(R u6 Z644 6),Z4064,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1392,Z2049,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z828 65),Z4146,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1529 u90 90),(R u110 Z2311 110),Z3386⟩,⟨Z1032,(R u1 Z1644 1),(R u110 Z2472 110),Z3618⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3688,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1086 70),(R (R Z1718 u2 2) u50 50),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z3873,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R Z1263 u90 90),(R u6 Z1915 6),Z2788⟩,⟨⟨(R u7 Z703 7),Z4087,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1439,(R Z2112 u107 107),(R (R Z3104 u122 122) u128 128)⟩,⟨Z907,Z1553,(R u110 Z2376 110),Z3472⟩⟩,⟨⟨⟨Z368,Z3735,Z368,Z368⟩,(R Z1132 u55 55),(R u43 Z1757 43),Z2664⟩,⟨⟨Z571,Z4018,Z571,Z571⟩,(R Z1348 u59 59),(R u7 Z1967 7),(R u119 Z2841 119)⟩,⟨⟨Z752,Z4105,Z752,Z752⟩,(R Z1477 u125 125),(R (R (R u43 Z2193 43) u44 44) u59 59),(R u119 Z3257 119)⟩,⟨Z939,Z1576,(R u43 Z2394 43),Z3530⟩⟩,⟨⟨⟨Z417,Z3789,Z417,Z417⟩,Z1178,(R Z1823 u44 44),(R Z2695 u114 114)⟩,⟨⟨Z612,Z4036,Z612,Z612⟩,Z1380,Z2022,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z792,Z4132,Z792,Z792⟩,Z1496,Z2276,Z3341⟩,⟨Z1000,Z1616,(R Z2431 u107 107),Z3589⟩⟩,⟨⟨⟨Z474,Z3833,Z474,Z474⟩,(R Z1214 u72 72),Z1860,Z2745⟩,⟨⟨(R u70 Z664 70),Z4069,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1406,(R Z2060 u72 72),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z835 65),(R (R Z4150 u50 50) u114 114),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1534,(R u110 Z2356 110),Z3412⟩,⟨Z1039,(R u1 Z1656 1),Z2488,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3651,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1053 u69 69),(R u65 Z1676 65),(R u57 Z2506 57)⟩,⟨⟨(R u43 Z484 43),Z3841,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u57 (R u26 Z1226 26) 57),Z1880,Z2757⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4074,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1411,(R u57 Z2072 57),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u26 Z856 26),Z4156,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1539,(R u110 Z2361 110),Z3430⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3708,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1099 70),(R Z1741 u66 66),(R u119 Z2627 119)⟩,⟨⟨(R Z551 u44 44),Z3878,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R u26 Z1292 26) u58 58),(R u70 Z1935 70),(R Z2802 u114 114)⟩,⟨⟨(R u71 Z721 71),Z4093,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1453 u61 61),(R (R Z2142 u46 46) u58 58),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨(R Z919 u3 3),Z1563,Z2382,Z3500⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3758,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1148 71),Z1775,Z2678⟩,⟨⟨Z578,Z4024,Z578,Z578⟩,Z1365,(R u71 Z1991 71),(R u119 Z2847 119)⟩,⟨⟨(R Z763 u8 8),Z4111,(R Z763 u8 8),(R Z763 u8 8)⟩,(R u26 Z1482 26),Z2261,Z3320⟩,⟨(R Z950 u67 67),Z1585,(R u43 Z2401 43),Z3563⟩⟩,⟨⟨⟨(R u26 Z431 26),Z3803,(R u26 Z431 26),(R u26 Z431 26)⟩,Z1191,Z1839,Z2719⟩,⟨⟨Z625,Z4042,Z625,Z625⟩,Z1385,(R Z2034 u8 8),(R u119 Z2889 119)⟩,⟨⟨(R u1 Z806 1),Z4139,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1510,(R (R Z2301 u46 46) u61 61),Z3375⟩,⟨Z1013,Z1634,(R (R Z2457 u44 44) u46 46),Z3609⟩⟩⟩,⟨⟨⟨⟨Z141,Z3656,Z141,Z141⟩,(R u6 Z1063 6),(R u65 Z1685 65),(R u121 Z2529 121)⟩,⟨⟨(R Z495 u3 3),Z3860,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u57 Z1234 57),Z1890,Z2768⟩,⟨⟨Z686,Z4078,Z686,Z686⟩,Z1421,(R u57 (R u43 Z2080 43) 57),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R (R (R Z896 u66 66) u90 90) u114 114),Z4161,(R (R (R Z896 u66 66) u90 90) u114 114),(R (R (R Z896 u66 66) u90 90) u114 114)⟩,Z1544,(R u110 Z2366 110),Z3439⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3716,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1105,(R (R Z1745 u66 66) u114 114),Z2647⟩,⟨⟨Z560,Z3882,Z560,Z560⟩,Z1322,(R u110 (R u70 Z1946 70) 110),(R u119 Z2834 119)⟩,⟨⟨(R u71 Z729 71),Z4097,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1459,(R Z2167 u122 122),Z3211⟩,⟨Z926,Z1567,Z2386,Z3510⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3762,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u119 (R u71 Z1155 71) 119),(R (R Z1797 u67 67) u107 107),Z2682⟩,⟨⟨Z590,Z4028,Z590,Z590⟩,(R Z1373 u123 123),(R u119 (R u71 Z2000 71) 119),(R u119 Z2854 119)⟩,⟨⟨Z777,(R (R Z4116 u50 50) u114 114),Z777,Z777⟩,(R u26 Z1487 26),Z2265,Z3327⟩,⟨Z969,Z1595,Z2412,Z3570⟩⟩,⟨⟨⟨(R u26 Z440 26),Z3817,(R u26 Z440 26),(R u26 Z440 26)⟩,Z1200,Z1847,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u6 Z635 6),Z4046,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u26 Z1389 26),Z2043,Z2898⟩,⟨⟨(R u65 Z821 65),Z4143,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1522,(R u110 Z2306 110),Z3382⟩,⟨Z1022,(R Z1638 u128 128),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3614⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3665,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u6 Z1076 6),Z1698,Z2594⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3864,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R u121 Z1258 121),(R Z1901 u69 69),Z2782⟩,⟨⟨(R u7 Z695 7),Z4084,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1428,(R u121 Z2100 121),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z902,Z4166,Z902,Z902⟩,Z1549,(R u110 Z2371 110),Z3446⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3722,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1118 7),(R u43 Z1751 43),Z2655⟩,⟨⟨Z567,Z3886,Z567,Z567⟩,(R Z1345 u59 59),Z1958,(R u119 Z2838 119)⟩,⟨⟨Z739,Z4101,Z739,Z739⟩,Z1468,(R u43 Z2188 43),(R (R (R Z3235 u55 55) u61 61) u64 64)⟩,⟨Z933,Z1572,Z2390,Z3521⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3784,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1170,Z1802,Z2692⟩,⟨⟨(R Z601 u5 5),Z4033,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u26 Z1377 26),Z2011,(R u119 Z2858 119)⟩,⟨⟨(R Z789 u72 72),Z4120,(R Z789 u72 72),(R Z789 u72 72)⟩,(R u26 Z1492 26),Z2269,Z3335⟩,⟨Z994,(R Z1612 u64 64),Z2424,Z3577⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z3828,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,(R Z1210 u72 72),Z1851,(R u119 Z2738 119)⟩,⟨⟨(R u6 Z647 6),Z4065,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1393,Z2051,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z830 65),(R (R Z4147 u50 50) u114 114),(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1530 u90 90),Z2315,Z3388⟩,⟨Z1034,(R u1 Z1647 1),(R u110 Z2474 110),Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3689,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1091 70),Z1720,(R Z2618 u59 59)⟩,⟨⟨Z527,Z3874,Z527,Z527⟩,(R u26 Z1270 26),(R u6 Z1918 6),Z2793⟩,⟨⟨(R u7 Z706 7),Z4088,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1442,Z2117,Z3158⟩,⟨Z909,Z1555,(R u110 Z2377 110),Z3483⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3737,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1139 71),(R u43 Z1760 43),Z2665⟩,⟨⟨Z574,Z4019,Z574,Z574⟩,Z1350,(R u7 Z1971 7),(R u119 Z2843 119)⟩,⟨⟨Z755,(R (R Z4106 u50 50) u114 114),Z755,Z755⟩,(R Z1478 u125 125),(R (R (R u43 Z2194 43) u44 44) u59 59),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z942,Z1578,(R u43 Z2395 43),Z3534⟩⟩,⟨⟨⟨Z421,Z3791,Z421,Z421⟩,Z1181,(R Z1824 u44 44),(R Z2696 u114 114)⟩,⟨⟨Z616,Z4037,Z616,Z616⟩,Z1381,Z2023,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u1 Z795 1),(R (R Z4133 u50 50) u114 114),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1497,Z2291,Z3351⟩,⟨Z1001,Z1618,(R Z2433 u107 107),Z3591⟩⟩,⟨⟨⟨Z477,Z3835,Z477,Z477⟩,Z1216,Z1866,(R Z2751 u125 125)⟩,⟨⟨(R u70 Z667 70),(R (R Z4070 u50 50) u114 114),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1407,(R Z2061 u72 72),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z837 65),(R (R Z4151 u50 50) u114 114),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1535,(R u110 Z2357 110),Z3417⟩,⟨Z1041,(R u1 Z1659 1),(R u57 Z2499 57),Z3641⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
