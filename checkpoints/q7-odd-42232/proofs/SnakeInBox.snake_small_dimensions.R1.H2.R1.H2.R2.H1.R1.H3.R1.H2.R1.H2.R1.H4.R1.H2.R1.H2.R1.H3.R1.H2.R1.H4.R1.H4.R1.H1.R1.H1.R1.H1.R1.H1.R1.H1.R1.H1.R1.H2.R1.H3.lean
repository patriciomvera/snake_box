import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (lf 17314365458) (lf 16711688377) (lf 123709890977949) (lf 3178765)) (node (lf 7969822186296669536392) (lf 106115557105825) (lf 6913024035) (lf 3178833)) (node (lf 123705863938201) (lf 5436448837) (lf 62129722712141) (lf 3539325)) (node (lf 15906218149) (lf 1531274456545771540) (lf 132507192107241) (lf 131956025983066))) (node (node (lf 13691617436) (lf 1548349) (lf 9298167940976408625308) (lf 3277077)) (node (lf 6241394717) (lf 14295834821) (lf 127558852591782) (lf 3440987)) (node (lf 56628003282983) (lf 1695823) (lf 1080994218401956012) (lf 128653061865496)) (node (lf 12819226791) (lf 188022797156374) (lf 206716307046456) (lf 2080894))) (node (node (lf 46731190509587) (lf 1564735) (lf 8523604047) (lf 3162411)) (node (lf 2214846487) (lf 12101532530700077023300) (lf 132506789404841) (lf 3391851)) (node (lf 128104984289445) (lf 14966972619) (lf 69826438324303) (lf 109964048269376)) (node (lf 132504104607913) (lf 1117015867454455960) (lf 16980476092) (lf 132504104607913))) (node (node (lf 13745439023113) (lf 140200686117023) (lf 1585320401457348640) (lf 3440961)) (node (lf 14966579351) (lf 1663051) (lf 59930565173323) (lf 3252619)) (node (lf 11678351531) (lf 132505178595529) (lf 131407411994799) (lf 131954818023496)) (node (lf 170428060712982) (lf 68725987057755) (lf 3162371) (lf 170428060712982)))) (node (node (node (lf 145140366901257) (lf 106115288604825) (lf 139103053766861) (lf 3293453)) (node (lf 1946378259) (lf 869299194305052832) (lf 56631493189671) (lf 3391829)) (node (lf 1008894837821505688) (lf 7315497029) (lf 68727060930637) (lf 3441023)) (node (lf 3288719403) (lf 121510330671253) (lf 1085498367919587536) (lf 1835104))) (node (node (lf 148439304618014) (lf 8389107757) (lf 69825498701915) (lf 3490073)) (node (lf 10537361557) (lf 1630279) (lf 66528037642343) (lf 3375457)) (node (lf 6912598055) (lf 7449747535) (lf 62129856929895) (lf 139648178307096)) (node (lf 1450033) (lf 123709622493337) (lf 16712007864) (lf 138553901154406))) (node (node (lf 10537345173) (lf 8523358271) (lf 140202833862875) (lf 3408183)) (node (lf 4228112411) (lf 119311039013063) (lf 136905372803273) (lf 3309935)) (node (lf 8560118009301034123428) (lf 16040845519) (lf 110620845065368920025317422) (lf 1572928)) (node (lf 1548473) (lf 12765570287955625000986) (lf 2089087) (lf 1548473))) (node (node (lf 10330428896601853558792) (lf 139650795946142) (lf 123710025179345) (lf 3227973)) (node (lf 53330676293663) (lf 120410416455883) (lf 13355938164705535475754) (lf 3449251)) (node (lf 3288703019) (lf 132506252353741) (lf 140203773452463) (lf 119860995244116)) (node (lf 4362543145) (lf 68725718605853) (lf 3227907) (lf 4362543145)))) (node (node (node (lf 13423149193) (lf 4228358187) (lf 123709890928797) (lf 3244303)) (node (lf 10404368998033204142098) (lf 1663173) (lf 13208364209916567142438) (lf 3359063)) (node (lf 6644097059) (lf 15906480331) (lf 132507057873101) (lf 92369177608216)) (node (lf 7449600047) (lf 120960574849172) (lf 1085498367650955440) (lf 136354475212896))) (node (node (lf 13825851550) (lf 12953559213) (lf 6510338079) (lf 3277083)) (node (lf 12684894365) (lf 6912860231) (lf 66527500754985) (lf 3490145)) (node (lf 15436464295) (lf 6375989319) (lf 69826572574823) (lf 123156577386536)) (node (lf 62126769446953) (lf 136904298930377) (lf 136904768684216) (lf 138554169589866))) (node (node (lf 116558702772373) (lf 516143) (lf 140202699612367) (lf 3522871)) (node (lf 10805829787) (lf 128106595131529) (lf 1117024664621465800) (lf 3457393)) (node (lf 8560118009301034107016) (lf 62128917192783) (lf 132507192090799) (lf 136352327729216)) (node (lf 1351829) (lf 122060556427466) (lf 210015244501054) (lf 1351829))) (node (node (lf 119307817394327) (lf 35738222010401) (lf 123709890896033) (lf 3375433)) (node (lf 10625612834976808796184) (lf 15772278987) (lf 131407546245323) (lf 3187075)) (node (lf 7315234853) (lf 1080987069898670284) (lf 9372022478413690945710) (lf 128657088397396)) (node (lf 8120639529) (lf 68725987057741) (lf 3416479) (lf 8120639529)))) (node (node (node (lf 147339658756124) (lf 172627486801962) (lf 139103053717661) (lf 3424531)) (node (lf 4093878299) (lf 46734412161093) (lf 131407143297191) (lf 3490135)) (node (lf 1368103) (lf 14832738501) (lf 139104396091597) (lf 119856968712216)) (node (lf 16040468655) (lf 6375923735) (lf 2039929) (lf 1917034))) (node (node (lf 5570224147) (lf 139101174472861) (lf 8523604059) (lf 3227941)) (node (lf 14832607389) (lf 127007486189767) (lf 62129453998121) (lf 3408231)) (node (lf 97318121824421) (lf 14027448519) (lf 69826572574767) (lf 131952670539816)) (node (lf 132504104607919) (lf 1117015867454554312) (lf 208915598770236) (lf 139654083887216))) (node (node (lf 188435) (lf 8523341855) (lf 1843297) (lf 3522875)) (node (lf 10671579287) (lf 8560226109437932765320) (lf 1117024664621220008) (lf 3424627)) (node (lf 7181033515) (lf 62128917192777) (lf 140203907735759) (lf 123158724870216)) (node (lf 103366442385556) (lf 122060489179290) (lf 17114710206) (lf 103366442385556))) (node (node (lf 119307280490633) (lf 11806208974138999439392) (lf 1013431976714698912) (lf 3490121)) (node (lf 106113677910169) (lf 1679437) (lf 129758144315562) (lf 3416479)) (node (lf 12684992683) (lf 745555) (lf 13577312605488510992464) (lf 139652204838996)) (node (lf 66524816023577) (lf 105180088500219139439820828) (lf 3547567) (lf 66524816023577))))) (node (node (node (node (lf 1122313) (lf 12416524441) (lf 121510733455565) (lf 3195149)) (node (lf 7969822190145161576584) (lf 7121298999747529801888) (lf 7181459491) (lf 3211601)) (node (lf 123708011454621) (lf 6241787981) (lf 62129722712109) (lf 3359103)) (node (lf 15906349229) (lf 1531270608053633044) (lf 132507192074417) (lf 136354072559706))) (node (node (lf 385055) (lf 4362575917) (lf 1826911) (lf 3326229)) (node (lf 4093878293) (lf 14295867589) (lf 1071984270166769830) (lf 3277149)) (node (lf 6912548903) (lf 5436465227) (lf 1135037413930401964) (lf 131951596797976)) (node (lf 16040452263) (lf 1540282755110715414) (lf 206716307046456) (lf 128658296356966))) (node (node (lf 46731190542357) (lf 532543) (lf 8523603999) (lf 3260715)) (node (lf 4228128799) (lf 12101424440460528091144) (lf 136904835915977) (lf 3309933)) (node (lf 101716705222793) (lf 16040714443) (lf 69826438324271) (lf 116561118134336)) (node (lf 864788446912544936) (lf 1794139) (lf 16980345020) (lf 864788446912544936))) (node (node (lf 18143619768329) (lf 105565935485086) (lf 1585320401457250336) (lf 3522881)) (node (lf 14966841503) (lf 58829979623499) (lf 59930564976683) (lf 3375481)) (node (lf 15704883371) (lf 132506252353743) (lf 140203773485263) (lf 136352864600136)) (node (lf 1396149973103722518) (lf 53332555816989) (lf 3187075) (lf 1396149973103722518)))) (node (node (node (lf 110512261243017) (lf 136902151184553) (lf 139103053766813) (lf 3326221)) (node (lf 6107144219) (lf 869299194036617376) (lf 13208364209916567371846) (lf 3424597)) (node (lf 1008911880453079196) (lf 7315628109) (lf 68727060930605) (lf 3473791)) (node (lf 3288719399) (lf 120960776315076) (lf 1085498367919587504) (lf 126458870415456))) (node (node (lf 1433759) (lf 8389107741) (lf 53332690034719) (lf 3522841)) (node (lf 12684861595) (lf 5302198343) (lf 62129454243913) (lf 3408225)) (node (lf 10847144907794660253730) (lf 5302214727) (lf 69826572574827) (lf 105564391079976)) (node (lf 62126769446959) (lf 136903762026697) (lf 16711876792) (lf 139653412798566))) (node (node (lf 117108525703317) (lf 4362592287) (lf 123710025195679) (lf 3424567)) (node (lf 4228112407) (lf 128107668906183) (lf 136905372803241) (lf 3375473)) (node (lf 8560081976655523119240) (lf 8781650092566125297862) (lf 132507192090855) (lf 126456722931776)) (node (lf 1515669) (lf 12765570287955624935450) (lf 69826438225983) (lf 1515669))) (node (node (lf 10330428900450345598984) (lf 1581121) (lf 123710025179297) (lf 3342661)) (node (lf 53328528777241) (lf 14698520779) (lf 13355938164705535279146) (lf 3473785)) (node (lf 7315234859) (lf 132506252353737) (lf 8855513644349823500462) (lf 123159530176596)) (node (lf 4362543129) (lf 53332555767885) (lf 3260675) (lf 4362543129)))) (node (node (node (lf 368669) (lf 4228358171) (lf 139103322218701) (lf 3260687)) (node (lf 120407194837147) (lf 1663175) (lf 131407277777095) (lf 3408215)) (node (lf 160531650748450) (lf 14027432133) (lf 132507057873069) (lf 105563317338136)) (node (lf 11879702699) (lf 990910679573102740) (lf 1085497268139327664) (lf 138553498501216))) (node (node (lf 1543675923) (lf 12953559197) (lf 69825498701903) (lf 3178785)) (node (lf 14832378013) (lf 1468229558850879559) (lf 57731273269289) (lf 3514795)) (node (lf 1384489) (lf 7449731143) (lf 62129856897103) (lf 1376296)) (node (lf 132503030849709) (lf 123709622395033) (lf 2072701) (lf 139653681234026))) (node (node (lf 1237015) (lf 516127) (lf 140202699612319) (lf 3359035)) (node (lf 10805829783) (lf 128107668971721) (lf 1117024664621465768) (lf 3482023)) (node (lf 1400875) (lf 53331750395977) (lf 140203907735783) (lf 138551351017536)) (node (lf 12685090965) (lf 122060556427418) (lf 1720444884026638398) (lf 12685090965))) (node (node (lf 88520954912905) (lf 11806208975238779568176) (lf 1013431976714764496) (lf 3408201)) (node (lf 10625756950164884652056) (lf 129207314800843) (lf 130857723322570) (lf 3219847)) (node (lf 7315365933) (lf 696403) (lf 1974385) (lf 131955623329876)) (node (lf 8120639513) (lf 68725987057693) (lf 3449251) (lf 8120639513)))) (node (node (node (lf 1417373) (lf 172627486801946) (lf 8265136760400524181660) (lf 3522835)) (node (lf 6241361947) (lf 178125984563269) (lf 130857454854342) (lf 3539287)) (node (lf 2751782947) (lf 15906480325) (lf 139104396091565) (lf 123155503644696)) (node (lf 11745452199) (lf 188022797254726) (lf 25233924200) (lf 1966192))) (node (node (lf 10109185061857406386195) (lf 16980091053) (lf 6376087583) (lf 3211559)) (node (lf 8117414157133615939732) (lf 126457663258823) (lf 66527500509225) (lf 3424615)) (node (lf 128104447402149) (lf 14966989007) (lf 69826438324327) (lf 136350717116456)) (node (lf 106114751766697) (lf 1008925627771322520) (lf 208915598639164) (lf 138555109113976))) (node (node (lf 253975) (lf 8523341871) (lf 53332690051153) (lf 3350935)) (node (lf 12819095707) (lf 8560262138234951729288) (lf 1925227) (lf 3473779)) (node (lf 7181000739) (lf 12396644407632502292552) (lf 140203907735727) (lf 1638472)) (node (lf 3825524759) (lf 1810525) (lf 17114579134) (lf 3825524759))) (node (node (lf 6789122479188201341064) (lf 106115691421857) (lf 1013431976446263456) (lf 3162443)) (node (lf 123705863954585) (lf 5167996997) (lf 130857655943338) (lf 3441021)) (node (lf 15906218155) (lf 679955) (lf 13577312605488510992432) (lf 123159932829786)) (node (lf 66524279021593) (lf 123709890978005) (lf 3383707) (lf 66524279021593))))) (node (node (node (node (lf 40134926082057) (lf 16711622825) (lf 139103053766869) (lf 3244301)) (node (lf 7969822190145161560200) (lf 869299194305118384) (lf 1892455) (lf 3342673)) (node (lf 123708011454617) (lf 7315529805) (lf 68726792478797) (lf 3383707)) (node (lf 8707709976289488486564) (lf 121510599237829) (lf 132507057856721) (lf 138553095848026))) (node (node (lf 647199) (lf 4362575901) (lf 6510338139) (lf 3375385)) (node (lf 6241624093) (lf 117111747322053) (lf 130857387475110) (lf 3318163)) (node (lf 3154436131) (lf 5436465223) (lf 1135039063399170220) (lf 136349643374616)) (node (lf 16040583343) (lf 123709622493385) (lf 136904835801273) (lf 131956831289446))) (node (node (lf 1243008891927830546) (lf 4362592303) (lf 105785658228184424664121374) (lf 3309867)) (node (lf 6375612447) (lf 12101532530700077023240) (lf 136904835915945) (lf 3342701)) (node (lf 128105521225897) (lf 14966972615) (lf 69826438291535) (lf 119859653066816)) (node (lf 1080961229026328744) (lf 51133398278219) (lf 139104060407996) (lf 1080961229026328744))) (node (node (lf 31338296188951) (lf 139650863194286) (lf 1585320401323032608) (lf 3547567)) (node (lf 1318945) (lf 1486237360290627659) (lf 61030076801067) (lf 3408249)) (node (lf 15704899755) (lf 123709085556937) (lf 140203773485231) (lf 138551887888456)) (node (lf 170428463366166) (lf 68725718605909) (lf 3195139) (lf 170428463366166)))) (node (node (node (lf 11275534473) (lf 136902151184537) (lf 123709890928845) (lf 3162383)) (node (lf 6107160603) (lf 869298094524989600) (lf 13208364209916567371814) (lf 3473749)) (node (lf 2617548835) (lf 14027432139) (lf 13429734148749316948012) (lf 3506559)) (node (lf 4228243495) (lf 120960776315028) (lf 8892402629997261095088) (lf 128657893703776))) (node (node (lf 1695903) (lf 68723839311917) (lf 6510338127) (lf 3162395)) (node (lf 14832345243) (lf 56630151028807) (lf 62129454243881) (lf 3440993)) (node (lf 127005338443943) (lf 6375989323) (lf 62129856929871) (lf 109962437656616)) (node (lf 35737416605737) (lf 119311307448473) (lf 136904768684216) (lf 131957099724906))) (node (node (lf 14295441557) (lf 8523358271) (lf 140202833862863) (lf 3473719)) (node (lf 6375596055) (lf 128107132035269) (lf 132506789159081) (lf 3408241)) (node (lf 8560118005452542083208) (lf 1712209) (lf 140203907735787) (lf 128655746220096)) (node (lf 1548453) (lf 12765561280206010400794) (lf 210015244632158) (lf 1548453))) (node (node (lf 10330428900450345582600) (lf 35738356228129) (lf 123710025113761) (lf 3162439)) (node (lf 53330676293661) (lf 129207314784459) (lf 13355929156955920744490) (lf 3506553)) (node (lf 4094042157) (lf 1008921229322191048) (lf 9372026984762365821102) (lf 1736788)) (node (lf 8120705081) (lf 68725987057749) (lf 3326211) (lf 8120705081)))) (node (node (node (lf 630813) (lf 4093992987) (lf 139103322218653) (lf 3293455)) (node (lf 10604478619) (lf 13557612740) (lf 131407277777063) (lf 3424599)) (node (lf 11611218085) (lf 14832771277) (lf 139104127639757) (lf 109961363914776)) (node (lf 11879702695) (lf 6376022039) (lf 811091) (lf 139653010145376))) (node (node (lf 1812111379) (lf 16980123837) (lf 69825498701855) (lf 3211553)) (node (lf 12684861589) (lf 13893181639) (lf 66528037642313) (lf 3539297)) (node (lf 89464347826477860678582280) (lf 7449862223) (lf 62129856897071) (lf 126455112319016)) (node (lf 106114751783081) (lf 136904298930329) (lf 68726792364093) (lf 136355548954736))) (node (node (lf 2080579607) (lf 1040447) (lf 1008928926708908190) (lf 3391803)) (node (lf 12819112095) (lf 8560262142083443769540) (lf 1080992019110232232) (lf 3359091)) (node (lf 7181017131) (lf 62127843418185) (lf 132507192058063) (lf 139650862661696)) (node (lf 12416491669) (lf 999920078253801626) (lf 140203773386943) (lf 12416491669))) (node (node (lf 101715631349909) (lf 11806208975238779568160) (lf 8302034753247350751392) (lf 3424585)) (node (lf 10625756967207516225564) (lf 15772377291) (lf 130857723322538) (lf 3375485)) (node (lf 11879686315) (lf 6107603027) (lf 62129856946225) (lf 136353669906516)) (node (lf 35737953443865) (lf 68725718556749) (lf 3482023) (lf 35737953443865)))) (node (node (node (lf 1679517) (lf 172627352436762) (lf 9298167940976811278492) (lf 3178773)) (node (lf 2214830101) (lf 178126521466949) (lf 130857454854310) (lf 3359067)) (node (lf 56627600613411) (lf 15906611405) (lf 1135039063399416012) (lf 1245208)) (node (lf 12819226795) (lf 188022797254678) (lf 206716307046456) (lf 2031736))) (node (node (lf 1220629) (lf 16980091037) (lf 69825364451407) (lf 3309863)) (node (lf 1302559) (lf 1646665) (lf 136905372803303) (lf 3457383)) (node (lf 128105521160359) (lf 16040730831) (lf 61030076833871) (lf 138549740404776)) (node (lf 132503030833321) (lf 1117015867454554264) (lf 1711436585126035516) (lf 139654620758136))) (node (node (lf 1294487) (lf 8523341855) (lf 53332690051105) (lf 3375425)) (node (lf 14966579355) (lf 8560262142083443769480) (lf 61030211084363) (lf 3506547)) (node (lf 10994736874783114616866) (lf 12396716465226540220488) (lf 140203773485287) (lf 126457259802696)) (node (lf 170428463513638) (lf 53332555817045) (lf 140203706269886) (lf 170428463513638))) (node (node (lf 7969714099905612644488) (lf 106115557171377) (lf 1013430876934635680) (lf 3195211)) (node (lf 123708011454623) (lf 6241755211) (lf 1941613) (lf 3473789)) (node (lf 11879686309) (lf 1744981) (lf 13577312605488242360368) (lf 1785946)) (node (lf 12953526441) (lf 123709890977997) (lf 3178761) (lf 12953526441))))) (node (node (node (node (lf 145138219417609) (lf 16711622809) (lf 121510733455517) (lf 3260685)) (node (lf 1269787) (lf 869299194305118368) (lf 61029808365639) (lf 3375445)) (node (lf 864779649745649816) (lf 6241755205) (lf 68726792478765) (lf 3408255)) (node (lf 1433647) (lf 121510599237781) (lf 132507057856689) (lf 139652607492186))) (node (node (lf 647215) (lf 8389140541) (lf 53332690034767) (lf 3408153)) (node (lf 10805813403) (lf 116561924391109) (lf 1908841) (lf 3342687)) (node (lf 6912532515) (lf 6376005711) (lf 1957999) (lf 138548666662936)) (node (lf 8781505959783715651750) (lf 136904298930389) (lf 16712007896) (lf 136354877866086))) (node (node (lf 1243039678521868309) (lf 4362592287) (lf 123710025195727) (lf 3359031)) (node (lf 2080595991) (lf 12101532530700077006856) (lf 128108608430249) (lf 3285391)) (node (lf 6789194545579406164104) (lf 16040714439) (lf 69826438291503) (lf 123158187999296)) (node (lf 1080969475564880044) (lf 12765570287955625001034) (lf 139104060407996) (lf 1080969475564880044))) (node (node (lf 10330428900450345598996) (lf 139650863194270) (lf 123710025212121) (lf 3178821)) (node (lf 53328528793625) (lf 1486246156383649867) (lf 13355938164705535475786) (lf 3424633)) (node (lf 1417261) (lf 132505178579145) (lf 140203773452495) (lf 139651399532616)) (node (lf 1515577) (lf 68725718605901) (lf 3219847) (lf 1515577)))) (node (node (node (lf 13423018121) (lf 136901614182553) (lf 139103322218709) (lf 3211535)) (node (lf 6107127827) (lf 1630405) (lf 13208337187768711561254) (lf 3490133)) (node (lf 2886000675) (lf 14832738507) (lf 139104396091627) (lf 3539327)) (node (lf 7449468967) (lf 118761551593620) (lf 1085498367919390896) (lf 131956428636256))) (node (node (lf 1695919) (lf 68723839311901) (lf 8523620447) (lf 3244315)) (node (lf 10805813397) (lf 6912811079) (lf 66527500755017) (lf 3473761)) (node (lf 11678318759) (lf 7449731147) (lf 62129856929839) (lf 116559507521576)) (node (lf 62126769446957) (lf 136903762026649) (lf 136904768684216) (lf 136355146301546))) (node (node (lf 14295474325) (lf 69823350956063) (lf 140202833862815) (lf 3506487)) (node (lf 6375858207) (lf 128107668906181) (lf 136904835670185) (lf 3441009)) (node (lf 8560118009301034123400) (lf 53331750412361) (lf 132507192090831) (lf 131954281152576)) (node (lf 1548437) (lf 122610379350219) (lf 210015244632126) (lf 1548437))) (node (node (lf 119307280507029) (lf 35738356162593) (lf 123709890961569) (lf 3342663)) (node (lf 53330676293657) (lf 14698537163) (lf 13355938164155175485482) (lf 3539321)) (node (lf 7315267629) (lf 1080978823360118984) (lf 9372026984762097385646) (lf 126458065109076)) (node (lf 3825541145) (lf 53332555767837) (lf 3350935) (lf 3825541145)))) (node (node (node (lf 630829) (lf 1414164371881672730) (lf 139103053717709) (lf 3326223)) (node (lf 1286173) (lf 1613893) (lf 128108608413863) (lf 3473751)) (node (lf 11544101029) (lf 15906513101) (lf 139104127639725) (lf 116558433779736)) (node (lf 12819243183) (lf 5570617367) (lf 24831082578) (lf 1884262))) (node (node (lf 1812127763) (lf 139101174472877) (lf 6376087631) (lf 3277089)) (node (lf 14832345237) (lf 15503794375) (lf 66528037642281) (lf 3359079)) (node (lf 89464347826477860678565896) (lf 14027448523) (lf 69826572574799) (lf 128654135607336)) (node (lf 132503030849705) (lf 136903761928345) (lf 208915598770268) (lf 138554572243056))) (node (node (lf 204823) (lf 8523341871) (lf 1144037465621381278) (lf 3440955)) (node (lf 14966595743) (lf 7969930299079227113608) (lf 1117020816129196200) (lf 3391859)) (node (lf 58827026554915) (lf 62128917192781) (lf 132507192058031) (lf 116561655005256)) (node (lf 12684927125) (lf 120960977551514) (lf 17114710238) (lf 12684927125))) (node (node (lf 119307817394325) (lf 11806208975238511067168) (lf 1013431976714764448) (lf 3457353)) (node (lf 106113677910173) (lf 1053962173398221003) (lf 1071986469458493610) (lf 3391869)) (node (lf 11611234469) (lf 5704933395) (lf 62129856913457) (lf 138552693194836)) (node (lf 66524816023593) (lf 68725718556701) (lf 3514795) (lf 66524816023593)))) (node (node (node (lf 1679533) (lf 172627486654490) (lf 9298154428528259072156) (lf 3227925)) (node (lf 4093911069) (lf 13758963909) (lf 1071984270166769830) (lf 3391835)) (node (lf 3154452519) (lf 8707854109071898132676) (lf 1135039063399415980) (lf 126454038577176)) (node (lf 16040452267) (lf 188021991850006) (lf 25233924152) (lf 2064508))) (node (node (lf 46730922074131) (lf 1135012671898615964) (lf 69825364451359) (lf 3457321)) (node (lf 2214846491) (lf 57729796874311) (lf 132506789404873) (lf 3539303)) (node (lf 97318121808009) (lf 13893198023) (lf 61030076833839) (lf 139649252048936)) (node (lf 132504104607917) (lf 1117012018828214424) (lf 16980476124) (lf 139654889193596))) (node (node (lf 1253401) (lf 140200686117039) (lf 1585320401457348688) (lf 3408193)) (node (lf 12819095703) (lf 8560262142083443753096) (lf 61030211084331) (lf 3539315)) (node (lf 129204361732267) (lf 114912858317001) (lf 131407411994831) (lf 128656283091016)) (node (lf 170428463513622) (lf 53332555817037) (lf 140203706269886) (lf 170428463513622))) (node (node (lf 7969822190145161576596) (lf 106115557171361) (lf 7181492323) (lf 3342667)) (node (lf 106113677893785) (lf 7315497035) (lf 68727060930667) (lf 3506557)) (node (lf 15906250925) (lf 1531274456545771588) (lf 13577312604388730732592) (lf 126458467762266)) (node (lf 12953526425) (lf 139103322218715) (lf 3227913) (lf 12953526425))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e743cb84a90f35 0x1dbc25487728f83 0x1f16254859a8f87 0x16723e3c04d071d) (w 0x7b43a747c98952 0x1f2e2cd859f0952 0x1b8a3e6c29109e5 0x1bea3e7c6d50e0a)) (q (w 0x1f4e2db87d18be6 0x183a3eac60f0051 0x401485e50de6 0x1f6609381290faf) (w 0x1f6e15a82ef0529 0xf423eec2550b9d 0x145401047df88a2 0x1b8c2cd45158a2e))) (q (q (w 0x191a3f1c5fb0fc3 0x1f9e37187e58e0a 0x1bc430047e983ba 0x1fae00080190bc2) (w 0x23f6c2f509f1 0x14a424645e18bc2 0x642f386028fdf 0xc2301c60f0bcf)) (q (w 0x82307c5650ac6 0x17ec34347f18812 0x114c22880308d0f 0x1a1e34386908fe7) (w 0xabc38d83b70eb1 0x1fde09181dc8feb 0x1af23fcc05703bd 0x1fee32686bd8da6)))) (q (q (q (w 0x1ff602d80590fb1 0x16fa3ffc5590bad 0x69401848018622 0x20162a584fa9007) (w 0xc2403c5550061 0x200a404c569068e 0xc3c4004347868e 0x200e11880209003)) (q (w 0x82405c3b50b55 0x1c1435b480d8632 0x18c43638642901f 0x204611a85c08c87) (w 0xde421b82b10735 0x205610085a89027 0x205e34a86e90e11 0xac41cd83350915))) (q (q (w 0x19e62fb86789033 0x1baa329c5fb0ca5 0x122a40dc6770da6 0xf842dd481d855a) (w 0x1b9c37486ce903f 0x208e38287029043 0x209e2e788258dc6 0x1a22414c2050b59)) (q (w 0x17dc347482b8df2 0x1a3e412859e8bef 0x167a416c2370041 0x1a242f8882f8dca) (w 0x20ce1fd83d29063 0xa3241ac2f507b1 0x17c435c48378382 0x17c437b85ba9073))))) (q (q (q (q (w 0x20ee37c86f68be3 0x20fe2dd883d8dca 0x1762420c4170b7d 0x82c2d448438aa6) (w 0x17d431f4845898a 0x18fe11385ba8beb 0x211e2ac83630b1d 0x1742424c1c10515)) (q (w 0x1732425c5fb0e06 0xccc2e6484d8a6e 0xcd42e7484f8736 0x133c41448518ba2) (w 0x1b9c374866090a7 0x18b6378862c90ab 0x197242bc5f30dcd 0x169a42cc6470e0a))) (q (q (w 0x14c4413485b8992 0x1acc314485d8f92 0x8242fc6ed0c53 0x8042d548618a36) (w 0x219619485cc90c7 0x1ab2433c4bd0b4d 0x68401845f38be6 0x173441186a890d3)) (q (w 0x21b62b385d690d7 0x1a2a437c42f0ba1 0x146443047d18fa2 0x21ce2a285cc90e3) (w 0x1aaa43ac2350b85 0xf22344c6890df2 0x118a43bc379084a 0x17bc30b487986b2)))) (q (q (q (w 0x70414145ef8052 0x1464010461783fa 0x21f60fe883690f7 0x219243fc1fd1091) (w 0xabc2454865864e 0x220e23f84a91103 0x21ee11e823b10f5 0xe6a442c7050d21)) (q (w 0x1ba434a46878d0e 0x221e40b839a8d2b 0x2226157842f10de 0x10bc445c24d0ba1) (w 0x223e2a685d6911b 0x16dc448c8230de9 0x17ec348839a9127 0x225e10385a8912b))) (q (q (w 0x127244cc2070b55 0x9342e7489b8232 0x227e41586e4913b 0x168a450c25510dd) (w 0xaa425248a3913e 0x229e2128460914b 0x19da454c1190949 0x215c2cd46778da6)) (q (w 0x1b942cd48ab8e12 0x22be0f6859e915b 0xa12458c1bb02a1 0xc7443048b38382) (w 0x155c40348618166 0x22d61d9847a900f 0x22de10481050105 0x22e62ac83610b21)))))) (q (q (q (q (q (w 0x1b23f8c40b0fe1 0x8dc3f8406d800a 0x170a45dc5bf0b82 0x1fc401088bd8472) (w 0x22fe45d851b0a32 0x1cca460c5570b21 0x230e3cd875b0972 0x126c2508557025d)) (q (w 0x8420a8522918b 0x8e441648c7863a 0x17ec38187dc905b 0x16ec465c6f51193) (w 0x170420c8870919b 0x146442048cf8b86 0x19ea420c8cf105a 0xb8c3f5467b8de2))) (q (q (w 0x185435286c885c7 0xe6a2a4c0290a92 0x178c2f046c9855e 0x178e3e986e68bc3) (w 0x623e9c42308f1 0x131c24d48d18c02 0x1f8e3f186b691a7 0x2356074824b04ed)) (q (w 0x13bc27482ff05c9 0x13be02b81e089d3 0xa246bc057073d 0x1bcc2f246038c06) (w 0x2366000863b0bcb 0x191e32387050c49 0x77a46dc4bd0b51 0x237e02b88dd8486)))) (q (q (q (w 0x1232470c1fb0b45 0xabc24748e38a76 0x239e1ac857e91cb 0x1732474c3590af1) (w 0x14ec24548eb885e 0x17e62fc866291db 0x170a331c0ef10f1 0x149c2e648ef87fe)) (q (w 0x165c3e785a091e3 0xb9433d86008f9f 0xdcc1c042e58032 0x23ce10285a88c03) (w 0x173247ac5270bad 0x109422f48f78a56 0x23ee1b9837e91f3 0xe7247ec1b10af5))) (q (q (w 0x221437148ff80ae 0x240e07784609203 0x1a442fd86a908c1 0x15c077839d0bf7) (w 0x1a1e34386008d23 0x1b9a482c2210b75 0x167c23085f38be6 0x1b5a373c1f901de)) (q (w 0x193a483c6930df2 0xe02484c6990d66 0x1ba435d48319062 0x192a485c7090d77) (w 0x2436384864b8dd2 0x243e126888b03ba 0x165c24688390dad 0xd6422f48398246))))) (q (q (q (q (w 0x244e091848c9223 0xb5a48ac5f30b35 0x149c2ec4917852e 0x12d448a89109233) (w 0x246e23f848a922b 0x20ec355491d8a52 0x24862f1859c923f 0x248e2db88910b99)) (q (w 0x212492c8910b75 0x1c143654927809a 0x15e4381c7030d97 0x24ae44286a89253) (w 0x16da496c37911fd 0x1acc358492f89fe 0x11842f985a28d63 0x149c2c745f381de))) (q (q (w 0x24bc41e859a9263 0xabc1cf4933896a 0x18463088028926b 0x24de0ef87fd03b9) (w 0x173249cc90903bd 0x14c4157893b910e 0x24fe44f837e927b 0x1b4c36849418b36)) (q (w 0x2516154839a9287 0x1b224a3c8250b39 0x251c2e8494986f2 0x252e41285cc928f) (w 0x122c4a6c6bd0d2d 0x2546157894f8736 0xa0a4a9c5530bad 0x199432849558412)))) (q (q (q (w 0x19d637486748ca3 0x1a2a4abc55d0bad 0x1f441bf468b8dd2 0x6c42bf47d18b6e) (w 0x256602e80828aff 0x256e2cb89070735 0x18324aec0b510e1 0x241c47f460d8de2)) (q (w 0x2ac1eb49078b2e 0x258612f803092bf 0x176c4b1c2610061 0x6dc2ad859092cb) (w 0x1b5e36b859692cf 0x23ca4b4c6f906ea 0x90c0ee496b8996 0x98a4b7c1e912db))) (q (q (w 0xc5c1b64971846a 0x25d6113874c92e7 0x14a425584ff0af1 0x1054010497786b2) (w 0x105c01049798826 0x110c2e8497b8832 0x11824bfc25d12fb 0x1ab41f985bb013e)) (q (w 0x24041d049818df6 0x260e25782af0b36 0x996133802b04c9 0x82133c93911ad) (w 0xf440c180ab1002 0x10142e1898587a6 0x7400d8520930f 0x19b6378866c9313))))))) (q (q (q (q (q (q (w 0x147628e801f0a3d 0x147e014860d0bf9 0x16e42fec83b0d99 0xdac2c8498b8af6) (w 0x263e1bc8768931b 0x15e435bc6cb0d6d 0x264600781508d97 0x264e06880a70211)) (q (w 0xc24cac62500d5 0x14ec2e649978692 0x49c240848c9333 0x267606b81089337) (w 0x1bde37c86f70b71 0x16da4cfc81711fd 0xedc04149a187c2 0x2c03d49a38016))) (q (q (w 0x133c1db85b0934b 0x19a63708668934f 0x822f2c5e50001 0xa1c0bf831d0166) (w 0x1b4c35749a9850a 0x24a447546d18da2 0xc5c2c846d386b2 0xf843b449298b16)) (q (w 0x26b627f85b89357 0x182600c86a50c11 0x26be12e84350ba1 0x63e0c8818f03b9) (w 0xa248dc2af1235 0x144c010460d8c1a 0x21842e149b18a22 0x153c01848618b82)))) (q (q (q (w 0x1bdc37249b38aa2 0x26d605382868def 0xc2360c6f90d81 0x2c04249b781fa) (w 0x1bec42b859e9373 0x1bde37b859e9377 0x26f62c5833d0b25 0xefa4dfc50f0b81)) (q (w 0x270623c8473020a 0x71a4e1c00b0105 0x83c4d141c782ea 0x269e10789a69347) (w 0x2441c5291105 0x17ac00045e98bd2 0x62f680008bd7 0x622f6c6070031))) (q (q (w 0x182c00c46058c0a 0x181e30980288033 0xea014c6150051 0x186401d460b8c36) (w 0x184e36d85968077 0x165a30ac6d50b2d 0x1b742cb46198db2 0x165e36f85968c37)) (q (w 0x18aa34cc6b30d31 0x199432c462b8cca 0x182e332860a8cb3 0x1852332c7050d39) (w 0x1be432a46158e0a 0x1a7637c869e8cab 0xea34fc6f90dad 0x1ba430c403b8dd2))))) (q (q (q (q (w 0x190637886408c33 0x17fa33ec6f30cf9 0x1b8430f45ff8dc2 0x18e637086388c3f) (w 0x17aa2f4c6e10bd1 0x1b1c2f645eb8d8e 0x181e36386068bdb 0x188a014c6a50051)) (q (w 0x196c00046238cb6 0x6632d80188003 0x220e3c193038d 0x7a4091813511fe) (w 0x77442c82728013 0x196e12181e90246 0x5ee279817b09f5 0x9ca352c2f50529))) (q (q (w 0x1832359c24303d2 0x5ec01046c78182 0x149236ac3cf080e 0x78236bc4f302f6) (w 0xe5e34f848f072e 0x1b5a36cc01d0129 0x13d236dc2910546 0x100c36a46dd82ea)) (q (w 0x1b7e02b87188dab 0x1e24370c3e10ef9 0x1bc627f87988dd3 0x1bce0f481eb0e21) (w 0x1e7237cc11703b1 0x38402e4705896e 0x271615282d68e33 0x115a4e3c90903c1)))) (q (q (q (w 0xd242b789c98056 0x273612a85d09397 0x252378c6f10f35 0x14a427349cf81ba) (w 0x238e23f88e289cf 0x1c8c38f89770e29 0xd141a0829493a3 0x13ec0bd816093a7)) (q (w 0x275e017834113ab 0x4de0fd8005026d 0x27660f981f10e21 0x180a4edc0570741) (w 0x9ca4eec35706a2 0xb724efc243044e 0x13da4f0c33b068a 0x10943c349e382be))) (q (q (w 0x10e43bd47878f2a 0x1d223c3c787085e 0x19f417347958492 0x10943c4467d8faa) (w 0x1da24f3c77d13cb 0x18da4f4c76b084a 0x27b607889eb8bda 0x27344f7c69f0e0d)) (q (w 0x27ce11c851493e3 0x18ba4fac5bf0b86 0x8342d549f78bd2 0xa6c000866a93f3) (w 0x196e0d8865a8003 0x17024fdc4250ef9 0x106420b8515105a 0x130c2d349fd93ea)))))) (q (q (q (q (q (w 0x280630f860493ff 0x1faa4fcc3af13f1 0x95c3014a03811e 0x9540ef4a0584b2) (w 0x16c610685b0940f 0x1c3a504c34f0c05 0x24ac4884a0b8bf2 0x114311866a941b)) (q (w 0x21ac48846238536 0x1ac422f486b8a62 0x1b8a508c6ed141f 0x48c4714895912a) (w 0x199e33686669427 0xf7c50ac35308bd 0x252e4a5859c87bf 0x15e250bc4bb0eb5))) (q (q (w 0x145250cc3590a56 0x10662e085c30832 0x251e12481f7128d 0x179a50dc5310fb9) (w 0x1f721f7c3ef07d6 0x12043eb4a1d8a56 0x84148895e943f 0x60c20283910636)) (q (w 0x28864e783d692bf 0x2d40108a239002 0x16fc0c1898712be 0x17024afc4050b86) (w 0x26142df49878a2a 0x20b2512c5c3130b 0xb1a11cc2391446 0x35c1444a23800a)))) (q (q (q (w 0x28a602b8710944f 0x1a32515c3730739 0xedc4ff468d9286 0x22f620588bc945b) (w 0x28be3cd852b0f31 0x190e048864302b9 0x117a518c5310e95 0x90c3aa4a3390ca)) (q (w 0x22f428a88ba946b 0x31c3178090946f 0xddc2f2462f8bd2 0x28e62178a2a86ef) (w 0x10142e182391449 0x28ce2198a328473 0x28ee220888710e5 0x184a427c441109d))) (q (q (w 0x13940ae4a3d8d7a 0x28fe31688d089cb 0xe72520c0c308c1 0x1432521c37b006e) (w 0x118a304c6090d86 0x28cc43283f113da 0xd3c23146c38866 0x29160df859290cb)) (q (w 0x1b0e2f386c30fa9 0x291e019837b0739 0x118250ac3f11429 0x16aa524c6ff0d62) (w 0x17b43514a4b875e 0x1403543f987f2 0x31c01b80908d47 0x3c43068632949b))))) (q (q (q (q (w 0x29460598084949f 0x3c24d5c3ed1355 0x9d2529c6370182 0xdb252ac22701de) (w 0x1fa42ce4a57861a 0x180a3f4c4b10246 0x117c5198229060a 0x95c12c85bb0b6e)) (q (w 0x92452a4a598ba2 0x96412b87d494b7 0x16e40b5821894bb 0xd14018416b8452) (w 0x29860a984f494bf 0xf5a531c6550cbd 0x4644524a6581ba 0x299e04583c8914b))) (q (q (w 0x29a62af85610061 0x29ae1aa85010af1 0x118a536c2550ff1 0x29be1ac89110142) (w 0x304078835713d5 0x299a4f5c46108be 0x19040ae4a6787c6 0x190653283d082bb)) (q (w 0xe6a19cc33906e1 0x14c43cb4a6586e6 0x29ce488875a94e3 0xe324a2c3731289) (w 0xc242bc4a75880a 0x17e435a435786ae 0x29de2ff86048d6b 0x476240811d0919)))) (q (q (q (w 0x29e60fa80ef04ed 0x16e253dc91f0b6d 0x181253ec2290a16 0x16ea14ec29d0cd2) (w 0x2a061f98a7f8456 0x23441f885090b6d 0x296a541ca7d1502 0x16541cd41f583ea)) (q (w 0x2a161578a5b8916 0xd6e1ad80190d09 0x170a543c47f0d3d 0x8dc4bc4a89881e) (w 0xb0211bc9f5130e 0x14e42e74a8b8532 0x105411b4a8d84ae 0xe9c2d5423793ea))) (q (q (w 0x23dc29887a2951f 0x1a545424a918b9a 0xfec1c64a938d76 0x169c166836e952b) (w 0x11f423b833b0626 0x11da54bc40f0726 0x6ac1394a99820a 0x2a762fb861a9537)) (q (w 0x225232cc6590e01 0xfa45024a9f86e6 0x137c2e74aa187ce 0x18ac34d4aa38432) (w 0x1c245514aa580d6 0xaac49d46578cae 0x6fc2c7493b8a6e 0x2a9e1b480209547)))))))) (q (q (q (q (q (q (q (w 0x11f2554c3750791 0x10e43be4aab86d2 0x2abe21e85cc955b 0x2712558c59d0f39) (w 0x12724e2c02114be 0x11fc3f74a5f8a96 0x77c0c681e08fdf 0xcc406787d49567)) (q (w 0x2a5a55bc5e7156b 0x41a058c0b1016a 0x11f413f8a9781ae 0x2c4010831708e6) (w 0x103c2df85c30306 0x8b4181835a8163 0x9fe2dc85b7045e 0x2ae60d884b70af9))) (q (q (w 0x20862bc88210b39 0x1ca255dc2270cb5 0x10b44ed4abd80ae 0x2b061b5847c957f) (w 0x16fc11d823d1019 0x8f4010480d8b82 0xac43eb4ac38476 0x2b1e26482de958b)) (q (w 0x4d4035826f03c5 0x1a6c2fa862b0ca2 0x12cc00288d70d2e 0x9be0918057055e) (w 0x148a315c94d091d 0x17a2564c01d0036 0x2b2e09181e100b2 0x9d2566c0d70215)))) (q (q (q (w 0x36c1314acf8d6a 0x2b4e2af89d495a3 0x1bd256ac47f129d 0x133c2d64ad78c2a) (w 0x29ee53d891095b3 0xb7a344c68908c1 0x1b2219cc2db0672 0x42a56dc373141a)) (q (w 0x2b76042808101a6 0x235a56fc2af1239 0x6c43594ae18d32 0x2b96298898a95c7) (w 0x1ea573c20f0b55 0x11343ff4ae981be 0x2bb612681dc95d7 0x2bbe12d818f0b9d))) (q (q (w 0x176a578c4251221 0x110449d4af38892 0x29405186009277 0x28404e860095eb) (w 0x23ea57bcaf504ea 0x9ca57cc3010606 0xe0257dc277013e 0x6640e24afd86ea)) (q (w 0x14a423f883895ff 0x2c0630a86e29073 0x235a581c44f0bb5 0x16c1ce4b05855e) (w 0x29062188a40960f 0x782570cae10c9d 0xfd42db4b098ca2 0x2c36480839e9617))))) (q (q (q (q (w 0x9740ef80cd0ba1 0x2c462a0860c961f 0x2c4e11083db0b75 0x16ba58ac12f0949) (w 0x242447f4b178992 0x2c6e41e88ae9633 0x17258ec4c50b59 0xaac1cd40d381a6)) (q (w 0x215413a4b1f8882 0x16c0ef48558b3e 0x2c8e198848a9643 0x4aa53bca77000d) (w 0xd642be48d991b2 0xf941c04b258362 0xf942dd4b2786ea 0x1194193835c9653))) (q (q (w 0x6340c582729657 0x2cb641d865e8317 0x1742597c94d073d 0x177a062c0c3018a) (w 0x13ca598c56308a2 0xfb447d4b338692 0xde4212839c966b 0x2ce621c85d0966f)) (q (w 0xe7259dc3630b11 0x14ec2e74b3d8872 0x2cf61bc8b3c967f 0xe6a5a0c44110e5) (w 0xabc5a1c379084a 0x2d1e21c88f6968b 0x16ba5a4c55d0bb1 0xec458b4b4b8996)))) (q (q (q (w 0xe0e44f8382969b 0x169a44fc3b113fd 0x19a5a7c4c90762 0xcc41ce406780ae) (w 0x152c24f4331873e 0x2d460598108893f 0x2d4e11a80b30b85 0x2525aac17702c1)) (q (w 0x3bc42a4b578156 0x5e40b04b5983f2 0x2d76580859a96b7 0x180a5afc4390b99) (w 0x15c38f4b61835e 0x2d8e0ee81df0246 0x1f740ee85271151 0x130429248a984aa))) (q (q (w 0x126c252812f16cb 0x27564ea83110526 0x21525b3c96d0ea5 0x11764dd85bb08ba) (w 0x176242ac1c10b25 0x176a5b4c56904be 0x4b424e4b6b84c2 0xdac1d2847296db)) (q (w 0x145411e85c296df 0xc7405c802096e3 0x2dd600682d896e7 0x296e407888514b5) (w 0x16ec284822b11a1 0x13144144b778b6e 0x1acc531821896f3 0x2dc02846b38486)))))) (q (q (q (q (q (w 0x2dee0e0858a94c7 0x2df616e828f05bd 0x173a5bfc04d0719 0xfb44974b819216) (w 0x1af438588ea9707 0x1f4627f87d0970b 0x220a2f1c3ed0bc5 0x88413947e38fc6)) (q (w 0x15d627e85750b8e 0x2542441c16f04e5 0x23c24a8c4ab08fe 0x12d42cd48f19046) (w 0x2e2617a83d0970f 0x15e25c5c24d0ff1 0x9ca193c327066a 0x89c2dc4335845a))) (q (q (w 0x2214411884e971b 0x17bc3538444909f 0xb8427e84f2888b 0x2d82353c3c70b6e) (w 0xa641bf4b618356 0x17e413c4b8f87ea 0x167c37b86ef02de 0xfdc2dd4279845a)) (q (w 0xdcc4a04b91845e 0x1744065839c9283 0xfa41f385e69727 0xde421c86c8972b) (w 0x2e661d48926972f 0x276a050c0a104e9 0x2e6e21787f91212 0x16fa5cec3ed0c7d)))) (q (q (q (w 0x10a44454b9f8a1e 0x219621988649743 0x2e8e185830508c9 0x2b1e563828f05b9) (w 0x173a5d2c3ed0b6d 0xac455f4925924a 0x1344dc4abf8c1a 0x2cda5d3c203075a)) (q (w 0x1afa5d4c59b1202 0x10cc43946bf9612 0x2eae1138ae29613 0x16da50cc4b91431) (w 0x205c4374bad9376 0x10bc47b4baf8742 0x2ece1f0863e9763 0x5825dac25503b9))) (q (q (w 0x15742524bb78336 0x2b7e2558ade9773 0x4da476c47f11d9 0xd244eb41378976) (w 0x7e60fc85f293af 0x25422f9c4af0fc5 0x7a413747e38a52 0x25460f58b8a84df)) (q (w 0xc241cc4ad1071 0x2c0a74b8b8346 0x2ef600581509777 0x17625dfc1a50ad5) (w 0x158c2eb4bc18aca 0xac432889369787 0x2f161b9895b0b2e 0x10825e3ca3d1239))))) (q (q (q (q (w 0xf641e880ad0632 0xc341b84bc98522 0xc542104bcb866e 0xf641e880ad179b) (w 0xf943bd4bcf9796 0xc24d5c9ab0ed6 0x90c52a4bd18aca 0x6c2104bd383d6)) (q (w 0xf44056809497ab 0x2b5c2db4bd787b2 0x22444454bd986e6 0xc25eecb8d17b7) (w 0x22445c64bdf888e 0x26c42c74be1913a 0x70a5f1c46d0206 0xdbc2394be582ea))) (q (q (w 0x2fa612a81e497cf 0x295a49cc2551271 0x50c0064beb866e 0x9844b04143958e) (w 0x2fb62668592958f 0x23440c5810f02b9 0x864185809b09fe 0x2e3453e81dd0436)) (q (w 0x195441d82270c7e 0x17e437187e50dca 0x41423d409b8dde 0x8b40d7827282bb) (w 0x2bee0d48afa8317 0xc25f7c4cd1775 0x179a5f8c1a501c6 0xf942db4bf38146)))) (q (q (q (w 0x2fde06c809497eb 0x182a5fcc5690bbd 0x179c2f280410112 0x2b7c4a683a08083) (w 0x82c5a54089855e 0x48c259848e8c17 0x1c2c29888ea929b 0x5cc2f34b4b8d7a)) (q (w 0x16ec2db87d515f2 0x2d042a3845f1302 0x10bc47583ed135e 0x16fa5fdc7090d5a) (w 0x2b0c4c34b7196e2 0x5825fec4090816 0x7b449b4bff833a 0x67c0b04c018486))) (q (q (w 0x820b0c4f909e6 0x4ba208c40d0822 0x300e250849b0346 0xab6156834f0589) (w 0x166a1a7c5fd0af1 0xbac1e845fd8f82 0x13d2602c0210fe2 0x90c04d4c078a2a)) (q (w 0xedc0064c09915e 0x302e26182d905aa 0x303602481ff0df1 0x762607cb2d1719) (w 0x8fa608c1830302 0x1a3c59c423f8172 0x26e04d859c9827 0x11dc23d831506dd))))))) (q (q (q (q (q (q (w 0x26e0f6809a86df 0x1d3a60ac1230f15 0xe4260bc7b9049a 0x176a60cc31b063a) (w 0x114c0184c1b8846 0x1f2658087c8983b 0x307e02680b30719 0x308620384030041)) (q (w 0x1efa611c857115d 0x128a612c7851672 0x309e25f85550572 0x30a61b98b010b3d) (w 0x30ae3c883dd0f05 0x30b639984b10f2d 0x2bb60f4811b15d9 0x1522441c1731105))) (q (q (w 0x256a617c5cf10a2 0x15a42ec4c31855e 0x1f2623f87c89867 0x1764071844d12c1) (w 0x90c04d49618bae 0x30d600682d68137 0xc4581c2611605 0x25842ad8559186f)) (q (w 0x30ee2ac80309873 0x18343ea8b9516ed 0x29f42e88851087e 0x208c54686e51076) (w 0x18345bb4b958dc6 0x2a8612c8a7d1542 0x2e545508537155d 0x1b8c41d8823151a)))) (q (q (q (w 0x21ec2df4aa18dca 0x6c453c4aaf8b86 0x30f641d881e972b 0x2b0a61fc4c30b51) (w 0x17042df8c41882e 0x216e1d5885a9887 0x21ee467887b1885 0x2a5e23e8a9708e5)) (q (w 0x31160f981ed0e25 0x225c44c83b709a9 0x31260bd8bb6988f 0x200a625c64b126d) (w 0xf941e648038466 0xdcc586859a989b 0x313e13085d8961b 0x2c42545caf91515))) (q (q (w 0x14c456a4b118a86 0x1db43cb87a106ea 0x2b563cc879b0efa 0xe32628c37312b5) (w 0x712629c3a90822 0x217c034417d82fa 0x1a60fd80050b46 0x30ea42fc83b1341)) (q (w 0x30f432f4c3b8ab6 0x42261ec22714aa 0x6c44c54c558466 0x315e17a81609317) (w 0x164262cc5530bb9 0x5fc0e14c5b869a 0x2fc262ec5910b12 0x65c2c74bf18692))))) (q (q (q (q (w 0x318618782f698bf 0x1762631cc2d0b45 0x196410d4c658ab6 0x1cc425b878e8cb3) (w 0x285e50b873298cf 0x280a634c29105b1 0xf6c2ba4a038116 0x31ae33286e28aeb)) (q (w 0x29de07680ef14ed 0x177a636c11503b1 0xdac45a4c6f8aba 0xb641868294916b) (w 0xa441eb4c71853e 0x8ec28d85c098e7 0x704260814e98eb 0x2f1e23f8bc698ef))) (q (q (w 0x31e6090853f0919 0x39c23080cd00d5 0x94412987d481cf 0x1ea41f2877e98f7) (w 0x31fe06c805c98fb 0x2dba640c31d09e5 0xc0c1fc4c8387f6 0x32161f687468607)) (q (w 0x1e22643c3ed0fa1 0x10bc3c44c8987da 0x1742646c7a11917 0x1e843ce8c8f9156) (w 0x324e21787909923 0x1ebc3ba8c870f21 0x11fc3cb4c878f6a 0xabc3b04c958f32)))) (q (q (q (w 0x27443904c978f4a 0x2ec45058b9493a3 0x1e2c39a87a30e3e 0x1e3a5d8c7ab0e96) (w 0x1e2a64cc7b9085e 0x10bc3c94c9b885e 0x2b7c3ad4c9d8f7e 0x1c2435d87990f2e)) (q (w 0x2a463cd87a11522 0x215c64fc59b0f39 0x1e5a650c5cf0e12 0x3284651c7990a76) (w 0x329665185ce9943 0x3242650cca10f41 0xabc4764ca78846 0x32a63cc87970eb6))) (q (q (w 0x32b63848cab8d76 0x1742657c7a10ba2 0x32243b64cb18e12 0x1cc2659c5b71913) (w 0x11fc3b74c15982a 0xdcc3b94cb58ee2 0x32e623f848c996f 0x25da1c1c3830b35)) (q (w 0xe3235bcadf0d6e 0x23943b34977859e 0x2a404a48e58f56 0x38c06d83d49977) (w 0x1e6c11389ac997b 0x20ec3cc879f0e92 0x32642988c9a997f 0x284a660c5d10b9e)))))) (q (q (q (q (q (w 0x1e5c3cc8b3f1216 0x33163d08cc38e66 0x31142ce4cc7899e 0x332e378879e9993) (w 0x1d220faca0b03e9 0x36c1e94ccd8362 0x15c0444ccf81c6 0xb3418982a68113)) (q (w 0x1b6636c82a699a3 0x334e37188231949 0x32ca66ac6f10b71 0x335e41d879f0de2) (w 0x65c0d28cd10b1d 0x1eec1b98c8699b3 0x335c3724c878eea 0xa5c2538c870b36))) (q (q (w 0x1e5c5e2876c99af 0x32545e2c5ab03ce 0x9042248cd70986 0xac36c82cf0846) (w 0x336e14784a499af 0x129c65081a1034a 0x130c6634ca18482 0x129c66c8cd71942)) (q (w 0xf5c36c83d10482 0x32862df802b0522 0x3142663cb570b8d 0x1f7c0184cd7855e) (w 0xa4465e82690522 0x215c55847df9942 0x2ac63d085d10e12 0x2c52650c1230fdd)))) (q (q (q (w 0xa441e84cd9898a 0xb34189836c99bb 0x1e5c044871c99bf 0x2263cd875b0f32) (w 0x1294268838d075e 0x65c2c7828f0542 0x337c01880db1976 0x11442ea844910d2)) (q (w 0x31cc06d8cdd0846 0x32a43d04ce18fbe 0x1e742cd86eb0d7a 0x1c740fa888a99c7) (w 0x1d243d087330f12 0xe3465d8c7283eb 0x339e0f38ab099cb 0x115a674c52b12e9))) (q (q (w 0x33841324ceb805e 0xb3466d8cae84cb 0x65c66e858f0846 0x129c13481a50342) (w 0x32be6708ccf0482 0x333c66dcceb04d1 0x454151802099d7 0xe34007804f028e)) (q (w 0x7340a34ced96fe 0xea4235800f051a 0x108c26c8ce719da 0x3392673c2a1094e) (w 0x33746758ce7074e 0x32bc13481a1032e 0x333c1208ce104ca 0xbc13142658fbe))))) (q (q (q (q (w 0x1d2c56f874e8fbf 0x13fc3dc4caf8e82 0x32843984ccf8f66 0x32863c7878b0f1a) (w 0xfb43b889ad0ee5 0x284c39e4ce18b76 0x13ca672c7b10f52 0x275c1e84ce7834a)) (q (w 0xa4465e8ce70062 0x33b60f9871c99d7 0x582132cceb04c9 0x33ae1eb80950036) (w 0x252677c1ed0b39 0x1e7a678c0ad01b6 0x1b94679c83b0b6e 0x332c6438cc919eb))) (q (q (w 0x32542c7807d178a 0x97c02e80b70166 0xc421084a5032e 0x1754228844910d2) (w 0x129c1ec842301c6 0x2f1667883db0482 0x1bd44118ca50f41 0xf62643cccb0b6e)) (q (w 0x9941488ca599e2 0x130c643879e99ef 0x2f1467b8ca70992 0xf6c1208297094e) (w 0xb3c668828f0522 0x99418c82a705a2 0x1db44a0879c978b 0x33e656185c0990f)))) (q (q (q (w 0x2f1267dc02f04d1 0x2f16132831919f2 0xf6267cc1a50bad 0x33ca67ec0db0522) (w 0x33fe4568cf39996 0x129464a4d018f3a 0x65c2c78d009a07 0x11442ea80e30062)) (q (w 0x129410284d49a0b 0x16ac0cb858f0542 0x21a466f8d050062 0x38c2ea8451051e) (w 0xfec1ed84a719ee 0x9945e28405070a 0x317e0d28c5e9a0b 0x341467b80e319b5))) (q (q (w 0x2f161328bc507f6 0x1bec66dc63f0e91 0x339c4cb87cc9a0b 0x2f1467b80e3079e) (w 0x228c47d426584ca 0x1ea456f87b69147 0x33ea4cbc7b10eca 0x10040104bc5805a)) (q (w 0x329617a8ca499cf 0x7623f4c1f10fd1 0x17542794cf780a2 0x21645ca4cfb879e) (w 0x13cc1a4856e9a0f 0x38c67e4d09879e 0x342e08a818499fb 0x321a648cc8b1921))))))))) (q (q (q (q (q (q (q (q (w 0xf6c686c297094e 0x6740cb81849a1f 0xd2e223834a9a23 0x344e3d2853b0f59) (w 0x344c298852b0f45 0x345612187489a27 0x1e743b68c891281 0xf442248d178f3e)) (q (w 0x31940184d198522 0x347663287f29a37 0x156c68fc1b90b1d 0x348e124874c9a43) (w 0x166c37586bd1951 0xb3c16684729a4b 0x2140698080859b 0x349e12a8ab081a7))) (q (q (w 0x1b8c4118ca30b99 0x1742694c79d0b36 0x1b8c4118d2b8f2a 0x1672696c79d0b36) (w 0x2dfc4ec4d2f93b2 0xea44ec4d319a4e 0x34c63ce8d271a62 0x2ac268fc5571a3d)) (q (w 0x6e40184ab18f2a 0x2ac40f381d89a67 0x37606e8cba9563 0x33163d087951989) (w 0xf5a69ac2650bb5 0x1d1a69bc3d101ba 0x2b0269cc75511d6 0x30cc3f94d3b81fa)))) (q (q (q (w 0xe342298cba9a7b 0x2f7a69fccdd18e6 0x3741c64bdf8896 0x34626a0ccdd18e6) (w 0x4b42524d19852e 0x26c3a44d438ad2 0x1f743df4d458f36 0x278e2b289e29a8f)) (q (w 0x13e26a4c7dd0f41 0x1e2a27cc4f3033e 0x90c3a14d4b87da 0x353e1b988fe9a9b) (w 0x1cca6a8c0591589 0x354e2bd8ccd999a 0x264a6aac2430e9d 0x264e14282890412))) (q (q (w 0x1d5a6abc0ff00f9 0x25326acc76f0d92 0x2ac4da4d5b855e 0x15f40b78578936b) (w 0x357647f872082df 0x1d626afc8ff0e3d 0x1d526b0c78b1102 0x28c43a7409b8136)) (q (w 0x2cce1798b329463 0x51614381450511 0x34e26b1c0a70129 0xdcc3bc4d65913a) (w 0x36606c83d49acf 0x1efc3aa8ccf1719 0x324e64987bc999f 0x1d2a06cc0e101b1))))) (q (q (q (q (w 0x1af44724d698492 0x1ee404d87be91cb 0x206c511409b8f7a 0x348c29d8d689037) (w 0x23943094a238ba2 0x1cfc6b3812308fe 0x1732472c7b30f56 0x1d3a518c88b1462)) (q (w 0x48c4b74d238c7e 0x2f6e5ed863e92df 0x35ae1eb86410129 0x1e3a6a5cd4b0f51) (w 0x15ea6b6c7b707da 0xfb43cf4d6f8d9a 0x35ce121874a9ae3 0x1ccc55dcabb0e91))) (q (q (w 0x35de1da88629aeb 0x34da5cdc1ef1735 0x9546614d798522 0x35ee69b838c9987) (w 0x2a463d08c8b1521 0x1e624e4c02f1391 0x13e42b74a199432 0x33cc6b7456f89e6)) (q (w 0x1e6464485290362 0x1e7c3cd87330e92 0x1c7a6b7cccb0f2e 0x35b43b94d7d81de) (w 0x1e946b48bb09aff 0xd242524bb18f56 0x344c2e64d81868a 0x32a45a587889b07)))) (q (q (q (w 0x33aa5a5c79b0f42 0xd242c74ca98c82 0x32242dd4ceb8676 0xc40978d809b0b) (w 0x163c0ca84a49b0f 0xc40e18cea9b13 0x36361b986c89b17 0x34a63d084231a51)) (q (w 0xa126c7cd4f0e25 0x350c26c4d9183fa 0x66c0cf84a49b27 0x288e51185cc9b2b) (w 0x1c246ab88571a5d 0x349a697c9cd18fe 0xa1c25387a103ce 0x288a6abc4231a4f))) (q (q (w 0x129c3d0879d1156 0x108c69848ab8846 0x155c66f8d889a63 0x1e846988d8b005e) (w 0x129c15388ab0982 0x355c00d801d051e 0xf5c5ab89cf014e 0x99414886411952)) (q (w 0x1e8408b8ab08aaf 0x129c6ab8557099a 0x19045ab8d370846 0xf5c4e780a70036) (w 0x1e722abc2650522 0xb3c16887a11a5e 0x108c253814509b2 0x5164e780a716ae)))))) (q (q (q (q (q (w 0x108c2538d2d0f41 0x19041328557028a 0x51614883d71a6e 0x1ec0f38d1503b9) (w 0x1b8c3f28d410782 0x1e7400884a70b36 0x135c252811918fe 0x4ec09e81d885a3)) (q (w 0xa9c16881b7034e 0xa8468b413d8ab6 0xa5c2538d21027a 0x2d5c69b828f04ca) (w 0x6c0b180a7003a 0xc465483d7139e 0x114466f82910c82 0x1c5a09ec1450892))) (q (q (w 0xa8468c416389de 0xc409e8c3309a2 0x129c320814508a2 0x329a09ec29104ca) (w 0x331a0a2c7a10f2a 0x4f4168c3d70c82 0x1e54648413d8522 0xa4409e83d089df)) (q (w 0x1db466b8796827b 0x1b641eb45578eb6 0x22ae4da89ce8db3 0x26d66bd85a507ae) (w 0x26d4153801d1441 0x1c2451149b58992 0x3474510c7a11956 0x12f42648423094e)))) (q (q (q (w 0xa4409e8ca9136a 0xe9c43149b584ca 0x33946658cb29563 0x1c2438386bb1076) (w 0x33643d084a71b06 0x14ac3cd4c91851e 0x32ae2628a90994f 0x253c659c2af0eb5)) (q (w 0x32be657874c929f 0x169400d8cab0df1 0x34dc6a089cf16ae 0x15b2655c3d70c82) (w 0xa846554cc78692 0x155a66bcbdf0522 0x324426784c5192a 0x108c5ef8cc719ae))) (q (q (w 0x32ac1d38d408aaf 0x11f2655c2910542 0x273c45580a70b4a 0x1b6601586d89157) (w 0x129c1eb88ab1989 0x334436c84cf0986 0x115c65585570522 0x9942ab802f0056)) (q (w 0x26d41488ca9027a 0xebc61980888aaf 0x7421182a71a7e 0x176236ccc73139e) (w 0x35bc455c28915fe 0x1b6415084cf0986 0x2d5c018801b014e 0x31cc2288453139e))))) (q (q (q (q (w 0x994253855715e6 0x26d41488ca9027a 0x155e1d38476827b 0x1ddc157842f18a1) (w 0x1b663b287a90f26 0xf424daccd909a9 0x4f614882d1027a 0x1c243b18a930f4d)) (q (w 0x18fa168c9cd1296 0xb443de87551636 0x1eec4a587be85a3 0x7640f382d185a2) (w 0x994253854b0512 0x1f34293842307b6 0x5e4150838901ae 0x1fb4610817702ea))) (q (q (w 0x2ccc0188453080a 0x2a4e09e83cf09f2 0x1d8c3da86b11221 0x27344a5870d0f22) (w 0xa240ec809b03ce 0x5e40ba81771526 0xa841c48c21080a 0x108c1ed8265094e)) (q (w 0x2f7c3e685270fda 0x2ccc018845301ae 0x26e09e83cf09f2 0x6c0bc85c10841) (w 0x13e45ef809b02c2 0x4f41e783190fda 0xbc1a48b148137 0x200c69380d708ae)))) (q (q (q (w 0x129c69481450982 0x1c9a0a2c28f0846 0x336c3c9875303f2 0x1e742cd86e51076) (w 0x4540ec820302c3 0x5820fcc4a709ae 0x7e4260801100fa 0x1fc0b041f9894e)) (q (w 0x2b3438c81f90392 0x11443f98cdf1a42 0xf6c13284a7028a 0xe1415084230632) (w 0xfec6108389080e 0x340404d813d080a 0x4f41ed84a7080a 0x343c09e409b8136))) (q (q (w 0x2f6c3a3409b8136 0x35f43a541458f26 0x1d020b0ca8508c2 0x726396875d12de) (w 0x1ac40e481610289 0x1c3432586950d76 0x1e840b0cd650e12 0x38406b807d0512)) (q (w 0x149c2c1817908ae 0x129c3e687ed1666 0x12f421183db04ca 0xe241c284cb0022) (w 0xa9c1fd84051842 0x4f404d83190992 0x7e44318a2083f3 0xe1425e8423094e))))))) (q (q (q (q (q (q (w 0x26c18c84c9054e 0x7e61328d1d027a 0x1e846c18cf30e0d 0x2f7c15384f90986) (w 0x108c18c83db07f6 0x7e404d813d079e 0x28865a587968e33 0x7e425389cb0f9a)) (q (w 0x1eda549c7190542 0x5140fa87651222 0x1e846b2870d0d62 0x35c03e8289028b) (w 0x5e40ba845701c2 0x1f343f68b330a4e 0x7e421183db04ca 0x13140088389070a))) (q (q (w 0x3084150809b1526 0x3362566c719027a 0x26c5498acd198e 0x1c644e4828f03f2) (w 0x272c6848c909527 0x2a4c15384cf0986 0x108c18c87191392 0x20340fc809b027a)) (q (w 0x2036488879a8e33 0x33cc355875b0f12 0xa8401889e30846 0x99457983cf07b6) (w 0x4f4610845308a2 0x35ba4e5c1f90e32 0x130c01888ab09f2 0x2cc05c82a7099e)))) (q (q (q (w 0x129c4e584210036 0x7e409e83cf0632 0x1144132809b15e6 0x2a7204dc71908a6) (w 0x32543b688fb06e6 0x17040bc87ed1a7a 0x1c6404d87f1080a 0x4f41ed8265052e)) (q (w 0x1d6c50c87888137 0xc6415340b98e66 0x1c6626482a683f3 0x264a455c4c3054d) (w 0x338c0df87ed02f2 0xa4415083d909ae 0x308404d8265094e 0x34e24c9c13d07f6))) (q (q (w 0x20ec4118d470c7e 0x324c66486e50dc6 0x7640f3820305a2 0x1fb4293817902ee) (w 0xa8426b8ce30f9a 0xe241ed84a71326 0x4f420283fb1842 0x5dc15084d082ef)) (q (w 0x5dc04d8d3482ef 0x1bd4329821c82ef 0x89c69c42d18b76 0x1c1c41d8cda8ca7) (w 0xb4616886531327 0x1e4c3df842f02c1 0x344144807d05a2 0x54c0bc803117ee))))) (q (q (q (q (w 0x13e4293854f0b06 0x99425387cd0fda 0xe24203838507b6 0x441fd84051842) (w 0xf64043813d0996 0x5dc26482910136 0x13e666187a082c3 0x5dc26584a702c2)) (q (w 0xb42b78a2082c3 0xa4415083d9012a 0xfec0b08407094e 0x9942ed809b027a) (w 0x48c39741618136 0x1dac1ac875682ef 0x160e12a8a348a9f 0x194e09e81611a1d))) (q (q (w 0x100404a80d108f5 0xa4404d8bc907b2 0xc6415382cf19a2 0x13e24e5c161027a) (w 0x129c04a802d0ade 0x1c6414883d90816 0x4f418c82a7099e 0x272c329809b02c2)) (q (w 0x58604d82650bb6 0x13bc4018c8b1a4d 0x129c68683fb0f42 0x2b404a80d107b6) (w 0x99418c829107b2 0x26c2ed809b027a 0x15b44da42a784ca 0x13be25e84c50986)))) (q (q (q (w 0xa240a282d11939 0x149c0a9817902ea 0x99427787cd0fda 0x101461084bd07b6) (w 0xb4043828f07f6 0x254068807d0056 0xf645fb8389070a 0x22ac20382910136)) (q (w 0x1314008813d0632 0x176c0b082a70986 0x8204dc09b04ca 0x7c5ea413d9546) (w 0xe4402683c0828b 0xfec1c542658716 0xb461fe8ce6854f 0xb4423c82d308ed))) (q (q (w 0xe16610839085a7 0x163a1e0c8930b9d 0x11443ff44ef8ab2 0x1d5c1f6875889f3) (w 0x30841e9456f8eca 0x305c2988d688ca7 0xe1238cc5d10b9a 0x1240ec4385809e)) (q (w 0x1fb61d687c68f9b 0x23423ffc2271315 0xf4a449c3f707ea 0x101451248ab8896) (w 0x2ad41bb869e9317 0x31e408e8b3f136b 0x1b8c35e882311da 0x16744a586e50dd6)))))) (q (q (q (q (q (w 0x272e3b6853b192a 0x322c50cc1051169 0x1b8c41185cd0846 0x7ec3a4871d0b36) (w 0x272e29d89cb03ee 0x252c2118c831915 0x135c25389cb03e2 0x272e3cb87330a76)) (q (w 0x179c1fb8af50b75 0xa9a510c4430faa 0x31423142a7874a 0x179c34287d506ba) (w 0x272c3cc40c58032 0x122c09089b48d0b 0x1b942e5811d091a 0x16da08ec6eb0d7a))) (q (q (w 0xfd4643848d8612 0x20ec415876d1442 0x6b60d683348b97 0x26c401082ed063d) (w 0x1d2416982cd0206 0x172c0b382d1035a 0x1bbc2fc86e50846 0x173c2a3885106d6)) (q (w 0x476253876d023a 0x1d2438e83b302b9 0xdac08e81f703f6 0x9e208ecc8b0846) (w 0xecc0ae874903ee 0xe0c01f871d01e6 0x18dc00980170536 0x181c2e586690bd2)))) (q (q (q (w 0x1db421182bd0c22 0x173a009c36b08b2 0x4a00bc54704ae 0x12042ca84431682) (w 0xc245f94013802e 0xdfc1c087d502e6 0x10cc21a8ba50b76 0x5c00987891912)) (q (w 0x20ac41d811d0b2a 0x1e7c3b684a70dca 0x129c2cd86e31046 0x4761ff8b9e8027) (w 0x322a0fdc0db0061 0x1ccc009811d823a 0x4e34284d70f2e 0x20ec11780a10b75))) (q (q (w 0x28637785f90dca 0xbb412bc3fd063d 0x40c16942798a22 0x144c55142cd8042) (w 0x9e2166c36b059a 0x11e213cc5110136 0x26c409e42d39626 0x111c699828a827b)) (q (w 0x4f416681030896 0x17342e885270482 0x4f60f3836b04f2 0xdcc61484870735) (w 0x208c44285cd027a 0x129c4a387e10e92 0xc14062413d8e66 0x21cc22f81730a8e))))) (q (q (q (q (w 0x1ac45d285bb0b9a 0x215c4c0883b1046 0x166c37286e30dda 0x1e7c09e87891912) (w 0xaf42b984a70eda 0x316009868509ae 0x122a09ecac30b8d 0x22fc69542cd864a)) (q (w 0x3142cd86e31046 0x4e3cb8013094e 0x31604d82a709ad 0x30841c2804f12ed) (w 0xcd664589cc863f 0x166c219c6e31046 0x31600980c5094e 0x314289831f1361))) (q (q (w 0x4e26b86850026 0x1e72062cac30b85 0x18fc3a040138026 0x121e07e887c863f) (w 0xa32245c63f0e95 0x172e1048547820a 0x11c4334c9b30b1d 0xfec5c4447181fa)) (q (w 0x336c238887c8d0b 0x6f45c483db120a 0x129c2cd86e51076 0x108c009879f1916) (w 0x4041df447198ae 0x1f86168847308f2 0x1f842cd85e30f11 0xe422f1c79f0eda)))) (q (q (q (w 0x194c1e880a90522 0x144c4d885e31842 0x129c23884fd0b0a 0x34942118013099a) (w 0x1e7400984cd094e 0x9e61b482788153 0x7f4238c8030509 0x22146c645858382)) (q (w 0x1d6c3b6859b0dc6 0x1ff424745e38f2e 0x21cc36486538b2a 0x1b8c35e8823110a) (w 0xabc4c1859b0dd6 0x9923f0c75b0f2e 0x129c3f049058136 0x1e740548013099a))) (q (q (w 0x143c20285be8153 0x47608e80a88fc3 0x133425387e10bc5 0x1e7408e80a90026) (w 0x13342538d248153 0x2662009c0a90026 0x4c3ce40a9995a 0x7f408a81468027)) (q (w 0x178e6398390823b 0x16fc438895d0156 0x78a3f0c405119e 0xf430041e38ca2) (w 0x6e42a88be2919f 0x25760718a26928f 0x2424bbc1930b1d 0x91e10c821d048e)))))))) (q (q (q (q (q (q (q (w 0x2dfa4dac10310f9 0x3fc43849cb875a 0xb322e2c5c5051a 0x179c341835d0652) (w 0x3bc1f883f308c6 0x295c27b42cd8dce 0x4c3d0435d8b1e 0xff41b284728027)) (q (w 0x28861f885b68d07 0x166c37185311191 0x129c3cb879b0f3a 0x304461040138026) (w 0x4e00987a0944f 0x33da51acbfd16e1 0x10143f8840b022a 0x34da52bc1fd046a))) (q (q (w 0x6841424a9385ea 0x1fc40dd811d0262 0x24da54ec1fd046a 0xe42125c1ed0496) (w 0x3040794ab59a6e 0x2b364f58a2a81e7 0x1d1a57ac4490bad 0xc7c3b24aff8c7e)) (q (w 0x20ec66d879e9627 0x2cce2cd86e5162b 0x13ca5a0cc8919b5 0x2e96009854d05ea) (w 0x2f2613084530bb9 0xbd427d8bff0bb1 0x4c2a68ba50a26 0x1d942b7831e974b)))) (q (q (q (w 0x15be5498390863f 0x32a21c2c01b0709 0x32ec1c84a9385ea 0x2f7e68885d897ab) (w 0x10045f1c10308f1 0x9042ed4bf38892 0x2ff65a0879e97ef 0x1d225ffc0ef00cd)) (q (w 0x2ff260bc73312de 0xb325fec6e51076 0x1e6438e8b8d0a0e 0xb363cb87490f12) (w 0x992628cbfd0b35 0xf6c62bc3d10522 0x166c372883b19b6 0x2fdc52a4c91894e))) (q (q (w 0x1d243c4871d03ee 0x336c1ed89cb0e66 0x1b94377883b0bf2 0x129c648859b099a) (w 0x2e343a44bf78026 0x9940b08c9189fa 0x1b9441d8cdb07b6 0xb320b0c4a70b36)) (q (w 0x1ac466d83db1396 0x1bac376883b0d7a 0x32542b984a70dca 0xaf45fb8423174a) (w 0x1e7c253859b02c2 0x7ea0b0c4a718a2 0x13e42eb85db0ab6 0xf4c00981610892))))) (q (q (q (q (w 0x20ec2248cdb07b6 0x4c0b0859b0dca 0x1fc20b0c79f094e 0x36343b641fb98ea) (w 0x7ec55742cd8f2e 0x1c720b0c16103f7 0x2fde3a4878917fe 0x1d6a5ffc7d9091d)) (q (w 0x2e943cc4c51859a 0x32a63fe89829927 0x1ff43ec84311305 0x14f4247869f06f6) (w 0x32ae48d82af0fb3 0x1b940f88123072d 0x1b8c3f286eb0d7a 0x1d6c2668733072f))) (q (q (w 0x1bac35e86e51956 0x32a2655c4a70b36 0x14f424785dd0846 0x1af448d82af0a4e) (w 0x1e2229ec59b0dd6 0x30ec2eb4ca99956 0x320c3ad853d04c2 0x324c3cb8ca90892)) (q (w 0x5845d28c95094e 0x2a1c37241618026 0x1e641b9859b0a7b 0x2e940b087970eda) (w 0x13f45304161894e 0x20ec32a8b8d0432 0x5843ce4a61844e 0x2e965ea83d282c3)))) (q (q (q (w 0xf4c1c880db1975 0x1dbc0bb816297ab 0x5de0bb81dc82c7 0x122a61dc0d11975) (w 0x2532245c76f1a96 0x1fee157896f0ff6 0x156c649c25f0bb9 0x32ae1b986149953)) (q (w 0x2e343a74cad8eee 0x331e66e8ba4998b 0x177a664c1bb0505 0xbb46404cd781b6) (w 0x32de65b869e9903 0xf4266fc2270e91 0x338e1a183d919e2 0x338c01882611a89))) (q (q (w 0x176c2eb81a5094e 0x338e3cf801302c2 0x139a672c5d70025 0xac2b544e788fe) (w 0x2fc3214ce7805a 0x2fe13982750312 0x29320c4ca3519c5 0x13c42df4643947e)) (q (w 0xbbc04a83d8947f 0xac448e42ef805a 0x27de4fb8090923b 0x1dba3efc02d0fbd) (w 0x26242e34cf1926e 0x1dbc48e8cf099ef 0x1b9468a869f06e6 0x1b8c3f286eb0d7a)))))) (q (q (q (q (q (w 0x32543cc8cb70b36 0x1db2678c59b0dca 0x30a43b64d0186e6 0x7b43a64d09992a) (w 0x2e2c0cc81469a1b 0x311400587db0ad6 0xa5c08a8cf103ce 0xf6c20287f1190e)) (q (w 0x134c2688ce3094e 0x5840c48ce519ce 0x2694053810a8fb7 0x331c68481e7188a) (w 0x1f6c1e98cbb18fe 0x339467384d309a2 0x2a72053c1610312 0x176a085ca570016))) (q (q (w 0x1f6e1e88343177e 0x4c67280a70216 0x1344269818919c6 0xffc3ed40a782c2) (w 0x1fe4390410b8bae 0x1d344b7873689a3 0x25bc39c47db8f46 0x29a63fc7a50e9e)) (q (w 0x4c67181890216 0x90c32c40a782c2 0x2f620c4c227171a 0x29c3ce465987da) (w 0x2f6651e894c814f 0x2b1a65dc3691005 0x1fec3974cc78ac6 0x722397c7430eae)))) (q (q (q (w 0x1af43288ce39102 0x1cba309c6130b2e 0x1e5c64a861306e6 0x13242538ac70a4e) (w 0x175c2ed84f90996 0x1fec3a94613814e 0x338a397c7650e7a 0x3414671c64b0d76)) (q (w 0x9843cb8c950e5e 0x184c5ea83db0062 0x149c2ad85810136 0x129c2ed84f90bae) (w 0x160605384cb0992 0x184e1fe82e907a1 0x33963b8853b0ef1 0x1d9a678cca30f41))) (q (q (w 0x1cda684c75f0a76 0x14ec1b982af17b2 0x220239bcce51a12 0x28f45094b819702) (w 0x1cb43af875706e6 0x325447287371702 0x1cdc12a88e48e6f 0x155c61d838c8e6f)) (q (w 0x155e1fd8833074e 0x129c2ab87370f2d 0x160405384cb0992 0x1e6464580a88e6f) (w 0x29c26484a70f42 0x2a63cb87370b02 0x1ab4384898114b1 0xb3434986951076))))) (q (q (q (q (w 0x1d6c3c48c891916 0x2532166c0a70992 0x322c5ed45819216 0x20ce64487378e92) (w 0x15c0f781e30d35 0xed444c41e391ae 0x78c485c71d11cb 0x132c39982550246)) (q (w 0xdcc264875b055e 0x78e05382cd0eda 0x27e438e82551735 0x1d6c3998789055e) (w 0x13240f185570996 0xebc06942cd814e 0x7d4069c04d040e 0x78c2ab82cd1916))) (q (q (w 0x223c26484cb0022 0x1e843cf80a9014e 0x2a63cb80a9111e 0x1a5435888ff1599) (w 0x1c24386850b0456 0xdcc4e68923119a 0x1e246448c8b0a62 0x20cc135879b0eda)) (q (w 0x25ba0fac0a903c7 0x1ce465b874f0c92 0x176c66385d6859b 0x1e6c3998abb119b) (w 0x248e05481f50f42 0x184072807b0e39 0x119401e800300a6 0x1ac41c082c5073e)))) (q (q (q (w 0x1bfc34586750d2a 0xd644668cdb0df6 0x1e2464482af06e6 0x1e843ad879b0eda) (w 0x248c2678061840a 0x7d405480a7094e 0x1db432c878883eb 0x2a40fa8ccb192a)) (q (w 0xec443141f58f3e 0xd3e1a785b68cb3 0x135439986591575 0x248e054879b014e) (w 0x312c1cf81db0921 0x95438486950d76 0x76e157893b0fba 0x14c449184cf0eb6))) (q (q (w 0x1e6c05384a70f42 0x99a491c3730152 0xabc38e805703d6 0x133c102875b1016) (w 0x1d24113865b0e66 0x248c57988cd0482 0x2a43cd876d06e6 0x30d2133c1f5014e)) (q (w 0x196e26a8c470762 0xf440dd846f0519 0x1f7c4018bf30042 0xd0c32d82050b56) (w 0x2efc1a38613067a 0x29c57985d719ce 0x184e2538cc288df 0x133c3ad82af178d))))))) (q (q (q (q (q (q (w 0x1e643d083730c26 0x26c237879b0eda 0x29c25382670a3a 0x7d63cf81f50152) (w 0x1dc43ab86b70ed5 0xfec1d3838a84cf 0xe3c0e585aa88df 0x2a405384d50756)) (q (w 0x7d405484d50542 0x175c3ef8bbe8c27 0xbbc15d465b8bb6 0x29c26783850d4a) (w 0x14941c48c108d6f 0xa4404d83d10546 0x81405486b71017 0x11bc5a54923814e))) (q (q (w 0x129c491851d0136 0x184c26781f50152 0xe1c0ec4923814e 0x45432d85ab1006) (w 0x202c35b84031842 0x184c49180a7040a 0x176a1c3c0a903ea 0x202c1c386b797aa)) (q (w 0x2a430982051246 0x1e820fac1f5014e 0xc7429243878a62 0xe1e1c3879a8c27) (w 0x202e3db85310f7d 0x76a491c1a10261 0x1d6c3d0838706e6 0x35d43cd41db8eda)))) (q (q (q (w 0x7d60fa87969277 0x322c09181e9121d 0x243e3a487330f42 0x311c509c0511821) (w 0x80445e88750fe2 0x2b0a45ec1fb1176 0x243c1d888ef0d06 0x7d40fd84d5117a)) (q (w 0x1e46084683814e 0x295c54e87f11132 0x1e610288bb10ea 0x23be1ff898511dd) (w 0x2d2a341c6830f2d 0x1e5c4c2c1fb146a 0x129c4778683099e 0x1702341c1f5014e))) (q (q (w 0x10243f88ac30302 0x28d445e865a947b 0x7d4053868303f6 0x296403c865a94b3) (w 0x7d405381fb146a 0x29e0fa895f0d06 0x164a0fac4b30e65 0x29c2d444b3862a)) (q (w 0x12ce18e84b28d07 0x1cde3cf87370f41 0x205252cc20f0b59 0x322439b8a9d814e) (w 0x32ac0bb47378f3e 0x2d0437d86f50c96 0x223c1028797192a 0x29c2d481e70482))))) (q (q (q (q (w 0x2b1c3cf87370bb6 0x5de39b85db09f2 0x1c7255dc4ab0eb5 0x17e43c4874917a6) (w 0x2b366448cdb0e02 0x12ac3cc80611ae9 0x2b341db875b15be 0x322466d86fb0d76)) (q (w 0x29c2d687970f36 0x1860bb87370b92 0x184102893b0f2d 0x18654e879f02ee) (w 0x15c20bbc4f9158d 0x50c2c985910a26 0xb44083802d0056 0xdac23d84730166))) (q (q (w 0xabc57087f88287 0xec41da875b0e3a 0xabc0a1875a8e6f 0x1a6464a839f111e) (w 0x1fe4324864f0d3e 0xdcc39b871d00ae 0x1d24121820703ce 0x184341876d014e)) (q (w 0x50e34182010f2e 0x1a0e154834d05a9 0x35d246fc1eb11bd 0x1e5c05385af040a) (w 0x1cda49dc1430f36 0x1c743a48d1503d6 0x1e5c1b9893b076a 0x16ba39bc0610eda)))) (q (q (q (w 0x1e6249dc3b10402 0xdcc0ed8bc7119a 0xabc3cd84ab0eda 0x1cdc3cb893b0eb6) (w 0x1e7c0a18061014e 0x50e42c88de80c3 0x29da0edc7df0bbd 0x16ba39bc57f035e)) (q (w 0x1fea42cc3b5040e 0x1c8438a871108fe 0x120401f85e08e43 0x20ec34f86011506) (w 0x178249dc3ed1056 0x7ec0304a7786f6 0x28d4100865a953b 0x18405385a9153a))) (q (q (w 0x164c4de836c959b 0x2d2e1db85a695c3 0x23cc45e890f1761 0x18454e8acd014e) (w 0x18447780a7112e 0x261655d8984953b 0x2aee3a188df0e2d 0x1d1a566c8df0e39)) (q (w 0x2e0646f80571472 0x1a7a5cdccb70e0d 0x192c5664bb1992a 0x2b345c08712959b) (w 0x1f7438486950c96 0x1c243258abb0a62 0x2a72566c5310fba 0x32e2030c061146a)))))) (q (q (q (q (q (w 0x1f5229fc53f0252 0x3a42304a9d8a66 0xa6a5ecc4311703 0x8245de435786ae) (w 0x2dce0c18b72977b 0x298a068c0d11ac5 0x32945c443898712 0x4760dd811c97e7)) (q (w 0x31e247cc3dd11f1 0x6c6064c3588fe 0x1a625d8068981b 0x2c251dc2b11475) (w 0x7b460440b1874e 0x30ee2e48d649813 0xe2a1cbc4b1072d 0x1b240044c4b9a82))) (q (q (w 0x1061bb80408013 0xc40ce829309f5 0x17640718869094a 0xdde2ae85d7089a) (w 0x31e663a8979155d 0x3032626c3751899 0x17246604c0d8466 0x2dde53e8b76994b)) (q (w 0xa2a565c4811595 0xc5c1b84cab81f2 0x2d2e2648b4a9973 0x118c27e873711cd) (w 0xf6c1f585bf058a 0x250c157835915b6 0x1a5435686970cee 0x35c4d147379b1a)))) (q (q (q (w 0x133c4f0845701c2 0x319206bc3b70016 0x114c4d1c03104be 0x22444e64cc188a2) (w 0x33961db8b16998f 0x97c5e04d09841a 0x143c67d85d89a1f 0x33ee64a854d173e)) (q (w 0x25ce2c889730b15 0x32d468bcd0f0061 0x347651b8c949a33 0x20ce3cf88330f41) (w 0x1d6a52cc4cb14b1 0x2b62693c79b127a 0x32142db420b8416 0xdcc56b4ad9971a))) (q (q (w 0x13f42c54ad995b2 0x2fc4131819715b2 0x2b6622884531a36 0x1c9c1b98b1912dd) (w 0x132456c87530e7a 0x1844b584231696 0x1ccc3fd875a95b3 0x7ec56c896b0e92)) (q (w 0x1fec0fd88328ff7 0x1c4c37a8b9c8ff7 0xdcc48386150e36 0x29260778a489067) (w 0x20ce42983b71065 0x20ce4198d750599 0x256c37a82af063d 0xc7e41983730c2a))))) (q (q (q (q (w 0x206400488d50a3d 0x17d435e86990cc2 0x7a4326864f0c96 0x2625681b112de) (w 0x18fa18fc31f0f3d 0x147e1f6837315ae 0x1843fd8423063d 0x20ce48488de863f)) (q (w 0x1ff43f748d591fe 0x1a4c35c8a2b15af 0x1d7c5e3869f0562 0x1d241b9879b0e6e) (w 0x8142d484a7099e 0xc40c380088e6f 0xdcc16688d50e22 0xb3646a871c8013))) (q (q (w 0x1d3c39588390e99 0x28d439b8c470012 0x133c2d4400986e6 0x243c44737840a) (w 0xc7c211845108a6 0x1c62004c7fb00c2 0x1e8238cc7b91736 0x261406bc0d7159a)) (q (w 0x2418f84230e32 0xc7e030876d0ff6 0xc7c3b68009121d 0x298432440098f2e) (w 0x1d2468a854d12de 0x25ac64a879f0e66 0x2f6a18fc06119f6 0x1e843a4878907da)))) (q (q (q (w 0xc7c0fd876d0f3e 0x2b1218fc0610846 0x28ac1cd8bd90066 0x1a2c34a86b10c02) (w 0xfb42dd86fb0dfe 0x1c662408595044e 0x1e2438c81870061 0x1c663b6879f0e92)) (q (w 0x117c0198af90001 0x2cd43008d8d1456 0x1bfc34586950d62 0x89c1f685bb0df6) (w 0x24ec34940018902 0x108c38c475f91fe 0x1c66030845308a2 0x1c6638c8a351929))) (q (q (w 0x22243ad80d7121d 0x1e6c3d087950f12 0x1654030831f0e32 0x182004c7970012) (w 0xedc62a40d79982 0x664133828b050a 0x1dcc12f85d90aca 0x218c10080310eee)) (q (w 0x241c1db871c84cf 0xfb43cd8adb0eb6 0x256a18fc79f06e6 0xdcc18f89070fea) (w 0x22f2133c86304ce 0x35c133407980f2 0x184211845108a6 0x342439340d780f2)))))))))) (q (q (q (q (q (w 0x99e3df86d9120e 0x1bd41578bfb0ecd 0x18544ad86190bee 0x205426487890c36) (w 0xdcc06b80610846 0x108c1b982670eda 0x1e403080d70eda 0x78e0f187a084cf)) (q (w 0x1e406b82670f3e 0x1d7c38e40798f2e 0x322456d875b076e 0x268c211879b0f12) (w 0x218c030845108a6 0x1ec45e0803081af 0x114c68c80d7158e 0x34742ca806108a2))) (q (q (w 0x23fc38e40d788fe 0x1c243ad86951a12 0x1e2412a886f1112 0x15c4e342678f42) (w 0x99a18fc12303de 0x35c2ca80610846 0x78a133c00900f2 0x2403c826701ae)) (q (w 0x2403c8d1d0f3e 0x1e63ce80098f2e 0x7ac46f864700cd 0x654098406781de) (w 0x176a06bc151029a 0x1cfa0bbccc102ee 0x27c43d041e392de 0x184224842304cf)))) (q (q (q (w 0x2a4a323c76d06e6 0x2f6c5ee83db09fa 0x32543a4879f0f42 0x18422484230c8e) (w 0x160c4f785d28c8f 0x32543d08d1306e6 0x191c0fd83ff16e2 0x18422484230eda)) (q (w 0xe8c2448be88ba7 0x205c4e643a38b2a 0xa32323c75b1b1a 0x191c3d046d99006) (w 0x1845a784490846 0x200c13c89288c8f 0x6e42a88947051a 0x1546323876c84f3))) (q (q (w 0xdcc13c8c9513e1 0x15443b780310f56 0x111c22482010846 0x354213cc0610896) (w 0x48c1d1849100b6 0xe1c32586950d76 0x273424087090e66 0x82c2d784a713e2)) (q (w 0xdcc69383730762 0x61c10087a10eda 0x108c13c80310f2e 0x18422584470892) (w 0x2b7c25586ca80c3 0x1182105c52906b2 0x2d842be40eb81d6 0xfb4348427986b2))))) (q (q (q (q (w 0xdcc34343a386e6 0x322c1d1871c8aa3 0xe8e3a487a10f3e 0x191e2d3820d0775) (w 0x1a1e3a181eb0e2d 0xb7416d831306e1 0x16240cc81c286e3 0x8842f846cb8b26)) (q (w 0x1d1c4b787308e33 0x122e24587a88ebf 0x1e823fac90d1399 0x2bc14647fb8782) (w 0x18603085d2917b 0x169a2e9c4cb0b4d 0x22442dc446988d2 0x7d43cb48918ba2))) (q (q (w 0x1e5c6ad873283eb 0x69a487c6bb0eb6 0x7d43ad41a782a6 0x24ee1b28a9683eb) (w 0x2eea030c0610011 0x126a4a3c4cf041e 0x126a4c2c343067e 0x29924d1c4a11716)) (q (w 0x27be3b687a11916 0x27c63cc8ca70f41 0x1e2254bc2b71805 0x27ba1d1c76d0746) (w 0xd1c24e4acd8d2a 0x12721a3c9a310d2 0x12720cfc19b033e 0x9ca0cac199032a)))) (q (q (q (w 0xadc24d4ad9999a 0xbba5cdc5691633 0x2b61ec83d1015a 0x1d0a177c56109f5) (w 0xbd45eb4b9d9b1e 0x261414989a29777 0x15862b08b6c9783 0x25325e3c45316d5)) (q (w 0x48c0f780570d7e 0xeac43146bf855e 0x97c2ed84230112 0x5dc5e389f90062) (w 0x26a5edcbc71a2e 0xd0c5eb4bf18a3a 0x2f1c5ed84510bae 0x2fee5e3803097b7))) (w 0x21b262acbdb16d2 0x2f6c62a8c8588a2 0x17b7 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,37782732338146041609756737),(4,1121522766086627540),(9,1144050660432199899),(11,210015244574767),(12,224855228514332),(20,222656339492894),(29,15532527819528014561299),(32,130880719496973296590929942),(48,136904634491092),(51,53330676228116),(52,4464440851152175808532),(54,84627500849882925092773908),(60,1035951074296103032),(68,8855491124150649684062),(77,129758010237125),(80,13909408017268712341533),(83,128108541493467),(84,9298244508768351797467),(86,122060489220298),(88,76473745650161622579617944),(92,911194599339529495447329448044),(95,29231214808626033813761762493379106538569716686866),(98,16980345036),(104,1319067),(105,136903493099656),(107,8560325179281939660936),(108,990912328102043799),(110,14966546581),(115,871594416043363449824990142472),(117,12986944728738600034329),(121,10625756950164750401559),(133,631425893449125689646181499099),(142,869289847181066376),(155,89464975092337560468619289),(158,139104060408012),(161,21542477849),(162,1135030266232471725),(174,8302034751047790502041),(176,1117025214377279707),(177,93700237477263157613985848),(181,1711540490115465261),(183,13577312605488242360365),(187,140203907571905),(189,130857655943341),(190,1080961229026295973),(196,68726725025818),(197,96718677764131257546375213),(199,170431751847983),(202,127558852419759),(207,127558852403371),(211,8781505959783715618859),(214,96718677547956825762406441),(227,131954281685163),(228,11438017263578266271816),(237,1148548761763045568),(241,11438125332372707401793),(250,126457260343401),(252,121510263587013),(253,16980517083),(261,4169450608248899772489),(283,139103993340097),(284,139102919499969),(287,1135028615018684588),(291,777511577262208344225132806162),(293,11437526317884917686303),(299,71334925378498971968291012),(306,9150593987837043474628),(307,139644554166354),(311,3800398614490148839449),(316,500914421684384457403976454189630320001052),(319,940872212773681076105990701121),(334,378344154771849244),(339,1013430326977437892),(342,99135754595091017147949064),(358,83569192616001),(360,123709890977964),(361,114856254898136420065738877),(369,32342123319906909152313362),(370,3320765255825129570332),(375,1058472919582498986),(385,29017651170518961557438492),(399,188573156712473),(403,13577312604388730855503),(408,188021991923734),(410,25637421183),(412,594281344819634415148780257416),(419,1044962120968954014),(421,71939388288306286689861830),(423,37783101322573159686963280),(427,911221796074888281087390842949),(429,29017208394613598349262876),(430,4888650045274046749079483991851178),(439,72543851211628798138712224),(440,594281344819634416248291901576),(443,140203505017057),(449,4464580486933705687060),(450,120410819035293),(451,139654083764327),(452,121509256560789),(459,1697923586885173289),(465,9372081019710080549016),(480,4686036005156035461182),(495,12986944728738533318729),(503,1769967986112372780),(508,29017651170518961221894172),(520,123709890928812),(524,139103993241788),(537,25301876863),(546,38084705520614419095470110),(558,309521583406484639259858272312),(564,1121523865665396945),(567,1121520016971964612),(568,918840439607853232),(579,8892344059559652171935),(581,114857251058353995037278310),(582,1711436584052170821),(591,8892389116999288537254),(601,1085495068377850032),(616,11438035251582724456504),(626,90069069184355891866329122),(627,13355951675504417628234),(628,896368328881499161192219394090),(631,9408924974858400030896),(636,140203907571919),(650,139104127639708),(654,138554573168874),(655,563003836001329217),(670,207265123328082),(671,1612347497450889263),(675,8301904131263823216793),(676,33854018603831621241389086),(679,8265096218101628436561),(680,423388948212531220),(683,1121520017173340373),(688,1058473471284469929),(695,1058466873409708228),(698,6490997504984663010323348110950456),(703,111225344855152482161532969),(704,14130669885104104980521),(705,17047224383),(706,1085479673335890089),(715,28991832146),(728,1121523865061171353),(738,626470505776470891033460605081),(741,8301904131263286288537),(745,136905372663977),(752,26105626642),(753,990912328840200340),(754,26374062098),(755,216059135492124),(756,26642497554),(757,26910933010),(758,220457182003228),(759,224855362748446),(760,229256563753020),(761,544997684500291657),(762,3481897),(763,3514709),(764,3547457),(765,1544788004811014176),(766,1693489815441162361),(767,3252489),(768,186923151433748),(769,2878034374362090684444),(770,217708402933788),(771,220457316237342),(772,4132561623149539852316),(773,1121528812863496361),(774,213860246470686),(775,140203773485214),(776,217708537167902),(777,1135039063399309484),(778,27716763730),(779,8892199942722308874400),(780,28253634642),(781,28723396690),(783,3252501),(785,22972247214588337556987922),(788,3514649),(789,12654934865557425012774),(790,3186971),(791,3320567071050024804370),(796,3252517),(799,208915598639169),(800,120960977551519),(801,3320756231030534529047),(803,75264192569183745544298681),(805,3449143),(808,3547447),(809,108202698242193039309717527),(810,3416379),(811,15495837038999264280636),(812,136904298799297),(813,9408920470160737550528),(817,106389641527148871533731865),(818,3383643),(819,2679109),(820,8892393622246639665310),(822,3187015),(826,3449161),(827,3481929),(828,3514697),(829,3187019),(830,3911061066183835238430),(833,8560262138234816569415),(834,1058469622390153429),(835,954868684320047161),(836,1535780805556273184),(837,3449173),(838,3023189),(839,25703686200),(840,3579091739247664177177),(842,3449175),(844,3514711),(846,3416411),(847,27985199186),(849,84627500849882925092773910),(850,129207314727108),(851,7708172375834577044036901709504594),(856,3514721),(857,292766964349485097),(858,2892097),(859,9408839397670125215940),(861,3449191),(862,3481959),(863,463924642588205081),(864,3416427),(865,4259921471596003675859214136000913959345684504),(867,1751943139087884311),(868,1540287703718445129),(869,72846488539933674329964712),(872,3023201),(873,38387564232380474274357321),(874,8781708647608557986005),(875,9298240007917838893258),(876,918840439205134496),(877,9298240007917838966981),(878,1071986469458288813),(879,119856968712215),(880,119855156830301),(883,4464548966684787482649),(884,123159933067357),(888,131957099831405),(889,92369177813049),(891,563016481123041336),(892,846777896559509652),(897,3137905),(898,136347026006057),(908,229260858990684),(912,70729539901773597735657496),(919,76169706198134617581346914),(923,16711753897),(943,11437990237580844392544),(963,139653010899039),(970,12885942335),(992,136355549855849),(993,8855473099851233566804),(994,206716307120231),(995,118761551593625),(996,4464621031426389327928),(997,1693485414172532839),(998,846777896022548633),(999,544992736093814840),(1000,37783101309053563436679236),(1001,1013430876397371487),(1002,215509513912350),(1003,351306061984284690),(1004,567650473431383149115397827664088142520390),(1005,11438035294469450170474),(1006,25636626542),(1007,13893107903),(1008,139104395944149),(1009,4169446102449645043785),(1010,3383607),(1011,3088695),(1012,66527366201385),(1013,342297763217899538),(1014,117111478845593),(1015,13208377722364784074790),(1016,139103053766828),(1017,140202699612334),(1018,20871897182),(1019,1396172513494892585),(1020,170428463513625),(1021,9371508999878261571646),(1022,56630083641367),(1023,37783101322573159686742057),(1024,16980222155),(1025,13691789501),(1026,1085496718316355754),(1027,132507192058014),(1028,1148549312122773662),(1029,9372081028500267327591),(1030,12987588745134716190793),(1031,3383655),(1032,16980476097),(1033,188023401308239),(1034,16712007873),(1035,3137879),(1036,108211478896886721142210639),(1037,113945095781774238230585369),(1038,108202919607636519910236233),(1039,1711436584387829820),(1040,36574175502958530512158776),(1041,3383679),(1042,3137913),(1043,207266465562686),(1044,136904768684201),(1045,3416405),(1046,139101912703165),(1047,27918278712),(1048,4464526443738177142804),(1049,23018872857),(1050,129207516225690),(1051,8892199941622528811168),(1052,508965588677836841),(1053,3416445),(1054,3121529),(1055,207266331197500),(1056,139104395894977),(1057,140203907670206),(1058,136904701386921),(1059,9408924974859540881584),(1060,8892199942722040438944),(1061,227057674731582),(1062,1720444884227965007),(1063,227057674633295),(1064,210015244378174),(1065,136903694819497),(1066,8892393620597372362921),(1067,3449209),(1068,136904768757913),(1069,136905372639433),(1070,4686017992406457630776),(1071,1878069771338784859),(1072,139104395690145),(1073,16711876801),(1074,12987079838375816536096),(1075,136905372786904),(1076,113262516822174),(1077,38387564200849228897681481),(1078,140203236507855),(1079,210015244525630),(1080,139104396091548),(1081,1720444883556876367),(1082,16980345025),(1083,1558298803558899738),(1084,12987016787982039982112),(1085,16980517077),(1086,1085473625686220960),(1087,1085473625820438688),(1088,13208364209916567371849),(1089,11806407135271785529389),(1090,3383639),(1091,210562785624134),(1092,4685936918815662743614),(1093,210015244501057),(1094,210015244525633),(1095,140203907703006),(1096,4686036004055584063548),(1097,1747465381138309164),(1098,207264250740806),(1099,16712007833),(1100,16711876761),(1101,130857454854183),(1102,210015244632129),(1103,136904701649097),(1104,25636626529),(1105,4464580490782197710904),(1106,130857386434599),(1107,1585320401323122720),(1108,14094708715205463892024),(1109,1013430877135560858),(1110,27918278760),(1111,25233924161),(1112,70124818809618394554597512),(1113,8892199942722308997289),(1114,8892344075503443116185),(1115,68010047216050380687458440),(1116,9408924972659309617328),(1117,139104060399809),(1118,7121289990348714778773),(1119,139104395944129),(1120,8892375605649106927791),(1121,131954818482281),(1122,1085495069048881320),(1123,1067481769648562348),(1124,27717001326),(1125,25569517678),(1126,140203504943297),(1127,186926976696405),(1128,213310356422684),(1129,1071983718397690025),(1130,51682549964825),(1131,188021991850009),(1132,3763342978612457652242),(1133,136905372786872),(1134,170428664840214),(1135,20804280345),(1136,1693419987324444697),(1137,13208440772759567261734),(1138,16711950489),(1139,111225344855152483302449200),(1140,111225344864161882050404425),(1141,210015244632161),(1142,13208440772759567261766),(1143,139103322226907),(1144,227065191194718),(1145,16712007849),(1146,17114579055),(1147,1720444884228071518),(1148,1585320401255964752),(1149,186923151433796),(1150,111225344864161882050142249),(1151,188022797254681),(1152,3088727),(1153,12986944728738600329241),(1154,614089594706097545097432965320),(1155,53882378666009),(1156,2810167),(1157,16711950360),(1158,3137847),(1159,1896141900383322210),(1160,12987016787982040137801),(1161,13208364209916567371817),(1162,4464621025928227291209),(1163,7969930299079226622021),(1164,17114316911),(1165,13208364211565901963337),(1166,13208377722364784074831),(1167,3121505),(1168,4612231013362907709496),(1169,15436603559),(1170,4686036005154961473596),(1171,7969952807728964640904),(1172,1085498367650930864),(1173,2892119),(1174,188022797328409),(1175,1711436585461702748),(1176,1085497266528452719),(1177,4612231016111888105545),(1178,1540287702913064982),(1179,1396172514568683576),(1180,188574767448086),(1181,557139516568416716589156761752),(1182,4685981958111276712009),(1183,1697907642758479940),(1184,544992735691186244),(1185,3481969),(1186,188029843783765),(1187,9187383869000824176793),(1188,1540287703718518857),(1189,4686017990757257560120),(1190,13208332681418627399721),(1191,60450349732858667509465170),(1192,170432825663513),(1193,140203907670238),(1194,58337681405927365620793497),(1195,140203505017054),(1196,7969822190145497145480),(1197,53882378666054),(1198,1004408832393609375),(1199,16980336853),(1200,140203706294465),(1201,1148531167630713006),(1202,1148539964596166830),(1203,9408924972659376513193),(1204,229254751805525),(1205,16712081577),(1206,170428664840230),(1207,170431215050793),(1208,1139515721770188958),(1209,72846562326918766200946864),(1210,1053947874310438973),(1211,8892402629995650212011),(1212,139103322218668),(1213,139103053717676),(1214,210015244238879),(1215,25636626463),(1216,1891580569482674205),(1217,544992186069491734),(1218,127558852665547),(1219,139103993036956),(1220,131957302050973),(1221,139103120875733),(1222,8892402627797768020144),(1223,119860995194963),(1224,70125077064037075755761816),(1225,210569362645084),(1226,15200369335909667225608),(1227,108208159095515029616263292),(1228,1720444883825385566),(1229,1612349146718330915),(1230,1008928922883293336),(1231,210562785624089),(1232,1711436585126076507),(1233,1044962120969011358),(1234,60755311598650549368701076),(1235,136902687924377),(1236,8744752092571600650424),(1237,1008926177526521949),(1238,1711436585461702716),(1239,210015244525599),(1240,132507057873052),(1241,132507192090782),(1242,8892344059559652171933),(1243,1013423178809458849),(1244,65289410679062857581273236),(1245,25569468472),(1246,1085497268139319472),(1247,139104396075196),(1248,614086269754247216448298090689),(1249,65289410679062857581273238),(1250,37056611910404247012571990770710708360),(1251,188570002571286),(1252,139653010940079),(1253,120960574890137),(1254,25636626526),(1255,14966554779),(1256,7464521016093318549077749914148888),(1257,14966972612),(1258,76171108353383043559702700),(1259,15772410063),(1260,92369178271801),(1261,188022797156377),(1262,34155733437280435375947804),(1263,1441220604597829680),(1264,8560293671679284551816),(1265,9408902456310104449197),(1266,15033163867),(1267,15034171487),(1268,1008926177526276180),(1269,58488323967010291819139297937610440727),(1270,22971951954095916701679640),(1271,1540370725571559494),(1272,139654084771951),(1273,1139541013624791229),(1274,139103993299137),(1275,3320567072149603573778),(1276,136903493427353),(1277,14630527071),(1278,139103993241793),(1279,136904701575369),(1280,152287461081116),(1281,409869350485639195),(1282,4685824317278831083548),(1283,170432825589782),(1284,240184851173444856839588266012),(1285,3137857),(1286,12654975394655268208713),(1287,1932097572764876880),(1288,1697910392141611088),(1289,8744711555226010878104),(1290,12987070831177568460873),(1291,109962438058089),(1292,8892344075503443386521),(1293,210015244656743),(1294,210015244656747),(1295,3800475178431318048786),(1296,1711436585126076493),(1297,14094366441083625267294),(1298,139103120883931),(1299,8744752106866795282580),(1300,92369177608215),(1301,188022797279254),(1302,136904701452441),(1303,131957099847791),(1304,14094393462681389490270),(1305,14094897809208430526543),(1306,16980467931),(1307,139103993290945),(1308,1540300898059329558),(1309,69825901248591),(1310,139103053766821),(1311,1139542113136640203),(1312,1585320401322893343),(1313,188022796804115),(1314,8892393620597372362925),(1315,188022796754963),(1316,14056855885013754322969),(1317,136903493353625),(1318,1270064574820999191),(1319,23576414872910430543773720),(1320,66801121355896757796634760),(1321,14757683507487614107671),(1322,96718677692073663508447257),(1323,9335047917224158634136),(1324,1121528812863299737),(1325,15237506058024618016838),(1326,215512802508863),(1327,1085496718383702182),(1328,15385656543386085630014),(1329,121510263193749),(1330,188022797279302),(1331,12765583799854018740253),(1332,131407411994782),(1333,111225344864161332294426697),(1334,170432825589785),(1335,12987016787982039982109),(1336,126452360945775),(1337,12987408609945915736156),(1338,1139531116745236628),(1339,26106028066),(1340,96717644530288697490612249),(1341,37783101313559912447180873),(1342,208915598811181),(1343,208915598639133),(1344,208915598680093),(1345,1747605571018563681),(1346,108211478923908868997890121),(1347,229255355883602),(1348,139103322153148),(1349,102770796199776928974577734),(1350,210015244656687),(1351,136904298897592),(1352,9372026982013318463688),(1353,129758144463067),(1354,1013430327178862740),(1355,127558852616360),(1356,8302034753247350628505),(1357,96718234826099057001693231),(1358,14462756321575989264414),(1359,207264250765382),(1360,1697926886896574555),(1361,8892402629995650359469),(1362,12654718653737749102600),(1363,1085491219281576092),(1364,12765570287955625025562),(1365,8892344074404938490016),(1366,14630772831),(1367,16980517084),(1368,136904298897601),(1369,170428060786710),(1370,990912328840593604),(1371,28714792440736857998065692),(1372,111225640025578958186094633),(1373,1396232445603545172),(1374,139648178307095),(1375,117580653994393195593842713),(1376,8892344074404938457248),(1377,16980213949),(1378,3800349060048760324114),(1379,140201558548671),(1380,138554371817629),(1381,14648110967041361903657),(1382,1896155096133828678),(1383,13023694084103609974816),(1384,105565935485083),(1385,1058472919918264494),(1386,5152326321277028201845540499734598),(1387,108203030301612311141007383),(1388,792339659780599829398416752696),(1389,34155954870293305429237833),(1390,554662426678488025538321612936),(1391,1612350796187099209),(1392,72846488539942471228522672),(1393,1441214007528095785),(1394,314474553079800153585719148592),(1395,136903694557337),(1396,57732997009081030029770888),(1397,140203907621071),(1398,1396185707835629603),(1399,1720545490481119279),(1400,12987016787981905911881),(1401,140202833830078),(1402,140203706294491),(1403,102770500966292360578662429),(1404,186922681638989),(1405,11806713380046446723101),(1406,1531274456948449300),(1407,14020534407897295880284),(1408,25300844626),(1409,140202833617055),(1410,1540287702913064985),(1411,188022797254687),(1412,1720444883556900943),(1413,1711436585125978189),(1414,544992735221301270),(1415,1720545490481119263),(1416,1751970081485447198),(1417,14020660513089405026376),(1418,229265087397980),(1419,1121528812863561912),(1420,130857454854345),(1421,25569468481),(1422,1121523315305283753),(1423,1540300897052647497),(1424,170428463513631),(1425,108202919607636519910367311),(1426,911158025127196119508502192169),(1427,1531292598890307604),(1428,1711436583985127484),(1429,7140240110045289810226628444880928),(1430,3121473),(1431,197367840686102),(1432,1148547112294277310),(1433,1135012667334656092),(1434,1531292599292960836),(1435,188022998654998),(1436,210015244476478),(1437,8892402629997261234383),(1438,188025011920918),(1439,1720444883825385534),(1440,1711491017931751549),(1441,188022998655046),(1442,1540287703919845449),(1443,1720444884228071515),(1444,140203505017022),(1445,136905372541081),(1446,1121528813467541688),(1447,136905372737737),(1448,1008927823371681944),(1449,139101174243485),(1450,11678343333),(1451,12684869787),(1452,4464548950739855573017),(1453,12685000875),(1454,66527433605202),(1455,210015244632155),(1456,34155032438498081972142108),(1457,11438017237181262135337),(1458,76171071441878296795906217),(1459,11438116338367457591334),(1460,140203236270255),(1461,140202632290463),(1462,1071984270166581417),(1463,8892344075504718618825),(1464,16980467932),(1465,15906611389),(1466,70125372288515545213763736),(1467,1747605571018563676),(1468,136904701575337),(1469,8892402629997260972201),(1470,1044953874766045320),(1471,120960776315033),(1472,12986944728738600329247),(1473,14020088508102268952661),(1474,197370860912737),(1475,206716307120201),(1476,129207516233947),(1477,131405465313438),(1478,208915598770241),(1479,12544348966810664149065),(1480,1711436583582310429),(1481,14094852773211955413023),(1482,96718234970215894479085593),(1483,1540300898462031945),(1484,8301994201055736569992),(1485,1148545463832092847),(1486,12618527815101653434432),(1487,139104396075228),(1488,1720444883154198593),(1489,1585326998728319008),(1490,8191345281055881461918),(1491,959377232891216025),(1492,544992736026779670),(1493,1441220607819128873),(1494,563016481123303480),(1495,4685909895567825682454),(1496,229263879749714),(1497,1711436584387829825),(1498,170432825589798),(1499,11544125607),(1500,1148547113099509926),(1501,129207516225694),(1502,70125113998057619821199513),(1503,8855513644349823500479),(1504,127558852632734),(1505,140203504943311),(1506,17047347391),(1507,140202430963871),(1508,1148548761561604255),(1509,131956429430987),(1510,9298167940976408666268),(1511,76171182081805395611517137),(1512,1148549312391266462),(1513,1441220606745387033),(1514,8191345281055881461951),(1515,122060489179294),(1516,1585320401322909727),(1517,1148554808875720897),(1518,572025879401316417),(1519,77077802713564573532004516),(1520,572025879535648833),(1521,8302034753246813757597),(1522,864788446912536744),(1523,594279229125681134248801173704),(1524,170432825442326),(1525,123159329726664),(1526,8892393607402762928297),(1527,72845197051658138817970329),(1528,9298240005718681542853),(1529,129207516225727),(1530,1711436585126027349),(1531,10331185593157197168660),(1532,1148544913472209071),(1533,1148538315328725166),(1534,1697995613017899200),(1535,886396504000112932019616595986),(1536,1396182411851186241),(1537,127558852591784),(1538,1139532766213669020),(1539,1139541563380416668),(1540,68727597834305),(1541,75264155603631956639121576),(1542,106114147655833),(1543,176480005750849),(1544,130304477339796),(1545,572023679236948024),(1546,1035951070872600615),(1547,170437188583527),(1548,130306423758996),(1549,17114316895),(1550,1148540515224502446),(1551,972894628306198681),(1552,121510733455532),(1553,28253823041),(1554,14094456525172545388606),(1555,1085494517682479270),(1556,66527030845496),(1557,9150593986731289845845),(1558,126455112474729),(1559,945824577541351404649922805790),(1560,463924643997827145),(1561,140203236245679),(1562,13208350699117684842537),(1563,1148541613863608494),(1564,140203907621057),(1565,1720498215843782766),(1566,37782510941170765742407705),(1567,136904701452472),(1568,139103053717693),(1569,16980476117),(1570,105563317805113),(1571,1121528264047001753),(1572,1071985917487833255),(1573,120960977666261),(1574,12765709898993914953754),(1575,140203706032287),(1576,1540357530626621534),(1577,1013427025690697876),(1579,74961665957372108964798664),(1580,1148550411634589886),(1581,1085498367650693201),(1582,72846562326909969168187560),(1583,1085497266528575663),(1584,1053963823470985419),(1585,1693479915003781176),(1586,140203907334319),(1587,8855446054064213532768),(1588,8560226110537645736072),(1589,3088731),(1590,846777896626626708),(1591,1148547113099706558),(1592,1044947826982305928),(1593,120960977510554),(1594,16980517037),(1595,72846303896839356083912840),(1596,16980517089),(1597,26307313727),(1598,9298194960917522522197),(1599,11438062316067214393456),(1600,1071985918763294925),(1601,8892344075504651509961),(1602,140203236483279),(1603,1117009262800502852),(1604,123159530414173),(1605,15033426015),(1606,17047486559),(1607,572023680109625406),(1608,208923115651197),(1609,1148548761762930863),(1610,15705358435),(1611,1080990367828803655),(1612,1144046261780742239),(1613,1035951068121186399),(1614,1144052858850607199),(1615,25234964584),(1616,886437612311621332145198137440),(1617,128658296529007),(1618,14094393462683536973886),(1620,1148550411030372527),(1621,7121298997547969536153),(1622,1860125198797209698),(1623,108207716346633461786214464),(1624,230905965428798),(1625,13422616647),(1626,1053968770869780564),(1627,1878133000236826722),(1628,1080994217730908366),(1629,1085491219281748157),(1630,990912328102305951),(1631,1878139599186641088),(1633,1053968767917219944),(1634,14020606465491333939308),(1635,25569517662),(1636,58337681405931763935813792),(1637,138554573144173),(1638,105564391481393),(1639,114857324944418279247052926),(1640,128107333427397),(1641,1697985717815205950),(1642,1711499815500619836),(1643,1148548761762652315),(1644,9187550533527279288494),(1645,208920095203420),(1646,122060556427461),(1647,12885925949),(1648,114856808354504021608505404),(1649,8539463956008799810529227109621858),(1650,1121528811856789657),(1651,1080995317913796767),(1652,70729244569205990925131837),(1653,1085497267535339696),(1654,10201538617),(1655,206716307046465),(1656,139653682085999),(1657,1878139599186640988),(1658,207274854154332),(1659,9335133493865227976861),(1660,140202632274095),(1662,120409745252511),(1663,9298240005711164407900),(1664,1736787),(1665,1071985367463542883),(1666,230910327758940),(1667,93998151876082978835996697),(1668,1121528811856863385),(1669,8707709976289488486569),(1670,1053947874042003513),(1671,140203504705711),(1672,8707723493685574607012),(1673,1080992568865448047),(1674,1572927),(1679,8892393620047616549039),(1680,9408924974858399916207),(1681,14020606465491333939292),(1682,8634112164370051965032),(1689,1085480772847411358),(1691,120960977551509),(1693,72846082657525255842046111),(1697,1148544911861473449),(1698,1080969472074784872),(1700,25637666926),(1702,116561118134335),(1703,188022797279257),(1705,111228259710937055728861288),(1706,131954281152575),(1708,103371644034197779305365586),(1710,12618626872300136022098),(1711,12618608857901358104658),(1712,886434589628002243432791425120),(1715,139652204838995),(1717,120960977551516),(1718,9298240000213002199125),(1720,138544975421525),(1721,126456722931775),(1723,136904298733721),(1724,120960977510549),(1727,9298240000219713241181),(1728,127008559980710),(1730,1711491017931202620),(1731,1040454121147400350),(1736,869299194305052841),(1737,631424382291846668308163641519),(1738,127006881996971)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x222429c3ab10a5 0x6942ed80898846 0x26c0e5838e98ab 0xeac2d385ab0a3a) (w 0xe3a62ac95f18aa 0x29d62d38a7517e2 0x3154653c3af1131 0x7546888c2098ab)) (q (w 0x16ac53a8c4b03a6 0x257c28e80890756 0x31542eb85d9194e 0x11bc2248cdc8113) (w 0x1cbc3d441d387f6 0x1cbe48786fa83ab 0x358438f8bd30e95 0x1c0435d8ce30bf2))) (q (q (w 0x1cbc66d490f8df6 0x1caa397c3db192a 0x1d2c38987410d7e 0x325439781d494eb) (w 0xc3469b472f8fc2 0x163c04d836d0722 0x29543af4c4b92e6 0x1bec380864b0bf2)) (q (w 0x1c863908b8d0de6 0x315638f80670f15 0x19e3c480670e39 0x178c01e872118a9) (w 0x312c27e8ac9012a 0x9040158a750e5e 0x25cc2658c9503aa 0x216c2ad8c65032e)))) (q (q (q (w 0x2f6c0e980890fc2 0x114c1314089994e 0x336a2f1c5d70bb2 0x33f45ea83db121e) (w 0x75401884530bb6 0x216c0e98c9503ea 0x2242f185270fc2 0x2a20e9c96b17b6)) (q (w 0x169c3f08089183a 0x175a054c1d3075e 0x224054856b183a 0x2f6c27c865a8113) (w 0x2b9a044c08908a2 0xa4427d40a9875e 0xd744d8838503a7 0x2f6c2f1819d032e))) (q (q (w 0x216c2a685d909f2 0x756044888f0892 0x98c0ce81d30d49 0x2fcc5ed84530baa) (w 0x2f6c3ef82bb0112 0x1b5436d838a86bb 0xeac2d380a70baa 0x2244af81d506ba)) (q (w 0x2cc42298bd083ab 0x2240ea85db0bb2 0x1e3c0a18bd28113 0x26c2d641d58e46) (w 0x289c1d782070f8e 0xebc5bf804d040e 0x178e26285a886bb 0x277232dc1d50f6d))))) (q (q (q (q (w 0x118422f80e901da 0x336c3c486ff0d62 0x1d0232dc65b0f3e 0x1d3c3a3875314f6) (w 0xf6c61081670cb6 0x684252829307ae 0x61c5ed8ccb1866 0x1fcc4af80890ad2)) (q (w 0x108c5478385139e 0x7543a7465b86ba 0x15a42eb41d58f6e 0x90c0a18b948e43) (w 0x1cbe3c9873d0e4e 0x1bf44a188fd0e65 0x149c3cf88c319b6 0x332c0ea87490bae))) (q (q (w 0xd7454783db080a 0x22446d865b17b6 0x19e03387488cb7 0x2f6c32d8391007a) (w 0x126a32dc35d151e 0x36c1ec890f8526 0x2f4c38a49dd8bbe 0x29d6077871c944f)) (q (w 0x1e24513835908ca 0x1c0435885f90e92 0x196a513ccdb0dfe 0x2fc232dc0890bc6) (w 0x236c2d48ae792be 0x1e7a32dc65b0112 0x114c1a34a27944e 0xd1e64285d70bb2)))) (q (q (q (w 0xf6c01884530d6d 0x7541a38569144e 0xebc2d28c8512be 0x11bc32d808917b6) (w 0x2cc609684a2944f 0x289c1c781cb0cb5 0x12f42a983468397 0x72e04481cb068f)) (q (w 0x2b9c14782051805 0xd1c0e5865b0112 0x1b542b741cb8112 0xd1e0e580890aba) (w 0x74a32dcbf318dd 0xd1c018828f1b2a 0x157432d845108a6 0x2220e5c0890396))) (q (q (w 0x2260e583ab13fe 0x25520e5c4050721 0x34dc0e5434781f2 0x2246c9828f0526) (w 0x112428e89048cb7 0x171a32dc65b0112 0x196c01849058622 0x1d9232dc45108a6)) (q (w 0x25563db8793122a 0x166c372883b0b6e 0x1ed453d87ba944f 0x332c51387630f22) (w 0x2b9e1ed8405144f 0x112421184a70cb6 0xa3c55a465b8112 0x114c22889a31782)))))) (q (q (q (q (q (w 0x15a45b64ab58cb6 0x289c46187f316ff 0x196c55a83db080a 0x196e04484490846) (w 0x289e044844904c9 0x26c6398ac90129 0x196c3f08453144e 0x3b41a98a08812b)) (q (w 0x1d4c230845f17b2 0x1ac45898cdb0f26 0x327c37286ed1076 0x59c3f9818716d2) (w 0x129c04a83db1842 0x1f8404484490846 0xa3c13240958cb6 0x25404484490936))) (q (q (w 0x1cca1a9c65b0aa6 0x6cc4b94a0983e2 0xc41a98c210367 0x11242298451012a) (w 0x175c04ac65b0aa6 0x1e4c474876486a7 0x20ec4a185b70f6e 0x1e742cd86e50dd6)) (q (w 0xf4414886b68cb7 0x1d6a55ac0950d6f 0x196c3cd8b13896a 0x154c0448ccb0f3a) (w 0x10141ed83530a4e 0x31142cf4353956a 0x1ade1fd86b68cb7 0x268a04ac09506a6)))) (q (q (q (w 0x6745a443539b26 0x2543f982f505de 0x25604a855d0bae 0x1e443da820b0f4d) (w 0x1e624d1c7630f5e 0x1e5c3cd875b15be 0x268c2cd86eb0d7a 0x33dc4e749a39996)) (q (w 0x1f044d14ab596ae 0x2245138c73156a 0x2b9c2248453012a 0x108c04a80890f82) (w 0x30243d449a38892 0x6e44b94a278e96 0x137c10e4ab58ab6 0x20ec32a8a5b171a))) (q (q (w 0x89c2cd86e50dc6 0x1e643a482af095e 0x21c3cf87970eb6 0x108c04a826518e6) (w 0x268c3f080890892 0x137e55a8030843b 0x11242298451043a 0x268c04a808902c2)) (q (w 0x76210ec0890f3a 0x156c0d94ae7809a 0x114410e8c210fe6 0x25404481610892) (w 0x3a45b041b39346 0x268e2948796843b 0x2d5e04481b318ad 0x1ea5e8c4af0eb5))))) (q (q (q (q (w 0x16dc4cb4bd38022 0x1b94375883b0d7a 0x2f563e08ccb0b36 0x1d943d88bd11235) (w 0x215c2fe491b8f52 0x1f6444045fd8df6 0x166c37286eb0d7a 0x11fc25782af0f26)) (q (w 0x10143d487650f62 0x336a3ecc09516ae 0x22bc3a54bd987b6 0x5425edc59b17a2) (w 0x2f6a0dec1bd022a 0x1f645ec86fb10ae 0x16da3ecc09516ae 0x2f5a2fecccb0bfa))) (q (q (w 0x16444b98bc9066e 0x1af42db891a97b3 0x167c37286eb1076 0xc4130828503ce) (w 0x13f45ec85270ab2 0x2f5465481bf15c2 0x29c0448c2107b6 0x200c20280950366)) (q (w 0x1f665ab84030fb2 0x1f6448dc0890f39 0x2b866738cd68fb3 0x6ce0d986b70fb1) (w 0x1ade25484af0ec1 0x25923ecc3a91531 0x2ffa4b2c5d70ab2 0xe402d85950652)))) (q (q (q (w 0x260c36482c114b6 0x1bac35e8677055e 0x12bc2cd86e3110a 0xf5c14881ca8073) (w 0x170c28a80ab016a 0x2ae0d984050b7e 0x1d0205aca270f49 0x72e3b087651812)) (q (w 0x108c01cc2970071 0x2ac04a80b50396 0xca6224808904ca 0x20ec57f89151a45) (w 0xf6c4aa859b0dca 0x2d40e584af0652 0x112421180950156 0xe8429986528157))) (q (q (w 0x203c4428a5b0d92 0x72e25582af0ce2 0x62e53e8b2d0315 0x72c16082970d49) (w 0x1ed415784ab06b2 0x2ac3b187910f4e 0x114415d84230366 0x2ae0448449012a)) (q (w 0xdb427b81750b19 0x308420183cf1362 0x6243a44175880e 0xf5c27e80870f3e) (w 0x5840ba82f51526 0x2ac3f084510a9a 0x2540d980890892 0x5d604a87968157))))))) (q (q (q (q (q (q (w 0x118c0608063149d 0x29bc1ac8533058a 0x1edc54282af1306 0x1af433b87930eca) (w 0x1ac437188850dd6 0x13da031c59b0dda 0xf3c2db815f09fa 0xe413283db1842)) (q (w 0x15942cd86e51076 0x1adc0d9823900c6 0x2ac1358175030e 0xe621184490112) (w 0x1d6a031c4fd13c5 0x114c22880310072 0xe40b084de8073 0x112404a845308a2))) (q (q (w 0x118a01cc0ab0112 0x2a0c1d085330d8e 0x20ec4428a5b0d5e 0x57e33986710cee) (w 0x30841e7806314f5 0xb0414b826507b6 0x27f43dd842302be 0x1fcc15781870156)) (q (w 0x2543d384ab0366 0x1d8c224879106b2 0x2ad2031c0890072 0x1fcc03187b502c2) (w 0x114404a80890072 0x175a01cc0ab0892 0x18e01c81b30aca 0x2b2055c5651925)))) (q (q (q (w 0xe40d980ad85e6 0x1e7c2028b8882bf 0x12420e5c1b30072 0x10b430685350252) (w 0xa5c13283db1222 0x2a0c1ac82af0582 0x19dc372883b0f12 0x1bb435886eb0d7a)) (q (w 0x2afa15dc79b0b36 0xb0602b81f31566 0x2f40ba82bb0eb5 0x18c0af81cb0062) (w 0x25404487c10112 0x18e0d98039111e 0x18c1fd80391711 0x2fda01cc91b0366))) (q (q (w 0x18e2d186ed0c52 0x2dd204ac4ed0f31 0xadc14a415f89a6 0xc1c180845e82eb) (w 0x73c0e88bde8367 0xe1469b82eb0042 0xa844af851d0722 0x114c22880310072)) (q (w 0x1f0467a859a8397 0xf3c1ed803902ea 0x72c20280891996 0xa2a0e5c0390542) (w 0xa4c65f815f03fa 0x17541c88d371796 0xe143f681090332 0x1f042cd86e508a6))))) (q (q (q (q (w 0xe40e5895f0ad2 0xf6c679415f8112 0x257c2cd86e502be 0x2240e585690f82) (w 0x114401880390542 0x57e044879d08a6 0xa8401c41999316 0xaee10489c28397)) (q (w 0x1fb432d8cbf0dc9 0xc45b581990072 0x57c39085d70ace 0xf4c5708ba4858b) (w 0x66467f415f82be 0x57c1ed80890f82 0x2243ce81cb058a 0x57c153803882bf))) (q (q (w 0xfec22483d10522 0x6662b7815f82be 0xc40af85650da9 0xa9e22884530332) (w 0x1e2438e82c11505 0xac5dd42c18f36 0x1e7c1608796858b 0x1b8c41d87e5110a)) (q (w 0x1f043ce859b0dca 0x2b41628031017a 0x6644ab84050112 0xe43f6815f054e) (w 0x1a12056c0390542 0x2b60af80ad0892 0x196c3a888df0e49 0x57e58a86490dca)))) (q (q (q (w 0xf401c87ed00cd 0x12fc0b040678722 0x66614983d882c3 0x19a0bbc1770159) (w 0xf6c0af40678396 0x1f8401c87ed00ce 0xe41508089015a 0x1d4142406782ee)) (q (w 0x112464140758512 0xe601c80ad00ce 0x1adc3ae84b50f49 0x2262638b3080cf) (w 0x69a056c52d1571 0xe43b6415f8352 0xaa415e835282ef 0x77408c8d02834f))) (q (q (w 0x1ccc0fb8d151852 0x15a40d3875b0112 0x221453282a90fca 0x114c228859b0dc6) (w 0x2263a481770846 0x12dc2b48b6d0e65 0x1e74044879b094e 0x1e5c40c8ad68113)) (q (w 0xdcc37586bd192a 0x2214211876d1456 0x1f0401c859b0dc6 0x1e743cc879b0112) (w 0x69e2628b7e8113 0x1a540ee88a514c9 0x15d43cf41cb8c96 0x2eac48888e7164a)))))) (q (q (q (q (q (w 0x72c33086ad0d9e 0x1ccc66681e90486 0x69c3a487890eb6 0xdcc16641cb8ad2) (w 0x72c51681f78e92 0xe403081770846 0x230a0e5c79b0112 0x7dc3b641a7834e)) (q (w 0x72c0d38423145a 0x226044803900c2 0x2d020d3c4c116fd 0x12ec2cd81cb907a) (w 0x1e74399875b0f3e 0x2240fd8039034e 0x7de65686e2834f 0x2240d381611735))) (q (q (w 0x69e5e8879682c3 0x91a153c1fb0111 0x18b41bd8a7702b6 0x141c28288d10d3e) (w 0x20ec32a8981171a 0x22bc11386e510ae 0x1dc465a87430eee 0xdcc54342478ed6)) (q (w 0x6000851e8583 0xb043c6874d0f62 0xb16372883b0916 0x167c175c1ed0e91) (w 0xa9c12382c505e7 0xe403c84230786 0xb24460416182c2 0x65c43384a312e6)))) (q (q (q (w 0x18463284bd0342 0xe4044855b02c2 0x5865b4808988a2 0x166c1b986e51762) (w 0x31940b081770f82 0x58403c808904be 0x2da403041618072 0x22601c808902c2)) (q (w 0x25145dc41619692 0x22421181610342 0x5860bb86e3110a 0x67c123c2f509f5) (w 0x15940b0859b094e 0x30020b0c79d0112 0x16c5628a5b0a66 0x7740ef812700b2))) (q (q (w 0x7b42d186e30fca 0x30020cfc7431a9a 0x28d404442a78562 0x43c52180be858b) (w 0x5ac10c821b03ba 0x19543f288850bf2 0x1b9437186ef1076 0x35340f688af0142)) (q (w 0xca63a18777044e 0x22ba1a9cb1b0915 0x1f94600437b953e 0xac445783858dc6) (w 0xca43a4835306f6 0x22403c83c309b6 0xe40b082c50846 0x91a0b0c0891a1e))))) (q (q (q (q (w 0x182123c565033a 0x58412380391692 0x8b450040898112 0x291c22f80450602) (w 0x1ac44c08b350b76 0x215c415883b110a 0x20c437286e30dda 0xdcc0f686e7115e)) (q (w 0x22604487f282c3 0x91e252829317ad 0x2d842f3822304e5 0x9cc0b48216858b) (w 0x2bdc16241698446 0x6840158246842f 0x91e2b4808917f2 0x168a180cbcb18d1))) (q (q (w 0x9e2194c1ed070a 0x5bc1f7427994d6 0x19ac1ab894108b6 0xd4e21885ef0faa) (w 0x22143f282a70735 0x1e41b9859b0dc6 0xa9e01c824702ee 0x1f94153842d1801)) (q (w 0x1e243cb859b0dc6 0xe412380790f82 0x4ac1a880ac854f 0x120c2f2863b0faa) (w 0x77c34f805900b6 0x1b940f6824312da 0x1b8c3f286eb1286 0xd5e2ad85d6815b)))) (q (q (q (w 0xdcc01c8b5d00f1 0x97c2ed437b992a 0xdec6878748870b 0x2241ab87c1054e) (w 0xb92153c24702ee 0xfc41f9816d0646 0x3384273857b0af2 0x20ec3608943125e)) (q (w 0x13fc29486e50dd6 0x1dbc3b987c30f8a 0x10c4583416d8ee2 0x1e2c254878e86f7) (w 0xfbe0f68c28879f 0x1edc23f81f70f89 0x190c0ef41f78f62 0x1f9428285070436))) (q (q (w 0x1b8c05086f70caa 0x89c45781ed0dca 0x10c63bb87710e86 0xe4153824700c1) (w 0x1e6c589879c848f 0x1e6c3828732854f 0x12d425b872c88a3 0x494317821e88a7)) (q (w 0x774056805902b2 0x34541b98af703be 0x19543f285f90f12 0x1b9437186ef1056) (w 0x7b424283c30b3e 0xe43b687990e92 0x116e2168a64824b 0x254c3cd81250f39)))))))) (q (q (q (q (q (q (q (w 0x16419841258112 0x180a245c60d0bc2 0x321401844b78a5e 0x176c436896289bf) (w 0x91c044812509cf 0x9c216819e824b 0x1dbc3a187c30652 0x1e2a013c5730ed6)) (q (w 0xdcc5d8419f8582 0x28aa160c59b0dca 0x17cc09487fd06a6 0x221435e88190fde) (w 0x14a41b9847f0dc6 0xd4e2cd86eb1286 0x2bdc10f805913ed 0x17e401181591566))) (q (q (w 0x2b441586550fca 0x120c37286e30dde 0x35cc0f68c290b3e 0xb0425483cf0e96) (w 0xf0c2b9802706e6 0x116a011c1250072 0x8c3cc40278562 0x7b40fd874e8047)) (q (w 0xac60fd87a4815b 0x167c37281fb196d 0xac4056847f0072 0x1e743cc8023024a) (w 0xac60cf876a815b 0x1b9415883530ed9 0x1e43cb87990b36 0xe409285730f82)))) (q (q (q (w 0x1f0465b88ac8563 0xac44b282c1992a 0x22409280ad00f2 0x1dda03cc039048e) (w 0x582056c76b02da 0x90c0f6822708ba 0x1e3c3a787b71ada 0x129c4ee41258ee6)) (q (w 0x177c1318bfd0b36 0x91c04481250aa6 0x8e011803900f2 0x1b941b98a870f31) (w 0x4963cb81ed0b3e 0x8e01181770e92 0x1ec43a9847f07dd 0x353421841618eee))) (q (q (w 0xac603c879e82db 0x2aca011c0230f39 0x23442f4848b00b2 0x94c59043538c0a) (w 0x221449783f506a6 0x8ac114883b0fca 0x1bdc37286e30906 0x13fc1b9859f1852)) (q (w 0x2f3c15b82d8879f 0x1ccc38e84c70016 0x1d6c0f881f3052e 0x1e6449983cf0fa2) (w 0xfb404489530072 0x5dc158878906e6 0x2244a9879b00f2 0x20ec5c187988563))))) (q (q (q (q (w 0x15cc3e0859b0dca 0xfbe0fb87a8879f 0x1e340cf86e50f89 0xb041f783cf0f16) (w 0x98465540ad815a 0x22e40f980310e3a 0x79c61681c117a2 0x1e5c580859f0b36)) (q (w 0x2b40bb8373192a 0x8c01c82470786 0xac404480a700f2 0x2242eb40238f3a) (w 0x2b6123803080f3 0xd4c318809102d1 0x2460ef80590bd6 0x1b8c44280270651))) (q (q (w 0x1d243cb87890b36 0x1e42ae87c102ee 0x9e0118089111e 0x2240138ac70bb5) (w 0x9c2b18078804f 0x224c5bb40238046 0x8c3ce402794fa 0x1e63af878a8047)) (q (w 0x1fe20b4c699073d 0x6620bbc7331a0e 0x1842eb880901b6 0xe401180890bb6) (w 0x22443680ac833f 0x2b601c802300c2 0x1ccc300868d1649 0x131401e879b0eb6)))) (q (q (q (w 0x81c44b81d9094e 0x1e6c0bb871c848f 0x169c2d584c503ce 0x1d243c482470776) (w 0x1cdc60541778eda 0x28f45e5823b02ee 0x33f41ec83db0fe2 0x175c2938953144a)) (q (w 0x67c120803900c2 0x176c05680db178e 0x1c9a0cfc0890046 0x1314479424791be) (w 0x9040bb81170563 0x1842eb85530a4e 0x67c5e38145047e 0x2242ed80db07a6))) (q (q (w 0x51601c8023015a 0x36c0a283db07a5 0x51605680890bb6 0x1c720bbc4c311e5) (w 0x2d0438085f914aa 0x1e240ea81770e5e 0x79c2a98749145a 0x9040a284c30b52)) (q (w 0x18404485db0bae 0x2b45e3819f0072 0xbac37b40238046 0x226665879f19be) (w 0x20ec35e891d04fd 0x14a437286eb1042 0x13fc0f6859d0be6 0x1dbc3a187c30ee6)))))) (q (q (q (q (q (w 0x92a056c7770ee2 0x30a42408353004a 0x14f43e5402586e6 0x1eb4604874c828b) (w 0xfbc05a8373028a 0x15a408540ad815a 0x8c2248af506ae 0x1ea401c81f6816b)) (q (w 0x5146548160828b 0xe405a87bb0f52 0x2d601184490e42 0xe42b983850159) (w 0x116439080b50b66 0x1bda0a2c0230892 0x89c0b0c58b09fa 0x17743a5819703da))) (q (q (w 0x5de3d2855b1952 0x67e3b98ca902d9 0x166a0eac3730a79 0x16441b581d517a2) (w 0x2b42ad85dd032e 0x1e6a056c5b308b2 0x67c0bb80ad1952 0x16cc39080a7028a)) (q (w 0xe40118449016a 0x65c0b040ad8786 0x32a42ee8d0d12ea 0x51405687ad0ab6) (w 0x8c2248721014e 0x97c14240ad816a 0x8843a881b503fa 0x20e44d68b8d0e76)))) (q (q (q (w 0xd5c3da414589fe 0x11fc30a86f5028a 0x1dd43d787a706e6 0x1c8401c80b5015a) (w 0x176a056c0230892 0x8c2248af5034a 0x51644d81dc816b 0x176c1ff80db1155)) (q (w 0x137a0b0c0230892 0xc20bbc161015a 0x11240bb810b15d6 0x1e7c0b080ad0046) (w 0x5862848b0a8217 0x18120bbccdf0ded 0x2220cfc5050a0e 0x154c13580898b66))) (q (q (w 0x42c01184490bae 0xf0c092816c83ab 0x75401c85b304d6 0x2c0c3a141258216) (w 0x30dc044416d8062 0x112408585d70aa6 0x1d02044c023015a 0x1b9445a859b095e)) (q (w 0x11fc6148a87188a 0xdcc018874b01aa 0x5b42b585db186e 0xe401184490bae) (w 0x22604480ad024a 0xfd401285530f45 0x221431f816b0bae 0x1b8c41d86550fca))))) (q (q (q (q (w 0x22bc3d680a10dca 0x1d346868c090486 0xe43b880230892 0x8c04480311606) (w 0xf42044c10b015a 0x2b61a180230892 0x13e405683db0bf9 0x321408585b30bae)) (q (w 0x22601184490112 0x2b62448c7b03c9 0x228a044c0890f39 0xc9c04883090616) (w 0x1645628a65088a 0x77c094812700b6 0x22142fc8af716ce 0x20ac32a89430fca))) (q (q (w 0x1b9437586e30dde 0xdcc3e2824303da 0x1ea43a987770952 0x43c01b80be80b7) (w 0x237405082190436 0x89c121818b12da 0x1b8c3f286e50caa 0x7b42cf86ef0bf2)) (q (w 0x10419880ac8123 0x12042f08059161a 0x221453e802702c2 0x1bbc41d869f0fca) (w 0x12a43e286e50dc6 0x2443a1874b06e6 0x136c22c85c900b6 0x5ac1fa80248083)))) (q (q (q (w 0x19543f288850c7e 0x1b9437180a11076 0x966aa81ed0b3e 0xffc57a8a3f1979) (w 0x2d42ed80310046 0x1e7c02dc0230892 0x1046878c368123 0x8c224895700b6)) (q (w 0xc2020c3c30072 0x104044405b9792 0x24604880888083 0x1dcc3a780250f49) (w 0x144c36e858a804b 0xe44478024815b 0x244011844912ae 0x16a012c0890082))) (q (q (w 0x94055879b0a9a 0x22402080230892 0x22401184491786 0x7ac39240258f3a) (w 0x32fc3668d528083 0x149c25384c51996 0x112447789530bae 0x8c012806106ee)) (q (w 0x1ffc399405b8072 0x16c3cd40898e92 0xe4224806112a6 0x4ba02dc023004a) (w 0x2b440cc84a111e6 0x18402d8af30e42 0x8c01c80250892 0x32143908bfa80b7))))))) (q (q (q (q (q (q (w 0x8c224803900c2 0x1c22011c05b004a 0xc16340259846 0xe60d9829c8007) (w 0x16e06180c103bd 0x16fc048c4131585 0x307c04240ab8b82 0x2160278207075e)) (q (w 0x2d619e834908f5 0x1e7a05fc0df04d1 0x3e4143410b9356 0x35c02e81cd01be) (w 0x82087c2090016 0xa0a092c80318da 0xac0da814f10d2 0x4c40a74127805e))) (q (q (w 0x26ac1ee878482db 0x221451c87a08317 0x1e243ce859b0dc6 0x43a0ccc7c10eda) (w 0xedc0298199099a 0x16ea087c3ad0766 0x2cdc3c241999356 0x20ec44281990f26)) (q (w 0x66664f86e50dc6 0x6620e6c023094e 0x98443441998f82 0x70445c8bef10fe) (w 0x88411a81cd0332 0xeb41d983b700a6 0x43c011820900e2 0xa1c130805c8333)))) (q (q (q (w 0x43c10480710332 0x1df459b8788821f 0x7361af82d88333 0x4e425041d58572) (w 0x37c14182b703ef 0x1c40ec81270062 0x43c26382090016 0xadc638423f80de)) (q (w 0x4b40da814e8497 0x2c14f81d484ff 0x76214ec10f098e 0xa7440186d903ee) (w 0x1bc03880310572 0x82408784c704fe 0x92c401406f8016 0x131c037802d047e))) (q (q (w 0x82037c00b021e 0xc4c038c8031992 0xadc02482dd05b6 0x1bc06f80f91372) (w 0x17426382090016 0x7de0e880d6821f 0x3e44dc810f0016 0x8fe037820900ba)) (q (w 0x1e0c59b892b11f1 0x62c1c0424b8eea 0x2cdc3b4418b86e6 0x1b8c41588850316) (w 0x1e24125859b0dca 0x92c11a85c68497 0xc5418b830d01b2 0xa7c16b834d06ca))))) (q (q (q (q (w 0xf426784a700a6 0x1e7206cc0df00e2 0x364154876d161a 0x2c07c89b90092) (w 0x129c03780530412 0x4a06cc23f099e 0x2404515424b8046 0x1b8c4428198853b)) (q (w 0x17ec59b41998b36 0x6643c18c2b084a 0x2ea43b441998f12 0x6663c481990eea) (w 0x3644ac80e5020a 0x1bc02982090016 0x8fc267824b094e 0x3e402e406f821e))) (q (q (w 0x82037c06f174e 0xcdc17b40d9823a 0x43e6688295061a 0x82402480ff1371) (w 0xb0618e841a847f 0xb5c08e829f0041 0xb1e017833b0262 0xd7c65c83150b8d)) (q (w 0xa7c16d82d7099a 0xdcc1c18c2a861b 0x133c193c76d190e 0x245c01e8bbd094e) (w 0x2c098802f1972 0x66c05384cd030a 0x6ec5de84c70262 0xc340108115023a)))) (q (q (q (w 0x13411f8235116e 0x2c104806f0102 0x6d411a8074830b 0xaec07c82b50062) (w 0x2c104806f0102 0x261c3e08ad480eb 0x97c4348787128e 0xaa411a88b700ea)) (q (w 0xad401881b5056e 0x13411f82bb01f2 0x1bc00582090102 0x4c08a80d680eb) (w 0x4e0118009180a 0x1d45f781a11165 0xad401881b50026 0x3e445b8185056e))) (q (q (w 0x13411f82350576 0x2c104806f0102 0x1154011845680eb 0x612194c2b5030b) (w 0x6ec5de84c7058e 0xca41868021022a 0x8fc45b823500ea 0x1bc15d80f90016)) (q (w 0x2c45b818480eb 0xb1e03782bb01f2 0x62c23089ab0eed 0x1b94376882b0d62) (w 0xb5c14b8326861b 0x129c26384cf0496 0xb1c4f083450676 0x204026803d116e)))))) (q (q (q (q (q (w 0xb1e037800b0412 0x30ac0c584250d11 0x2d0a16bc7750f06 0x22140c587690732) (w 0x1b94371830d1056 0x1e2416b830d8b36 0x662193c4a70332 0x1e243e082d7061a)) (q (w 0xd8415a82dc8333 0x22dc19381990016 0x824040804d007a 0x1bc15d80e50016) (w 0x2ef216bc9a700ea 0x84186c1150376 0x131c15c82dd06be 0x82194c23f0016))) (q (q (w 0x2ef408a82b518e2 0x134004824b047e 0x2c45b82090102 0xf42198c32900de) (w 0xd7c17482df0632 0x92c19881bb0042 0x8fc45b82d70012 0x8240378081009a)) (q (w 0xb5e19482c70016 0x92c1e88bcd16f9 0x16a40cc42df8012 0x35c08a802106ce) (w 0xb7c072803d16fa 0x1d416382b70526 0x20445b823f009a 0x1bc15d800b0412)))) (q (q (q (w 0x35c267832681af 0x22dc15b829305be 0x394026803d047e 0x20416382bb00ea) (w 0x35e037800b0412 0xb1e26684cf0331 0xdc418981bd0041 0xb1c16dcb7d05b6)) (q (w 0x9fe13f8030858f 0x3e40058209098e 0xb7e16b806f0576 0xb1c004824b05b5) (w 0x1d416b80d705be 0xaec01e804d01ca 0x2c04088b7047e 0xb62004c06f0412))) (q (q (w 0x1d60058367053e 0xa7c1e8831505b1 0x2c12580750602 0x35e1d98185076e) (w 0x35c0cc84cd00e9 0xecc1db8077024a 0x35e1048009075a 0x2c0de80750041)) (q (w 0xedc0cc80758412 0x8fe00483ad0766 0xedc11f84cd0331 0x8fe00483ad0766) (w 0x6d409381d71779 0x1bc005820900f6 0x8fc125803103af 0x35e00483b701ae))))) (q (q (q (q (w 0x8fe266824b0331 0x5b6104800b02d9 0xfb41a6880b0af9 0xa5c1c082d91afe) (w 0x1bac1c1882b1286 0x166c1b987970dca 0x8c3b6879d0f12 0x6a40e081990f82)) (q (w 0x8fe11f816d047e 0x241d683b3076e 0x269215dc00b0056 0x1bc104804901fe) (w 0xedc005823e858f 0x35c01783ad0766 0x35e00482c70576 0xe0453283ed1939))) (q (q (w 0x1b94371882b110a 0x1e743c4859b06e6 0x6643e080230eda 0x20ac6b883808333) (w 0xdcc4f78693047f 0x5b215dc76d0f12 0x6640e082bb12ce 0x35c15482cb0592)) (q (w 0x241d683b3076e 0xeb41d982ba81af 0x75e0eb816c8333 0x22140c58b430ed1) (w 0x166c37286e31056 0x30ac21285508577 0x1e2415d87750f06 0xaea164c4a70577)))) (q (q (q (w 0xb240eb81c10f82 0xedc1d981990046 0x35c0728009075a 0xb1c266807481af) (w 0x166c11f86e48333 0x1db43ce878906e6 0x35c15481990f82 0x241d683b70766)) (q (w 0x7641408bbc81af 0x6660378209134a 0x1b8c41188a10f41 0x1e740ebc7890b36) (w 0x61449485dd0f82 0x9ec0b6802f0346 0x49400483b70766 0x8244d280f9058e))) (q (q (w 0xf40cc813900de 0x6142ef423f81ae 0x5b401781a30342 0xa1213dc0090766) (w 0xf40cc8139047e 0x7320ccc20901ae 0x66443481cd856a 0xb1c092800b053e)) (q (w 0x35c01e89a501f2 0xc20ccc06f0412 0x6d40e6c29f039a 0x4940058199029e) (w 0xf44d280f9058e 0x666037820901ae 0x8fe4d589fb08c1 0x1ddc3c283dd114d))))))))) (q (q (q (q (q (q (q (q (w 0x166c37686b1047e 0x129c12587890f3a 0xeb41db83b30332 0xf44d280e50012) (w 0x35e037820901ae 0x171442a83150835 0x70426688bf10e2 0x241d683b30412)) (q (w 0x4c20ccc235058e 0x8d40048077024e 0x824005814f01ae 0x1f043c38ad4824f) (w 0x31c41548c070026 0x9ec0d1819b1392 0x49c4d2816d01f2 0x53c5de81150042))) (q (q (w 0xedc03782090016 0xb1c00483ad0766 0x732009c0d70332 0x82400589a501f2) (w 0x984143406f80de 0x840fb806e824f 0x2c00981bb036a 0xa32009c2c70412)) (q (w 0xc3c482406f8282 0x1c2098c235052a 0x8403b811d1246 0xb3c1658131024a) (w 0x82400580d70026 0xc32009c2c70012 0x5d2038c013098e 0x4c26383b30602)))) (q (q (q (w 0xa7c15b80090016 0xb1c03880210026 0x2415b80748013 0x261638013098e) (w 0x3522009cacd1961 0x6243aa407193e2 0x4c6241869e80eb 0x1db43be83dd0f11)) (q (w 0x3ae1f180ea82db 0x2cda0c4c3af1579 0x654460419980ae 0x192c2c181dc8347) (w 0x1d4c1f28742839b 0x8fe1b9898e83ef 0x1db20e6c1cd0df5 0x254438e427b87ca))) (q (q (w 0x173c140c7090c96 0x16e214fc7950e92 0x162c27e8cdf039a 0x127408c812f032a) (w 0x20543cf829f0a4e 0x23cc2d481e710b2 0x8fa0cac4bd0b92 0x17720e6cd670046)) (q (w 0x4bc0d081a308d2 0x68625e8553093a 0x23cc0d081950f41 0x219a0cacc79097a) (w 0x236a0d0c1950776 0x1e220d0c1a1040e 0x28b41d141a3832a 0x12f440a81950342))))) (q (q (q (q (w 0x1d243c388d4853f 0x28b414f81fb0e3a 0x12f440a8d010342 0x2abc08541a1832a) (w 0x6540d083db0046 0xa7e14788c483f7 0x265215ac2270ea9 0x7ac00280571096)) (q (w 0x32743b2825501de 0x1cf43c987530f7e 0x290c01d42bb8e4e 0x17a453b804700b2) (w 0x6b430288d10c3e 0x17e44a8871115da 0x1c24387864b0d2a 0xdf4126888d085e))) (q (q (w 0x1bcc1f883f3075e 0x192c503403b875e 0x15c21789cd0e12 0x1c4c395804783de) (w 0x237a01dc3af0076 0x1403586250fca 0x1d9c0c486f301de 0xec3aa873f0e52)) (q (w 0xaec3c483ab075e 0x7ec55783af0756 0x12f440a819507b6 0x12f414f838a8077) (w 0xee1ed81fb0076 0x626384864b12a1 0x66400280571549 0x1d4c3c2876501de)))) (q (q (q (w 0x6b6393873d0f26 0x254a15dc0230dc1 0xde441988ff0846 0xaec3a3871b0ef6) (w 0x216c0f38207035a 0x2abc01d802311b6 0x65425e881503f6 0x223201dc96b07b6)) (q (w 0x237c38d41898312 0x292466d41ad8e8e 0x27320fdc7490e3a 0x66438e42bb9326) (w 0x1d240c4871c858f 0x81c25e88150346 0x8c3be41a391b6 0x664165c7a10593))) (q (q (w 0x18fa167c6ad0d2a 0x3bc23086ab1076 0x13f44d042d78076 0x1a4c1a6883b0b12) (w 0xb3c3a28b3708be 0x1d54011855300ae 0xec25e881505ae 0x81c38e403b8346)) (q (w 0x1e8201dc03b11b6 0x7c0e141a38346 0x254c0d142cf86da 0x6543c4803b0846) (w 0x68e5c288808077 0x68c21785951279 0x1c3216bc5310956 0x138462642d9941e)))))) (q (q (q (q (q (w 0x143402280350d3e 0xdd41bf83090d3a 0x6431086c51056 0x5cc05183090bda) (w 0xdd459485b706fe 0x167201ac83b1056 0x303c4ef42db907e 0x20444c482c085bf)) (q (w 0xb3c62e430190ea 0x14d450f42cf92e6 0x1a7a186c491091e 0xc3218cc5e90902) (w 0x167a186c0590ffa 0x103c1c6429d853a 0x12c080807c864f 0x1afc2ca826e8097))) (q (q (w 0x9be212869080fb 0x127a194c4231399 0x13344c643318982 0x10ec18643378382) (w 0xde436482af126a 0x1842186c8130952 0x221440983971596 0x48c0ee825104a6)) (q (w 0x9460f886e30fca 0x11920d9c1b306fd 0x5fc0e2425381de 0x98412f8b51051a) (w 0x176c059899c86a7 0x13521a9c353050e 0x21d462383530762 0x804408823510c6)))) (q (q (q (w 0x1e2c331875c86a7 0x1d9a1afc71f0f4a 0x1ee43d987ab0416 0xd9e02785148417) (w 0x176a1b8c3790791 0xe0e3ef85d90692 0x13d2166c2cd0e91 0x143c2e081790a9a)) (q (w 0x261a0bccb9f12f2 0x20521c2c5c3082a 0x11345e1438d86a6 0xe5e5818d0f0062) (w 0xd3e1ac83e1069d 0x17421d1c2091091 0x13ea1e7c5cd0322 0x8c3a243d3976e))) (q (q (w 0x221c59c43d98eaa 0x205c59e43ef8872 0xea419343f19672 0xe545034327809a) (w 0xe5641187e5139a 0x7ea209c68f1399 0x10563c4879f13ce 0x10b63a588df0e3d)) (q (w 0xd046c08c491009 0xefa218c55512ae 0x111623c847706d6 0x112628883690b11) (w 0x184c292831b0721 0x27f426081fd1822 0x2ec06d828288ab 0x157c09c8b8b01ee))))) (q (q (q (q (w 0xe4414781d30942 0x27cc4bd81d916aa 0x11540fe8c110a2a 0x14942a589d481ef) (w 0x3dc60c81fd1822 0x53207bc4550ac2 0xa540ba8499001e 0x158400f831113aa)) (q (w 0x8400788b0829b 0x126a22ac31b0542 0x3c15b817509e2 0x53401081bb02a2) (w 0x145402681fd08aa 0x53607b81d1009e 0x20ec41185b71849 0x331a22bc6e50dc6))) (q (q (w 0x1e0c3de85b70872 0x90422b859b0f76 0x107407e8b030506 0x267c4e6441d87b6) (w 0x1e0c21c837908af 0x2fa222dc7bd0e4a 0x79222ecb390dbe 0x1f9422e872900ae)) (q (w 0x116c2cd86e31046 0x99407e82830482 0xa3406a847088bb 0x2c0c4ce828288d3) (w 0x107422e826118de 0x1a9414a82f10062 0x47408c812d092e 0x1454010800f0376)))) (q (q (q (w 0x13f407b804f009a 0x131426384a703fa 0x274c2eb42f19006 0xa1220ec02305ee) (w 0x8e417b445d978a 0x125414a841d08ba 0x134007811d092e 0x262429081250376)) (q (w 0x7f440182f10a3a 0x275211cc4c70982 0x125c2498147036a 0xa54260851d03fa) (w 0x1340e8800f10ea 0x7c188831d0722 0x4720a3c4c70472 0x3dc24a804d001e))) (q (q (w 0x130428e8b650db6 0x3da11cc4c70636 0xe2443a40f786ce 0x3dc4c48125009a) (w 0x13040a3831b0472 0x13422a40f783fa 0x262429081250302 0xbda0a3c1fd0636)) (q (w 0x126c4c2856d0046 0x3c09682b702ea 0x14840dd81510292 0xbc618e88748473) (w 0x4940c0804d0471 0x51c4c482f10a42 0x3dc0a681fd1082 0x5d42348bc0828f))))))) (q (q (q (q (q (q (w 0x8402681bd001e 0x2b240fe8803024a 0x3dc0a6851d0382 0x7444c84239828e) (w 0xc740ba8391009a 0x14740e082390622 0x51c07b814d03fa 0x1340e884548473)) (q (w 0x8e418d8ac9024a 0x7f407b814d028e 0x3d631980f481ef 0x51e26081c10291) (w 0x1ed20a4c37907dd 0x15c14e414d8a56 0x746394877903e6 0x8e60188bc115a5))) (q (q (w 0x1ca2178cced0b3d 0x208c038436783e6 0x298c43a40718dc6 0x4c0e8438981ee) (w 0x49c154878708b6 0x4e412082390942 0xa1c4c481b50282 0x494059887d051a)) (q (w 0x21d418e8a5712f2 0x7f41c48c1103b2 0x4e42280f7046a 0x3e45e288690239) (w 0x6ec146828500e6 0x21d418e81250042 0x4c11a81fd1312 0x106c0dd85ca823b)))) (q (q (q (w 0x21d418e89890042 0x3dc08e82350046 0xa9c2cd411d8026 0x21f405985c4824f) (w 0x8d40fe81c110e2 0x4fc57482388273 0xa3414381b50282 0x145407f804903b2)) (q (w 0x8d40098139023a 0x4ec252401383fa 0xf943be411d8936 0x4ee07089588273) (w 0x4fe2ae83d31771 0x148208bc181022d 0x11cc5b885bf062e 0xa8416a414192f2))) (q (q (w 0xfc3f54181856e 0xdd45938b8f0086 0x1eac0f18754836b 0xd6412941d1939a) (w 0x8e6368845e83c7 0x8fc578892b0d91 0x94e3ab87690ed6 0x2cba16ac9890b81)) (q (w 0x1e641578adf00ae 0x1e6c3ad87970e3a 0x18411f83b5062f 0x2441c24389874e) (w 0x132c1c4809196e2 0x28345a24385898a 0xe7c21286de8713 0x247c57843d38736))))) (q (q (q (q (w 0x5a60b4861a87df 0x78a20ec44f0061 0x1c0c44e444f959e 0x1cdc37c4455964a) (w 0x71205bc0b70402 0x116e143828d032e 0xd240c240af815e 0x176c2ec8ce70693)) (q (w 0x11a625c8b2488bb 0x44a20ec44d0839 0x22f437c410d821a 0x8d4438851b0b0e) (w 0x11361008c3e8227 0x2b6a238c04914a1 0x24e447f448b884a 0x222a248c05703de))) (q (q (w 0x145c05b42d985b2 0x8d44fa8811130e 0xb5611e82d4816f 0xb062e182c10b81) (w 0x11a2191c32306b5 0x1f321adcaf10da2 0x7ac22744698406 0x282c53c40ef81de)) (q (w 0x222a227c2491742 0xecc23e44938872 0x97c1454495820a 0x2cc5f344978372) (w 0x1b2a24cc36f003a 0x12cc18a827d12d6 0x170456185a9003e 0x2f4c1dd427d8b7e)))) (q (q (q (w 0x1c2432881d0893b 0x1e1c11f86190b2e 0xa520e8c1a1192a 0x23ec1e982970552) (w 0x17dc34c807902c6 0x32542cb861b0ca2 0x1e414f817480f3 0xe0c0e683bb05ee)) (q (w 0x25ac44b81d10b92 0x231c1ed8519102a 0x146c4bd87f10a1e 0x169c2d481e704fa) (w 0x58e07185d880f3 0xd5a0e8c2610511 0x175a13ec031030a 0x176a14fc5d901c6))) (q (q (w 0x192c6584357883a 0x1e603c8aae87a7 0xb3424fc3790ef9 0x12f43f080608943) (w 0x242436444a980f2 0x12e63ad8797182e 0x12e226fc4a9093d 0x12f42658c7913ce)) (q (w 0x137c25480790992 0x12e61dd88628953 0x132c10081131021 0x1b2203cc0790952) (w 0x16aa089c2af0c56 0x2c603c83a70162 0x12a607183830309 0x41a26fcb4912ae)))))) (q (q (q (q (q (w 0x2b92083c36f0932 0xdba116c50b045a 0x178a083c10701aa 0x60c2e1436f841e) (w 0x16fc03c83110a42 0x744c4813c8623 0x7618880791ad6 0x1e244f884550e65)) (q (w 0x1e843ad88c30e92 0x28b4030413d8f36 0xd6416c431192be 0x1d243c4875b1916) (w 0x1e401187a10f36 0x741ff831107b6 0x4f6011813c8623 0x5fc14680771821))) (q (q (w 0xc4445d85ab105a 0x7420487f1040e 0xa1406a8b5080ef 0x5fc1008311851a) (w 0x1fc445d882d08ab 0x1dc00e840907fe 0x300c15b813c8933 0x12641ff807900c2)) (q (w 0x4f2276c95f003a 0x1e403084ed0986 0x257c00e849907fe 0x81453181d8827b) (w 0x1dc11d813d022a 0x764af801d0fe2 0x2c7203bc2b100c1 0x16b209ec3af041e)))) (q (q (q (w 0x2a42107c077074e 0xeac2d744998046 0x1dc158820f0932 0x1b4c3d2420f840a) (w 0x82c689875b0346 0x11bc3c48ccb192a 0x133c04d8023003a 0x7428e820f094e)) (q (w 0x118a0d1c2b100ee 0xe9c414420b81da 0x1de0d184cb00ee 0xa0a107c04d15b9) (w 0xd40c542838466 0x1edc3c783e11056 0x126a0c5c7730f02 0x12662ae8d0f19b2))) (q (q (w 0x1e02069c01101a5 0x8a44f644ed8046 0x16ec1bd83df08c2 0x20ec44286b11302) (w 0x1b9437186ed10ae 0xf7e1f0842506f2 0x13c604f80a508c1 0x7fc6218c1112f5)) (q (w 0x27b227bc04d10ea 0x65c0be44f982e6 0x18cc33682b282fb 0x118422f80f1064a) (w 0xc742e0432594ca 0x5ec09f44fb90ea 0x10942768c98827f 0x24fc2cf44ed88b2))))) (q (q (q (q (w 0xdcc427450d86e6 0xdcc44a859e8a2b 0x146e6ca82ee8a33 0x5f6146817d050d) (w 0x113a28ecc7d0edd 0x1c7c3a5878b0362 0x6c63d2877f0e6a 0x1c5c3a18c3d0ed5)) (q (w 0x1072227c7770ed2 0x14862ed85d90aca 0x1d6438a86910e81 0x1c4c0f7872a8a4b) (w 0x80422d452b8de6 0x1b2402b87148a63 0x1d02299cd5f073a 0x2c9a29ec8e911fa))) (q (q (w 0xde41374551807a 0x1e14212879284df 0xa0e0fe82828abf 0x722b1c3dd1701) (w 0x15742794565946e 0x4fe2ae813e8adb 0x49a1a9c07906a5 0x10bc5d741278b32)) (q (w 0x117603c845c8adf 0x1f5a2baca8f0309 0x15ee275852f0a5a 0xd64158035164d) (w 0x1432127c24f12f9 0x1b9441d83f5091a 0x10c41843f58b3e 0x21b461b404387ee)))) (q (q (q (w 0x12240f0448d883a 0xd761ae806083c3 0x106620c8c4116e1 0x122a244c3af0b61) (w 0x1104426448b87ba 0x165e1d589fe8b0f 0x219a2d6ca2d01a5 0x2da424645af874e)) (q (w 0x16c608283a2891b 0x20722dfc4c116f5 0x151459145c58a8a 0x348420e454590e6) (w 0x7422efc15d0b8f 0x10a420941d181fa 0x162419d89528bc7 0x10742ee45eb8aa6))) (q (q (w 0x40c0df80208be7 0x17de4018287050a 0x17ee39981ef0e39 0x184639981e90e91) (w 0x186c34c89e718a1 0x236c309c061047e 0x236c64a80d311ca 0x17ec0f38ccb1a12)) (q (w 0x110c5c945fb8c22 0x18661d98ac08887 0x1ccc2fd81f10f39 0x841688be28bf7) (w 0x95e12b8aa30c3f 0x111c55182e90c3d 0x1e22174c3630696 0x141c301434b87c2)))))))) (q (q (q (q (q (q (w 0x26bc310c7990c3f 0x1b8c4118625879e 0x15043cc462b8b3e 0x17341f9862b0c5b) (w 0x167c18586e31046 0x28cc315462f9916 0x1ac44c08a150c5e 0x1b8c37688571046)) (q (w 0x18ae64587890b3e 0x2a0428281731409 0x1aac41d85bb0f32 0x322c2e6862d0ba2) (w 0x7042c6462f8f12 0x215c2cd84a70e92 0xd3413686211302 0x285422f84611482))) (q (q (w 0x1734293862d0c5e 0x1bc427e85d1079e 0x18ac2fd8c8b0f12 0x194529426d8b66) (w 0x9c427883a10bda 0x117c23082bf02e6 0x1ac42cd85bb142a 0x1c3434a88571076)) (q (w 0x1e2413687090e0e 0x13a2032c62b1916 0xe6c2ca8a7702ae 0x118c43282bf0c42) (w 0x19fc4688b1101e2 0x141c2f686370032 0x128c08c81e481e3 0xb0c06180c10552)))) (q (q (q (w 0x201c2c6834d08c6 0x17c00380f1017a 0x13f43a481c105e2 0x18ac2fd81330de2) (w 0x19d432583e10616 0x1e5c25387070d82 0xaf42d9859b17a2 0x141c34a83ed0072)) (q (w 0x1ac43cc819f0bfe 0x1941f98c8b0e1a 0x7b43c4870910ae 0x150452e40078c56) (w 0xfcc2e885cd0bce 0x1e246458065000e 0xe63cc85050a0e 0x162a060ccbb0b25))) (q (q (w 0x30e40380310372 0x1bc2078c26118b1 0x2cec0614133832a 0x43409a4157900e) (w 0x1e642838005026e 0x1ccc25d85b30bf6 0x1245748286821b 0x43438e81ff1006)) (q (w 0x17d4008836901fa 0x1ccc25d85a10dd6 0xdac3ad85b30bf6 0x25c0cf86390de2) (w 0x6a40df80210f32 0x1e741b48b7b0b16 0x13f437881570266 0x16ec11383de821b))))) (q (q (q (q (w 0xafc2cd86e51076 0x67e1f08b4308be 0x1a741e384e10c29 0xf840cf86ab0d52) (w 0x44a0cfc79906f2 0xedc4f3875b03ea 0x1ccc0918899076a 0x18411f8797192a)) (q (w 0x184a089c79d1496 0x32541da83af076e 0x7d61f2803483cb 0x44a136c023093d) (w 0x79452c879d040e 0xec089c5990de2 0x215461641e58de2 0x1afc3ad4271894e))) (q (q (w 0x182c3998201169a 0x1e5c64a86f1074e 0x5a215fc1130e3a 0x2d343ad82af00ae) (w 0x1e5c64a86f10402 0x18411f81130e3a 0x1c72099c133057e 0x26f42b841138226)) (q (w 0x328c47541698b16 0x7040608486857f 0x13f445787490072 0xe625d87330de2) (w 0x3062cf882516bd 0xc2161c62d0c41 0x1b438e439b832e 0xe86282879880db)))) (q (q (q (w 0x39438e80570d45 0x8c42fb828903fe 0x1bb431480970042 0xf7e378862b0b3a) (w 0xfce37188231399 0xf7c31084410b3a 0x18ac4bf8d1f06d2 0x1d6c39983a109fa)) (q (w 0x208c0dc8187097e 0x17ec253859d0dc6 0xf7e2d986f10982 0x1e241f08a110b39) (w 0xda44018288890f 0x108c1a6848708da 0x8c62c8d210efa 0x13042fd84a709fa))) (q (q (w 0x11b637881b90b66 0xf7e23683df0f41 0xe8421a8a810c41 0x30ba21ac8510ba2) (w 0x2c3c310822b0cae 0x215c41187e510a2 0x97c3d0859d0dc6 0x15cc0c383df0482)) (q (w 0x17ec25384850742 0x61e2d986f10982 0x2144577822b0c3d 0x2f441187e50cae) (w 0x167413486e310ae 0x86a1efc2410b92 0x46c30f8a030456 0x19543f281dd023e)))))) (q (q (q (q (w 0x46e28386e50dc6 0x3342da84e30795 0x2340ef821b043e 0x46c32a869d0fca) (w 0xc842ce86e50dc6 0x8c130877d0062 0x9041d083df0f42 0x16cc2fd81870f32)) (q (w 0x129c37884c10e66 0xba419f8256819b 0xdc208dcc8b06c6 0x18841f482db0132) (w 0x2ab41e785d104ba 0x1a741d085f30f42 0x167437188230dca 0x129c26085fb030e))) (q (q (w 0xc842d9877d019a 0x189212bc6f10aaa 0x24b40cf425d8742 0x1df43718885033f) (w 0x17ec25f875b0b3a 0x16cc25386f10982 0x1e82174c2570f12 0xba4211842918b2)) (q (w 0x33437882570f12 0x150c3cc42578efa 0x96e12d85cf05d3 0x28c14381ff00d9) (w 0xfa416d8221013e 0x1e2407e825b0c42 0x31643d08429087a 0x1b8c41183a10846)))) (q (q (w 0x1d6c2ce86ed0c52 0x130439985fb097e 0x1df406684a70de2 0x95c01880bd0b66) (w 0x137433e406d830e 0xb6c04c83cb065e 0x252c16180a387d2 0x1b9434e83a1079e)) (w 0x17ec2ce86e31046 0x1df425386f10982 0x95c01880bd0b66 0x12bc06d030e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4612149942521629941825),(1,12101681162682389569604),(3,948332800517762117281602445385),(4,110513871986841),(9,1139541013356355753),(11,210015244574767),(12,224855228514332),(14,139104932937947),(17,2089179),(18,25703686209),(19,1747605571018563669),(20,222656339492894),(26,126035128885297260758999064),(28,62478462460190538233140275756281962569),(29,136905372786813),(32,1116976278525190201),(33,37783396357874051482624025),(35,69825498259481),(37,68010047306115776165101704),(45,170428060672031),(48,136904634491092),(49,67706930132757209044942868),(50,579423642917492399089990205513),(51,1080990367828877417),(52,4464440851152175808532),(54,4746660797136307598836187676909663),(55,70427050282542497671717024),(56,207274989453546),(58,9371810749850529398810),(59,1121524965176991913),(60,16980582641),(62,463910898155986969),(66,1121513415740956808),(68,58034638010523050006380648),(72,16980467937),(74,13356496611058725240874),(77,129758010237125),(80,13909408017268712341533),(81,31606366868570794609316929253209357119582114136093),(83,128108541493467),(84,136903493230745),(85,16980476129),(86,1085498367852478637),(87,594269556464583466424762343573),(88,1139547610023633048),(90,1076484020496883872),(91,1139547610694623425),(92,911194599339529495447329448044),(95,139650795946135),(96,572023680512254008),(97,72846488539946319653380254),(98,16980345036),(102,579426366837815582595862175853),(104,1319067),(105,1121513418626760857),(107,9298194951577781215385),(108,7527140869721453461640),(110,14966546581),(115,871594416043363449824990142472),(117,12986944728738532925465),(119,279803768724151304958333386777),(120,9408924972110560370847),(121,10625756950164750401559),(122,14315105781949426548764),(123,1067480119575584937),(131,4868335444997432232774293924602008),(133,1135030266031145053),(134,4827792911733704065703472618512493),(135,8634125685070243700934),(137,9187532517472388096024),(139,15906177189),(141,40047821170881061775082445981076152415),(142,1071983718196125861),(146,7527140877967991996564),(147,206724293787769),(152,229255355711523),(153,9187532514728172560493),(155,89464975092337560468619289),(156,119855156797525),(157,67405584265705721651454088),(158,1121523315103834265),(159,1148547113099542726),(160,9335133488917560098988),(161,21542477849),(162,11438053309970087657528),(163,72846303896839356083912868),(164,69825095843902),(166,9150665994297548857451),(171,72846488539946320928448670),(174,8302034751047790502041),(175,8781505959233354866731),(176,1711436585461522509),(177,140203706278047),(180,628946386445522133719029514414),(181,1711540490115465261),(182,123159933780061),(183,13577312605488242360365),(186,127007150645444),(187,864759856052928568),(188,1148557009375551713),(189,130857655943341),(190,72542670466868098660343968),(192,8560329700476706226377),(194,123160269275294),(195,579426366837815573799769153645),(196,69825498456089),(197,1032518163946088952461987282968),(199,170431751847983),(202,136905372786913),(204,188022998655001),(207,6937163478170653308927304157323337),(208,1144051210724892884),(209,1121528264315855017),(211,126457259958377),(214,1396239042673311840),(216,4868347825002361720292662687293542),(217,871612549930666696256699121741),(218,841837009003611811611706408985),(222,8892375579808234807432),(227,131954281685163),(228,11438017263578266271816),(229,1697980219049640061),(230,14228111443),(232,9408852893623519674527),(233,130857655902378),(234,70126220865768382243831944),(235,139653010104424),(237,1148548761763045568),(240,11437445250892131926038),(241,106389641527147772022104089),(242,1121524960344383597),(250,15385147569005946118168),(251,9298113881829974696000),(252,121510263587013),(253,7084234340173815201884),(261,12986944728737795022877),(263,554662427453287320824505901192),(267,534980379480186996798988027483727778480158),(270,279803768207655981692475416604),(278,314474553079782138634903617581),(283,139103993340097),(284,1661881595122647120),(287,14631469139),(291,1396254433151516737),(293,136355080093915),(295,210015244263455),(296,1697923586885115945),(297,4543799557155550246932259436986452),(299,4746660797136307598837287457071213),(301,210022425419823),(302,7748459862921330609645098472423452),(306,9150593987837043474628),(307,139644554166354),(310,2089043),(311,436899747497254937),(312,72846488530926475141914729),(316,500914421684391887160533336078880988184604),(317,116556621914203),(318,1148550411164696734),(319,574474001295427046650863141000),(320,210566678306881),(321,7121298993149453271197),(334,544987237663047702),(335,17114710175),(339,136355549610089),(342,99135754595091017147949064),(344,16711999657),(346,1144019866925113405),(349,864760955832877148),(351,1720503715952058465),(352,9335061427474560155804),(354,65304815943805186527111479621042028572),(355,188026689691739),(356,2089050),(357,1032282),(358,105563317583954),(359,4888650044064715020027140842569896),(360,123709890977964),(361,114856254898136420065738877),(362,139104328958109),(363,572019281996030025),(364,4685909895569302224961),(365,4612231011163078885432),(367,563009331411746864),(369,32342123319906909152313362),(370,3320765255825129570332),(372,128651384184879),(373,12885893177),(375,1058472919582498986),(376,25234178169),(377,25234505849),(384,76473413581746148623417537),(385,29017651170518961557438492),(390,108211478973453412701265993),(392,67708000228597907930349720),(395,8855491124150649684050),(396,1878219304584495122),(399,188573156712473),(401,29017208385605849338707996),(402,3925396678168962089478071719777156228148592664),(403,139103322153113),(404,25637412991),(408,8892389116447317893286),(410,25637421183),(411,8892402623947866644649),(412,594281344819634415148780257416),(419,58337681405927365620785305),(420,131406673731742),(421,123153691680859),(423,309519166034519324155938824265),(425,77078356174458322677145768),(427,140202833592494),(429,279807697917618075927556137001),(430,136904634491033),(431,7140002461225744641751078660718657),(435,1143997876692525113),(439,136904701190297),(443,140203505017057),(445,188022998581279),(449,17114456256),(450,76473745618636425456582825),(451,139654083764327),(452,34155954870293305429286985),(454,77078356174462170967842984),(458,227057674641464),(459,140203504967873),(461,113262516904094),(464,128651249950797),(465,8892199942721033732249),(480,4686036005156035461182),(487,210015244501039),(489,170982581715006),(492,105561572720704),(503,14056927944257059905609),(504,69825095778326),(505,25301082206),(506,563016479579676728),(508,29017651170518961221894172),(520,123709890928812),(521,69827109306424),(522,9298167939325798580316),(524,16980467925),(526,140202833862830),(534,1396242341208195174),(536,1148550411903099087),(537,25301876863),(538,7748821373751641474417185587183662),(545,1720563082667376671),(546,614091105568215151004823584920),(548,8892402629447505420493),(550,136904701452481),(551,5111721883152100250457101979598904),(552,136355549347945),(553,900812292571930729),(554,616565776684068290333383172248),(555,69825297268761),(557,72542670466868098928804000),(558,77078356174458872433213630),(564,846769649685340313),(567,1121520016971964612),(568,8154433759264740941960),(580,1121523864859844761),(581,4169428084752399376457),(582,140203236532417),(584,572008835225821209),(585,210015244476481),(586,8302025739450019487897),(587,9408924951217289158816),(588,9408961003107206611137),(590,4543797081275471995963021739606164),(592,119859653574750),(596,1148541065248637119),(601,1085495068377850032),(603,279808000517944802415974006812),(604,9187487471585543594136),(616,11438035251582724456504),(623,1148547113099722944),(626,90069069184355891866329122),(627,1148544913472233646),(630,131948912320607),(631,9408924974858400030896),(635,139102516682905),(636,269893900516243557038376058904),(637,139101979812028),(646,544986138151518264),(650,227057674657871),(652,544987237663162424),(653,1058472919582687407),(654,9298194960924904570973),(655,563003836001329217),(656,140203504967870),(658,554657590975065417744592289864),(661,105564391800889),(664,75264487577464140429852832),(665,12618608884292992614482),(670,7464421968192137669240746486276137),(671,1612347497450889263),(674,115465624213968196417110095),(675,8301904131263823216793),(676,33854018603831621241389086),(679,8265096218101628436561),(680,1531305795311591509),(683,1121520017173340373),(687,1135030266030424159),(688,1058473471284469929),(689,106389051217826065483833375),(690,139104932815041),(694,1148547663124029642),(695,572010483688128534),(698,9187482968536074616990),(701,7342512083615728255527258180272146),(703,111225344855152482161532969),(704,14130669885104104980521),(705,17047224383),(706,1085479673335890089),(707,210015244656719),(715,136904701550793),(726,1121523315103826073),(727,1121528813870391509),(728,8892344059559786389657),(735,8892402629997193863337),(738,108203546796935026034991177),(739,77077913394049359975940289),(741,8301904131263286288537),(745,136905372663977),(751,631422266524052353074612150425),(752,26105626642),(753,572023679639838776),(754,26374062098),(755,216059135492124),(756,26642497554),(757,9408924974860010840271),(759,224855362748446),(760,229256563753020),(761,1148548761964232878),(762,3481897),(764,3547457),(765,1135035760232996921),(766,623996742056138889703606657116),(768,186923151433748),(769,2878034374362090684444),(770,217708402933788),(771,220457316237342),(772,4132561623149539852316),(774,213860246470686),(775,140203773485214),(776,12886278201),(778,27716763730),(779,8892199942722308874400),(780,8892344074403931488409),(781,28723396690),(784,579393721339162456438645964828),(785,22972247214588337556987922),(788,3514649),(799,208915598639169),(800,120960977551519),(803,75264192569183745544298681),(805,3449143),(808,3547447),(810,3416379),(811,15495837038999264280636),(812,136904298799297),(813,206721072169081),(818,3383643),(819,2679109),(820,8892393622246639665310),(827,3481929),(828,3514697),(829,3187019),(833,8560262138234816569415),(835,954868684320047161),(837,3449173),(840,3579091739247664177177),(842,3449175),(844,3514711),(846,3416411),(847,27985199186),(851,7708172375834577044036901709504594),(856,3514721),(857,292766964349485097),(858,2892097),(861,3449191),(862,3481959),(864,3416427),(865,4259921471596003675859214136000913959345684504),(868,1540287703718445129),(872,3023201),(875,9298240007917838893258),(877,9298240007917838966981),(884,123159933067357),(888,131957099831405),(891,563016481123041336),(908,229260858990684),(923,16711753897),(963,139653010899039),(970,12885942335),(992,136355549855849),(995,118761551593625),(996,4464621031426389327928),(999,544992736093814840),(1001,1013430876397371487),(1002,215509513912350),(1004,8302034753247149301913),(1005,11438035294469450170474),(1006,25636626542),(1007,13893107903),(1009,4169446102449645043785),(1010,3383607),(1011,3088695),(1012,66527366201385),(1018,20871897182),(1019,1396172513494892585),(1020,170428463513625),(1021,9371508999878261571646),(1024,16980222155),(1025,13691789501),(1027,132507192058014),(1030,12987588745134716190793),(1032,16980476097),(1033,188023401308239),(1034,16712007873),(1035,3137879),(1037,113945095781774238230585369),(1039,1711436584387829820),(1041,3383679),(1043,207266465562686),(1045,3416405),(1047,27918278712),(1048,4464526443738177142804),(1050,129207516225690),(1051,8892199941622528811168),(1053,3416445),(1054,3121529),(1056,139104395894977),(1057,140203907670206),(1058,136904701386921),(1059,9408924974859540881584),(1063,227057674633295),(1064,210015244378174),(1065,136903493492905),(1067,3449209),(1069,136905372639433),(1070,4686017992406457630776),(1071,1878069771338784859),(1072,139104395690145),(1073,16711876801),(1075,136905372786904),(1076,113262516822174),(1077,38387564200849228897681481),(1078,140203236507855),(1079,210015244525630),(1080,139104396091548),(1082,16980345025),(1083,1558298803558899738),(1084,12987016787982039982112),(1085,16980517077),(1086,1085473625686220960),(1088,13208364209916567371849),(1089,11806407135271785529389),(1090,3383639),(1092,4685936918815662743614),(1093,210015244501057),(1094,210015244525633),(1095,140203907703006),(1096,4686036004055584063548),(1099,16712007833),(1100,16711876761),(1102,210015244632129),(1103,136904701649097),(1104,25636626529),(1107,1585320401323122720),(1108,14094708715205463892024),(1111,25233924161),(1120,8892375605649106927791),(1121,131954818482281),(1123,1067481769648562348),(1124,27717001326),(1125,25569517678),(1126,140203504943297),(1127,186926976696405),(1128,213310356422684),(1129,1071983718397690025),(1131,188021991850009),(1132,3763342978612457652242),(1133,136905372786872),(1134,170428664840214),(1135,20804280345),(1136,1693419987324444697),(1137,13208440772759567261734),(1138,16711950489),(1139,111225344855152483302449200),(1140,111225344864161882050404425),(1142,13208440772759567261766),(1144,227065191194718),(1145,16712007849),(1146,17114579055),(1147,1720444884228071518),(1149,186923151433796),(1151,188022797254681),(1153,12986944728738600329241),(1155,53882378666009),(1157,16711950360),(1158,3137847),(1159,130857454854347),(1160,12987016787982040137801),(1161,13208364209916567371817),(1162,4464621025928227291209),(1164,17114316911),(1168,4612231013362907709496),(1170,4686036005154961473596),(1171,7969952807728964640904),(1172,1085498367650930864),(1175,1711436585461702748),(1176,1085497266528452719),(1179,1396172514568683576),(1181,557139516568416716589156761752),(1182,4685981958111276712009),(1185,3481969),(1188,1540287703718518857),(1189,4686017990757257560120),(1190,13208332681418627399721),(1191,60450349732858667509465170),(1192,170432825663513),(1193,140203907670238),(1195,140203505017054),(1197,53882378666054),(1198,1004408832393609375),(1200,140203706294465),(1203,9408924972659376513193),(1204,229254751805525),(1205,16712081577),(1206,170428664840230),(1207,170431215050793),(1208,1139515721770188958),(1209,72846562326918766200946864),(1210,1053947874310438973),(1211,8892402629995650212011),(1213,139103053717676),(1215,25636626463),(1216,1891580569482674205),(1220,131957302050973),(1222,8892402627797768020144),(1227,108208159095515029616263292),(1228,1720444883825385566),(1229,1612349146718330915),(1230,1008928922883293336),(1232,1711436585126076507),(1233,126451421405291),(1235,136902687924377),(1236,8744752092571600650424),(1239,210015244525599),(1240,132507057873052),(1241,132507192090782),(1242,8892344059559652171933),(1243,1013423178809458849),(1245,25569468472),(1247,139104396075196),(1248,614086269754247216448298090689),(1250,37056611910404247012571990770710708360),(1251,188570002571286),(1253,120960574890137),(1254,25636626526),(1255,14966554779),(1256,7464521016093318549077749914148888),(1259,15772410063),(1260,92369178271801),(1261,188022797156377),(1263,1441220604597829680),(1266,15033163867),(1267,15034171487),(1268,1008926177526276180),(1269,58488323967010291819139297937610440727),(1270,22971951954095916701679640),(1272,139654084771951),(1276,136903493427353),(1277,14630527071),(1278,139103993241793),(1281,409869350485639195),(1282,4685824317278831083548),(1283,170432825589782),(1284,11275280441),(1288,1697910392141611088),(1289,8744711555226010878104),(1290,12987070831177568460873),(1291,109962438058089),(1292,8892344075503443386521),(1293,210015244656743),(1294,210015244656747),(1296,1711436585126076493),(1297,14094366441083625267294),(1300,92369177608215),(1302,136904701452441),(1303,131957099847791),(1304,14094393462681389490270),(1305,14094897809208430526543),(1306,16980467931),(1309,69825901248591),(1314,8892393620597372362925),(1315,188022796754963),(1317,136903493353625),(1318,1270064574820999191),(1319,23576414872910430543773720),(1327,1085496718383702182),(1328,15385656543386085630014),(1330,188022797279302),(1331,12765583799854018740253),(1332,131407411994782),(1334,170432825589785),(1336,126452360945775),(1337,12987408609945915736156),(1338,83569393803297),(1342,208915598811181),(1343,208915598639133),(1344,208915598680093),(1345,1747605571018563681),(1347,229255355883602),(1348,139103322153148),(1349,102770796199776928974577734),(1350,210015244656687),(1354,1013430327178862740),(1355,127558852616360),(1357,96718234826099057001693231),(1358,14462756321575989264414),(1360,1697926886896574555),(1361,8892402629995650359469),(1363,1085491219281576092),(1364,12765570287955625025562),(1365,8892344074404938490016),(1366,14630772831),(1367,16980517084),(1368,136904298897601),(1369,170428060786710),(1371,28714792440736857998065692),(1373,1396232445603545172),(1377,16980213949),(1379,140201558548671),(1380,138554371817629),(1388,792339659780599829398416752696),(1389,34155954870293305429237833),(1393,1441214007528095785),(1395,959370087072301209),(1399,1720545490481119279),(1400,12987016787981905911881),(1403,102770500966292360578662429),(1404,186922681638989),(1405,11806713380046446723101),(1406,1531274456948449300),(1408,25300844626),(1409,140202833617055),(1410,1540287702913064985),(1412,1720444883556900943),(1415,1720545490481119263),(1416,1751970081485447198),(1419,1121528812863561912),(1420,130857454854345),(1422,1121523315305283753),(1423,1540300897052647497),(1428,1711436583985127484),(1429,7140240110045289810226628444880928),(1433,1135012667334656092),(1435,188022998654998),(1436,210015244476478),(1438,188025011920918),(1439,1720444883825385534),(1441,188022998655046),(1442,1540287703919845449),(1443,1720444884228071515),(1444,140203505017022),(1445,136905372541081),(1447,136905372737737),(1449,139101174243485),(1452,4464548950739855573017),(1453,12685000875),(1454,66527433605202),(1455,210015244632155),(1457,11438017237181262135337),(1460,140203236270255),(1463,8892344075504718618825),(1464,16980467932),(1465,15906611389),(1468,136904701575337),(1469,8892402629997260972201),(1475,206716307120201),(1476,129207516233947),(1478,208915598770241),(1480,1711436583582310429),(1482,96718234970215894479085593),(1483,1540300898462031945),(1484,8301994201055736569992),(1486,12618527815101653434432),(1488,1720444883154198593),(1489,1585326998728319008),(1491,959377232891216025),(1493,1441220607819128873),(1494,563016481123303480),(1496,229263879749714),(1497,1711436584387829825),(1498,170432825589798),(1499,11544125607),(1500,1148547113099509926),(1503,8855513644349823500479),(1506,17047347391),(1512,109959283810407),(1518,572025879401316417),(1520,572025879535648833),(1521,8302034753246813757597),(1522,864788446912536744),(1525,123159329726664),(1526,8892393607402762928297),(1529,129207516225727),(1530,1711436585126027349),(1537,127558852591784),(1542,106114147655833),(1545,572023679236948024),(1546,1035951070872600615),(1547,170437188583527),(1549,17114316895),(1555,1085494517682479270),(1558,126455112474729),(1559,945824577541351404649922805790),(1560,463924643997827145),(1561,140203236245679),(1562,13208350699117684842537),(1564,140203907621057),(1565,1720498215843782766),(1566,37782510941170765742407705),(1569,16980476117),(1570,105563317805113),(1571,1121528264047001753),(1574,12765709898993914953754),(1575,140203706032287),(1577,1013427025690697876),(1581,1085498367650693201),(1582,72846562326909969168187560),(1583,1085497266528575663),(1584,1053963823470985419),(1585,1693479915003781176),(1587,8855446054064213532768),(1589,3088731),(1590,846777896626626708),(1594,16980517037),(1595,72846303896839356083912840),(1596,16980517089),(1599,11438062316067214393456),(1600,1071985918763294925),(1604,123159530414173),(1605,15033426015),(1606,17047486559),(1607,572023680109625406),(1608,208923115651197),(1610,15705358435),(1611,1080990367828803655),(1613,1035951068121186399),(1616,886437612311621332145198137440),(1617,128658296529007),(1618,14094393462683536973886),(1620,1148550411030372527),(1623,108207716346633461786214464),(1625,13422616647),(1629,1085491219281748157),(1631,1878139599186641088),(1633,1053968767917219944),(1634,14020606465491333939308),(1637,138554573144173),(1638,105564391481393),(1639,114857324944418279247052926),(1641,1697985717815205950),(1642,1711499815500619836),(1645,208920095203420),(1650,1121528811856789657),(1652,70729244569205990925131837),(1653,1085497267535339696),(1654,10201538617),(1655,206716307046465),(1656,139653682085999),(1660,140202632274095),(1666,230910327758940),(1668,1121528811856863385),(1669,8707709976289488486569),(1671,140203504705711),(1672,8707723493685574607012),(1674,1572927),(1680,9408924974858399916207),(1682,8634112164370051965032),(1689,1085480772847411358),(1691,120960977551509),(1693,72846082657525255842046111),(1697,1148544911861473449),(1698,1080969472074784872),(1700,25637666926),(1702,116561118134335),(1703,188022797279257),(1708,103371644034197779305365586),(1710,12618626872300136022098),(1711,12618608857901358104658),(1717,120960977551516),(1721,126456722931775),(1723,136904298733721),(1724,120960977510549),(1730,1711491017931202620),(1731,1040454121147400350),(1736,869299194305052841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154c2f9819f0f11 0x1df403682570f42 0x61c2ce86e3110a 0x16cc2fd84bf0eb6) (w 0x33425386f10982 0x8c4e687a080db 0x1674371882300da 0x129c37884c10bf6)) (q (w 0x46c01840cd8b66 0x1e8427e809b100e 0x1bc40c3806d0046 0x195a08dc0cd0846) (w 0x8c3d082550456 0x61c2208620830f 0x215c1d0811b017a 0x1b401187a104b6))) (q (q (w 0x17ec2ce86e31046 0x16cc25386f10982 0x1c72036c799019a 0x1d6c2fd81f30012) (w 0x22840038413019b 0x16cc3d087891916 0x1f945778434800f 0x167c37286e31076)) (q (w 0x1a08dc2550f12 0x1bc403681570b92 0x17ac061400789fa 0x30c00387a08187) (w 0x1e37884fd00da 0x1ac44c08a3304b9 0x1b8c37688571046 0x1d6a061c42907c2)))) (q (q (q (w 0x7cc38e800900ca 0xf84061859f0bf6 0x1902032c4590b66 0x245f5836d062a) (w 0x7cc0e0871d0b1a 0x16cc37884fd0bf6 0xb6003802d00da 0x167c37188230235)) (q (w 0x1943be8459005a 0xd34508859e805b 0x162421183e10bf6 0x8c078877d16f6) (w 0x13f42d9802d0f42 0xb6003806d0de2 0xb43c4810d0b11 0xb603686f109fa))) (q (q (w 0x166a032c8c90dc5 0x1e84003806d0072 0x334378802d0aa6 0x1e8429380650b3e) (w 0x16cc378802d0aa6 0x46c1f082ca800f 0x20ec22c81ed19b6 0x22bc37188230dca)) (q (w 0x1882016c0070e92 0x1e5442883a1049e 0x173c17480070e92 0x1d2401280070f2a) (w 0x2844574039800e 0x1d240f687950072 0x17e457d4039800e 0x16ec25387010b16))))) (q (q (q (q (w 0x28411783e919de 0x6a44ef406583da 0x1b637884fd0b16 0x3ca061c41d0bad) (w 0x16d446e827500ae 0x1b8c41d87e519b6 0x1b4253859d0dca 0xe8444185e70c6a)) (q (w 0x8c3be806503da 0x19627e86f10e92 0x215c67784a70289 0x7b403286610c96) (w 0xb401c87a10aa6 0x90c00387490de2 0x1e72003c0070e92 0x1e37880070076))) (q (q (w 0x162a016c1990f11 0x34842ad836b09ae 0x19620887d88073 0x32543be837516b9) (w 0x3492036c007034e 0x8c3d08007034e 0x3363788a1900da 0x166c2c588f10dc5)) (q (w 0x111c3d080310372 0x13f4011824b0896 0x108c3788599000e 0x18842fd80a281e3) (w 0x149c064832f066e 0x17441e78aa9078e 0x16cc41186650b9a 0xdd41f283a10de2)))) (q (q (q (w 0x79c41b85fa8147 0x1b8c594859d0442 0x177c3d080a30dea 0x1df4036836b0766) (w 0x1bc427e85b301e2 0x1b60668423020a 0xcf40d285d50ae1 0x30b413883a316f6)) (q (w 0x33403680c9894e 0x414378800709fa 0xc465d8c5e80db 0xe8c67585cb01c6) (w 0x13f437881050382 0xc4070804a819b 0x162c0df81b90042 0xdac1b184d70022))) (q (q (w 0x1042025c3a906d2 0x149c025847d1546 0x1e8406685fb1296 0x1db41d485990b66) (w 0x414064842300da 0x12e27e86f1000e 0x6e412f83a30071 0x1c27e804b083a)) (q (w 0xe608286f10b32 0xe8c11085fb05b5 0x32a4018826103a2 0xf6c03281bf020a) (w 0x69c1d4815d06c6 0xe43ec8a19000e 0x16cc036876d0de2 0x8840d282888097)))))) (q (q (q (q (q (w 0x135c16d858b02d2 0x1bc427e85b30bf6 0x32600381a70b32 0x12c06488030b95) (w 0x1f6400f81bf07b6 0x1db401c8a1900ca 0xe6378810500da 0x149c12580c10ef9)) (q (w 0x1c27e858f0b26 0x1bc40e087a10b32 0x19600387968097 0x1af43cc853b1101) (w 0x1d6c0d385a30dd6 0x1c64a804b06d6 0x12e37887a100ca 0x173c1f482590c41))) (q (q (w 0x208c2dd85c5002e 0x1bac371883b0d7a 0x1df43ad859b0dca 0x164c293824b099a) (w 0x200c1b482710b1e 0x12c0f382850442 0x1c64a83a109fa 0x7043d0859900ca)) (q (w 0x334c2cd404b8de2 0x1b612087a1000e 0x1b2064c36b17d9 0x70402580c917a2) (w 0x12e378806509fa 0x162c036c5271225 0x325403286f109fa 0x167437586bd000e)))) (q (q (q (w 0x25c05e8602819b 0xda41b180210062 0x149c440409782e2 0x48404b858901c3) (w 0x6fc0dc8137026a 0x1426b80cd0352 0x16641d084fd057a 0x1ccc01c871d0de2)) (q (w 0x1b8c41185450bea 0x1af464a87a100ca 0x16cc2fd859d0dd6 0x2dba04bc007185a) (w 0xdcc02140cd8822 0x10e37880cd0eda 0xe843108c350f31 0x92c2c440f180ca))) (q (q (w 0x173c086c77d0a4e 0x166427e80cf087e 0x252c051810c819f 0x1db402180f1019e) (w 0x1c742cc84fd019a 0x208c2a287330072 0x32543d080650dc6 0x17ec2ce86eb0d7a)) (q (w 0xdac0038c2d0b66 0x1bc402580970eb6 0x10c0368aa28087 0x1af404b875b06d6) (w 0x17ec616859d0dd6 0x13f42d9804b0e66 0x1bc40328007192a 0x12e0e080c88087))))) (q (q (q (q (w 0xc407e82d303a1 0x1db2036cca9108e 0x6fc06680c992d2 0x1674372883b00da) (w 0xdac138804b0bf6 0x1bc40038c9509fa 0x16cc02180230efa 0x14091813480db)) (q (w 0x6a40e087330bf6 0x166c37585f50de2 0x16cc01c871d0eb6 0x33e032806d17a2) (w 0x211c56380e10bb9 0x166c37586bd019e 0x10c036875b17a2 0x1940038c9509fa))) (q (q (w 0x25243be40438de2 0x1b621180650046 0x13f42c783690b09 0x173429380970de2) (w 0x208c3d085d10482 0x166c371888500da 0x108c3ad806517a2 0x1b404b81c10086)) (q (w 0x2f442cd86e3110a 0x10c03286f10eb6 0x34ec08189c480db 0x1db420883a508fa) (w 0x6e4125877d0146 0x149c2c785891546 0x108c2cc87a10b9a 0x208c01c800d0086)))) (q (q (q (w 0x12c2fd859d0dc6 0x1b41b582710b66 0x171c27e86f1000e 0x13f4021806d06d6) (w 0xde434f40398de2 0x1c6414240438dca 0xd8422f8ac70d56 0x9c40f381c1069a)) (q (w 0x10c2cd859f185a 0x8c3be83e1084a 0x1c64a86f109fa 0xbc2036c0390f12) (w 0x2664384885701ae 0x1940038c2d0f32 0x16cc03687a11916 0x208c15f40978072))) (q (q (w 0x1c04b859b0dc6 0x1b43d080390f12 0x6345408ab680db 0x238c4768999167e) (w 0x1b9441d80650742 0x1b8c41186eb0d7a 0x1e843cc85070b36 0x1b45e880390f12)) (q (w 0x10c3be403980ca 0x1c64a80390046 0x1940368bd10b36 0x1b601189fa8073) (w 0x1b404bc1330f11 0x1e72036c0390f3a 0x1e82051c0390266 0x1e7404b806d085e))))))) (q (q (q (q (q (q (w 0x241c38e406d8072 0x1b43788c951a12 0x1c030877d06ea 0x25e01c879d0eda) (w 0x1843be83751761 0xe43ce876d000e 0x3ac29f8620819f 0x1aac35c80e7055a)) (q (w 0x1406786270ce6 0x25ac25387330bf6 0x1e640f2871d102a 0x28c3c480970eb6) (w 0x1db4030877d07ca 0x1e7403280070742 0x1b437885b30072 0xabc03689da812f))) (q (q (w 0x26c3e340a380ca 0x1c743be8489075e 0x13f436480a306f2 0x1e7404b806d00ca) (w 0x132c069406d8072 0x48c399409b8912 0x325425384cb091e 0x1e7403282af000e)) (q (w 0x1af42d486f10072 0x1e74100806d0d2e 0xeac58b406d8072 0x1bc4100806d0eb6) (w 0xe604b80390f3a 0x1b621784250595 0x1af44a6896b0e65 0x32543788b430d2e)))) (q (q (q (w 0x25e03282af000e 0x1bc2051c7951671 0x1f448540cf92d6 0x25c3c480cf0e66) (w 0x25e03280390e92 0x17443c484230aad 0x1e840038061111a 0x33e01c87490046)) (q (w 0x1dc3c481890225 0x1c2435d894d0e66 0x8c3d08795019e 0x325415780970efa) (w 0xe43a48065000e 0x8c678888080ef 0xde4375877d0d7a 0x69c0328c950b36))) (q (q (w 0xaf400380770f3a 0x69c64a8b5c80cb 0xaf400380770f3a 0xe4179406580ca) (w 0x1c651889c80ef 0x1d2403b86e31046 0x80c10740778072 0x325402188ae812f)) (q (w 0x1e84011877d000e 0x10e01c874900ee 0xe7203bc2a91685 0x1561bc843b00aa) (w 0x2d3c3c4806d0d21 0x1943ad80390e92 0x1843be837507ca 0x1e74378800706fa))))) (q (q (q (q (w 0x216c3ad40398086 0x10c3ce86f100ca 0x1c7201cc0390eda 0x10c3ce803903ca) (w 0x10e61983568073 0x186c34c8c1b0a65 0x11fc24285c9039a 0x1961d383b50762)) (q (w 0x1e6403288430f2d 0x1e5a032c79b0a42 0x21d425040cf8086 0x8c2ed842308ce) (w 0x2a1c35c40d7876a 0x33c06b89970f62 0xe9c0e683b10086 0x1942b985210b92))) (q (q (w 0xed42428316819f 0x17241d381cd0762 0x35e03285730a42 0xa1c14582310389) (w 0xc404480e181fa 0x15cc29385690ace 0xac403280cf09fe 0x23fa044c5a5094e)) (q (w 0x73404485dd0846 0x1d22044c3a70b92 0x1e5c044881511be 0xc2073c64901ae) (w 0x8042b4856701c2 0x237c211874d0bba 0x39c3d182b11aba 0x35c03285730a42)))) (q (q (q (w 0xe9c1da85c9039a 0x3861da871d0c92 0x20541da80890e39 0x6d411485bc8113) (w 0x1dfc3b7871f0a3a 0x2243a440e78b66 0x33c41d84ff171a 0x1d72044c06501c2)) (q (w 0x1a7c241808901ce 0x35c1d883b50046 0x20ac2e483a7039a 0x33c27f80e11076) (w 0x226290879900ca 0x10c3ae813101cd 0x20ac41d879909fe 0xed401180890d26))) (q (q (w 0x17241d381cd0762 0x35c06780650a42 0x237c1cb874880cb 0x1a4c34d8bb10ca2) (w 0x1e5c38e82af11ae 0x7341d883b50eb6 0xa52044c5c9074e 0x43c23c81f918c2)) (q (w 0xaa42118c0310da 0x1ac46b88ff01ca 0x77c32786290d32 0x1ccc002805703de) (w 0xddc158875b0e3a 0x73403282410112 0x17241d383b50762 0x145c2b540658046)))))) (q (q (q (q (q (w 0x175c0838141113e 0x2ac03c88e5083a 0x22603288630706 0x175c067c4230599) (w 0x1944318089034a 0x23940588023047e 0x22406785da8113 0x218c01180b1047e)) (q (w 0x1d6a044c06511ca 0x219c5a7879700fa 0x239438e88630e92 0x1942d582050e66) (w 0x1c740a18baa80fb 0x16ac102873311ca 0x218c3a4807d0f36 0x196044879f00ca))) (q (q (w 0x2a7203ec4230941 0x1943d040898a6a 0x109421783d88163 0x35e25d88e0819f) (w 0x268a070c02313e1 0x39e3cd87990986 0x1e6c3cb85290f31 0xebc042820e81d7)) (q (w 0xfbc4974085840e 0x1df4032878907c2 0x39c3ad89f10f36 0x38607087990f3e) (w 0x14c2073c17f0621 0x26742e185c108aa 0x19416a89710706 0x2dcc07340f1805e)))) (q (q (q (w 0x3c40c240e792f6 0xa7c2eb84c500ca 0x3844f885270bb2 0x34c180838281e3) (w 0x130c262801d01e2 0x38414f85d7030a 0x3ac4f880650a4e 0x204405480e681c3)) (q (w 0xd4c102830110ea 0x2052075c065003a 0x191c2d440e181c2 0x175c25485d881e3) (w 0x2c4070852713e2 0x2d4c08440b1945e 0x8d4142828d01aa 0xb9c62640e18402))) (q (q (w 0x1a0c53241078cf6 0x42647d829708be 0x43639188df0e9d 0x43e3c384570f41) (w 0x43c38e83b71131 0x20542618061047e 0x44e16a82c0821f 0x2ab2087c659021d)) (q (w 0xf1a08dc7a100c2 0x12b4116857d0646 0x1ccc666823f07ca 0x2e440b0877d0f2e) (w 0x20ec34e89430f3e 0x29c42e687070e16 0x1d243b6811b0f36 0x43c15e87a100c2))))) (q (q (q (q (w 0x353c38e411b88b2 0x4ce34a8aad0243 0x2a5a08dc89f0235 0x1e7a09ac0610986) (w 0x42c08787a10576 0x43e09a811b0f0e 0x117a08dc42b0ac5 0x1cfa09ac351084e)) (q (w 0x199c159413783e2 0xbec19581418536 0x107a0a1c3c714ca 0x30a00fc01f0036) (w 0x30e58189b31a1e 0x107209cc1390ed9 0x15744b04145892e 0x35e40d80d682d3))) (q (q (w 0x11820b8c1ff0a8d 0xa841c741879656 0x67e150838a831b 0xc423c831d09dd) (w 0xda424b8261083a 0xc744988924836b 0x218443e41c587b6 0x2dcc23c41e5846a)) (q (w 0x156401880fd03a2 0x107419b804b0382 0x746266836b12ce 0x1b5a0fcc40d1555) (w 0x1c72107c49b0526 0x65c421422d91ae 0x17420cbc4bf1182 0x202117c3c90426)))) (q (q (q (w 0x2c10180fb00ba 0x23a2040c04d174e 0x257423d424b896a 0x96e004873284af) (w 0xa1a12ec1050c31 0x9c6581828d0736 0x116a0c6c04d0319 0x1704144c28d02fe)) (q (w 0x176581805c851b 0x63212dc1f104b5 0x31e414642ad875a 0x2d40e78270857f) (w 0x7fc02e896100fe 0x51450c405d820a 0xff423a40b5820a 0xf74418414586ca))) (q (q (w 0x41415f41cf86ea 0x9c611a800903fe 0x108c12d84130f41 0x87c04c8a4c857f) (w 0x4440b384e50432 0x18c432286150042 0x181c01483950092 0x1f74029885100fe)) (q (w 0x281c5778255176a 0x19541e181ff0f42 0x1b8c37287e51046 0x25fc3d0421f8b3e) (w 0x167c3718823043e 0x41415f814504b6 0x154403f41458766 0x221459e80530f3e)))))))) (q (q (q (q (q (q (q (w 0x1b94415876d0efa 0x7fc3d0859f0dc6 0x6340a2810504b6 0xc920a2c2710766) (w 0x636533837b04a2 0x167a10fcc0d0581 0xb0e3d082bf8866 0xa6a0a2c25b028a)) (q (w 0xa6e415837f0612 0xb4e2cc84510b41 0x7c688841d08ed 0x116c0be8289050e) (w 0x50c286401f8046 0x1e1439e877704a2 0x125421183db0b76 0x1a74442836502ba))) (q (q (w 0x1b8c11088031076 0x2d42cf801f0dca 0x7fc15e81050766 0x8c156823f0012) (w 0x1ddc0c68792803f 0x42c11f87850e7a 0x1b8c44286e50d3a 0x157c05ac6ed0d62)) (q (w 0x1b9441d810b0b76 0x19ac14d876a8287 0xe74284801913d6 0x64335829a82bb) (w 0x29f4115815c8033 0x42c11f80b50b6e 0x1b8c44286e51076 0x5760a186ed0d62)))) (q (q (q (w 0x8ac284801913d1 0x5742af85b714fa 0x20ec085823f0286 0x8c135818b0dca) (w 0x1dea00cc59f0dca 0x2d4230876b006a 0xc42ac85dd0846 0xa1407280f90372)) (q (w 0x1ac4372810b050e 0x50c11085730dda 0xd6135805f0046 0x2d608f81290e69) (w 0x114230883113d1 0x167c37686b1149e 0x61a022c60d0c3a 0x1a040228015013e))) (q (q (w 0xdec02c80b50c1a 0x77c08c8c27182a 0x1f9411f82bd03ba 0x1bb435886e3110a) (w 0xc419085730b3e 0xd4120825f04c2 0x42c2cf80190286 0x17c13582bd003e)) (q (w 0xab4011800903fe 0x87a00ac25b028a 0xab400a823504e2 0x5600481450046) (w 0xc0200cc2350519 0x27343d5401f8046 0x1160038bac806b 0x1663a081890e29))))) (q (q (q (q (w 0x1e2204fc0cf0e8d 0x15c38e40b58312 0x7bc4e388d6819f 0x47e157812300ae) (w 0x48e3cd80790f3d 0x48a094c7e50fed 0x2d43a441438b66 0x4263588108816b)) (q (w 0x16da0a2c14d0f5d 0x30b4490414d8072 0x61e05283f882bb 0x149c27a80b10289) (w 0x6261d68392828b 0x12d443c821d11cd 0xb2a0c5c6cf0d5a 0x1e243a480b504de))) (q (q (w 0x63601189e6816b 0x6140188cf90bb5 0x87e163877c843b 0x8e61ac823911d1) (w 0x25ea128c20318d9 0x386070887502fe 0x96e07680e904f1 0x1e410e8bbf053d)) (q (w 0x382137c06508ba 0x1e462340e193f2 0x1b44474427190a6 0x9243d0427986be) (w 0xa3611386b28513 0x175c167833b18b9 0x254459e87448537 0xb2e02b864b0d2a)))) (q (q (q (w 0x7bc536890d1439 0x183404e80f4859f 0x7bc3fb406b80d6 0xd041a2813e813b) (w 0xbc015818481eb 0x2e54094865c8057 0x1a54084412983d6 0x42637d86ff0d16)) (q (w 0x645b880b30581 0x4fe03c8201046a 0x15d20f7c5370fa9 0x13545a4826101ea) (w 0x205410088630756 0x4fc00f40f5919a 0xb56032881101c2 0xae615c836105b9))) (q (q (w 0x2c1018471012d 0xb6e0ff8ae6812f 0xb7629e88e90e59 0xb9e37187e5126d) (w 0xf420c6c18d1919 0x1e3a174cc8105da 0x34414342f389da 0xa6a068cbf3106a)) (q (w 0x1942a989530056 0x4be0cd812e8057 0x330a0cdc55d1631 0x133c25387a10122) (w 0x19444f83b10b4e 0x1cca17dc79f0537 0x1c745568491070a 0x8fc47280650f42)))))) (q (q (q (q (q (w 0x15945588863102a 0xbee3cf82fb0e92 0x1f7438482cb0e39 0x2c43d0826b11ca) (w 0x194048801d00f2 0x2e52165c79f05f6 0x120430d42fb8d6a 0x181415885e90f2e)) (q (w 0xdfc1c08299007e 0x1ac411182250d16 0xdd40f180ef0d5a 0xfe3ad824307ba) (w 0x7ac1218c3d0245 0x6c057403f807e 0x8ac502405180a2 0x1e8421489cc815f))) (q (q (w 0x273440b8d4e81df 0x1e844d3818d0e3a 0x43c1be81a083d7 0xa660f585b306fa) (w 0x43e1be85b3021d 0x7ac08784c91029 0x1843be84290576 0x1e841f6837d0532)) (q (w 0x2444304410f8f12 0xcd43d041eb8eb6 0x1e6c0c689108533 0xa6438686b10342) (w 0x43c3c483ed0eb6 0x1e220d0c37d00c2 0x5cc0f540ef81de 0xf2417f84db0132)))) (q (q (q (w 0x16dc0a685bb078e 0x1c3441d869d0d62 0xdd41f680ef0e0e 0x1df43c487a10852) (w 0x1e5a04cc10f0342 0xd3c3ad40ef90d6 0x68601c82dc821f 0x7ae07187df0309)) (q (w 0x126401c80b1021d 0x3c410e84a7068a 0x1e241be879b03d6 0x38c51680230efa) (w 0x83401540f18132 0x26407884bd11b6 0x682015c36f145a 0x250c4ab8897094e))) (q (q (w 0x23d41f68cdb0dfa 0xdbc01589530f36 0x3c63c48099145a 0x43e01c82390eb5) (w 0x23342d4818d094e 0x1e6c47a80f1041a 0xfb4516802b12a6 0x43a015c0990f12)) (q (w 0xdbc60d89191186 0xac04c83ed1692 0x1e6a078c7890ae6 0xac04c80f11086) (w 0xfb4084814c8057 0xac26183b70336 0xae0c687890132 0x1e241f680b50e39))))) (q (q (q (q (w 0x130c1dd40b58056 0xdf405a881510c6 0x2d63cb802b8056 0x176407189d704f9) (w 0x3c604c888f0a9a 0x32541ba8cb312b5 0x8c3be80b501e2 0x2d6015818d0132)) (q (w 0x10b45ce847f0a3d 0xdf432586950fb6 0x241c23f874a81e3 0x1bec31f87130e9a) (w 0x9f2078c3ed01e2 0x223c2a6838302c6 0xdd43c480f10213 0x25ac01580230efa))) (q (q (w 0x63426488151696 0x1d2205ac099016a 0xc7c10f40f194ea 0x1cdc3cb871d0e66) (w 0x8c015837d0776 0x26604c88630f12 0xedc3cb8adb0eb5 0x1e6c1f688630132)) (q (w 0x1e2401580b5031a 0x1d2400087968133 0x2643c4802b031a 0x13d45f2858e8057) (w 0x19409987a08133 0x208c5af40b58056 0x58e0a6810f8dea 0x1c245948439045d)))) (q (q (q (w 0x1e8405a86a10df6 0xf941ba88e500ca 0xac0ca80610efa 0x6563cd80b586fa) (w 0x1943d082810fb9 0xba4107419b8056 0x1fe438841a1898a 0x174421181a10a56)) (q (w 0x192432f87071756 0x1e840cd852714c2 0x1840ca80b50b66 0xdf401580650b06) (w 0x2f843a4419b8e92 0x1e840cd8039145e 0x66e0158065016a 0x1df43ca80cf07e1))) (q (q (w 0xac03287a10336 0x1e8421c82ba819f 0x1df41f2802b00ca 0xce01981de8337) (w 0x13f441181450fb9 0xa3416f865d02a6 0x1ccc66681e91756 0x2d43d085990e92)) (q (w 0x18458e802b00ca 0x33c1da82070336 0x33e1be802b032a 0x35aa028c05103b1) (w 0x200c11982d105da 0x11ac06841458462 0x8040a2805102fa 0x18442288631aee))))))) (q (q (q (q (q (q (w 0x2ca41098b3880a3 0x1a8437d87091552 0x1df455681390266 0x35dc1be80650f42) (w 0xb3c39940d18056 0x18402888450f32 0x1e843cd871d01a2 0x35dc05a837d00ca)) (q (w 0x1c72015c02b019e 0x47c3cb405194da 0x33e015876c816b 0x354081886901b1) (w 0xda42c2880310fa 0x1a7435340d186c6 0x146c01840d99076 0x2e241c889d7051e))) (q (q (w 0x9ba08fcd3705ea 0xf8448a41338706 0x2dec06a88068273 0x5160e0828510fa) (w 0x1b8c42783f50c05 0x7042a341538b3e 0xeb404b89ca832b 0x9a0cdc009012f)) (q (w 0x200a013ca8d0c1a 0xab400841a1836a 0x7e4493880310fa 0x9420dac1050752) (w 0x7660268c530462 0xb920efc1c11b21 0x7a627582fd065a 0x277c10c811902bd)))) (q (q (q (w 0x1954121822712da 0x17e437187e50dca 0x8d44df415f8dde 0x7e65b484e683d7) (w 0x2ee2106cba31441 0x33c3cf420f8232 0x87611f8d588427 0x1cca10fc3dd0ed9)) (q (w 0x8be0918797095a 0x1c42118caf10eb5 0x664389426f8332 0xa0603c821284fb) (w 0x5f202cc0590eb1 0xde43f1406f80de 0x1d343a5874f0e82 0x194084417d813e))) (q (q (w 0xa361d385d28213 0x2a541fd8d7908dd 0x2b6215dc3a70533 0x92459c870f0bf2) (w 0x1e8415d877d044e 0x1e6c30882cb00ca 0x2e5c3cb42278e92 0x2ce438486950eb6)) (q (w 0x1d24429877d0492 0x1e841d3822716f2 0x89e1d3829900ca 0xa665b18a29140d) (w 0x273421180a71559 0x160c14c864b0e12 0x169c2d581e7040e 0xe9c11385af051a))))) (q (q (q (q (w 0xb2a032c0650f42 0x19603280a7819e 0x28b413840cf8f12 0xec3cf422781a6) (w 0x1b4250427180f2 0x4f42d6428d819e 0x3312146c28d027b 0x230c41d894305ba)) (q (w 0x30ec2cb87070e16 0x7466580b10f3e 0x8c3d080cf0346 0x190408f42bb80ca) (w 0x165c02c411f85ea 0x43408f83db1222 0x1c24386864b0d62 0x33c03682bb139a))) (q (q (w 0x8c3d08065027a 0x7202cc271051a 0x9c602c8213146a 0x118c23083dd0a9d) (w 0x1a2c467849c851b 0xfc42a7870900a6 0xf6c3d082d91116 0x33c0368b7109be)) (q (w 0x1e6c10382710efa 0x1640328a2d00f2 0x1cca15dc89906de 0x1db43ad83dd06b6) (w 0x137c14442cb8162 0x19407282cb0576 0x164138877d019e 0xdbc03c879b145a)))) (q (q (q (w 0xb2c26f87a08513 0xa3435488231742 0x1df4067806d0512 0x28b403c879b04e2) (w 0x1d241b7805900ca 0x8fc03682cc8513 0x9c406780590512 0x1d5c5168aba8513)) (q (w 0x1bfc32586b115e2 0x1d0c3b9863f0df6 0x1e7c085802b0076 0x164138877d0512) (w 0x113a01dc0cf00ca 0x1e7c01580651a9a 0x3941db807e80b3 0x11840e48053007a))) (q (q (w 0xf7448883f10c02 0x1a2c32586b10eda 0x1c24386877d0f0e 0x89c3cd8ca500c2) (w 0x19410380cf00f2 0x89e2c1803b0f42 0x18fa138c03b188d 0x34c03087430216)) (q (w 0x1c1c41d827119ca 0x1e7c015818d139a 0x194103803b044e 0xebc10e40d38f42) (w 0x81c3cf85ab0056 0xd743be8429134e 0x87606787a10076 0x2a43b683dd14e5)))))) (q (q (q (q (q (w 0x1ac410e80790f36 0x2734384870d0d2a 0xd744d3877d0852 0x1e8401d80cf01a6) (w 0x1dbc4f4825281a7 0x1e5c1c4875a843b 0x1e43cd877d019e 0x2dc41ed80230076)) (q (w 0x1944f380d30426 0x311a069c0d30046 0x34c6728227934e 0x81c52582070076) (w 0x14ac3fa829881a7 0x34c129c7a10b06 0x9c6032818d0076 0x1ac43cd82d706bd))) (q (q (w 0x1d24518875b0e1a 0x33c3d0827112d6 0x1940c680d30076 0xa261c4879a84e3) (w 0xde429280cf07c2 0x33c1f08065031a 0x8c3be803b0f2e 0x34c13881090f3e)) (q (w 0x63412941098832 0x25bc389427180ca 0x1a54216826f0332 0xf8468280cf0c96) (w 0x1e7c13880230efa 0x214c20c826f819e 0x42601d810901a6 0x1e7c02c802b0d0d)))) (q (q (q (w 0xa36084876c80b3 0x1cb214cc64b182d 0x1ab40a18b9503c6 0xfc3cb82990cc2) (w 0x16412180cf07ba 0x1843be871d051a 0x1d2401d80d30212 0x6c414c8708807f)) (q (w 0x1e842c184290ba2 0x6c63be80cf00ca 0xa6435680f108c1 0x240a146c0cf07ba) (w 0x1e9438f8d7305f6 0xf74146874b0e6a 0x4a4399428d819e 0x1e5c3a4871d0286))) (q (q (w 0x6c41468c1b0482 0x1643be8079019e 0xfc069873700c2 0x4243b6803b0212) (w 0x2c41178912807f 0x9bc64a85b300f2 0xec3fb864d0d7a 0x1ccc68a852b007e)) (q (w 0x16601d87970e6e 0x33c3d0842904a5 0xfc00e877d0076 0x7601f803b0266) (w 0x7ea069c03b04e1 0x1df41f08065031a 0x1e7c06980cf0046 0xde44a7401d803a))))) (q (q (q (q (w 0x1e92069cc9500da 0x1b4069875d04f2 0x129c1dd8c4309fa 0x81406788f30b56) (w 0x164011877d02fa 0x25ac058803b00ca 0x2742036c03f003a 0x217c35586cd1206)) (q (w 0x1e7c0c683e11996 0x1df44b5817d00da 0xec06780650046 0x1b600e8059007e) (w 0xd7a069c0650319 0x68c3be875b172e 0x1a5402c8065195e 0x1c3435887090d76))) (q (q (w 0x1e8400e80d31446 0x7601f803b00da 0x1e7c01c8bdd0e91 0x1e84069801d00f2) (w 0x1e6a00ec03f00da 0x2a4008403f8472 0x16600e8065010a 0x1943cb848b0439)) (q (w 0x1843be879b019e 0x87c3ad803b00b2 0x33c02c80610efa 0x7401d82270076) (w 0x1bec34a8b4480db 0x1d5c3a1863f0efa 0xac030810b0ede 0x1e4672879f00b2)))) (q (q (q (w 0xec00e820700da 0x3aa00ec0cf00ca 0x218c00e403b93fa 0x99a02cc75b0756) (w 0x1860308787047e 0xa6c03080b71929 0x72030c01d0426 0x18602c8061089a)) (q (w 0x84a032c8150039 0x133c26184c9071a 0x74030805900ca 0x3bc09140598eb6) (w 0x1c6a015c02b00b2 0x12e400e402d805a 0x1860538059057a 0xb0407f806f08d1))) (q (q (w 0x184053820105aa 0x84c11a88150aca 0x4fc0894061803a 0x84c11a8565014e) (w 0xac3c44065803a 0x1e1c3b687a102da 0x1314053856500c2 0x74109881500ca)) (q (w 0x2d4399402b8502 0x26c4b583790e3a 0x236c0158059057a 0x1863be801d0402) (w 0x2ac40c683d30139 0xac3d08255003a 0x21ba032c0610046 0x19438d82af0b02))))))))) (q (q (q (q (q (q (q (q (w 0x95400e809b1562 0xac02c82bd0f42 0x1b62ca80610046 0x1cc415780570add) (w 0x25ac558806d0e22 0x1e8412a801d0136 0x8c0158059057a 0x11c3c5406d80c2)) (q (w 0x25ac558871f0e6a 0x7410088db0136 0xac02c82bd0f42 0x194023c0610046) (w 0x2ac4444871a80cb 0x1e8412a801d0136 0x8c0158059057a 0x1be023806d00c2))) (q (q (w 0x1bc03288890e61 0x1e8412a804700da 0x1644b580610046 0x11e00e802b1562) (w 0x24f2030c88900b1 0x2ac4030878f031a 0x164023801d0056 0x11c01d802a80c3)) (q (w 0x1e2201dc01d102a 0x19600e802b1562 0x634023828900b1 0xf8400e802b1562) (w 0x1df401d879f00ca 0x18201dc4850046 0xee01d87a104aa 0x740158ab10319)))) (q (q (q (w 0x1e2416b879a80c3 0x1e840238ab100b2 0x1b600e802b04da 0xea037c0470f35) (w 0x47c01dc79700da 0x1c05c406d8056 0xaf43d0803b0346 0xac558802300b2)) (q (w 0x742b2879f008e 0x1ac422f83db00da 0x2734385870d1286 0xd6401187a100c2) (w 0x2ac43c4806f00b2 0x2042003c02b003a 0xac00e8ab101c2 0x332c1f0803e80db))) (q (q (w 0x184461806d0f3e 0x11c05880070efa 0xac402c82bd00ca 0xf84406403f8076) (w 0x1e7c003877d00b2 0x9542e8870d0d62 0xac01f89fd00c2 0x1a540168047003a)) (q (w 0x2ac412a85d10e12 0x1df401d813d00c2 0x1e00e802b000e 0x1c3d0884501e9) (w 0xac023803b007e 0x763ce8007803a 0xae3c489a10f3d 0x1cca016cb370f25))))) (q (q (q (q (w 0x1d4201dc71d013a 0xfe0038c450082 0x204a020c2eb0039 0x166c37182e7110a) (w 0x1df4020879d17a2 0x1d22023c0070046 0x26c462f40598186 0x11f42398101083a)) (q (w 0x11ca030c36b0766 0x196011836b00fa 0x1f9455d83e5048d 0x1941d285a10dc6) (w 0xf6c02c8061007e 0x11c011877d1666 0xfe061824102f2 0x13f40d481ed05bd))) (q (q (w 0x16242c8879f0e92 0x11c1b5803f094e 0x1534061824102f2 0xbba01fc0070f3a) (w 0x21a40ce8bb90526 0x1e5c4ab80e3083a 0xfe01f80c30fbe 0x1d2c0f6815f115d)) (q (w 0x1c2f987a70f52 0x129c4c68bd0808f 0x7b46318cef036e 0x11c2f981ed02be) (w 0x30c0bc803f1086 0x5e43cf801d0a9a 0x61201fc0c30e92 0x15344a98431189e)))) (q (q (q (w 0x3643cf4047807e 0x8c3be859b0dca 0x117c0e08c5a80b3 0x16435584a7185a) (w 0x8c3be83e101b2 0x1e7c4f380470a9a 0x1df41bc803f0046 0xfc3c487490046)) (q (w 0x2b0c18784f280b3 0x143c2a685c116e2 0x18402c879c80c3 0x66c3b64059800e) (w 0x2f444f387890002 0x215c2cd8c2d0f2e 0x1e743cf8b8d0df6 0xfc030805909fa))) (q (q (w 0x1052000c0070046 0x1e7c3c4826b07c2 0x164011877d0002 0xfc26f8061007e) (w 0x1e7a000c05904d6 0x31ac45740658dd2 0x1df44f38379078e 0xb8400e80650046)) (q (w 0x1642a6802309e6 0x60008061007e 0x8e0a58209001d 0x134a01fc0070f81) (w 0x1c26c4059800e 0x19600383be80c3 0x1e42036c0070779 0x1c1dc406f800e)))))) (q (q (q (q (q (w 0x1f600389c080f3 0x17f2042c00704c9 0x1c153409b800e 0x29e0038444813b) (w 0x1df2003c00708a1 0x319c03740a987aa 0x2c600087a080df 0x26a205ac1fd0249)) (q (w 0x8d427d40b796e6 0x30e25f82b88173 0x35a067c1ff0369 0xecc04040d38976) (w 0x35e6a2801c8103 0x2ba06cc2f10039 0x1bc65040af8452 0x3860fe814480df))) (q (q (w 0x71204dc5b30135 0xbd43be40eb862a 0x3d61fe877c81df 0x1df2084c3ff0ef9) (w 0x111c3be410b8802 0x47e225877c8227 0x1df2091c4090ef9 0x24c3be4125880a)) (q (w 0x4a6205877c8127 0x1df2099c4070ef9 0xf443be413d8806 0x50e1eb877c827f) (w 0x106a0a2c3c305ed 0x2040cd414b8786 0x57e00d8a128103 0x382073c40f01cd)))) (q (q (q (w 0x42c23a40e18982 0x20ac57c416d8202 0x30c20bcc59b0dca 0x291c311417d88fe) (w 0x3b425b825a830b 0x92a0c6c5030a02 0xd64105818b0a5a 0x1ce425d87608317)) (q (w 0x3740a1419d88a6 0x48c01040dd827e 0x140c28088d08247 0x48e09481228347) (w 0x8e0e08023028d 0x11e2094c3791609 0x29a0a3c3630226 0x201a0d4c11f01fa))) (q (q (w 0x42c01041b181fa 0x2bf408441b581ea 0x322c47b41b787b6 0x11da0e2c6e31046) (w 0x4fa041c0830276 0x4ee487817b036a 0x5ee0dd81830b95 0x208c28a897f0fa9)) (q (w 0x7be29c81ee8377 0x1814044899b0bd1 0x234045808f0bce 0x3bc27940898956) (w 0x50c4e7813e8117 0x7ee1508174811b 0x806217809d191d 0x214621831b0189))))) (q (q (q (q (w 0x31609283271396 0xe4403d82970005 0x2bc423183db01ca 0xe1ac86790d62) (w 0x372072c23b04a1 0xa940c440dd9002 0x15b42ae890e8313 0x6260268188840b)) (q (w 0x81e4118b390f41 0x124c3a68b470e9d 0x168c37188230f42 0x149c6a44209813a) (w 0x1d6c5a287968417 0x78c3cd42138f12 0x1c743a4875b0f12 0x1042d186ed0d62))) (q (q (w 0x27420783db003a 0x7220f1c5c310f6 0x300a0e4cc7f15e2 0x1ac43c481c900ee) (w 0x1b8c37687e5110a 0xf6c00e80410b46 0x184207809d024a 0x78c026897b01ca)) (q (w 0x50a03bc5c310f6 0x208c05140e58522 0x1043d0859f0dc6 0x28e2e18125003a) (w 0x18a092cc130f41 0xd0c0ed4063807e 0x7ec0a1c1450682 0x7402080630592)))) (q (q (q (w 0x105c01e887b00ee 0xf60518a890b86 0xb22031c2a10721 0x2d0c0d641438286) (w 0x168c37187e5110a 0xa540ba82a9007e 0x18c20b82a10286 0xb2403b801d0082)) (q (w 0xf40518a8910f6 0xf620c8077055a 0x105c1c8831b1885 0x74020820901ba) (w 0x18e01e8ac3082e 0x105c11e83a51275 0x31e403140779586 0x1ca2031c03d00ee))) (q (q (w 0x6b4437875516b2 0x167c37188230fca 0x88400e804100c6 0x1ca2031c03d0b06) (w 0x18a051c75511be 0x55450140638832 0x86410d84d102b6 0x90c0218cae81bb)) (q (w 0x1af43f280dd0482 0x1b9437586e30caa 0x106403b809d0b46 0xbe4110801d0082) (w 0x21ec164803d1586 0x3c413a404380c6 0x9f203bc6ef0bf2 0x196c3718077110a))))))) (q (q (q (q (q (q (w 0x10468a82c90f12 0x18c01e8221003a 0x2ce43dc40438086 0x494062804280c7) (w 0x1de2c1801d0082 0x1e64155818d0315 0x2d0c074875b0f36 0xb2417c8789084a)) (q (w 0x2214375894310ae 0x9d437686b10dc6 0x2742d186ef0bf2 0x325a062cd150312) (w 0x37615481dd041e 0x6bc30182ab0eb5 0x3a45a180dd0356 0xb2417c878901da))) (q (q (w 0x31437188850fca 0x1bbc2fc827504e6 0x21ec04e83270b46 0x105c021818900ee) (w 0xf4110801d1586 0x5ba062c2430082 0xaac52789ed031e 0xd64533887900b6)) (q (w 0x1d1c04f83791686 0xbe406287410e9e 0x1b9434e82c900be 0x22143f286eb1286) (w 0x168c37686b10dc6 0x1dc43d809d064e 0x2b0c20b80430312 0xf600e8041007a)))) (q (q (q (w 0x229a020c0ef03f5 0x84a021c0ed07c6 0x167402dc6e3110a 0x210c254895280ef) (w 0x3761228a9a818b 0x15ea074c03d0ed9 0xb12063c037018e 0x281c57b83991516)) (q (w 0x7bc3ad888b03da 0x1b944158537049e 0x1f9441186eb0cee 0x166c37785f90dc6) (w 0xf43cd876d013a 0x1d6c4138b8681df 0xc2077c79b01de 0x93407740f1823e))) (q (q (w 0x7b44b640ef8e92 0x7407787a0824b 0x50e21c8c8e81df 0x516184830b11f5) (w 0x49434f81110255 0x1d240a281790afe 0x250c372882b06e6 0x166c37187e50dd6)) (q (w 0x4440f682168223 0x1b94377882b0bf2 0xa431e87490b36 0x254407982768053) (w 0x22142fc839f15ee 0x1bbc159882b0fca 0x7b42cf86e50dc6 0x18cc33780290aee))))) (q (q (q (q (w 0x93c0f7860d0bde 0x1e543a482bd08b2 0xdcc3cd85390a6e 0x1d243b68387004a) (w 0x173a014c0ef007a 0xa43a48795004a 0x54408a8bb68053 0x72077c1c7029e)) (q (w 0x1e2463c87a10052 0x1d2401287a1111a 0x31d40914025803a 0xfac0d94029955e) (w 0x3b4112827481e7 0x86c04788d881db 0x31a047c0dd15c6 0xcc17183cd042a))) (q (q (w 0x88c2e183db036e 0x23740478221044a 0x4c43f285f9024a 0x20ac32a869d0d82) (w 0x1f2437286e30dde 0x1e6468a81ed0b3e 0x3a41ba87490f36 0x31e405584fd0592)) (q (w 0x13aa055c091004a 0x68c171852f02b2 0x17942f082230faa 0x7740198a87011e) (w 0x46c09a8d1501da 0x4c43f286b10bf2 0x1bbc41886550d82 0x7b437286e30dda)))) (q (q (q (w 0x1e64457837507ba 0x1d243c4879b0eda 0x2ac01282c9007a 0x1a7c0628c948067) (w 0x1db41ba88af0dca 0xb2401e80330e92 0x612019c0ab004a 0x10940cc804301e6)) (q (w 0x7b40e78231057a 0xf741ba837f0e92 0x1bb441588850d62 0x1db445786e50dc6) (w 0xf43a487890f36 0x9401980010592 0x2a1c3c540258156 0x9400e40338f1a))) (q (q (w 0x2bc40798140804b 0x4d41bf84251686 0x9201ec79b07ba 0x1c4093404390ea) (w 0x2732047c025046e 0xbc437188230872 0x5402181090f42 0x4fa021c08f004a)) (q (w 0x104c45484230526 0xccc0658548811f 0x304c28c829d0322 0x2ae21c87730182) (w 0x3060ff81050031 0x6601281ff0031 0x4e01280130115 0x326a062c3f305e1)))))) (q (q (q (q (q (w 0x1f7450d85270026 0xbc437188230872 0x4e3cd80c50086 0x4e009807105e1) (w 0x1b8c44281210ed9 0x106400980070b36 0x3140218c8a818b 0x1e640e285a2818b)) (q (w 0x4c4ec80070086 0x802009c79b018a 0x1e240098025002a 0x4e3d082550086) (w 0x361a021c11705b5 0x7e45b4855d053e 0x13dc07340c5804a 0x31e012881110ea))) (q (q (w 0x26244eb860f0bad 0x2dc12f82610062 0x4c43a881103fa 0x5ec0af40b7804a) (w 0x31c05b814b0042 0x204443a82c903fa 0x2de01280130172 0x2da40fc895d1b0d)) (q (w 0x21d44bd817f046a 0x27aa065c0251022 0x109459b8a6700ae 0x2214358806f06f2) (w 0x1b8c376869d0d7a 0xb242d086e50dd6 0x79c065879b000e 0x27f44bd80c702ce)))) (q (q (q (w 0x4c43a83db04d6 0x14ca037c0b7004a 0xdfc14b833913ca 0x2214415806d0eda) (w 0xb4c02c86e50dc6 0x116c0f383db018a 0x73400682350036 0x52c05980190b92)) (q (w 0x21d405c82c900de 0x7c05b80250026 0x66009802500de 0x3044ec8b0105a5) (w 0x2442078c95039a 0x21d405b8019091a 0x4e01280130b92 0x178c3c44019803a))) (q (q (w 0x794012401b8f42 0x32543e740198032 0x7c400d401f985a 0x4c01480190e66) (w 0x210c1308d868053 0x276400f8b6903f2 0x7344088871181a 0x940f580290b92)) (q (w 0x6600e80190026 0x6401288410025 0x31e40094019803a 0x1e7c009c01d0032) (w 0x2f8c0a380f08033 0x6e401081b50206 0xdac4c68449015a 0x1b9200fc54b097e))))) (q (q (q (q (w 0x231c239402583ea 0x16442c4841d02fe 0x12fc1d9836b032e 0x166a014c5530002) (w 0xcec2eb4025804a 0x154c0e089730b22 0x12fc2c440598982 0x6442a4406d86d6)) (q (w 0x2ce45af8443163e 0x1be442882306f2 0x201c0618d331319 0xe9412e8d3b001a) (w 0x2c445af4091897e 0x2de411806f0167 0x2441b58a450821 0x152c5bd40b9897e))) (q (q (w 0x30626084fd0072 0x213c22183cf0a91 0x208c1bc843916be 0x152c03640c3910a) (w 0x162c0c981c2818b 0x262056c4f5015a 0x2b425f8beb12ee 0xe42a584f509e6)) (q (w 0x154c2df409989fa 0x201c07e8256815b 0x10440c1817f0b22 0x12fc1b580910172) (w 0x4c0154091874a 0x2e6009873c8057 0x1082063c0130a45 0x4c3b240cb8026)))) (q (q (q (w 0x39e009879281bb 0x1c9a074c0130f6d 0x4c36b40ed8026 0x4260098ac881e7) (w 0x32fa088c013199d 0x4c0fb41178026 0x48600986da8237 0x1742009c0130059)) (q (w 0x12bc396402d887e 0x2bc2f841238962 0x167c6098a3b0dca 0x2be1ba83e507ea) (w 0x1daa092c3e10ed5 0x4ae4d085b707ca 0xd54490830701a5 0x96401640d38a12))) (q (q (w 0x4c60e5859e805b 0x50627e86690071 0xd20a2c3f714fd 0xe940cf40359936) (w 0x167c3f38a6c8297 0xda4211807c829f 0x200c057841301ea 0x33c00a85cb0eda)) (q (w 0x1e6c0e0814f0e3a 0x9543f4885d0e66 0x643cb87a1057e 0x28612480a0815f) (w 0x2cfc441830b0c11 0x208c2fc8cdb171a 0x1b8c37780a11076 0x167c3ca87490dca)))))))) (q (q (q (q (q (q (w 0x2bc3cb879510ba 0x1cd2050c0190f42 0x2be091875d0976 0x904563832105cd) (w 0x20ec2dc8221050a 0x401c859d0dca 0x48e0e081fd0142 0x54015883d01b1)) (q (w 0xb2409181a703a2 0x36605080010072 0x84434f83c50129 0x33c01d40958d82) (w 0x1f942dc80950f12 0x1b9437183e11076 0xb2406c8c6302ba 0x2840008c950072))) (q (q (w 0x20ec095403b8f2e 0x401c82c9012b 0x25604a86e481b3 0x4142d881a10329) (w 0x1b92091c1c103fa 0xec64a82c90192 0x5462d080a10002 0x74401d80d9105d)) (q (w 0x54461680a1034e 0x36601c81768077 0x3620a8cb8d0235 0xee05080010076) (w 0x1daa019c3790065 0x620aac7431766 0xf940aa403b8076 0x1674372883b19b6)))) (q (q (q (w 0xb24004819b007e 0x1da0aac03b0142 0x284164806780ce 0x336a03bc03b02aa) (w 0x5403341558696 0x1b9441d82c902aa 0x28401d807718c6 0x1de012877280cf)) (q (w 0x556232842b13d9 0x1812033c0670031 0x357c22f83050632 0x2cdc2128877006e) (w 0x268440f817306f2 0xb2434e83e11502 0x221403387891076 0x1b9437686b10dc6))) (q (q (w 0x28401d803f0b3a 0xf6c0a540378032 0x1b9441d8397029a 0xec01b803f0b3a) (w 0xea402e40678142 0x1c74094875a80bb 0x167416486e3110a 0x19c02e803b007e)) (q (w 0xde3cb80a1006e 0xec01b803f01ad 0x8b402b81e0806f 0x7343cb871d0192) (w 0x1b9437187e5110a 0xb242e480150b3a 0xec01f80370142 0x1d6c186879680bb))))) (q (q (q (q (w 0x1bac37186bd110a 0x284164879b0b3a 0x17602e803b007e 0x1b9441d827b19b5) (w 0xfc02e859d00cf 0xdc01d80a10592 0x228438d40378032 0x53c3d0403b8e52)) (q (w 0x167c37188230076 0x2645c6403b802a 0x20ec01b89cd013e 0x167c37188230dca) (w 0x21bc0d6405d8f42 0x160c02e80970162 0x167c37188230fca 0x27c2e8405d8076))) (q (q (w 0x17401c8b8d0eaa 0x1b94371883b1046 0x17601d85830b3e 0xee02e803b0261) (w 0x167c372883b0055 0x402ec0390592 0x2542cf403b8076 0x24407b804a812f)) (q (w 0x29c19487788123 0x16dc08183db07ca 0x7c03684fd1362 0x21f200fc0910a96) (w 0x75204cc3370362 0x6fc01080310636 0x55c4c681090372 0x1de204fc4bf100e)))) (q (q (q (w 0xf9c3b888d10166 0x27c05e81a907ca 0x88404c800d0452 0x53437b83db014a) (w 0x1b8c411801f0072 0x2442cf86e51076 0x123401b803b002a 0x7a2006c03b006e)) (q (w 0x54c1e7854302b2 0x8a43a1897f06e6 0x208c360883b171a 0x2942cf86e50dc6) (w 0x124c3bc401f8dee 0x1fea04fc11b07ca 0x88437b40a187b6 0x12fc1d28180817b))) (q (q (w 0x32601d836b006e 0x1b8c3f2801f0145 0x40e00680c90b3e 0x20ec2db801f0569) (w 0x167c37b86e512ea 0x4a610386f48237 0x46a0a5c27b19b6 0x160c0a5811b8072)) (q (w 0xec00680c50192 0x54466d40c5806e 0x1d20a5c83b0072 0x208c05d89cd010e) (w 0x167c37b86e30442 0x13f40b6810b0846 0x1d64d880490202 0x1d413d81290b6d)))))) (q (q (w 0xecc08d84fd0b06 0xdac00680c9018a 0x27c2db40758076 0x1b94371883b1046) (w 0x32400680750b3e 0x297a03ac0c509fa 0x160c25f81dd0232 0xdc2cf86e30fca)) (q (w 0x52c0814087801a 0x20ec2db808712ea 0x1d42cf86f70dca 0x3406480c509fa) (w 0xeb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17114734827),(1,4783799796236782786579452357383443826873163849),(3,16107503721),(4,110513871986841),(6,8892235973164367028280),(9,1540354226185265174),(10,110513871855737),(11,210015244574767),(12,124),(13,1144037458775334968),(14,120),(15,35228436425418725127620345383344619576),(17,596757225156387529087012618404),(18,37783396479483338398801944),(19,945901042652929926598287278110),(20,9408924972110761762969),(21,208922242547803),(22,210015244476447),(25,15385638526245441110107),(26,14094456513078320160870),(27,15436030008),(28,15704498285),(29,8892339560353843060792),(30,7140255034239808753156818301788242),(31,16108011625),(32,1058472920320909402),(33,8744716063774447304857),(34,8634116626737590403128),(35,1148550411903099073),(37,8892393616748611903657),(40,170434503893048),(42,188022595510297),(44,77077913371530810539647145),(45,1697983518389895259),(46,9408893443058367930424),(48,131957033337000),(49,14094456518568361812030),(50,119311240331416),(51,1697973620637147227),(52,4464440851152175808532),(53,381132203269586920405971937932700366839816),(54,8892402629997194125513),(55,124826276852666623742140489),(56,207274989453546),(58,9372031467463956701240),(59,594275296537653122859770011672),(60,123159866671304),(62,68010268698600098332475585),(64,117111478624409),(65,68010194893594008600387720),(66,1008927277105873092),(68,886399224083175538638557904923),(69,130857723322458),(70,120959836323930),(71,945879890288437287582914265144),(72,8892371098751280423105),(73,87421711769690),(74,13909853954450154946651),(75,67707667880922967756726328),(76,72846304040963891619397801),(77,8855491124145616265308),(78,16107765865),(79,115461787674055213144842331),(80,9371941353688960696382),(81,1396255535347728510),(83,72846082666534654857969816),(84,999920077112557658),(85,4868303229840917292275650773344312),(86,9408924974859943420073),(87,1035937876733272169),(88,16175161470),(89,14353287334229856444446),(90,918840438198337684),(91,1022656045171659083715608911902),(92,11275305000),(94,851249057170817080),(95,139650795946135),(96,8892371081156140965997),(97,15237582623616531218523),(99,130307833036972),(101,1008927826794610844),(102,8892344075504248758444),(103,1085491219550183577),(104,8892344068356080738440),(105,2535600816101957538717845011374105),(107,131954281259112),(108,1053947874310561848),(110,13422788680),(112,8892393620046609875113),(114,120959500763226),(115,15033401440),(116,16107143280),(117,596753899651044774345991241788),(118,10201563160),(119,72544109330920246716211336),(120,1013432525530710106),(121,1080994768224878794),(122,123709890863194),(123,1067480119575584937),(131,7890714028110528260640799648743450),(132,15906717853),(134,1396247838766334064),(135,209465488818267),(136,14020669542281711714430),(137,123710025097306),(139,229264282435776),(142,1071983718196125861),(143,123710024704090),(144,1080994768224952517),(145,9408924968810079133849),(146,8265096176868600275028),(147,206724293787769),(149,14020534418892412256347),(151,11476992167),(152,8265096213704387534904),(153,121510330343514),(154,12987016787981905911887),(155,1144006672785547321),(156,37783396483983089936851017),(157,71939757281747201628553306),(158,121510330736730),(159,122060556288090),(160,8892267489018124410989),(161,572023680109600830),(162,208915598581789),(163,8892344074404334141530),(164,69825095843902),(166,208922913775708),(167,69827108995097),(170,479133691441186969481541823763472110026776),(176,1711436585461522509),(177,8633648252375605674075),(180,1148547113099731137),(181,1711540490115465261),(184,1013416031648350361),(187,864759856052928568),(190,481941791286378569),(195,29017651170518961222033452),(202,72846082535912671599206553),(203,9408924972109620912303),(206,1080973873006977129),(211,126457259958377),(212,596755109130428877059203989594),(218,123709890592858),(221,1860202158906581038),(222,8892375579808234807432),(230,14228111443),(233,130857655902378),(235,139653010104424),(236,1013427027100115097),(239,1085473625820594345),(250,15385147569005946118168),(258,1148547663124037863),(261,25637667055),(262,14021110831814080569376),(319,574474001295427046650863141000),(321,7121298993149453271197),(353,139653010104376),(355,188026689691739),(356,2089050),(365,959372836119806105),(373,12885893177),(377,131956428636255),(385,29017651170518961557438492),(408,8892389116447317893286),(411,8892402623947866644649),(419,58337681405927365620785305),(420,131406673731742),(421,123153691680859),(435,1143997876692525113),(445,188022998581279),(459,140203504967873),(480,4686036005156035461182),(526,140202833862830),(582,140203236532417),(601,1085495068377850032),(636,269893900516243557038376058904),(650,227057674657871),(675,8301904131263823216793),(688,1058473471284469929),(694,1148547663124029642),(705,17047224383),(706,1085479673335890089),(707,210015244656719),(728,8892344059559786389657),(735,8892402629997193863337),(755,216059135492124),(761,1148548761964232878),(779,8892199942722308874400),(788,3514649),(810,3416379),(813,206721072169081),(846,3416411),(856,3514721),(862,3481959),(865,4259921471596003675859214136000913959345684504),(891,563016481123041336),(1001,1013430876397371487),(1006,25636626542),(1010,3383607),(1025,13691789501),(1027,132507192058014),(1039,1711436584387829820),(1041,3383679),(1045,3416405),(1053,3416445),(1086,1085473625686220960),(1090,3383639),(1096,4686036004055584063548),(1104,25636626529),(1107,1585320401323122720),(1123,1067481769648562348),(1125,25569517678),(1128,213310356422684),(1129,1071983718397690025),(1151,188022797254681),(1159,130857454854347),(1168,4612231013362907709496),(1172,1085498367650930864),(1185,3481969),(1210,1053947874310438973),(1215,25636626463),(1232,1711436585126076507),(1239,210015244525599),(1240,132507057873052),(1242,8892344059559652171933),(1243,1013423178809458849),(1245,25569468472),(1254,25636626526),(1260,92369178271801),(1284,11275280441),(1290,12987070831177568460873),(1291,109962438058089),(1319,23576414872910430543773720),(1332,131407411994782),(1342,208915598811181),(1344,208915598680093),(1345,1747605571018563681),(1350,210015244656687),(1360,1697926886896574555),(1363,1085491219281576092),(1365,8892344074404938490016),(1369,170428060786710),(1399,1720545490481119279),(1412,1720444883556900943),(1415,1720545490481119263),(1453,12685000875),(1483,1540300898462031945),(1484,8301994201055736569992),(1498,170432825589798),(1499,11544125607),(1506,17047347391),(1530,1711436585126027349),(1542,106114147655833),(1545,572023679236948024),(1559,945824577541351404649922805790),(1564,140203907621057),(1583,1085497266528575663),(1595,72846303896839356083912840),(1604,123159530414173),(1607,572023680109625406),(1608,208923115651197),(1629,1085491219281748157),(1642,1711499815500619836),(1645,208920095203420),(1652,70729244569205990925131837),(1654,10201538617),(1669,8707709976289488486569),(1697,1148544911861473449),(1730,1711491017931202620)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x98c06a88c7014d 0x10742f9817f019a 0x65c03685910052 0x3403a80010aa6) (w 0xdc25f803b06d6 0xa655087a0801b 0xda01dc0ab0f71 0x1f945da40418082)) (q (w 0x1b6003859d0dc6 0x1e8403ac14f0e39 0xadc4694087802a 0xdc02e80a78aba) (w 0x17601b8087091a 0x1b8c44282c70f11 0x1c24680ab8b3a 0x21c00a82c900ba))) (q (q (w 0x35a02ec037001a 0x2a840514087800e 0x1b8c41187e500c6 0x1742c1800d0cb6) (w 0x316040808680c7 0x174006804100c6 0x13d407d8a688083 0x2c10180ef0106)) (q (w 0x28a005c4c70766 0xf6c644800b00ea 0x1b8c41d87e519b6 0x10402e80370dca) (w 0x5da005c00d09fa 0x2c043404180ba 0x3402e859f0082 0x1f74674810c8017)))) (q (q (q (w 0x208c3f2811119aa 0x196c37286e31076 0x3402e800b018a 0x27c00f89748083) (w 0x208c66d811119aa 0x167c37286e31076 0x17400580390082 0x29c043400b801a)) (q (w 0x2c01b800d00ba 0x106033859e803f 0x20432d81170dc9 0x21c00f800d00ba) (w 0xb24020800d00ba 0x30ba005c05d0016 0x3612a8aef161e 0x7e2a580f70b7d))) (q (q (w 0xda020c54b0b7d 0x1b8c3f28823011e 0x13f42db83db0b3e 0x167c372883b0082) (w 0x129202ec0370162 0x13cc27a8293025e 0x121400640638a96 0x1b8c3f28823006e)) (q (w 0x285c3d085a10ae6 0xb2426d805d0016 0x19e2a5808a80bb 0x74c1478bb70661) (w 0x144c02781330722 0x13e2a580671362 0x208c4e684230275 0x13c098859f0dc6))))) (q (q (q (q (w 0xdc2a584c10162 0xdc031804f80ba 0x1674372883b1922 0x174005804f142e) (w 0x208c105808a809f 0x2c04e859d0dc6 0x1db202ec2c9009e 0x25fc0068587004e)) (q (w 0x18e3d087e51046 0x136c01b848501ee 0x1b9441d805d0dc6 0x13c005809d0b3a) (w 0x46403640678592 0x149c07982930946 0x136c242800d0af2 0x1f9441186eb1286))) (q (q (w 0x29418180610dc6 0xdf4114818705f2 0x16e401b82c308b2 0x17427e85b700ce) (w 0x2742ce86e51076 0x1b6164804f0016 0x1d9c39f80d30e51 0x8a40c3806d0f72)) (q (w 0xdf402182c308b2 0x13f42dc82210b6e 0x1674372883b00ba 0xb24027800b013a) (w 0xdc242806300ce 0x1b8c372883b09b6 0x13c005809d0b3a 0x2c04e80d70592)))) (q (q (q (w 0xf940924043809e 0x6e00d8042809f 0x17601b84850185 0x10dc0348ab300d5) (w 0x23fc02b8055000a 0x1d9c39f872906f2 0x6c22c80cf00ba 0x1bb43f288850c52)) (q (w 0x10c26d859d0dc6 0x285c023857304d6 0x160058037003e 0x6e3ab806f0ef1) (w 0x168437180c30f41 0x2c2428041142e 0x11c2b9804309b6 0x26d404b4055806e))) (q (q (w 0x20ec5fa801a80af 0x285c2d086e50dc6 0x26c4401800500ae 0x11c02a84fd0a22) (w 0x2c01b84850ae6 0x32002c04309b6 0xdc24287a11542 0x1f94411804309b6)) (q (w 0x1404e859d0dc6 0x2d6c16d401b8016 0x2ac1498d43023a 0x15740b4856d09ea) (w 0x27402180f70036 0x11e01b80050016 0x1e22014c0290075 0xa40b4876d007a)))))) (q (q (q (q (q (w 0x136c242804706f2 0x2214372882b0086 0x167437686b10dc6 0x2c002809d006e) (w 0x3cc18e80848053 0x5a4102890f0242 0x18401b801b0aba 0xee002800b0052)) (q (w 0x5a410284fd0255 0xa4030803b0036 0x2742ce86e51076 0x10c01b800b000a) (w 0x2c42c18c12800b 0x6e00280430002 0x6c04e800501ad 0x2ed43d040058016))) (q (q (w 0x4642cf86e30fca 0x3c01b81fd18ee 0x24c1a4401b8016 0xa3c046813f023a) (w 0xb6c1c8829101ca 0x88400d804d019e 0xdc0a685b907b6 0x6e4dd80050072)) (q (w 0x30341c882910119 0x1443d04029809a 0x1f9449083db0052 0x1401c85a10dc6) (w 0x6e00d800b142e 0xe437b822101c1 0xa601b80f7000a 0x1e8401680b30019)))) (q (q (q (w 0x1f942dc822911a2 0xfa41f3883b1046 0x167449086e50dc6 0x1401c8037090a) (w 0xa450b801b0ae6 0x2f1413f400d8016 0x77c00780fd0037 0x6a014c19510fa)) (q (w 0x6540d481df001e 0x20ec0a683db1912 0x167c37b86e50442 0x3400280390016) (w 0x6e01b84c103fa 0x7f400580bd0051 0x6c04b80370982 0x6e00680050072))) (q (q (w 0x1ec03e8049154d 0xa1c01880df023e 0x4140dc81bf028e 0x144014c1ff02e2) (w 0x1141ed80111912 0x88437187e5006e 0x1e8441d80390b72 0x6c50b859d0dca)) (q (w 0xc6006800b000a 0xb43ab80b711a1 0x1e8401883e507ce 0x208c2dc822b0452) (w 0x167437286e31076 0x121400d8a17008a 0x1401c800b006e 0x362006c00d0ae6))))) (q (q (q (q (w 0x36006801b800a 0x2c04e80710b39 0x2b2006c00d000a 0x30e4015402d81ee) (w 0xe42ce86e51076 0xb450b82c9000a 0xae0058037001a 0xdc246834b1241)) (q (w 0x3416480050072 0x2e005802b013a 0x25a015c48d00b1 0x1401b848d0072) (w 0x6c005800d0592 0x7c439840058032 0x3602d859a8017 0x834361825502d5))) (q (q (w 0x2a0400b89af149e 0x195441d826b00be 0x2c2437686b10dca 0x5e3718823006a) (w 0x1e2200dcced0009 0x540d3859b002e 0x1eca00bc01b0f42 0x1eac3b381cd02fa)) (q (w 0x50462f89b11122 0x1f4211811f04d2 0x8cc40180f506d2 0x16c40ca82410442) (w 0x140f38015019e 0x26da018c1c1002e 0x161443e8bc5034a 0xc467640359006)))) (q (q (q (w 0x50c3d04031800a 0x542d881a70482 0x146768031002e 0xde08980f08063) (w 0x6d40148cbb00f9 0x33c0dc81bf006e 0xda43e98c8e8053 0x884401824101d6)) (q (w 0xa601485470516 0x540828011015e 0x140f389d9026e 0x1d5a01bc031002e) (w 0x2214012876f172e 0x33c057859b0dc6 0x276409b805f002a 0x1400b8031006e))) (q (q (w 0x1200bc0190ae6 0x1db200bc01705d6 0x15cc2cd86e503ea 0xc60f980ec804b) (w 0x6a01bc1f10171 0xc4c042401b802a 0x2f14141403b862a 0xec05a836d01fe)) (q (w 0x28405d403b809a 0x2d41a3824101b6 0xe407c804d1006 0xf6c0b1813c807b) (w 0xf43d082a3010a 0xec2c68527100e 0x70426080f7003e 0x7e00b801b0032))))))) (q (q (q (q (q (w 0xa0c03f8561017d 0x1044d8804901fe 0x8201dc1c10982 0x59430b80ff1a16) (w 0x16341b6802f178a 0x1e82010c8030382 0x38c06d80a90292 0x9a448782a90482)) (q (w 0x1cc096849b050e 0x32c08a81bd0046 0x8408480c7016a 0x1e401d84c11006) (w 0x6c00281e7003e 0x13044944021802e 0x8601080170382 0x3612011cc890781))) (q (q (w 0x9041a382211196 0x8429388070046 0x1e401d80390f42 0x70400281e7003e) (w 0x33b400b801b0032 0x38c03e401f800a 0xda449484b3100e 0x33c2d881951006)) (q (w 0x860e084c10012 0x201c2dc810f0351 0x884401831d0a4e 0x26402583370122) (w 0x19455540238182 0xd407b831d01fa 0x3442c88593100e 0xd9c0188023001e)))) (q (q (q (w 0x13040e0801f0042 0x3e00b800503ce 0x4dc37188231141 0x285c2cd400b8016) (w 0x144ec80150016 0x94014400b801e 0xdc02f81e7142e 0x33c0828011026e)) (q (w 0x3c4ec80150016 0x2e00282eb000a 0x75a007c0270f35 0x5e00d800b013a) (w 0x20ec28a897f001d 0x764676400f9046 0x6ea00bc017000a 0x1db40b081450bce))) (q (q (w 0x20ec3cd8a7d151a 0x49c37286e31046 0x2400c800b0f42 0x5e0028ced002e) (w 0x5c00a819d03ad 0x4145cc401b8016 0x79c00a80110036 0x144ec8017000a)) (q (w 0x3c00c4011802e 0x1e842cd86e30dca 0x5c005876d000e 0x1e00282eb0022) (w 0xca005c04f0135 0x166c372883b1342 0x240d381d90592 0x6400380010072))))) (q (q (q (q (w 0x32007c00519da 0xb2400481d9007e 0x14676800f000e 0xdec50a84f8801b) (w 0x268440f8379114e 0x1e3c17983e11502 0x4e2007c0070592 0x1d6c0078789084a)) (q (w 0x1b9441d80070592 0x1bb435886e3110a 0xa007c09d0b36 0x39c009842500a6) (w 0x221400780e901ba 0x2742cd86e30dda 0x17c004804d03b2 0x9ac164800503ce))) (q (q (w 0x33b4003800d005a 0x2542cd4003800a 0x1c1648039001b 0xac0918019034e) (w 0x2400180070002 0x2a0c09a81068003 0x1a7435e86b10112 0x1e243cb875b1076)) (q (w 0x1bb426d85090a16 0x343b686e50dd6 0x1e6c02781270016 0x2e00382c9013a) (w 0x1db41f283970135 0xc00382c90016 0x552005c0090002 0x1ac41ac8139028a)))) (q (q (w 0x142c3c4875b1076 0x1db437286ed0a12 0x13c0938077001a 0x123404e80070592) (w 0xc13580070016 0x64004800100be 0x12000c00519da 0x1417580011412)) (w 0x3a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h44 h50 h58 h59 h61 h64 h89 h90 h107 h114 h122 h123 h125 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u25 := (R u89 Z1216 89)
  have u26 := (R u90 Z1269 90)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u43 := (R (R (R Z4125 u50 50) u107 107) u114 114)
  have u91 := (R u121 (R u90 (R u89 Z1246 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1249 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1251 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1252 89) 90) 121)
  have u27 := (R (R (R Z4070 u50 50) u91 91) u114 114)
  have u29 := (R (R (R Z4083 u50 50) u93 93) u114 114)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u33 := (R u97 Z1640 97)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R u90 Z1414 90),Z2359,Z3372⟩,⟨Z577,Z1627,(R u57 Z2503 57),Z3689⟩,⟨Z778,(R u6 Z1918 6),Z2756,Z3879⟩,⟨(R u70 Z1102 70),(R (R Z2140 u44 44) u58 58),Z2886,Z4136⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1481,Z2381,Z3417⟩,⟨(R u6 Z648 6),(R u97 Z1721 97),(R (R Z2644 u113 113) u123 123),Z3737⟩,⟨Z905,Z1958,(R Z2802 u114 114),Z4027⟩,⟨(R u71 Z1153 71),(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R (R Z3076 u44 44) u58 58) u59 59),(R (R Z4152 u50 50) u114 114)⟩⟩,⟨⟨Z428,Z1534,(R u43 Z2399 43),Z3517⟩,⟨(R u7 Z691 7),(R Z1820 u44 44),Z2680,Z3803⟩,⟨Z990,(R u71 Z1999 71),Z2820,Z4090⟩,⟨Z1207,(R Z2274 u107 107),(R (R (R Z3206 u122 122) u125 125) u128 128),Z1207⟩⟩,⟨⟨Z529,Z1570,(R (R Z2458 u44 44) u64 64),Z3616⟩,⟨(R u71 Z730 71),Z1852,Z2706,Z3854⟩,⟨(R (R (R Z1051 u69 69) u81 81) u93 93),Z2043,Z2845,Z4109⟩,⟨(R (R u27 (R Z1346 u25 25) 27) u59 59),Z2332,Z3317,(R (R u27 (R Z1346 u25 25) 27) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1418,Z2363,Z3378⟩,⟨(R u29 Z586 29),(R Z1637 u128 128),Z2610,Z3708⟩,⟨(R Z787 u72 72),(R u6 Z1924 6),Z2767,Z3883⟩,⟨(R u7 Z1113 7),Z2161,(R Z2906 u128 128),(R (R Z4140 u50 50) u114 114)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u29 Z1490 29),Z2385,Z3437⟩,⟨(R u70 Z664 70),Z1746,Z2652,Z3758⟩,⟨(R u27 Z916 27),(R u7 Z1968 7),Z2807,Z4031⟩,⟨Z1163,Z2262,(R (R (R Z3100 u122 122) u123 123) u128 128),Z4156⟩⟩,⟨⟨(R u90 Z459 90),(R u29 Z1538 29),Z2411,Z3574⟩,⟨(R u7 Z700 7),Z1830,Z2690,Z3824⟩,⟨Z999,(R u71 Z2004 71),Z2829,(R (R Z4095 u50 50) u114 114)⟩,⟨(R u90 (R u89 Z1296 89) 90),(R Z2299 u61 61),Z3211,(R u90 (R u89 Z1296 89) 90)⟩⟩,⟨⟨(R Z551 u44 44),(R (R Z1586 u91 91) u93 93),Z2466,Z3635⟩,⟨Z749,Z1880,(R Z2722 u61 61),Z3861⟩,⟨(R u6 Z1060 6),Z2051,Z2850,Z4114⟩,⟨(R u27 Z1380 27),Z2339,Z3321,(R u27 Z1380 27)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u29 Z1430 29),Z2368,Z3385⟩,⟨(R Z602 u5 5),(R u97 (R u65 Z1673 65) 97),(R Z2619 u59 59),Z3716⟩,⟨(R u1 Z808 1),(R u70 Z1941 70),Z2782,Z4015⟩,⟨(R u7 Z1130 7),(R (R Z2168 u105 105) u122 122),(R Z2910 u128 128),Z4144⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u90 Z1518 90),(R u43 Z2389 43),Z3446⟩,⟨(R u70 Z673 70),(R u43 Z1763 43),Z2656,Z3762⟩,⟨(R (R (R Z950 u67 67) u81 81) u91 91),(R u7 Z1976 7),Z2811,Z4040⟩,⟨Z1181,Z2266,(R (R Z3104 u122 122) u128 128),Z4160⟩⟩,⟨⟨(R (R Z469 u66 66) u73 73),(R u29 (R u27 Z1545 27) 29),Z2422,Z3579⟩,⟨(R u71 Z714 71),Z1841,(R Z2694 u114 114),Z3829⟩,⟨Z1003,Z2019,Z2836,Z4099⟩,⟨(R u90 (R u89 Z1303 89) 90),(R (R Z2323 u105 105) u125 125),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u90 (R u89 Z1303 89) 90)⟩⟩,⟨⟨Z560,Z1599,Z2476,Z3652⟩,⟨(R Z760 u8 8),(R u97 Z1890 97),Z2729,Z3866⟩,⟨(R u6 Z1076 6),(R Z2061 u72 72),Z2858,Z4118⟩,⟨(R u27 Z1384 27),Z2343,Z3331,(R u27 Z1384 27)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u29 (R Z1450 u25 25) 29) u61 61),Z2374,Z3405⟩,⟨(R u6 Z641 6),Z1704,Z2639,Z3722⟩,⟨Z898,(R u70 Z1949 70),Z2793,Z4023⟩,⟨(R u71 Z1146 71),(R u43 Z2188 43),Z3052,(R (R Z4148 u50 50) u114 114)⟩⟩,⟨⟨(R u1 Z383 1),Z1523,(R u43 Z2394 43),Z3491⟩,⟨(R u70 Z679 70),Z1778,Z2666,Z3786⟩,⟨Z978,(R u71 Z1991 71),Z2815,Z4044⟩,⟨Z1198,(R Z2270 u107 107),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4164⟩⟩,⟨⟨(R u43 (R u27 Z490 27) 43),(R u29 Z1550 29),Z2435,Z3596⟩,⟨(R u71 Z723 71),Z1848,(R Z2699 u114 114),Z3837⟩,⟨(R u29 Z1019 29),Z2028,Z2840,Z4105⟩,⟨(R (R u90 Z1321 90) u122 122),(R (R Z2328 u105 105) u125 125),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R u90 Z1321 90) u122 122)⟩⟩,⟨⟨Z568,(R Z1613 u64 64),(R Z2485 u128 128),Z3658⟩,⟨Z771,Z1905,(R (R Z2751 u113 113) u125 125),Z3875⟩,⟨(R u70 Z1091 70),(R u57 (R u43 Z2076 43) 57),(R Z2880 u64 64),Z4122⟩,⟨Z1394,Z2351,Z3339,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨Z141,(R u90 Z1415 90),Z2360,Z3373⟩,⟨Z578,Z1634,(R u57 Z2506 57),Z3690⟩,⟨Z781,(R u6 Z1920 6),Z2757,Z3880⟩,⟨(R u70 Z1103 70),(R (R Z2141 u44 44) u58 58),Z2892,Z4137⟩⟩,⟨⟨(R u7 Z295 7),(R u29 Z1483 29),Z2382,Z3420⟩,⟨(R u6 Z650 6),(R u97 Z1724 97),(R Z2645 u123 123),Z3746⟩,⟨(R u27 Z907 27),(R u7 Z1962 7),(R Z2804 u114 114),Z4028⟩,⟨(R u71 Z1155 71),(R (R u43 Z2196 43) u59 59),(R (R (R Z3078 u44 44) u58 58) u64 64),Z4153⟩⟩,⟨⟨Z434,(R u29 (R u27 Z1535 27) 29),(R u43 Z2401 43),Z3522⟩,⟨(R u7 Z694 7),(R Z1821 u44 44),Z2681,Z3816⟩,⟨Z994,(R u71 Z2000 71),Z2821,Z4091⟩,⟨(R Z1210 u72 72),Z2276,(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z1210 u72 72)⟩⟩,⟨⟨Z532,(R (R Z1581 u91 91) u93 93),(R (R Z2460 u44 44) u64 64),Z3619⟩,⟨(R u71 Z732 71),Z1860,Z2710,Z3858⟩,⟨(R (R (R Z1055 u69 69) u81 81) u93 93),Z2045,Z2846,Z4110⟩,⟨(R (R u27 Z1347 27) u59 59),Z2333,Z3318,(R (R u27 Z1347 27) u59 59)⟩⟩⟩,⟨⟨⟨Z187,Z1419,Z2365,Z3380⟩,⟨(R u29 Z590 29),(R Z1638 u128 128),(R Z2615 u59 59),Z3710⟩,⟨(R Z789 u72 72),(R u6 Z1925 6),Z2768,Z3884⟩,⟨(R u7 Z1116 7),(R (R Z2164 u105 105) u122 122),(R Z2907 u128 128),Z4141⟩⟩,⟨⟨(R u71 Z311 71),(R u29 Z1491 29),Z2386,Z3439⟩,⟨(R u70 Z667 70),(R u43 Z1751 43),Z2653,Z3759⟩,⟨(R Z921 u3 3),(R u7 Z1971 7),Z2808,Z4035⟩,⟨Z1172,Z2263,(R (R (R Z3101 u122 122) u123 123) u128 128),Z4157⟩⟩,⟨⟨Z460,(R u27 Z1540 27),Z2412,Z3575⟩,⟨(R u7 Z703 7),Z1833,Z2691,Z3826⟩,⟨Z1000,Z2005,Z2833,Z4096⟩,⟨(R u90 (R u89 Z1298 89) 90),(R Z2300 u61 61),Z3231,(R u90 (R u89 Z1298 89) 90)⟩⟩,⟨⟨(R Z552 u44 44),Z1587,Z2468,Z3641⟩,⟨Z752,(R u97 Z1883 97),(R Z2724 u61 61),Z3862⟩,⟨(R u6 Z1067 6),Z2054,Z2855,Z4115⟩,⟨(R u27 Z1381 27),Z2340,Z3323,(R u27 Z1381 27)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u29 Z1431 29),Z2369,Z3386⟩,⟨Z610,(R u97 (R u65 Z1679 65) 97),Z2626,Z3718⟩,⟨(R (R (R Z870 u2 2) u26 26) u50 50),(R u70 Z1944 70),Z2783,Z4019⟩,⟨(R u71 Z1139 71),(R Z2169 u122 122),(R Z2911 u128 128),Z4145⟩⟩,⟨⟨(R u1 Z370 1),(R u90 Z1519 90),Z2390,Z3469⟩,⟨(R u70 Z674 70),(R (R Z1769 u3 3) u33 33),Z2657,Z3763⟩,⟨Z951,(R u7 Z1977 7),Z2812,(R (R Z4041 u50 50) u114 114)⟩,⟨Z1193,Z2267,Z3158,Z4161⟩⟩,⟨⟨Z474,(R u29 (R u27 Z1546 27) 29),Z2424,Z3589⟩,⟨(R u71 Z717 71),Z1842,(R Z2695 u114 114),Z3830⟩,⟨Z1004,Z2022,Z2837,Z4100⟩,⟨(R u90 Z1307 90),(R (R Z2325 u105 105) u125 125),(R (R Z3237 u59 59) u61 61),(R u90 Z1307 90)⟩⟩,⟨⟨Z564,(R Z1609 u64 64),(R Z2482 u128 128),Z3653⟩,⟨(R Z761 u8 8),Z1892,(R (R Z2747 u113 113) u125 125),Z3868⟩,⟨(R u6 Z1077 6),(R u57 (R u43 Z2067 43) 57),Z2859,Z4119⟩,⟨(R u27 Z1385 27),Z2345,Z3333,(R u27 Z1385 27)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R u29 (R Z1451 u25 25) 29) u61 61),Z2377,Z3410⟩,⟨(R u6 Z642 6),(R (R (R Z1716 u2 2) u33 33) u50 50),(R (R Z2641 u113 113) u123 123),Z3724⟩,⟨(R u27 Z900 27),(R u70 Z1950 70),Z2794,Z4024⟩,⟨(R u71 Z1148 71),(R (R (R u43 Z2191 43) u44 44) u59 59),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R (R Z4149 u50 50) u114 114)⟩⟩,⟨⟨(R Z391 u25 25),(R u90 Z1525 90),(R u43 Z2395 43),Z3500⟩,⟨Z682,(R (R Z1797 u67 67) u107 107),Z2667,Z3787⟩,⟨Z981,(R u71 Z1993 71),Z2817,Z4045⟩,⟨Z1200,(R Z2271 u107 107),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4165⟩⟩,⟨⟨(R u43 (R u27 Z493 27) 43),(R u27 Z1552 27),Z2437,Z3613⟩,⟨(R u71 Z726 71),Z1849,Z2700,Z3839⟩,⟨(R u29 Z1022 29),(R Z2033 u8 8),Z2841,(R (R Z4106 u50 50) u114 114)⟩,⟨(R u27 Z1330 27),Z2329,(R (R (R Z3260 u123 123) u125 125) u128 128),(R u27 Z1330 27)⟩⟩,⟨⟨Z574,Z1616,(R Z2486 u128 128),Z3661⟩,⟨Z772,(R u6 Z1912 6),(R (R Z2752 u113 113) u125 125),Z3876⟩,⟨(R u70 Z1093 70),(R u57 (R u43 Z2080 43) 57),(R Z2881 u64 64),Z4132⟩,⟨Z1395,Z2356,Z3341,Z1395⟩⟩⟩⟩,⟨⟨⟨⟨Z161,(R u90 Z1416 90),Z2361,Z3375⟩,⟨Z579,(R Z1635 u128 128),Z2594,Z3696⟩,⟨Z784,(R u6 Z1921 6),Z2761,Z3881⟩,⟨Z1105,Z2154,Z2897,Z4138⟩⟩,⟨⟨(R u7 Z296 7),(R u29 Z1484 29),(R u43 Z2383 43),Z3432⟩,⟨(R u6 Z653 6),Z1730,(R (R Z2646 u113 113) u123 123),Z3756⟩,⟨(R u27 Z909 27),(R u7 Z1965 7),(R Z2805 u114 114),Z4029⟩,⟨(R u71 Z1156 71),Z2260,Z3098,Z4154⟩⟩,⟨⟨(R (R Z442 u2 2) u26 26),(R u29 Z1536 29),Z2406,Z3524⟩,⟨(R u7 Z695 7),(R Z1824 u44 44),Z2682,Z3817⟩,⟨Z995,(R u71 Z2002 71),Z2823,Z4093⟩,⟨(R Z1212 u72 72),Z2281,(R (R Z3208 u125 125) u128 128),(R Z1212 u72 72)⟩⟩,⟨⟨Z533,(R (R Z1582 u91 91) u93 93),(R (R Z2461 u44 44) u64 64),Z3620⟩,⟨Z739,(R (R Z1874 u5 5) u33 33),Z2713,Z3859⟩,⟨(R (R (R Z1056 u69 69) u81 81) u93 93),Z2048,Z2847,Z4111⟩,⟨(R (R u27 (R Z1348 u25 25) 27) u59 59),Z2335,Z3319,(R (R u27 (R Z1348 u25 25) 27) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1420,Z2366,Z3382⟩,⟨(R u29 Z596 29),(R Z1639 u128 128),(R Z2616 u59 59),Z3712⟩,⟨(R u1 Z795 1),(R u70 Z1935 70),(R Z2776 u50 50),Z3885⟩,⟨(R u7 Z1127 7),(R (R Z2166 u105 105) u122 122),Z2908,Z4142⟩⟩,⟨⟨(R u71 Z312 71),Z1496,(R u43 Z2387 43),Z3441⟩,⟨(R u70 Z668 70),Z1752,Z2654,Z3760⟩,⟨Z931,(R u7 Z1973 7),Z2809,Z4036⟩,⟨Z1174,Z2264,(R (R Z3102 u122 122) u123 123),Z4158⟩⟩,⟨⟨(R u90 Z463 90),(R u27 Z1541 27),Z2416,Z3577⟩,⟨(R u7 Z704 7),Z1837,Z2692,Z3827⟩,⟨Z1001,Z2011,Z2834,Z4097⟩,⟨(R u90 (R u89 Z1300 89) 90),(R Z2301 u61 61),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u90 (R u89 Z1300 89) 90)⟩⟩,⟨⟨(R Z553 u44 44),Z1593,Z2470,Z3642⟩,⟨Z755,Z1886,(R Z2725 u61 61),Z3863⟩,⟨(R u6 Z1071 6),(R Z2059 u72 72),Z2856,(R (R Z4116 u50 50) u114 114)⟩,⟨(R u27 Z1382 27),Z2341,Z3327,(R u27 Z1382 27)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u29 Z1436 29),Z2371,Z3388⟩,⟨(R (R (R Z627 u69 69) u73 73) u93 93),(R (R (R u97 Z1687 97) u105 105) u113 113),Z2627,Z3719⟩,⟨(R u90 Z882 90),(R u70 Z1946 70),Z2787,Z4020⟩,⟨(R u71 Z1142 71),(R u43 Z2183 43),(R u57 Z2926 57),Z4146⟩⟩,⟨⟨(R u1 Z373 1),(R u90 Z1520 90),Z2392,Z3470⟩,⟨(R u70 Z676 70),(R u97 Z1773 97),Z2664,Z3764⟩,⟨Z976,(R u7 Z1978 7),Z2813,Z4042⟩,⟨Z1194,Z2268,Z3178,Z4162⟩⟩,⟨⟨(R u43 Z481 43),(R u29 (R u27 Z1547 27) 29),(R Z2430 u107 107),Z3591⟩,⟨(R u71 Z720 71),Z1846,(R Z2696 u114 114),Z3833⟩,⟨(R u29 Z1013 29),Z2023,Z2838,Z4101⟩,⟨(R u90 Z1309 90),(R Z2326 u125 125),Z3257,(R u90 Z1309 90)⟩⟩,⟨⟨Z565,(R Z1610 u64 64),Z2483,Z3654⟩,⟨(R Z763 u8 8),(R u97 Z1895 97),(R (R Z2748 u113 113) u125 125),Z3873⟩,⟨(R u70 Z1086 70),(R u57 Z2070 57),Z2863,Z4120⟩,⟨Z1392,Z2346,Z3335,Z1392⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R u29 (R Z1453 u25 25) 29) u61 61),Z2379,Z3412⟩,⟨(R u6 Z644 6),(R (R (R Z1718 u2 2) u33 33) u50 50),(R (R Z2642 u113 113) u123 123),Z3733⟩,⟨Z902,(R u70 Z1951 70),(R Z2800 u114 114),(R (R Z4025 u50 50) u114 114)⟩,⟨(R u71 Z1150 71),(R (R (R u43 Z2193 43) u44 44) u59 59),(R (R (R Z3074 u58 58) u59 59) u64 64),(R (R Z4150 u50 50) u114 114)⟩⟩,⟨⟨Z421,(R u90 Z1526 90),Z2396,Z3505⟩,⟨Z686,Z1799,Z2678,Z3789⟩,⟨Z986,(R u71 Z1994 71),Z2818,Z4046⟩,⟨Z1202,(R Z2272 u107 107),(R (R Z3183 u58 58) u61 61),Z4166⟩⟩,⟨⟨(R (R (R (R Z526 u67 67) u73 73) u91 91) u107 107),(R u27 Z1553 27),Z2439,Z3614⟩,⟨(R u71 Z727 71),Z1850,Z2703,Z3840⟩,⟨(R Z1027 u5 5),(R Z2034 u8 8),Z2843,Z4107⟩,⟨(R (R u27 (R Z1344 u25 25) 27) u59 59),Z2330,(R (R Z3261 u125 125) u128 128),(R (R u27 (R Z1344 u25 25) 27) u59 59)⟩⟩,⟨⟨Z575,Z1624,(R Z2487 u128 128),Z3663⟩,⟨Z775,(R u6 Z1914 6),Z2753,Z3877⟩,⟨(R u70 Z1095 70),Z2117,(R Z2884 u64 64),(R (R Z4133 u50 50) u114 114)⟩,⟨(R u90 Z1412 90),Z2357,Z3351,(R u90 Z1412 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u90 Z1417 90),Z2362,Z3376⟩,⟨Z580,(R Z1636 u128 128),Z2606,Z3707⟩,⟨(R Z786 u72 72),(R u6 Z1923 6),Z2762,Z3882⟩,⟨Z1110,Z2156,Z2898,Z4139⟩⟩,⟨⟨(R u7 Z297 7),(R u29 Z1485 29),Z2384,Z3433⟩,⟨(R u70 Z661 70),(R (R Z1745 u66 66) u114 114),Z2647,Z3757⟩,⟨(R u27 Z913 27),(R u7 Z1967 7),Z2806,Z4030⟩,⟨Z1158,Z2261,(R (R (R Z3099 u122 122) u123 123) u128 128),Z4155⟩⟩,⟨⟨(R (R Z447 u2 2) u26 26),(R u29 Z1537 29),Z2410,Z3572⟩,⟨(R u7 Z697 7),(R Z1825 u44 44),Z2683,Z3823⟩,⟨Z998,(R u71 Z2003 71),Z2824,Z4094⟩,⟨(R Z1213 u72 72),(R Z2297 u61 61),(R (R Z3209 u122 122) u125 125),(R Z1213 u72 72)⟩⟩,⟨⟨(R Z550 u44 44),(R (R Z1583 u91 91) u93 93),Z2462,Z3632⟩,⟨Z746,(R (R Z1875 u5 5) u33 33),(R Z2721 u61 61),Z3860⟩,⟨Z1057,Z2049,Z2849,Z4112⟩,⟨Z1375,Z2337,Z3320,Z1375⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1421,Z2367,Z3384⟩,⟨(R u29 Z599 29),(R u97 (R u65 Z1670 65) 97),(R Z2618 u59 59),Z3713⟩,⟨(R u1 Z804 1),(R u70 Z1940 70),Z2781,Z3886⟩,⟨(R u7 Z1129 7),(R (R Z2167 u105 105) u122 122),(R Z2909 u128 128),Z4143⟩⟩,⟨⟨(R u71 Z313 71),Z1497,(R u43 Z2388 43),Z3445⟩,⟨(R u70 Z670 70),(R u43 Z1754 43),Z2655,Z3761⟩,⟨(R (R (R Z945 u67 67) u81 81) u91 91),(R u7 Z1974 7),Z2810,Z4037⟩,⟨Z1178,Z2265,(R (R Z3103 u123 123) u128 128),Z4159⟩⟩,⟨⟨(R u90 Z466 90),Z1544,Z2418,Z3578⟩,⟨(R u7 Z706 7),Z1839,Z2693,Z3828⟩,⟨Z1002,Z2016,Z2835,Z4098⟩,⟨(R u90 (R u89 Z1301 89) 90),Z2304,(R (R (R Z3233 u59 59) u61 61) u64 64),(R u90 (R u89 Z1301 89) 90)⟩⟩,⟨⟨Z557,Z1595,Z2474,Z3651⟩,⟨Z758,(R u97 Z1889 97),(R Z2726 u61 61),Z3864⟩,⟨(R u6 Z1073 6),(R Z2060 u72 72),Z2857,Z4117⟩,⟨(R u27 Z1383 27),Z2342,Z3328,(R u27 Z1383 27)⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u29 (R Z1449 u25 25) 29),Z2372,Z3390⟩,⟨Z633,Z1693,Z2630,Z3721⟩,⟨(R (R (R Z894 u66 66) u81 81) u114 114),(R u70 Z1947 70),Z2788,Z4021⟩,⟨(R u71 Z1144 71),(R u43 Z2185 43),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),(R (R Z4147 u50 50) u114 114)⟩⟩,⟨⟨(R u1 Z379 1),Z1522,(R u43 Z2393 43),Z3472⟩,⟨(R u70 Z677 70),(R u97 Z1775 97),Z2665,Z3784⟩,⟨Z977,(R u71 Z1988 71),Z2814,Z4043⟩,⟨Z1196,Z2269,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4163⟩⟩,⟨⟨(R u43 (R u27 Z484 27) 43),(R u29 Z1549 29),(R Z2433 u107 107),Z3593⟩,⟨(R u71 Z721 71),Z1847,(R Z2697 u114 114),Z3835⟩,⟨Z1017,Z2025,Z2839,Z4102⟩,⟨(R u90 Z1312 90),(R (R Z2327 u105 105) u125 125),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u90 Z1312 90)⟩⟩,⟨⟨Z566,(R Z1612 u64 64),(R Z2484 u128 128),Z3656⟩,⟨Z768,(R Z1902 u69 69),(R Z2750 u125 125),Z3874⟩,⟨(R u70 Z1089 70),(R u57 Z2074 57),Z2866,Z4121⟩,⟨Z1393,Z2348,Z3337,Z1393⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R u29 (R Z1454 u25 25) 29) u61 61),Z2380,Z3415⟩,⟨(R u6 Z647 6),(R u97 Z1720 97),(R Z2643 u113 113),Z3735⟩,⟨(R u27 Z903 27),Z1952,(R Z2801 u114 114),Z4026⟩,⟨(R u71 Z1152 71),(R (R (R u43 Z2194 43) u44 44) u59 59),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R (R Z4151 u50 50) u114 114)⟩⟩,⟨⟨Z425,(R Z1531 u93 93),Z2398,Z3512⟩,⟨(R u7 Z688 7),Z1805,Z2679,Z3792⟩,⟨Z989,(R u71 Z1997 71),Z2819,Z4047⟩,⟨Z1204,(R Z2273 u107 107),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4167⟩⟩,⟨⟨Z527,Z1569,(R (R Z2456 u44 44) u64 64),Z3615⟩,⟨(R u71 Z729 71),Z1851,Z2704,Z3841⟩,⟨Z1034,Z2038,Z2844,Z4108⟩,⟨(R (R u27 (R Z1345 u25 25) 27) u59 59),Z2331,(R (R Z3263 u123 123) u125 125),(R (R u27 (R Z1345 u25 25) 27) u59 59)⟩⟩,⟨⟨Z576,Z1625,(R u57 Z2499 57),Z3670⟩,⟨Z777,(R u6 Z1915 6),Z2755,Z3878⟩,⟨(R u70 Z1099 70),(R (R Z2138 u44 44) u58 58),(R Z2885 u64 64),Z4134⟩,⟨(R u90 Z1413 90),Z2358,Z3353,(R u90 Z1413 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
