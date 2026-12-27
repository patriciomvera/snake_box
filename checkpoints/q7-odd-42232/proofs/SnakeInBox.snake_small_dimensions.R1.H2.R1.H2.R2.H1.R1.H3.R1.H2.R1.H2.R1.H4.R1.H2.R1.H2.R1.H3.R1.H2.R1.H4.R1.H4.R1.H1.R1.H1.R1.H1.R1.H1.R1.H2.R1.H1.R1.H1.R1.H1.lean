import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3408241) (lf 286739) (lf 286739)) (lf 7315267629) (lf 141300197728433) (lf 1071986469458493610)) (node (node (lf 954848893111279762) (lf 100067638165556) (lf 954848893111279762) (lf 954848893111279762)) (lf 3959840787) (lf 5436448843) (lf 206716307046488)) (node (node (lf 10805829787) (lf 1785946) (lf 10805829787) (lf 10805829787)) (lf 106115288719529) (lf 66526426865737) (lf 3547567)) (node (lf 10846928735012546469922) (lf 106115557138589) (lf 140752589553824) (lf 3522875))) (node (node (node (lf 13423149193) (lf 3473785) (lf 13423149193) (lf 13423149193)) (lf 3288719403) (lf 1613893) (lf 130307833036972)) (node (node (lf 84628054252200188107194376) (lf 116560447045686) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 11363464594523139899412) (lf 1062963875027697860) (lf 1711436585126035516)) (node (node (lf 10625756967207516225564) (lf 136354877866086) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 9150449853405433594008) (lf 1794250) (lf 3326223)) (node (lf 1035927981531652258) (lf 35738356211743) (lf 61029942616163) (lf 3342661))) (node (node (node (lf 13825851550) (lf 3473791) (lf 13825851550) (lf 13825851550)) (lf 12819226795) (lf 1695939) (lf 69826438291535)) (node (node (lf 102815008776339) (lf 128655343566906) (lf 102815008776339) (lf 102815008776339)) (lf 1396149973103861810) (lf 53331750412361) (lf 17181958382)) (node (lf 3422904355) (lf 855787295844221082) (lf 53332555767837) (lf 3309861)) (node (lf 8560118009301034123428) (lf 106115691372719) (lf 57731273269289) (lf 3539285))) (node (node (node (lf 29139004497941) (lf 138548666662936) (lf 29139004497941) (lf 29139004497941)) (lf 97318524526761) (lf 58829040083011) (lf 7449976913)) (node (node (lf 6241361941) (lf 123158724870216) (lf 6241361941) (lf 6241361941)) (lf 66524279136297) (lf 6107586579) (lf 1157564759124213952)) (node (lf 1315075283132653602) (lf 68723839311917) (lf 53332690051153) (lf 3309873)) (node (lf 102815948431523) (lf 9371810785588483047582) (lf 61030076801099) (lf 3514795)))) (node (node (node (node (lf 1335443) (lf 3506545) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 9445602264933595480224) (lf 8389501035)) (node (node (lf 1302681) (lf 116560312827956) (lf 1302681) (lf 1302681)) (lf 12148170899) (lf 5436448837) (lf 1693419987324829752)) (node (node (lf 12819095707) (lf 1835104) (lf 12819095707) (lf 12819095707)) (lf 106115288703145) (lf 53332287234073) (lf 3227913)) (node (lf 100616656707747) (lf 139100905971885) (lf 6913024067) (lf 3277119))) (node (node (node (lf 147339658756124) (lf 3219847) (lf 147339658756124) (lf 147339658756124)) (lf 3154468903) (lf 46734412161093) (lf 8523735147)) (node (node (lf 10805780617) (lf 126456051843126) (lf 10805780617) (lf 10805780617)) (lf 99517816152213) (lf 7449747535) (lf 140754468831420)) (node (node (lf 123705863938201) (lf 138554169589866) (lf 123705863938201) (lf 123705863938201)) (lf 34638710399003) (lf 14698496154) (lf 3277077)) (node (lf 31339370061861) (lf 34638576148527) (lf 13208364209916567371814) (lf 3195211))) (node (node (node (lf 5570207763) (lf 98966247473176) (lf 5570207763) (lf 5570207763)) (lf 16040583343) (lf 126457663258818) (lf 131407411994831)) (node (node (lf 837756402579759250) (lf 109964048269376) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819308727) (lf 5436448841) (lf 141304359002361)) (node (lf 11476967587) (lf 35738222026805) (lf 68725718556701) (lf 3375401)) (node (lf 8560118009301034107016) (lf 140200686117023) (lf 66527500509225) (lf 3440987))) (node (node (node (lf 10182836931263069331474) (lf 102265856147496) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 97318457409704) (lf 12175328513094859710530) (lf 1657385143260479568)) (node (node (lf 12684861595) (lf 136352864600136) (lf 12684861595) (lf 12684861595)) (lf 66524816023605) (lf 12544200349672429731908) (lf 3187075)) (node (lf 99517413531813) (lf 95507501207548606221221916) (lf 53332689952801) (lf 3473717)) (node (lf 129204361715875) (lf 35738356260897) (lf 13355938164705535475754) (lf 3359079)))) (node (node (node (node (lf 1122313) (lf 3424627) (lf 1122313) (lf 1122313)) (lf 11879686309) (lf 5570601027) (lf 68726792478765)) (node (node (lf 1499295) (lf 126455917625396) (lf 1499295) (lf 1499295)) (lf 12550824099) (lf 7315628109) (lf 17181909176)) (node (node (lf 53328528793625) (lf 138553498501216) (lf 53328528793625) (lf 53328528793625)) (lf 136901614280873) (lf 1794139) (lf 3260685)) (node (lf 127005875314855) (lf 9298010295745849426076) (lf 13060772241828601151522) (lf 3408193))) (node (node (node (lf 13691617436) (lf 3441021) (lf 13691617436) (lf 13691617436)) (lf 7449468967) (lf 117111747322053) (lf 7449927759)) (node (node (lf 50031738740763) (lf 139650191573046) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163571348) (lf 12322920488879407095882) (lf 2089087)) (node (node (lf 1008894837821505688) (lf 139654889193596) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 11584834534455804051498) (lf 53332555816989) (lf 3244315)) (node (lf 89462576903014139050622984) (lf 69823216705567) (lf 16040927463) (lf 3178833))) (node (node (node (lf 10403094675) (lf 109961363914776) (lf 10403094675) (lf 10403094675)) (lf 35737416622121) (lf 99135754527527676485861384) (lf 140203773452495)) (node (node (lf 2214830107) (lf 1572928) (lf 2214830107) (lf 2214830107)) (lf 35737953558581) (lf 123709085573321) (lf 141304358969537)) (node (lf 12013854883) (lf 33539064504365) (lf 53332690034719) (lf 3162411)) (node (lf 58827831877675) (lf 140200551866543) (lf 136904835670185) (lf 3277151))) (node (node (node (lf 99516339626131) (lf 119858042454056) (lf 99516339626131) (lf 99516339626131)) (lf 3691421747) (lf 129207314784459) (lf 1657384043480219696)) (node (node (lf 846764701413228692) (lf 123159530176596) (lf 846764701413228692) (lf 846764701413228692)) (lf 35737953443865) (lf 12544200349672429617172) (lf 3260675)) (node (lf 1368103) (lf 106115557187741) (lf 12986944728738600517664) (lf 3408183)) (node (lf 1053937981860438178) (lf 11806208975238779568176) (lf 131407546245323) (lf 3539303)))) (node (node (node (node (lf 145140367032329) (lf 3375481) (lf 145140367032329) (lf 145140367032329)) (lf 15906218149) (lf 13624713411) (lf 139104127639757)) (node (node (lf 48930482233365) (lf 139650057355316) (lf 48930482233365) (lf 48930482233365)) (lf 33538661720085) (lf 15906480331) (lf 2072701)) (node (node (lf 53330676293661) (lf 2031736) (lf 53330676293661) (lf 53330676293661)) (lf 136902151184537) (lf 52232909905947) (lf 3211535)) (node (lf 127005875364007) (lf 35738356244527) (lf 15772442819) (lf 3547567))) (node (node (node (lf 148439304618014) (lf 3359103) (lf 148439304618014) (lf 148439304618014)) (lf 11879702695) (lf 15503794371) (lf 69826438324327)) (node (node (lf 120407194837147) (lf 119859250413626) (lf 120407194837147) (lf 120407194837147)) (lf 1499191) (lf 1695947) (lf 210015244501054)) (node (lf 2885984291) (lf 11584834533905444192282) (lf 68725718605901) (lf 3277089)) (node (lf 89464347826477860678565896) (lf 106115691405495) (lf 7047274569) (lf 3391829))) (node (node (node (lf 29138736029715) (lf 1245208) (lf 29138736029715) (lf 29138736029715)) (lf 3288703017) (lf 15638077641) (lf 1076488969238724782)) (node (node (lf 2214830101) (lf 138551351017536) (lf 2214830101) (lf 2214830101)) (lf 35737953558569) (lf 6107603027) (lf 141304224555201)) (node (lf 8338730055520019054755) (lf 68723570860061) (lf 69825364451359) (lf 3309867)) (node (lf 10994736874783114616866) (lf 7084410014100092207262) (lf 136355079848104) (lf 3408225))) (node (node (node (lf 117108525703317) (lf 128654135607336) (lf 117108525703317) (lf 117108525703317)) (lf 3959873587) (lf 129207314768067) (lf 203416228479026)) (node (node (lf 6375612447) (lf 136353669906516) (lf 6375612447) (lf 6375612447)) (lf 106115288719541) (lf 14295793812) (lf 3416479)) (node (lf 56628540153895) (lf 139100906021045) (lf 17181712592) (lf 3359035)) (node (lf 4094009387) (lf 106115691389089) (lf 131407411962027) (lf 3342701))))) (node (node (node (node (node (lf 548883) (lf 3441009) (lf 548883) (lf 548883)) (lf 4094009381) (lf 7121298999747529801888) (lf 1062978719843958954)) (node (node (lf 12282175635) (lf 102266661453876) (lf 12282175635) (lf 12282175635)) (lf 12282405043) (lf 5167996997) (lf 206716307046456)) (node (node (lf 1319071) (lf 126458467762266) (lf 1319071) (lf 1319071)) (lf 136902151184567) (lf 48933972287513) (lf 3383707)) (node (lf 10847144907794660253730) (lf 139101174472885) (lf 140752589553824) (lf 3277117))) (node (node (node (lf 368669) (lf 3506553) (lf 368669) (lf 368669)) (lf 3288719399) (lf 42336097181763) (lf 138554371571884)) (node (node (lf 10805780629) (lf 119858981978166) (lf 10805780629) (lf 10805780629)) (lf 11363464596172608667668) (lf 1695823) (lf 1711436585126035516)) (node (node (lf 106113677910169) (lf 138553901154406) (lf 106113677910169) (lf 106113677910169)) (lf 9150449853405433495704) (lf 1794202) (lf 3178773)) (node (lf 1384489) (lf 69823350956087) (lf 61029942616103) (lf 3424585))) (node (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (lf 16040452267) (lf 15503843523) (lf 69826438291503)) (node (node (lf 120407194820755) (lf 136351925076026) (lf 120407194820755) (lf 120407194820755)) (lf 1396146674501828646) (lf 5436465225) (lf 140754603065534)) (node (lf 6644129827) (lf 846779546229620890) (lf 68725987057741) (lf 3211559)) (node (lf 8560081976655523119240) (lf 106115691372703) (lf 8121032777) (lf 3277145))) (node (node (node (lf 46731190542357) (lf 139648178307096) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783085) (lf 58829979623499) (lf 7449976881)) (node (node (lf 6241624093) (lf 1638472) (lf 6241624093) (lf 6241624093)) (lf 66524279136281) (lf 1744981) (lf 1157564758855778496)) (node (lf 95119098552483) (lf 68723839311901) (lf 53332690051105) (lf 3375413)) (node (lf 129204227498147) (lf 9371806279240076607646) (lf 61030076801067) (lf 3539297)))) (node (node (node (node (lf 1597587) (lf 3539313) (lf 1597587) (lf 1597587)) (lf 11611234469) (lf 9445602264933327044768) (lf 7315742797)) (node (node (lf 1499289) (lf 119858847760436) (lf 1499289) (lf 1499289)) (lf 12550856883) (lf 6241787981) (lf 141303956185273)) (node (node (lf 1564831) (lf 126458870415456) (lf 1564831) (lf 1564831)) (lf 106115288703129) (lf 66526963769369) (lf 3178765)) (node (lf 127004935774371) (lf 139100905971869) (lf 6913024035) (lf 3309887))) (node (node (node (lf 1417373) (lf 3375485) (lf 1417373) (lf 1417373)) (lf 4228243499) (lf 1459208065542299714) (lf 7449960527)) (node (node (lf 828750302635262088) (lf 128655075131446) (lf 828750302635262088) (lf 828750302635262088)) (lf 103916265447573) (lf 6375989323) (lf 17181941948)) (node (node (lf 123708011454621) (lf 139653681234026) (lf 123708011454621) (lf 123708011454621)) (lf 33539064487963) (lf 53332555817045) (lf 3490073)) (node (lf 57727649128485) (lf 34638576148511) (lf 1612345848116297766) (lf 3342667))) (node (node (node (lf 3422773267) (lf 100065759117336) (lf 3422773267) (lf 3422773267)) (lf 8781505959783715651750) (lf 1646665) (lf 131407411994799)) (node (node (lf 981871590655615122) (lf 116561118134336) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416639143) (lf 6510223437) (lf 141304359002337)) (node (lf 12013838499) (lf 35738222026797) (lf 105180088500219139439820828) (lf 3424553)) (node (lf 1400875) (lf 105015911309487) (lf 136904835915977) (lf 3539291))) (node (node (node (lf 10182981046451145187346) (lf 105564391079976) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 105564995961004) (lf 129206509478091) (lf 1657385143260479536)) (node (node (lf 10805813397) (lf 138551887888456) (lf 10805813397) (lf 10805813397)) (lf 31339638497305) (lf 12544200349672429731860) (lf 3195139)) (node (lf 94569275629730) (lf 95509714830349899919622172) (lf 53332555800657) (lf 3506485)) (node (lf 129205167055019) (lf 35738356162593) (lf 13355938164705535279146) (lf 3408231)))) (node (node (node (node (lf 40134926082057) (lf 3506547) (lf 40134926082057) (lf 40134926082057)) (lf 12685025453) (lf 6644342851) (lf 8389501005)) (node (node (lf 100066162573458) (lf 128654940913716) (lf 100066162573458) (lf 100066162573458)) (lf 12550824083) (lf 100344827939109294114947140) (lf 16712007864)) (node (node (lf 53330676293663) (lf 139653010145376) (lf 53330676293663) (lf 53330676293663)) (lf 136901614280857) (lf 52233044189259) (lf 3293453)) (node (lf 100617059360931) (lf 9298023808193998979228) (lf 15772475619) (lf 3440961))) (node (node (node (lf 385055) (lf 3473789) (lf 385055) (lf 385055)) (lf 7449600047) (lf 112163609419970) (lf 7449927727)) (node (node (lf 50031738707987) (lf 105565599039546) (lf 50031738707987) (lf 50031738707987)) (lf 828761849185206420) (lf 14027448523) (lf 69826438225983)) (node (lf 1008911880453079192) (lf 11584834534455804051482) (lf 51133398294605) (lf 3277083)) (node (lf 89464347826477860678582308) (lf 69823216672815) (lf 1071984270166999206) (lf 3211601))) (node (node (node (lf 1269907) (lf 116558433779736) (lf 1269907) (lf 1269907)) (lf 3288719401) (lf 14027399365) (lf 140203773452463)) (node (node (lf 1946378261) (lf 126456722931776) (lf 1946378261) (lf 1946378261)) (lf 31339772813353) (lf 123709085556937) (lf 141304358772929)) (node (lf 15235080355) (lf 33539064504349) (lf 69825498701903) (lf 3195179)) (node (lf 58827831894059) (lf 140200551866527) (lf 136355080093896) (lf 3318163))) (node (node (node (lf 117108525670547) (lf 123156577386536) (lf 117108525670547) (lf 117108525670547)) (lf 3959857203) (lf 120410416439491) (lf 811091)) (node (node (lf 1302559) (lf 1736788) (lf 1302559) (lf 1302559)) (lf 66524816023593) (lf 1745092) (lf 3293443)) (node (lf 30239321546787) (lf 139101174472891) (lf 12986944728738600452128) (lf 3424567)) (node (lf 1417261) (lf 11806208975238779568160) (lf 130307900334283) (lf 3391851)))) (node (node (node (node (lf 110512261243017) (lf 3408249) (lf 110512261243017) (lf 110512261243017)) (lf 15906349229) (lf 15235326147) (lf 139104127639725)) (node (node (lf 10330573028833030774804) (lf 102266795671606) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 11363464596172608782372) (lf 14027432133) (lf 208915598770268)) (node (node (lf 53330676293657) (lf 2064508) (lf 53330676293657) (lf 53330676293657)) (lf 136901614182553) (lf 12765570287955625001034) (lf 3244303)) (node (lf 819750800968704162) (lf 35738356244511) (lf 15772442787) (lf 3178821))) (node (node (node (lf 1433759) (lf 3383707) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 1695945) (lf 61030076833839)) (node (node (lf 102814874558611) (lf 123157785346106) (lf 102814874558611) (lf 102814874558611)) (lf 34638441930791) (lf 16040714443) (lf 1720444884026638398)) (node (lf 6644080675) (lf 105015911276715) (lf 68725718605853) (lf 3457315)) (node (lf 128104447402149) (lf 106115691405487) (lf 7047274537) (lf 3424597))) (node (node (node (lf 46730922074131) (lf 126454038577176) (lf 46730922074131) (lf 46730922074131)) (lf 4362477613) (lf 1044949476249731208) (lf 1144045712696787118)) (node (node (lf 4093911069) (lf 139650862661696) (lf 4093911069) (lf 4093911069)) (lf 35737953558553) (lf 5704933443) (lf 141303956119745)) (node (lf 1351717) (lf 35738221977645) (lf 12913153249393756454942) (lf 3457327)) (node (lf 96218878664867) (lf 9371810785588751548590) (lf 1925227) (lf 3440993))) (node (node (node (lf 117110136316053) (lf 136350717116456) (lf 117110136316053) (lf 117110136316053)) (lf 3691405347) (lf 981897982156300482) (lf 1859763)) (node (node (lf 4228112411) (lf 138552693194836) (lf 4228112411) (lf 4228112411)) (lf 101717107974313) (lf 53332287332425) (lf 3449251)) (node (lf 56628003266595) (lf 139100906021037) (lf 15101198496) (lf 3391803)) (node (lf 7315234859) (lf 141300197744825) (lf 129207851638955) (lf 3285391))))) (node (node (node (node (node (lf 548899) (lf 3457393) (lf 548899) (lf 548899)) (lf 7315234853) (lf 9445602264933595545776) (lf 1071985919098699946)) (node (node (lf 1253523) (lf 105565196386356) (lf 1253523) (lf 1253523)) (lf 12550840499) (lf 6241755211) (lf 206716306915384)) (node (node (lf 12819112095) (lf 136354072559706) (lf 12819112095) (lf 12819112095)) (lf 136901614297257) (lf 66526426865689) (lf 3178761)) (node (lf 10847144912193109418018) (lf 139101174472877) (lf 1859683) (lf 3162431))) (node (node (node (lf 630813) (lf 3539321) (lf 630813) (lf 630813)) (lf 4228259887) (lf 46734143692867) (lf 1957999)) (node (node (lf 10268876937) (lf 123157516910646) (lf 10268876937) (lf 10268876937)) (lf 101716973740181) (lf 5436465227) (lf 141304224653501)) (node (node (lf 123708011454623) (lf 139653412798566) (lf 123708011454623) (lf 123708011454623)) (lf 9150449853405299277976) (lf 14698496154) (lf 3195157)) (node (lf 26940786663461) (lf 69823350956079) (lf 61029808365607) (lf 3457353))) (node (node (node (lf 1812111379) (lf 3539327) (lf 1812111379) (lf 1812111379)) (lf 12819226791) (lf 1892547) (lf 110621361574202983892762670)) (node (node (lf 120409073901723) (lf 138550948364346) (lf 120409073901723) (lf 120409073901723)) (lf 1396149973103861798) (lf 6510223439) (lf 17181958334)) (node (lf 87650737709102135901454371) (lf 855786745484361882) (lf 68725987057693) (lf 3227943)) (node (lf 8560118005452542083208) (lf 140200686117047) (lf 8121032745) (lf 3359067))) (node (node (node (lf 46732801155093) (lf 98967321215016) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783081) (lf 58829979639883) (lf 7449944145)) (node (node (lf 10805813403) (lf 126457259802696) (lf 10805813403) (lf 10805813403)) (lf 35737953542185) (lf 48933972369429) (lf 1157563659344150720)) (node (lf 99517145063587) (lf 68723570810925) (lf 53332690018385) (lf 3391797)) (node (lf 129205167038635) (lf 1581121) (lf 61030076604459) (lf 3195235)))) (node (node (node (node (lf 1597603) (lf 3359091) (lf 1597603) (lf 1597603)) (lf 12684992683) (lf 9445602263833815416992) (lf 7315742765)) (node (node (lf 1302675) (lf 123157382692916) (lf 1302675) (lf 1302675)) (lf 12282388643) (lf 7315529805) (lf 17181909224)) (node (node (lf 1318945) (lf 128657893703776) (lf 1318945) (lf 1318945)) (lf 136902151184565) (lf 66526426767385) (lf 3195149)) (node (lf 100617059377319) (lf 7084401006900703232156) (lf 7181459523) (lf 3350935))) (node (node (node (lf 1679517) (lf 3391869) (lf 1679517) (lf 1679517)) (lf 7449468971) (lf 117111478853827) (lf 7449960495)) (node (node (lf 1269787) (lf 136351656640566) (lf 1269787) (lf 1269787)) (lf 103915996881045) (lf 7449731147) (lf 140754468831420)) (node (node (lf 123708011454617) (lf 138555109113976) (lf 123708011454617) (lf 123708011454617)) (lf 32439015923739) (lf 53332555817037) (lf 3162395)) (node (lf 31338833158153) (lf 69823216705591) (lf 1612349146718330918) (lf 3457357))) (node (node (node (lf 5570256915) (lf 102264782405656) (lf 5570256915) (lf 5570256915)) (lf 1450033) (lf 12101532535098593321028) (lf 140203773485263)) (node (node (lf 981886983818403986) (lf 119859653066816) (lf 981886983818403986) (lf 981886983818403986)) (lf 855785096552530086) (lf 6510223433) (lf 141304359002305)) (node (lf 15235063971) (lf 35738222026781) (lf 53332690034767) (lf 3457321)) (node (lf 58827026571307) (lf 105015911309471) (lf 136904835915945) (lf 3277149))) (node (node (node (lf 99516071190675) (lf 109962437656616) (lf 99516071190675) (lf 99516071190675)) (lf 105564995944616) (lf 120410282221763) (lf 1657385143260282928)) (node (node (lf 12684894365) (lf 139651399532616) (lf 12684894365) (lf 12684894365)) (lf 66524279119913) (lf 12544182333624451366932) (lf 3219847)) (node (lf 98967590576290) (lf 106115557187765) (lf 53332555735073) (lf 3522869)) (node (lf 129205167022243) (lf 35738222010401) (lf 13355929156955920744490) (lf 3424615)))) (node (node (node (node (lf 145138219417609) (lf 3539315) (lf 145138219417609) (lf 145138219417609)) (lf 15906250925) (lf 6644392003) (lf 8389500973)) (node (node (lf 1253401) (lf 136351522422836) (lf 1253401) (lf 1253401)) (lf 1482805) (lf 14027432139) (lf 140754200363192)) (node (node (lf 35736342732825) (lf 1884262) (lf 35736342732825) (lf 35736342732825)) (lf 106115288604825) (lf 52233044189211) (lf 3326221)) (node (lf 127005338427555) (lf 1564735) (lf 15504007363) (lf 3473729))) (node (node (node (lf 647199) (lf 3506557) (lf 647199) (lf 647199)) (lf 91277957943850287122169894) (lf 116561924366530) (lf 8523735119)) (node (node (lf 10404224882845128286226) (lf 109963645616186) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846776247694688404) (lf 1712335) (lf 210015244632158)) (node (lf 1335331) (lf 11584834534455803985946) (lf 68725718605909) (lf 3178785)) (node (lf 89464347790445215167578120) (lf 69823216672799) (lf 1908841) (lf 3342673))) (node (node (node (lf 12013756563) (lf 119856968712216) (lf 12013756563) (lf 12013756563)) (lf 4362477615) (lf 15638012101) (lf 1144045712696983758)) (node (node (lf 4093878299) (lf 128655746220096) (lf 4093878299) (lf 4093878299)) (lf 31339772813337) (lf 114912791199944) (lf 141304224751841)) (node (lf 12013887651) (lf 68723570860085) (lf 69825498701855) (lf 3244331)) (node (lf 58827831861283) (lf 140200551833775) (lf 136355080093864) (lf 3342687))) (node (node (node (lf 117110136283283) (lf 1376296) (lf 117110136283283) (lf 117110136283283)) (lf 3557187619) (lf 129206509461699) (lf 811059)) (node (node (lf 2214846491) (lf 126458065109076) (lf 2214846491) (lf 2214846491)) (lf 66524816023577) (lf 1745044) (lf 3326211)) (node (lf 56627600613411) (lf 103916399665325) (lf 12986944728738332016672) (lf 3473719)) (node (lf 3288703019) (lf 11806208975238511067168) (lf 130307900334251) (lf 3441003)))) (node (node (node (node (lf 11275534473) (lf 3424633) (lf 11275534473) (lf 11275534473)) (lf 8707709976289488486564) (lf 1663171) (lf 138554371817676)) (node (node (lf 10330573028832560971784) (lf 105565330604086) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 11363464596172608782356) (lf 15906513101) (lf 208915598770236)) (node (node (lf 10625612834976808796184) (lf 2080894) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 7084382990303170461848) (lf 12765570287955625000986) (lf 3260687)) (node (lf 1035927981128999074) (lf 69823350956091) (lf 1053968771877191842) (lf 3195205))) (node (node (node (lf 1695903) (lf 3408255) (lf 1695903) (lf 1695903)) (lf 16040468655) (lf 15503843529) (lf 69826438324303)) (node (node (lf 120407060603027) (lf 1523770) (lf 120407060603027) (lf 120407060603027)) (lf 11437260579666835947558) (lf 1958095) (lf 1720444884026638398)) (node (lf 2886000675) (lf 102816351084699) (lf 53332555767885) (lf 3178789)) (node (lf 128105521225897) (lf 106115691405471) (lf 66527500755017) (lf 3473749))) (node (node (node (lf 29139004465171) (lf 128653061865496) (lf 29139004465171) (lf 29139004465171)) (lf 4362477609) (lf 1663051) (lf 1144045712428351662)) (node (node (lf 6241394717) (lf 116561655005256) (lf 6241394717) (lf 6241394717)) (lf 66524816023607) (lf 5704933395) (lf 1157564759124410592)) (node (lf 29139809902627) (lf 35738221977629) (lf 1843297) (lf 3178801)) (node (lf 102816082665643) (lf 9371810785588751548574) (lf 59930565173323) (lf 3473761))) (node (node (node (lf 117110136348821) (lf 138549740404776) (lf 117110136348821) (lf 117110136348821)) (lf 3691405331) (lf 1053955576194228418) (lf 1851570)) (node (node (lf 6375596059) (lf 139652204838996) (lf 6375596059) (lf 6375596059)) (lf 101717107974297) (lf 66526963769429) (lf 3482023)) (node (lf 56628540137507) (lf 139100906021021) (lf 17181712544) (lf 3440955)) (node (lf 3288703013) (lf 141300197744817) (lf 1071986469458690250) (lf 3342703))))) (node (node (node (node (node (lf 141841429446674) (lf 3482023) (lf 141841429446674) (lf 141841429446674)) (lf 7315365933) (lf 9445602264933595545760) (lf 1941613)) (node (node (lf 12282224793) (lf 109963242962996) (lf 12282224793) (lf 12282224793)) (lf 12148170915) (lf 7315497035) (lf 1693419987324829752)) (node (node (lf 1302683) (lf 139652607492186) (lf 1302683) (lf 1302683)) (lf 136901614297241) (lf 66526963769417) (lf 3211529)) (node (lf 96218610196643) (lf 139101174472861) (lf 7181492323) (lf 3211583))) (node (node (node (lf 630829) (lf 3187075) (lf 630829) (lf 630829)) (lf 7449485359) (lf 46734412128323) (lf 7449960551)) (node (node (lf 12416393365) (lf 1490998) (lf 12416393365) (lf 12416393365)) (lf 103915996995733) (lf 6376005711) (lf 17181941996)) (node (node (lf 106113677893785) (lf 136355146301546) (lf 106113677893785) (lf 106113677893785)) (lf 1531963) (lf 14698496154) (lf 3227925)) (node (lf 31339370061863) (lf 69823350956063) (lf 1612349146718330978) (lf 3162443))) (node (node (node (lf 3422724115) (lf 92369177608216) (lf 3422724115) (lf 3422724115)) (lf 16040452263) (lf 1892559) (lf 140203773485287)) (node (node (lf 120409073868947) (lf 139650460008506) (lf 120409073868947) (lf 120409073868947)) (lf 1396149973036711974) (lf 53331750395977) (lf 17114710206)) (node (lf 11208532131) (lf 1548349) (lf 68725718556749) (lf 3309863)) (node (lf 8560118009301034123400) (lf 140200686117039) (lf 7047028777) (lf 3391835))) (node (node (node (lf 46732801187861) (lf 100066832859176) (lf 46732801187861) (lf 46732801187861)) (lf 106114751766697) (lf 58829979607107) (lf 7315726417)) (node (node (lf 10537361557) (lf 128656283091016) (lf 10537361557) (lf 10537361557)) (lf 35737953542169) (lf 51132995624981) (lf 3162371)) (node (lf 99517413499043) (lf 68723570810909) (lf 53332690018337) (lf 3424565)) (node (lf 102816082649251) (lf 35738356260921) (lf 13355938164705535475786) (lf 3309923)))) (node (node (node (node (lf 13020446866) (lf 3391859) (lf 13020446866) (lf 13020446866)) (lf 15906218155) (lf 5033730115) (lf 68726792478797)) (node (node (lf 1499283) (lf 1474612) (lf 1499283) (lf 1499283)) (lf 12282388627) (lf 7315497029) (lf 140754200363192)) (node (node (lf 35736342749209) (lf 136354475212896) (lf 35736342749209) (lf 35736342749209)) (lf 101716973658265) (lf 12691900403601361141784) (lf 3244301)) (node (lf 127005338443943) (lf 9298023808194401632412) (lf 7181459491) (lf 3375425))) (node (node (node (lf 1679533) (lf 3416479) (lf 1679533) (lf 1679533)) (lf 4228243495) (lf 117111747289283) (lf 8523735143)) (node (node (lf 50031738724379) (lf 138550679928886) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163571364) (lf 7449862223) (lf 16980476092)) (node (node (lf 864779649745649816) (lf 139654620758136) (lf 864779649745649816) (lf 864779649745649816)) (lf 94902964506261946789871642) (lf 68725987057755) (lf 3195163)) (node (lf 57728185999397) (lf 69823216705583) (lf 15638257891) (lf 3490127))) (node (node (node (lf 1220755) (lf 105563317338136) (lf 1220755) (lf 1220755)) (lf 3288719405) (lf 12101532535098593320968) (lf 140203773485231)) (node (node (lf 1286173) (lf 123158187999296) (lf 1286173) (lf 1286173)) (lf 1515577) (lf 12396644407632502292552) (lf 141304358969569)) (node (lf 11476983971) (lf 68723839311931) (lf 69825498701915) (lf 3522857)) (node (lf 32438613270563) (lf 140200551866551) (lf 128108608430249) (lf 3211615))) (node (node (node (lf 117108257235091) (lf 116559507521576) (lf 117108257235091) (lf 117108257235091)) (lf 1466419) (lf 129206375243971) (lf 1657385142991847472)) (node (node (lf 12684861589) (lf 119860995244116) (lf 12684861589) (lf 12684861589)) (lf 66524279119897) (lf 12544200348022960848916) (lf 3227907)) (node (lf 98967590600869) (lf 106115557187757) (lf 12986944728738600517712) (lf 3359031)) (node (lf 837765199746654370) (lf 35738221944865) (lf 131407546245347) (lf 3457383)))) (node (node (node (node (lf 145140366901257) (lf 3252619) (lf 145140366901257) (lf 145140366901257)) (lf 12684992677) (lf 1614019) (lf 13429788191944845393964)) (node (node (lf 18143619751945) (lf 138550545711156) (lf 18143619751945) (lf 18143619751945)) (lf 33538661834773) (lf 13758980293) (lf 140754200363192)) (node (node (lf 53328528777241) (lf 1917034) (lf 53328528777241) (lf 53328528777241)) (lf 136902151184553) (lf 51133398278171) (lf 3162383)) (node (lf 127005875298467) (lf 35738356244535) (lf 15504007331) (lf 3522881))) (node (node (node (lf 647215) (lf 3539325) (lf 647215) (lf 647215)) (lf 11879702699) (lf 1646787) (lf 8523735087)) (node (node (lf 10404368998033204142098) (lf 116560715481146) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163456660) (lf 16040730831) (lf 210015244632126)) (node (lf 2617548835) (lf 11584825526706189451290) (lf 51133398294557) (lf 3211553)) (node (lf 89464347826477860678582280) (lf 96111964126363120197550110) (lf 8121032807) (lf 3375445))) (node (node (node (lf 1220629) (lf 123155503644696) (lf 1220629) (lf 1220629)) (lf 35737416605737) (lf 13490495625) (lf 1144045712696983726)) (node (node (lf 6241361947) (lf 136352327729216) (lf 6241361947) (lf 6241361947)) (lf 66524279136309) (lf 123159329751244) (lf 141304224751809)) (node (lf 15235113123) (lf 68723570860077) (lf 69825364451407) (lf 3260715)) (node (lf 10994520702001000833058) (lf 140200551833759) (lf 128108541313192) (lf 3375457))) (node (node (node (lf 99516339658901) (lf 126455112319016) (lf 99516339658901) (lf 99516339658901)) (lf 3557187603) (lf 129207314800843) (lf 679987)) (node (node (lf 4228128799) (lf 128657088397396) (lf 4228128799) (lf 4228128799)) (lf 66524279021593) (lf 14295793812) (lf 3350935)) (node (lf 56628003282983) (lf 103916399665309) (lf 12986944727638820388896) (lf 3522871)) (node (lf 3020251173) (lf 11806208974138999439392) (lf 131407411962059) (lf 3457387)))) (node (node (node (node (lf 13423018121) (lf 3449251) (lf 13423018121) (lf 13423018121)) (lf 1433647) (lf 1859779) (lf 138554371817644)) (node (node (lf 10330573028833030774792) (lf 109963377180726) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 11363446580124630417428) (lf 15906480325) (lf 208915598639164)) (node (node (lf 10625756950164884652056) (lf 128658296356966) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 9150449853405433594024) (lf 12765561280206010400794) (lf 3293455)) (node (lf 1035927981531660455) (lf 35738356211759) (lf 1892455) (lf 3227973))) (node (node (node (lf 1695919) (lf 3441023) (lf 1695919) (lf 1695919)) (lf 11745452199) (lf 1892553) (lf 69826438324271)) (node (node (lf 120409073885339) (lf 126456320278586) (lf 120409073885339) (lf 120409073885339)) (lf 11437260579666835947558) (lf 1712209) (lf 141304358887615)) (node (lf 6644097059) (lf 855787295844221098) (lf 68725987057749) (lf 3227941)) (node (lf 6789194545579406164104) (lf 140200686117051) (lf 66527500754985) (lf 3490133))) (node (node (node (lf 46732801122323) (lf 136349643374616) (lf 46732801122323) (lf 46732801122323)) (lf 11215908654132681343016) (lf 50032947060803) (lf 7449976937)) (node (node (lf 4093878293) (lf 119860189937736) (lf 4093878293) (lf 4093878293)) (lf 31339772715033) (lf 6107586627) (lf 1157564759124410560)) (node (lf 29140078370853) (lf 68723839311925) (lf 53332690051161) (lf 3211569)) (node (lf 129204361732267) (lf 9371810785588751483038) (lf 59930565173291) (lf 3490145))) (node (node (node (lf 810733705035423890) (lf 139649252048936) (lf 810733705035423890) (lf 810733705035423890)) (lf 3959840803) (lf 1679437) (lf 2039929)) (node (node (lf 6375858207) (lf 123159932829786) (lf 6375858207) (lf 6375858207)) (lf 136901614297269) (lf 53332287332377) (lf 3514795)) (node (lf 56628540203047) (lf 106115557138605) (lf 140752589553824) (lf 3506491)) (node (lf 4094042157) (lf 141300197728441) (lf 1071986469458690218) (lf 3375473))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2452499c0e70061 0x221249ac9190b6e 0x220249bc2d705ba 0x24e649b889d05d2) (w 0x227249dc5b711e9 0x16dc340493d85d2 0x250603d84f6927f 0x1a0a4a1c1650565)) (q (w 0x1bec41849458b6e 0xe24a4c69b128f 0x20a438c494b8e32 0x253600380390dd6) (w 0x1a724a7c17d02fe 0xeb435b495186be 0xa141b6834092a7 0x255e23b852092ab))) (q (q (w 0x256630d86190061 0x20644adc83b0edd 0x1b9c413870a92bb 0x180a4afc0070052) (w 0x1a4b0c59908f2 0x189c2d449638dce 0x1bb6376870c92cb 0x25a638c89678052)) (q (w 0x25ae327864d0081 0x5624b6c4710061 0x1264018496f848a 0x25c62ff86050436) (w 0x25ce1488293001d 0xdf44bac37b0061 0x25e61be895892ef 0x19f24bdc7030f6d)))) (q (q (q (w 0x5e415f497d8b26 0x26061de834092ff 0x1b1a4c1c0c70a45 0x201c3f7498587a6) (w 0x16a44c3c7750fdf 0x20bc40d4989857e 0xf4c1e880409317 0x263e0628040931b)) (q (w 0x1d224c8c4990d4d 0x1d260d987e91076 0x18124c9c2490081 0x12f4020499583da) (w 0x12f44c949978ca6 0x1bec3b982c09327 0x9c44cdc83f1333 0xdfe1bf8030933b))) (q (q (w 0xa6a4cfc83b0fd1 0x1d5a4d0c27306aa 0x262c3b247578ff6 0x268e40f883e9317) (w 0x1de24d2c3030d21 0x269e19887798e06 0x1a7a3a2c8170e89 0x207c40149a98a5e)) (q (w 0x267c40c49ab903a 0x20e24d7c5a7135b 0x26ce40c89b19076 0x18bc34489b58d6e) (w 0x26e61888692936f 0x1daa4ddc82f0f71 0xa7c4dec7bf0fc2 0x270636b8690937f))))) (q (q (q (q (w 0x1a123dfc6ff0f7d 0xe1401849c39366 0x1be440d8684938b 0x1db24e4c7b9138f) (w 0x271c3b2476d8e02 0x1c0c41c86b6938f 0x27362a786b89397 0x255237cc6f90fd5)) (q (w 0x1b6c34649cf877e 0x274e417882c93a3 0x275e34f89d59036 0x27662e683170d1d) (w 0x20324edc42f09e5 0x277633c87631076 0x1a7a37ec6fd0e99 0x1fbc2d4474d869e))) (q (q (w 0xde41a049df9042 0x1c0c41c86b893c3 0xa2c1b983408e07 0x1cbe414872e93c7) (w 0x279601c80b70e32 0x279e35c84af0d6d 0x1e4a4f4c5d11371 0x1cb24f5c81d103e)) (q (w 0x168c341472d904e 0x27be37d881c93db 0x1dbe3b7883b0f1d 0x1ada4f8c43109e5) (w 0x18bc4da49a39346 0x1f8439549f3928a 0x1d9641787648e57 0x1ad24fac30d0d21)))) (q (q (q (w 0x154c2ba84a98952 0x27e63b2879093ef 0x20e24fdc2ff0d21 0x1bec3ed497b92f6) (w 0x27fe122804093fb 0x1ad4500c9b10fad 0x281632886c09407 0x281e14583cf0681)) (q (w 0x1eea504c1910b65 0x251c3b34a0b928e 0x1d2e40f874a928f 0x1d3a506c6410d69) (w 0xe0c355474f8e02 0x284617f8692941f 0x1df2509c4170891 0x1bee3b383330df6))) (q (q (w 0x1ee63dc882f0fb1 0x15d250ac67b0bfd 0xd541994a17899a 0xe437b87209433) (w 0xaba390c7d50def 0x100a3eac28506da 0x129c2544a1b84ca 0x1c743fd87888953)) (q (w 0x6e23c4c039076e 0x25ec35a4a1d84ba 0x287e1d186b892f7 0x1a6c510c9b11055) (w 0x289618986909447 0x1ada513c1710b65 0x26ec40d4a298746 0x1e9640387a49457)))))) (q (q (q (q (q (w 0x28b641f89ef0d01 0xac2517c2dd0d09 0xf143624a318706 0xbac00980a09467) (w 0x28d61c386aa8143 0x28de47185c710e9 0x264a51cc0910081 0x28ee36086c50792)) (q (w 0x23a251ec12b0af9 0xc041664a3f887e 0x27161c389c49483 0x10d2521c191038d) (w 0x1e9a522c419092e 0xe7435d47a7904e 0x119c231895e8d77 0x2926032829c948f))) (q (q (w 0x13aa525c35f0d3d 0x293e41a8a4d8f7e 0x258a526ca4d1045 0x19427546e98dd2) (w 0x25264a4881c92c7 0xa2528c2ef0d09 0xd2414d470b8e16 0xa72529c2e904e6)) (q (w 0xe841fa4a5580c2 0x18e45144a578226 0x296e13882c094b3 0x297610181fd07ed) (w 0xfda4b4c9690071 0x20a43754a5f8236 0x298600387430dd7 0x268e15f89a30ee5)))) (q (q (q (w 0xd1c1574a638746 0x299e4ae82c094cb 0x29a626d84dd12bd 0xb02535c6070d5d) (w 0x18e42d44a6d872e 0x29c6266867094df 0xaba539c4cd0cd1 0xb0253ac2ff0506)) (q (w 0x18e42d34a7784f2 0x1c06380879694f3 0x1a3a3cbc9c70545 0x18943604a7b8622) (w 0x29fe1ca86b894fb 0x19aa540c6290d69 0x46c2b84a8384ba 0x2a1e12e81b6950b))) (q (q (w 0x15c440ec9fd1039 0x27f617a811b0d0a 0x2a26004800b0b39 0x1bfe53886ff1011) (w 0x202628282f50d09 0x14140328a4d0d0d 0x27264e484ea949b 0x207c3f64a8b80ca)) (q (w 0x1dca546c83f0fdb 0x2a3e41f8773903e 0x1be44074a91857e 0x1be60bc86790b52) (w 0x2a4e27d84cd0add 0xa7a54ac1790b51 0x13fc5424a9780ca 0x2a6627e893e950b))))) (q (q (q (q (w 0x1a0240ec81d0d01 0x17e41a24a9b89fa 0x2a76544867c8bf3 0xc7e18f807b0645) (w 0x1f7a4fec50b13f9 0xa2c19f46ff8dfe 0x2a86056851c953f 0x15ba551c2710535)) (q (w 0x170c40e84cd0a0e 0x161c2d3481d8a0e 0x10fc2ea4aa58c4e 0x2aa64e987d8954f) (w 0x1a0a555c5710d3e 0x288435a4aad9292 0x1a7a558c69b155f 0xa141a04ab39442))) (q (q (w 0x2ade41d87fe956b 0x267c41548399072 0x2aee31786b49573 0x1a8a55ec3550d3d) (w 0x182434d4abf93aa 0x1f7e3f087de9583 0x1ae2561c6cd1465 0x26bc3404ac59336)) (q (w 0x1c6e38d8038935f 0x19f2563c39d0d6d 0x28ac2744ac98512 0x201c4024acb8d02) (w 0x2b364d98682900b 0x1ae23cac8050f29 0x26cc35a4acd959a 0x19f2568c681159f)))) (q (q (q (w 0xc042064ad392e6 0x1dde3cc877695ab 0x1e8a56bc9991061 0x1b4434847a3903e) (w 0x2b6e145867c95b3 0x19c23ddc81f0f75 0x1b243604add84ba 0x2b86139829a95bf)) (q (w 0x1c5a571c41908f9 0xf5c3624717904e 0x26343624ae58082 0x2ba61e3804095cf) (w 0x2bae13982711135 0x102576c3d50081 0x2622577c6c50792 0x42c02049898b0e))) (q (q (w 0x203e407867895e3 0xafa579c82f09b2 0xb6413c8af5872e 0x23041a788d495ef) (w 0xabc077808095f3 0x18243344afb8566 0x2bf626686270b72 0x2bfe016802f0719)) (q (w 0x15c2580c24303e1 0x1f6c2a2869f01b6 0xec1ed4b039062 0x264401843db87ba) (w 0x148410d83dd81d2 0x1882582c6ab0a46 0x2272583c02d0056 0x254c35b8b09873a))))))) (q (q (q (q (q (q (w 0x9e41d683329617 0x2c3e0c882cc961b 0x2c4601c87170eb9 0x187630e802f0c3d) (w 0xd1419f80e912e1 0x25c64e988008c3f 0x1fa2589c66b0d3a 0x39409847e9956e)) (q (w 0x51c0b64ab78202 0x2c5e30488f6962b 0x2b4258cc1ed067d 0x18e435a4ad18a9e) (w 0x2c762e886949637 0x2c7e0be858b0b51 0x20b6417882d0d39 0xcfa590c52f0d35))) (q (q (w 0x1e72591c151029e 0x15c14e479d9052 0x2c9e0f5833e964b 0x2ca61128223057d) (w 0xcfa3cfc8170f3d 0x1bb43af4a15942a 0x1a376c25f0052 0x14bc47746eb8dd6)) (q (w 0x2cb6304869c9657 0x1c4a060c0c1001d 0xd02389c0290fa6 0xa72597c9730182) (w 0xd9c14e4b3181c2 0x155435c406180c2 0xafa59ac3b51667 0xa259bc2330462)))) (q (q (q (w 0x1a6c1b383650a86 0xd9c34f4b398d3a 0x7c259ec5451677 0x1c5c01c4b3f841e) (w 0x2d060f2833e8e2f 0x206a5a1c0590135 0x183c014482d905a 0x20a43868b390c22)) (q (w 0x2cf431e80390e32 0x1c6607284068e1b 0x1d9a3f9c82f0fe5 0x6c0554767903e) (w 0x2d164f786849673 0x1fda5a3c82d0d09 0xb9c1f947f7900e 0xa2c5874b498236))) (q (q (w 0x1b9c413873c9697 0x16242c5800702c2 0x2b8e24b8ae28dcf 0x278251ec6d91479) (w 0xc6c58e49e1850a 0x29361778a4c969b 0x267254ec0551539 0x166c4ca499d85aa)) (q (w 0x1bbe3778006932b 0x1a378c6f1000d 0x1bd400346f38de6 0x1bd63888028800f) (w 0xa2387c70f0051 0x1c7401c40298e2a 0xe638f80388e23 0x8d20a2c73b0289))))) (q (q (q (q (w 0x1eb424942358eb6 0x12c63d784b08927 0x164238ac7e70b21 0x203433c45918fca) (w 0x1c7e40886788e3b 0x19e239dc8130cf1 0x201c0a24679902a 0x8d64038234828b)) (q (w 0x12c2249c8070925 0x1e643c044b18fc2 0x1e0641d87c48eb7 0x1dea38ec83b0e39) (w 0x20bc3e3477b905e 0x1eb6417880e8f33 0x1d4238fc81f0e3d 0x209c3c24751904e))) (q (q (w 0x1c9641487248f0b 0x1ea23a9c8290ea5 0x20a42c847a99052 0x1c2640b87088b23) (w 0x1cfa393c8170e4d 0x205c377473f902e 0x1bc63fd86f08ddf 0x1c4237ac7fb0de9)) (q (w 0x1f4c37947118ff6 0xe63e980388de7 0xa2003c78d000d 0xee44f140298f1a) (w 0x1ebe2db89b68f1b 0x1f1645d852f1171 0x5e415f876f07e1 0x1f1e13c839705b2)))) (q (q (q (w 0xfda3e9c28f001d 0x18123f0c11b05e2 0xfc23f2c5fd041e 0x1a4a3f3c39705b2) (w 0x1f1434d47fb8b96 0xac410b816a8f8b 0xc1c42c48078566 0x1714341480d914e)) (q (w 0x17f43f28622901f 0x204e55e888e9023 0x205620c842f1021 0xd54446852f1115) (w 0x1f163e288130d3a 0x242440bc52f1201 0x142c42c481f9026 0x182448b48279212))) (q (q (w 0xbc416c884a9053 0x219c16d8846905f 0xa1c0b5482f905e 0xaba41dc2b1056e) (w 0x26de143867d029a 0x23a24f1c5c51231 0x2d3e487885f0a12 0x2d46470850b10a1)) (q (w 0x2d44283850d10ad 0x19f25a7cb4f16a3 0xa1c33e4b538b32 0xeb435c4b558b36) (w 0x22cc50f889a96af 0x2d6e2ca800e96b3 0x189c2f34b5d8b2e 0x2d5c54088aa96bf)))))) (q (q (q (q (q (w 0x1ae45ab8b0896c3 0xe741d6889c9613 0x2c265848b5896c7 0x2142537c58714dd) (w 0x24ba5acc85b15fa 0x2d9645688c316ae 0x2d9e121824702b1 0x2da6439850710d9)) (q (w 0x2dae17182e1108d 0x2dac43382f71095 0x1f41c082b096d7 0x132c262896896db) (w 0x45c088c11116df 0x243c42f85710ade 0x2dce0f6861e96e3 0x2dd61cb834f07e1))) (q (q (w 0xafa0efc1df0c01 0x2d5c4534b7784f2 0x219416b886696f3 0xb84176888096f7) (w 0xe744684b7b96f6 0x21ac176888496fb 0xbcc174886496ff 0x14f44b44b7f96fe)) (q (w 0x11a25c0c57113ee 0x1eec3e44b838f52 0x34406c851d09d6 0x12a43888739023a) (w 0x1364295856f0ae2 0x2e1639a811c8f93 0x2e1e08e86f50e71 0x2e265ab87ad1079)))) (q (q (q (w 0x1aac1c3c38712b1 0xc643484b8b8d4e 0x10ac00387a0971b 0x2e4612e87c6971f) (w 0x257a5c9c5cb0d19 0xc1c3484b958166 0xc0c183884e972f 0x1bc43944b998d22)) (q (w 0xec41d789689737 0x2e7e5408916973b 0xe744688ba19716 0x94c3374ba38d72) (w 0x2e9e1d682c0974b 0x2dc03587270e61 0x34402280f51753 0xa741998b4907e6))) (q (q (w 0x1a5e18c86969757 0x2eb612e82e507e1 0x2dda5d7c3ad12fd 0x1dcc5bb4bb1951e) (w 0xb4c0bc8bb09767 0x21125d8cb57075a 0x280c5494bb58e02 0x1f7c2b74bb78c5e)) (q (w 0x2eee26688e69773 0x138426f80b11299 0x2efe0bc8a6e977b 0xd245e0c25d0fc1) (w 0x6dc09b81849787 0x57c14d4bc58372 0x9741f84bc786a2 0x2f2e5d6887a9793))))) (q (q (q (q (w 0xfc25e6c2ed0d09 0x131c2b741ab8356 0x2f3e385852d098f 0x25325e8cacf0d05) (w 0x5125e9c17702ea 0x1c6c37781d502ba 0x137c5e985a90c76 0x9cc2c387ad09c2)) (q (w 0x137c3d641458fde 0x27a5eac58d17a7 0x26c45404bd78236 0x2f6617686831032) (w 0x2f6e5ec85c911c5 0x16fc5eec43f1229 0x24025eccbdb17b2 0x2f665ec8bdb8a9e))) (q (q (w 0x23441818ba7114d 0x1334314866f04ba 0x2f7e34882cf04e6 0x20341818bc311a1) (w 0x172c48a8bb1114e 0x20143808bdf11c6 0x20fc42088450ee6 0x24645d1868d0d22)) (q (w 0x1a3448c4bb197b2 0x2ec65ec8bb10b6a 0x2f0e26686290cd1 0x247448d8bdb1761) (w 0x6945bb4bb190ea 0x2d241f88ae1101a 0x1dcc380839d0692 0x211416788d10ece)))) (q (q (q (w 0x2e8c3488b8b107e 0x240448c89170a9e 0x6ac34141a59236 0x1d9c4f787010536) (w 0xd2435c883f108a 0x153c5c588d1073a 0xbb448d8901122e 0x9cc5d88875034a)) (q (w 0xbcc56641a5923a 0x138437741ab873a 0x24240d2888e959b 0x2e8e27f8962834b) (w 0x2ec626685090add 0x1a44468831910b1 0x136c26e86e897b3 0x1944df8ba297bf))) (q (q (w 0xa725f0c2eb137f 0x1e043b6851d0652 0x1945d187b70f82 0x14ac26c827305d6) (w 0x5740af8a688653 0x2f96209842a97c7 0x2f1a5f3c62f12a5 0x2fa61768bc784e6)) (q (w 0x2fae2a0853d12cd 0x21125f6c24d0cdd 0x18a44a94bef8eb6 0x2c1658286a697e3) (w 0x2ea25f7cbef0665 0x1c9c38d4ba9808a 0x344128806b17e7 0xfc45a483f3008a)))))))) (q (q (q (q (q (q (q (w 0x27925fac29d0666 0xd245d549e5845a 0x20fc3b38273073a 0x2114380883d0ef6) (w 0x694582891a9757 0x2fde02b84f4834b 0x20fc3b38bf9853a 0x2ff6176891897f7)) (q (w 0x9cc1ce834917e9 0x2ffe08e857297eb 0x1d943bd870117e9 0x11425fac81b104a) (w 0x11405b44518026 0x1cbc3a981d9066e 0x300e00981b69803 0x301614e80d30665))) (q (q (w 0xa72603c73f02c1 0x9cc1a98c0980ce 0xd2408983f29817 0x166c0f185fe981b) (w 0x2d244fc829c981f 0x163438f49f980ca 0x1945ec4c1189b6 0x2e644534bd9853a)) (q (w 0x30565c688589827 0x305e18c83031095 0x256460cc629122d 0x234a51ac6a7146a) (w 0xd244684c1b8c5e 0x307e1758c14983b 0x15ba610c4fd0d09 0x1c5c5f58c238952)))) (q (q (q (w 0x2462612c7350e6e 0x27941984c278d0a 0x20946134c298666 0x1dec6144c2b8eda) (w 0x217c342881b1853 0x30be04588ac985b 0x30a43b84c3190be 0x302c14e805f0582)) (q (w 0x256c1604c2984e6 0x9cc6148c338ec6 0x136c21384e89853 0x137402f89c8986b) (w 0x30e6045884e986f 0x2fac61a8c370ddd 0x1c5c38d894b0e16 0x15542a983af1877))) (q (q (w 0x26c44dd86b50d6e 0x206c3b28c0b1032 0xce261ec4fd0d0a 0x1ccc38d80b7045a) (w 0x1eb261fc6f10dde 0x136c2748c418826 0x13b261fcc37187e 0x1c5420983310532)) (q (w 0x1eb431f8643045a 0x2fac5f187131296 0x57c0ae82730a7a 0x9cc61f877b1376) (w 0x302c3bd89bb02ba 0x155435b881b0eca 0x20644d886b90aa6 0x30ea14cc4fd0d0a))))) (q (q (q (q (w 0x13f4342881b1376 0x13b420987149877 0x8b44b44c3f8f5a 0x311605685229887) (w 0x5a623c437001d 0x2dc2e487310e12 0x8c40d883390366 0x15da0d8c227045a)) (q (w 0x2fac624c11d0996 0x1c5c4a587350e16 0x1ae42aa85530362 0x208437e877b0d6e) (w 0x208c3ef88191362 0x19402f8bc71816 0x1a1440d8765053e 0x2e020d8c27309fa))) (q (q (w 0x2e0627e8c25023a 0x102612c43f11c5 0xa343e94c4b888e 0x236c1cb88b08fa7) (w 0x27e61a489f8989b 0xec41d786b31701 0x26c40ae8299187a 0x302c41187df1032)) (q (w 0x1a1440d8765178e 0xa645294c3d89fa 0x31461e08040989f 0x1baa629c7710581) (w 0x2e8c62ac4db09ba 0x18a44864c5797d6 0x316e31c890c98b3 0x16c3858c350dd5)))) (q (q (q (w 0x31544e44c3580c6 0x1c5c4a58beb186a 0x18bc4484c3589fa 0x317e5b7856e98bb) (w 0x217a611c5531845 0x30846184c618116 0x9cc1aa829d00ca 0x20c44f78767075a)) (q (w 0x30c2631c53f157a 0xeb463182ed05d6 0x31960ec833698c7 0x1cb43a8858d016e) (w 0x1c2c38786ef0e3a 0x12440ae805f09ce 0x2fa45708c0b053a 0x1d943bd8abd0d3a))) (q (q (w 0xd5440d881913a6 0x215a633c2ed04e6 0x319c34285050116 0x318c452890f05da) (w 0xebc1d683b10a22 0x319e045884698c7 0x2af441889ef14a2 0x21ec433853f09fa)) (q (w 0x318e1d68c6310e6 0xe74139835517b1 0x14fc55e88310ece 0x21d41ce88d1183e) (w 0x2f660d28c631212 0x307e26e805f09d5 0xa84275815d18a9 0x1cbc60f80b700ce)))))) (q (q (q (q (q (w 0x1eec13983551296 0x14fc55e88310ece 0xa7402f80b698c7 0x30ba634c2731816) (w 0x252c3978c6905a6 0x318c27e84ff10be 0x20c43b3851106aa 0x155443a853f157a)) (q (w 0x19c1504c2f8aa6 0x13ac09c8c5498c7 0x1ccc05b80670542 0x144460f87111296) (w 0xccc41887670f76 0x9cc3bc8331045a 0x154c2aa86b706aa 0x2af441589b10d72))) (q (q (w 0x178c0ec4c6b8a7e 0x1394399871f0eae 0x2f1c14e8c6902ba 0x8b43b3827315c2) (w 0x31be045889c98db 0x31b416982e51825 0x31b6418851106aa 0x21b421f862f10ed)) (q (w 0x31ac27d84ff18da 0x1ae41168555185e 0x26c419983310d6e 0x14fc55e882b0ef2) (w 0xcca617c27306aa 0x20ac3b3877918d2 0x1d8a635c2731062 0x269e5e381fb134e)))) (q (q (q (w 0x1a742a385490e16 0x1c5c3998c6b157a 0x31ae13983550e22 0x151c634872d0e15) (w 0x302c5e38abd0666 0x20f43b389d30ef6 0xd5463589e7107e 0x17c1504c6d84e6)) (q (w 0x764011815f016e 0xccc19881430bc6 0x20ac3b3871f0ef2 0x2422638c2731062) (w 0x24740d28bd9185e 0x12a408e857497b3 0x1c4439a8553185f 0x20fc3ed87330e5a))) (q (q (w 0x271e4e38be898e7 0x1f6c39b8c2f1295 0x22c4534c2f907e 0x2da63bc3ad18eb) (w 0xa7437a80450e66 0x30ba63cc273178e 0x2f1c4b3894b0aa6 0x31ee342881b0eca)) (q (w 0x2b845e3815d12bd 0xebc1d88c7a98fb 0x31dc42c4c7b873a 0x76438686b498ef) (w 0xcdc4a587590aa6 0x31e40ae89670e26 0x9cc1aa8ae1178e 0x150c59e83af0762))))) (q (q (q (q (w 0x31fe41f877d157a 0x2462615c5111856 0x30ae63b8c2b0a16 0x177435a84b11085) (w 0x1a0c2df87150e1a 0xc024871f1296 0x15ac48c850b00d6 0x1bd43948c270abe)) (q (w 0xa740ae89670e26 0x1d9c4f78ae1178e 0x2cf434e85431856 0xec41398355157a) (w 0x178c19b44b1875e 0x1ac02480450e3e 0x1c444a587291802 0x177604588528ad7))) (q (q (w 0x10fc42d45e39142 0x142c453808b16a2 0x309c48c86830b7e 0x12c441889ef075a) (w 0x2d464188c7e8963 0x259c0fd8c45066d 0x9cc1aa85531296 0x6ca613c3af0762)) (q (w 0x1c742c885a10b4a 0x2dc02680010006 0x57c0fd8201066e 0xec413989670e1a) (w 0xd5434e8b3d075e 0x1ad42c8cabd0a86 0xec46398c27185e 0x20fc3be839d075e)))) (q (q (q (w 0x150c1aa869d167a 0x1bf43b18831157a 0x16862888b510ed2 0x7ec19b8b43016d) (w 0x1c444a5873312ce 0xec413985530ac6 0x1ccc2c84563875e 0xebc1d887111296)) (q (w 0x164635a85110c6a 0x1a7459e85110ac6 0x168455e854306aa 0x1d8c3b586fd0e56) (w 0x20c441f8b510ed2 0x7622d0c5110efa 0x2e1c2ba45a58bbe 0x154c61184a90a86))) (q (q (w 0x1c3627a88f28bbf 0x309e3b3829d00ae 0x179a615c35504e6 0x3004230860f0b1a) (w 0x1c6c4a586ef12ce 0x9cc1aa85530d66 0x1682230c3af0762 0x1bf42c845a19856)) (q (w 0x2af43b487630abe 0x1df4418883f16a2 0x2dbc2b945918a22 0xd5461385908c1f) (w 0xa822c8c5a104e6 0x2ff42c845a182be 0x1aa5a8c1a517b2 0x1c442b587290002))))))) (q (q (q (q (q (q (w 0x259c2ef894a8ad7 0x2e661ce8b988bbf 0x2e645b18b8d1095 0x16445a883ad05d6) (w 0x252a2c8cbd9034a 0x2e6635a8b518c6a 0x150c102856312ce 0x2af459e869d15c2)) (q (w 0x1d943bd89b10e56 0x206c40c882313a6 0xd54633850b0d0a 0xeb443383af0762) (w 0x131e2a184c6984f 0x269a2c8c59110e9 0x31e419949a784e6 0x20fc41e87670ef6))) (q (q (w 0x259c4a586370d6e 0x2af434e8543134e 0x154c2aa827306aa 0x1adc02c89e49857) (w 0x26c414e83330662 0x20c441587670ef2 0x155413983551856 0x251c0304c2f8aa6)) (q (w 0x2b5c6154c73967a 0x9cc562851104e6 0x1d9c3bc8c04958b 0x301659e88311056) (w 0x1d44019860903b1 0xcc4385815d18f2 0x1d9c3bd8ae10666 0x30ac35c883f107a)))) (q (q (q (w 0x2af434e8543134e 0x31fe288827306aa 0x1cc43938c2f00d5 0x1ae40228555016e) (w 0x1de44d8829d0666 0x3206418882b0ece 0x1444139835518fe 0x320e2858a5098ff)) (q (w 0x301613983551809 0x2fec35c4c2b9856 0x321613983551856 0x9cc1aa8c051902) (w 0x2462640c8f30a22 0x320416782ed0d22 0x1adc1028c429903 0x1dec4d88ae10662))) (q (q (w 0x9cc40d88190eca 0x1da43d2844c9887 0x108422a829d10da 0x1a3427980570b6a) (w 0x310c342887b09ea 0x1a742a1855f0ac2 0x30141398355157a 0x2792210c5530aaa)) (q (w 0xccc19886b7008a 0x1d9c3bc89b1053a 0x154c21088311056 0x301413983550aaa) (w 0x279601981d88843 0x150c643cc070e1d 0x2af419881f70272 0x1d9c4e9877b15c2))))) (q (q (q (q (w 0x108435c883f107a 0x10861398355180a 0x2dec644c2ef18cd 0x3236348887a9917) (w 0x21bc21082cf1916 0x14440d285911902 0x1bd43e6442197b2 0x1d9c3be454b8a96)) (q (w 0x35c0708333053a 0x1a7424889a70a96 0x16461398355157a 0x31e2210c4211211) (w 0x108448e47cd81f6 0x12b420a894c8843 0x269e38b8734929b 0x288435c4bd9823a))) (q (q (w 0x3206297854f157a 0x142c647cc7510b1 0x137c28d4c918d0a 0x252c4b386eb0902) (w 0x12062a78c230ade 0x20c44f78c911231 0xeb4480852f157a 0x228c4d288cc9927)) (q (w 0x325e1ce83ad192b 0x15c438b80d91709 0x2643074b859846 0x304c63980590902) (w 0x20d43c089b10fbe 0x14bc2a78abd1056 0x2f1c14e815d192e 0xec4139835515c2)))) (q (q (q (w 0x324c1ce83af075a 0x2af42978c948903 0x324c240876d106e 0x2402240c3ad073a) (w 0x10840d284811902 0xccc28a86b88903 0x206c40c877b1362 0x120624089088c1f)) (q (w 0x21cc342850b18cd 0x146c09d894c9927 0x253626c805f0e3e 0x27bc64989a510f5) (w 0xe74418886710d6 0x14bc6408abd075a 0x694240887310e2 0x14fc59544818842))) (q (q (w 0x304c5fe84809657 0x120417582e505a6 0x219c6448c8c9827 0x21cc4388c81075a) (w 0x69424082cf1826 0x117c28d41a58842 0x6960d2891c8843 0x117e1a7811b07e5)) (q (w 0xcc419a8281016d 0xd5c24689688903 0x1a7c34d856f1846 0x304e35c83af0762) (w 0x223a644c0c3001d 0x142c34241a5834a 0x32561ce845e991b 0x113a64bc279174d)))))) (q (q (q (q (q (w 0xebc4a54c998952 0x18dc5d24c9b8762 0x1a740fd8330974b 0x2dbc2bb4c9d86ae) (w 0x1c5c39a8c9f823a 0xebc2a985551943 0x13f46304ca3873a 0x271a651cca3194b)) (q (w 0x329463089c785da 0x3a651c7db1946 0x262c6054ca7883a 0x3184654c2ed0d0a) (w 0x27bc5e68c609957 0x32b46558ca2995b 0x30f40d84ca3994a 0xd2461641b185da))) (q (q (w 0x217c1768c370362 0x155428882730116 0x328c35b8cab0aa6 0x2e02616c8f3194a) (w 0x2e065e688230fbe 0xebc1d889c71952 0x17fa61ec6b9073a 0x30f46304ca38396)) (q (w 0x319c61685dd194a 0xa7c0ae8c348bbb 0x271c40d89bb0eca 0x13fc175827314a2) (w 0xebc48c8c2d80ca 0xa7a61ac5550aa6 0x294440d87650532 0x19427f82eb04e6)))) (q (q (q (w 0x329628889190533 0x32924fcc27313f1 0xd4c52a4c35986a 0x30d44794a5584e6) (w 0x1f7c6114c3590ea 0x13fc5288c2d1046 0x32b60ae829e9957 0x1f6c3dd876718ae)) (q (w 0x13fc032809516e2 0x8c05b4b7185d6 0x31543bc81cf066e 0x2f1c5f0876309ba) (w 0x1cbc5b8835102be 0x9cc65586351936 0x1ae41d783b10d6a 0x295462f4b7185d6))) (q (q (w 0x206c41187650fbe 0x23e42858a51138e 0xebc1d882eb16e2 0xd445b74be18d72) (w 0x1f7c605829d0ade 0x19440d88230eca 0x21bc17784fd14a2 0xec41d78be110f6)) (q (w 0x9cc2ee8c350d72 0x1cd462445dd8a22 0xebc1ce871718f6 0x1f7c4f785530aaa) (w 0x30d61768bcd1046 0x206c3b28c4f0361 0x6c617684fd179a 0x30d627e8ca9186a))))) (q (q (q (q (w 0x26662bb89990fb5 0x4744cc84fb147d 0x248438b8b6f0e6a 0xd4c1a8862f0c6e) (w 0xb4c4a98c290692 0x9cc61a88ad075a 0x23cc2a985550a22 0x30b41d782989333)) (q (w 0x329214cc5530aaa 0x144414c88ad075a 0x30d61d68a66947f 0x23e4450850b14a2) (w 0x9cc4cc82eb147e 0x2dec61a86849333 0x21ec437886709fa 0x30f24ccc2731332))) (q (q (w 0x219c45084fd17c2 0x17744cc8b5716ca 0x6c22eec511064e 0x26664e38beb1936) (w 0x31842af85530a22 0x157c2a98998947f 0x2fac31b894a9333 0xb4c4a98c2906a2)) (q (w 0x15544cc88ad075a 0x26662888a3f0aa6 0x252c51fc75303b1 0xce4314817317c3) (w 0xeb44a98b77166e 0x256c056808b1142 0x206c40c85230ef6 0x214c17689c7179a)))) (q (q (q (w 0x1554139899911f2 0x19b20b9c55f0aa6 0x20143bc872b0ac6 0x1da43b1876b04b2) (w 0x326c5f58351178e 0x157c2b085530d66 0x158e29e854105d6 0x2fac1a886fb178d)) (q (w 0x158c35b86371296 0x14441398523015a 0x158e17585530aaa 0x19a437dc49112cd) (w 0x23ca3b5c6b31936 0x219a0b9c1730ac6 0x252a2b1c3ad0116 0xccc0fc822d17d6))) (q (q (w 0x22c5bd49998672 0x26643be89ef0d0a 0x154c2aa85630d6e 0x266435b45638abe) (w 0xa741a88beb1936 0x19440d87650ef6 0x158c42382ef14a2 0x21ec4378523015a)) (q (w 0x15542a9855f02e6 0x271c5c0417384e6 0xe741d783b109fa 0x158e2a089190d72) (w 0x47608e8b6f0ae9 0x178a3bec3531661 0x30fa2b1cb570ac6 0x1c4c506863d17c6))))))))) (q (q (q (q (q (q (q (q (w 0x1d9414f815d185a 0x29444e3881b1376 0xebc1d886b504e6 0x19427f82eb0d72) (w 0x150429e89191333 0xcda2b1c56311e6 0x31a440d81f70ef6 0xd44139868515c2)) (q (w 0x2d5c63388669663 0x29444c58b309703 0x1cbc5f58b8105de 0x21bc27e86351296) (w 0xec41d7856310f6 0x17740b986b90d6a 0x1ce464f41738a22 0x1f7c3888beb0ac7))) (q (q (w 0x208c1d7839d1936 0x271c5e68ca90362 0x23bc48284fd0532 0x153c2aa855310e2) (w 0xa6627e8c3c8363 0x146c209848308d1 0x1eec38f879909d2 0x13643e487db0fb2)) (q (w 0x2d5c14c8c308bbb 0x2e141a9829c8533 0x1ce41ce8273023a 0xec435a86350e22) (w 0x178a3e4c6b9075e 0x266214cc29916ae 0x2dc448285410a7a 0x15ba194c6b90652)))) (q (q (q (w 0x326c4b38b6f0a5a 0x1d943ef863514aa 0x29444e3881b1046 0xca447c88ef0a16) (w 0xec435a829905d6 0x2a2a14cc6b9075e 0x326c3d485dd05de 0x14ac27e8a810c6a)) (q (w 0x21c443d886f09b2 0xec41d7839d0532 0x5cc0d886b90d6a 0x122c4b3417384e6) (w 0x24220d8cc9b0ed6 0x2714535417382e6 0x1bac24b858d0bce 0x15c02e81d909f2))) (q (q (w 0x2b8414e833702ba 0x11741398c9f06a6 0x30e444e405d8ea6 0x1c4439c805d0533) (w 0xeb41d786b31936 0x328202ec5530aaa 0xccc19c8353045a 0x9cc5fa805d0d6e)) (q (w 0x271c2a9855509c6 0x208c3ef87f30ef6 0xbb45e6881b0eca 0xd4c1a8856280bb) (w 0x2cdc58687110692 0x1dec4ad87df12a6 0x206c40c882310ce 0x322c42386850116))))) (q (q (q (q (w 0x154c2aa827300ba 0x1762918521015a 0x2064457895b174d 0x21841768bcd0116) (w 0x9cc02e832990fa 0x2f3461a88a280bb 0x21c442a808b05da 0x153c139805d0ac7)) (q (w 0x1636139877c80bb 0xa7a2eec5c50ed5 0x764000815d00d6 0x252c39287530c52) (w 0x177435b8339045a 0x154c2aa84e304e6 0x271c29180ad0ac2 0x163441088050ef6))) (q (q (w 0xbb45e6881b0eca 0xf44ac847c853f 0x1bc1a380c90d5e 0x2c3420c849700f2) (w 0x219c27984f50ef6 0x211c342808b1036 0x2b429083271916 0x9cc2b1829f0a46)) (q (w 0x9cc194805d0a9e 0x2564357405d82e6 0xf41a3847d053f 0x32420c8497053a) (w 0x148402b80e700a2 0xca627984f50a46 0x10fc4518baf1205 0xca442a88df0116)))) (q (q (q (w 0x206c40c876512b6 0xbb44078273064e 0x254c4f682be8673 0x21dc4ad8825075a) (w 0x10fc3b1876d10ce 0x211c5b483290116 0xc9c19c88711916 0xce6283854f04e6)) (q (w 0x5e4341895d16ed 0x22bc49183ad0b7e 0x23ac176808b087e 0x141c19c887d10c2) (w 0x1fa02ec17300ba 0x1aba19cc08f01ce 0xc9c1944563938a 0x153c48082ef04e6))) (q (q (w 0xbbc342881b0eca 0x2f400745dd8a16 0x1742ee81728bcf 0xce427a405d9236) (w 0xeb461888ad012a 0xce62a789050a46 0x30c41698c330651 0x1e422eec54f120a)) (q (w 0xd245a483330ef6 0x39c27c476b84e6 0x271435789590866 0x24842388479087e) (w 0x235c314862f124e 0xce435b85dd0ed6 0x24142908523015a 0x153c02e887b125a)))))) (q (q (q (q (q (w 0x1760b98273064e 0x1c442c687390239 0xe741d783b10f92 0x47635a86350d72) (w 0x1a0c40d87650651 0xbb413983270b8a 0x39c028807e8673 0x259c29689008bbb)) (q (w 0xec45b78c9b0ade 0x1ad435c8635075e 0x295441187df138e 0x142c528881b0eca) (w 0x64c166476b85da 0x1f26045885a8efb 0x18bc5ab843f1152 0x22c44f495d8d6a))) (q (q (w 0x25742838b4f1333 0x1d943ef8be9023a 0x1714341881b1046 0xce43b58b5705da) (w 0x15c208ec05d02e6 0x2f620b9c5750916 0x2ffa19cc5711846 0x2d5c647476b96de)) (q (w 0x47608e887492bb 0x246a4e3c5dd0a4d 0x1114007411d823a 0xa3e147828d13db) (w 0x249c545c5930cfa 0x1ad431789211502 0x17408e832716ca 0x476057851c80bb)))) (q (q (q (w 0x2c36324864b0081 0x19f2598c013013d 0x2dc61468b658b36 0x2e06264860b0cd1) (w 0x2d7202ec05d1211 0xb945d54baf80de 0x2f3615c8c8e9757 0x27bc5f1c2ed101d)) (q (w 0x17643a805d107e 0xe745a4c3491691 0x476298811c97eb 0x24625ffc75103b1) (w 0xf04625405d80ba 0x20c44f78c909853 0x12c4480852f157a 0x30b62718b570d72))) (q (q (w 0x301427184b118fd 0x12c648084e30962 0x30b602e8c2d0a9e 0x14fc61089d51579) (w 0x30c461688f29863 0x150c6214c2d80ba 0x206c4e98abd0d3a 0x2eca619cc0506aa)) (q (w 0x219c43b88310b46 0x211c045843f157a 0x320c3418b690abe 0x279c2aa8c330d0a) (w 0x144461386b70d72 0x219c4f78c928b47 0x153c55e8b571062 0x30b42d188710a5e))))) (q (q (q (q (w 0x14bc25845a380ba 0x168c41e89d3157a 0x17461888f300ba 0xbb443a405d90ea) (w 0x2464484805d0963 0x168e25c847c80bb 0x2da627a85dd0a45 0x2ece20b84550865)) (q (w 0x168613983510b41 0x1ae25d5cbab11a1 0xd245d64c27873a 0x29545e38966985b) (w 0x1ce43b54c3385d6 0x1dae4a5871117d6 0x18dc3148c011295 0x34c0ae80fd0a9e))) (q (q (w 0xccc35c86b713ce 0x26c414e8ae1178e 0x1e443c787670ef6 0xb9412e83f10f26) (w 0x1b5c468839d0692 0x1740d2891b04e6 0xb9c4fc41a590ea 0x30d6317891493f3)) (q (w 0x18543854c3d8ff6 0x2af434e87170a86 0xbac63983551062 0x30fe1d783b104e6) (w 0x30042a18bb90efd 0x31cc64d8b6f1866 0x9cc14e83af0762 0x26840ae8bc706aa)))) (q (q (q (w 0x30fc3b3877f85d6 0x310e28488e29773 0x1ae41818c3d1772 0x229c35a86351502) (w 0x1740d2851116ae 0xd5413982eb17f6 0x13342874bb9834a 0x762287c5730ae2)) (q (w 0xa84624c33702ba 0x8c13980d901a2 0x32141698c8e81a3 0x20f44e9851118ee) (w 0x3660d28bb912ba 0x207e41e89d3103d 0x2af25bcc30316f2 0x2aa42b74bb98a5e))) (q (q (w 0x2dbc3bf852f157a 0x31cc61f8767178e 0xebc1d8827305d6 0x2a0431a8c3d1886) (w 0x2de45fd86b90d6a 0x1dfe1aa827305d6 0x1f142a186151739 0x1f161938abd167a)) (q (w 0x14bc42a808b1145 0x143c0688bd896f3 0x1c4464d87c30ea6 0x1de43ef8b7901a3) (w 0x20c441588350ece 0x138c1aa867f0f8a 0x69406c877f07ca 0xec45408b5700ba))))))) (q (q (q (q (q (q (w 0x1ad431a86b9075e 0x3660d280d9103e 0x18543b488050cd9 0x326c5ce8c3304b2) (w 0x31cc2a985430ac2 0x143e359827305d6 0x1640ae854f08c1 0x1de414e89a1178e)) (q (w 0x20cc41587670fee 0xd542878abd1062 0x143e175827318e6 0x1adc31b862903b1) (w 0x2dc39987571362 0xccc198805902ba 0x1de414e89a1178e 0x30ac418882b0ece))) (q (q (w 0x9cc1758c730a1e 0x1d5e2aa854f06aa 0x19aa3bfc5b50d25 0x30aa3e1c2590c2a) (w 0x259a3e2c2d315ae 0x16842ef481f8c2a 0x20d43b389b10fbe 0x207c34e88311056)) (q (w 0x177e1aa86371296 0xa7415081a90cdd 0x20fc4208767100a 0x13d402b85df0d6e) (w 0x150c2a2855f0ac2 0x154c2aa835504e6 0x16840ec455f8efe 0xa822efc001008a)))) (q (q (q (w 0x8c06981d902ba 0x1d6439985df016e 0x18dc31480390e22 0x26c419983310d6e) (w 0x20c441587670ef2 0x9cc60b855f157a 0x15542a783e506aa 0x1d5c63b87c50aa6)) (q (w 0x69406c854f04e6 0x2eac35c40d980ba 0x157e2718b7d1902 0xbac639854f185d) (w 0xb4c14c45df84e6 0x2ea4199429985ca 0x20ac3b38779053a 0xa646028c851062))) (q (q (w 0x153c2aa8b7d0bbe 0x9cc27180d90abe 0x312206cc1a506aa 0x1dec14cc9a10f9a) (w 0x1ad441f883d0ece 0x2e7438986350eb2 0x150c29786090c2a 0xebc1aa8abd0d3a)) (q (w 0x157e13982eb18e6 0x1d9c14e806511e5 0x9cc175855f1062 0x14fc479455f86aa) (w 0x18d45ce4757957a 0x18d42b5477f8a86 0x1f1603388f28ad7 0x15ae1d783b10ad5))))) (q (q (q (q (w 0x326c6008c110dd5 0xec42b5805f0c6a 0x1ad41398355075e 0x9cc3b3829d0f8a) (w 0x2534479456b86aa 0x2f1c0ae856b0a5e 0xebc1d889a1053a 0x20c43b387810ef2)) (q (w 0x26c435a827306aa 0x1dfa2b5c7571056 0x18d43b5477f8a8a 0xe741d783b10ed7) (w 0x315464d47c58d6a 0x1f3627d8c9909d6 0x315438f8be509dd 0x326a3cec7bb0f3a))) (q (q (w 0x5743e6879d0c6a 0x19c15081af035a 0x1dfc47987c5004a 0x20c43b387a30f76) (w 0x26c435a827306aa 0x1d5c41a87df1056 0x6b629f85e2804b 0xeb42f1477f875a)) (q (w 0x73c0c281b48f3b 0xcdc31782590cca 0x1d142b980b7002e 0x1c6c5ec872f0e12) (w 0x17c27d86351936 0x16843bf8b850f3a 0x9cc012802302be 0xebc1d683b106aa)))) (q (q (q (w 0x20c43b3874b073a 0x20ac4d886b50ef2 0x963ab88350fbe 0xec4540863501a1) (w 0x1ad43b3839d075e 0x9c5c18c9a81a3 0x1dac31a84150bc2 0x136408e871f0a36)) (q (w 0xebc1d8867f01a2 0x1f7c3c08779073a 0x1ad41398831106a 0x94297882b1362) (w 0xd542af87570ad6 0x9e4a3829c804b 0x302c0ae805f08c1 0x153c4d0829d178e))) (q (q (w 0x19ba068c27306aa 0x57462a84eb0aca 0x61615081af0352 0x327c0a184e50e3d) (w 0x20cc3fb839d08c2 0x1ce441888350fbe 0x2dc19b83af0e22 0x326c397854f00be)) (q (w 0xd541d880670aa6 0x9cc55e882b0ef2 0x1c7c20984e88353 0x19b462a86ef0aca) (w 0x6a430a8259039e 0x17c03380b7066e 0x1c6c39780d1030a 0x154c1d783b11936)))))) (q (q (q (q (q (w 0x1fdc40287bb0d66 0x1d9c41587791066 0x9cc1aa8abd1062 0x143c0d685e30a9e) (w 0x2922012c3ad004a 0x1d644f240d185d6 0x150c304871318f2 0x1a74199833102ba)) (q (w 0x1dec4d08bc7157a 0x20fc41e876713a6 0xbac1398c7306aa 0x6142ef86b8830b) (w 0x274c3ab41859902 0x2b120d4c6b9107a 0x23bc2f182d3180a 0x318a0c2c1851902))) (q (q (w 0x137462a80b702ba 0x252c3ac873318e2 0x20c43b380390e22 0x1de4198822d0666) (w 0x26c435b82731056 0x61429f8abd1056 0xd540d485550aa6 0x17406c80251902)) (q (w 0x13344364025834a 0x96012887480bb 0x28fa06cc9d30ee1 0x8b40c2c94b0c52) (w 0x279c35b815d01fa 0x960128908834b 0xa620d4c6130cd1 0x1c4c3ac835504e6)))) (q (q (q (w 0x6be3b3829c835b 0x47a0dac1430b49 0x30cc4a5411f934e 0x8b6012891c839f) (w 0x19a214cc4d909d1 0x15da20ac4cb091e 0x1f8a230c56f01f2 0x1c2438744dd8e02)) (q (w 0x157e3ef85728a1f 0x223a2b5c5dd09f1 0x125c219422d845a 0x168627985738832) (w 0x5d62c581750b51 0xfd22d2c3c318a1 0x3a2efc2f10236 0x185434e45e1811e))) (q (q (w 0x1df2332c3570bc7 0xd6434f466d851a 0x1a6a3b5c5450eaf 0x1c2c3bec5430c26) (w 0x32523bfc6650ed6 0x1b6448d479d85e2 0x1f361ce88d10f8b 0x2f2a40fcbe31259)) (q (w 0x2f8c4a3c8d70692 0x27bc380881f0db2 0x1f3435c883f108a 0x25361a48bc88f9b) (w 0x209438089a791a2 0x69419849e585d6 0x26c45e38ae10666 0x1e443c787670ef6))))) (q (q (q (q (w 0x251c1a481a58f26 0x279434188d7147f 0x9cc1758b7d13c6 0xe7461c8b6293cb) (w 0x2de64078918958b 0x27bc380880f128d 0x2e0e35b883f108a 0x1c044a6843f11a5)) (q (w 0x2e0c3178b79104a 0x235a4f2c9e5158a 0x27945c1c2ed05ca 0x1f1611687cd0f8a) (w 0x143452a81211661 0x21823e6c76505da 0x1c4439c87cd0116 0xec41d788af0c6a))) (q (q (w 0x157435c8b570d6a 0x206c475892d07ca 0x208c39588191362 0x123c2284b31903e) (w 0x1acc5ce84c90cd2 0x132407c81ce970b 0x27e009844f013e 0x32645c286b70c6e)) (q (w 0x1714009850d14aa 0x22ba0e7c2ed178e 0x73c430808b174e 0x256c4d8872b1662) (w 0x208c3b288050f4a 0xbb440d88211032 0x73e496881f11d6 0x1f32264c2730db2)))) (q (q (q (w 0xebc31a87110e72 0x1cac35c86b50762 0x206441188c91362 0x171440781ab1036) (w 0x25345da86b88357 0x22c584481f873a 0x6ac40c884f1362 0xc9c40f88d7101e)) (q (w 0x2e120d5cb830aba 0x2324009850d1932 0x27a496c5c5073a 0x253431b88c90a1a) (w 0x295449689e70d6e 0x26c43958701178e 0x20943b288050f4a 0x206c41088191046))) (q (q (w 0x61204fc5c5101e 0x574118818581fa 0xccc19889e70d6e 0x26c40dc81b7178e) (w 0x1e3c3a587670ef6 0x4c4a387930f22 0xe741a4825d0b8e 0x9cc04f88d711d2)) (q (w 0x14cc274409f9706 0x156c26c89670852 0x6e6388894b0fa2 0x20943808ac5134d) (w 0xe7451f47d1901e 0x6ac04f87d111ae 0x1f142648b83013f 0x245a0d5c273045a)))))))) (q (q (q (q (q (q (q (w 0x26c45d044c99716 0x2464175880f1032 0x20644d8895c8f8b 0x1ed23e8c2ed101e) (w 0x24623dac4cf0052 0x6ac48d87c50fa2 0x1f462c387ac8f8b 0x5a194c3291201)) (q (w 0x15640a2492d8e0a 0xca426489150aae 0x1d9419388f3087e 0x208440d85c504e6) (w 0x3220a2c2ed101e 0x148c092832980a6 0x323a092ca3d0afa 0x1adc4a981b1149a))) (q (q (w 0x13645c589170c52 0xc9c09289010aae 0x26c441088050b8a 0x5146058be91032) (w 0xbb4407881b0eca 0x1f1448c891b045a 0x207c46841258356 0x4945c189e51706)) (q (w 0x217439a87cc824b 0x239c5b0808b0e2e 0x208c39583e50aba 0xebc1d88a811036) (w 0x26c435a86350d72 0x2e2c176880f1032 0x1ada0a2c22d1232 0x1cd61d781b18c6e)))) (q (q (q (w 0x6e464c8013191d 0xbb42ae85011816 0x1fa0dcc8f317d2 0x1f1651e84f5011e) (w 0x22c3e281b911c5 0x1adc4a983b1114e 0x26c439a84c90c52 0x20644dd87650f4a)) (q (w 0x1714407881b1042 0x8b40a2891905da 0x6ac139822d039e 0x6944a64145824a) (w 0x2e0c139809e834b 0x27e1168125028a 0x21d2092c7b1099d 0x1b6c5c5409f813e))) (q (q (w 0x229c1758ba6828b 0x1b6c13989a5182a 0x5145cf883f0ee6 0x51604f822d1236) (w 0x23440d5c2e5103d 0x28d44a94145828a 0x73e390855a8373 0x1b6c4d281b9114d)) (q (w 0x269445383ad1336 0x229c16982730db6 0x10ca0dcc6db134a 0x6e448d44c9882e) (w 0x1c8610d838c8373 0x9cc468834917f1 0x1f1616088a68f63 0x1e4c42c8773172e))))) (q (q (q (q (w 0xe741a4894d01a2 0x9cc3d888f311a2 0xb3c34847b18daa 0x207e1ce894c8f9b) (w 0x1ec43b2879111a2 0x6923d8c6d50f9a 0x23641ce834905ca 0x8b40a281b90f62)) (q (w 0x15f204fc09f04e6 0xb9c52441458daa 0x6e6096857c834b 0x21d23d8c25507e1) (w 0x2bc035409f813e 0x20945bc49478166 0x1d6c41b476d8eda 0x20ac3c0851a929b))) (q (q (w 0x14e429d8b9c92bb 0x16343098b9c9337 0x206c4e98abd0d3a 0x18d45e38355101e) (w 0x27bc5fe8b78934f 0x1ad24f2c6b9107e 0x203c40c89b1134e 0x27945fe876d1232)) (q (w 0x1454632476d813e 0xd5438581ad0ea2 0x31e24d3c58d04e6 0x269c199860f01fa) (w 0x1634309860902ba 0x1a74332829b0e6a 0x1d943bd89b1157a 0x203c40d881913a6)))) (q (q (q (w 0x24641aa827305da 0x279c07e8c6a8c1f 0x1de44d883330e6a 0x1cd24d3c35504e6) (w 0x259c3ad894b108a 0x145429c853b0666 0xd541398abd0cca 0x1023adc5590aae)) (q (w 0x183c3b649e58876 0x4f40d9460f813e 0x198c32f8be102ba 0x26c419b86b50c6a) (w 0x1da43b186fd0ef2 0xec4139858d01ae 0x1b6c4d2465f875e 0x15c29a870c8edb))) (q (q (w 0x1d9c3bd829d035a 0x18d435a883f107a 0xebc139865f173a 0x18243098abd0cca) (w 0x10820d6c3550d3a 0x30043758539177a 0xcdc069804512ce 0x18d44a5875303b2)) (q (w 0x2f1c35a8a8102ba 0x1e044d889a1053a 0x20c441587670ef2 0xec41aa8273035a) (w 0x1b6c46841ad875e 0x197e0d587cd0843 0x108434641ad835a 0x6dc00984ce8843)))))) (q (q (q (q (q (w 0x251c21085b50cde 0x94c1148c790a6a 0x76401980370c6e 0x259c39487590f66) (w 0x1d2c2ae86f50e26 0xa744d0815d01ae 0x197c3b3827306aa 0xcc419986130c12)) (q (w 0x201455e869d0cca 0x20f442089d30ef6 0x6ac0d686b9107e 0x2e320d5c35504e6) (w 0x108642c81ad8db6 0x2df436d89a5114d 0x28842c844cf875a 0x164232fc55713ce))) (q (q (w 0x5740c245918eb6 0xcc419987350d6e 0x1de44d889a1178e 0x616418882b0ece) (w 0x9cc2ae865f0b22 0x155c636459186aa 0x234232fc035006e 0xd5413980d10842)) (q (w 0x14d44d340d18b22 0x207c068470d957a 0x1644386878f0ec6 0xd54139865f030a) (w 0x108463740d18b22 0xb9416982eb10b2 0x183c0d584cf01a2 0x58204fc09f045a)))) (q (q (q (w 0x7dc0ec40d18276 0x262c14e41858272 0x14140328a510357 0x133e04f88748843) (w 0x1fa2c8c12d080d 0x136428e460f809e 0x1c362ab86b48cbf 0x25923adc5571419)) (q (w 0x9dc14e47638b0e 0xc140e2405980b2 0x8bc16147b38322 0x3fc4a547cd8582) (w 0x25960838092903f 0x2e324c5c6d30d89 0x26f427549a78da2 0xbfc16649bd853a))) (q (q (w 0x28f61e7833e946b 0x15e20a2c0ed0289 0x5140188a3f893a 0x51635386ab0436) (w 0x293612e85c50cdd 0x2ad41a18241167d 0x8a409e81d6958b 0x19a44d586828453)) (q (w 0x2de61a78b909663 0x2e0e1a0820d0689 0x2e8a5c2c20f0685 0x2e8626c8b9f8a56) (w 0x2e9e1c4838b0061 0xfca5d4c07b0561 0x1c7441544dd89ba 0x2ef62e886929757))))) (q (q (q (q (w 0x2f1e1df86d10d89 0xd7c2bb8aa90d45 0x1ee42b846a38236 0x1f9e12e87e68f73) (w 0x1a425e5c62f1625 0x1b6c4fa4bd98636 0x2f8e1d182be97c3 0x2f9634289d51495)) (q (w 0x1ada5f4c1eb0bfd 0x1aaa5fcc3b3166e 0x154c35a4bfb8db2 0xfac2bb4bfd8c6a) (w 0x1f7c41088050cde 0x1b2c3604c019046 0xfd406d83f0980b 0x2ca6594866e9817))) (q (q (w 0x108251dc6cd1475 0xec4599442185de 0x30361cd8c0c9823 0x1be260ac23d04d1) (w 0xcfa60bc6270b0e 0xe0c15a4c2b86da 0x30ce1b9833e985f 0x5e417089df101d)) (q (w 0x30e638e881893bf 0xda200cc0190139 0xb0a04ec6f50f06 0x151c34d43698eee) (w 0x1e0e37a8782987b 0x178a61fc3b50581 0x11405a45e386ca 0x312631e87169887)))) (q (q (q (w 0x292a627c0270d39 0x14fc14e87671062 0x1a4a628c35f00ca 0x18a435b4c578b9a) (w 0x30261ae8c0898bf 0xd12630c35f07e1 0xf82631c1eb07a2 0x274c5254c658492)) (q (w 0x143c00a4c678f22 0x31a60f583448a1f 0xfc2635c53f1579 0xd6c14d8c6d83fa) (w 0x60e53081828537 0x19ba530c3d1067d 0x31c612e8c6f899a 0x31ce26c853509d5))) (q (q (w 0xad263bc5350d3d 0x10944af4c7986f2 0x8bc11183f098f7 0x320e4e9879098ff) (w 0x321612e835f1625 0x3e607b80f90d71 0x1bba645c64d0d8d 0x1eca648c5890b16)) (q (w 0xe9c4b447b38b9a 0x326608d809a9927 0x101a64dc6390d6d 0x192c5f44c9f8dba) (w 0xf144c5464b8b26 0x13b651584ec97d3 0x28ae18083b91695 0x1a9a5a5c6d91715))))))) (q (q (q (q (q (q (w 0xc440b54ca18d96 0x207a652c2b1056a 0x5ac157481f894e 0x32ae07480c89953) (w 0x9aa5a2cb450f25 0x127c2194caf8426 0x32ce12d89689963 0x22044428b911105)) (q (w 0x1fa65ac8651122 0x1f40654cb781de 0x89c4a54cb980ea 0x32ee35b89e701f2) (w 0xa1c65ec289001d 0x330636889d8997f 0x330e32983c70d85 0xf243624cc58d9a))) (q (q (w 0x28146628aee998f 0x36c4b44cc58d9a 0x131c2b785710982 0xedc3c2870a898f) (w 0x1aaa3c2c35506ca 0x2ea2664c9590716 0x137c5664ccb850a 0xc44189801c959b)) (q (w 0x184c1ac870a999b 0x26e2667c69b0d3e 0x8940d84cd18b9a 0x8644b7861e8363) (w 0x1ff2112c59b0be2 0x86c018461f8dee 0xdd41bb80308def 0x1ff614282af06ef)))) (q (q (q (w 0xacc15780ef0ded 0x25be142833e8def 0x1d1c0c04cd386f2 0x1ec27a47478072) (w 0x32b613a8cac80f7 0x2b0266ac41b0865 0x2bf429f880113a6 0x335e2dc8a7295fb)) (q (w 0xfca66cc53f1581 0x31c1a14cdb9906 0x337e2e1868099bb 0x19a2670c4790a41) (w 0x1a72253c4a7095e 0xbc450e4ce3869e 0x2c3a50ec5c70026 0xecc35b4ce58602))) (q (q (w 0x96c3354ce78c6e 0x9546594ce98c2a 0x33ae18386929967 0x33b62a3842909d1) (w 0x1a7a677c70107ed 0x33ce1b18cf18a92 0x33d629d853912cd 0x33de1af82710539)) (q (w 0x19ba67cc0dd07e5 0x10742244cfb8c6e 0x33f62a78a1e8893 0x2c560e48b15038d) (w 0x15da51ac2831469 0xfda67fc491091a 0x1a6a680c201040e 0x2acc35b4d038a7e))))) (q (q (q (q (w 0x341e005807e9a0b 0x342626286351661 0x1912685c3c51481 0x51c57d461f8c3e) (w 0xd3c3e341478012 0x1f1e0c482cc8c8b 0x1aba686c1ed0bfd 0x5240b54d0f86f2)) (q (w 0x344e64187e69a23 0x1fc268ac6d10d19 0x5440cd436986d2 0x80c0ff81b29a2f) (w 0x346e02784f49a33 0x283268ec3550d39 0xd3c3f34a0d8aa6 0x19416a829c9a3f))) (q (q (w 0x348e1aa8c4e9a43 0x13aa5e1c5c71785 0x2403f4d258ce6 0xa2c1e782cc9a4f) (w 0x33ee0d88cfa9a53 0x1d32695c9ab0d11 0xb445514d2d8a5e 0xac2697c35f1547)) (q (w 0x2dda698c34700ae 0xdcc3554d33875a 0x259602989649a6b 0x6d2224c4b90891) (w 0xa2c51e41b583f6 0x28f62c38a7883f7 0x205253cc2e718a1 0x1ac401248158836)))) (q (q (q (w 0x133e14a84ce804b 0x27a4efc5bf13bd 0xd9c3c2409f8d62 0x195401f86568f0b) (w 0x9614a80248cab 0x27a267c6b1099d 0x16ec60b409f8346 0x1e161af87848caf)) (q (w 0x10260bcb2b0d35 0xf5c5764c51848e 0x34e608589929a6f 0x1b0a69dcafd122d) (w 0x193436046c38c9e 0x34fe1ea86c29a7b 0x32621c9c0ef0725 0xb3264cc06505ce))) (q (q (w 0x1ee45d14d41831a 0x14823dcc4ff0236 0x125426b4d43948a 0x351e2908d458966) (w 0x2cac478853511fd 0xb6c1cb845e9657 0x220442488831a93 0x34e43604d4b910a)) (q (w 0x42c1ec4d4d8d8a 0x220c1a78cb487b3 0x2eac34d4d4f910a 0x35461688a6c9757) (w 0x220e44182791101 0x338a0a0c14103b1 0x29026a9cac71442 0x9e41634a41831a)))))) (q (q (q (q (q (w 0x271435642c7875a 0x2ba61e48ae89aab 0x147c28d80fd1885 0x31fc09e8bfe81fb) (w 0x124406b86090e16 0x19945bb83330662 0xd3c13c874d19c6 0x256c40d877b13a6)) (q (w 0x2ffe41287011032 0x310e1b0825b07e1 0x19a2579c27915e5 0x6c0df4d57898a) (w 0x2e6e5cd80689ab3 0x1a6a6adc1090a45 0x3ac0974d5d8a6a 0xca608383289abf))) (q (q (w 0x16ca6b0c6530d8d 0x1b5c5c54d638b9a 0x332666486a69acb 0x18042cd824103dd) (w 0x90c36341ef8bfa 0x24a300c3d1067e 0x25c43344d67809e 0x35ae69c85b29ad3)) (q (w 0x2ffa6b6c9590bfd 0x20ea517ca2f072e 0x338a6b7c0770616 0x2ffc3414d719906) (w 0x140466f4d7385ba 0x35de10c82b49aeb 0x32a6bcc2e700b1 0x1804121834501d2)))) (q (q (q (w 0x24436384bd0082 0x5b26bdc28b011e 0x30e44a24d7d842e 0x251261cc27305d2) (w 0x5940074d7f85d2 0x360e103809c9b03 0x361643a85bf1229 0x31b26c3c06f09e9)) (q (w 0xc7c15a4c6d8406 0x118c4b4431f855e 0xdc41b780309b13 0xd0c08480ca86e3) (w 0x7a60f480409b17 0x333a6b9c3971ae5 0x156438b894b19ea 0x274c33286b913ce))) (q (q (w 0x20644d887351036 0x266c38b8cce99eb 0x1c324cdc3b10cca 0x1cd467a899b0c6a) (w 0x206c40c89d31362 0x33d63038a729337 0x177a6c6c165055d 0x274c4d44d8f84ba)) (q (w 0xd2450388be9b23 0xb8c44e4d93868e 0xb744254d9585ea 0x1a4a6cacd95109e) (w 0x2d026cbc5d1060a 0x37437d4b4186f6 0x254452582011976 0x20c441f8c6107e6))))) (w 0x37dc35f0f26 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,224854557343762),(12,693326214350858766404102070292),(18,1008898684031033397),(19,14056689230934203318292),(20,224855228514332),(28,222656339492894),(44,11363464596172608577555),(46,900812290961055784),(48,93091900048575593386844185),(61,14295670937),(78,22971952030670855738851356),(79,810717755874910249),(80,693273021061307823869334331412),(96,873801142920011931),(104,1315105519970877477),(108,3121463),(124,210015244001311),(126,7018411948854286449054533474811925),(136,29319439705384472763662361),(142,104575662488404121520398365),(143,29017097570010325697396760),(146,14315105791298295660616),(160,10994736877532027912235),(162,140754468937953),(163,64079857656643871671869592),(185,12986944728738331992096),(186,13208364209916566904867),(193,30830043577578349324943378),(194,1342130966160039973),(210,93090424349585941761245209),(212,13577366648683770806349),(213,13909115278344526905364),(214,136904298733721),(215,15532428756830967447572),(216,210015244132399),(218,1342132618984276011),(220,140752589430937),(231,3542202753600092225566),(239,8781713157803979694253),(244,1058459173606678686),(247,71939794188730202729169068),(253,1148521271623344298),(274,4807512969243795248667651682418851),(276,1342104577746755623),(278,1144037462735388731),(282,128452426897000134244384806),(327,15503646899),(332,12544200351321898524740),(333,792374714829109685930913316909),(335,139103993036956),(355,1396185707433091110),(399,5030565002197725974164590453653668),(404,12483526811),(412,4259921471595435760967508242320001734476529688),(436,1616823056242982950),(440,112163139592379),(443,112162871140533),(447,918840439540719772),(451,1139541013624791229),(457,9298023808193998979221),(492,864796144299327662),(493,1144019871287689398),(494,9445872488058130366619),(522,13577299091390355578949),(528,4464494904794943995929),(548,15436701896),(552,812120101089506725772176728089),(559,792319407653467451461401509913),(560,12986944727638820388895),(576,6369374840931900075437192479227932),(585,128452353245149422426865732),(595,1657384043480342607),(596,210015244394575),(600,92367097372725),(611,479138343779741987957084058753565821599774),(612,13691846853),(615,92367500042293),(622,13023694084103609974816),(630,13909241395078958186516),(647,2804103279579567947785),(677,29017651170518961221894172),(687,15827743316089871400992),(689,139104060276929),(693,959374484850303128),(697,13624737989),(710,11363613216609780801565),(712,77379554359468630784540825),(720,14295851208),(721,128656552321218),(722,113262651236535),(750,98966449619093),(751,96717644530288697490612249),(752,13020618914),(753,208915598319661),(755,986394981894955163),(764,72241988714110318246510746),(768,1148521271623303343),(775,98966516727957),(782,16913375466),(783,38085258972482823352860702),(802,37782732185002760940683305),(805,1062978720179380399),(810,139654017663206),(811,3948067147619131342889),(815,12765570287955625025562),(818,208915598368813),(822,855785096552505507),(828,237501088940082),(843,1153058409375342745),(849,2535568624824790168057856701931545),(861,14093884489946221781051),(865,1153061708111528111),(883,3800475159739217780754),(884,213859441066002),(885,216058464321554),(886,22971951976621062603735068),(887,218257487577106),(888,220456510832658),(889,222655534088210),(890,220457182003228),(891,8744675526429528965284),(892,272378244514564317867667767337),(893,126941897095516477280682037),(894,3481897),(895,13023887761979814256688),(896,3547457),(897,227057674731582),(900,3252489),(901,213310356422684),(902,1720444884026613839),(903,217708402933788),(904,220457316237342),(905,222656205258780),(906,14905446649199556313122),(907,213860246470686),(908,77378373754336014710841499),(909,217708537167902),(910,227055728476210),(911,231453774987314),(912,8744621485983115149468),(914,3219733),(915,3252501),(917,3514649),(918,3186971),(919,3219739),(922,210015244214319),(925,235302065684530),(927,3252517),(930,3252519),(931,23576045938032805247467550),(932,108504929485408270180204580),(933,3449129),(934,1711436584052072507),(935,3547433),(936,3186987),(937,3219755),(939,1711436584052023325),(941,1720444883556851791),(945,1612347497450889254),(946,3416373),(947,3449141),(949,1711436584387567645),(950,136904298733751),(951,2629943),(953,3449143),(955,3547447),(956,3383611),(957,3416379),(958,208915598680141),(959,1747605571018432571),(960,3383643),(961,174277693636636),(962,309507981736482249234144673822),(964,23576414949485369715179550),(966,1139516821147672730),(970,3023169),(971,36573252940546272940818452),(972,3416411),(974,792320013149539043741066928153),(975,3252549),(977,3449161),(978,3481929),(979,3187019),(980,3219787),(982,229254751731762),(983,4686017986907892858936),(984,11806208975238779568175),(985,9187518980837935972488),(986,29017208394613598349262876),(988,240188780772708477731258933273),(989,3449173),(991,3514709),(993,13577366648683770519593),(994,1396215944204189746),(995,7010591510958326489251),(996,126456118951960),(998,1396146674501828655),(1000,1878059875398467634),(1001,13020618931),(1002,869297544769216676),(1007,3514721),(1008,96717644530287597978984473),(1010,1071985919098699949),(1011,11806208974139200823337),(1012,3023207),(1014,3449191),(1015,3481959),(1017,3416427),(1019,3481963),(1021,136904701452472),(1022,918837140670292132),(1026,3481969),(1027,6789217068525479542932),(1028,1693419986049572889),(1030,136901613240344),(1031,206716306653225),(1032,9298230999068712730826),(1033,1711466822836650043),(1034,9298230999067840258243),(1035,119855156830301),(1038,544988887534764105),(1039,1765463286167887918),(1043,123155503849561),(1044,15704498285),(1046,207266331328572),(1047,819747501359243321),(1052,3137905),(1053,6936804533563573993620),(1089,837769598329061427),(1174,213310087823369),(1177,112161730027669),(1178,16644882537),(1179,864790092622274615),(1180,864791196093849657),(1181,1035944470648791124),(1182,7084369445960928378933),(1183,206716307038296),(1184,117111143178393),(1185,6789217068525546659988),(1186,206716307038264),(1187,83419239239165634297397269),(1188,207266331328604),(1189,215509513912350),(1190,3121467),(1191,31132717844420014532444178),(1192,1711436585125814325),(1193,1720444884026351671),(1194,869299194237984922),(1195,15772377295),(1196,139104127639708),(1197,3383607),(1198,14056842373115293614154),(1199,2804202360970796040210),(1200,1062978719374139562),(1201,102762089264516544363667481),(1202,12215083160),(1203,216059135492124),(1204,2878034374362090684444),(1205,140203773485214),(1206,1058466322579816604),(1207,855787295844245674),(1208,3121521),(1209,13020651699),(1210,1139522868595875996),(1211,139101912670395),(1212,1139541013624758459),(1213,187475256262750),(1214,15772475570),(1215,93695551328666912121307177),(1216,7121289991998116454554),(1217,14698373267),(1218,140203705983135),(1219,2941239),(1220,2231330007005962436526535677984806),(1221,140202833617086),(1222,140201558532283),(1223,986401580642582683),(1224,140754468577483),(1225,16040583326),(1226,1071985917487964323),(1227,140203773452446),(1228,109961431023670),(1229,1697926886896394299),(1230,1724912745834782745),(1231,3383655),(1232,11363757331797856657444),(1233,38387453335714659312222246),(1234,140754200043703),(1235,140204444229785),(1236,1711436584387829820),(1237,3088753),(1238,3088743),(1239,4464607518978239905880),(1240,3383679),(1241,3137913),(1242,207266465562686),(1243,103366442524835),(1244,136904768397481),(1245,3416405),(1246,1866199586675567109017255218135060),(1247,1967621538214139726163142689194009),(1248,139104932602040),(1249,210564597612600),(1250,139101912703165),(1251,986399381149384853),(1252,36573400640615597048528916),(1253,227057674862654),(1254,1720444883154198590),(1255,1148524020402397338),(1256,136904768757953),(1257,3416445),(1258,3121529),(1259,207266331197500),(1260,1153058409308233897),(1261,14295867587),(1262,169881123831858),(1263,4464607518428148195369),(1264,1139515171880214682),(1265,16643858473),(1266,13490307230),(1267,210015244378174),(1268,136902688022697),(1269,3088705),(1270,15503474834),(1271,3449209),(1272,14295867593),(1273,572023680042254392),(1274,140754200043701),(1275,115465402853035462605004832),(1276,29319587364915352709799961),(1277,140754199961781),(1278,4464548966684787482649),(1279,113262516822174),(1280,3137889),(1281,194072326029406),(1282,140754603008207),(1283,1148521271623344282),(1284,8781695141208057634985),(1285,3121493),(1286,1720444883556900943),(1287,140754468479157),(1288,136904768413877),(1289,126457663258821),(1290,71939794188723605458084010),(1291,12986944728738331959328),(1292,94905288805022433649508378),(1293,58337681405931764070031520),(1294,10920801290145732263961),(1295,1720444882952658999),(1296,3137917),(1297,210564866211932),(1298,140754199945369),(1299,1071984270166999079),(1300,1720444884026400823),(1301,1040437629345521833),(1302,210564597743704),(1303,37783396371375504717447223),(1304,9334921797192333541524),(1305,140754602696887),(1306,1121500773102297254),(1307,13423149161),(1308,13825925294),(1309,17114833089),(1310,1612358492768501863),(1311,140753394999501),(1312,7121298996998348071081),(1313,70126220762173494508462216),(1314,14228742341),(1315,32342123319906909152313362),(1316,93090424327065744601137177),(1317,1711436584052072501),(1318,13577348634283650588713),(1319,14056833363716612964372),(1320,1693419986250801177),(1321,11363739320698083385380),(1322,11363460092572981239833),(1323,96717644530285399425548319),(1324,14093884488297558319159),(1325,1396149973103861813),(1326,11806208971939237896224),(1327,96717644530287598515912729),(1328,9408686257138100986026),(1329,38387453349225458194333734),(1330,828761849185206333),(1331,1697891148137685042),(1332,3136320333084090449948),(1333,16980082797),(1334,11437274092115052650546),(1335,13208440772759567261734),(1336,13577290084191100805168),(1337,13577299093589848760393),(1338,1121499673590669476),(1339,1396149973305196599),(1340,37782510914149167374155801),(1341,1153058409375244457),(1342,17181958255),(1343,210019539738718),(1344,210015244607582),(1345,13577299093589848498217),(1346,106389051217826615239647257),(1347,89464347867014655371427848),(1348,128658297348243),(1349,15772475575),(1350,3137895),(1351,3137847),(1352,14130485214428430483494),(1353,12986944728738600493129),(1354,108202919607636519910039593),(1355,93090424309049696622772249),(1356,1693419987257794645),(1357,1693419987324903509),(1358,128658296758419),(1359,855787295844262058),(1360,12765845008632473411666),(1361,11363487116369903132708),(1362,196819762872423),(1363,136355079856296),(1364,3121505),(1365,37782510954696409776357408),(1366,4612231013362907709496),(1367,209465488818270),(1368,4686036005156035477596),(1369,210564866080828),(1370,855787295844245658),(1371,123156108107928),(1372,3121511),(1373,210015244574814),(1374,1711436584052023349),(1375,1697925786243924028),(1376,208915598762076),(1377,140204712665271),(1378,586854307718535750471763902618),(1379,1720444884026400827),(1380,15168086163),(1381,36573843380489414056230980),(1382,218259165700130),(1383,207266465562718),(1384,38387859380283454134116440),(1385,15168192699),(1386,77378373745326066140258464),(1387,1715905546647167026),(1388,140204444229816),(1389,15168135351),(1390,13577290084189959888937),(1391,140204713124078),(1392,11363464597822077575204),(1393,128656686538949),(1394,1153061706165313710),(1395,140754602803387),(1396,140201558548671),(1397,102266795630643),(1398,1148531167496429726),(1399,1153061706165395630),(1400,13825990830),(1401,15385025960270732156983),(1402,93694149362606511313272870),(1403,11437274092114985426982),(1404,8633941019887496151101),(1405,64079857656643871470452882),(1406,4612167960218875633737),(1407,923343489412317364),(1408,1076488965346123938),(1409,15495828025202067570717),(1410,17181941979),(1411,15906717853),(1412,14094177265709348806750),(1413,14094177263506634424379),(1414,131407411994782),(1415,8523251547150365376681),(1416,167680758104094),(1417,4612181473767006371888),(1418,70124486750212318741995656),(1419,1053958869426741332),(1420,8670825501939333480611),(1421,1720444883825385566),(1422,1153058407294894249),(1423,13208364209916567019555),(1424,1711436585126076507),(1425,855787295844130979),(1426,11363865418738669363250),(1427,8670825501939333480623),(1428,7464694290217468974271420028043311),(1429,1008926177526521949),(1430,208915598762044),(1431,7158192487895150117023),(1432,4464607521177330122808),(1433,1720444883153960991),(1434,1720444883153903647),(1435,11437481256048577101871),(1436,7416419872882147139732),(1437,1711436584051974173),(1438,1711436584387518493),(1439,1067481766225600674),(1440,9335110951675620638893),(1441,84628054252211733449089043),(1442,176479737151544),(1443,4612231013361833705528),(1444,96717644530288698228908057),(1445,139103993340097),(1446,1153058407294771353),(1447,1117015866313211993),(1448,1765480880367058974),(1449,15772180658),(1450,15772065955),(1451,1720444882952609847),(1452,911193389528049968857140174872),(1453,127008828047506),(1454,15504007314),(1455,13355929156956256485450),(1456,14094366414690983854139),(1457,864791192536604731),(1458,15772041379),(1459,8818561578617231671459),(1460,120410818904216),(1461,819747501359702073),(1462,7859182271295569412253),(1463,3579033167161190498332),(1464,15772082339),(1465,71939757254703061325463715),(1466,96718677547955176495046704),(1467,11437260581316170539046),(1468,4612149924927094841385),(1469,819754099503210553),(1470,105561639608379),(1471,864790095776915513),(1472,13577299093040092782665),(1473,855786745484386458),(1474,8744603470484557111450),(1475,22971951954095916701679640),(1476,38387010757986372278476850),(1477,140754468823233),(1478,140754200043673),(1479,2804229396314603143186),(1480,3800322046149255421993),(1481,140754200355017),(1482,225328059175747842285173440539),(1483,140754199961753),(1484,14463967798671240970270),(1485,19949194638162829280190482),(1486,38386272807148185243189276),(1487,102762273745468080341295129),(1488,12544222869319833788441),(1489,102762273749971679968665625),(1490,13577375652582879780905),(1491,139101912670389),(1492,7859159753297432559769),(1493,4612172461069388365874),(1494,11806208975238779543593),(1495,1040456322787778709),(1496,12986944728738600394777),(1497,15638036677),(1498,3137857),(1499,38387195238944507540709449),(1500,14020088499305101877301),(1501,1053952271081807953),(1502,136902688047273),(1503,108203546810446375008264233),(1504,11806353092076122742809),(1505,111225861363988196437336105),(1506,49187399129987718734583328971937882120),(1507,140204444229819),(1508,11806208975238779568169),(1509,38388006945228844958187568),(1510,1499160),(1511,7870446465324424555621626866401308),(1512,4686017990757257560120),(1513,1878054926790713394),(1514,1878059874593038386),(1515,84628386437726846977253384),(1516,140754199847065),(1517,119855291048031),(1518,1646694),(1519,213860716535842),(1520,136904298733749),(1521,93696436785893249061896230),(1522,37783396389402548013301813),(1523,1720444883556589623),(1524,140202833617079),(1525,1769967986112372780),(1526,1657421977034227792),(1527,14130485216627722174490),(1528,1720444883825025079),(1529,152287595315230),(1530,96718751479049958145302553),(1531,1744917),(1532,115463853326510728799469615),(1533,139103321989308),(1534,210015244525647),(1535,113945870477465291703386167),(1536,7646740798820972926198799336480831),(1537,732891938021731965830582026265),(1538,140204713033953),(1539,1787953244006555682),(1540,93090424349583742737989661),(1541,11806208975238511067165),(1542,96717644530287048760139807),(1543,1071986469458256035),(1544,1720444883153936415),(1545,520014602124716410713876761506771750051868),(1546,131403519197352),(1547,14020507397294648033377),(1548,15704514671),(1549,1035933475935215680),(1550,105557210390581),(1551,12544200349672429494291),(1552,1693419986855043128),(1553,115465402853035462873514063),(1554,1892424),(1555,1720444882952659003),(1556,1040437629613957278),(1557,7121298999197572677802),(1558,11806208975238712434729),(1559,9334921795542864658580),(1560,37783396411918896480059445),(1561,9334921800491271078058),(1562,15436079215),(1563,36573400640615595303673875),(1564,36573806514019564524101685),(1565,164712784203381060304669810682378391371804),(1566,1711436585125978189),(1567,11437553313642615029791),(1568,1878046129221296178),(1569,11806479192865823457325),(1570,1794075),(1571,13490208914),(1572,14352138907528783577118),(1573,15503573150),(1574,9371810780636921716795),(1575,37782916629923850497703956),(1576,131405465313438),(1577,1873531533605134386),(1578,216059739791394),(1579,136904701313193),(1580,1053965466630742112),(1581,8634085102639039438944),(1582,1035926878865449012),(1583,210015244607550),(1585,9408897926320587399322),(1586,9372022455321329320094),(1587,1445724206037213237),(1588,8670825501388973662362),(1589,14020088499304699224117),(1590,11806208975238511042597),(1591,13577299091390355546160),(1592,111225234156669792634282025),(1593,12544348970109601751060),(1594,1253430),(1595,1711436583985127484),(1596,9334894773945100435604),(1597,210472778962622732014591377426),(1598,51176819464275359883681238952865660946),(1599,11806208974138999431207),(1600,38388006895682099480059957),(1601,3121473),(1602,37782990633099316534091817),(1603,2804103279580172009500),(1604,986394981894971547),(1605,140203504820414),(1606,1693419986854805529),(1607,442392),(1608,218259971137554),(1609,314460346836166942910618894364),(1610,792320013149539043741067051033),(1611,1396185707433099319),(1612,84628386437737842697740313),(1613,1720444883825385534),(1614,114859537981652103437107245),(1615,5152356036068989946092376001282208),(1616,140204713017569),(1617,1071986469458690091),(1618,75262569062031781549850772),(1619,13624426642),(1620,56826302738956096959217826),(1621,851282594758877330),(1622,11363446580124026429460),(1623,105565801291950),(1624,130305551278274),(1625,2878034384807786692636),(1626,569510453373624978173438951476),(1627,851279295821291666),(1628,8043739782374401204373),(1629,14463967798669093511201),(1630,106664776065186),(1631,13020602547),(1632,1148554809680863401),(1633,1153061707843117231),(1634,140204712976577),(1635,140754602696863),(1636,140754468823221),(1637,7859159754946901352601),(1638,136901614280841),(1639,14316384837782664077356),(1640,136904701288617),(1641,1139515171880214698),(1642,124808261599429),(1643,13577299093589781651529),(1644,1711436585058967637),(1645,14056711752231344865312),(1646,8080520683831013228691),(1647,206716306915401),(1648,15772377283),(1649,1711436585125814331),(1650,8523265061247782371497),(1651,210015244181551),(1652,13577366648683770683437),(1653,136904768413849),(1654,102763306749625409194270793),(1655,15975173134797358104608),(1656,1711436583582269469),(1657,1711436583582310429),(1658,13577871051842036441161),(1659,93091900089109639636361236),(1660,96717496956336108619628573),(1661,14094969866802938118191),(1662,14093884482799194873911),(1663,12986998773583127879712),(1664,11806407135271382786080),(1665,1711436585126076501),(1666,4686036005154961473596),(1667,878300893853974677),(1668,38387859371276254879277112),(1669,9408708772937214533798),(1670,8781713157805590405283),(1671,139104060137653),(1672,94569476980901),(1673,14056711751131766120489),(1674,140204444549313),(1675,819753550150434983),(1676,89464347849000257130405926),(1677,1745043),(1678,1711436585125765173),(1679,11806479192865622122537),(1680,93090424327065194845323289),(1681,37782916625420250870333460),(1682,12544231877069045932052),(1683,810737553594581141),(1684,1148520721666203814),(1685,1661894789933236280),(1686,14020088499305101926459),(1687,11363757335096324431908),(1688,828761849184362517),(1689,11437553315291949621286),(1690,140754468479163),(1691,140201558532279),(1692,1958079),(1693,8633639233080850554953),(1694,140754603040975),(1695,1153061708111470767),(1696,7010591510958326538409),(1697,14698578117),(1698,15034097867),(1699,15034179793),(1700,96718677692073663307112473),(1701,6490846498365386159343272775655476),(1702,2097407),(1703,569510453373624978173439483956),(1704,11437274092114985525298),(1705,4686036005156035239995),(1706,1153060608667123905),(1707,13577299093589848760399),(1708,60755311630180695435149465),(1709,14698406047),(1710,1711436585126027349),(1711,864779649745617045),(1712,140203236245679),(1713,9187550532427431878822),(1714,139104932946113),(1715,100066162573461),(1716,1715931938416296016),(1717,1044962122311131302),(1718,9335124487216131555484),(1719,58337607587423674300604569),(1720,1445724207110955067),(1721,4612231011161266937911),(1722,206716306890825),(1723,8744603467186022228116),(1724,11363487116369768685587),(1725,1148537764499120311),(1726,103915929772194),(1727,1693419987257532469),(1728,873797844854939794),(1729,32946032777861764011687964),(1730,126455112474729),(1731,14295441555),(1732,264946674347497482404600463388),(1733,539799590273130441112164728978),(1734,6936804533563976655011),(1735,11806353092076256960537),(1736,1878069770600538172),(1737,631418940022373722775865499701),(1738,864791194214801465),(1739,136902688039081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x148c29080bf12d9 0xdfe1c0837e92db 0x2942630c5350a3d 0x10ec4ff4d998a0a) (w 0x5946234d9b8112 0xdb416388bc9b3b 0x6fc0b88d9b0806 0x4b46ce808b114e)) (q (w 0x27926cdc01b010a 0x366e0448d9b04ca 0x367646882dd18e9 0x31d26cdc2cf1b36) (w 0x238c6cd887505c2 0x1a0454d85011212 0x1dc1584d9b8d06 0x18fe31f8c489b3f))) (q (q (w 0x52e0a8814b0385 0xada0a8c3cf0d8d 0x1a22624c07702d6 0xf5416649eb93d6) (w 0x368e10882689b43 0x5aa6d2c9d31641 0x2bee57d80810056 0x369e14182fb1a81)) (q (w 0x1041ea8c510d8d 0x117c6c887909b53 0x31141994d91869e 0x17144f58d8e9b57) (w 0x1b9436249eb8a16 0x36be1a68b6e9b5b 0x2c3a6d8c25d1625 0x1c3a6d9c28305f6)))) (q (q (q (w 0x23c5ae473f8e7e 0x36de1dc83409b6b 0x244a1e1c3c31851 0xf340204c298236) (w 0xd7c1f94db98796 0x141428088509b77 0x265e04889969b7b 0x6fa59fc157167d)) (q (w 0xf5c0204dbf84ca 0x370e4a683329b83 0x312a6e2c3551a3a 0x1b1a6e3c3d507ae) (w 0x30b26e4cdc7132e 0xf5c3634dcb9906 0x3736122819a87af 0x2e525e4c2f31791))) (q (q (w 0x34ac5384b95815e 0x46c2874d2b8a0e 0x224020450f8232 0xada6e8c4471b9f) (w 0xa1c4f64dd382d2 0x191c3634dd58512 0x3766140871c9baf 0x16a263cc28518f1)) (q (w 0x1a1a0bbc1770c76 0x252a6edc2ef0b7a 0xf821d4c3a90756 0x41c1a243ab848a) (w 0x12346c14ddd8216 0x37864a782be9bbf 0x1aba6f1c48b0a95 0x14fc4844de592ee))))) (q (q (q (q (w 0x1a9c1b986e29bcf 0x165c33e4de98d5e 0x28b651686b89bd7 0x19f26f6c4b90a41) (w 0x161c48a4def8522 0xc446c64df1922e 0x245c31c89149be7 0x2ea26fbc6b71beb)) (q (w 0x2dec3414ba98616 0x379e6f388f296f7 0xbe41574df98d36 0x16a26fec37f1bf7) (w 0x13b43404dff8b0e 0x28661398a1889db 0xc2700c0e70191 0x37f403e8e0382ce))) (q (q (w 0x8b445e4dfd851a 0x381e04f88949c0b 0x382612482410bfd 0x229c64d8a8d177d) (w 0x382e43a8915122e 0x102706cd950d05 0x79c0ac4e0f87a6 0x384e414891a9c23)) (q (w 0x234270ac6e10d21 0xa446f54e1784ba 0x386e34589b69c33 0x3876468835f111d) (w 0x387e016802f071d 0x2422710cd9b11e5 0x20a434e4e2389fa 0x38060288e009c4b)))) (q (q (q (w 0x28c2713c2f9100d 0x24dc49e4e298506 0x22b416888d6927b 0x5e43b1493d927a) (w 0x38b6063800e9c57 0xac2717ce0109e9 0x1d40074e31861e 0x3a71ac4f51c67)) (q (w 0x38de020808f0882 0x38e644782d7114d 0x226271dc04f001d 0xaca71ec8b105ae) (w 0xd241994e3f8506 0x18244954e4184e6 0x229471588729257 0x22fa721c90b121a))) (q (q (w 0x381c43d4e458c5e 0x347243dc8c3125e 0x231c49888991256 0x24ae1398dc49187) (w 0x7ba498ca8d1935 0x21620efc24903be 0x148a0f7c8a705c6 0x11dc0204dc59c5e)) (q (w 0xb743414e078a42 0x391e4c1800e9c5f 0x1a42724c3770569 0x2e321fcc58107f2) (w 0x1b5c4d245818dae 0x393668f88749c97 0x23644918b9110f9 0xf8a727c8c5115e)))))) (q (q (q (q (q (w 0x1d3446843e3807e 0xd3c4424e51917a 0x2d540074e5386aa 0x25364a683309cab) (w 0x3a727c3491c9d 0xa0c7134ac99592 0x395e40988bc9c4f 0x38fa4f5c2f513d5)) (q (w 0xf41f14e5985f6 0x396e139842087c7 0x22dc47e84cf1111 0x19f45aa8cbc9cbb) (w 0x225e6a78896997b 0x2536729894d1579 0x22aa10ec1e50439 0xa147244d4f8c12))) (q (q (w 0x397e2c98ad29c93 0xac2730c1e50c05 0x2a4c4644e63861a 0x229c1cb88d09ccb) (w 0x15cc2904e67917a 0x371401e8ae29cd3 0x11547344e6b8a42 0x23041ce88d49cdb)) (q (w 0x39c631c8ac69cdf 0x22f25becb7d1179 0x39d64538e73875a 0x220273bcdf50d69) (w 0x23e249bc937127a 0x209c487885f09fe 0x39e65be86b8927b 0x10273dc05109e9)))) (q (q (q (w 0x39f6166800f0326 0x3a441caeb1105 0x303c007407380e6 0x1cc0184aeb8062) (w 0x2e40618aea80e7 0x30e061852895d7 0x7a62cd81e90bfd 0x226a607c355066d)) (q (w 0x366a73fc8b30746 0x3a0641f877313de 0x22f2741c2871bd5 0x5a41574e539ca6) (w 0x3a1e2c98cbc9d0b 0x22f44538d7311a1 0x3a2e01d865c9d13 0x197601d865d15d5))) (q (q (w 0x562746c1e9001d 0x2d5c4544e8f830e 0x22f2748c62f117e 0x55433e4e93984e) (w 0x22f44a988a682ab 0x180a74bc91d1d2b 0x242a74cc5fd0486 0x2d8445e4e9b8a7e)) (q (w 0x3a761cb88ca96c3 0x1a0a74fc59b1c75 0x41c29141ab8356 0x385e70b88749d43) (w 0x2ffc74ece9d1141 0x2ffe45b88a11196 0xc238cc0e90e31 0x8ac0ec4ea38172))))) (q (q (q (q (w 0x2092752c3370666 0x232a677c25d19de 0x3a9e429886f1782 0x80633782010cd1) (w 0x3aa619880fb016d 0x197601e865d0a45 0x3aae14182fb055d 0x1022756c07909e9)) (q (w 0x1ad20decc9f037a 0xe8c45944099d22 0x22fc1ce88d29d23 0x313662688c69d5f) (w 0x15f2758c053001d 0xca42914eb39abe 0x3ade304866a9d6b 0x1ae473786391d5d))) (q (q (w 0x3aee06e83f69d73 0x3af645a839d1191 0x235443c879d10b9 0x3afe4608929121a) (w 0x242c45d8e71119d 0x309c60d86b49ce3 0x3b0e5da8ac69d83 0x2bda762c0870081)) (q (w 0x28845634af782f2 0xc4c0404a218e9a 0x248a763c2b5055e 0x393c46c4e9b9d36) (w 0x3a6e74d88f49c9f 0x201a764cb551c65 0xbfc71f867d029a 0x2de44534e3f8506)))) (q (q (q (w 0x1d325bcc87511a2 0x380206ccaf701b2 0x2a444a94ecb807a 0x5e431782df075a) (w 0x224443288491102 0xeb47054a91899e 0x3b3e45e8ecd914e 0x2a464418a911179)) (q (w 0xc5c3484ed1923a 0x6660cc82cc9da7 0x3b5645e84cf111d 0x2f0c48b4ed7923a) (w 0x384670880409787 0x234276cc64b0081 0x2d745694edb8746 0x3b6e76d88a69dbb))) (q (q (w 0x2ea6142836d1751 0x19f276fcdeb001d 0xe8c7054ee1850a 0xd12705c8a711a2) (w 0xd7c5964ee383da 0x17a2773c8d31dcb 0xe8c4544ee98fe6 0x9c44534eeb91a6)) (q (w 0x3bbe149867c9ddb 0x3bc602080c50689 0x3b8a779c1530cf9 0xa4458c4ee38522) (w 0xcf619e86029633 0x21d277ac07f09e9 0x22aa77bc8a7152a 0x23ca77cc8d5143e))))))) (q (q (q (q (q (q (w 0x238277dc8e30a02 0x1a0454d8efd8a02 0x234450f88a69dff 0x3c0e40c89b11e03) (w 0x3c1645683a311ad 0x1aba77cca811df1 0x10bc4ba4f0786f6 0x3ae435a49758d5e)) (q (w 0x237428388f09d73 0x3bfe3408eff1e13 0x238c479850310b1 0xa440f083449e17) (w 0x3c3e4eb86809e1b 0x21d44718bc31211 0x21bc0bc88a09787 0x23c426688dc9e23))) (q (q (w 0x2d8e5b18c4c9e27 0x14a278aca4b111d 0x201a78bc041018a 0x1bec4944f19861a) (w 0xd0c12081f09e37 0x13f477e4f1d956a 0x11cc0204efd9e12 0x2c9e7048b269e13)) (q (w 0x148405f846d0061 0x288c35b446d8a46 0x33761498cdc9447 0xa441a2824b131d) (w 0x3c16782892e931f 0xcfa6dbc28b1b6d 0x3baa107c36f041e 0xdbe35c86b50c5e)))) (q (q (q (w 0x3c7e1aa82730661 0x19ba790c0bd0a45 0x1fb451e4f2384be 0x3c9e2538f259006) (w 0x36c2041c083001d 0x151c3854db1869e 0x2f2444e4f298a92 0x2eec3344bc990ce)) (q (w 0xbd44234bbb921a 0x143446e42f385e6 0x311a6decdbd10a6 0x1fbc51e4f2b811e) (w 0x3cbe3418f2d9042 0x39608080e5025d 0x1fbc3bb88211b35 0x33cc64947778fe2))) (q (q (w 0x34461058d109927 0x33c2798c0f90ae9 0x11c42504cf186ce 0x2d542cc85e08943) (w 0x1a7a799c2830cfa 0x206c4e9836319f2 0x1a7a67cc8250e02 0x252c4b3854506c6)) (q (w 0x39f279ac5530aaa 0x10ec21b85a5011e 0x1aba73ec2f90506 0x19042d34f37974e) (w 0x3cee037800e9e73 0x13d279ece6d09e5 0x5041994f3f80fa 0xef40204141866a))))) (q (q (q (q (w 0xe9464943358776 0x166c1488b729927 0x3d060f5804096e7 0x3d0e45f874d11a5) (w 0x10327a2c085001d 0x232a7a3c315025a 0x1a027a4c8c90a02 0xa141574f4b9e5a)) (q (w 0x29a27a6c37502d2 0x29a627884e900ce 0x1f1a7a7cce1001d 0x9cc44647c7851a) (w 0xba41f84f519176 0x1f1c2f04f538692 0x1a027abc3011eab 0x2a247774f598a0e))) (q (q (w 0x3bbe00480809513 0xd027adc1dd067d 0xa441a14f5d8482 0x2f7c6ec86e89ebf) (w 0x126024806a97bf 0x5a40b2846d1c8d 0x3d8605f80809bb3 0x32fa7b1c5050f5d)) (q (w 0x11642bc4f65886e 0x3ac07682b09ecf 0x1b7c7b385d281d7 0x3da62cd81589ecf) (w 0x3cd27b5c5430d35 0x33a435b83a50efa 0x20644e988051362 0x209a3bec81b1042)))) (q (q (q (w 0x1df43408e2f18ea 0x1df631789091236 0x323e17a82dd191d 0x2344317877d17a2) (w 0x24642da8f67122a 0x3d9e0f681588efb 0x13ca7b6c2d714b5 0x61c6df445588aa)) (q (w 0x100c1dd8e009b7f 0x994096801b0156 0x3dbc25180409edf 0x339c1b68ab5039e) (w 0x22c4538e950112 0xe54184855d0a22 0xada7b7c6b701fe 0x376455a89831ec2))) (q (q (w 0x3a6ecc30906da 0x3a5404784370f8e 0x1adc1ca8f6f1bb2 0x376618489150c5e) (w 0x1a047b0c50510b1 0x1dcc4f78d9b1edf 0x11544798dd9107e 0x9940204d9b8b6a)) (q (w 0xe540e784030946 0x256c35b8ce7187e 0x6ac40c83471362 0x15c04482710d06) (w 0x22c05588a71c72 0x144418a812d0036 0x1c4a6ecc88f0aba 0x58425387410c26)))))) (q (q (q (q (q (w 0x2c7c6738a97039e 0x1adc07f82ef04e2 0x10dc7ab4f718c5e 0x148c736856a9ee7) (w 0x9c40308f7111e6 0x1adc1ca8f73114e 0x20143f789b10bc6 0x208440c89d30eca)) (q (w 0x216417786831036 0x14446cd888f1bb2 0x18bc2ae81a30b6a 0x23ca030c91b122a) (w 0x16d422a8e211ec2 0x38e41778bcc88ab 0x11546cdc88f0ad7 0x20fc3b989ef0d02))) (q (q (w 0x16d403086b517a2 0x174c2ea89150c5e 0x13aa030c77d1232 0x360c06f894b18aa) (w 0x339c58f89530c26 0x229c68184fd0d3e 0x1ec04588f31bce 0x2ff414a862f07ca)) (q (w 0x2adc0de44559212 0x3dcc74a836d156a 0x1adc2aa839508aa 0x274c3f789b10d6a) (w 0x206c41088191376 0x24642e985d50b6a 0x18448486dd0efa 0x6f648d89150c5e)))) (q (q (q (w 0x2a6c413807b11e5 0x24642da81bd0d02 0x3c8a0dec0611212 0xe601c8b6f0ec2) (w 0xe46738f73114d 0x2ff435b8555072a 0x26c42f18b3d0d6a 0x208440c89d3100a)) (q (w 0xf940d185b51036 0x115648d89150c5e 0x209c3b0c08b1c71 0x223c22a86810d06) (w 0x174c2ea85b5037a 0x184484877d1232 0x6f63f2896c80c3 0xaba030c0611239))) (q (q (w 0x1b8c58244559eca 0x134c250477d80c2 0x33245d386a50943 0x1dc0948b388d4b) (w 0x1a9435747e5861e 0x25b2352c9591cda 0x49c0554b398056 0x6c357895900ee)) (q (w 0x3d3a6ecc3090706 0xe0c357895900e2 0xe0c15782b7050e 0x10dc54e800e80e3) (w 0x59401884990a4e 0x107465f452782d2 0xc2429382af0a42 0x1f943524527960e))))) (q (q (q (q (w 0x6e254eccc90dc6 0x14c6554e218db2 0x14144784f238a46 0x2a6c42b4f718a16) (w 0x158a7b9cf7110a6 0x25e4355456388e2 0x3dd633b8c0892f3 0x2df417a8f6311e5)) (q (w 0x2ce44688f3f10b2 0x1a963528b4b0fca 0x1f9673684a11bc9 0x22f43f2861b12d9) (w 0x20644d887e5958e 0x18bc71088d11afe 0x2ce648a86a5111e 0x1f9648a862f0fc9))) (q (q (w 0x1b6473684a11aa9 0x3a541268ad48943 0x25e41c3866b0256 0x1b64250860712b2) (w 0x20144d887e511a2 0xbbc34188211032 0x1a944478b3910b2 0xe1e48a862f0b6a)) (q (w 0x2df445382850599 0x234464d8a59072a 0x1d8c0b88e810943 0xc3c03d88f30eee) (w 0x35fa352ce210b6a 0x2344352888f1e5a 0x1282352c5b51c42 0x29640b888a705f6)))) (q (q (q (w 0x20643f789b10ec6 0x234417a86831042 0x1dde1c18bfa8943 0xbbc79744a18942) (w 0x1a9442c84a1111e 0x24542da8387122e 0x17546ec8a9c870f 0x37a2250c0610ba6)) (q (w 0x26c456388bd12f2 0x1b8c4688d7f1032 0x1a9648a862f1232 0x14823f2c4371e89) (w 0x128444786a50ac6 0x174c0308919070e 0x25b474a45638baa 0x1a0a54ec61b0116))) (q (q (w 0x2a7441f89ef0ec2 0x18bc2da84a10ac6 0x12860308919122a 0x1c429181650bcd) (w 0x1abc4ac830919c2 0x1c666486e30706 0xd44279842111e5 0x304452a8bfd0072)) (q (w 0x37a445e82730e6a 0x216417781a31cda 0x1c444786a507ca 0x208440288191362) (w 0x209c340881b0eca 0x174c1c389090942 0x18448c89150c5e 0x2b822b1c5b50baa)))))))) (q (q (q (q (q (q (q (w 0xe40fec35103fa 0x25b445e87351822 0x186c3358d09019e 0xf942b1860712b2) (w 0x1c444782ef0d4a 0x20643b288051362 0x2164340881b1042 0x68c2da84a1104e)) (q (w 0xe1c48489150c5e 0x17542e980611232 0x24641c3877c8073 0x1c62ea85d300c2) (w 0x12861c185270d5d 0x12840458e391e5d 0x18401c891700e2 0x245448c85d50ba6))) (q (q (w 0x209c7a540718b6a 0xe1c01c891700e2 0x17542da89151232 0x252a01cc0610ba6) (w 0x186319866108c2 0x3a01cc0391239 0xa945a9407180da 0x11867a08a14870f)) (q (w 0x3a250ce0109f1 0x229a293c3d116e6 0x158e43a88d115ee 0x14822eacf1511a1) (w 0x181c65145e78892 0x274c3bd8ce30662 0x11dc0de46a5869e 0x12862508522837b)))) (q (q (q (w 0x148c27c81091c01 0x3c445bb88a08ec3 0x404020477d916e 0x285621d85d28203) (w 0x1fcc34e8b5f15f1 0x1a7c48d4a9d93a6 0x193c750804095ab 0x1b9257ccae90d8e)) (q (w 0x99c2014ae995d2 0x285457c86e49673 0x4243634af98072 0xe457486c697f7) (w 0x328e32c86c695d3 0x34261848165056d 0x37e26aac7ed0b4d 0x18947098d551062))) (q (q (w 0x28542da8ae9122a 0x246c57c8df11e7a 0xca4094896495d3 0x2bb257cc5230af6) (w 0x23446b988a707ae 0x28542da86c7117a 0x2bb601c8ae90da6 0x16d402080911d11)) (q (w 0x2247064d738c9e 0x2bb26ecc0410122 0x2ba43698a151ae6 0x11742904aed8072) (w 0x37c448a881b153a 0x11641ea8af8953b 0x1b4c2da80391bb2 0xd3c46844598072))))) (q (q (q (q (w 0x2be64e98e25117a 0x18942da85a70fd6 0x37c448a84590d8e 0xe42e986d3153a) (w 0x2ba450a8aed1c26 0xd240d544599236 0x2a7669c86c4942b 0x2a7401c84590d81)) (q (w 0x2d7a22cc03908b2 0x14c2914ae98b0e 0x2bb63698cc680a7 0x2d7e01e803b0cb1) (w 0x2baa69cce1f08f9 0x148405c847112b2 0x2bae2918dc519c2 0x3aaa6b9c9571a6d))) (q (q (w 0x301c3aa4dd982d2 0x2d54029800e8eab 0x22c49b8c07886e 0x16d434086831ee6) (w 0x35cc363493795d6 0x39044684aeb8072 0x399c29180ad111e 0x206c3bd8aeb117a)) (q (w 0x301c22c85d3126e 0xba446849378ba6 0x1b02603c88f15d7 0x116401c89370d9a) (w 0x35ce2d38914926f 0x311c6fcc08d0081 0x1547508caa988f 0x17dc2f8867d0d5e)))) (q (q (q (w 0x24dc22c85230a42 0x14942f88ca080ab 0x3014326864f0202 0xe402a86cb0afa) (w 0x42c363405588b2 0x14961ea86c68203 0xca47918b070d5d 0x116401c85230202)) (q (w 0xe5c533445980aa 0xb421b847c8be3 0x12ec29085230652 0x15422c85d30a42) (w 0x338c1cb8dc280ab 0x246222cc279069e 0x3224291405580aa 0x1b34362493799c2))) (q (q (w 0x19e6380867894cf 0x22f2644cdf51239 0x166471d4cab84f2 0xa0c71f8dc38cfa) (w 0x1b445194e2196aa 0x21bc6d888ca9467 0x35a66b4869a9d03 0xad2788c4710a41)) (q (w 0x92c13682110426 0x17dc2fd8f1907b6 0x1484623819d1c76 0x3d947108b550cfa) (w 0x175c02a84370876 0x17ee71d880687b7 0x17ec2cd8d391c35 0x353433e86d10d16)))))) (q (q (q (q (q (w 0x3d94290843b086e 0x179a2fdc0550bae 0x1542fd8c478ba2 0x24473e88d08bf7) (w 0xf6c7098ecd1aa6 0x17ec48e85b50bae 0x24743178055188e 0x17ee48d85fb117a)) (q (w 0x34e6259849509a9 0x2b625bccb791179 0x18bc48e4e1b861a 0x3c5662380549d9b) (w 0x682745c03d1d15 0x17ec76b4f19848a 0xf543364f239e2a 0x3534020800f0d16))) (q (q (w 0x23c048843b086e 0x19b679180550bce 0x2de4727ce4f1189 0x17446a686d1112e) (w 0x154791866d0bce 0x2c5c74045fb8bf6 0xb4c175884a8cdb 0x17ee2fd8914962f)) (q (w 0x3a0623e802d1d69 0xf6c290841d0972 0x133c48e43db9e2a 0xf6e1ed8ed69d6b) (w 0x27e25facbb517e9 0x23cc4848859073a 0x234445e888f123a 0x15462383da9e2b)))) (q (q (q (w 0x1b2454e8ade87b7 0x1561ed85fb00aa 0x1a3a1edc9f910b1 0xc5c70245fb80aa) (w 0x1dbc3ce4a9d861a 0x21bc42988cb0efa 0x1dbe47d88fd1d3a 0x216c7a18c8308bd)) (q (w 0x249448588d31d5e 0x1a3222fc8bf1246 0xc6c78a477d80aa 0x3c8e1398a788f3b) (w 0x202796c31b0d25 0x272a797c05101ce 0x15434949cb872a 0x3d2e1688c529e83))) (q (q (w 0x1940d7c1af0df5 0x2bdc4234f6385ce 0x1dcc3808c951096 0x23443a68831106e) (w 0x36443f4c958a7e 0x14fc64a88db1162 0x220c62988a881b3 0x117c4e9808b0626)) (q (w 0x249474d8eaf1e86 0x1dba22fc2cf1246 0xbfc188831301b2 0x1e7476b40d9859e) (w 0x2a7448488bd01b2 0x3d0454e845f1236 0x223c791885881b3 0x117e48488bd11a2))))) (q (q (q (q (w 0x2454045831b16f1 0x117e479845f1e82 0xc443b7cb791229 0x246c22f8f4105fe) (w 0x117c36885fa88bf 0xd5452445fb81b2 0x2ddc0bc8865108e 0x1d9c3b98915114e)) (q (w 0x22f444188131062 0xc5c18c88f31bce 0x28cc2fd82cf061a 0x117c36886c5072a) (w 0x213a06cc91b01b2 0x4ba22fc2d105aa 0x9cc7b145fb8206 0xbfc347479d869e))) (q (q (w 0x1a5e36d86969027 0x502367c6cf1a99 0x148c3ac821f015a 0x1c4c3bd865d0082) (w 0x20f467089571e22 0x181c41486090c2a 0x354c56385490a8e 0x24747668b7d1442)) (q (w 0x245447988d1069e 0x50606c86cf117a 0x1a5418183171da1 0x50436d869717c2) (w 0x246c06c80550d9e 0x213c1cb884a81b3 0x19763a7880a8283 0x1a5622f82db1091)))) (q (q (q (w 0x1ba234bc39d0f39 0x16ec436479d80b6 0x15468a480b8b72 0x2926364868c9163) (w 0x3c5254ec0d900aa 0x3643be86d50dae 0x3cb47024b79953a 0x1b5454e805516f2)) (q (w 0x1a4a3bec0d90efa 0x12643104a9d8626 0x325636a868c96f3 0x33346a28a4508b5) (w 0x1df42f386930a42 0x36606c8055192a 0x37fa3bec0451d49 0x252a31dc63b02fe))) (q (q (w 0x31fc2d44ccd8c62 0x5ec2d44c7f8c66 0x44c2b8417b8c66 0x252c0bd86e89d37) (w 0x38a20bdc9670e16 0xf9434a4e2985f2 0x2d8e1938b628d2b 0x1b02656c2ed1959)) (q (w 0xa1c6f94ea58da6 0x303e1398c0e9be7 0x3542293c64f0a4d 0x9cc6914d5184e2) (w 0x35ee1e78d7a9a47 0x376a64cc4ff1931 0x161c0bb4ddb8a1a 0x38461488e1082ef))))))) (q (q (q (q (q (q (w 0x2b1204fc295013d 0x7b41124ac5850a 0x35be0158d6e844b 0x3c72695c5c31a55) (w 0xb745174eaf850a 0x2536139894c945f 0x3182768c6470d81 0x16ec7154c6189b2)) (q (w 0x89614882249c57 0x5121c0c3811add 0xa544a641458daa 0x35be0488da8929b) (w 0x3812667c665199d 0x19c2754da98d62 0x19c2a084ea9e23 0x3c8e31388f69e3b))) (q (q (w 0xd247a0cb9110e9 0x1b0e1e386c29e87 0x3d8e46881a510b1 0x2c7205ec0bd01e1) (w 0x3dce26780f1862e 0x332258ec3111639 0x8e40d04f778d92 0x2e220d0c1c9038a)) (q (w 0x18945b94b8984f2 0x3de635c86b5072a 0x149c2cc84790c09 0x3c5a293c64f03d6) (w 0x17447964f1788f2 0xec78b8e469ef7 0x318a7bec0c51dc6 0x31e2938293018e)))) (q (q (q (w 0x149e4c68f7d0082 0x19aa631c3d31ef9 0x189c43c4f7f84aa 0x15d2334cadd0cd2) (w 0x45c2b84f818226 0xfda7c1c541022f 0x1b127c2c66b0f2a 0x32cc3374f8787a6)) (q (w 0x3e2e14582cc9f13 0xfd27c4c4cd1f11 0x7c27c6c39f04aa 0x16e46374f8f9706) (w 0x197632e81b298df 0x247443a85bb1c15 0x34ec4714e0b922a 0x34ee48a89091236))) (q (q (w 0x2c4a236c46d001d 0x245c2dd825d0c4e 0x245446888751236 0x9e013869e9f23) (w 0x17827c9c8051505 0xa2c56d8b530b36 0x25e64bc86a69f2b 0x5ba7cbc5d10d19)) (q (w 0x37bc0074217842e 0x391a6f7c98319c2 0x37be6f785990b36 0x311e18d8c470d25) (w 0x223c52dc2d114b5 0xb644324f998746 0x22c7054f9b85a2 0x1ada623cdef188e))))) (q (q (q (q (w 0x245448b8a3d151a 0x24c64988a3c951b 0x3c3e383951519 0x350251ecdf5083e) (w 0x2472546c28b0796 0xc1434985b5147a 0x9b251ecadb1bde 0x36e44c7833f0426)) (q (w 0x54c0ab85e70876 0x2b6c145841f001e 0x84e6f78655147a 0x84c136c9650a45) (w 0x84e6f78a89188e 0x239251ecd3b11e5 0x202e40588770b8e 0x1a4a109c21301b1))) (q (q (w 0x2342544c2ff0bae 0x296c4444c479f32 0x311c4534d3b9196 0x214c16d88a0988f) (w 0x1cf40b04d419196 0x1396272829c9f33 0x215c44683490349 0x69645d88f1119e)) (q (w 0x3a461608c971d21 0x29e27cecf7b1e29 0x14244294a7984e2 0x13fc4284f9f89f6) (w 0x10aa7cfcf9f11ba 0x223a7d0c0290f42 0x29e6453885914f2 0x23425b2c29116c9)))) (q (q (q (w 0x107c2ce4a7994f2 0x5e41b48a949f47 0x3e9e5b28f2a9f4b 0x21ca7aecf5d0685) (w 0x22ec46788a515ee 0x3eae29f8e509f53 0x34d27d6c17910d5 0x107c0074faf8dae)) (q (w 0x3e2c0478adb02a6 0x107e10983b90606 0x84c36b8b8d04d9 0x2d947234f8b883e) (w 0x28f47d8c5e7086e 0x54c4c74f8b9f16 0xcfc348867d0802 0x3c1dd81e70522))) (q (q (w 0x10dc02980410caa 0x9b418c80890876 0x3e2c7d8841f0426 0xb4015862280a7) (w 0x14e02980d882a7 0x2b7c3628f871325 0x255c51e441f8d92 0xf4c7be8b5e931f)) (q (w 0x28f27bec03d130a 0x107c7be8041018e 0x107c4c7805301b2 0x116a20fc05301b2) (w 0x365c694801d0d16 0x384c7c8401d8116 0x740498f7b131f 0xa443008d43068e)))))) (q (q (q (q (q (w 0x1b1c4c18c51001e 0x3df402083d1018e 0x10dc6a686c91a8e 0x3645e3841f0876) (w 0xb44013401d80a6 0x3e41f9405384e2 0x107e1388d2081b3 0x2f6451ec5d70d19)) (q (w 0x79c0ee846c98a3 0x9c44d1446d9306 0x2244773891e9a43 0x351e36a891a9a87) (w 0x17a2773c5bb1505 0x8dc19f4f878b0e 0x3e4620f88589f17 0x1b6c5c6876d04d9))) (q (q (w 0x2162109c01d0426 0x1b3c1094b8d80ca 0x12f42d9401d803a 0x245c314891c8427) (w 0x6540a78ef09f63 0x31644894ef18b66 0x3bb6776888e98b3 0x2d7433e829113d9)) (q (w 0x747dac9831f67 0x3ee658c800e9f6f 0x14827ddc6d713b1 0x264c2d94ca7994e) (w 0x7841a1499393fe 0x3efe08589929f7b 0x72229c4530af5 0x8e42d94fc1888e)))) (q (q (q (w 0x3e3c1a24fc3847a 0x2ace55986b49f1f 0x35827e2c77314b5 0x194c7784fc787a2) (w 0x165c1488041131a 0x3f2618987fa9de3 0x2c3a57dcafb100d 0x3f2e0c883051ad6)) (q (w 0x22c2663c6d1198d 0x331c02048b1978e 0x281436888b11986 0x1b12458c6d11162) (w 0x31c2124c6c10492 0xc447a64fcd8fd2 0x225c3b78e4e9f9f 0x393e73686928edf))) (q (q (w 0x1dbc4a0c3131282 0xc6c6a688b10d92 0x1dbe13680550d26 0x1042cc864d0379) (w 0x16647164e479c8e 0x193423b81bd0a52 0x1fa63f48ee6837b 0x3dec736ce1d131d)) (q (w 0xd7c0294fd19282 0x31c5b28e4680a7 0x179c7e8826c9c8f 0x1b244588f7d1c8e) (w 0x1b2448d876f1a9a 0xb94423476f9a9a 0x28d4736891a9c8f 0x365c69b8d6f16e2))))) (q (q (q (q (w 0x1dbc2f3843b1e56 0x1dbe4588d4d0d92 0x1b1a458c28d1bd5 0x46c42c4d5b9ab6) (w 0x3df603a8b5c9adf 0x2d6a7e8c11907e5 0x1d45adc67d1bd6 0x3a152c2a51fa7)) (q (w 0x31c14981bd1e2e 0x1dba0dec97d16ca 0x3a0429042939f6a 0x375c0858dc49d03) (w 0x111c22282931d02 0xdc419f42938ede 0x223453888868edf 0x3c5e17088a69b8b))) (q (q (w 0x1d843634fb590ea 0x3f5e3658b049fab 0x1b927eccce311a1 0x12827edc6c1078e) (w 0x148401f803b15c6 0x2dfe5bf81aa8943 0x375a7eec5c311c5 0x3c2476e47618ec2)) (q (w 0x14847e38983018a 0x16c47ea4edd8a46 0x16c629085731dba 0x3f1c4c28ded0081) (w 0x329c0628ef09bdb 0x37b432889830a46 0x128402045b18b62 0x12862d884471ab6)))) (q (q (q (w 0x128432884451d01 0x261462544a18b62 0x39a43b045b19f8e 0x38920dec4a1037a) (w 0x1d8640d84a193a6 0x32ca390cb070e41 0x6f42f34ca78226 0x37b63138914837b)) (q (w 0x1a022dec5bd11c5 0x252649a8e131292 0x2e2a5fdcb5f17f5 0x1c5c3bf4e698d9a) (w 0x3bc630d8f069dbb 0x30e00785f70185 0x19f22fbcaff0d5d 0x2e9c6bb415782ae))) (q (q (w 0x10ec5714d779e6e 0x14840de84f31e0f 0x3f5610484029e13 0x3d6a236c46d14c1) (w 0x11e47464a6187a2 0xb401588110c46 0xec06380c89d1b 0x3f6e7ed86c69eb7)) (q (w 0x3f861498fdf8c9e 0x3260188ef10191 0x3c240648ead16d1 0x148c27981bd0862) (w 0x102064c523020e 0x32478482931fbe 0xa4e75185228193 0xac77a80890191))))))))) (q (q (q (q (q (q (q (q (w 0x13cc21880c90526 0x3267848957037a 0x22ec4268a5f1165 0x385c3f088d08527) (w 0x1f86484885910ea 0x3260648e7b0a45 0x6f4279842d1caa 0x2f44ac4a5f9e12)) (q (w 0x3cdc5d38d870266 0x2449b80751cd2 0x32452f8f091fc2 0x2f60de84f30862) (w 0x297c05e808d1c0d 0x166c746408d9e12 0xec3278f5b001e 0x3260838040817b))) (q (q (w 0x3f5c4ab8ce1017a 0x39ec784808d0a46 0xf44786408d8a46 0x4ce5548e50817b) (w 0x148a0dec01b0385 0x361434141c3818a 0x375c2c98992926f 0x6aa52fc03b007e)) (q (w 0x170c4724aa99dda 0x1c843534d878b6e 0x3bb45bf47218d56 0x2344794b7f911e) (w 0x2f961748be49c0f 0xdfc10d80ed0721 0x3b6202840b06e2 0x344a1c8c6cd0d85)))) (q (q (q (w 0x1074290440b869e 0x39567908d6c9a27 0xd2c4b34e7b8b26 0x259c1a583f09d1b) (w 0x7d41974ea39966 0x3e22778c34b07e2 0xb744684f099702 0x1a14790c8a71e1b)) (q (w 0x3eae7d589089eb7 0x169a7ebcfc71229 0x20843f785b71be2 0x18947e388f31532) (w 0x2340638fd70d8e 0x3a02063c90907a2 0x31c54cc03f1a26 0x20843f78aa49a27))) (q (q (w 0x3f7e55289149faf 0x1d642b7853d0e25 0x30ec5b781d9094e 0x223c1a48c0d065e) (w 0x23cc4688ef11212 0x20143bd8efd117a 0x1c0441187df1042 0x24e477f881b104a)) (q (w 0x2d54291826f015a 0x181c09a843f0cfa 0x16d473d800f019e 0x9046708d6d0bfe) (w 0x35842c98a5f072a 0x176c063821f011a 0x344c32785250722 0x1b1c1208e54819f))))) (q (q (q (q (w 0x17cc290421f8c9e 0x129e06388bc865f 0x1a0c40c895b0f89 0x19f45aa826f1272) (w 0xe5429283910b36 0x29da137c64f0d8e 0x17ce45288cf05ba 0x2140088bd71095)) (q (w 0x20644ad8a7708b6 0x4634088230e56 0x460088f371271 0x9e479b89390581) (w 0x256c2f98011113a 0x4602a86811032 0x141427e808510ad 0x11c452285e70022))) (q (q (w 0x87c19781df1a8a 0x381c046826f1e9e 0x33c49a86c7072a 0x344c1c8864f0a4a) (w 0x36aa008c4a7018e 0x447ed40c7869e 0x31a008cd130c9e 0x388c47940c78ef6)) (q (w 0x460088918819f 0x440468fb71531 0x148c015832883bf 0x382430284990c46) (w 0x90456f81df0b26 0x747db8d610ca6 0x2462008c08d0022 0x278c43a41df9fba)))) (q (q (q (w 0x9062148968843f 0x84e2cb818b0425 0x19aa137c11b10a1 0x25a212cc60d04b2) (w 0x56c0d943298c5a 0xcbe6058ea28367 0xe4612d860d0cd5 0x201a253c20b03e1)) (q (w 0x2dc19b45f38b2e 0x278e00880408f8b 0x66a522cdc11bad 0x3ca4667419b829e) (w 0x70c02046658cca 0x383c7dc4a778022 0x7941bd8cdd12c2 0x19624b0c96d0c36))) (q (q (w 0x3a0400886c7088a 0x44020810b14ee 0x1040858dd692db 0x242a53bc01112da) (w 0x29dc2f34bd79f52 0x234473383da999f 0x220c45e81a5111e 0x32f45aa80c287b7)) (q (w 0x1d941ed88f28187 0x2240618e0d1036 0x25840208ccf086e 0x2343638a670022) (w 0x24453b896d126a 0x252a061c0110082 0x42c061432f865e 0x36b2061c0110082)))))) (q (q (q (q (q (w 0x4402080c30216 0x19943ce84ea87b7 0x16242c58de710b2 0x169c48d88bd0ce6) (w 0x245441087ef1376 0x23cc340881b13a6 0x2243638625126a 0x318c53b83db0792)) (q (w 0x23406180110082 0x13f442b40c392da 0x2240618f7110a6 0x30e0088041011a) (w 0x30a1e4cd3b1141 0x3f7c48b43db888e 0x1a04339c8210fde 0xf6c49a808d1dfa))) (q (q (w 0x30c4ab80c30876 0xf6e7e68a948187 0x278a061c0c31231 0x30c00e86c9140a) (w 0x1b24362810b011a 0x44625479d8186 0x258604680c3003a 0x384c45384591235)) (q (w 0x19b447d445991a2 0x25b62e68a7a8cdb 0x3edc45e8c4508b1 0x30c4b0879d198e) (w 0x25846ad8997011a 0x116604680c3003a 0x441ec89571489 0x1b043688dd71f6e)))) (q (q (q (w 0x23400e84590c8e 0x1b2c48d40118186 0xd1c23640c38022 0x3f5c71743d9965a) (w 0x22bc49188d90b6e 0x6f443b44599252 0x203c472815b0b6a 0x27bc2808aa31c5e)) (q (w 0x20c45a3885b0ece 0x350c1af82710842 0x6f646982dd1122 0x20c44f789351c5d) (w 0x234c0de828507b2 0x91c11e88f51152 0xf4422c86090d8e 0x1b4c365808d1f8e))) (q (q (w 0xa1449c408d8022 0x274c41083d9128a 0x16dc55287eb0fde 0x1b2c7e38459011a) (w 0x38ba046c0110da6 0x37c40dec5a7135a 0x22ac46a891f0b6e 0x3f1c3638625011a)) (q (w 0x2a6400886d307a2 0x27bc49a8682811b 0x25121e8c3d91062 0x246c1e8891f0ec2) (w 0x91c69482cf0516 0x149412181fb068e 0x1b2c04683d51ac2 0x92448c8a990022))))) (q (q (q (q (w 0x7ee3098c3c811b 0xf4643582f7109d 0xf666d9843d1a6d 0x32629184470191) (w 0x2fec020843b0bcd 0x23604685230192 0x102064c3cf0d89 0x16d42d9443d95da)) (q (w 0x206c57a8e2f02e2 0x191c45e86a50ee2 0x30c6eb83950b26 0x149c4688cab05ba) (w 0x23445380110da6 0x22fc2db8e888187 0x11b613c85f088b3 0xb7449188c5128a))) (q (q (w 0x1b2c29384590be3 0x1dc222cc0110da6 0x9e41cb8a6d018e 0x149c16e85f108b2) (w 0x3602063c0110d96 0x24e46ca81c1010a 0x31c46841c1859e 0x2512063c0110da6)) (q (w 0x1e4440d8bc90382 0x148c0f48eb08383 0x7044e98ce30c0e 0x1b1c1ca89ff0476) (w 0xd3c75080410c9e 0x22bc44e889b1152 0x1542908479018e 0x4436986cb0a4e)))) (q (q (q (w 0x1492061c08d0186 0x30c51c80c78c9e 0x30e0468957011a 0x30c362824915e1) (w 0x246404680c31a7a 0x30e16d885e811b 0x7064688db110e9 0x4600886cf0119)) (q (w 0x20fc16e89ef1841 0x7a6008891c811b 0x38ba124c0f70581 0x220222cc3a3136a) (w 0xfc2293c89b1a3a 0x17c61af825d18ce 0x1f4352c2190061 0x1e7614282b10ffa))) (q (q (w 0xb640bc87491529 0x11c06f895e8e93 0x2316595891a8ffb 0x7160b281890389) (w 0x71a491cb2b0d3d 0xe20c7c18f04ca 0x36fc4f240398022 0x249a132c00f02ca)) (q (w 0x9923b1c9210ec6 0x21418a801b086e 0x136448042658112 0x24e67d88e969253) (w 0x255e2c985cd1f95 0x6ba347c5cd0d1d 0x163c3d641af86be 0x2384281885692bf))))))) (q (q (q (q (q (q (w 0x14ac48449619f3e 0x45a4cbc8f31202 0x359c27a41178a62 0x278e01e8a12935b) (w 0x291627989ff935a 0x1a445ec85cd060a 0x13d2533cf970d1a 0xb477a49c7938e)) (q (w 0x17344ff808f1766 0x343c1ef4a6d8ba2 0x3c24f803f0f8e 0xf7e5d984171426) (w 0xf7a509ce850061 0x1a2c2e6808f0122 0x299c36486d70ba2 0x17342e889ff14da))) (q (q (w 0xa447de43df89e6 0x29b61d188a693ff 0x29de0178bb309e5 0x20fc2d38eeb0d6d) (w 0x37d43ba87730fde 0x17da53dcdf1188e 0x29ec48e45f796ca 0x127c217800f0bee)) (q (w 0x13d403c806f0062 0x1b5c3648a7709e6 0xf7c03d808b0b6a 0x3bd2037ca670b9a) (w 0x166c58343df9a36 0x1ada2fbc6af0cfa 0x17da53bcb0b1cfe 0x359c01d826b0296)))) (q (q (q (w 0x13d468d8cb71c76 0x1b5c22b83df0056 0xc14522842d14ce 0x1bc79689b90d26) (w 0x346c03f414b89e6 0x13d420b8433005a 0x10fc4dc807f89e6 0x1be0378f2d0296)) (q (w 0x52e3c987731d21 0x287c1d18fc5107d 0x121c06a8d8284d7 0xd021efc69b0d3e) (w 0x342a1c9cb830726 0x18c42d64457831a 0xd3c35045f782f2 0x236429a88ca94cf))) (q (q (w 0x2a6629a88f294f7 0x39fa551cc731235 0x3192576cc4d16c6 0x2bc61a1833f0212) (w 0x1d627a80751dbd 0x201e403804f15f5 0x3b82500ca0119f9 0xd347464af58b26)) (q (w 0x2cae0e9833095f7 0x2402564cb531591 0x2e0e48e8b638022 0x113a5e4c31310b1) (w 0x30f63ed87a38f46 0x1334009811b0aee 0x3541fb4c458b72 0x12ac23440d58232))))) (q (q (q (q (w 0x114630865f0957 0xc247a640038006 0x275e4eb8682988f 0x2a6a626c6db01e1) (w 0x2b3c49f4abf957e 0x17d459f4acf8c5e 0x392449983431eba 0x2dd259fc67b06ee)) (q (w 0x36d47e54c639ae2 0x2a4a633c5cd0506 0x65c4034cab8a9e 0xa0c1868cb7946a) (w 0x331e03184ea997b 0x153c0098c3d1761 0x247442c8875099a 0x3e7c4b68a3711c6))) (q (q (w 0x30f62958a251726 0x1eb2667c2dd1841 0x35b266ec6ef0b16 0x6ba685c02b03ca) (w 0x6be1d182d104e2 0x26fe29584d9137d 0x16b2689c2e90df5 0x5e469946418c82)) (q (w 0xd9434e4d1b85c2 0xe2435446118c22 0x34ce2a78c268713 0x34ee08d85090aed) (w 0x1b443618d3d15dd 0x351668882ae9a87 0x24726adcd8b19a5 0xde46ad4d618d92)))) (q (q (q (w 0x32c7574d5b850a 0xa1433e85990112 0x1dc6658fb7001e 0xa1418982b100da) (w 0x360662b8d109ae3 0x356c0a4820b1ae1 0xabc6658fb700ee 0xde418982b100da)) (q (w 0xde4355420b850a 0x19f45ae8e0a9997 0x186c7e7879d05fe 0x1b5c1428379005e) (w 0x35c66878ccb0d92 0x256224fc49f09e5 0x127c3104d8b9e7e 0x35c66b88d0f1b16))) (q (q (w 0xf84302803f08f5 0x534084802d160e 0xd0c5788d5b001a 0x864688816b19a6) (w 0x19f20a6c28506f2 0x3b1c016802b167e 0xde418882ff029a 0x343c36486d7050a)) (q (w 0xb66658d711f6e 0x2c1c1a185f50cf9 0xb415880811e5e 0xa141bc8d0f1ae2) (w 0x2064c1802d8416 0x1f5a0a6c2ff0561 0xbc6bb420b8e06 0x241428379194a)))))) (q (q (q (q (q (w 0xb6016804f005a 0x2702027c03f07c1 0x3d8c4794703861a 0x14bc6b449838692) (w 0x17342674af1899a 0x1ad411986b8967f 0x2eae26c8baa8467 0x153c59a8233098d)) (q (w 0x270e4e18b56898f 0x330a652c20904d1 0x10fc51b4cc38da6 0x101a504ca091ab7) (w 0x24126b8c6d9138a 0x284a6bbc8f90a6a 0x284e1848b6d06fe 0x1a126c5c5a51b65))) (q (q (w 0xa244f64dab83de 0xc241588d090513 0x19f42ca8e3a9b6b 0xe0c18489b71462) (w 0xe0c18489b70512 0x23e0478b5a8513 0x2d6e40c89b11271 0x264a1e1c3c31b65)) (q (w 0x1a02082c10507c6 0xef419f43e383be 0x370629a89009b7f 0x3632703cf130add) (w 0x1b4222800f050e 0x2422036c3091b6a 0x2d5a5edc91d17b6 0x140c4744b578a9e)))) (q (q (q (w 0x10fc6de885f11f2 0x36d610c816a9b1b 0x196a6dece170cdd 0x16ca707cb67097a) (w 0x6562cb819516ce 0x2c825b3c58917a5 0x1ada4aec52f12ba 0x3d7a5e9c643075e)) (q (w 0x16c63d4e4983da 0x31cc2748ced00c6 0x4c263dc4d90a06 0x282c63940eb81d6) (w 0x155476e41319aba 0x39ee2a78ab09cab 0x34ea73fc54f1211 0x22144438e81899a))) (q (q (w 0x2b9a742c849111a 0x1ee47324e8d940a 0x1ee65d189bb0fb2 0xd0c19f810907c1) (w 0x399654988e287c3 0x3a864218e918fbe 0x238c751cbb71229 0x2a8c6988c769d8f)) (q (w 0x1f6c3ec87bb13a6 0x381e70388f09a63 0xd021e5c3cb18d1 0x38846b34c698bba) (w 0x3b7e4b283429dbb 0x34440f68dc30569 0x370e14282ff1dbe 0xcfc1a181091db9))))) (q (q (q (q (w 0x370c15782b11a22 0x126423d4dc3850a 0x180a76ec5ff0c0a 0xd0a76fc5ff0976) (w 0xf40274ef1850a 0x34166e08d04809f 0x3cb226ec4dd1d01 0x20e45634ef58b9a)) (q (w 0x8ec1344eff98e2 0x367a203c407081a 0x181c2f44d9f8626 0x31c62e38c709e53) (w 0x3cde03b82fd0561 0x3bfa137c26f1191 0x34fc5724f4d8b8e 0x1b643564ae59a7a))) (q (q (w 0x15ba69fc3830d5b 0xcba088c5710222 0x1e4c5388a570c16 0xe5c3ba8773100a) (w 0x46c16d84dc865f 0x1bfe37f8e8089bb 0xe746998bb50bbd 0xe6c1a58dae8bbf)) (q (w 0x3e2c1344a578732 0x82419f42698516 0x826145840304d2 0x97444385c71b89) (w 0x2ed618882b084d3 0x24046d7c4d911e5 0x24546448ef69b8b 0x11962328d889e9f)))) (q (q (q (w 0x22426c4c6c91d19 0x216c481890b173e 0x35866b08f96973f 0x117e34a845f1109) (w 0x21844888e8111d5 0x2e8c427469591b2 0x211a430c8cb119e 0x19a2475cb49185a)) (q (w 0x219202ecee700ba 0x21aa334c88505e2 0x19a633482eb05ce 0x19a44278e471091) (w 0x18541b08bca8cd3 0x2f2e64486b49693 0x3202644cba310b1 0x9042284c81875a))) (q (q (w 0x1b24768445184a6 0x156431b811e9c8f 0x279c35b83f51816 0x20dc4d88701143e) (w 0x298a08fc3a31056 0x9140cf4a1f8c5e 0x219432b8892848b 0x1a3e18d868e94c7)) (q (w 0x148c2ee80a71c9d 0x39ac27a808109e6 0x10742d1408189e6 0x302e7db8e048b47) (w 0x1f822d1c4990b45 0x32fc33e4e4f8e02 0x250e18889429cd7 0x1aac4e289910a41)))))))) (q (q (q (q (q (q (q (w 0x3edc78a49918dae 0x2c1436a80110102 0xc1462b4f5f9322 0x3ec477f88749ee3) (w 0x238c51b88d11212 0x10fc77fc8bd123a 0x440408fb7003a 0x33444c88b050daa)) (q (w 0x3d7e040801d1ebe 0x38127c5c43f0039 0x447db8fc91ef6 0x3bd477f8081003a) (w 0x3edc7af8581003a 0x1c8277fc0110102 0x1b543488a250632 0x2047db8f5f1dfe))) (q (q (w 0x3bfe3ca8c708103 0x7c0498305038d 0x3c0c585cd087e 0x196c11e803b003a) (w 0x3c109818b0b66 0x745ae85cd0022 0x84c00689ec8427 0x63c6fc4213803a)) (q (w 0x742e68bbd003e 0x63e1098fc1062e 0x23447d88d531179 0x447db891b123a) (w 0x63e0c780811c26 0x1ecc521821102d9 0x2ef4458801f02db 0x72108c5cd060a)))) (q (q (q (w 0x22720c7c18f1dea 0x117c425888105ce 0x1734182816c8427 0x8f62a186ec82db) (w 0x1a3434983170dc1 0xc6c1888b6888bf 0x63c79e818f0d26 0x242c62d89128cb7)) (q (w 0x1ece037845e8ddb 0xbfc1418c67196d 0x6be5fb81ae93db 0x20ea042c0851f65) (w 0x32c42fe483b8716 0x14bc73d4a43902a 0x290e2b98a4296bb 0x316e1d98b370d79))) (q (q (w 0x32de33b84fd09d5 0x39526a9c12d0af5 0x154c4e989b10e6a 0x24fc567881b1032) (w 0x215c2a78854927f 0x242c12e85de9bf3 0x240c43b885b11a6 0x364447845df917e)) (q (w 0x23bc45b88531196 0xb7c44e487791f6 0x20be417884f10d6 0x233a477c3971b21) (w 0x2322642c873190a 0x29c272aca731506 0x25844784e7b92e2 0x136446549619f3e))))) (q (q (q (q (w 0x37e45494f5f919a 0x39126fcc85110ae 0x335a722c6b51d82 0x240c47f88df0c5e) (w 0x37e66fc886299af 0x2b2a66bccd7120d 0x14ce26c85330852 0x22fa74dc52b1d35)) (q (w 0x216c4698d931cb6 0x364e448892111ea 0x19b2466ca7b1199 0x19b647a88b71e46) (w 0x24a45bcc670421 0x2406540938012 0x2600480cc9cb7 0x3a005c00b0195))) (q (q (w 0x14400740438086 0x3e05d800e80a3 0xf2a05dc4390fa5 0x446bd40cb8516) (w 0xf2e1418f36819b 0x3e0a143c2871285 0x141c50b443989fe 0x14ce28085329287)) (q (w 0x2afa0d2cf510349 0xb942f84a178a7e 0xf8e33f83e28be3 0x260a55fc6991cd9) (w 0x138c61e498387ca 0x35ee34c898e987b 0x1a6a228c50308a1 0x1352289cae90a26)))) (q (q (q (w 0xea459544b5896a 0x9e437786eb0e36 0x39b62c785e89657 0x3b062aa80f90ae1) (w 0x18dc791c3a50d6d 0x190e3218f229e6f 0x3c8e2a480631391 0xc05a803508d1)) (q (w 0xd626c851d0a36 0x10f27a8c62f1451 0x5e44d14a05940a 0x3e0e17282710746) (w 0x135626a803d1d65 0x3e0a4a0c9410039 0x19d454a4eb38c5e 0x3e5e2dd8f8392fe))) (q (q (w 0x3e024abc0bb12ad 0x171c56e4f818aaa 0x12d624d84b495bb 0x38ca7d4c4f30af2) (w 0xa0c458867d0b2a 0x315e18b8c569163 0xa34141801f02d9 0x17347e5895719d6)) (q (w 0xa3636a8b9282db 0x255e3698cc31409 0x1ae2502c35f18ed 0x344a661c559074e) (w 0x9c461f4d138746 0x27546784fb385ae 0x3e409049d58d02 0x35ae6b582cc8243)))))) (q (q (q (q (q (w 0x3ac675881070015 0x3ac675881071cb5 0x26ce34289b31399 0x24227dcc9cd1211) (w 0x9ec4af4fbd8a5e 0x3f0664b88bc92bf 0x21627e2c73301f9 0x141c6124fcb9ef6)) (q (w 0x9c44ee841e9f9b 0x2cee29d8b3a93bb 0x1a7a7edc17f16ed 0x179c4804cdb99b6) (w 0x3661d380d88bcf 0x373a599c3a71665 0x103c2154fdd8876 0x3f8e2ca85e09fc3))) (q (q (w 0x31ea7f2c59315b5 0xb7c4404c7b8a6a 0x1d3258bcb171092 0x175c4094fe78a6a) (w 0x372e6e58ee49027 0x397a319c6331999 0x3acc48a4ccd888a 0x229c48e88d110ea)) (q (w 0x3ace7098ccd111e 0x3bb41d18ad712a1 0x203444788d11236 0x3b5c75982cf123a) (w 0x32543498ceb1e5a 0x2036367809513a2 0x16bc56bc44515a5 0x2472675c80d0bae)))) (q (q (q (w 0x39c7584eb38d9e 0x1b3c6758ed69fd3 0x7468288f299d7 0x234448a81af1d9a) (w 0x31d415c8aed123a 0x33ac2e6888f1ca6 0x246c367880d035a 0x181c4a8891a9fd7)) (q (w 0x166422080411d32 0x317c78d8b651e8a 0x22452d8773107e 0x223c16889d30892) (w 0x3fac04588a70746 0x203467585cd11a2 0xb441d18c53035a 0x22c453827111a2))) (q (q (w 0x1b3c48e81ad111e 0x223c59f88bc8893 0x31442d78eb315ae 0x112640684490daa) (w 0x1e4c406c773192d 0x385c48d88a716ea 0x22c2e688bd0daa 0x229c16c887494b7)) (q (w 0x234404585cd14b6 0x112454e8a25035a 0x341252dc6cf123a 0x351c1ce834f186a) (w 0x23cc00e81ad11a2 0x22f452d8449144a 0x1c252dc6cf123a 0x20a46f98e3116a6))))) (q (q (q (q (w 0x14d46828a23068e 0x351c48a89011d9a 0x229c48e88d10746 0x1b3c2eb88f30116) (w 0xa1454e8a25035a 0x314652d8fb70892 0x192c1578d8107c1 0x31dc3038829068e)) (q (w 0xb6429a811f0d36 0x21d445388f31202 0x1b3c2ae88d11c2e 0x3edc1428313012a) (w 0x2a742e68a5b035a 0x2474628808b0892 0x289436a86cf1236 0x47e224807b0892))) (q (q (w 0x3cfc5f085fb0af5 0x112608f8bb30936 0x13ca2fdc4451cd5 0x32fc03a44498892) (w 0x28445228075888a 0x17ea224c11f0892 0x47c03f4a5b8b5e 0x261c4bf407f8892)) (q (w 0x20fc4f78e0c8893 0x536141814c930f 0x2ece31a855717a1 0x1df603580010ef9) (w 0x1c321c9c5dd0725 0x18fe66187170c7e 0x1c3601f81871c21 0x17ea628c3470299)))) (q (q (q (w 0x15c62845fb8b26 0x244c62c895298a3 0xd5420f4c59914a 0x33ae5b885e0883f) (w 0x3ec2458c8b11c7d 0x172c6f64d478022 0x189c48b4d81922e 0x14246224ded922a)) (q (w 0x201453888e29c23 0x97403d8c171066 0x13344b88adc9c63 0x216437f88e295bb) (w 0x205c468825d1c62 0x21d4709891b1c63 0x238c73d8ac09c7f 0x39ae468825d1236))) (q (q (w 0x205e73588171235 0x36042da890910ea 0x245c6f68e130b9a 0x39ac3678fb09cd7) (w 0x2b043d188309cd7 0x242400984cd0a5e 0x24223d1c6cf0b6a 0x24043d186cf0a12)) (q (w 0x1e8c4d388588f47 0x36044718e6b1f62 0x246c6f685cd10ea 0x3ec23d1cd47122e) (w 0x1e8c560c62515be 0x18fc08b8bce9a8f 0x20fc2a7850904ae 0x2fd469941178fb6))))))) (q (q (q (q (q (q (w 0x23e145808e84af 0x299a284c6250b61 0x227a31fcd1f1906 0xe5c433852715ba) (w 0x14246f64527917a 0xfc43ca82688a13 0x9a6304825d1b96 0x1de459584230925)) (q (w 0x3d405980af1966 0x20cc41585e503aa 0x25344958cdb18c6 0x219429784cd1dca) (w 0x9a4438886d10ce 0x142445e8e530a4e 0x10fc045862b059e 0x44189831b1bda))) (q (q (w 0x242448b86090d9e 0x205a07ac91b0d9e 0x232443586090b8e 0x1b3c07a88d9119e) (w 0x10fc18d89170022 0x3d660c891d1bda 0x306407a8a491239 0xcbc15e40f59a8e)) (q (w 0x50413c825d0b8e 0x213c428884b108e 0x363c488414190ae 0xaf43b9879316ea) (w 0x9a612e839704f2 0x227c29785c70dfd 0x22bc4518d4f114a 0x1372134c25d04d2)))) (q (q (q (w 0x219c1a7852f072e 0x21f4438886d10e6 0x171c718426984d2 0x233c464886b0c12) (w 0xc740a0826911b2 0xb2c27a8e3b0316 0x245c315862d059e 0x2b04367801101ea)) (q (w 0x22f42d98171087e 0x351c312844515a6 0x13d20a0cfb11bda 0x5042cb818b9c76) (w 0x38fa0a0cded088a 0x37b421f8909146e 0x3ec436780111582 0x3c4c35142698622))) (q (q (w 0x258447d88531196 0x20c434d8694857b 0xb2e4dd87bb0fb2 0x242415e89291911) (w 0x384c21f888f0596 0x50446280f51bda 0x3ec43678ac10022 0x3efc36340f584d2)) (q (w 0x3d43494141888e 0x1b447d840f59a8e 0x3d66a380f50d1a 0xac2134c3190d25) (w 0x182459042bd9c66 0xc6675a88bc8597 0xcfa18dc5f110e9 0x12ec23d432f9b72))))) (q (q (q (q (w 0x8b2211c5ff0c06 0x42472d44938db6 0x142679d84f48213 0x149e63b8c5118e5) (w 0x17963d3846918c1 0x13cc03c895912e9 0xe5465e462b89ea 0x1a8e18686928d2b)) (q (w 0x13bc1ef840f1729 0x7ec28e851b0f86 0x1e64402805702ea 0x398c3dd87ed13a6) (w 0xd1c41f883d1082 0x37143178ab30d6a 0xa54480891510ea 0x2f6c48d801d07ca))) (q (q (w 0x1c0c47988c51eca 0x1a8c2da85cb003a 0x384a0bacbe1123a 0x341451183471b86) (w 0x22c0a38a35072a 0x22f400e82ff1e56 0x3bda0a3c8d11442 0x287c41f86750fda)) (q (w 0xe8c16c81790d6e 0x14d42dd8147114e 0x74317890110ea 0x23cc48e817511a2) (w 0x10fc7b2891b122a 0x342cd8422828f 0xf7e0cc8ec482eb 0x1ccc377840f01f9)))) (q (q (q (w 0x1c72211c6f50e1e 0x154474d46a384fe 0x1c762e18f588dff 0x11a240bc9d319e1) (w 0xa0c6fd4871881e 0x13142a6856e9147 0x23660628980898b 0x275a14bc297196d)) (q (w 0x2d4c71948fb869e 0x10b468384f69223 0x24ae07e84ee9253 0x1cb44b38487091e) (w 0x275a383c7050e0e 0x1044620494d8a76 0x25d652a8c7c8823 0x166175835500b2))) (q (q (w 0x321a0b6c59302d9 0xa7415082e50272 0x2dc28a86ba85d7 0x1e3c01986371362) (w 0xe747728c2d030a 0x4e40b08a4b01ae 0xcc0da87ac8a2b 0x1ac7f384e7016e)) (q (w 0x1cb428a8ae105ce 0x1c2c3a087590e4e 0xbac02287130e1e 0x9cc64e876506aa) (w 0x35c4a884911e3e 0x292c3bd839d1432 0xb3c592406b93a6 0x2af2173c69309ea)))))) (q (q (q (q (q (w 0x1ac46842eb918a 0x2cfc22f802480d7 0x762012c6990d62 0x1dcc163817d02fe) (w 0x3a541d6883f1e3e 0x1d446758327114e 0x2cb42f1877f19c2 0x240448a8e251d9a)) (q (w 0xd5435889a90ef6 0x96484802513a6 0x211a0bec033016d 0xa5458b886705aa) (w 0x1a4418b84ce83b3 0x96012806b0db6 0x940f4406b923a 0x1a6436782ea83d3))) (q (q (w 0x23f2163c1e913a6 0xd54163890718ee 0x960f4802513a6 0xb1e102873f01a1) (w 0xbae4848bb91201 0x1ac4e981e90d9e 0x2b3409c8c0e80d7 0x274c17541e98a2e)) (q (w 0x370447942eb8022 0xbac36986c28a2b 0x1cfe1aa89d31c4a 0x10f2250c3550941) (w 0x128421ec6d31a7a 0x2462250c2eb0e7e 0x1b0c21e473f80d6 0xb1c3d6443d8da6)))) (q (q (q (w 0xe6404b8bc48d87 0x28bc12e8c2d07ee 0x259c3a1858911a2 0x209438088210dfa) (w 0x1d0406885c50d0a 0xa742718b2d0efa 0x1bd439487130eb2 0x16343bd82730922)) (q (w 0x34744d082050d3e 0x274c250873f15d6 0x34402c83550eca 0x152c3a085170f5a) (w 0x138c596877d0aba 0x1ca43898759053a 0x1dec13984910dea 0x8141aa869f0b1a))) (q (q (w 0xbac39f8aeb1342 0x274c2508d1d0eca 0x303c115818480b3 0x25e1aa82730666) (w 0x3444688cef101d 0x145c02c87ad0132 0x1dec596877d012e 0x1d0437a8729053a)) (q (w 0x138c2a587130eb2 0x12444d082050aba 0x2bac2c682731a3a 0x1a7c3b282eb0e7e) (w 0x1664e983550942 0xcc1cd81851e3d 0x16246e48d928133 0x3444078c7d17fe))))) (q (q (q (q (w 0x145c4a387ad012a 0x11404c80b718ee 0x23345968097015a 0x1ca43a0875900b2) (w 0x81437a87130e66 0x2bac4d0829d0b1a 0x347434f84910e7e 0xa5419380110942)) (q (w 0x274c1aa869904e6 0x166035877b0eca 0x1dec13981e90d85 0x1a7c29d8d1d0922) (w 0x1df204cc9d306aa 0x26457082a105de 0x1c3c3948759013e 0x35dc47e86f50e26))) (q (q (w 0x9cc2888c770a76 0x178c596877b0eca 0x16434f8d1d0922 0x2664e9835500d6) (w 0x3c7c50c817d0369 0xec40da87c482fb 0x324449241b5875e 0x38f467087d3161e)) (q (w 0xe540da88c3120e 0x139c02f87ad02fa 0x1ccc39487590efa 0x21d437a87130e1e) (w 0xb3c17682ef01c2 0xa541938ae10542 0x2cb43bd876504e6 0x1a7c68e84910bc6)))) (q (q (q (w 0x274c1aa80590d32 0x2dc07d817c83d3 0x9cc273805f0f5a 0xd5434f8d1d0ef6) (w 0x3aa205bc9d319e2 0x58400080fb8272 0x25c05b829d05da 0x1c4c39687510e82)) (q (w 0x1d941398cf10cca 0x12442f18b2d0ef6 0x274c68e83550d3e 0x13407d400183d2) (w 0x1d643d68161012e 0x1c4c16387330e82 0x2cb43bd82730dea 0xd5434f84910bc6))) (q (w 0x1d52026c9d31a3a 0x35c60780970272 0x23f404f80d7809a 0x1a7c3bd81e90002) (w 0x1642f18355165a 0xc09913a6 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15385539389322365984821),(1,57495804322383866304505198210952896531),(3,224854557343762),(4,981886984288174235),(5,981891931754954907),(7,873801142919995547),(8,2089179),(12,693326214350858766404102070292),(14,136904634491092),(18,15385706070337602936885),(19,37782326334113491792052244),(20,224855228514332),(22,139104932552885),(26,258938084672289295428763177134649706772803397490016277),(28,136355080093915),(33,13020446739),(36,10182981076687983411221),(38,1032479775016549781213056114716),(39,1144028117692047542),(40,106663500800149),(41,4612100385330925314068),(42,128108541468858),(44,1878141240735129653),(46,61149234385180179301800394972059148353),(48,7951576107970825062338973875765326),(53,1878137942200246325),(54,8523265060148136452249),(55,139104932765865),(56,873797844385079445),(57,7859231816388424515733),(58,15503892661),(61,14295670937),(63,136904298897608),(64,139104932937947),(65,106664910143641),(66,15503679641),(70,14130750949348447100983),(71,15503679671),(73,100066498166936),(75,777516414256943534937204891674),(76,15385539389320352718901),(78,22971952030670855738851356),(79,69822948220969),(80,693273021061307823869334331412),(91,69292054136586592482511483178007617557),(93,127007083389107),(94,9408681746941068206234),(96,873801142920011931),(97,9150269673678358126647),(99,140203504623791),(100,140754602647735),(101,1058448729051619482),(102,17114292407),(103,123159530381401),(104,1315105519970877477),(106,96717644530285398955630619),(107,567643162758523586860553608949904462643237),(108,115464222261397151128420383),(114,105563922063512),(117,67706635115487758793293976),(118,633901471185425953764293410992),(120,1153058407294967977),(122,16712024175),(124,210015244001311),(126,7018411948854286449054533474811925),(128,17114710175),(130,628943666177924508726330835105),(132,981889733067243675),(136,7139648369266160711198169974931481),(139,571695480092067719622057701186631083827225),(142,104575662488404121520398365),(143,136904298791065),(144,115463041669793476415594524),(146,14315105791298295660616),(152,4612172457220829257748),(153,1589876234061324380),(160,1148548762434330850),(162,16980582625),(163,76776087826054971146018984),(165,97023381411537649175814194),(166,1121499673590669460),(168,140203705983159),(169,16913375389),(170,15168004259),(171,11946778787),(182,1121525515335164073),(185,12986944728738331992096),(186,8707921668563799457955),(187,13208350699117684842537),(189,487301631484059932586579860380762268467218),(193,30830043577578349324943378),(194,1342130966160039973),(197,14295777442),(199,1121524964774281385),(202,8560329679583434801315),(204,8523251547150365376687),(205,819750801170038951),(208,574473698252265855907775398024),(210,762638771867976949219611312224),(212,13577366648683770806349),(213,36573843236356631646584852),(214,136904298733721),(215,7858885001276784304181),(216,210015244132399),(217,89466598545432033873960998),(218,28685292827513164424874862119214666822269402316818),(220,140752589430937),(222,36574064795469741308780599),(224,58034638010521400604688443),(225,14698373279),(226,70124486763725866201800840),(231,3542202753600092225566),(236,819747501359177781),(239,16644636777),(244,126035128925828555745959972),(247,100065759666233),(253,208915598581837),(254,11363460092572981403693),(256,1657385142991847469),(260,477902286077406527009322238112),(261,194072325898302),(263,8744625990132565426349),(264,9187518980838674210968),(265,864791196094103609),(267,103915929796773),(270,71335294173757310892351652),(271,16644374633),(274,71637525696214962529476771),(276,1342104577746755623),(278,1144037462735388731),(281,210015244501039),(282,128452426897000134244384806),(286,2535541388933966876749973437087772),(288,210473383425532540429361463324),(290,1035932929870856359),(292,11437233557518980227103),(299,38386973850978080128409625),(300,13577299093040092520489),(306,905329640121639065),(308,136904768495769),(309,572008834085085237),(310,14698332312),(311,7379562404181669642273),(323,1121495824360300692),(324,1139537712271237289),(326,1139547610426384585),(327,15503646899),(329,6490925728341436600904028160196656),(331,841835800299184657662648688691),(332,12544200351321898524740),(333,792374714829109685930913316909),(335,139103993036956),(338,1040448624327565461),(350,64382458077957500022702242),(355,4021836106215918444572),(357,1711436585058967643),(371,93096475633827369374359602),(377,756688308402659385),(396,139650460352565),(397,6198669009301728116789),(399,5030565002197725974164590453653668),(404,33551639448860288771932188),(407,7600905337914900496554),(410,113262651236539),(412,4259921471595435760967508242320001734476529688),(414,71335294344902343807885467),(436,1616823056242982950),(439,14094348405793723768926),(440,112163139592379),(443,112162871140533),(447,112163139592373),(448,869294245160394905),(451,1058453127232397461),(452,1153060608666935469),(456,13577299093040092684333),(457,623979815249778180857485525141),(468,1765453939111059511),(469,9371810785588482990238),(481,1040437629077069993),(484,93699573304412209983160382),(485,846777347407585433),(488,7084306412612870471737),(491,140203705950367),(492,9408879919618994905257),(493,2231322579063310959535825371979817),(494,9445872488058130366619),(495,69823066997088299727077529),(496,628931575333132726761755623594),(497,206721608786008),(508,9445854485755524030655),(515,77378373745326615627628704),(516,14094348402495188885598),(517,14056981969858187419689),(520,229252805451826),(522,13577299091390355578949),(527,93091900179183281451212825),(528,4464494904794943995929),(529,3858154158378456506668893356065914181950545938),(540,12986944728738130272281),(542,140203504967873),(548,108504892618946119511457833),(552,3657463784148331546736392676494278713982287897),(553,123708548620448),(554,905326891543994532),(555,9408708772937214582953),(556,4686017990757257322551),(559,9372081033455318335657),(560,589330793994095834606241013918),(562,32342123319908009335046172),(566,1697892797606461495),(576,6369374840931900075437192479227932),(585,77682855977731791095398459),(591,15906545869),(595,1053937981793280162),(596,210015244394575),(597,12175328522440708546626),(600,92367097372725),(602,14027391173),(610,12986944727639021781071),(611,4259921471596003675864050835592719585709056044),(612,13691846853),(615,92367500042293),(618,633893309903125890738053906581),(622,240188175608732312627709403161),(626,762597965935600999125800624178),(630,36573843362473366077866004),(644,117111008805017),(647,29319255323512129057988617),(649,940943842255736598881574314075),(650,119860995530845),(658,140203705950383),(659,7708157523876733414248788852932693),(665,4464580490232441970761),(677,29017651170518961221894172),(687,15827743316089871400992),(689,11437846116895210397755),(693,98964167139381),(697,13624737989),(704,139104932602009),(710,11363613216609780801565),(712,77379554359468630784540825),(720,14295851208),(721,15906717899),(722,113262651236535),(728,140203706343611),(734,109959283810407),(746,1711473423597674588),(750,98966449619093),(751,4665508871871025604354516961976422),(752,13020618914),(753,208915598319661),(754,64640729318281447511169430722506670106),(755,15436677210),(760,4612100385331395076137),(761,69823841733316148160954516),(763,13208337187767436369961),(764,72241988714110318246510746),(765,15772475573),(768,1148521271623303343),(775,98966516727957),(776,1711436585058607149),(782,16913375466),(783,38085258972482823352860702),(789,9335110964320541302937),(793,215511728971806),(797,13208350699117684908079),(799,37782916774043986778578985),(800,13208440771110232514598),(801,1720444883556638767),(802,37782732185002760940683305),(805,1062978720179380399),(810,139654017663206),(811,3948067147619131342889),(813,136904902926505),(814,111527244034444843116970020),(815,12765570287955625025562),(818,1747605571018334267),(820,864790095777169465),(822,5111746645579663416925184821362772),(825,207273647194216),(828,176478193598514),(839,1153058409308037273),(842,5050891983687605488295915998609471),(843,38388006841624610099077145),(849,1860040527677186083),(850,130305819451548),(854,1139540463197888700),(861,14093884489946221781051),(871,17114800353),(883,3800475159739217780754),(884,213859441066002),(885,216058464321554),(886,9371999958216127406176),(887,218257487577106),(888,220456510832658),(889,222655534088210),(890,220457182003228),(891,8744675526429528965284),(892,272378244514564317867667767337),(893,126941897095516477280682037),(894,3481897),(895,106389051204313617334280223),(896,3547457),(897,139104932602037),(899,471007293383508136062817285140517071716380),(900,3252489),(901,213310356422684),(902,68311208678732970272776350),(903,217708402933788),(904,220457316237342),(905,222656205258780),(906,14905446649199556313122),(907,213860246470686),(908,9445602264933326889115),(909,217708537167902),(910,206716306989129),(911,231453774987314),(912,9445872505100762038452),(914,3219733),(915,3252501),(917,3514649),(918,3186971),(919,3219739),(922,210015244214319),(925,235302065684530),(927,1878069772143779893),(930,3252519),(931,23576045938032805247467550),(932,2231322579063310815410740550508580),(933,3449129),(934,1711436584052072507),(935,3547433),(936,3186987),(937,3219755),(939,1711436584052023325),(941,1720444883556851791),(944,207273646334012),(945,108208011494538635769610278),(946,3416373),(947,3449141),(949,1711436584387567645),(950,136904298733751),(951,7527140881267735019690),(953,3449143),(955,139103321989301),(956,3383611),(957,3416379),(958,3501622658611193589859203467763243903359320085),(959,1747605571018432571),(960,3383643),(961,174277693636636),(962,309507981736482249234144673822),(964,23576414949485369715179550),(966,1139516821147672730),(970,3023169),(971,36573252940546272940818452),(972,3416411),(974,71636714043979869497786549),(975,3252549),(977,1135044011000406127),(978,3481929),(979,3187019),(980,3219787),(982,229254751731762),(983,4686017986907892858936),(984,11806208975238779568175),(985,9372067513310050427049),(986,29017208394613598349262876),(988,4056957319025339198733526868860953),(989,3449173),(991,3514709),(993,13577366648683770519593),(995,855785096552456355),(996,126456118951960),(998,1396146674501828655),(1000,1878059875398467634),(1002,869297544769216676),(1007,3514721),(1008,11806925119055035826236),(1010,13490208921),(1011,11806208974139200823337),(1012,13245257700263009460265),(1014,3449191),(1015,3481959),(1017,3416427),(1019,3481963),(1021,136904701452472),(1022,22972025817643301749407765),(1026,3481969),(1027,64079857656643871738970264),(1028,1693419986049572889),(1029,126457260343401),(1030,1896085266071224375),(1032,9298230999068712730826),(1033,77380439969822852278296744),(1034,9298230999067840258243),(1035,1878069769794920477),(1038,544988887534764105),(1039,1765463286167887918),(1043,123155503849561),(1044,15704498285),(1046,207266331328572),(1047,864791195288797241),(1052,3137905),(1053,76471347307690522244784276),(1072,6896573926459320468402597370789941),(1080,12175328513094859710533),(1083,41875225666782005251897739189076607032),(1085,9372062984418702459000),(1089,102266796671027),(1099,623991300118846993629502046260),(1105,869298094457921700),(1112,9187518997331550052520),(1115,1121523313090568344),(1122,1135030266031145053),(1132,8080543202379509940383),(1141,792332405635314273670624927797),(1143,309514329630070911312536723481),(1149,37783396443447942565027896),(1160,8670929080881868193941),(1169,14020534422196785750076),(1172,7859218306139835039896),(1173,471007293728267009061107150070535707639836),(1174,213310087823369),(1176,572015983528304702),(1177,112161730027669),(1178,16644882537),(1179,1693479915003781176),(1180,1720514711337255094),(1181,1035944470648791124),(1182,1117015867118518361),(1183,38388007003775089955766331),(1184,1121522765750771865),(1185,12987052816779058946080),(1186,206716307038264),(1187,83419239239165634297397269),(1188,623996741834759888695953424472),(1189,215509513912350),(1190,37783396443447392473645085),(1191,31132717844420014532444178),(1192,1711436585125814325),(1193,1720444884026351671),(1194,869299194237984922),(1195,140203236532417),(1196,139104127639708),(1197,3383607),(1198,37782916796577929981739082),(1199,1878059873988960291),(1200,1008922878186553433),(1201,102762089264516544363667481),(1202,12215083160),(1203,216059135492124),(1204,2878034374362090684444),(1205,140203773485214),(1206,1153058409308135593),(1207,855787295844245674),(1208,3121521),(1209,13020651699),(1210,51176819464275359883681238952865636370),(1211,139101912670395),(1212,140754468823227),(1213,187475256262750),(1214,15772475570),(1215,93695551328666912121307177),(1217,93095110214396580750336050),(1218,140203705983135),(1219,14131070751655731339368),(1220,2231330007005962436526535677984806),(1221,140202833617086),(1222,140201558532283),(1223,9298212981919142182972),(1224,139104932815041),(1225,8560329705973794463902),(1226,1071985917487964323),(1227,123159933780061),(1228,109961431023670),(1229,1697926886896394299),(1230,1724912745834782745),(1231,3383655),(1233,38387453335714659312222246),(1234,140754200043703),(1235,140204444229785),(1236,1711436584387829820),(1237,3088753),(1238,117110203465880),(1239,4464607518978239905880),(1240,3383679),(1241,38387859321729511548502072),(1242,207266465562686),(1243,103366442524835),(1244,136904768397481),(1245,3416405),(1246,1866199586675567109017255218135060),(1247,240187873819958729394325061657),(1248,139104932602040),(1249,38387859308217061452742711),(1250,139101912703165),(1251,986405429939962008),(1252,36573400640615597048528916),(1253,227061969969262),(1254,1720444883154198590),(1255,1148524020402397338),(1256,136904768757953),(1257,3416445),(1258,37783396443445744883900445),(1259,4612231011163078885432),(1260,1153058409308233897),(1261,14295867587),(1262,29621818896379103888711705),(1263,4464607518428148195369),(1264,1139515171880214682),(1265,126457260581023),(1266,13490307230),(1267,210015244378174),(1268,136902688022697),(1269,4464548950739855417369),(1270,75264155621640306827894936),(1271,3449209),(1272,14295867593),(1273,572023680042254392),(1274,140754200043701),(1275,115465402853035462605004832),(1276,29319587364915352709799961),(1277,140754199961781),(1278,4464548966684787482649),(1279,846779545894019226),(1280,13023973326524040880183),(1281,194072326029406),(1282,14020088496006164389941),(1283,1148521271623344282),(1284,8781695141208057634921),(1285,3121493),(1286,1720444883556900943),(1287,140754468479157),(1288,136904768413877),(1289,7859231815839272812713),(1290,299612923976714479634269749268),(1291,37783396461468940291973180),(1293,58337681405931764070031520),(1294,10920801290145732263961),(1296,4686036005154961498171),(1297,4686036005156035461182),(1298,140754199945369),(1299,1071984270166999079),(1300,1720444884026400823),(1301,1040437629345521833),(1302,4686017987458051539006),(1304,9334921797192333541524),(1305,140204444229815),(1306,1121500773102297254),(1307,13423149161),(1308,13825925294),(1309,17114833089),(1310,1153058409241182376),(1311,140753394999501),(1312,7121298996998348071081),(1313,76171108344370895294890181),(1314,1035945025706836120),(1315,32342123319906909152313362),(1316,140204713124072),(1317,1711436584052072501),(1318,13577348634283650588713),(1319,14056833363716612964372),(1320,1693419986250801177),(1321,11363739320698083385380),(1322,11363460092572981239833),(1323,3579033177607826284603),(1324,14093884488297558319159),(1325,15638257845),(1326,11806208971939237896224),(1327,1148547113166889135),(1328,9408686257138100986029),(1329,579410346246010551577348571186),(1330,828761849185206333),(1331,14020088505352482988091),(1332,6896247072808300774437977976045602),(1333,16980082797),(1334,100064081485887),(1335,13208440772759567261734),(1336,13577290084191100805168),(1337,13577299093589848760393),(1338,1121499673590669476),(1339,14094177265709348806766),(1340,58035154767076534862487637),(1341,9298113881829974696000),(1342,17181958255),(1343,210019539738718),(1344,210015244607582),(1345,13577299093589848498217),(1346,106389051217826615239647257),(1347,89464347867014655371427848),(1348,9187514486585097101480),(1349,15772475575),(1350,842274297670394025),(1351,3137847),(1352,69520097636390697002270847),(1353,12986944728738600493129),(1354,108202919607636519910039593),(1355,93090424309049696622772249),(1356,116556621914203),(1357,1693419987324903509),(1358,136904768397465),(1359,855787295844262058),(1360,12765845008632473411666),(1361,12544920927262277804052),(1362,196819762872423),(1363,136355079856296),(1364,450664580426341551564208381972),(1365,37782510954696409776357408),(1366,4612231013362907709496),(1367,209465488818270),(1368,4686036005156035477596),(1369,4686036005155095937084),(1370,855787295844245658),(1371,123156108107928),(1372,3121511),(1373,210015244574814),(1374,1711436584052023349),(1375,8634112159975562608765),(1377,140204712665271),(1378,71637488735172821102379162),(1379,1720444884026400827),(1380,1058470169394167970),(1381,36573843380489414056230980),(1382,218259165700130),(1383,572023680042516568),(1384,38387859380283454134116440),(1385,15168192699),(1386,208924121464892),(1387,15503999163),(1388,140204444229816),(1389,15168135351),(1391,140204713124078),(1392,11363464597822077575204),(1393,128656686538949),(1394,140754603040951),(1395,140754602803387),(1396,1630362445917511754),(1398,1144019870952112191),(1399,1153061706165395630),(1400,37782990633099318681886793),(1401,15385025960270732156983),(1402,129208119943349),(1403,11437445232199628939305),(1404,1878129700360372349),(1405,1769956439361036347),(1406,4612167960218875633737),(1407,923343489412317364),(1408,1076488965346123938),(1409,15495828025202067570717),(1410,17181941979),(1411,15906717853),(1412,14094177265709348806750),(1413,14094177263506634424379),(1414,131407411994782),(1416,167680758104094),(1417,4612181473767006371888),(1418,70124486750212318741995656),(1420,1058450378654703779),(1421,1720444883825385566),(1422,1153058407294869673),(1423,13208364209916567019555),(1424,1711436585126076507),(1425,855787295844130979),(1427,71335294344894647226482863),(1428,7464694290217468974271420028043311),(1430,208915598762044),(1431,7158192487895150117023),(1432,4464607521177330122808),(1433,1720444883153985567),(1434,1720444883153903647),(1435,11437481256048577101871),(1436,58337681405931763935813792),(1437,1711436583984865309),(1438,1711436584387518493),(1439,9187528014422650347573),(1440,9335110951675620638893),(1441,84628054252211733449089043),(1442,176479737151544),(1443,4612231013361833705528),(1444,38388006927213894142656557),(1445,139103993340097),(1446,1153058407294771353),(1447,1117015866313211993),(1448,1765480880367058974),(1449,15772180658),(1450,15772065955),(1451,14093884482799194824759),(1452,911193389528049968857140174872),(1453,1697996713200402614),(1454,4686036005156035502171),(1455,131407344877727),(1456,14094366416893698367582),(1457,2089050),(1458,15772115107),(1459,1878057675569782834),(1460,120410818904216),(1461,819747501359702073),(1462,7859182271295569412253),(1463,3579033167161190498332),(1464,15772082339),(1465,1071985916682657955),(1467,11437260581316170539046),(1468,130307833028780),(1469,13872771297529086025832),(1470,105565599555647),(1471,475423987851963028988982951956),(1472,13577299093040092782665),(1473,1032282),(1474,8744603470484557111450),(1475,22971951954095916701679640),(1476,4685914399168258334775),(1477,140754468823233),(1478,83568588398613),(1479,2804229396314603143186),(1480,3800322046149255421993),(1481,140754200355017),(1483,140754199961753),(1484,14463967798671240970270),(1485,19949194638162829280190482),(1486,38386272807148185243189276),(1487,6896588785367528708635392838639698),(1488,12544222869319833788441),(1489,102762273749971679968665625),(1490,13577375652582879780905),(1491,139101912670389),(1492,959372836052836505),(1493,37782916801080430097506354),(1494,11806208975238779543593),(1495,1040456322787778709),(1496,12986944728738600394777),(1497,4686017987457850138680),(1498,9187325324955051434132),(1499,38387195238944507540709449),(1501,911194599339529463560217116776),(1502,136902688047273),(1503,108203546810446375008264233),(1504,11806353092076122742809),(1505,111229809489688659112222828),(1506,49187399129987718734583328971937882120),(1507,140204444229819),(1508,136901614280728),(1509,14094456515277746069598),(1510,1499160),(1512,4686017990757257560120),(1513,1720444883556589615),(1514,1878059874593038386),(1515,767592345856569750032133455968),(1516,140754199847065),(1517,139653010899039),(1518,1646694),(1519,124835942883499305475727394),(1520,136904298733749),(1521,93696436785893249061896230),(1522,4612231004565740724277),(1523,1720444883556589623),(1524,140202833617079),(1525,1769967986112372780),(1526,1657421977034227792),(1527,14130485216627722174490),(1528,1720444883825025079),(1529,152287595315230),(1531,1744917),(1532,115463853326510728799469615),(1533,1148546563276267675),(1534,210015244525647),(1536,7646740798820972926198799336480831),(1537,732891938021731965830582026265),(1538,140204713033953),(1539,105565196853305),(1540,93090424349583742737989661),(1541,76775977033004387233333416),(1542,96717644530287048760139807),(1544,1720444883153936415),(1545,520014602124716410713876761506771750051868),(1546,131403519197352),(1547,14020507397294648033377),(1548,15704514671),(1549,1035933475935215680),(1550,105557210390581),(1551,12544200349672429494291),(1552,1693419986855043128),(1553,115465402853035462873514063),(1554,1892424),(1555,1720444882952659003),(1556,9371954865034578108441),(1557,7121298999197572677802),(1558,11806208975238712434729),(1559,9334921795542864658580),(1560,37783396411918896480059445),(1561,9334921800491271078058),(1562,15436079215),(1563,36573400640615595303673875),(1564,36573806514019564524101685),(1565,164712784203381060304669810682378391371804),(1566,633902076091179209434537353301),(1567,11437553313642615029791),(1569,11806479192865823457325),(1570,255044967938511257853009141785),(1571,869297544567824553),(1572,465521072037501322492722258073),(1573,15503573150),(1574,1121520015763841193),(1575,37782916629923850497703956),(1577,1873531533605134386),(1578,216059739791394),(1579,136904701386921),(1580,115461787773152000958267451),(1581,945879886450947027661186547759),(1582,1035926878865449012),(1583,210015244607550),(1584,12765709898993914953754),(1586,9372022455321329320094),(1587,1121523313090666665),(1588,57430913249738698901356693),(1589,14020088499304699224117),(1590,11806208975238511042597),(1591,13577299090840599732272),(1592,13577299087540454170665),(1593,12544348970109601751060),(1594,1253430),(1595,1711436583985127484),(1596,1139513522209980564),(1597,841837009003611811611706408985),(1599,7261894951168312435797095747092527),(1600,38388006895682099278700597),(1602,4543735170972556366277937896095797),(1604,102764302914341634648457269),(1605,140203504820414),(1606,1693419986854805529),(1607,8120705081),(1609,7707630123939681408462028938928172),(1610,139104932921569),(1611,1396185707433099319),(1612,10330613577174810533913),(1613,1720444883825385534),(1615,5152356036068989946092376001282208),(1616,140204713017569),(1617,9408893446362339197102),(1618,97318457401512),(1619,29319329160039565273341980),(1620,56826302738956096959217826),(1621,106390158035981837097672777),(1622,11363739314099805511700),(1623,105565801291950),(1624,130305551278274),(1625,2878034384807786692636),(1626,569510453373624978173438951476),(1627,102763159216209064656003092),(1628,8043739782374401204373),(1629,14463967798669093511201),(1630,5050891983687605519822213774377112),(1631,13020602547),(1632,1148554809680863401),(1633,1720444882751332383),(1634,140204712976577),(1635,102762089264516544363470873),(1636,140754468823221),(1637,140754468430005),(1638,15772475579),(1639,13872496532316513378359),(1640,136904701288617),(1641,1139515171880214698),(1642,124808261599429),(1643,911200644190096611361464090714),(1644,1711436585058967637),(1646,126045163873535462872596498),(1647,206716306915401),(1648,15772377283),(1649,1711436585125814331),(1650,8523265061247782371497),(1651,210015244181551),(1652,13577366648683770683437),(1654,102763306749625409194270793),(1656,1711436583582212125),(1657,1711436583582310429),(1658,13577871051842036441161),(1659,93091900089109639636361236),(1660,13909408017268712341533),(1661,14094969866802938118191),(1662,14093884482799194873911),(1663,12986998773583127879712),(1664,11806407135271382786080),(1665,1711436585126076501),(1667,878300893853974677),(1668,7121289988698977624212),(1669,9335124487216131694765),(1670,8781713157805590405283),(1671,139104060137653),(1672,11476992165),(1673,126941897095547263807578165),(1674,140204444549313),(1675,819753550150434983),(1676,89464347849000257130405926),(1677,93696437038120666986373161),(1678,1711436585125765173),(1680,38387453335714659312246822),(1681,4612172439626495467540),(1682,12544231877069045932052),(1683,810737553594581141),(1684,1148520721666203814),(1685,4464598507928680857648),(1686,14020088499305101926459),(1687,11363757335096324431908),(1688,7160314567486105716649013013053525),(1689,14093884482799194873915),(1690,140754468479163),(1691,140201558532279),(1692,14027415752),(1693,106389051208812818109833241),(1694,140754603040975),(1695,1139540463197888693),(1696,7822284278447064383545),(1697,140204444573889),(1698,6936804533563976671400),(1700,96718677692073663307112473),(1701,6490846498365386159343272775655476),(1702,2097407),(1704,1396151622572630069),(1705,123709018349721),(1706,1896075923242672226),(1707,13577299093589848760399),(1708,60755311630180695435149465),(1709,15503523945),(1710,1711436585126027349),(1711,864779649745617045),(1712,1139547608412659838),(1713,9187550532427431878822),(1714,139104932946113),(1715,100066162573461),(1716,4612181473767006634064),(1717,70126220951325229083672742),(1718,9335124487216131555484),(1719,83569393803297),(1720,76472860044298904206246048),(1721,1612415117818658914),(1722,206716306890825),(1724,11363487116369768685587),(1725,8634112159974756950076),(1726,103915929772194),(1727,1693419987257532469),(1729,32946032777861764011687964),(1730,126455112474729),(1731,126457259958377),(1732,1148557009912389819),(1733,8523323609692205654185),(1734,1117019715409215577),(1735,11806353092076256960537),(1736,309514329630070912962005499929),(1738,864791194214801465),(1739,136902688039081),(1740,1693419986049474585),(1741,12080586809),(1742,105563384913977),(1743,9187325324955051335833),(1744,9408668240540568248486),(1745,97318457376933),(1746,1878069771338784859),(1747,855784546662473897),(1748,1008908583193346175),(1749,1693453525650972760),(1750,9408974521052444491966),(1751,14227824723),(1752,37782990633099316534140969),(1753,1040435979809628329),(1754,130303403532450),(1755,869298094726373530),(1757,96718677547956825762471968),(1758,13577668421745044684880),(1759,7121289991998116544671),(1761,75264303087504856045650072),(1763,140203236253879),(1764,17114652855),(1766,860287595661549730),(1767,13825851545),(1768,15503573145),(1769,6936804533563641110676),(1770,15503630515),(1771,140203505017022),(1772,846777347407716521),(1773,13872496535614242856985),(1774,102816283967647),(1775,32946217245302501107204124),(1776,51509674117993261889267651377434443794),(1777,29017651170518961557438492),(1778,139104060276923),(1779,123159530414173),(1780,9372085536505458327739),(1781,15503605923),(1782,15705358447),(1783,15772377275),(1784,15705358435),(1785,1121499673456353443),(1786,128658296529007),(1787,1720503715952058430),(1788,7140037121733234542047946888355864),(1789,7121289989799294681252),(1790,64382827035356422594650261),(1791,13208364211565901963302),(1792,102265185853589),(1793,918833840860192924),(1794,1144037463138140328),(1795,871577495325126391624312225876),(1796,1062978719843868847),(1797,9371999958213980504232),(1798,13872816334623797616744),(1799,76775608143162755324870819),(1800,31133418937798303156609049),(1801,16913350765),(1802,9372081033454781202616),(1803,12886278193),(1804,15503679651),(1805,140204444229813),(1806,105565196886077),(1807,1135019818925662394),(1808,1121525512113922216),(1809,123153423212629),(1810,208922913775676),(1811,7121267470700773654676),(1812,1139516820879220884),(1813,1612347497383387177),(1814,986394983572717723),(1815,1693419987324641335),(1817,959373385405841557),(1818,117111008960674),(1819,100616992211102),(1820,100067638714425),(1821,13020446869),(1824,11584848046354197815322),(1825,886435798775290912924251258976),(1826,14094348405793992204382),(1827,1148557009912422631),(1828,1058449279075770522),(1829,139104932602039),(1830,11806672880635350573111),(1831,15975889279713394491452),(1832,1711473424000327772),(1833,864793395117137981),(1834,911184322289065793428577329193),(1835,1711470125062791260),(1836,824258248953856148),(1837,981874339568910491),(1838,9371900854832117121108),(1839,129208120000699),(1840,8707921672961711890605),(1842,12987408601149621370965),(1843,105565600006207),(1844,140204713009345),(1846,13355938164705535016995),(1847,8633941019887630368831),(1848,945855711513664509613915856992),(1849,102263104725047),(1850,102266796236863),(1851,1720503715952058462),(1852,1720480623255085150),(1854,905329640255955102),(1855,123153825914971),(1856,12986944727637813633049),(1857,15503630499),(1858,871577494882368552341290582068),(1859,129208120000693),(1860,7084387493899106459752),(1861,139654017630367),(1862,140754603008187),(1863,68310876637340193592213667),(1864,15828207188500892319829),(1865,1720477320760508481),(1867,1720514708115996782),(1868,1062978719843958959),(1870,7822284278442500808763),(1871,129207851565205),(1872,14131106733719613571157),(1873,69517920537736746847871049),(1874,140203706294465),(1875,792345705295389363892958953532),(1877,846777347407683748),(1878,14295474329),(1879,70729097265500169176367258),(1880,14631010459),(1883,13577366648683972329520),(1884,115461049885357062149365854),(1885,96717496956335008839499805),(1886,7379562422875380580415),(1887,53174231578040400452942991209448595562),(1888,115465402853035462873514015),(1889,1445725306756800571),(1891,69520613897481146665238613),(1892,1058463023441027221),(1893,113811936993429),(1894,17046560871),(1895,70730646787499310638424168),(1896,140754603040999),(1897,140754200043689),(1898,102266662355071),(1899,139650460450984),(1900,8707921675710759395486),(1901,105565331120191),(1902,71939757254718455763452074),(1903,1062978719843999914),(1904,15168135349),(1905,1058450378587398298),(1907,13577299093589781389353),(1908,15385080012813586153514),(1909,8486367065098930667583),(1910,12215287859),(1911,954852741670437013),(1912,846779546430947482),(1913,11946746019),(1914,136904701190297),(1915,108205576227017358930927714),(1916,14094366420192233250910),(1917,116561655308377),(1918,1008922878186299481),(1919,11843305144611756318761),(1920,1720480622986649694),(1921,1697962624849797214),(1922,9372062987717371166783),(1923,128656485195973),(1924,61146719136113135894722789364616904732),(1925,116561655562329),(1926,105561236906039),(1927,4612231011163079114812),(1928,102762089264516544363667485),(1929,1008922878185996369),(1930,76775054641742661075501208),(1931,100063678767145),(1932,1035932929870848162),(1934,102762273731957281459183645),(1936,105565331071033),(1937,309521583074398219282258567193),(1938,1661898088669577319),(1939,38387379751426739206348879),(1940,13356510122957723156522),(1941,13490380962),(1942,136904768299161),(1943,116558635663509),(1944,945892580172066512959338840095),(1945,15772082357),(1946,7707630123940124206880991633326124),(1947,210015244263471),(1948,13208440771110232670287),(1949,959373384130699413),(1950,15638159573),(1951,14295670941),(1952,6198569915266183422007),(1953,6198569915266116280373),(1954,13020446873),(1955,77379554359467530467483801),(1956,7822320312739561152576),(1957,15347983837390677909554),(1958,38387453493349992790188073),(1959,886441843551989960257565425762),(1960,1720444883556638775),(1961,96718529974004236287385648),(1962,873802793664045225),(1963,873804443334140073),(1965,1693459025222377560),(1966,846779546229661850),(1967,981901279884894272),(1968,83571004612693),(1969,93094372344644627551658034),(1970,13490364595),(1971,71032730672951778725888163),(1972,8670771448846790983843),(1973,1711436585126076493),(1974,1396182409099534389),(1975,1693437030896042069),(1976,136904701305001),(1977,77380439839214611034759221),(1978,93090424430653484034334749),(1979,1148557009912422581),(1980,14094370921041806483550),(1981,136902687924377),(1982,1040456322788008085),(1983,13577299093589848498223),(1984,106390158035979637336055839),(1985,7261870194180952373618037546737705),(1986,272379453477128789761997537312),(1987,13355938164705535516714),(1988,61146719128683379337840900113948721180),(1989,136903896236233),(1990,11806208971939909066784),(1991,70729171052474814881349786),(1992,11363878943281715273781),(1993,15680227917992737382441),(1994,15772115127),(1995,886458763938100011655152197673),(1996,1747420847360221218),(1997,810740296265965623),(1998,5152348601174756630295078925402281),(1999,954873082366664793),(2000,2804229396314603225116),(2001,128658297348258),(2002,272378244514564303574016606249),(2003,129206106677431),(2004,140752589594824),(2005,14020534407901389758549),(2006,7084306385671010312231),(2007,139104932602043),(2008,17047568495),(2009,11437553349376742957087),(2010,100066833408057),(2011,136903896236219),(2012,1720498211481411646),(2013,1139547610426122409),(2014,123153691680859),(2016,1396218147589521463),(2017,1044962122311016623),(2018,8113820523776505180622872132157461),(2019,140203236221103),(2020,1121523314298626201),(2021,136902687924248),(2022,127001713975385),(2023,1121499123700572329),(2024,96717644530288698296041501),(2025,1040448624059105429),(2026,58337681405931763935830176),(2027,207265123336295),(2028,1711473419906547771),(2029,93695551328668561455898671),(2030,13490307225),(2031,196828017287272),(2032,1459208065743650885),(2033,127008828219554),(2034,129208119943351),(2036,14631002261)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dc3d681b50665 0x13415084e700be 0x1dec3b28273013e 0x2641aa869f1a3a) (w 0x1d443968cf1125e 0x402c88f90cca 0x35a000c9d300d6 0x1a7c2f18b2d0ef6)) (q (w 0x1cfc0f489d306aa 0x16342ae854a809b 0x1340d182ed045a 0x178c3b282950e7e) (w 0x16434f8d1d0922 0x427189d306aa 0x34404f891c809b 0x145c3a082730f5a))) (q (q (w 0x14ec3898759012e 0x178c34f8d1d0922 0x274c1aa8059165a 0x246202cc04d0ef6) (w 0x1ca43ac877d05de 0x2b8415086f50e26 0x138c026853b00b2 0x2cb42f184910002)) (q (w 0xd541398d1d0d3e 0x1ac3bd876513a6 0x136370896c8003 0x1662798573138d) (w 0xc204bc9f10061 0xc243ea409984ce 0x34665f8a12816f 0x13da06bc1b104bd)))) (q (q (q (w 0x1c6475840fb885a 0x6d621684f282fb 0x28603285030141 0x7a614183831bf5) (w 0x238a150c3150b21 0x502175c88f13d2 0x5062e685930c8e 0xf82176c5150ba9)) (q (w 0xf601d803d065e 0xd0458c8b530181 0x298c44840c187a6 0x334c6888c788683) (w 0xe6e2e18a7286ab 0x101a250c26510e9 0x1282206c40d042a 0x134c2bd44a19e2e))) (q (q (w 0x14ac27e89c889cf 0x2fb420144f789b2 0xce228ac3950d66 0xa7a19cc2331606) (w 0x32921c0c3830702 0x1b343554237846e 0x10341c4458d8706 0x1aba1c4c383080e)) (q (w 0x2f6c73b44078706 0x1a0c40c89b1123a 0x1634250843f1b0a 0x2de22c8c2650702) (w 0x1abc1c085210432 0x9941858f65055e 0x38b21c0c5910706 0xeec7ae896f03ce))))) (q (q (q (q (w 0xdb421b843b0082 0x59c7a241e7850a 0x3f0448e4591856e 0x3614341881912b6) (w 0x229c25082650b8b 0x79a332c43f0022 0x19941b6828511b2 0x1996624803083cf)) (q (w 0x1b0e132867f154d 0x100c1318c150d8d 0x10d426b845b0152 0x10dc21d8041078e) (w 0x1ec132830b0112 0x1041dd8c9e8153 0x19fc18585c50112 0xc4051859084c7))) (q (q (w 0x10dc21d8263024e 0x1284132830b087e 0x1b0c0548381114e 0x5ac18589b68147) (w 0x1154051802f04ca 0x274c56a40a38616 0x23146c286831036 0x79c0518347087e)) (q (w 0x1ec25082650702 0x6e436985c48147 0x28c45384a104ca 0x19947ea833e8153) (w 0x39dc35c8f79072a 0x49e142836d0616 0x24520f3cd850a29 0x12fc09381e713e6)))) (q (q (q (w 0x206440289b11aa6 0x361448e86831042 0x1b4c09684a104ca 0xc2c054836d0372) (w 0x28c09684e70146 0x2d6c34340a3887e 0x49e28088e28153 0x2eec48f85b911cd)) (q (w 0x98e16c8f8283cf 0xe064cf895b1f05 0x1b9a1e3c35d1fa1 0xaac0e4443592fe) (w 0x1f6c19c42ab855a 0x18bc5018bb08673 0x116e6a285fe88ab 0x3da2250cee91001))) (q (q (w 0x20a434d44d783da 0x14566c28aac89cf 0x2da2c8c0e30a95 0x169450d45c582ca) (w 0x19aa332c03f0602 0x206440289b10362 0x29ba33fc62f1042 0x20143f7866b0446)) (q (w 0x128475b42238c5e 0x210462f81b10456 0x88e2c3862f0446 0x259a115c5b71261) (w 0x1a6c07181f9090a 0x69c0c044858d3a 0x1a0c33582bb027a 0x1fb44f7880514de)))))) (q (q (q (q (q (w 0x3e1c24288311066 0x1d144a5862f15d2 0x88c11580ff0e36 0x355441f413d8b6e) (w 0x18bc79386b5034f 0x16dc0d342238b0e 0x4f46aa87f48457 0x161c317822b1502)) (q (w 0x21a209ec5b70446 0x1a22111c87f1a66 0x492115c2f30b86 0x2a3c5f142bb8e2e) (w 0x1704485448599fa 0x17062e388c88943 0x21aa250c4a111c1 0x3ab44ac45c18b82))) (q (q (w 0x164c32486048b8f 0x1b0e1878dd28d0f 0x1f9a38cc1651cb1 0x1cb647188d11dfe) (w 0x3c22242c1790909 0x38aa39fc1190226 0xe7448e44498892 0x74c0e884648e83)) (q (w 0x1ab20e8c0af0162 0xa146154465938a 0x16ec1c0878e8e8b 0x3a7a3aac2db1b1e) (w 0x13cc27a8a43102a 0xee40be8db68efb 0x18cc526417d8606 0xd846808b468f1f)))) (q (q (q (w 0x1f4e3178f968f8b 0x203e2cc859b0a11 0x125c79d81550c05 0x13cc27a89c5085e) (w 0x5562e3880f0d5e 0x247240acd6503bd 0x5545a7487f9cd2 0x2b3a461cb4b1aca)) (q (w 0x233648a851117b6 0x22344438c5d0735 0x10041ff8b1491b3 0x39a44664401870a) (w 0x23365a5887f1186 0x2d2c01c84011c09 0xe65c58e691aca 0x804337875d01ad))) (q (q (w 0x20144d883af0e2e 0x20643d785550aa6 0xbbc04f8bd11042 0x22e4266862f1bb6) (w 0x240c482888b10aa 0x35a1d7c8ff11be 0x133447241fd83fa 0x7f433586710c5e)) (q (w 0x30445fe87170eba 0x7f604f89090e6a 0x216c200c62f0735 0x7f4177885710a2) (w 0x26c441088050eca 0x7f6340881b1032 0x22d445d8401117d 0x10040fe88d88803))))) (q (q (q (q (w 0x24643408821100a 0xf9401c86af0c0e 0x230c6b288151696 0xe643f8155003e) (w 0xffc2e98b1510f5 0x181c12686af070a 0x21044028a730cde 0x153c266862f0d6a)) (q (w 0x243c4748921120a 0x23341d741fd803e 0xe40fe83e51186 0x359440a887f02aa) (w 0xe65a58b8b1cd2 0x7f614f80bf0a45 0x37a430388cd19ad 0x20140fe8e691aca))) (q (q (w 0xdcc46186811042 0xe165a588150072 0x21044028cf51bd1 0x2414317854f0d6a) (w 0xe1448788e91242 0x21fc01c837303fa 0x39a46b288151696 0x284c1fd83548073)) (q (w 0x256430c8b6d00fa 0x35946f482851716 0xe20fece691696 0x132427c4355880e) (w 0xd544ac861900fa 0x29cc43640398072 0x1fa472143559caa 0x2a1c2c90b10e6)))) (q (q (q (w 0xcfc073805107a6 0xebe1428eaf0562 0x281a1e9c2851179 0xd3c0a688bd1fd2) (w 0x3a4758414d868e 0x1fd4418851287f7 0x15a41fb43ff8c12 0x20041aa8c848803)) (q (w 0x36c444244078002 0x25aa203c40710ca 0x203c2798a4313c6 0x3d4312877c8993) (w 0x18663be8e128a27 0x193c02089e309e5 0x186670986190c9a 0x1a4434683170bad))) (q (q (w 0x3d142cc8ee08c9f 0x54c70181588ebb 0x3b742ff824508d6 0x166c0f68b73132a) (w 0x44142875d001a 0x54e11f819a801b 0x63a0accf3d0f65 0x135a0b6c01d02da)) (q (w 0x9e4224419b8312 0x235444e88d310d6 0xb46648ece847f 0x17442da891d063a) (w 0xa3436a8691192a 0x1124453446b8d9e 0xb3c38189151dda 0x21d414686d50d22))))))) (q (q (q (q (q (q (w 0x112664a85d108d6 0x22ac44981791a41 0x3d448e844910f2 0x11ac3818b4b122a) (w 0x174436a8691059e 0xa3614686cf192a 0x11ac1468faf1ce9 0x22f2146c6cf123a)) (q (w 0x51448d4449899e 0x2c141b9817c828b 0x15e424d84d488d7 0x135e6838cb089ab) (w 0x6944398f930ed1 0x1944cb89bc834b 0x220c4b088f309b2 0x21641a48213064e))) (q (q (w 0x161439d46d5911e 0x108c13d82850cfa 0x1d34680848f117a 0x46c16d84d91642) (w 0x1da6031805b0a56 0x1bbc48a858b0e75 0x16c364870f12da 0x33f448e84250852)) (q (w 0x1eec4d884e909d6 0x1f5c3ef834b069a 0x136474084dd0fb6 0x364448d82790a56) (w 0x238c3bec2db072e 0xe5c4b089f9111e 0x163c79447e989c6 0x1b2437786a903aa)))) (q (q (q (w 0x16c43c891d0e1e 0x31c467e84250852 0x20144d884e909d6 0xd2c1a687bb0fe6) (w 0x1f643ee87d7068e 0x136474084dd0fb6 0x75607a83970a56 0x3222c7c3591739)) (q (w 0x18241c246a98da2 0x21cc2dd890d01ea 0x8cc08843859216 0x22145008a848faf) (w 0x27a42a788491102 0x3dec484891d0a7e 0xc5c34947dd9202 0x3e2c2e887dd0feb))) (q (q (w 0x10fc20447dd89c6 0x3e2c480480f923a 0x9441e880f0a9e 0x242448e84e3117a) (w 0x1fd41b7480f8fba 0x3edc480854f0ba2 0x242448e84e3101e 0x2e847e5436f887e)) (q (w 0x1f741b7883f0f76 0x138c4078fb71202 0x1f643eb436f9212 0x26ec10283671362) (w 0x26fc09880270f6e 0x76427f80651746 0x153c26c853f10b2 0x157a013c8a704e2))))) (q (q (q (q (w 0xecc1da8b8716de 0x185430983671086 0x2ac455986b51346 0x24543178179090a) (w 0x9c04a887505a6 0x51c453888f04e2 0x24042a786990a7e 0x10fc48e84e3003a)) (q (w 0x3992013c90906de 0x247442187df0a9e 0x3edc72841318a7e 0x4c448041d989c6) (w 0x14fc41e89d303b2 0x24742a78f008263 0x13444741318262 0x314c16c82d110ea))) (q (q (w 0x274c45388d104f2 0x3edc0ec88bd15da 0x14fc0988901003a 0x9c484869909c6) (w 0x4c66708e86809b 0x7667db801d1272 0x1d9c796841f10b1 0x8b46358b3f1062)) (q (w 0x7448481d9111e 0x229c2718fb7117a 0x4c444741d9923a 0x20f44e9802509ce) (w 0x74484853f03b2 0x4c62718fb7117a 0x76607a8aaf09cd 0x34c2169c53f1d41)))) (q (q (q (w 0x13ec26383ad07a6 0x153c35c88e3114e 0x1a6434f869b040e 0x39ca1b7c91d0a7e) (w 0x2a4c056889f12aa 0x20d43c087df0a3a 0x1ae41ca836f1056 0x136429f830d05a6)) (q (w 0x20d21b7c91d0a9e 0x24742a7853f1d22 0x2cd459e896887a7 0x18d40fd88a7111e) (w 0x14fc34f869b040e 0xb4c35a823307a6 0x9c1b7891d0a9e 0x24240988901009a))) (q (q (w 0x11406980b4804f 0x2e845498886808b 0x1364808df90a9e 0x2e7a05ac08b004d) (w 0x2a4c3ed87bb176e 0x24042a784d90a7e 0x242448e84e3003a 0x18bc4bd8ba081a7)) (q (w 0x34c472888710a2 0x22dc00e89010a9e 0x138c1828bbd016a 0x2d60138909123a) (w 0x1edc6db87811541 0x36a45258ba111a2 0x13642a7888f10b2 0xd1c013801d1202)))))) (q (q (q (q (q (w 0x247429f84e30d3e 0x2b6c72b40d39212 0x242429f84e70b26 0x22c0694131804e) (w 0x34e05a80270262 0x153c0458abb173d 0x138c00e890109b2 0x1eec0138909123a)) (q (w 0x34c41589b11062 0x136026891c8263 0x8ce443806510a1 0x22c21f8c0b0099) (w 0x20d43dd87df0262 0x138c05a80d31062 0x2d601389090a7e 0x288446886951445))) (q (q (w 0x242448e853f09c6 0x22f441480f5004e 0x153c4808fb70bf6 0x2d46338909123a) (w 0x34e013808b09c6 0xb4c3708a7f1979 0x22c21f80d313f6 0x247434c84e318ce)) (q (w 0x34e01380b51212 0x4c634c81471511 0x153c0988bbd1d8d 0xbfc069801d1202) (w 0x2474271853f016a 0x2142013c0271212 0x182457840b58116 0x4c657888e281a7)))) (q (q (q (w 0x1f043808e1d0fc1 0x1364484853f1912 0x223c01380111202 0x5347108d7a85a7) (w 0xb4a1b7c2d311a2 0x28cc04585d71422 0x110469b42d3804e 0x1c640dd8a350bc2)) (q (w 0x1eec27580571cb2 0x14fc0a68c771062 0x4448084d91212 0x6ee1828693004e) (w 0x223c6448a0b1409 0x3e7c46882d30376 0x1364484853f09c6 0x28cc04580111202))) (q (q (w 0x365c1b741bb804e 0x28cc04580110376 0x53446841bb804e 0x371c4f6414d8022) (w 0x9c6e481ba85a7 0xdbe41483548377 0x20a407a8a37080d 0x3a3445e8ed1144a)) (q (w 0x269c3478b93004e 0x16d41b743d3804e 0x173407a84e712e2 0x238c638887486df) (w 0x181c142845a880f 0x1a6c72885d5068e 0x374220fc53f18ee 0x393445e445b9f8e))))) (q (q (q (q (w 0x20dc38088a708b6 0x23441b78593083e 0x242429f85cd0d16 0x1b440dd80111202) (w 0x116e01383d30d7e 0x16cc6e68d171bd5 0x4c2242c59314be 0x101a263ca371052)) (q (w 0x157e46884e712e2 0x14fc242868f81ea 0x1afc36881bb1212 0x3cb422d802707a6) (w 0x240222dc43f08b6 0x24240138011098e 0x116c6eb8f2d01ea 0x375c1b74485804e))) (q (q (w 0x14fc1e986d1090a 0x10fc484845b004e 0x14fc2c9868e86df 0x14fc2af43d39212) (w 0x10fc484845b81ea 0x1a4c18e8dd512fa 0x116a242c1bb06de 0x9c21f89091da2)) (q (w 0x170406988d4898f 0x35bc7c640d39192 0x101c26286ff0c3e 0x20dc40287df0e02) (w 0x229c20f8833106a 0x138c7cf853f11a2 0x121434585db105e 0x240435889090c8e)))) (q (q (q (w 0x10fc1e9859f0022 0x131c01381bb06de 0xf4e21f890908b6 0x2bba20fc6d10d81) (w 0x1b4420f86510ca6 0x29e21e9c02707a6 0x24241e98cc119a2 0xdbe1b781bb004e)) (q (w 0x7ec28d840f1f41 0x107e1b7891487a7 0x23445c88ae71179 0x245c6a18d3d1c3a) (w 0x229c77688750cae 0x9c008890109b2 0x29e222dc41f0376 0x6ec48480f1169a))) (q (q (w 0x2f6453c448588b6 0x238c57e89171a86 0x242420f845b090a 0x252a20fc1bb004e) (w 0x116e2a685510f9a 0x36ea242cd510089 0x147424282490742 0x1bac377873108b6)) (q (w 0x1e0438085890b16 0x20dc02f87730e3e 0xb4402988311056 0x229c77688d10baa) (w 0x1b4426c853f122a 0x6ec1b7888f083e 0x242401380111202 0x211c477886a80bf)))))))) (q (q (q (q (q (q (q (w 0xe866b788d08493 0x18b40e686151cd9 0x1e9c38b802908d2 0x10ac5c7879b0f42) (w 0x2cc05881cd881e 0x13a428d851d023a 0x20ac3dd87f70f02 0x132c7d588311066)) (q (w 0x4cc549856f098a 0x4448084d90a7e 0x386c45e8909004e 0x21d2099c05f004e) (w 0x234448a88a70c8a 0x18cc472441f9ef6 0x93c1ab8b13083e 0x1ca439287170dea))) (q (q (w 0x73427780690e46 0xdbc0dd84d90a7e 0x20c43dd8e1b052a 0x138c60b88330fee) (w 0x9c00889011212 0x93e02f8a9d0b6a 0x107e25284ad1ad1 0x19c4034822717e5)) (q (w 0x120c26584ef1ad2 0x107c127853f083e 0x17c14a8a9d0b6a 0x257409984ff09f6) (w 0x20cc40288310f76 0x147405880b3023a 0x138c60b882b0f02 0x22f426c89090a7e)))) (q (q (q (w 0x93e01380111202 0x213c4f4863f108d 0x138c1278f9f1096 0x13fc45e81bb0a7e) (w 0x9c0998e1b1212 0x3f84277424f80be 0x1c3c394879f00d2 0x147408e80b30dea)) (q (w 0x20ac3dd87810a36 0x184c72884d91062 0x13fc70d824f0c2a 0x14fc45e813309f6) (w 0xa5401380111202 0xd0a08ec90900be 0x2f1c46841098212 0x1c1a099c11d004e))) (q (q (w 0x19ac674801701aa 0x1c0431281b70a3a 0x1eec3a588050f02 0x20cc4158837001a) (w 0x1a6434f898f1062 0x385c19384d90a7e 0x245443a817905b2 0x3ac47784017914e)) (q (w 0xd1c6cf82af1a22 0x24244718f7b002e 0xdbc0dd80111202 0x4741428027178e) (w 0x17c54e85b50626 0x34c454940178266 0x93e29f869909f6 0x36312800d01e9))))) (q (q (q (q (w 0x2404189824f002d 0xa1448480270022 0x5e42c805f023a 0x22a44338e11113d) (w 0x13a402b8769176a 0x1e64380834709d6 0x1f7c55587bb13a6 0x46c3ed87d90fc6)) (q (w 0x240426c853f150a 0x9c1b781bb0022 0x13fc02f811d050a 0x2f1c4688909002e) (w 0x13a208ec11d004e 0x1e641b1836107a6 0x1f6455587bb13a6 0x4cc542811b0fb6))) (q (q (w 0x5c27f811d0896 0x4448084d90a7e 0x3f200bc909004e 0x1e9c08ec00508d2) (w 0x1bd438584230e66 0x136429f81fb19b2 0x1bd40e68fc48267 0x1fdc3ef85770996)) (q (w 0x14fc0998833106a 0x3e34453413389b2 0x1c043ec857716de 0x4cc3e58799039b) (w 0x14fc27584e900b6 0x5c2a8854d09b2 0xd3c22580111202 0x242408d836106c6)))) (q (q (q (w 0x386c0dd8095105e 0x4ce02f89e9004e 0x4cc3e089bb0399 0x14fc04a811b105e) (w 0x4448085510376 0x386c00b89e91212 0xd841b1805f004e 0x21d41cf82628267)) (q (w 0x199c3308915114e 0x3e5c43a41cd8aee 0x216448a88a7001a 0x1c5c0e683e907da) (w 0x20c434d81fb0e16 0x1eec4cf895b0fb2 0x14fc34c87b71376 0x15442a6836f0376))) (q (q (w 0x24240088901002e 0xd8c02f802713d2 0x4cc1a788bd06c2 0x15c5e482b0839b) (w 0x14fc09981cd09d6 0x4448084d91212 0x17c7b28347004e 0x19bc0ad865c8267)) (q (w 0x21640068313055e 0x386c70b84ff0aca 0x27a443a81790b76 0x4cc7b288a7122a) (w 0x1a64453887505b2 0x22f41a389e91212 0xdbc02f8017069e 0xfda006c0270376)))))) (q (q (q (q (q (w 0x229c70b887505b2 0x1a7c41b87010ace 0x6cc15941338a7e 0xc4c2dd82d902f2) (w 0x24544538e1710ea 0x4cc27580570fc2 0x3d944f4836f0376 0x1d2c02f8e1b002e)) (q (w 0x20c43dd88370e02 0x240426c800d0d3e 0x242429f80270022 0x17c0138e1b11a2) (w 0x3457e88e2801b 0x245c1b789151212 0x4ce7278836802f 0x22f46e183470d3e))) (q (q (w 0x20bc42c88a711de 0x14fc46885d7153a 0xdbc0dd80111202 0x350c006890900be) (w 0x238a0d9c027002e 0x258442c8d311d02 0x73629f84e30d32 0xd1c02b8a4f0d3d)) (q (w 0x14fc3ae8df3050e 0x234414281cd09b2 0x6cc18880171a86 0x44480805f001a) (w 0x242427d8909004e 0x2cc0578b9a839b 0x13ac2c4858b0666 0x20ac3dd871f0ef2)))) (q (q (q (w 0x1df41a782791062 0x245473388bd1ca2 0x238c27d81cd114e 0x5c6a181b311a2) (w 0x1364484853f001a 0x6ec01380111202 0x3602f829506de 0x1b3c00bc9e9028d)) (q (w 0x161421b8ad2804f 0x136431785bb0df2 0x9c42718fb71202 0x245400686cf123a) (w 0x9c44788a710ea 0x17e34c84e3001a 0x1c5c33786130249 0xe942dd8ee70eb6))) (q (q (w 0x17c448a8ecd074e 0x20cc402887504ba 0x2344525882b1362 0x1574447805f0eda) (w 0x14d422586cf123a 0x340138fb71202 0x17e21f869909c6 0x67c122824716e5)) (q (w 0x3e444534125833a 0x3d2a0a3cd971ef6 0x51a0cec2710746 0x292c1af88310ece) (w 0x17c626888f11a2 0x9c7db89010a6a 0x9e34c84e3001a 0x5c0138c4d1dad))))) (q (q (q (q (w 0x1a64271800d0d9e 0x247434b88d080bf 0x3dec42c800d0d9e 0x9c02f88bd0632) (w 0x5c447800d0d9e 0x1a64271800d0d9e 0x23440ce88a6802f 0x24742ea802793a6)) (q (w 0x17e447800d0d9e 0x24047db818f1da9 0x2474271805f0a6a 0x3202fc00d0d9e) (w 0x358a0a3c017023e 0xbb20c7c62502e2 0x34367891d004e 0x63c267402789c6))) (q (q (w 0x20f445382bf12a6 0x220c57680250ee2 0x747db8593117a 0x138c48e8213004e) (w 0x3408f800d0d9e 0x96447805f002e 0x1e8c6b484bf0af1 0x175c2228e5f1052)) (q (w 0x3edc480853513a2 0x28dc44784cf117a 0x1a6427186cf123a 0x3401286db002e) (w 0x3401286db1da6 0xd1c36d817c804b 0x292c63b88bd11a2 0x2a8c3dd8831157a)))) (q (q (q (w 0x223c29a80650a06 0x5b4480885911c6 0x9400684e30d32 0x258a013c017028e) (w 0xbb441888590f76 0x34447876d09c6 0x14d426c8147004a 0x5c2718f0b1202)) (q (w 0x3edc76a4025828e 0x24742718027004a 0x3942012c00d0d9e 0x2f8400640279b86) (w 0x274c293405f804a 0x39420a3c0251376 0x5b629a80251dc2 0x1d0c31b83a31789))) (q (q (w 0x1bac5a48ce91886 0x2874543813718f6 0x21d470b82f10026 0x4e46888e3146e) (w 0x330c79b8ce912d1 0x24542da8ecd0eb6 0x18c0098cd11372 0x2a8c676842500b6)) (q (w 0x2344785885909d2 0x20144d8870111c6 0x20ac41b87bb0e96 0x14d40b688311066) (w 0x138c367891d09b2 0x5c006811f0d32 0x28dc0e0416d804a 0x17ec60c817d9052))))))) (q (q (q (q (q (q (w 0x747db8cd1117a 0x1b3c48e816d1202 0x9400b84e3001a 0x5b6006802517c2) (w 0x166c2cc8e3b0561 0x19ec63b84e7068e 0x940c7c53502da 0x676271801d1202)) (q (w 0x16e40cfc25b1691 0x17c48a842311a2 0x9e413e827b00c6 0x1e045518ced09d2) (w 0x20c441587bb0e3e 0x2164281816d0b0a 0x136448e801711c6 0x138c00e89010a6a))) (q (q (w 0x343678699114e 0xc3418880268367 0x31dc273819d068e 0x240429a80250366) (w 0x63a013c4e3003a 0x74480802505fe 0x330c0bd418f89c6 0x2344212819f0eb6)) (q (w 0x18c02d805f122a 0x1eec5518ced09d2 0x5b42c2818f1062 0x20f43f5853509b2) (w 0x744808027028e 0x238c42c850309c6 0x1b3c48e80170d32 0x26e451b4027801a)))) (q (q (q (w 0x9400b80270b6a 0x10946688012804f 0x13a4471885900be 0x16540218025002e) (w 0x1eec29a84d90b2e 0x20cc40288310e96 0x20a46ae88370e02 0x24740b680270b26)) (q (w 0x138c785800d0d9e 0x2f840be4013802e 0x1b3c48e8c19004a 0x3edc45e85930cb6) (w 0x9c009890109c6 0x4e006801702da 0x165c2ca80710be5 0x3408f8012804b))) (q (q (w 0x4e479800d802e 0x5e661875b0e2d 0x229c013cd9700fd 0x17e14a8abe8087) (w 0x24746fb83a30085 0x20ac4d8805f0d9e 0x10e009882912a2 0x1ada02fc07f0025)) (q (w 0x21641d1899d1d9a 0x17c6cb8f7b114e 0x229a02fc6cf123a 0x1fc5b28f2b035e) (w 0x1b3c48e84cf117a 0x245402f80430026 0xffc73b404391a2 0x17e3f787ed1082))))) (q (q (q (q (w 0x13d2031c6e10d19 0x256c64b411f8726 0x26c476041479032 0x5b641187df1032) (w 0x3db20bdc2710f99 0x8220bec81912b6 0x4b417e836d0772 0x67617b8c02831f)) (q (w 0xfda0d7c3631d75 0x18cc07bc3f101ee 0xe7c15f41b38cc6 0xbcc1e8417f82fe) (w 0x706141897c8377 0x1a6c34f8c131bbd 0x20c441f8b030ade 0x32fc56441cd8fb6))) (q (q (w 0x916297881c8413 0x93e4f7816d0671 0x13cc27a843100e5 0x96e1488f6680e7) (w 0xcfa131c82912a1 0x37c04e427b87f6 0xa1e04580a284fb 0x3aa159c9db1c69)) (q (w 0xa0c2d284030206 0x4ac04c410385f2 0x1b644e28d71080a 0x2c6c07f87888133) (w 0x161c79c8bbf1936 0x2fe20bbc5bf02ee 0xfec1a242bf84e2 0xbb6145832f05b3)))) (q (q (q (w 0x31e2179c62b1e75 0x6d471a42fd9e5e 0x1ce0da80728633 0x6d631786750b4d) (w 0xfdc39e825d02c1 0x272421280dd0dd2 0x19dc13a827709da 0xd7460480670f2e)) (q (w 0x1c0440d87650046 0x14041748683104a 0x19e52b8bc08047 0xb3206ec0e91cb5) (w 0x3aa074c2f90506 0xbe404584030122 0xc240b540eb8506 0xdb414282b50562))) (q (q (w 0x5ae26581a882c3 0x285a030c63100c1 0x33920d4c3650c2a 0x111c2d2828f851e) (w 0xce61df8dd685d3 0x281a13bc2770ddd 0x35221aec3cb1d62 0x12021b2c50b168a)) (q (w 0xfbc397896703ea 0xb020fac39d1976 0x8c4162436f996e 0x11c16042318e2e) (w 0x1a406f8fd0808f 0x8c61188723008e 0x1c2a160ccff1ed5 0x34320b9cb0302e6)))))) (q (q (q (q (q (w 0x18c46ab42c58b36 0x2dbc3c743938b6e 0x31fc1fb80f70232 0x3dfa07bc25d0b6e) (w 0x12ec19743d18c5a 0x2c9c30185ff07c2 0xbce17984f487a7 0x25a2111c22310d5)) (q (w 0xb441fb8f8d06b6 0xd5448443e99966 0x3221f6c841100a 0x42419f40c98d92) (w 0x79c6cb88788213 0x17a446a891f1dce 0x1abc30381090396 0x2041458699028a))) (q (q (w 0x1b5c235410981ea 0x5143dc890887df 0x5142718997001a 0x2f6c006890109b2) (w 0x514045888f10b2 0x3448d83ef005a 0x365c47143f7887e 0x210c3ef8a9307f7)) (q (w 0x153c07a852b0d6a 0x2424479891d1202 0x246a1ffc699028a 0x3e541ff441f8026) (w 0xffe20f80c91f6e 0x3edc6c483f711e5 0x25840268e0687ef 0x13648e89010a9e)))) (q (q (q (w 0x1f7c026852b11e5 0x39dc41f88430f76 0x32448e89090a9e 0xb47db890107ee) (w 0x3e5434c81450116 0x17d40078342809b 0x3e9c02643f78b32 0x116e795804c8857)) (q (w 0x16ec12c80d5148d 0x245c43a8e1705ca 0x146c025888f11a2 0x1e6440287010cbe) (w 0x20f442088450e3e 0x245426c86b5107e 0x116c09a88f30a56 0x32448e89090a9e))) (q (q (w 0x10fc21580f51be2 0xffc7db8901009a 0x1a640a283ef005a 0x221c3dc88508097) (w 0x13626c854f176e 0x23c446e8c4510a5 0x107a06ac8cb10de 0x3f94414404b8096)) (q (w 0xb967108828826b 0x2a0c7928e21122d 0x16d4013887505ca 0x234448a8a111d9a) (w 0x1db4021891d111e 0x356c75b40278096 0x234412e891701ea 0x20cc4028fe510ea))))) (q (q (q (q (w 0x234409a888f12a2 0x1fec03f41359ee2 0x1db4013813505fe 0x153c0ec40278096) (w 0x3f9448481358a5e 0x766013891d1202 0x1a74446835f119d 0x4d448e42e59642)) (q (w 0xddc3ce41359212 0x369441e8bca87ff 0x153c480891d1052 0x7644808f951212) (w 0x21d2013c027123a 0x3bca0ecc9150b76 0x2c1c084442b8516 0x4266f883ef0d5e))) (q (q (w 0x223a22dc28b02ad 0x116c1a28395175a 0x20143808109068e 0x20f442088450fe6) (w 0xb448e828b1cee 0x96a22dc0271236 0x116c2cd8e49042e 0x10ac013891b005a)) (q (w 0x116e7bc8e76842f 0x96a1bec37d1d61 0x42430d859b02de 0x20f43f9802d0d5e) (w 0x96a084c841100a 0x85c43a416f8b36 0x247422d810906fa 0x234421580271236)))) (q (q (q (w 0x153c013891b07de 0x51448e89011212 0x9c48d806f004e 0x13ca013ce190096) (w 0x19f42ce81098836 0x9c7ca804b0516 0xa2c013867d1fc6 0x84677a8210804f)) (q (w 0x53e0a782d91645 0x34a451a8307023d 0x1aa4025828b029e 0x9e01380c9079e) (w 0x9c33e81090bc1 0x1a4a013c04b0516 0x326013804b1e7a 0x9c1838b690095))) (q (q (w 0x223a013c0c905fe 0x25ac632404b8086 0x242436d83f88193 0x189425b860716ba) (w 0x11d419d86050c06 0x37bc4808b530b32 0x24746b2891b066a 0x26b2084c18b077e)) (q (w 0x47e01385090216 0x13ca029c05311a1 0x1074302414f892e 0x166419d810b0192) (w 0x9c084811f16a6 0x4265ae89088193 0x13ca064cb650191 0x19ec4b986050832))))))))) (q (q (q (q (q (q (q (q (w 0x2d4c02883448217 0x2dcc27a810b023f 0x1cc522410b8192 0x2d4c33e85930a12) (w 0x2dcc08581e5004e 0x105c279410b8192 0x42e08589730317 0x42c2f7818b15a5)) (q (w 0x25cc20c8e60842f 0x13cc27a811f0cf6 0x85c5b280c903ca 0x1664237833c823f) (w 0x341a12dc05116a6 0xa142208e991b9e 0x13d45a9859908de 0xb6610b811f0062))) (q (q (w 0xc1e4b985f915a5 0xc427a825b05b2 0x2d9408580c9023e 0x3c183411f842e) (w 0x3245b2811f0316 0x9ac46840c98216 0x24745ed88a7111e 0x1b240168fb7004e)) (q (w 0xfda085c0c90dae 0x42c4bc411f8cf6 0x232c29588ce8217 0x42c064841e8317) (w 0x3406488f28217 0x2422064c10b028a 0x42e479800d028a 0x42c2a7826b111d)))) (q (q (q (w 0x24740168fb71202 0x3448d8027114e 0x246c7d788d111e6 0x3624479810b801a) (w 0x85e479800d1236 0x14bc742425b80de 0x1334137426b911a 0x14a137c56f0ae2)) (q (w 0x33dc46740538a5e 0x9ac27a805700a6 0x20c441a87670fbe 0x1b3c21f882905ca) (w 0x32445380111202 0x246c77a80270426 0x18a029c21704b6 0x10fc10b807f0b9a))) (q (q (w 0x334462b825b00a6 0x19f47be84f480a7 0x3692109c217050a 0x10fc03f425b9052) (w 0x1ad216cc21704d7 0x3ebc484854f07da 0x3d416c8053146e 0xc1e21f891d0192)) (q (w 0xc1c09ac1351235 0xd52183c0c905b2 0x201421f8909146e 0x2f1c48d82e51066) (w 0x84c02983071b12 0x14e06480f505b2 0x70c01380851359 0x14e0298901042e))))) (q (q (q (q (w 0xb9a0e1cf3d04d1 0x223c1a388a704e2 0x153c35a883f0ece 0x24040a282131212) (w 0x1b2448e80f50102 0x181c10b86a7004e 0x32402988291236 0x10bc2d78ad28427)) (q (w 0x246c4bb821309e6 0x14c10b80c91052 0x14c414891b14d6 0x2ae471540538192) (w 0x35447a42138596 0x258448d88c5001a 0x85e4ee885881ab 0xd1c447890109b2))) (q (q (w 0x42c3648bd90d56 0x3246f88027114e 0x246c0168fb700a6 0xbaa085c8f3001a) (w 0x1fc2258c4d0086 0x313a021c06f1236 0x2344168835f17ee 0x9c45382711052)) (q (w 0x324085806f1236 0x2b64084891c8597 0x196c48082cb062e 0x10c064882901ea) (w 0x42c037891b00a6 0x4d606481348213 0xc440648df3075d 0xd145fd8cb88597)))) (q (q (q (w 0xb2c1a383f3072a 0x2d640e582db0236 0x13d42da8bbb0bd2 0x27a47e789b911a2) (w 0x37c401388a7050a 0x246c09a80f51052 0x10c064865b1202 0x2014085806f00a6)) (q (w 0x20dc38088330fee 0x4244148b21111e 0x246c064865b1202 0x221a165c10b00de) (w 0x3dec2da8af100f6 0x42441482cb1e5a 0x196c480891b01ea 0x2424085806f0192))) (q (q (w 0x426029810b0086 0x42418b8ad90269 0x1bc021865b1202 0x10e02980c90216) (w 0x24040e1802704d9 0x245a084cbc7026a 0x24546f88a9500be 0x24742da890110ea)) (q (w 0x42436789d11e7a 0x10c0298027114e 0x23cc064891b01ea 0x17e7d7891b001a) (w 0x17c06480271c15 0x382a084c0530086 0x14c06480270d9e 0x233a085c05f0086)))))) (q (q (q (q (q (w 0x14c0648027070a 0x21d41098914826b 0x444808135122e 0x14c01388a70212) (w 0x42c02f80c90086 0x6dc04a892c8213 0x1d3c18e84e10dd2 0x1a4432b815d17aa)) (q (w 0x1b243a487eb0fe2 0x3e6c0bc8e2b07b6 0x21d448a8e0b1c2e 0x234448b888f1dda) (w 0x7646f88027114e 0x2424040890100a6 0x17c084891b005a 0x42c06480f50086))) (q (q (w 0xb60a484a6804f 0x37fa021c3171381 0x9c45e827906d2 0x96c3b8405382f2) (w 0x22f4008890115ee 0x3454468405f804e 0x17e0d1805f0bae 0x128448680f500a5)) (q (w 0x1dc2029c6cf05be 0x1ec5eb888d0002 0x17c0298857134e 0x1b3c15c8027117a) (w 0x1b2451e40538346 0x14c48d81a300bf 0x3b22064cd4300a7 0x132427a831d070e)))) (q (q (q (w 0x4262eb8a490d26 0x68c15c80530192 0x20cc4028a7280a7 0x16e401388bd14ce) (w 0x14bc48d80f51c26 0x240446889091236 0x2912064c6cf0022 0x17a085c4f5014e)) (q (w 0x193a064c0c900de 0x1a42064c0c90da2 0x74419941358216 0x1fdc3bc8ae91f0e) (w 0xd3c53388331056 0x4d436888c9072e 0x1bc48d852f0c12 0x32443688e711c2))) (q (q (w 0x1b3c13c82b901ea 0x9c45e80111202 0x1bc264405380a6 0x3266a18109148a) (w 0x512029c2b900a6 0x9c76b404b8096 0x393446841098d9e 0x514367891d0296)) (q (w 0x42417f88a704f2 0x3b0a0a4c027117a 0x97448a83f11d9a 0x22f41a7839d10ea) (w 0x5243fd88d1004e 0x5260a286cf123a 0xbc40aec07b10b1 0x4240a488d110ea))))) (q (q (q (q (w 0x27a403f410980fe 0x524135804a8293 0x4c0a2404b8212 0x1a42025c04b0027) (w 0xe5436241098d92 0x52601388bd11d6 0x2124444852b1889 0x1b240a48865110e)) (q (w 0x2454025808b01aa 0x2a2446880111202 0x144c20389088293 0x246c025806b1002) (w 0x522035c027117a 0x181c0d2805d0f2a 0x1b2457280f50d4e 0x9c04580d512c2))) (q (q (w 0x4448a880b0096 0x21242978e1080bb 0x1ac432888d110e 0x22c51e86c91236) (w 0x240448a804b00ba 0x12c484405d8022 0x3560138e0480d7 0x526025806f1c29)) (q (w 0x15d42b8852b1e25 0x9633d8024834b 0x21da031c04b00c5 0x12c01388bd1d3a) (w 0x1d320dbc91b001a 0x9c45e82490816 0x1ac297882f114e 0x3d406941c39236)))) (q (q (q (w 0x24040e185fb00d6 0x10fc48d80630022 0x296c50889b9153a 0x1a4415284f480c7) (w 0x238c2668dbc81a7 0x22c477c41c3946e 0x153c0e187ff1362 0x10fc03580811202)) (q (w 0x34c364891d00de 0x23ca069c5fb00c6 0x1aec46841d1987a 0x14ac42942139362) (w 0x1f7c0d2826f0236 0x24744a9854f1086 0x22dc36488a711a2 0x12c01388bd12da))) (q (q (w 0x10fc069806b1f3e 0x18c2fd80811202 0x1af441c81c28493 0x234448e839d0a9e) (w 0x1ac01388bd0d92 0x74212dc0811202 0x23720e8c06b0d62 0x2162135c85309ba)) (q (w 0x240401388bd03aa 0x265c13588e30102 0x229c1ca834711a2 0x247416986c50d56) (w 0x2404124825b03a2 0x10fc7cf85fb0102 0x34c031806b0096 0x24042958caa83a3))))))) (q (q (q (q (q (q (w 0x92604088f311c6 0x232c46e8f4d10dd 0x1f7c2fd824884b7 0x229c48e89531086) (w 0x28947e4808b0d92 0x9c45e80d303a2 0x9ba031c06300d6 0x210c3ef825b0a56)) (q (w 0x3e7c01388bd0d6a 0x34e03589010a9e 0x18e03185fb01e9 0x74601580771075) (w 0x72c6888a650661 0x11742c286031eca 0x14ac26c851b1712 0x1e640e8895911e6))) (q (q (w 0x153c584883d0ef6 0x1ec13c801d1202 0x1b844538aed0bae 0x1ac54e8a250116) (w 0x2474025831300c6 0x39920e5c027117a 0x1ec0e8c8f30a56 0x22c58488430fbe)) (q (w 0x25047bd89010a9e 0x2474031806b0396 0x46465341cb804e 0x107c3648a248493) (w 0x38ca0e5c07b0396 0x2d4c37b820d02ea 0x9c70f82a7071e 0x3220bac07d0022)))) (q (q (q (w 0x18c27a817514ea 0x96e3ef826e82eb 0x13d4135c2a91221 0x5d434985d702ca) (w 0xbfc064417580c6 0x12c370806302ea 0x1a3418885d68193 0x32606480630d22)) (q (w 0x13d434983871c65 0x3240378b550bae 0x2d5418c40c980c6 0x3882064c0c902eb) (w 0x96c421426d93d2 0x153c7cf80271c8a 0x1ac00e8901123a 0x46c10581a484b7))) (q (q (w 0x14ac0c58853073a 0x247412d854f1f3e 0x1ac0258027117a 0x23120c5c01d1202) (w 0x1f7c69d41a59eee 0x214c46e8f13106a 0x246c0068e511196 0x62c0d28ae50d92)) (q (w 0x740e5806b0096 0x9b401380630192 0x6dc0068d40834b 0x32447941b79236) (w 0x96e3b985628417 0x1f6c6c78e8110d9 0x1fa448a825b0f26 0xe5c035852b0096))))) (q (q (q (q (w 0x82c4538027117a 0x7448081a510b2 0x234403181cb0192 0xb3c5de882e8417) (w 0x9b610581cb034a 0x153c35c880d107d 0x229c364891d15da 0x9be0358027117a)) (q (w 0x1ae42ef825b107d 0x12c48e8aed0a9e 0x9c45e890100d6 0x21643aa887484b7) (w 0x29f41ca891511a2 0x229c035825b0d8a 0x740db890104de 0x6940db826f163a))) (q (q (w 0x2404136820b0396 0x32603180c9003a 0x37c407a81d91529 0x18c4bf87750fde) (w 0x22f445382790192 0x9c733882f004e 0x39120d2c9e910ea 0x9c48e854f034e)) (q (w 0x3d40318df100d6 0x4cc35041a78192 0x246c709852f029a 0x28442da81a70d92) (w 0x12c0d289e913f6 0x3eb2099c0c900d6 0x274c31c89a319c6 0x9e40a58c531d7e)))) (q (q (q (w 0xb3c17f88a715da 0x27a448d8e151052 0x22f40088081123a 0x536064804b004e) (w 0x24540a681331201 0x18c409413380c6 0x202c0d3414d8266 0x534364813300c6)) (q (w 0x177c06480811202 0x9c0a686c9123a 0x32404080630096 0x247452280d2829b) (w 0x204099806301ea 0x21b2069c14d0192 0x22f4437884703aa 0x3e7c0408901004e))) (q (q (w 0x1ffc63888e6834b 0x6940bc83811312 0x22f413c80f5072e 0x195c43541a5804e) (w 0x14c0d28f5f11aa 0x20bc13c80d3122a 0x204405814d114e 0x18c0358027117a)) (q (w 0x229a069c1330192 0x18c544414d80a6 0x202c336814d0266 0x9c00680c90266) (w 0x2454069891b00c6 0x18c48a414d80c6 0x5e46a48846834b 0x9e44d1823f0296)))))) (q (q (q (q (q (w 0x27ec16788a715da 0x247437081a50d22 0x9c45e80f5029a 0x324031806b0096) (w 0x62a069c0d31236 0x42448d414b8292 0x4cc188814b001a 0x42647980d300c6)) (q (w 0x246c30c85b50261 0x52c084806f0d26 0xc4407a865b1202 0x18c035813301a6) (w 0x2bc446e40d38192 0x3d448d8e13001a 0x153c5c48c748213 0x136448d86c9123a))) (q (q (w 0x7448088f3001a 0x37c40358027117a 0x34c0318a250192 0x8b4031c0d300f6) (w 0x9c45e80c98096 0x4c6031888e81a7 0x260a099c0630421 0x62e139814d8ece)) (q (w 0x3e143b3860b12e9 0x1f8448b83a10f26 0x23441a4825d10b2 0x19a444784e109be) (w 0x23441a487e0834b 0x69444782730cf2 0x12c43a859f1be2 0x18c01388bd00d6)))) (q (q (q (w 0x1b245cb8ae501ea 0x167c0ec80111202 0x69603780d300de 0x20dc380808b0fc1) (w 0x381400889011352 0x246c729806b0096 0xfec03181a5004e 0x17446841a591e6)) (q (w 0x112c2cf806300bb 0x9c45e822d034a 0x23ca0d3c0630096 0x5260d383050292) (w 0x2bc20e5cae50e41 0x1bc48d86190a26 0x112c008890100d6 0x6942cf85b911e6))) (q (q (w 0x1620a4c149034e 0x84c3ff405980c6 0x3d4480854f0386 0x9c45e80591516) (w 0x4cc21f891d00d6 0x1660a489150116 0x1646e481491229 0x3a9c0a6879280b3)) (q (w 0x9cc1a4808b1ee2 0x16444488cb11ea 0x1ac01388bd0292 0x31c4423405980c6) (w 0x26f440180650466 0x138c7cf83490316 0xd4c228413384e6 0x154440287a50cde))))) (q (q (q (q (w 0x13344de815f0a9a 0x1944df87b90f7a 0x2184464886b0b82 0x22f41398133109e) (w 0x138c7cf804b004e 0x14ac26c80630cd2 0x2b7c48e413380d6 0x4cc3dc86250a9e)) (q (w 0x246c03584d90a56 0x22c7b8843f001a 0x2a2c040413380b2 0x3448d81331202) (w 0x223c045885900b2 0x1b240e5408180c6 0x18c013814b0267 0x3448d83050102))) (q (q (w 0x24720a4c08b00b2 0x2454045804d00ba 0x240429580630292 0x1ac2718081003a) (w 0x9c099404d80b2 0x164006891b00c6 0x22f40268d97045a 0x136031804b004e)) (q (w 0x18c45e8f9d0459 0x1eca02cc0270096 0x8b402c804b0ba2 0x18c0258027117a) (w 0x352c6a888d080b3 0x13445388bd1e5a 0x1c0441887730ba2 0x4448089a9106e)))) (q (q (q (w 0x3584031891b1ca6 0x1ac01380590d62 0x22242f8886e80bb 0x18c035800d0a5e) (w 0x229c01388bd072e 0x14bc18d4081809a 0x1ac364891b112e 0x22f41cb80111202)) (q (w 0x16421f88d1004e 0x18c02e804d114e 0x22f47298f4080b3 0x1344538063004e) (w 0x9c7a188bc8267 0x134453805d11a2 0x32d41a386aa8293 0x9c099891b0292))) (q (q (w 0x17402c843f11a2 0x10fc48a8063009a 0x247472380f480b3 0x448d8c970e5a) (w 0x30b43c987910ee6 0xd241cb805900d6 0x229c1688027117a 0x314a02ec915009a)) (q (w 0x220c037891b0002 0x9c45e839700c6 0x21d402688a705a2 0x32202ec13100ba) (w 0x17402c859f00a6 0x9c45e804d114e 0x1bc37081348193 0x1742cf80530192)))))))) (q (q (q (q (q (w 0x16402688a70096 0x1b24390405391a2 0x326031802700bb 0x5040648ef5036d) (w 0x326029804d0022 0x12c0648ef51e29 0x3260298063004e 0x1ac013805d0211)) (q (w 0x2404029805900c6 0x204465405d8022 0x3b44364891b001a 0x14c008890100ba) (w 0x34c0648059146e 0x74202ec9150192 0x153c58488430fbe 0x13402c806b123a))) (q (q (w 0x1742cf801d1202 0x2f62035c02700a6 0x1dcc1e440818d92 0x394c4918e9d1062) (w 0x18c025891b001a 0x1742cf801d009a 0x32601388bd00a6 0x7448080590da9)) (q (w 0x22f4029805d0b3e 0x12c0318027009a 0x324035808111a2 0x16403580c900be) (w 0x3e92025c05d0b3e 0x37c407a868d0b6a 0x2b641678d43122a 0x9c44186d11726)))) (q (q (q (w 0x12c51988a71c36 0x12c36880f110ea 0x9c7b988bc809b 0x124c45e40538096) (w 0x2ef202cc04b004e 0x14a02ec04b062e 0x174447891d00b2 0x5e416f89a280a7)) (q (w 0x216402e88750c5e 0xeb413c805300f6 0x247401388bd114e 0x39f202cc43f122a) (w 0x169202ec04b0122 0x17402c405f8876 0x136471804d00a6 0x14e0258e4b083d))) (q (q (w 0x10c381828d0459 0x9c45e841f0b02 0x10e026804b00a6 0xd02029cd150095) (w 0xd1c47984d9042e 0x44480841f0d56 0x174401388bd04f2 0x172c6f886d113ea)) (q (w 0x10c029804b1a86 0x160420f4053809a 0x136026804b00a6 0x1344538a330095) (w 0x3a8c021c8e30086 0x14ac48e854f009b 0x269c5c640539202 0x1cec3df84eb111e))))) (q (q (q (w 0x9c4d28df11106 0x3448d86d709b2 0x13ec480852b0096 0x12c6a180530086) (w 0x340a2890900a6 0x1a443b6810a80a7 0x12c36d80430896 0x16402988f280b3)) (q (w 0x10c2258a4480b3 0x16602c890880bb 0x12c4d38a331489 0x223a031c0430896) (w 0x1742c0891b1902 0x12c01388bd114e 0x164031891d1202 0x10c22a885880bb))) (w 0x16448d852f0a9e 0x18c045891d1202 0x1ae025805d1c96 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229256563482677),(1,57495804322383866304505198210952896531),(3,224854557343762),(4,981886984288174235),(5,981891931754954907),(6,16711131221),(7,873801142919995547),(8,2089179),(9,16711950548),(11,117582129842008784969932846),(12,693326214350858766404102070292),(14,136904634491092),(17,36573843348955968985014301),(18,8523418180336443785369),(19,2039995),(20,224855228514332),(22,128654538793125),(26,258938084672289295428763177134649706772803397490016277),(28,9335110973667598205121),(30,76773873942032803291283615),(33,2039880),(34,1270046982769172501),(35,11437260579666835709971),(36,10182981076687983411221),(37,2040000),(38,75264118345295057818189909),(39,1144028117692047542),(40,106663500800149),(41,1121522765683654741),(42,128108541468858),(44,1121522765683654752),(46,9187514496482715025588),(47,110513872167095),(48,970651380367532356242550521944),(49,140204444532949),(51,792310944582434339248228605977),(53,9187514496482715009127),(54,8523265060148136452249),(55,139104932765865),(56,873797844385079445),(57,117111478648994),(58,15503892661),(61,14295670937),(63,136904298897608),(65,106664910143641),(66,15503679641),(70,14130750949348447100983),(71,15503679671),(73,100066498166936),(75,117111478648988),(76,76472860044298904206246057),(78,22971952030670855738851356),(79,69822948220969),(80,84627943648308485461114905),(81,7416460412427028340857),(84,628944268980429152535043571768),(90,109963444289560),(91,869297544567791780),(93,127007083389107),(94,9408681746941068206234),(96,9408897926870947217567),(97,9150269673678358126647),(99,140203504623791),(101,1058448729051619482),(102,17114292407),(103,123159530381401),(104,7859231816389833957545),(106,1144051209583624360),(107,115463631965586241928658984),(108,115464222261397151128420383),(110,981888633555632283),(114,105563922063512),(116,869299193969549478),(117,67706967197418981246279856),(118,633901471185425953764293410992),(122,16712024175),(123,35810893939061172135690204600386142714716685172777),(124,210015244001311),(125,117111478837396),(126,7018411948854286449054533474811925),(128,17114710175),(129,554659404400850506356599685272),(130,628943666177924508726330835105),(136,7139648369266160711198169974931481),(139,571695480092067719622057701186631083827225),(142,31608652914094657182942788231968094600326681952277),(143,71637525804301904147398813),(144,115463041669793476415594524),(146,8671005645374336860327),(147,109959283679317),(158,4686036011203349536871),(162,16711950460),(163,1697926882466922551),(167,14295867595),(168,140203705983159),(169,100067035119783),(170,1139539912636768409),(171,11946778787),(172,9372067508911668371625),(174,14295670808),(176,7121285485099551572116),(181,13577366648683770945613),(182,13909417042062166655007),(183,1058448727910678691),(185,8519572781394271282157808829956128),(186,129206912098485),(187,7748766872050925800996781045530665),(189,1396146674501853231),(190,1697923584133357621),(191,93695551342177711003418671),(193,30830043577578349324943378),(194,1342130966160039973),(199,68009198638809090744451225),(202,8560329679583434801315),(204,8523251547150365376687),(205,71031291808899631072706723),(206,732897077100240021768232026137),(207,4686036001857164812333),(208,574473698252265855907775398024),(212,37783396443450692686225453),(213,36573843236356631646584852),(214,136904298733721),(215,96718677674059264596246557),(216,210015244132399),(217,970641708960975439207005126712),(218,1612358492567167027),(220,140752589430937),(221,864783497633407033),(222,36574064795469741308780599),(224,129208119910581),(226,70124486763725866201800840),(230,8518926508086191019344079694069812),(231,3542202753600092225566),(239,16644636777),(243,911194599560998528313946112106),(244,1139516820879220900),(247,100065759666233),(250,520003631430117401962870302020495412019228),(253,208915598581837),(254,9335110964320407085237),(256,1657385142991847469),(260,1058470170266607778),(263,8744625990132565426349),(270,71335294173757310892351652),(271,16644374633),(273,945862963887963545176170520616),(274,71637525696214962529476771),(276,1342104577746755623),(277,113645225834397578551697473),(278,1144037462735388731),(280,29233489513225319995195104603709084842662048235541),(282,128452426897000134244384806),(283,11879669928),(286,2535541388933966876749973437087772),(288,210473383425532540429361463324),(290,4612231007314922659913),(292,3579019672856392245281),(295,63478283581624862100347901476275224600),(299,38386973850978080128409625),(300,13577299093040092520489),(305,1711496509650378805),(306,905329640121639065),(308,136904768495769),(309,8670929080880995778709),(315,1787965339506991138),(317,8043636202882848866459),(318,22971952030670855738851349),(323,905329640121507961),(324,1139537712271237289),(327,1040437629546848425),(329,6490925728341436600904028160196656),(331,841835800299184657662648688691),(332,12544200351321898524740),(333,792374714829109685930913316909),(335,139103993036956),(336,77379554359468630784417945),(341,70124671222156655263391880),(345,117111747158178),(349,29017208394613598349279262),(350,64382458077957500022702242),(351,115463853326510728799494191),(352,114860939934220948762894368),(354,1071986469458370723),(355,4021836106215918444572),(372,127006546518185),(374,8043708262126758322346),(377,9335110964320004227225),(382,76472380352385195277770904),(396,117111478722722),(399,5030565002197725974164590453653668),(404,33551639448860288771932188),(407,7600905337914900496554),(410,113262651236539),(412,1148547113099468987),(430,77077064627628293817278617),(434,309521583406349527972099579929),(439,56498477667446865969014654612390993940),(440,112163139592379),(443,112162871140533),(447,112163139592373),(452,77380587377133459514654880),(456,13577299093040092684333),(457,13577348633185682726991),(461,13577348634285529899081),(464,105563317608481),(468,1765453939111059511),(469,9371810785588482990238),(481,1040437629077069993),(483,96717644530288698027581469),(485,846777347407585433),(488,13577290085840837943343),(489,5152316418058797682647630043562154),(491,140203705950367),(492,9408879919618994905257),(494,9445872488058130366619),(495,69823066997088299727077529),(496,628931575333132726761755623594),(497,206721608786008),(500,6490564214786651952120659947274268),(511,8744716069821694279861),(512,792310945099015232005712838704),(516,14094348402495188885598),(518,77379997081325300033585312),(520,229252805451826),(522,13577299091390355578949),(527,16913473748),(528,4464494904794943995929),(529,3858154158378456506668893356065914181950545938),(538,51509674169985534392068573060699299858),(540,12986944728738130272281),(542,140203504967873),(548,102265856712757),(553,123708548620448),(554,38387195238944507540611097),(555,9408708772937214582953),(556,4686017990757257322551),(559,9372081033455318335657),(560,589330793994095834606241013918),(562,1139540463197978817),(566,1697892797606461495),(591,15906545869),(596,210015244394575),(597,12175328522440708546626),(600,92367097372725),(602,14027391173),(610,12986944727639021781071),(615,92367500042293),(618,77379554390997676735004821),(619,71636234397104355530702997),(626,762597965935600999125800624178),(627,208922913775708),(635,4464548965035050205204),(647,29319255323512129057988617),(650,69519433296866425078251576),(658,140203705950383),(665,4464580490232441970761),(677,29017651170518961221894172),(693,98964167139381),(697,13624737989),(710,140204712665269),(711,314474551788383930695167729708),(712,29017651170518961222033452),(720,14295851208),(721,15906717899),(722,113262651236535),(728,140203706343611),(734,109959283810407),(738,869297544567791779),(739,1139541013624955033),(746,1711473423597674588),(750,98966449619093),(753,208915598319661),(754,64640729318281447511169430722506670106),(755,15436677210),(763,13208337187767436369961),(765,15772475573),(768,1148521271623303343),(775,98966516727957),(776,1711436585058607149),(782,16913375466),(783,38085258972482823352860702),(793,215511728971806),(797,13208350699117684908079),(800,13208440771110232514598),(801,1720444883556638767),(805,1062978720179380399),(810,139654017663206),(815,12765570287955625025562),(818,7121289989798891954336),(825,207273647194216),(831,13909417048110286037039),(835,1058472919918264490),(849,1860040527677186083),(850,130305819451548),(854,1139540463197888700),(865,6936791018366443921556),(871,17114800353),(883,3800475159739217780754),(884,213859441066002),(885,216058464321554),(886,9371999958216127406176),(887,218257487577106),(888,220456510832658),(889,222655534088210),(890,220457182003228),(893,126941897095516477280682037),(894,3481897),(895,106389051204313617334280223),(896,3547457),(897,139104932602037),(900,3252489),(901,213310356422684),(902,68311208678732970272776350),(903,217708402933788),(904,220457316237342),(905,222656205258780),(906,14905446649199556313122),(907,213860246470686),(908,824258248953847956),(909,217708537167902),(910,206716306989129),(915,3252501),(917,3514649),(919,3219739),(922,210015244214319),(927,7464199113295060534023777998610465),(928,139642339319867),(930,869299194237984938),(931,23576045938032805247467550),(936,3186987),(937,3219755),(939,1711436584052023325),(941,1720444883556851791),(944,207273646334012),(945,108208011494538635769610278),(946,3416373),(947,3449141),(949,1711436584387567645),(951,7527140881267735019690),(953,3449143),(955,139103321989301),(957,3416379),(959,1747605571018432571),(961,174277693636636),(962,309507981736482249234144673822),(964,23576414949485369715179550),(966,1139516821147672730),(972,3416411),(978,3481929),(979,3187019),(980,3219787),(982,229254751731762),(983,4686017986907892858936),(984,11806208975238779568175),(985,9372067513310050427049),(986,29017208394613598349262876),(989,3449173),(993,13577366648683770519593),(994,792319408539014751439955533856),(995,855785096552456355),(996,126456118951960),(1000,1878059875398467634),(1001,886458764565289310161276952617),(1002,869297544769216676),(1007,3514721),(1010,13490208921),(1011,11806208974139200823337),(1014,3449191),(1015,3481959),(1017,3416427),(1022,22972025817643301749407765),(1026,3481969),(1027,64079857656643871738970264),(1028,1693419986049572889),(1032,9298230999068712730826),(1035,1878069769794920477),(1039,1765463286167887918),(1043,123155503849561),(1044,15704498285),(1046,207266331328572),(1080,12175328513094859710533),(1089,102266796671027),(1105,869298094457921700),(1149,37783396443447942565027896),(1172,7859218306139835039896),(1173,471007293728267009061107150070535707639836),(1176,572015983528304702),(1177,112161730027669),(1178,16644882537),(1179,1693479915003781176),(1180,1720514711337255094),(1181,1035944470648791124),(1182,1117015867118518361),(1183,38388007003775089955766331),(1185,12987052816779058946080),(1186,206716307038264),(1187,83419239239165634297397269),(1188,623996741834759888695953424472),(1189,215509513912350),(1190,37783396443447392473645085),(1191,31132717844420014532444178),(1192,1711436585125814325),(1193,1720444884026351671),(1194,869299194237984922),(1195,140203236532417),(1196,139104127639708),(1197,3383607),(1199,1878059873988960291),(1202,12215083160),(1203,216059135492124),(1204,2878034374362090684444),(1205,140203773485214),(1209,13020651699),(1211,139101912670395),(1212,140754468823227),(1218,140203705983135),(1219,14131070751655731339368),(1221,140202833617086),(1222,140201558532283),(1224,139104932815041),(1225,8560329705973794463902),(1227,123159933780061),(1228,109961431023670),(1229,1697926886896394299),(1230,1724912745834782745),(1236,1711436584387829820),(1237,3088753),(1239,4464607518978239905880),(1240,3383679),(1241,38387859321729511548502072),(1242,207266465562686),(1243,103366442524835),(1245,3416405),(1249,38387859308217061452742711),(1250,139101912703165),(1252,36573400640615597048528916),(1253,227061969969262),(1254,1720444883154198590),(1255,1148524020402397338),(1257,3416445),(1258,37783396443445744883900445),(1259,4612231011163078885432),(1260,1153058409308233897),(1261,14295867587),(1263,4464607518428148195369),(1264,1139515171880214682),(1266,13490307230),(1267,210015244378174),(1269,4464548950739855417369),(1271,3449209),(1272,14295867593),(1273,572023680042254392),(1275,115465402853035462605004832),(1278,4464548966684787482649),(1279,846779545894019226),(1284,8781695141208057634921),(1286,1720444883556900943),(1287,140754468479157),(1289,7859231815839272812713),(1290,299612923976714479634269749268),(1299,1071984270166999079),(1300,1720444884026400823),(1301,1040437629345521833),(1302,4686017987458051539006),(1304,9334921797192333541524),(1307,13423149161),(1308,13825925294),(1309,17114833089),(1311,140753394999501),(1312,7121298996998348071081),(1315,32342123319906909152313362),(1318,13577348634283650588713),(1320,1693419986250801177),(1321,11363739320698083385380),(1322,11363460092572981239833),(1324,14093884488297558319159),(1325,15638257845),(1326,11806208971939237896224),(1328,9408686257138100986029),(1332,6896247072808300774437977976045602),(1333,16980082797),(1334,100064081485887),(1336,13577290084191100805168),(1339,14094177265709348806766),(1341,9298113881829974696000),(1344,210015244607582),(1350,842274297670394025),(1352,69520097636390697002270847),(1353,12986944728738600493129),(1355,93090424309049696622772249),(1356,116556621914203),(1357,1693419987324903509),(1359,855787295844262058),(1362,196819762872423),(1364,450664580426341551564208381972),(1365,37782510954696409776357408),(1366,4612231013362907709496),(1370,855787295844245658),(1371,123156108107928),(1377,140204712665271),(1378,71637488735172821102379162),(1379,1720444884026400827),(1381,36573843380489414056230980),(1382,218259165700130),(1383,572023680042516568),(1384,38387859380283454134116440),(1385,15168192699),(1387,15503999163),(1388,140204444229816),(1393,128656686538949),(1394,140754603040951),(1398,1144019870952112191),(1400,37782990633099318681886793),(1401,15385025960270732156983),(1402,129208119943349),(1404,1878129700360372349),(1405,1769956439361036347),(1407,923343489412317364),(1408,1076488965346123938),(1411,15906717853),(1412,14094177265709348806750),(1413,14094177263506634424379),(1414,131407411994782),(1416,167680758104094),(1420,1058450378654703779),(1423,13208364209916567019555),(1424,1711436585126076507),(1428,7464694290217468974271420028043311),(1431,7158192487895150117023),(1432,4464607521177330122808),(1433,1720444883153985567),(1434,1720444883153903647),(1435,11437481256048577101871),(1436,58337681405931763935813792),(1437,1711436583984865309),(1438,1711436584387518493),(1440,9335110951675620638893),(1441,84628054252211733449089043),(1443,4612231013361833705528),(1445,139103993340097),(1447,1117015866313211993),(1448,1765480880367058974),(1449,15772180658),(1450,15772065955),(1451,14093884482799194824759),(1453,1697996713200402614),(1455,131407344877727),(1456,14094366416893698367582),(1457,2089050),(1458,15772115107),(1459,1878057675569782834),(1460,120410818904216),(1461,819747501359702073),(1462,7859182271295569412253),(1464,15772082339),(1467,11437260581316170539046),(1468,130307833028780),(1469,13872771297529086025832),(1470,105565599555647),(1471,475423987851963028988982951956),(1472,13577299093040092782665),(1473,1032282),(1474,8744603470484557111450),(1475,22971951954095916701679640),(1479,2804229396314603143186),(1484,14463967798671240970270),(1486,38386272807148185243189276),(1488,12544222869319833788441),(1489,102762273749971679968665625),(1490,13577375652582879780905),(1491,139101912670389),(1492,959372836052836505),(1493,37782916801080430097506354),(1495,1040456322787778709),(1496,12986944728738600394777),(1497,4686017987457850138680),(1501,911194599339529463560217116776),(1505,111229809489688659112222828),(1510,1499160),(1512,4686017990757257560120),(1513,1720444883556589615),(1514,1878059874593038386),(1517,139653010899039),(1518,1646694),(1519,124835942883499305475727394),(1520,136904298733749),(1522,4612231004565740724277),(1523,1720444883556589623),(1524,140202833617079),(1525,1769967986112372780),(1527,14130485216627722174490),(1528,1720444883825025079),(1534,210015244525647),(1536,7646740798820972926198799336480831),(1538,140204713033953),(1539,105565196853305),(1542,96717644530287048760139807),(1544,1720444883153936415),(1548,15704514671),(1549,1035933475935215680),(1550,105557210390581),(1551,12544200349672429494291),(1552,1693419986855043128),(1553,115465402853035462873514063),(1554,1892424),(1555,1720444882952659003),(1556,9371954865034578108441),(1559,9334921795542864658580),(1560,37783396411918896480059445),(1561,9334921800491271078058),(1562,15436079215),(1563,36573400640615595303673875),(1564,36573806514019564524101685),(1565,164712784203381060304669810682378391371804),(1566,633902076091179209434537353301),(1567,11437553313642615029791),(1571,869297544567824553),(1573,15503573150),(1578,216059739791394),(1580,115461787773152000958267451),(1581,945879886450947027661186547759),(1582,1035926878865449012),(1583,210015244607550),(1584,12765709898993914953754),(1588,57430913249738698901356693),(1590,11806208975238511042597),(1591,13577299090840599732272),(1593,12544348970109601751060),(1594,1253430),(1595,1711436583985127484),(1596,1139513522209980564),(1599,7261894951168312435797095747092527),(1604,102764302914341634648457269),(1605,140203504820414),(1606,1693419986854805529),(1607,8120705081),(1609,7707630123939681408462028938928172),(1611,1396185707433099319),(1612,10330613577174810533913),(1613,1720444883825385534),(1616,140204713017569),(1617,9408893446362339197102),(1620,56826302738956096959217826),(1622,11363739314099805511700),(1623,105565801291950),(1624,130305551278274),(1625,2878034384807786692636),(1631,13020602547),(1632,1148554809680863401),(1633,1720444882751332383),(1634,140204712976577),(1635,102762089264516544363470873),(1636,140754468823221),(1637,140754468430005),(1638,15772475579),(1639,13872496532316513378359),(1641,1139515171880214698),(1642,124808261599429),(1646,126045163873535462872596498),(1647,206716306915401),(1649,1711436585125814331),(1651,210015244181551),(1654,102763306749625409194270793),(1656,1711436583582212125),(1657,1711436583582310429),(1660,13909408017268712341533),(1661,14094969866802938118191),(1665,1711436585126076501),(1667,878300893853974677),(1668,7121289988698977624212),(1669,9335124487216131694765),(1671,139104060137653),(1672,11476992165),(1673,126941897095547263807578165),(1676,89464347849000257130405926),(1677,93696437038120666986373161),(1681,4612172439626495467540),(1682,12544231877069045932052),(1683,810737553594581141),(1685,4464598507928680857648),(1686,14020088499305101926459),(1687,11363757335096324431908),(1689,14093884482799194873915),(1690,140754468479163),(1691,140201558532279),(1692,14027415752),(1694,140754603040975),(1695,1139540463197888693),(1697,140204444573889),(1702,2097407),(1708,60755311630180695435149465),(1710,1711436585126027349),(1711,864779649745617045),(1715,100066162573461),(1717,70126220951325229083672742),(1718,9335124487216131555484),(1721,1612415117818658914),(1722,206716306890825),(1724,11363487116369768685587),(1726,103915929772194),(1727,1693419987257532469),(1729,32946032777861764011687964),(1730,126455112474729),(1731,126457259958377),(1733,8523323609692205654185),(1734,1117019715409215577),(1738,864791194214801465),(1740,1693419986049474585),(1741,12080586809),(1742,105563384913977),(1744,9408668240540568248486),(1745,97318457376933),(1747,855784546662473897),(1749,1693453525650972760),(1750,9408974521052444491966),(1751,14227824723),(1753,1040435979809628329),(1754,130303403532450),(1755,869298094726373530),(1759,7121289991998116544671),(1764,17114652855),(1767,13825851545),(1770,15503630515),(1772,846777347407716521),(1774,102816283967647),(1776,51509674117993261889267651377434443794),(1777,29017651170518961557438492),(1778,139104060276923),(1779,123159530414173),(1780,9372085536505458327739),(1782,15705358447),(1784,15705358435),(1786,128658296529007),(1787,1720503715952058430),(1790,64382827035356422594650261),(1792,102265185853589),(1794,1144037463138140328),(1796,1062978719843868847),(1798,13872816334623797616744),(1799,76775608143162755324870819),(1801,16913350765),(1803,12886278193),(1806,105565196886077),(1809,123153423212629),(1810,208922913775676),(1811,7121267470700773654676),(1812,1139516820879220884),(1813,1612347497383387177),(1814,986394983572717723),(1815,1693419987324641335),(1817,959373385405841557),(1819,100616992211102),(1820,100067638714425),(1821,13020446869),(1824,11584848046354197815322),(1828,1058449279075770522),(1829,139104932602039),(1832,1711473424000327772),(1837,981874339568910491),(1838,9371900854832117121108),(1839,129208120000699),(1843,105565600006207),(1847,8633941019887630368831),(1848,945855711513664509613915856992),(1852,1720480623255085150),(1855,123153825914971),(1857,15503630499),(1860,7084387493899106459752),(1861,139654017630367),(1863,68310876637340193592213667),(1865,1720477320760508481),(1867,1720514708115996782),(1874,140203706294465),(1877,846777347407683748),(1880,14631010459),(1883,13577366648683972329520),(1884,115461049885357062149365854),(1886,7379562422875380580415),(1892,1058463023441027221),(1893,113811936993429),(1894,17046560871),(1900,8707921675710759395486),(1901,105565331120191),(1903,1062978719843999914),(1904,15168135349),(1905,1058450378587398298),(1907,13577299093589781389353),(1909,8486367065098930667583),(1910,12215287859),(1911,954852741670437013),(1912,846779546430947482),(1914,136904701190297),(1915,108205576227017358930927714),(1917,116561655308377),(1918,1008922878186299481),(1920,1720480622986649694),(1921,1697962624849797214),(1922,9372062987717371166783),(1923,128656485195973),(1925,116561655562329),(1926,105561236906039),(1927,4612231011163079114812),(1928,102762089264516544363667485),(1932,1035932929870848162),(1934,102762273731957281459183645),(1936,105565331071033),(1937,309521583074398219282258567193),(1943,116558635663509),(1944,945892580172066512959338840095),(1945,15772082357),(1946,7707630123940124206880991633326124),(1947,210015244263471),(1948,13208440771110232670287),(1949,959373384130699413),(1951,14295670941),(1954,13020446873),(1955,77379554359467530467483801),(1956,7822320312739561152576),(1959,886441843551989960257565425762),(1960,1720444883556638775),(1961,96718529974004236287385648),(1962,873802793664045225),(1963,873804443334140073),(1965,1693459025222377560),(1966,846779546229661850),(1968,83571004612693),(1969,93094372344644627551658034),(1970,13490364595),(1974,1396182409099534389),(1975,1693437030896042069),(1976,136904701305001),(1978,93090424430653484034334749),(1980,14094370921041806483550),(1984,106390158035979637336055839),(1987,13355938164705535516714),(1988,61146719128683379337840900113948721180),(1991,70729171052474814881349786),(1994,15772115127),(1996,1747420847360221218),(2001,128658297348258),(2004,140752589594824),(2008,17047568495),(2009,11437553349376742957087),(2010,100066833408057),(2012,1720498211481411646),(2013,1139547610426122409),(2014,123153691680859),(2016,1396218147589521463),(2017,1044962122311016623),(2022,127001713975385),(2025,1040448624059105429),(2027,207265123336295),(2028,1711473419906547771),(2029,93695551328668561455898671),(2030,13490307225),(2031,196828017287272),(2034,129208119943351)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43ec8bb10f91 0x246c297806b1122 0x24742a7805d1c96 0x12c01388bd00c6) (w 0x23cc02c89010086 0xc0c548405380a6 0x9c13486930f66 0x2474025855d003a)) (q (w 0x2da202cc0530022 0x14c00e804b035a 0x242402a8058803b 0x7600e8053004e) (w 0x22f411685cd08bd 0x112c00e807f004e 0x2232029c6990086 0x9c45e8d2315e2))) (q (q (w 0x28dc16780570086 0x2b6427a882901ea 0x444808d431982 0x12c00e807f00a6) (w 0x8b2029c0430896 0x14c48d806f198a 0x12c01388bd00fe 0x14e00e80430896)) (q (w 0x107c00e8cc50095 0x9c72e405980a6 0x14c48d800d00b2 0x229c16a8c9680bb) (w 0x17477a8f7110a6 0x1dc402c891d003a 0x14c00688890002 0x17601388bd1236)))) (q (q (q (w 0x7402c8fbb01a9 0x223a02cc04b00ba 0x2a4c3ed87bb1912 0x397202ec54f0a56) (w 0x12c36d801d13b2 0x514029800d0d9e 0x13200ec02700b2 0x265c4848bdb187a)) (q (w 0x264448086d7123a 0x74479800d1236 0x246c2c680130096 0x12c00e88f3001a) (w 0x1a4c02a8bda801b 0x745f0830d004e 0x1c0c00e40138096 0x14bc22a40278096))) (q (q (w 0x10c48481591202 0x9c5f0891b0026 0x74006859f123a 0x112c34985d70096) (w 0x12c00e830d0086 0x741868ad90b3e 0x74006815d0096 0xc3452d8692801b)) (q (w 0x3448a804b003a 0x3436f84d4801b 0xcfc06e83448027 0xac758401d9bba) (w 0x2462013cf8f03e2 0x9c13d4043801a 0x55c00e40279f1e 0xa2c00883cf004e))))) (q (q (q (q (w 0xbb41218150803b 0x7401f83cf0022 0x27bc3418762803b 0x246a013c00d0fda) (w 0x235a01fc9091642 0x346ca88ad0186 0x13617a8c8c8097 0x14e006808b1279)) (q (w 0x15648483a10aed 0x1661b181191555 0x24d2031c1651d1d 0x342ec406b801a) (w 0x1fe00685d280df 0x217a040c00d1241 0x3444a40c3801a 0x34e00688f88193))) (q (q (w 0x1b7206ac00d0dc9 0x3445640dd801a 0x3d6006832081e3 0x1b8a084c00d124d) (w 0x3436f410b801a 0x4ce00683248263 0x2d3a09ac00d0645 0x346f44141801a)) (q (w 0x526006831e828b 0x87a0a5c00d1e09 0x344a4414d801a 0x55e0068dac82a3) (w 0x24f20acc00d03bd 0x346c6415d801a 0x57e171885a801b 0x24020c5cefd07c5)))) (q (q (q (w 0x194469b41a58a52 0x34e49d80d2834f 0x10a0d6c8270085 0xbec0e241b79c72) (w 0x71601d870c8387 0x66a0e5c28b065d 0xf04520419b8522 0x7562dd85f683a3)) (q (w 0x67201ecdbf0079 0x441ae419d8b92 0x76674480428023 0x163a0efc5051e45) (w 0x14d4001420b86ae 0x84633a84348007 0x542109c2d7057d 0x136402e41518d32))) (q (q (w 0x85e2cb8e0e80bb 0x45a01ac5350069 0x11c4480411784a2 0x8ce23c8900843f) (w 0x240211fc4771201 0x2fc48040c5818a 0x2e605c8900817f 0x2402128c4731201)) (q (w 0x148c480425b9c5a 0x9b6290890084d3 0x2a137c51108f5 0x144472d400b8a22) (w 0x26288800884f7 0x8a09ec6090279 0x151402c40238b86 0x85e10b865480b3)))))) (q (q (q (q (q (w 0x19ba0dac5b90369 0x35aa146c66b091a 0x38da0cbc597032e 0x9242bb42918122) (w 0x153429889688493 0x143c4a185770aa2 0x141c227844d082a 0x19bc12a8201149a)) (q (w 0x186c3574255899a 0x27c45b2897700e6 0x146c3d48870854b 0x44c2b685691296) (w 0xcb428f41138912 0x1e6433b86750bda 0x92469542a98fe6 0x1cfa124c507099a))) (q (q (w 0x183430581190652 0xb2e36586c4857f 0x2422168cb711c6d 0x1e943ef8ded04aa) (w 0x8ac4108823100a 0x10ec471814100d6 0x301402188d116c6 0x8ae3638d371586)) (q (w 0x1c62169cfa30cf9 0xb4e14182d31dde 0x70c27c84170b39 0x10ec03f801f0556) (w 0xe2c65782d30cfa 0x2b0c141822b0d5e 0x1b1c69b86071e66 0x12f432c422b8116)))) (q (q (q (w 0x25aa115cf330456 0xaae1158e130122 0x384c15583d705a1 0x8ae6e4888f0456) (w 0x2932063c0c71c25 0x2094402870100ce 0x21d434489eb1042 0x10c0d68859117a)) (q (w 0x334c167890911a2 0x91c12180e91b42 0x31c65085250c4a 0x8ac1ea808b1b4e) (w 0x1ac303888f0506 0x3b2c13440679b92 0x150466340c795c6 0xad417d8d108457))) (q (q (w 0x334c4f08f2f0562 0xb401e424386f2 0x3d74016403b8076 0x9ec03842479de2) (w 0x153c0e640718016 0x1834305870a839b 0xad679782468557 0x2f7a168c0c504d1)) (q (w 0x96c13442d38d46 0xb6636c858285ab 0x18bc2db84fd135d 0xb7e10f826c85b7) (w 0x26c42a7852f049d 0x2c4406b424f9032 0x1acc33782010362 0x9b2172c5550aa6))))) (q (q (q (q (w 0x2fc13442e7847e 0x8fc2fe42eb8062 0x1c744d5839a85db 0x99c10d8f4685e3) (w 0x188424e82d885ff 0x4b430e86d905fe 0xbfe24f89c485b3 0xbb2181c9cb1031)) (q (w 0x2e62176c5930c92 0x2d42182cce7166a 0xdc459743078c6e 0x8cc10f83350082) (w 0x164c16285fd047e 0x19246e7430d8c96 0x156a186c64b061a 0x1f3c12f8033006e))) (q (q (w 0x16242d340338ebe 0x18cc12fcb1f0dde 0x2bc05989670e1e 0x13c2058c5b90162) (w 0xdaa188c53d082a 0xc4e2a0853d0f06 0x19ec2cc825b0685 0x1040628ab4862f)) (q (w 0xdb4176864b066a 0xc7629a8baa8637 0x19ec2cd85990579 0xc7e2cd8ca8857b) (w 0x86c13683dd04d1 0x1ac408586a70d56 0xa7c07384f48437 0x1abc134826d0b46)))) (q (q (q (w 0xc862d0826c81cf 0x9b2073c9cd01cd 0x86c07389c5029e 0x3bc35740e7939a) (w 0x6aa0a7c03109ea 0x86e139814d183a 0x58c0c38261037d 0x38ec00d8fdd014e)) (q (w 0x29e01584370c1e 0x3f7413d80bd1179 0x301c307821b0112 0xac02b8b63111e) (w 0x35ca05ec4371c76 0x189434188210fde 0x52416782c90d8e 0x3d945d38167136e))) (q (q (w 0x1ac4f886cd017a 0x10fc21b8e3b1be2 0x2d7c08040bd8086 0x1ec5d38eab1ace) (w 0x38ec05e80a702c6 0x29e4f8843f086e 0x1a2205ec621029d 0x252a080c06b0ce6)) (q (w 0x153c5e841498aa2 0x45608a8cb2829f 0x25dc1f883f308fe 0xbd442c4163868e) (w 0x10c03d818791a2 0x98608586aa8437 0x29844c6843f1945 0x2d5415942f58876))))))) (q (q (q (q (q (q (w 0x188405384f48647 0x2bb44d940a793e2 0xc9648e81411212 0x13cc35784171961) (w 0xcb61d18c5e8653 0x3ae2197c25104d9 0xe844a1433b8a9e 0x1164452433d91c6)) (q (w 0xd0648988cf0dda 0x72c07284d10af5 0x13ca1a1c1e113fe 0x27fa063c26d018e) (w 0xc4063834312ca 0xf413d434393e2 0x37da01ec1e113fe 0x10fc576806b130e))) (q (q (w 0x9ee0218329123a 0x1abc10a82c90495 0x10ec020819303b6 0xd0c01e827b0122) (w 0x59c65f82af042e 0xc42798319085a 0x64e03e832913e2 0x76e19d8e711219)) (q (w 0x1ec27a819304c1 0x37b477389148327 0x1aba10bc8d110ea 0x64c19486ab014e) (w 0x64e25c8686814f 0x29e0538f3f053d 0x29c27a82a71fa5 0x4341f988d08497)))) (q (q (q (w 0x37dc422857b0e02 0x92c279849b123a 0x2bb45d383470436 0x13d2125c0a706f2) (w 0x29c1bc80c7818e 0xde4021821b064a 0x2e9c4f8824b014e 0xc8c5d3424b814e)) (q (w 0x3282125c0a70496 0x9ee5d386cb147e 0xfca125c24b014e 0x209438089090742) (w 0x23440a081590d12 0x86c4f883471cce 0x29c5d383790086 0x43c08a424b8496))) (q (q (w 0x15ea087c3f107e6 0x13cc048849b025e 0x29c5d3824b0716 0x4640fa884c822b) (w 0x3e411381cf0236 0x3e635c86b713ce 0x3e4097cc2910c5 0x26c438083f107e6)) (q (w 0x206c40c88250ef6 0x3e45be891c81f3 0x504342847f068e 0x2e9c10d8043022a) (w 0x7d646880a706f2 0x1c041f98fb9025d 0x4be40c88251362 0x213414981170445))))) (q (q (q (q (w 0x39bc1ce8db31176 0x45e1ca81db1d7a 0x76e260854d0ae9 0xd1c09781171239) (w 0x20644d889ef06f2 0x10c34288250e02 0x3ccc10d81150282 0x2344053824b03ea)) (q (w 0x4560538ba713e2 0x45e0a683d900d5 0x3ccc6e481410201 0x92c08a827b13e2) (w 0x29c5d380430436 0x177413440a780f6 0x45658384d68203 0x223c35783471551))) (q (q (w 0x13d402b84f3022a 0x45605381b702b2 0x397c03f81a116fd 0x349c2198d7d15fe) (w 0xca41a380ef1a0e 0x7c05380f502b2 0x45427a84f300ae 0xac03940f58086)) (q (w 0x45614f8e490057 0x3bc1bd8d2700e5 0x13d4077c5dd022a 0x2f45c286ae822b) (w 0x37da097c97712e6 0x307414e41a1887e 0x22f40d0883f0ece 0x223c097888315da)))) (q (q (q (w 0x10b44f881b7123a 0x22fa0fac0a709e6 0x6ac1a4889b1ea2 0x10fc0358c5d1836) (w 0x86e44181b714ee 0x1dcc4478f6d114d 0x20fc10d891c8447 0x7d40778aed0446)) (q (w 0x29c27a80570bba 0x26740d0421b81ea 0x2f9c21f80808343 0x68407788bd133a) (w 0x247406180c909ea 0x29c10d80f10296 0x2d9417940c381ea 0x2ebc20b8ad28193))) (q (q (w 0x3c476d8df681e3 0x56434188191362 0x13d405381b7123a 0x2352078c0c309e6) (w 0x20641a489b118be 0x223c45e86830356 0x15c44181b702b2 0x3c457680a709ea)) (q (w 0x231c2e18a1481eb 0x3d444c88db11da 0x29c0db80f11106 0x180a078c4f500ae) (w 0xe34106857319aa 0xa7c4ac80c915fe 0x13d4279807901e2 0x3c602180c3014e)))))) (q (q (q (q (q (w 0x3d64f885c71bc9 0xcfc027847d04d9 0x25cc4bb81e1007a 0x240fa403d8062) (w 0x15c4f8803d018e 0x13cc2168f3b00f2 0x2606184f501e2 0x10fc1348e8b1c01)) (q (w 0x180c2ff8edf04de 0x3d44ac859b03c6 0x3cec03c89f10062 0x2427a84f3085a) (w 0x3532004c0f10186 0x26004803d8d96 0x10c407785dd025d 0x15ea027c4f3085a))) (q (q (w 0x2446af84f3096a 0x13cc229800909ea 0x13d400480911abe 0x1a12004c0090116) (w 0x39fc19040799e06 0x1e2077c0090187 0x37d203ccc070282 0x26c435a8079011e)) (q (w 0x301c0a086851032 0x1e6053800901de 0x1e404580ef1e01 0x16f404288e481df) (w 0x27bc34286830a0e 0x1e448480ef107e 0x10c0538009180e 0x24085897880f3)))) (q (q (q (w 0x238a03cc91d00f2 0x20fc4f786850a0e 0x301c73f89091612 0x26c469988bc81df) (w 0x242428386851032 0x2403c8321180e 0x95c05a40f1814e 0x24240788887116a)) (q (w 0x2403c832101de 0x247402188d1014e 0x27c44bb826080f3 0x3be08084f4816b) (w 0x2d603c80090169 0x189445e8bef1615 0x220c5768d6d068e 0x22c2cd81e304c2))) (q (q (w 0x177402889330172 0x2413480ad1c02 0x2d406389f1014e 0x1e4279842d09ea) (w 0x14473f8e7880a3 0x61203cc009016a 0x1c8c3a886e917aa 0x4e40598221128e)) (q (w 0x39047a9829d0662 0x9cc1ce834914a6 0x1dec380804d117a 0x20f4422876713de) (w 0x138c4848079107e 0x2d4028888f180e 0x10c46880a70012 0x14c41f4404d923a))))) (q (q (q (q (w 0x1540ed85510a5a 0x133446883a1067a 0x14647189090a0e 0x2d8c6e488a7010a) (w 0x1c0441187df111e 0x1340ac8683104a 0x1560538009180e 0x3240288f95114d)) (q (w 0x238c48482551bda 0x20144478b6311a2 0x208c3ef88210f4a 0x1a0c02a88250e02) (w 0x5640538009180e 0x10dc4b94051809a 0x27c44bb80bd05ea 0x25ac21b8b2e80ab))) (q (q (w 0x144152805480f3 0x1a12028c043009a 0x3f34484405582fa 0x372473388a700aa) (w 0x301c028804d111e 0x1c5202ac0a70012 0x1ca402440b58de6 0x145c09c89fd0de2)) (q (w 0xcc42708519015e 0x1eb4529829d1c82 0x9cc3b2877b16ce 0x3f5c34140498692) (w 0x2454603891700d6 0x842057c0a700aa 0x229c024829b008e 0x1d9452982731cce)))) (q (q (q (w 0x3e62024c8d1117a 0x2e637586e901ee 0xe4a05ec1370b55 0x2b3405c871b040a) (w 0x30e463f84e1017a 0x2e64848c0d0692 0x18cc335828d0c2d 0x1c375825d0ff2)) (q (w 0x2f32003c13b0dce 0x294c1a480071af2 0x1c443948946800f 0xe6408d8393066e) (w 0x31b452e820503ee 0x303402480b9000e 0x1fbc4ad870114a6 0x1d943bd8b67100a))) (q (q (w 0x206c4108819104a 0x176c03586830356 0x24541398349015e 0x1544688909117a) (w 0x242718699180e 0x29c026888f16c6 0xe643d8400780a2 0x1e00380428013)) (q (w 0x229a024c27504ed 0x234448b891d065a 0x3bbc7978ac4809b 0x8c1c8896880a3) (w 0x317c07f86291e6e 0x1c47940559502 0x2be0458242814f 0x26c462f804d072a)))))))) (q (q (q (q (q (q (q (w 0xa140038d751032 0x2e648e80a711c6 0x19bc03283eb0135 0x15404584a910b2) (w 0x2e0462f8c07009a 0x26c4395888f11a2 0x208440c8823100a 0x18a40ac85011aea)) (q (w 0x1c05c88f311c6 0x1560218917123a 0x26c404dcb7d18bd 0x266205cc91d1032) (w 0x23cc6ba88c908b2 0xf8c78581590c52 0x23f46ba88ec817b 0x1c02180b9017a))) (q (q (w 0xa7a02ac91700aa 0x9a410f80bf12ee 0x2f666180b984da 0xc416a80bf1c91) (w 0x9b410f823312ee 0x15740e78e928193 0x8c14d896681e3 0x14cc770888f1dda)) (q (w 0x206c3b28d0b0192 0x3f046ba88250e02 0x24542c98625114e 0x35d440c895b0c5e) (w 0xf3459740f5860e 0x72c0f581ed0082 0x3de045885902c6 0x14cc57d810f1799)))) (q (q (q (w 0x111c07b88bd01e2 0x18d40ac80f5088a 0x26c431789150c6e 0x35d441287011032) (w 0x1c02a88f311c6 0x70445340f1860e 0x2b47208c97111e 0x330c05e88bd04d2)) (q (w 0x26c44ad8c8f01e2 0x35d440d88190ef6 0x18bc47988e3122a 0x19ba05ec055000e) (w 0x26d46ba40f18f6a 0x2f605e80a711c6 0xde412183cb053d 0x3f9448a40f58516))) (q (q (w 0xd6c7b140f7914e 0x6d401189690116 0x323c07b888f1766 0x1d940ac80c90a66) (w 0xf8c41087ef1036 0x1c1458b4101ea 0xe8c0538a6d11c6 0x49c1ca83a7074a)) (q (w 0xe7402a88bd014e 0x10c48e88d1017a 0x15614280ae8047 0x229c02a83951261) (w 0x1c468891508b2 0x1540a540af922e 0x2044988007072a 0x37d403580af0212))))) (q (q (q (q (w 0xaea040c023087e 0x385c1d3866f0952 0x18a43058c5f1e6e 0xe4411485a8815f) (w 0x20143f787530bd2 0x208433f881f0fe6 0x2cc45e889f31036 0x24544478c071afe)) (q (w 0x37d40358df111a2 0x10fc1938043122e 0x12205ec0230102 0x1d1c26c87d1000a) (w 0x16a479c81cf0e36 0x3cdc48a83a70346 0x11645e886b7015e 0x26c441087ef100a))) (q (q (w 0x245c341881b1032 0x2344479888f180e 0x1ac6fa80bd0086 0x1c040843f1be2) (w 0x2474011844b0aba 0x12604d8916800b 0x1aa040c45918e9 0x2164040809b887e)) (q (w 0x2b1c41f89ef1012 0x23444798fb1117a 0x2be4f98bdc8103 0x1402180811239) (w 0x3c2002c023000e 0x2ec6b54081851a 0x2ee2c985cf0322 0x245205ec43f0045)))) (q (q (q (w 0x20644d888a71ea2 0x68c00c40c98d06 0x2164099850500ca 0x154166888f0116) (w 0x27cc2d6839502e2 0xa2c47989151d9a 0x1c6c38480bd0192 0x112c5d98cc31e6e)) (q (w 0x20644d888210fde 0x1c34188230e56 0x1405c80230136 0x2df40574005923a) (w 0x234448e80050046 0x1602188d1191e 0x37d445080d308b1 0x136429b8f108047))) (q (q (w 0x1d9427287ac80ab 0x1094169870a815f 0xde413040bd8852 0x315478e40c9800a) (w 0x132069c94b1876 0x1a1440c89b1011e 0x10fc77e408f980e 0x1400380c9011e)) (q (w 0x23c024891c811f 0x27bc21f83e28093 0x23cc7118049107e 0x19ca024c007000a) (w 0xd02047c04900d6 0x14c01140c980a6 0x1a0448e80c91536 0x13f4467402380d6)))))) (q (q (q (q (q (w 0x1a0401180539196 0x14003806b011e 0x2422011c0430092 0x16d45044049800a) (w 0x32666788a6811f 0x13342268f810481 0xf1c21f815911c6 0x33244478eed0536)) (q (w 0x1c0445383a305ba 0x20943b287a50fbe 0x32440d88211046 0x29c27e80230216) (w 0x247431b86350092 0x32645e640f1800a 0x1cac664888f01eb 0x3c40478a9b1046))) (q (q (w 0x164c002810b0c4a 0x23e02480a70046 0x223c07a8a29114d 0x3c661088230e56) (w 0x3c207ac43f02b1 0x2b1c45e8af5180e 0x8c48e80a7011e 0xb3c05d408f8092)) (q (w 0x2a6c61080c9029a 0x20fc4f7818b11e6 0x8c0028007011e 0x3322024c8d10092) (w 0x8e01180050216 0x23e48e80491869 0x32cc100835b0801 0x132c60040bb92d2)))) (q (q (q (w 0x3dd478e40f18a7a 0x190c07880ba81ef 0x26c441088050d6e 0x3dc41287011032) (w 0x206c4dd876509fa 0x2f4434185550aa6 0x23c4798915111e 0x1c0118c071212)) (q (w 0x1240358005123a 0x229a002c04311a2 0x234453402394b2 0x11432f40499e02) (w 0x13644dd879909d6 0x4641a683f2808b 0x23e71180a6811b 0x2ee45084fd1149))) (q (q (w 0x332a078cccf1211 0x2cc0c140f78d96 0x9e400487e70666 0xb7423686848013) (w 0x3dc45e88d1114e 0x45c34040b3800a 0x69c16540f787c6 0x1ac7ef4101980a)) (q (w 0x3dc41087ef0202 0x332400280b3122e 0x1c6a059c0050d96 0x15da080c3d10dfe) (w 0x170c2668249057e 0x334c1ca8047171e 0x118c2338601005a 0x31e412380ad0a3e))))) (q (q (q (q (w 0x15c48b8379050a 0x1bfc16e84d91392 0xb65b1852b098a 0x291c31681d30bd5) (w 0x1ba41a5894b0556 0x1f445ea80090dd6 0x2345bb804704f2 0x13140168e67117a)) (q (w 0x1f7c38084e90dfe 0x1fcc4af880512b6 0x27244dd877b0f32 0x208440c8823104a) (w 0x136429582dd1036 0x23cc48b88a70192 0x2d8c00388d11212 0x90a004c0b3000a))) (q (q (w 0x1c1bc83cf0022 0x402008c283000a 0x119c5c786ef0b86 0xa04154827f08c6) (w 0x37c2016c52b098a 0x13a401687ad1b92 0x208c4dd88050fbe 0x136407b881b1042)) (q (w 0x23cc48b88bd0a56 0x2d8c03388d11212 0x1c0048011052a 0xfd2004c0b3000a) (w 0x46c11584271966 0x6f42d58231129e 0x3782008c2dd008e 0x44016c6750826)))) (q (q (q (w 0x1ac48a8395008e 0x1bfc2628af50d8e 0x256c3ef870109d2 0x209427b89bb0fde) (w 0x206c41088191046 0x14ac06484d905ba 0x234448488f3114e 0xde414280c112d6)) (q (w 0x2414a8b63000e 0x2d2008c0b3000a 0x13140168411027e 0x11c2748b770dfe) (w 0x1eb44dd895b0fbe 0x206c40c882309ee 0x136429582dd04f2 0x229c73388bd0192))) (q (q (w 0x44468890911e6 0x242ed8b63000e 0x2479980b3000a 0x4601e80048013) (w 0x260218009011e 0x2612016c54d0291 0x59417e403d96be 0x1c6a023c3791c92)) (q (w 0x131461b86ef02f6 0x14ac37f8bd512be 0x13644848917114e 0x1f7c40c895b1036) (w 0x3bb446886851046 0x24008888f180e 0x23c0028b63014e 0x2cdc30f40578022))))))) (q (q (q (q (q (q (w 0x50c1cf8234811b 0x19bc5c78113027e 0x10546598f8907d2 0x562047c413100a) (w 0x234047809b8136 0x1eb461b84e9098a 0x3bb4453852b0dfe 0x1e6441085db1212)) (q (w 0x208c3ef881912b6 0x26ec02a88250e02 0x167c46886851036 0x2d8c35888f3180e) (w 0x2365b18daf111e 0x1c6c047cb6719b9 0x1bfc262817f186e 0x3bb445389150a56))) (q (q (w 0x23cc26c88d11212 0x208c4ad87df011a 0x2d8c342881b1032 0x15c0678c07111e) (w 0x240088005000e 0x26ec5d08bcc80af 0x1a1440d890916c6 0x301c0538057111e)) (q (w 0x33c00280110012 0x160218011000e 0x2d6c34240078eee 0x34d45a58007036e) (w 0x1a92004c0050db2 0x34fc0f4807d093e 0x183a008c4f5000a 0x27c42328b070116)))) (q (q (q (w 0x1b6427a80111f52 0x2600480051696 0xe54136820f16f1 0x2d2c002401198be) (w 0x23669a800480af 0x264353849904d9 0xe5404684490602 0x1436c8fb10d6e)) (q (w 0x1b6469a408d911e 0xa1c6d540a7800a 0x24e441f89ef07c6 0x24e2056c005014e) (w 0x1a1440c89b1014e 0x202053c0ad036e 0x6c41178259033a 0x22c3c4887510b2))) (q (q (w 0xae41f283271456 0x2b65408c5f01fe 0x154056828f0891 0x2a0404683950aae) (w 0x201437e89b118be 0x206c41088191376 0x29c002855d0d02 0x245c7d8800911e6)) (q (w 0x2607a8007111e 0x1ac6f889af1229 0x15c48e8fb10012 0x1aac17f86a68013) (w 0x1ab202ac0050db2 0x216402bc00505b2 0x141b988f30a0a 0x23cc2808c24811b))))) (q (q (q (q (w 0x212a053c00900aa 0x26c4426885d17e2 0x1a0c47988190a0a 0x1ac0048055011a) (w 0x23600381b7014e 0x223c44180af11e5 0x23402b834706e6 0x1c0db86831036)) (q (w 0x37c40358009000a 0x212a003c055014e 0x141442d884713be 0x1c0dc8df111e6) (w 0x1436c8df500aa 0x145a580a70012 0x134c2d28098800f 0x15e4002830109a2))) (q (q (w 0x3c2a02bc0050db2 0x15e00480570116 0x22f428284cf1091 0x3bba046cd351cba) (w 0xe2469f8db50256 0x1b6471481e905f2 0x1436c808d000a 0x2402a800700ae)) (q (w 0x1e48e80070116 0x181c6fa801103cd 0x2db40a282890016 0x91c01d81611c66) (w 0x311c05b85c5050a 0x201400283090706 0x2640c89b11042 0x24e2005cc591175)))) (q (q (q (w 0x1c40c89b10012 0x240f786888013 0x30c540400982b2 0x13d44b98c688077) (w 0x39c6fa8395088a 0x181c01d890d1776 0xdcc0ac8007028a 0x26c44108805000a)) (q (w 0xc8202ac6851032 0x1545b0800b0a9e 0x6dc34288191362 0xe2004c0070012) (w 0x2e00280090512 0x140048ccd0071 0x6dc4e188bc8013 0xc8400388a71cfe))) (q (q (w 0x13d2004c00b0012 0x13e004800b809e 0x13c62385c500e5 0x1022027c009000a) (w 0x2421f80559cfe 0x6dc34288191362 0x284a02bc007009e 0x14039c9f11eca)) (q (w 0x2d5407d8208811b 0xc2415e829f00fa 0x15a03ec0050706 0x3ba02bc009011a) (w 0x31c02b800900fa 0x1c0d6804f00ae 0x13e5d089088013 0x15e446805d110d)))))) (q (q (q (q (q (w 0x13c42b805d10a1 0xf8c40d89bb00ae 0x229a027c8f302ba 0x17645e8057828e) (w 0x2e40ae81b707c6 0x1f60038009009e 0x333403f8f19038d 0x3cbc507895507fa)) (q (w 0x7c14280471462 0x1403e83090012 0x26c41448054808f 0x240ae83e31032) (w 0x11c002807d000e 0x1561448004808f 0x11c03e808d8bce 0x13c4b28268808f))) (q (q (w 0x28c2027c0070012 0xe0c14287d5056a 0x153c046407d800a 0x13c184807d16c2) (w 0x20644d880471212 0x240ae800507c6 0x1cbc1834047800e 0x153c0b680450d6a)) (q (w 0x26c440d89090a56 0x5740db86851032 0x9a40628040809f 0x13c05c407d85ce) (w 0x24003832711e6 0x26c461a8e96811b 0x10fc0db86851032 0x240ae808d008e)))) (q (q (q (w 0xc4c088408d800e 0x108454b84390406 0x2174449827118b6 0xf9434c8a811156) (w 0x245204cc1b7000a 0x10fc053cdf105b6 0x2344798909008e 0x359a023c0070012)) (q (w 0x28c47978955077a 0x11c1848009050a 0x325c453408d800a 0x2f9c0af40ad917a) (w 0x15405688bd114e 0x20644d8895b008e 0x234004815d1b56 0x2b5c01c4009800e))) (q (q (w 0x47c00281fd022a 0x26c47bc86af12b2 0x5340fe8b7b1032 0x11e00283730012) (w 0x582027c04f11e5 0xa144aa8b411e5e 0x1ae41ca804f000a 0x20644d883271ef2)) (q (w 0x1c023815d0d02 0x3bda023c009029a 0x2e2027c9150c5e 0x39fc05c4047808e) (w 0xea023c047000e 0x26c400389170016 0x5345bd80471032 0x32b4069400b8012))))) (q (q (q (q (w 0x1adc03282590766 0x245c42c888f10ea 0x2642aa85531f62 0x2dac005815d11e6) (w 0x20143b289bb064e 0x20644ad89b11042 0x11c48488230fbe 0x1c0a68b7b1036)) (q (w 0x30ba005c8a70012 0x2c1c74180511b6a 0xa1400283731a1e 0x34447e98c2e8077) (w 0x24541ca87450076 0x1fbc4d88e2b0d6e 0x21d434488211032 0x147d88917035a))) (q (q (w 0x245b5814d000e 0x229c0058285008e 0xc1439780448017 0x245201dc52b166a) (w 0x22f41d687af0bf6 0x1c70288a7035a 0x116005800916d6 0x2c02281ad0151)) (q (w 0x1c004814d16d6 0x206c2a7803a8013 0x13f4005c8191362 0x1160aa80048077) (w 0x23cc27e803b0d09 0x2e44848327008a 0x2c479403b800e 0x28c0fe8efd07c6)))) (q (q (q (w 0x24241938009000a 0x2e00380b9114e 0x2400581b70075 0x170c612400b914e) (w 0x53c022c06b0077 0x9c41f40479212 0x442da85cf02e2 0x8644b981c9037e)) (q (w 0x13cc310842d04ce 0xbc4471801b13e2 0x245c1b986af0c0e 0x29a008c005062a) (w 0x1334172401b984a 0x1adc540801b0b86 0x208440c88051362 0x4447984fd0d0a))) (q (q (w 0x141f281a3008e 0x245c00389091f62 0x38ac04289148023 0x21d45bd88210fde) (w 0x240db8011029a 0x460058917114e 0x238c17886071a1d 0x3ec448480110146)) (q (w 0x1400480070016 0x3bf40a383e28017 0x27cc48a8155087e 0x1c0048005036e) (w 0x229c00588bd075a 0x15417088748023 0x256c5f38c97122a 0x141c1f188191362))))))))) (q (q (q (q (q (q (q (q (w 0x1400880a311c6 0x22f400389090012 0x1aa008c8a70016 0x6dc38e8683184a) (w 0x29ac1cd401b9212 0x6c1c180a311c6 0x20fc42089ef100a 0x24240088fb11272)) (q (w 0x2c0048007000a 0xe4216800e8013 0x2c647f2829f09f2 0x143c683b906e6) (w 0x1f1c01589288017 0x3e00283011eaa 0x4600482e90009 0xe4002805f001d))) (q (q (w 0x3e00480050022 0x22f43c685dd0015 0x1c002800f045a 0x3c1c136400b8012) (w 0x2a042a7832109e6 0x20644d8800b122e 0x6b442c888f14a2 0xc2005c0071212)) (q (w 0x7c2007c0bf05be 0x30cc3328b390f8e 0xee43c6828b156e 0x46002830106e6) (w 0x1e341458b41001d 0x62007c0050772 0x25a45f584f10852 0x1c5c210870506a2)))) (q (q (q (w 0x29541398bfd1296 0x19404f87351822 0x206c3b289bb05de 0x208c39588191362) (w 0x3c00840199b32 0x29a426d8b8e8023 0x6742b08c371746 0xc443378259195a)) (q (w 0x8bc008814d10ea 0x2ff42aa87890362 0x3ec448b8a8118be 0x26c400c88bd001e) (w 0x26ec3b288050dfa 0x206c410881909ee 0x23cc6cc806505de 0x5744848859111e))) (q (q (w 0x1c00283e50016 0x22005c0090572 0x2e005800f8116 0x4600283b91865) (w 0x57434083031ea9 0xa0c33e826b0b32 0x34440c9401982ca 0x40c0cc8da28037)) (q (w 0xbe4141801b0b4a 0x27c46fe826a8037 0x140f48e290072 0x9c5aa8806804f) (w 0x9e00282f90506 0x62015c5a507bd 0xba403589150c5e 0x1417c81e91c52))))) (q (q (q (q (w 0x1c005800f0012 0x6400d80268033 0x7a41c18007001e 0x3e00480050016) (w 0x666c584431c75 0x6e0488e0104d1 0x440358e2915a2 0x7a40b281d103e2)) (q (w 0xa0c00283831bb2 0x24240d68fb10032 0x7a4714800702ca 0x3c00480050016) (w 0xb3411c8da28023 0x26c462f839501d6 0x21d417b86891032 0x5340d68859122e))) (q (q (w 0xa0c1c180070022 0x1400582f903d2 0x24045800f0012 0x28ec0024007923a) (w 0x3d3a002c043000e 0x28c77e40079be2 0x1448d400982ba 0x2344131891a8017)) (q (w 0x8cc16a400f800a 0x7445e401184da 0x664478eed04e6 0x2162013c44b1849) (w 0x28ac04588750142 0x28418688588073 0x2cc401986071052 0x130c5d986b50cde)))) (q (q (q (w 0x339c7d98969060e 0x20844028039114e 0x22f4411872b12b6 0x259c39b81210002) (w 0x206c4e985e303f6 0x275466f88191362 0x56444788e30a02 0xf9448e891b004e)) (q (w 0x12c201cc0050aba 0x22f401c81b71456 0x140466f881b0002 0x223c013891b11c6) (w 0x6c40404027800a 0x5e40194037806e 0x25a42d6866f0eb6 0x1e1c01b83b7103e))) (q (q (w 0x27cc4b386b501fe 0x33c42f181fb1d9a 0x20143f789b10002 0x246c48e891513a6) (w 0x1a0c40d88211032 0xf942ae844b1b36 0x14013806b111e 0xde11785ac8067)) (q (w 0xb5c5a140398d6e 0x97c22781d5002a 0xe41db881f12d2 0x1c243c587390242) (w 0x1c4c37a896701fe 0x178c0fd86b70e1e 0x1e943f789b10e56 0x206441189d30002)))))) (q (q (q (q (q (w 0x2b3c4ea881b1042 0x24542808cdf1d9a 0xcc48d88e3123a 0x1574447802700d6) (w 0x20a200ac00507ca 0x2d8c29a8aad087a 0xc72013c0051236 0x2b9400c8df11c26)) (q (w 0x255c0358027036e 0x545b186d31236 0x3f944534015800a 0x344c00788bd0033) (w 0x206c4f789d30002 0x14468891b0d06 0xec4eb40278076 0x246c0138b830a6a))) (q (q (w 0x29340c04027800a 0x12a432087430b16 0x67c64989671e72 0x1bec6898ecd0c86) (w 0x274c40287ef1362 0x20644f78b631706 0x14d42a4881b1042 0x24544eb86830a8e)) (q (w 0x3874603802700d6 0x5448d888f11a2 0x6200ac8f3000a 0x2ff40b6896919ce) (w 0x274c27388191362 0x66002891b1036 0x139c00c83391239 0x274c40b85e303f6)))) (q (q (q (w 0x3084618881b117a 0x242427e8be511a2 0x15ac002891b1bce 0x664798015111e) (w 0x2ff4013c03712d1 0x1fbc48e816d0f5e 0x18440c89b11042 0x206c4e9869b12ce)) (q (w 0x1441187df1236 0xde26c808e8067 0xdc5b1856b0065 0x1a7c0fd82970e1e) (w 0x206c4dd89d3183e 0x13f454d81a913aa 0x379c484888f122a 0x6403580151236))) (q (q (w 0x5602188f3000a 0xa8a00cc0db1b05 0x1ad2019c0e101c6 0x14e44b485570c7a) (w 0x1a6c30882131f66 0x274c4d8895b1676 0x1448d881b1032 0xee1768ed88073)) (q (w 0x3adc2ac81b10f09 0xe45408c5f1702 0x245c7098fb11c4a 0x2084402881b13a6) (w 0xe600288191362 0x11e30985391559 0x238c45e8ccd0071 0x1a0c40d800b0002))))) (q (q (q (q (w 0xe6447843f02b2 0xd9c6f18fb11661 0x138c7098e2509ce 0x206c4e985e3002a) (w 0x146002814d0d06 0x188c11f8335041d 0x23442c8847f1022 0x181c4a88aad0d3a)) (q (w 0xb444b98b0d0076 0x274c2f184cf117a 0x15740a686831036 0x9b202ac0050b26) (w 0x157402880550466 0x5401c888f09c6 0x155479840518016 0x2f0a02ac4cd0a0e))) (q (q (w 0x20844028e13087e 0x14028814d0d06 0x25a4079803a80bf 0x25a2032c6070c26) (w 0x19434d854300aa 0x10fc47184cd174a 0x242445e8b3d17fa 0x178c028805f10ea)) (q (w 0x274c40289b10fbe 0x206c41088191046 0x223c0a684cf0d06 0x2c42028c00b0072) (w 0x18dc31a80d7187e 0x178c2c88e2480ab 0x2cc440d848b13a6 0x147098683155a)))) (q (q (q (w 0x542718fb101ea 0x15740058039111e 0x2cc402a867080bf 0x28ac6f188a71dda) (w 0x254434e88d106ce 0xb4401d8607155a 0x26c44ad85e3117a 0x20644e98001100a)) (q (w 0x138c341881b1042 0x1440d1800b111e 0x17c00a80390aba 0xbc461240558136) (w 0x1470989091f62 0x254411e8a7080bf 0x133467d8065155a 0x22f45fe843f11c6))) (q (q (w 0x20144d885e3167a 0x208440c89d30002 0x3d448486831036 0x1440d1805500be) (w 0x247444780390016 0x274c4ab800e8073 0x206c07a8682801f 0x3e01c888f001e)) (q (w 0x206c00085b11179 0x1448d8647111e 0x14404d868280a3 0x3e01c800f00a3) (w 0x20c44f78fcd0d09 0x3c484852f09ce 0x1401c8b631236 0x2532007c03900a2))))))) (q (q (q (q (q (q (w 0x26c400b870b06c6 0x1dba00bc6831032 0x8fc0d2403992e6 0xfe002803e80a3) (w 0x283459e816b004d 0x178c41087ef100a 0x1ad407f881b13a6 0x246c4a288191362)) (q (w 0xe202ac00513e6 0x1f4119821f03d6 0x2ecc013403984da 0x1fbc01c80471676) (w 0x22f44e985e31042 0x245c1ca881b0002 0x26c435a80ff027a 0x27cc48d89451032))) (q (q (w 0x2454035891d1d9a 0x166c0e24027800a 0xcc12d8e1702b6 0x1f41348233035e) (w 0x184c00b826d0a96 0x23442ea8f3712a2 0x4f448b8055004e 0x54271891d1d9a)) (q (w 0x20644d8876500d6 0x274c2f188250e02 0x251440d8001117a 0x246c447800f122a) (w 0x26142304015800a 0x9e58c843b00f2 0x5ec43a8301114d 0x43412682530806)))) (q (q (q (w 0xb4030857718de 0x201412284cd0a0e 0x1f7c40c895b1042 0x11c59d89671046) (w 0x251440d89d30bc6 0x246c29789d7068e 0x9c4714033800a 0x275c1df83470066)) (q (w 0x14bc30388290baa 0x445e8909007e 0x24544a2881b13a6 0x1ac00a8b63111e) (w 0x262c002891b001e 0x206c00088bd077e 0x223c0078915128a 0x9e00280151236))) (q (q (w 0x34bc0de8179058d 0x3344538eed0586 0x22f440c895b0eca 0x254470e81b30002) (w 0x2cec4b3802711a2 0x1ac00a8b63008e 0x223c40d89d30bc6 0x246c4a288250e02)) (q (w 0x6002800f122a 0x188a007c00510f9 0x1406a4015800a 0xce00288ae804f) (w 0x4c201cc00501b9 0x147094055800a 0x186002815680bf 0x29ea032c00501d9))))) (q (q (q (q (w 0x140094079800a 0xa2c0e88a38800b 0x600080428027 0x18669e898d00c1) (w 0x96a040c3b9153d 0x1047c7808d865e 0xa2c168818d0312 0x4c2208f56811f)) (q (w 0x2e7464d40138772 0x121c397892a8133 0x5e00b894b091e 0x6da04fc52f11e1) (w 0x2162050c0010116 0x223c050800105de 0x10ec2d28f568003 0x402140a1886e))) (q (q (w 0x19ac0ff869c8003 0x11c4b440a78c2a 0x14d447840a99766 0x2ca2056cb210d36) (w 0x12ac01a40af966e 0x2ce16f82ea806b 0x3e1c31d8b1f03ad 0x205ac6270c12)) (q (w 0x3ccc00040b9852a 0x20a44138b46817f 0x41a7807b017e 0x30e7de89d68183) (w 0x28446880c11179 0xd5c79c80988143 0x245448e891706b2 0xb7c4148df10d3a)))) (q (q (q (w 0x274c1418a1308fe 0x30645e88d10002 0x316000816504d5 0xac40628829007d) (w 0x30406183471d56 0x1fbc4e982fb0506 0x206c40c89b11042 0x40508d870d06)) (q (w 0x338c05f8828807f 0x206c4e9803f117a 0xfe0508d870d06 0x2dc45a98e331c4d) (w 0x21a40bb88c10143 0xa0c45988bf118e 0xa0c05040c18002 0x150c04c40a18002))) (q (q (w 0x245c1ac83571e72 0x1a7448a891d1212 0x2844148df109ce 0x2660608d8513a6) (w 0x2342050c52f0399 0x26c441087ef0132 0xfc49b881b1032 0x3cd438b81728133)) (q (w 0xd3c3a080f88183 0x23ec4e98ce30922 0x24dc40d808b117a 0x30c04c803f1b0a) (w 0x361404c88bd069e 0x1a0a01fc00b007e 0x26601f891d00ae 0x404c80731b0d)))))) (q (q (q (q (q (w 0x24245ab88a680e7 0x1a0c40c89b1123a 0x22f403988d08133 0x229c1b2885880e7) (w 0x22f4000807b1212 0x229a039c03f00e6 0x256c48a88751a36 0x22f45c189371032)) (q (w 0x30c04c88bc8187 0xfc00580731b0a 0x8cc06888d0807f 0x1ce000826d05be) (w 0x2664538df512a5 0xfc42578227039d 0x309c06c8ac7073a 0x157404c8073069e))) (q (q (w 0x20944d887011706 0x6c03586831032 0xfe01f84f5117a 0x1ac341899b1239) (w 0xfe00588bd007e 0x1a0a00dc01b09e9 0xfc45e8d851336 0x1a0a00dc91d0036)) (q (w 0x6c01f8d8500ba 0x24fa00dc00b123a 0x242445e88f309fa 0x2c00d8915123a) (w 0x73c0b88640807f 0x1ad41ca83b101d2 0x2f4c766899b13e6 0x208440c87ef1362)))) (q (q (q (w 0x245448e88bd0d06 0x401f855d00d6 0x24745be89f2807f 0xfe005803f122a) (w 0x2e463b827d18e5 0x361c051885880bb 0x434286830a0a 0x247445e88f300ae)) (q (w 0x247200dc03f0036 0x6c576891513e6 0x15243ab401b807e 0x15e18c8000807f) (w 0x282039c62f014d 0x15fa04cc8a50172 0x274c05640a181ca 0x2bcc47940c39036))) (q (q (w 0x23c2062c8bd114e 0x394429a88cb1a5a 0x22f4341881b13a6 0x2d8c132807b00d6) (w 0x284a063c0010036 0x326000828313b6 0x3240568c8b1051 0x115c3e380830082)) (q (w 0x2d8c14183c5010e 0x1a0c40d89d3061e 0x1ec00040838002 0x19d4057802c810f) (w 0x2a4c2668967114e 0x13646768acb017a 0x26a43b588f306ae 0x26ec00d8b630a5e))))) (q (q (q (q (w 0x256c410880513a6 0x206c41187df1032 0x238c057c9090d06 0x20c45e80871dfa) (w 0x20e0638d870036 0x20c05ecfbd1ca1 0x361c341881b13a6 0x20e00d8b63018e)) (q (w 0x2ba063c2870001 0x21c77e80ad00ce 0x22f405e80c711c6 0x361449b881b13a6) (w 0x2e4041801b16c6 0x15dc2a88b868107 0x20e041800a815f 0x2e45b180671641))) (q (q (w 0x5d400040bd9212 0x274c5b1852f09ce 0x1ac341881b1212 0x103c63040c98036) (w 0xdc13f87fd0656 0x1c2c38787a70006 0x13646398acb091e 0x1dac4d488f3040e)) (q (w 0x20a42ed89090a5e 0x26ec0ae8915015a 0x274c45e806b0f32 0xea47ed802c806f) (w 0x9144b38915114e 0x26a41038047098a 0x2d8c297876b1642 0x20644ad89d30036)))) (q (q (q (w 0x1a0c40d88230fbe 0x504471890900d6 0x22f401b80bd0192 0x1ac341881b13a6) (w 0x2c041801b16c6 0xde3b08682805b 0x1fbc21e8aa5122d 0xb403586831042)) (q (w 0x3f62016c9150036 0x206c4e980b900ce 0xb40358683117a 0xb403581d90036) (w 0x4b4369857c8037 0x6e00d800a805b 0x30c3424047887e 0x22f44cd88fc80cf))) (q (q (w 0x379c27340838a6a 0x32654c8aac817b 0x6c066c5fb0001 0x27e29a809e819f) (w 0x1ec27a800509e5 0x1d400d40058002 0x3bf403340758002 0x24e41ca8db280cf)) (q (w 0x1ee0008c190d6e 0xa0c01584b904d9 0x201a015c00105f2 0xac00082f90506) (w 0x414182f9032e 0x6c03d806f1272 0x1a0c40c89b1123a 0x33c03a804702b2)))))))) (q (q (q (q (q (w 0x2ab434180750106 0x33c414804702b2 0x564341881b15f2 0x2ab2015c0cf008e) (w 0x20a400d89571f7a 0x5640158b63019e 0x2be440d401b808e 0x56400d80cf0d06)) (q (w 0xb4785401b808e 0x6e00d800a8057 0xb643982e11149 0x11e42c82f710e9) (w 0x3e00782e10065 0x27bc12782e30131 0x7c0e182b28067 0xbc04b807f0116))) (q (q (w 0x284c00d82cf16da 0x82a00fc0010506 0x5446fb8e250a8e 0x26c44e9899b05ce) (w 0x1ac340881b1032 0x23cc282891d0946 0x74451c800b10b2 0x22c00f80010506)) (q (w 0x20b4340401f917a 0x6c04381ee80eb 0x254a04cc01f0107 0x35d440c89b11d9a) (w 0x33e4718915123a 0x229c0f788f304ca 0x26400f801b117a 0x41e1801f8002)))) (q (q (q (w 0x49c47980830133 0x1ea068c00104ca 0x20644d8801f019a 0x9940ac80d10d02) (w 0x2640f7891d0002 0x21c023401f8036 0x19203dc01f0036 0x5410a840d020a)) (q (w 0x54c16f85ff06fe 0x3b3448a80250b66 0xcc05e8e970c4a 0x26c4045800f005a) (w 0x62c40d881913a6 0xb3c063806f1dfa 0x247400f83e50036 0x11c000807b0072))) (q (q (w 0x229a007c01f0036 0x23cc0458287019e 0x56000807b117a 0x3f0c0ca82ad0805) (w 0x111c00080411326 0x11140558f450112 0x94007812d1baa 0x8400d82cf002a)) (q (w 0x7c04580a300de 0x7c00d80470002 0x61c00d8d9d001f 0x542007c01b001e) (w 0x1f1c1484015813e 0x115c00d82cf078a 0x7e000800f0506 0x30c34040218106))))) (q (q (q (q (w 0x162426285e4804b 0x1fbc3ef80b10efe 0x238c4e98799018a 0x18544848915114e) (w 0x208441185db0c26 0x5401288f31036 0x22f477e809f0316 0x560078b6302b2)) (q (w 0x23cc29a843d02a1 0x3c5b180150056 0x41328021003e 0x91401f80ae802b) (w 0x238c4e987df099a 0x208c30986151212 0x62c01288f31036 0x2d8c77e88bd013e))) (q (q (w 0x255c015c159001e 0x841f2800f002a 0x2c0008265012a 0x5600d801f03de) (w 0xf9404580a30055 0x7e0008087012a 0x6c00f8be91f69 0x11c0058015001e)) (q (w 0x3674007c01b002a 0x35d444f40158036 0x540c3401f9142 0x1b2007c01b001e) (w 0x49a00ac00106da 0x3c5d488f304ca 0x2940e4401b8002 0x2cc0b482670d86)))) (q (q (w 0x1fc000830b06da 0x4132800f002a 0x27460c80a6802b 0x38942a485470043) (w 0x201400a891d09ce 0xf8c40d882113a6 0x23cc1f283270036 0x9940ac800f1752)) (w 0xac0010172 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,180),(1,7018530801072249300242270936801299),(2,1144038014706057408),(3,108208232855467524445503592),(4,67707668187201282421760089),(5,124),(6,127007821332569),(7,1523833),(8,129205166948442),(9,106115422937257),(10,76773910749933862535503962),(11,78259509607977301790671411151604413556655210173596813392633136304142443331612),(12,32946032777861764011687969),(14,140203437547703),(15,13872906416513962942518),(16,4237642522247421070554902300653938265381306396),(17,14094132197272448720961),(18,554661215280520951863974781016),(19,17248813248),(20,224855228514332),(26,31608652914097814383386512764910200312833371242517),(27,8633639242976924762168),(28,17249059040),(29,8707921675709484089434),(30,1148546563276497055),(33,120),(34,991337),(36,475423985896396474798473650241),(37,105565331324985),(38,1720514711337304246),(39,108207347177530717211787362),(40,129206509060186),(41,8265096213704118837312),(42,17249059008),(43,14295834786),(44,4612122919274195460125),(46,63145226128561261661626083694204108844),(47,1917037),(48,9445881512851920126139),(49,68310987331318183577854115),(51,554661218047550584466011021368),(53,1884265),(55,15638003880),(56,54709723211336026663592027),(57,114861530239053900960030765),(58,4612231013362907676732),(60,954868680360681536),(62,129205167046746),(64,869298094726373546),(66,15503679641),(67,1745049),(70,932347938075795546),(71,70729171052477563324915802),(73,100066498166936),(75,117111478648988),(77,105),(78,22971952030670855738851356),(79,1008922873152905307),(80,9445746390017544249496),(81,7416460412427028340857),(84,21104030033898920877082585658483261468),(86,14020534418892412256347),(89,129205167030362),(90,60154828649755596840930306359065763884),(91,869297544567791780),(92,53),(93,8265096208206560698422),(95,1925303),(96,314316026680628011629768279363700820615595848502607902),(100,64077680670588709167128632),(101,1058448729051619482),(116,869299193969549478),(120,13872960416272272072759),(126,7018411948854286449054533474811925),(142,31608652914094657182942788231968094600326681952277),(146,8671005645374336860327),(147,109959283679317),(154,864792845495894168),(158,572025880273838183),(166,1376361),(172,1638505),(174,123159530635353),(176,7121285485099551572116),(182,13909417042062166655007),(183,1058448727910678691),(195,105563317805113),(197,1693476619422335097),(199,68009198638809090744451225),(205,8670811988390464225443),(221,864783497633407033),(234,1612345296749518889),(239,37783396357874051482624025),(247,100065759666233),(253,208915598581837),(267,13577857607019758157932),(270,71335294173757310892351652),(274,71637525696214962529476771),(280,29233489513225319995195104603709084842662048235541),(283,11879669928),(295,933445177628072409375164596248),(296,113813078171738),(301,873801142919979098),(306,905329640121639065),(308,1261658),(309,8670929080880995778709),(310,1654874),(332,12544200351321898524740),(336,77379554359468630784417945),(350,8670992148869508694197),(352,114860939934220948762894368),(354,1071986469458370723),(360,12550660186),(395,71032767570948473843105882),(397,71335294367415394142429274),(399,581900431941196392972229640360),(439,56498477667446865969014654612390993940),(443,112162871140533),(469,9371810785588482990238),(489,5152316418058797682647630043562154),(496,628931575333132726761755623594),(497,206721608786008),(511,8744716069821694279861),(529,3858154158378456506668893356065914181950545938),(542,140203504967873),(627,208922913775708),(650,69519433296866425078251576),(738,869297544567791779),(890,220457182003228),(894,3481897),(896,3547457),(901,213310356422684),(903,217708402933788),(905,222656205258780),(907,213860246470686),(915,3252501),(930,869299194237984938),(941,1720444883556851791),(972,3416411),(993,13577366648683770519593),(994,792319408539014751439955533856),(1001,886458764565289310161276952617),(1007,3514721),(1010,13490208921),(1015,3481959),(1017,3416427),(1026,3481969),(1044,15704498285),(1105,869298094457921700),(1179,1693479915003781176),(1195,140203236532417),(1197,3383607),(1204,2878034374362090684444),(1205,140203773485214),(1222,140201558532283),(1240,3383679),(1245,3416405),(1252,36573400640615597048528916),(1255,1148524020402397338),(1257,3416445),(1259,4612231011163078885432),(1266,13490307230),(1267,210015244378174),(1271,3449209),(1273,572023680042254392),(1275,115465402853035462605004832),(1299,1071984270166999079),(1302,4686017987458051539006),(1350,842274297670394025),(1356,116556621914203),(1366,4612231013362907709496),(1381,36573843380489414056230980),(1408,1076488965346123938),(1433,1720444883153985567),(1457,2089050),(1461,819747501359702073),(1492,959372836052836505),(1548,15704514671),(1553,115465402853035462873514063),(1571,869297544567824553),(1573,15503573150),(1593,12544348970109601751060),(1594,1253430),(1595,1711436583985127484),(1633,1720444882751332383),(1638,15772475579),(1651,210015244181551),(1657,1711436583582310429),(1660,13909408017268712341533),(1665,1711436585126076501),(1668,7121289988698977624212),(1672,11476992165),(1676,89464347849000257130405926),(1682,12544231877069045932052),(1692,14027415752),(1708,60755311630180695435149465),(1710,1711436585126027349),(1715,100066162573461),(1729,32946032777861764011687964),(1755,869298094726373530),(1779,123159530414173),(1786,128658296529007),(1796,1062978719843868847),(1798,13872816334623797616744),(1810,208922913775676),(1815,1693419987324641335),(1874,140203706294465),(1892,1058463023441027221),(1894,17046560871),(1905,1058450378587398298),(1909,8486367065098930667583),(1917,116561655308377),(1918,1008922878186299481),(1925,116561655562329),(1926,105561236906039),(1927,4612231011163079114812),(1936,105565331071033),(1943,116558635663509),(1947,210015244263471),(1951,14295670941),(1956,7822320312739561152576),(1965,1693459025222377560),(1966,846779546229661850),(1968,83571004612693),(1975,1693437030896042069),(1987,13355938164705535516714),(1994,15772115127),(2025,1040448624059105429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2444153 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x274c02e86151ab9 0x206c47184291376 0x3c19383e31596 0x49c29a84d902b2) (w 0x23cc1f280150037 0x4132800f1752 0x26ec4e9805c802b 0x206c30986150057)) (q (w 0xc9c77e818b004a 0xa82016c159001e 0x2d8c1df802d0da6 0x9941b683e5002a) (w 0x40078ba911e6 0x8dc04040158016 0xc2c1b683b9080a 0x642bb402d8002))) (q (q (w 0x340c2668f0f03f6 0x3c19389091bce 0x1f7c47988e30172 0x62c40d882313a6) (w 0xe401680a30012 0x5340078ba907ca 0x49a004c001002a 0x3c00a818f0146)) (q (w 0xed44b440198002 0xc6c48a87d303aa 0xb600086070c2a 0xc7c3128a271229) (w 0x7cc3e180731a32 0xc9c0168075013a 0x1bc185836d050a 0x20843f786fd100a)))) (q (q (q (w 0x21d4170814d12b6 0x339c40d89d303f6 0xf8c40c89b1123a 0x152445380a30032) (w 0x54004818f11e6 0x41f2800f1752 0x84712402d8172 0x20141938549005a)) (q (w 0x7ec48e814d1042 0x641f1881b13a6 0x28c5d483e511e6 0x540078009031e) (w 0x13a010c0010172 0x360c18d80df1a4a 0x3c3c34d84e70c0e 0x1fbc48e81fb0042))) (q (q (w 0x206c41089bb13a6 0xc9c479801907c6 0x28c0a68ba907ca 0x540078009031e) (w 0x23ca00cc0b90002 0x63c05180190036 0x3c5d483e50012 0x1c2004c001002a)) (q (w 0xadc20180770246 0xefc3a28d11046e 0xc2c1b68b63139e 0x2400540198002) (w 0x2600780150032 0x3d6a00ac0510081 0x379c273883113de 0x40b2819a8033))))) (q (q (q (q (w 0x3bac3ad80168037 0x1e640078327074a 0x81c26c85351376 0x26c46618d5d18ee) (w 0x206c4e98cf31032 0x3c405d40178d06 0x27bc479801900a6 0x6641480ad1062)) (q (w 0x2010cf2100cd 0xbec000402d861e 0xe618480008067 0x201fc1650001) (w 0x59c000404782d2 0x1461b68000809f 0x1a2029c3750001 0xa14000405d8172))) (q (q (w 0x19e15b800080cb 0x2034c2f90001 0x2e404e406d86ee 0x1c6684800080df) (w 0x2039c3ff0001 0x3cfc0004077988e 0x1fe4e7800080f7 0x2041c8a30001)) (q (w 0x1d140004099816e 0x28e2e28000813b 0x2052c0e90001 0x3b2400040a782c2) (w 0x2b605c82308157 0x2057c26b0001 0xaf4000406380c6 0x67e980008163)))) (q (q (q (w 0xdba05bc59b062d 0xb741d186b7015a 0x1c046118c75012a 0x26ec4d8895b0fbe) (w 0x206c40c8823104a 0x14fc27e868102da 0x2474479890911a2 0x21c035800916c6)) (q (w 0xf9c30a80a8815b 0x3c3c0b68025074a 0x13f43408a2d00b2 0x23cc48488d10a9e) (w 0x27c0358009123a 0x18400e801880b3 0x3c04380ad00b2 0x17200cc009004e))) (q (q (w 0x1c3c3d587270006 0x2544e480df0052 0x181c01d805e8007 0xee00780190112) (w 0x62a02cc0871bcd 0x1a6c41889ef087e 0x21c00c803b00b2 0x93c02488f28077)) (q (w 0x2404a8efd0316 0xec2a780870116 0x2424030891d087e 0x24013800f00be) (w 0x10fc01040278032 0x22c00c8009004e 0xf4a00cc0870076 0x2cc0f28053016e)))))) (q (q (q (q (q (w 0x2d8c032860700be 0xb40238d588043 0xb6027816e804f 0x1fbc01380070022) (w 0x8ec4688e2f1042 0x1040ee833f0756 0x1254259806d0062 0x15f42bc81291a72)) (q (w 0x3c032826d05a2 0x229c035800900aa 0x1e00c808b16c6 0x1a00ccf0d1559) (w 0x2a2003c00f010a 0x26c41038cc319ce 0xb7467c881913ae 0x2446883a31c5e))) (q (q (w 0x14d404588a700d6 0x2474003808711e6 0x26340838ee2804f 0x1f94162864d12d6) (w 0x206c3cc80028063 0x3bec71782dd1e1e 0x184c30a88d1114e 0x136402f85db0012)) (q (w 0x9a001c8f30a6a 0x17c303800f0062 0x1c045806b0006 0x14d400c4027810e) (w 0x1ac00488f3114e 0x1c043808b004e 0x26c21f80028033 0x640458007010e)))) (q (q (q (w 0x1c0438a988007 0x3d2416e801e800f 0x2ab441889ef0d02 0x10fc0ac80070d36) (w 0x6404580870012 0xe8c4f940038006 0xe001800a800f 0x13d2004c077014d)) (q (w 0x19433e85990156 0x8c48b4019801e 0x2bc004401f91a2 0x2342004c0a30132) (w 0x2448a891d000e 0x3c7ca88a703de 0x4f448b40078006 0x1c004c915123a))) (q (q (w 0x13d401e8d66800f 0x64001800f003a 0x7c48e4007800e 0x383440c89b1122a) (w 0x99c10e401f8006 0x181c0598051008e 0x123c0154023801e 0x3c3c565881b040e)) (q (w 0x14d400783270d02 0x8c7b0802789b2 0x1c47983e50006 0xeec0f5809c8047) (w 0xc6007802b80fa 0xc429a81ef1559 0x1c47980030046 0x3e1a009c00f0026))))) (q (q (q (q (w 0x245448e89171bea 0x1fcc34e806f03f2 0x206c2a4854713a6 0x3c1938683155a) (w 0x23c05240239052 0x8c00181ef0772 0x3c00388f30026 0x27bc7b7402387ca)) (q (w 0x8c29a869b1062 0x20a400388f30006 0x9c34d40138026 0x1a0440d89d30a6a) (w 0x24406580148047 0xc4f28f0a802b 0x3c0198a8d0122 0xee0018f60804f))) (q (q (w 0x23400a403d91e6 0x2a3404880410036 0x3cdc38b40158066 0x24742478cc30e16) (w 0x1a6c14c81df040e 0x14d426c802318ee 0x2a3402084a3002a 0x141400780330122)) (q (w 0x26ec42c800711e6 0x206c40c89b113a6 0x4c00181870d06 0x6e010800e802b) (w 0x7ac05b80630021 0x6c03a834700fa 0x23cc282800f00ca 0x4c0018859000e)))) (q (q (q (w 0x1ccc4f3811c8043 0x1bd400b84230f56 0xd8448e848f0052 0x1a6c14c81df00b6) (w 0x1364639802318ee 0x26c400a80210a6a 0x20644dd89d30f32 0x23cc34185051036)) (q (w 0x3c1938859030e 0x176c00980070006 0x96c01f8066802b 0x9b413482511e5e) (w 0x274c27388f30a6a 0x1a0403a881b068e 0x2440138a8d0082 0x1c001800f0066))) (q (q (w 0x7a00bc0151052 0x4e00b80150026 0xc21e815d0045 0x9200ac3e516c6) (w 0x20a45808ea502ba 0x1c40338047002a 0x1fc1df8f2f013a 0xc028803911e6)) (q (w 0x23ca00ac00f16c6 0x103c01a4017800e 0x1bd43d5873301fa 0x31cc34d848f0052) (w 0xd844dd89d30f32 0x3c3c565881b06c6 0x3c19386810046 0xec00fc4d90a6a))))))) (q (q (q (q (q (w 0x4c5b185db002e 0x1c4c3ac80b4802f 0x23d447b88a106c2 0x1e429c87f30fde) (w 0x38c40d88210a6a 0x12c01b8e0d155a 0x5400b8829003a 0xc9c003801316c6)) (q (w 0x20a003c003001e 0x4e02880811a22 0xf400ac01f11e5 0x3cdc16080c0802f) (w 0x46c59987c513ee 0xc42c8909123a 0x894008402191a2 0x2dc1e9807d04da))) (q (q (w 0xc4059805303ca 0x16b2008c00f00ca 0x245443a8ecd02f2 0x24dc41087ef114e) (w 0xc007801316d6 0x1cc7044013800e 0x4d41f0833f0162 0x2fc017805303ca)) (q (w 0x1434471807b012e 0xc42c800f00ca 0x15c0168096804f 0x1ec05f8125000a) (w 0x27bc00780270042 0x1f7c40c89b113a6 0x206c41287011046 0xc00981bb126e)))) (q (q (q (w 0x141400f4005800e 0x2164008800511e6 0x1600480030bb6 0x245445381791a31) (w 0x14e4193806f10ea 0x1bf45b185150a76 0x206c4e9869d1042 0x1400e8b6b126e)) (q (w 0x20a40038003001e 0x176c00c80168013 0x22008c00516c6 0x201410b801107ca) (w 0x745b589371042 0xc00780111052 0x3334002c005000e 0x2446254007801e))) (q (q (w 0x140078033151a 0x19400084f48013 0xaa000c005001e 0x341f288f30046) (w 0x3c0008003000a 0x247460c866a8023 0x38c2a3806f03fe 0x444148e2509ce)) (q (w 0x3c19383e511e6 0x206c410880513a6 0x14000800d0d02 0x111412d40118006) (w 0x1f40f580631eba 0x19400d8075068e 0x164c0078003001a 0x342ed8015000a))))) (q (q (q (w 0xc00880050002 0x26c40048011009a 0x400686811032 0x19a004c003000a) (w 0x2040348f2f1a22 0x46001800f1b6e 0x24a009c0550141 0x1074009825b0022)) (q (w 0x9b41688d3904d2 0x3c0018de7087e 0x139c71283470012 0x1a0440d89d3000e) (w 0xc0028001001a 0x274c00384e71532 0x400686811036 0x322004c0050006))) (q (w 0x7401289570096 0x400680071052 0x3c002800916c6 0x10c022800b0006) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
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
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h50 h58 h59 h61 h64 h105 h107 h108 h110 h111 h114 h120 h122 h123 h125
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u99 := (R (R (R (R u107 (R Z2217 u105 105) 107) u108 108) u111 111) u123 123)
  have u75 := (R (R (R (R u107 (R Z2219 u105 105) 107) u108 108) u111 111) u123 123)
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
  have u56 := (R (R (R Z4149 u50 50) u114 114) u120 120)
  have u11 := (R u75 Z474 75)
  have u35 := (R u99 Z1746 99)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3827,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1073 6),Z1628,(R Z2750 u125 125)⟩,⟨⟨(R Z469 u66 66),Z4048,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u57 Z1235 57),(R u6 Z1909 6),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z714 71),(R (R Z4133 u50 50) u114 114),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1406,Z2237,Z3339⟩,⟨(R Z919 u3 3),Z1519,(R (R Z2486 u108 108) u111 111),Z3596⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3862,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1113 7),Z1693,(R (R Z2802 u114 114) u120 120)⟩,⟨⟨Z553,Z4066,Z553,Z553⟩,(R Z1294 u58 58),(R Z1952 u110 110),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z763 u8 8),Z4155,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1424,(R (R (R (R Z2323 u105 105) u110 110) u111 111) u125 125),Z3390⟩,⟨(R Z950 u67 67),Z1540,Z2595,Z3641⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3884,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1150 71),(R u107 (R u99 Z1783 99) 107),Z2823⟩,⟨⟨Z618,Z4085,Z618,Z618⟩,(R (R Z1345 u11 11) u59 59),Z2016,(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨(R u1 Z809 1),(R Z1477 u125 125),Z2342,Z3495⟩,⟨Z999,Z1565,Z2657,Z3715⟩⟩,⟨⟨⟨Z433,Z4030,Z433,Z433⟩,Z1190,Z1858,(R u56 Z2862 56)⟩,⟨⟨(R u6 Z651 6),Z4105,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1384,(R u57 Z2083 57),(R Z3314 u120 120)⟩,⟨(R (R Z868 u2 2) u50 50),Z1496,Z2437,Z3550⟩,⟨Z1035,Z1585,Z2712,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3831,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1086 70),Z1637,(R u56 Z2755 56)⟩,⟨⟨(R u107 (R u75 Z507 75) 107),Z4052,(R u107 (R u75 Z507 75) 107),(R u107 (R u75 Z507 75) 107)⟩,(R u121 Z1252 121),(R u6 Z1918 6),(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R u71 Z726 71),(R (R Z4140 u50 50) u114 114),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1412,Z2241,Z3353⟩,⟨Z926,Z1525,(R u57 Z2502 57),Z3610⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3868,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1122 7),Z1704,(R u56 Z2808 56)⟩,⟨⟨(R u75 Z558 75),Z4071,(R u75 Z558 75),(R u75 Z558 75)⟩,Z1303,(R u7 Z1968 7),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z778,Z4160,Z778,Z778⟩,Z1431,(R (R (R Z2328 u105 105) u111 111) u125 125),Z3417⟩,⟨Z962,Z1545,(R Z2616 u59 59),Z3663⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4016,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1156 71),(R u99 (R Z1795 u67 67) 99),Z2844⟩,⟨⟨(R Z627 u69 69),Z4090,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u75 Z1354 75),(R u56 Z2023 56),Z3291⟩,⟨(R u65 Z824 65),Z1482,Z2348,Z3508⟩,⟨Z1003,Z1570,Z2667,Z3737⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4034,(R Z442 u2 2),(R Z442 u2 2)⟩,(R (R Z1212 u72 72) u120 120),(R Z1875 u5 5),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u70 Z667 70),Z4110,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1388,(R Z2138 u58 58),Z3318⟩,⟨Z882,Z1502,Z2444,Z3568⟩,⟨Z1043,Z1590,(R Z2722 u61 61),Z3784⟩⟩⟩,⟨⟨⟨⟨Z141,Z3837,Z141,Z141⟩,(R u70 Z1095 70),(R u1 Z1649 1),Z2762⟩,⟨⟨(R u107 (R u75 Z519 75) 107),Z4057,(R u107 (R u75 Z519 75) 107),(R u107 (R u75 Z519 75) 107)⟩,(R u121 Z1260 121),(R u6 Z1925 6),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z746,Z4145,Z746,Z746⟩,Z1416,Z2276,Z3376⟩,⟨Z933,Z1532,(R Z2511 u50 50),Z3615⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3876,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1129 7),Z1730,(R u56 Z2812 56)⟩,⟨⟨Z596,Z4076,Z596,Z596⟩,(R Z1318 u122 122),(R Z1979 u35 35),Z3211⟩,⟨⟨(R Z787 u72 72),Z4167,(R Z787 u72 72),(R Z787 u72 72)⟩,(R Z1450 u61 61),Z2333,Z3445⟩,⟨Z972,Z1550,(R u99 Z2626 99),Z3689⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4020,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1168,Z1825,Z2849⟩,⟨⟨(R u6 Z635 6),(R (R Z4095 u50 50) u114 114),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1376,Z2042,Z3297⟩,⟨(R u65 Z832 65),Z1486,Z2386,Z3517⟩,⟨Z1013,Z1575,Z2693,Z3754⟩⟩,⟨⟨⟨Z453,Z4039,Z453,Z453⟩,(R u57 Z1220 57),Z1886,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R Z682 u110 110),Z4115,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1392,(R Z2143 u58 58),Z3323⟩,⟨Z898,Z1510,(R Z2458 u64 64),Z3574⟩,⟨(R Z1053 u69 69),(R Z1609 u64 64),Z2729,Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3858,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u70 Z1102 70),(R u65 Z1673 65),Z2787⟩,⟨⟨Z540,Z4062,Z540,Z540⟩,Z1286,(R u70 Z1941 70),Z3158⟩,⟨⟨Z755,(R (R Z4150 u50 50) u114 114),Z755,Z755⟩,Z1420,Z2289,Z3384⟩,⟨Z942,Z1536,(R u121 Z2531 121),Z3620⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3880,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1142 71),(R u99 Z1775 99),Z2817⟩,⟨⟨Z610,Z4081,Z610,Z610⟩,Z1322,(R u99 (R u71 Z1997 71) 99),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u1 Z798 1),(R Z1454 u61 61),Z2337,Z3472⟩,⟨Z977,Z1561,(R u56 Z2653 56),Z3708⟩⟩,⟨⟨⟨Z424,(R (R Z4025 u50 50) u114 114),Z424,Z424⟩,(R u56 Z1176 56),(R u99 Z1831 99),(R Z2855 u120 120)⟩,⟨⟨(R u6 Z644 6),Z4100,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1380,(R u57 Z2070 57),Z3306⟩,⟨Z840,Z1491,Z2398,Z3524⟩,⟨(R Z1027 u5 5),Z1581,(R (R Z2699 u114 114) u120 120),Z3759⟩⟩,⟨⟨⟨Z460,Z4043,Z460,Z460⟩,(R u57 Z1229 57),Z1895,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z695 7),Z4120,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1402,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3331⟩,⟨Z907,Z1514,(R (R (R Z2482 u108 108) u110 110) u111 111),Z3589⟩,⟨(R u6 Z1065 6),Z1619,Z2739,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3828,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1074 6),Z1634,(R Z2751 u125 125)⟩,⟨⟨(R u75 Z503 75),Z4049,(R u75 Z503 75),(R u75 Z503 75)⟩,(R u121 Z1246 121),(R u6 Z1912 6),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u75 (R u71 Z717 71) 75),Z4134,(R u75 (R u71 Z717 71) 75),(R u75 (R u71 Z717 71) 75)⟩,Z1408,Z2238,Z3341⟩,⟨(R Z921 u3 3),Z1520,(R (R Z2487 u108 108) u110 110),Z3602⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3863,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1116 7),Z1694,(R (R Z2805 u114 114) u120 120)⟩,⟨⟨(R u75 Z554 75),Z4068,(R u75 Z554 75),(R u75 Z554 75)⟩,(R Z1295 u58 58),Z1958,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z771,Z4156,Z771,Z771⟩,Z1426,(R (R (R (R Z2325 u105 105) u110 110) u111 111) u125 125),Z3412⟩,⟨Z951,Z1541,Z2601,Z3654⟩⟩,⟨⟨⟨Z368,Z3885,Z368,Z368⟩,(R u71 Z1152 71),(R u99 Z1784 99),Z2824⟩,⟨⟨Z619,Z4087,Z619,Z619⟩,(R (R Z1346 u11 11) u59 59),(R u56 Z2017 56),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u1 Z811 1),(R Z1479 u125 125),Z2343,Z3500⟩,⟨Z1000,Z1566,(R u56 Z2664 56),Z3729⟩⟩,⟨⟨⟨Z434,Z4031,Z434,Z434⟩,Z1191,Z1860,(R u56 Z2863 56)⟩,⟨⟨(R u6 Z653 6),(R (R Z4106 u50 50) u114 114),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1385,Z2117,(R Z3315 u120 120)⟩,⟨Z872,Z1497,Z2439,Z3563⟩,⟨Z1037,Z1586,Z2713,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3832,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1089 70),Z1638,(R u56 Z2756 56)⟩,⟨⟨(R u107 (R u75 Z510 75) 107),Z4054,(R u107 (R u75 Z510 75) 107),(R u107 (R u75 Z510 75) 107)⟩,(R u121 Z1255 121),(R u6 Z1920 6),Z3096⟩,⟨⟨(R u75 (R u71 Z729 71) 75),Z4141,(R u75 (R u71 Z729 71) 75),(R u75 (R u71 Z729 71) 75)⟩,Z1413,Z2242,Z3372⟩,⟨Z928,Z1526,(R u57 Z2503 57),Z3611⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3873,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1124 7),(R (R Z1716 u2 2) u50 50),(R u56 Z2809 56)⟩,⟨⟨(R Z579 u108 108),Z4072,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1307,(R u7 Z1973 7),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z781,Z4161,Z781,Z781⟩,Z1434,Z2330,Z3437⟩,⟨Z964,Z1546,(R (R Z2618 u35 35) u59 59),Z3670⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4017,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1158,Z1799,Z2845⟩,⟨⟨(R Z628 u69 69),Z4091,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u75 Z1356 75),(R u56 Z2025 56),Z3293⟩,⟨(R u65 Z826 65),Z1483,Z2351,Z3510⟩,⟨Z1004,Z1571,Z2681,Z3741⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4035,(R Z443 u2 2),(R Z443 u2 2)⟩,(R (R Z1213 u72 72) u120 120),Z1881,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u70 Z670 70),Z4111,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1389,(R Z2140 u58 58),Z3319⟩,⟨(R (R Z894 u66 66) u114 114),Z1505,Z2446,Z3569⟩,⟨Z1045,Z1595,(R Z2724 u61 61),Z3786⟩⟩⟩,⟨⟨⟨⟨Z161,Z3840,Z161,Z161⟩,(R u70 Z1097 70),(R u1 Z1650 1),(R u56 Z2767 56)⟩,⟨⟨(R u75 (R Z521 u67 67) 75),Z4058,(R u75 (R Z521 u67 67) 75),(R u75 (R Z521 u67 67) 75)⟩,(R u121 Z1261 121),Z1926,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z749,Z4146,Z749,Z749⟩,Z1417,Z2278,Z3378⟩,⟨Z935,Z1533,(R u121 Z2525 121),Z3616⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3877,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1130 7),(R (R Z1742 u66 66) u114 114),(R u56 Z2813 56)⟩,⟨⟨Z599,Z4077,Z599,Z599⟩,(R Z1319 u122 122),(R u71 Z1988 71),Z3231⟩,⟨(R Z790 u72 72),(R Z1451 u61 61),Z2334,Z3446⟩,⟨Z973,Z1552,(R Z2642 u123 123),Z3690⟩⟩,⟨⟨⟨(R u75 (R u65 Z405 65) 75),Z4021,(R u75 (R u65 Z405 65) 75),(R u75 (R u65 Z405 65) 75)⟩,(R u56 Z1170 56),(R u99 Z1826 99),Z2850⟩,⟨⟨(R u6 Z638 6),Z4096,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1377,Z2048,Z3300⟩,⟨(R u65 Z834 65),Z1487,Z2390,Z3519⟩,⟨Z1019,Z1576,(R (R Z2694 u114 114) u120 120),Z3756⟩⟩,⟨⟨⟨Z454,Z4040,Z454,Z454⟩,(R u57 Z1223 57),Z1889,(R u57 Z2926 57)⟩,⟨⟨Z686,(R (R Z4116 u50 50) u114 114),Z686,Z686⟩,Z1393,(R (R (R (R Z2164 u105 105) u108 108) u110 110) u122 122),Z3325⟩,⟨Z900,Z1511,(R Z2459 u64 64),Z3575⟩,⟨Z1057,(R Z1610 u64 64),Z2732,Z3803⟩⟩⟩,⟨⟨⟨⟨Z187,Z3859,Z187,Z187⟩,(R u70 Z1103 70),(R u65 Z1676 65),Z2788⟩,⟨⟨(R Z550 u11 11),Z4063,(R Z550 u11 11),(R Z550 u11 11)⟩,(R Z1291 u58 58),(R u70 Z1944 70),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z758,(R (R Z4151 u50 50) u114 114),Z758,Z758⟩,Z1421,(R Z2297 u61 61),Z3385⟩,⟨(R Z945 u67 67),Z1537,(R u121 Z2532 121),Z3632⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3881,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1144 71),(R u107 (R u99 Z1777 99) 107),Z2819⟩,⟨⟨Z612,Z4082,Z612,Z612⟩,Z1327,(R u71 Z2000 71),(R (R Z3235 u61 61) u64 64)⟩,⟨(R u1 Z802 1),Z1465,Z2339,Z3483⟩,⟨Z981,Z1562,(R u56 Z2654 56),Z3710⟩⟩,⟨⟨⟨Z425,Z4026,Z425,Z425⟩,(R u56 Z1178 56),(R Z1851 u108 108),(R Z2856 u120 120)⟩,⟨⟨(R u6 Z647 6),Z4101,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1381,(R u57 Z2072 57),Z3309⟩,⟨Z845,Z1492,(R Z2404 u43 43),Z3540⟩,⟨Z1031,Z1582,Z2700,Z3760⟩⟩,⟨⟨⟨Z463,Z4045,Z463,Z463⟩,(R u57 Z1231 57),(R Z1900 u69 69),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z700 7),Z4121,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1403,Z2234,Z3333⟩,⟨Z911,Z1516,(R (R (R Z2483 u108 108) u110 110) u111 111),Z3591⟩,⟨(R u6 Z1067 6),Z1620,Z2745,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3829,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1076 6),Z1635,(R Z2752 u125 125)⟩,⟨⟨(R u107 (R u75 Z504 75) 107),Z4050,(R u107 (R u75 Z504 75) 107),(R u107 (R u75 Z504 75) 107)⟩,(R u121 Z1249 121),(R u6 Z1914 6),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4137,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1410,Z2239,Z3351⟩,⟨(R Z924 u3 3),Z1522,Z2488,Z3606⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3864,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1118 7),Z1695,Z2806⟩,⟨⟨(R u75 Z555 75),Z4069,(R u75 Z555 75),(R u75 Z555 75)⟩,Z1298,(R u7 Z1962 7),Z3199⟩,⟨⟨Z775,Z4157,Z775,Z775⟩,Z1427,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3413⟩,⟨Z952,Z1543,Z2607,Z3656⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3886,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1153 71),(R u107 (R u99 Z1786 99) 107),Z2832⟩,⟨⟨Z622,Z4088,Z622,Z622⟩,(R (R Z1347 u11 11) u59 59),(R u56 Z2019 56),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨Z814,(R Z1480 u125 125),Z2345,Z3501⟩,⟨Z1001,Z1567,(R u56 Z2665 56),Z3733⟩⟩,⟨⟨⟨Z437,Z4032,Z437,Z437⟩,Z1194,Z1866,(R u56 Z2865 56)⟩,⟨⟨(R u70 Z661 70),Z4107,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1386,Z2121,(R Z3316 u120 120)⟩,⟨Z873,Z1499,Z2440,Z3564⟩,⟨Z1039,Z1587,Z2716,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3833,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1091 70),Z1639,(R u56 Z2757 56)⟩,⟨⟨(R u107 (R u75 Z513 75) 107),Z4055,(R u107 (R u75 Z513 75) 107),(R u107 (R u75 Z513 75) 107)⟩,(R u121 Z1257 121),(R u6 Z1921 6),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z739,Z4142,Z739,Z739⟩,Z1414,Z2243,Z3373⟩,⟨Z929,Z1528,(R u57 Z2505 57),Z3613⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3874,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1126 7),Z1721,(R u56 Z2810 56)⟩,⟨⟨Z580,Z4074,Z580,Z580⟩,Z1312,(R u7 Z1974 7),(R (R Z3208 u110 110) u125 125)⟩,⟨⟨Z784,Z4165,Z784,Z784⟩,Z1445,Z2331,Z3441⟩,⟨Z965,Z1547,(R (R Z2619 u35 35) u59 59),Z3675⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4018,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1163,(R Z1820 u35 35),Z2846⟩,⟨⟨(R Z631 u69 69),Z4093,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1370 u123 123),(R u56 Z2028 56),Z3294⟩,⟨(R u65 Z828 65),Z1484,Z2384,Z3512⟩,⟨Z1008,Z1572,Z2682,Z3746⟩⟩,⟨⟨⟨Z450,Z4036,Z450,Z450⟩,(R (R Z1215 u72 72) u120 120),Z1883,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u70 Z673 70),Z4112,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1390,(R Z2141 u58 58),Z3320⟩,⟨(R (R Z896 u66 66) u114 114),Z1508,Z2450,Z3570⟩,⟨Z1048,Z1599,(R Z2725 u61 61),Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3841,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u70 Z1099 70),(R u1 Z1659 1),(R u56 Z2768 56)⟩,⟨⟨Z527,Z4060,Z527,Z527⟩,Z1269,(R u70 Z1935 70),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z751,(R (R Z4147 u50 50) u114 114),Z751,Z751⟩,Z1418,Z2280,Z3380⟩,⟨Z937,Z1534,(R u121 Z2528 121),Z3617⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3878,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1132,(R (R Z1744 u66 66) u114 114),(R u56 Z2814 56)⟩,⟨⟨(R Z601 u5 5),Z4078,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1320 u122 122),(R u99 (R u71 Z1991 71) 99),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z792,(R Z1452 u61 61),Z2335,Z3469⟩,⟨Z974,Z1553,Z2647,Z3696⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4023,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u56 Z1172 56),(R u99 Z1828 99),(R Z2853 u120 120)⟩,⟨⟨(R u6 Z641 6),Z4097,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1378,(R (R Z2060 u72 72) u120 120),Z3302⟩,⟨(R u65 Z835 65),Z1488,Z2392,Z3521⟩,⟨Z1022,Z1578,(R (R Z2695 u114 114) u120 120),Z3757⟩⟩,⟨⟨⟨Z457,(R (R Z4041 u50 50) u114 114),Z457,Z457⟩,(R u57 Z1225 57),Z1890,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z688 7),Z4117,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1394,(R (R (R (R Z2166 u105 105) u108 108) u110 110) u122 122),Z3327⟩,⟨Z902,Z1512,(R Z2460 u64 64),Z3577⟩,⟨(R u6 Z1060 6),(R Z1612 u64 64),Z2733,Z3805⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3860,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1105,(R u99 (R u65 Z1679 65) 99),(R (R Z2800 u114 114) u120 120)⟩,⟨⟨(R Z551 u11 11),Z4064,(R Z551 u11 11),(R Z551 u11 11)⟩,(R Z1292 u58 58),(R u70 Z1947 70),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z760 u8 8),(R (R Z4152 u50 50) u114 114),(R Z760 u8 8),(R Z760 u8 8)⟩,Z1422,(R Z2299 u61 61),Z3386⟩,⟨(R Z948 u67 67),Z1538,(R Z2537 u114 114),Z3633⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3882,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1146 71),(R u99 Z1778 99),Z2820⟩,⟨⟨Z613,(R (R Z4083 u50 50) u114 114),Z613,Z613⟩,(R Z1343 u11 11),(R u99 (R u71 Z2003 71) 99),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u1 Z804 1),Z1471,Z2340,Z3488⟩,⟨Z995,Z1563,Z2655,Z3712⟩⟩,⟨⟨⟨Z427,Z4027,Z427,Z427⟩,(R u56 Z1181 56),Z1852,(R Z2857 u120 120)⟩,⟨⟨(R u6 Z648 6),Z4102,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1382,(R u57 Z2074 57),(R Z3311 u120 120)⟩,⟨Z847,Z1493,Z2435,Z3545⟩,⟨Z1032,Z1583,Z2706,Z3761⟩⟩,⟨⟨⟨Z466,Z4046,Z466,Z466⟩,(R u57 Z1232 57),(R Z1901 u69 69),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u7 Z701 7),Z4122,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1404,Z2235,Z3335⟩,⟨Z913,Z1517,(R (R (R Z2484 u108 108) u110 110) u111 111),Z3593⟩,⟨(R u6 Z1069 6),Z1622,(R Z2747 u125 125),Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3830,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1077 6),Z1636,Z2753⟩,⟨⟨(R u75 Z506 75),Z4051,(R u75 Z506 75),(R u75 Z506 75)⟩,(R u121 Z1251 121),(R u6 Z1915 6),(R (R Z3076 u58 58) u59 59)⟩,⟨⟨(R u75 (R u71 Z723 71) 75),Z4139,(R u75 (R u71 Z723 71) 75),(R u75 (R u71 Z723 71) 75)⟩,Z1411,Z2240,Z3352⟩,⟨Z925,Z1523,(R u57 Z2499 57),Z3608⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3866,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1120 7),Z1698,(R u56 Z2807 56)⟩,⟨⟨(R u75 Z556 75),(R (R Z4070 u50 50) u114 114),(R u75 Z556 75),(R u75 Z556 75)⟩,Z1301,(R u7 Z1967 7),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z777,Z4159,Z777,Z777⟩,Z1428,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3415⟩,⟨Z956,Z1544,(R (R Z2615 u35 35) u59 59),Z3661⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4015,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1155 71),(R u107 (R u99 Z1789 99) 107),Z2843⟩,⟨⟨Z625,Z4089,Z625,Z625⟩,(R (R Z1348 u11 11) u59 59),Z2022,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨(R u65 Z821 65),Z1481,Z2346,Z3505⟩,⟨Z1002,Z1569,(R u56 Z2666 56),Z3735⟩⟩,⟨⟨⟨Z440,Z4033,Z440,Z440⟩,Z1200,Z1869,(R u56 Z2871 56)⟩,⟨⟨(R u70 Z664 70),Z4108,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1387,Z2124,Z3317⟩,⟨Z876,Z1500,Z2442,Z3566⟩,⟨Z1041,Z1588,(R Z2721 u61 61),Z3773⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3835,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1093 70),(R u1 Z1647 1),Z2761⟩,⟨⟨(R u107 (R u75 Z516 75) 107),(R (R Z4056 u50 50) u114 114),(R u107 (R u75 Z516 75) 107),(R u107 (R u75 Z516 75) 107)⟩,(R u121 Z1258 121),(R u6 Z1924 6),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z745,Z4144,Z745,Z745⟩,Z1415,(R Z2247 u43 43),Z3375⟩,⟨Z931,Z1531,(R u57 Z2506 57),Z3614⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3875,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1127 7),Z1724,(R u56 Z2811 56)⟩,⟨⟨Z590,Z4075,Z590,Z590⟩,(R Z1317 u122 122),(R u7 Z1978 7),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R Z786 u72 72),Z4166,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1449,Z2332,Z3443⟩,⟨Z966,Z1549,(R u99 Z2623 99),Z3686⟩⟩,⟨⟨⟨(R u75 (R u65 Z396 65) 75),Z4019,(R u75 (R u65 Z396 65) 75),(R u75 (R u65 Z396 65) 75)⟩,(R u56 Z1167 56),(R Z1824 u35 35),Z2847⟩,⟨⟨Z633,Z4094,Z633,Z633⟩,Z1375,(R Z2033 u8 8),Z3296⟩,⟨(R u65 Z830 65),Z1485,Z2385,Z3515⟩,⟨Z1009,Z1573,Z2683,Z3752⟩⟩,⟨⟨⟨Z451,Z4037,Z451,Z451⟩,Z1216,Z1884,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u70 Z676 70),Z4114,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1391,(R Z2142 u58 58),Z3321⟩,⟨(R (R Z897 u66 66) u114 114),Z1509,(R Z2456 u64 64),Z3572⟩,⟨(R Z1051 u69 69),Z1601,Z2727,Z3789⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3854,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1100 70),(R u99 (R u65 Z1670 65) 99),(R Z2778 u50 50)⟩,⟨⟨Z538,Z4061,Z538,Z538⟩,Z1275,(R u70 Z1938 70),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z752,(R (R Z4148 u50 50) u114 114),Z752,Z752⟩,Z1419,Z2283,Z3382⟩,⟨Z939,Z1535,(R u121 Z2529 121),Z3619⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3879,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1139 71),(R u107 (R u99 Z1774 99) 107),(R u56 Z2815 56)⟩,⟨⟨(R Z602 u5 5),Z4079,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1321 u122 122),(R u71 Z1994 71),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u1 Z795 1),(R Z1453 u61 61),Z2336,Z3470⟩,⟨Z976,Z1555,(R u56 Z2652 56),Z3707⟩⟩,⟨⟨⟨Z421,Z4024,Z421,Z421⟩,Z1174,(R u99 Z1829 99),(R Z2854 u120 120)⟩,⟨⟨(R u6 Z642 6),Z4099,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1379,(R (R Z2061 u72 72) u120 120),Z3303⟩,⟨(R u65 Z837 65),Z1490,Z2396,Z3522⟩,⟨(R Z1025 u5 5),Z1579,(R (R Z2696 u114 114) u120 120),Z3758⟩⟩,⟨⟨⟨Z459,Z4042,Z459,Z459⟩,(R u57 Z1226 57),Z1892,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z694 7),Z4118,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1395,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3328⟩,⟨Z905,Z1513,(R Z2461 u64 64),Z3579⟩,⟨(R u6 Z1063 6),(R Z1613 u64 64),Z2738,Z3806⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3861,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1110,(R u99 (R u65 Z1682 65) 99),(R (R Z2801 u114 114) u120 120)⟩,⟨⟨(R Z552 u11 11),Z4065,(R Z552 u11 11),(R Z552 u11 11)⟩,(R Z1293 u58 58),(R u70 Z1950 70),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z761 u8 8),Z4153,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1423,(R Z2301 u61 61),Z3388⟩,⟨(R Z949 u67 67),Z1539,Z2594,Z3635⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3883,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1148 71),(R u107 (R u99 Z1780 99) 107),Z2821⟩,⟨⟨Z616,Z4084,Z616,Z616⟩,(R Z1344 u59 59),Z2011,Z3246⟩,⟨(R u1 Z808 1),(R Z1476 u125 125),Z2341,Z3491⟩,⟨Z998,Z1564,Z2656,Z3713⟩⟩,⟨⟨⟨Z431,Z4029,Z431,Z431⟩,(R Z1184 u8 8),Z1857,(R u56 Z2860 56)⟩,⟨⟨(R u6 Z650 6),Z4104,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1383,(R u57 Z2081 57),(R Z3312 u120 120)⟩,⟨Z856,Z1494,Z2436,Z3546⟩,⟨Z1034,Z1584,Z2707,Z3762⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4047,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u57 Z1234 57),Z1905,Z3052⟩,⟨⟨(R u7 Z706 7),Z4132,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1405,Z2236,Z3337⟩,⟨Z916,Z1518,(R (R Z2485 u110 110) u111 111),Z3595⟩,⟨(R u6 Z1071 6),Z1626,(R Z2748 u125 125),Z3826⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
