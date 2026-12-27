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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 123155503644696) (lf 286739) (lf 286739)) (lf 3288719399) (lf 1614019) (lf 140203773485231)) (node (node (lf 1499289) (lf 136352327729216) (lf 1499289) (lf 1499289)) (lf 11363464594523139899412) (lf 15906480325) (lf 141304358772929)) (node (lf 53328528777241) (lf 9150449853405433594008) (lf 16980336853) (lf 3522857)) (node (lf 1035927981531660455) (lf 35738356244527) (lf 7047028777) (lf 3375457))) (node (node (node (lf 13423149193) (lf 126455112319016) (lf 13423149193) (lf 13423149193)) (lf 16040452267) (lf 15503794371) (lf 1657384043480219696)) (node (node (lf 1269787) (lf 128657088397396) (lf 1269787) (lf 1269787)) (lf 1396146674501828646) (lf 53331750412361) (lf 3326211)) (node (lf 6644080675) (lf 105015911211163) (lf 1135030265628426396) (lf 3408183)) (node (lf 128104447402149) (lf 106115691405495) (lf 13355938164705535279146) (lf 3342701))) (node (node (node (lf 13825851550) (lf 138550545711156) (lf 13825851550) (lf 13825851550)) (lf 106114751783085) (lf 128106595131529) (lf 17181909176)) (node (node (lf 1946378261) (lf 1917034) (lf 1946378261) (lf 1946378261)) (lf 66524279136297) (lf 1744981) (lf 3326221)) (node (lf 29139809902627) (lf 68723570860061) (lf 12986944728738332016672) (lf 3408193)) (node (lf 10994736874783114616866) (lf 7084410014100092207262) (lf 8389501035) (lf 3252619))) (node (node (node (lf 46731190542357) (lf 116560715481146) (lf 46731190542357) (lf 46731190542357)) (lf 3959840787) (lf 981897982156300482) (lf 210015244632158)) (node (lf 2214846491) (lf 106115288719529) (lf 53332287234073) (lf 3195163)) (node (lf 56628540203047) (lf 139100906021045) (lf 1892455) (lf 3342673)) (node (lf 4094009381) (lf 106115691389089) (lf 7449960527) (lf 3539325)))) (node (node (node (node (lf 1335443) (lf 136349643374616) (lf 1335443) (lf 1335443)) (lf 4228243499) (lf 1859779) (lf 1144045712696983726)) (node (node (lf 100066162573458) (lf 119860189937736) (lf 100066162573458) (lf 100066162573458)) (lf 101716973625493) (lf 6376005711) (lf 141303956119745)) (node (lf 10625756950164884652056) (lf 34638710399003) (lf 15101239501) (lf 3309867)) (node (lf 57727112241189) (lf 35738356211743) (lf 128108608430249) (lf 3490145))) (node (node (node (lf 147339658756124) (lf 139649252048936) (lf 147339658756124) (lf 147339658756124)) (lf 8781505959783715651750) (lf 1695939) (lf 203416228479026)) (node (node (lf 10404224882845128286226) (lf 123159932829786) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12416639143) (lf 5436448841) (lf 3482023)) (node (lf 87650737709102135901454371) (lf 855787295844155546) (lf 69825498701903) (lf 3359035)) (node (lf 8560118009301034123428) (lf 106115691372719) (lf 131407546245291) (lf 3408241))) (node (node (node (lf 5570207763) (lf 109963377180726) (lf 5570207763) (lf 5570207763)) (lf 105564995961004) (lf 58829040083011) (lf 2072701)) (node (node (lf 4093878293) (lf 128658296356966) (lf 4093878293) (lf 4093878293)) (lf 66524816023605) (lf 12544182333624451366932) (lf 3260687)) (node (lf 99517145063587) (lf 68723839311917) (lf 7181492323) (lf 3547567)) (node (lf 129204227498147) (lf 9371806279240076607646) (lf 8389501005) (lf 3449251))) (node (node (node (lf 10182981046451145187346) (lf 126456320278586) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12148170899) (lf 5167996997) (lf 1720444884026638398)) (node (lf 6375858207) (lf 106115288703145) (lf 1794139) (lf 3211553)) (node (lf 96218610196643) (lf 106115557138589) (lf 1612345848116297766) (lf 3473749)) (node (lf 11611234469) (lf 141300197728433) (lf 7449927727) (lf 3441023)))) (node (node (node (node (lf 1122313) (lf 100066832859176) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 46734412161093) (lf 7449976913)) (node (node (lf 10330573028832560971784) (lf 128656283091016) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 828761849185206420) (lf 7449862223) (lf 1157563659344150720)) (node (lf 106113677893785) (lf 11584834534455804051498) (lf 16980385949) (lf 3309873)) (node (lf 31338833158153) (lf 34638576148527) (lf 128108541313192) (lf 3359079))) (node (node (node (lf 13691617436) (lf 109963242962996) (lf 13691617436) (lf 13691617436)) (lf 3288719401) (lf 126457663258818) (lf 206716307046488)) (node (node (lf 102815008776339) (lf 139652607492186) (lf 102815008776339) (lf 102815008776339)) (lf 35737953558581) (lf 123709085556937) (lf 3178761)) (node (lf 15235063971) (lf 35738222026805) (lf 12913153249393756454942) (lf 3178813)) (node (lf 8560118009301034107016) (lf 140200686117023) (lf 131407411962027) (lf 3506545))) (node (node (node (lf 12013707411) (lf 1490998) (lf 12013707411) (lf 12013707411)) (lf 3691421747) (lf 12175328513094859710530) (lf 208915598770236)) (node (node (lf 1286299) (lf 136355146301546) (lf 1286299) (lf 1286299)) (lf 35737953443865) (lf 14295793812) (lf 3195157)) (node (lf 98967322140834) (lf 95507501207548606221221916) (lf 7181459491) (lf 3342661)) (node (lf 129205167055019) (lf 35738356162593) (lf 139104127639725) (lf 3187075))) (node (node (node (lf 99516339658901) (lf 139650460008506) (lf 99516339658901) (lf 99516339658901)) (lf 12550824099) (lf 7315497029) (lf 17181958334)) (node (lf 1302683) (lf 136901614280873) (lf 1558295504352788506) (lf 3227941)) (node (lf 127005338443943) (lf 139100905971885) (lf 1908841) (lf 3359067)) (node (lf 12685025453) (lf 9445602264933595480224) (lf 61030076833839) (lf 92369177608216)))) (node (node (node (node (lf 145140367032329) (lf 116559507521576) (lf 145140367032329) (lf 145140367032329)) (lf 12819243183) (lf 117111747322053) (lf 1657385143260479568)) (node (node (lf 10268876937) (lf 119860995244116) (lf 10268876937) (lf 10268876937)) (lf 34638441930791) (lf 1695947) (lf 3219847)) (node (lf 1008911880453079196) (lf 105016045559979) (lf 1008926177527169180) (lf 3473717)) (node (lf 89464347790445215167578120) (lf 69823216705567) (lf 61030076801067) (lf 3539303))) (node (node (node (lf 148439304618014) (lf 1474612) (lf 148439304618014) (lf 148439304618014)) (lf 4362477613) (lf 99135754527527676485861384) (lf 1693419987324829752)) (node (node (lf 837756402579759250) (lf 136354475212896) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953558569) (lf 5704933443) (lf 3195149)) (node (lf 12013887651) (lf 33539064504365) (lf 53332689952801) (lf 3277119)) (node (lf 58827831877675) (lf 140200551866543) (lf 1071986469458493610) (lf 3424627))) (node (node (node (lf 29138736029715) (lf 138550679928886) (lf 29138736029715) (lf 29138736029715)) (lf 3959873587) (lf 120410416439491) (lf 16980484285)) (node (node (lf 12684861589) (lf 139654620758136) (lf 12684861589) (lf 12684861589)) (lf 106115288719541) (lf 66526426865737) (lf 3408153)) (node (lf 56628003282983) (lf 106115557187741) (lf 15504007331) (lf 3195211)) (node (lf 1417261) (lf 11806208975238511067168) (lf 138554371571884) (lf 3416479))) (node (node (node (lf 954848893111279762) (lf 123158187999296) (lf 954848893111279762) (lf 954848893111279762)) (lf 33538661834773) (lf 1679563) (lf 141304359002337)) (node (lf 35736342749209) (lf 136902151184537) (lf 15101288653) (lf 3227943)) (node (lf 127005875298467) (lf 9298010295745849426076) (lf 66527500755017) (lf 3211615)) (node (lf 15906349229) (lf 5033730115) (lf 140203773485287) (lf 105563317338136))))) (node (node (node (node (node (lf 548883) (lf 1245208) (lf 548883) (lf 548883)) (lf 4228259887) (lf 13624713411) (lf 140203773452495)) (node (node (lf 1302675) (lf 138551351017536) (lf 1302675) (lf 1302675)) (lf 101716973740181) (lf 1941709) (lf 141304224751841)) (node (lf 53330676293661) (lf 9150449853405433495704) (lf 14698586269) (lf 3162411)) (node (lf 1035927981531652258) (lf 35738356244511) (lf 66527500509225) (lf 3408225))) (node (node (node (lf 368669) (lf 128654135607336) (lf 368669) (lf 368669)) (lf 12819226791) (lf 1695945) (lf 811091)) (node (node (lf 50031738724379) (lf 136353669906516) (lf 50031738724379) (lf 50031738724379)) (lf 1396149973103861798) (lf 5436465225) (lf 3350935)) (node (lf 2886000675) (lf 102816351084699) (lf 53332690034767) (lf 3424567)) (node (lf 128104447385737) (lf 106115691405487) (lf 13355929156955920744490) (lf 3285391))) (node (node (node (lf 1204243) (lf 139650057355316) (lf 1204243) (lf 1204243)) (lf 106114751783081) (lf 1044949476249731208) (lf 16712007864)) (node (node (lf 4093878299) (lf 2031736) (lf 4093878299) (lf 4093878299)) (lf 66524279136281) (lf 48933972369429) (lf 3162383)) (node (lf 29140078370853) (lf 35738221977645) (lf 1585320401054597152) (lf 3440961)) (node (lf 102816082665643) (lf 9371810785588751548590) (lf 7315742797) (lf 3375481))) (node (node (node (lf 46732801155093) (lf 119859250413626) (lf 46732801155093) (lf 46732801155093)) (lf 12282405043) (lf 1053955576194228418) (lf 210015244632126)) (node (lf 4228128799) (lf 136902151184567) (lf 66526963769369) (lf 3244315)) (node (lf 10846928735012546469922) (lf 139100906021037) (lf 61029942616103) (lf 3375445)) (node (lf 7315234853) (lf 141300197744825) (lf 7449960495) (lf 3359103)))) (node (node (node (node (lf 1597587) (lf 138548666662936) (lf 1597587) (lf 1597587)) (lf 7449468971) (lf 42336097181763) (lf 1076488969238724782)) (node (node (lf 1253401) (lf 123158724870216) (lf 1253401) (lf 1253401)) (lf 103915996881045) (lf 7449747535) (lf 1157564759124410592)) (node (lf 10625756967207516225564) (lf 33539064487963) (lf 16980386005) (lf 3457327)) (node (lf 31339370061863) (lf 69823350956087) (lf 136904835670185) (lf 3514795))) (node (node (node (lf 1417373) (lf 100067638165556) (lf 1417373) (lf 1417373)) (lf 1450033) (lf 15503843523) (lf 1859763)) (node (node (lf 10404368998033204142098) (lf 1785946) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12819292339) (lf 6510223437) (lf 3514795)) (node (lf 11208532131) (lf 846779546229620890) (lf 69825498701855) (lf 3391803)) (node (lf 8560081976655523119240) (lf 106115691372703) (lf 130307900334283) (lf 3441009))) (node (node (node (lf 3422773267) (lf 116560447045686) (lf 3422773267) (lf 3422773267)) (lf 105564995961000) (lf 58829979623499) (lf 25502392428)) (node (node (lf 10805813403) (lf 136354877866086) (lf 10805813403) (lf 10805813403)) (lf 31339638497305) (lf 1531270608053633044) (lf 3293455)) (node (lf 99517413499043) (lf 68723839311901) (lf 6913024067) (lf 3178821)) (node (lf 129205167038635) (lf 1581121) (lf 8389500973) (lf 3473785))) (node (node (node (lf 99516071190675) (lf 128655343566906) (lf 99516071190675) (lf 99516071190675)) (lf 12550856883) (lf 7315497035) (lf 141304358887615)) (node (lf 10805829787) (lf 106115288703129) (lf 52232909905947) (lf 3277089)) (node (lf 100616656707747) (lf 139101174472885) (lf 1612349146718330918) (lf 3490133)) (node (lf 12684992683) (lf 7121298999747529801888) (lf 8523735119) (lf 3473791)))) (node (node (node (node (lf 40134926082057) (lf 102265856147496) (lf 40134926082057) (lf 40134926082057)) (lf 91277957943850287122169894) (lf 1459208065542299714) (lf 7449976881)) (node (node (lf 10330573028833030774792) (lf 136352864600136) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 846776247694688404) (lf 14027448523) (lf 3162371)) (node (lf 123708011454621) (lf 11584834534455804051482) (lf 16980287693) (lf 3375413)) (node (lf 57728185999397) (lf 34638576148511) (lf 136355079848104) (lf 3408231))) (node (node (node (lf 385055) (lf 116560312827956) (lf 385055) (lf 385055)) (lf 4362477615) (lf 1646665) (lf 206716307046456)) (node (node (lf 120407194820755) (lf 1835104) (lf 120407194820755) (lf 120407194820755)) (lf 31339772813353) (lf 114912791199944) (lf 3211529)) (node (lf 11476983971) (lf 35738222026797) (lf 1843297) (lf 3195197)) (node (lf 1400875) (lf 105015911309487) (lf 129207851638955) (lf 3539313))) (node (node (node (lf 1269907) (lf 126456051843126) (lf 1269907) (lf 1269907)) (lf 3959857203) (lf 129206509478091) (lf 208915598770236)) (node (node (lf 10805813397) (lf 138554169589866) (lf 10805813397) (lf 10805813397)) (lf 66524816023593) (lf 53332287332425) (lf 3227925)) (node (lf 98967590576290) (lf 95509714830349899919622172) (lf 13060772241828601151522) (lf 3424585)) (node (lf 129205167022243) (lf 35738222010401) (lf 130307833036972) (lf 3219847))) (node (node (node (lf 117110136316053) (lf 109964048269376) (lf 117110136316053) (lf 117110136316053)) (lf 12550824083) (lf 12249124497688531386436) (lf 140754603065534)) (node (lf 12819095707) (lf 136901614280857) (lf 14698504347) (lf 3309861)) (node (lf 127005875314855) (lf 139100905971869) (lf 8121032807) (lf 3391835)) (node (lf 15906250925) (lf 9445602264933327044768) (lf 69826438291535) (lf 98966247473176)))) (node (node (node (node (lf 110512261243017) (lf 119858042454056) (lf 110512261243017) (lf 110512261243017)) (lf 16040468655) (lf 112163609419970) (lf 1657385143260479536)) (node (node (lf 12416393365) (lf 123159530176596) (lf 12416393365) (lf 12416393365)) (lf 11437260579666835947558) (lf 16040714443) (lf 3227907)) (node (lf 1335331) (lf 103916399648923) (lf 1135030266031145116) (lf 3506485)) (node (lf 89464347826474012186542088) (lf 69823216672815) (lf 61030076604459) (lf 3391851))) (node (node (node (lf 1433759) (lf 126455917625396) (lf 1433759) (lf 1433759)) (lf 4362477609) (lf 15638012101) (lf 141303956185273)) (node (node (lf 981871590655615122) (lf 138553498501216) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953558553) (lf 5704933395) (lf 3244301)) (node (lf 15235113123) (lf 33539064504349) (lf 1585320401457315920) (lf 3309887)) (node (lf 58827831894059) (lf 140200551866527) (lf 1062978719843958954) (lf 3473779))) (node (node (node (lf 46730922074131) (lf 139650191573046) (lf 46730922074131) (lf 46730922074131)) (lf 3691405347) (lf 129206509461699) (lf 140754468831420)) (node (node (lf 1286293) (lf 139654889193596) (lf 1286293) (lf 1286293)) (lf 101717107974313) (lf 48933972287513) (lf 3424537)) (node (lf 56628540153895) (lf 139101174472891) (lf 15772442819) (lf 3342667)) (node (lf 3020251173) (lf 11806208974138999439392) (lf 1957999) (lf 3441021))) (node (node (node (lf 1253523) (lf 1572928) (lf 1253523) (lf 1253523)) (lf 11363464596172608782372) (lf 15906480331) (lf 141304359002305)) (node (lf 53328528793625) (lf 136901614182553) (lf 16980386011) (lf 3375401)) (node (lf 819750800968704162) (lf 9298023808193998979228) (lf 66527500754985) (lf 3277151)) (node (lf 8707709976289488486564) (lf 5570601027) (lf 131407411994831) (lf 109961363914776))))) (node (node (node (node (node (lf 548899) (lf 126454038577176) (lf 548899) (lf 548899)) (lf 7449485359) (lf 15235326147) (lf 140203773452463)) (node (node (lf 1499283) (lf 139650862661696) (lf 1499283) (lf 1499283)) (lf 103915996995733) (lf 1695823) (lf 141304224751809)) (node (lf 53330676293657) (lf 9150449853405299277976) (lf 16980336845) (lf 3195179)) (node (lf 1384489) (lf 69823350956091) (lf 136904835915977) (lf 3440993))) (node (node (node (lf 630813) (lf 136350717116456) (lf 630813) (lf 630813)) (lf 16040452263) (lf 15503843529) (lf 811059)) (node (node (lf 50031738740763) (lf 138552693194836) (lf 50031738740763) (lf 50031738740763)) (lf 1396149973036711974) (lf 6510223439) (lf 3416479)) (node (lf 6644097059) (lf 855787295844221098) (lf 69825498701915) (lf 3473719)) (node (lf 128105521225897) (lf 106115691405471) (lf 131407546245347) (lf 3342703))) (node (node (node (lf 1812111379) (lf 102266795671606) (lf 1812111379) (lf 1812111379)) (lf 106114751766697) (lf 1663051) (lf 140754200363192)) (node (node (lf 2214830101) (lf 2064508) (lf 2214830101) (lf 2214830101)) (lf 35737953542185) (lf 1531272257522516036) (lf 3211535)) (node (lf 1315075283132653602) (lf 35738221977629) (lf 140752589553824) (lf 3473729)) (node (lf 129204361732267) (lf 9371810785588751548574) (lf 7315742765) (lf 3408249))) (node (node (node (lf 46732801187861) (lf 123157785346106) (lf 46732801187861) (lf 46732801187861)) (lf 12550840499) (lf 1679437) (lf 210015244501054)) (node (lf 6375612447) (lf 136901614297257) (lf 66526426767385) (lf 3277083)) (node (lf 10847144907794660253730) (lf 139100906021021) (lf 1612349146718330978) (lf 3391829)) (node (lf 7315365933) (lf 141300197744817) (lf 8523735143) (lf 3383707)))) (node (node (node (node (lf 1597603) (lf 139648178307096) (lf 1597603) (lf 1597603)) (lf 4228243495) (lf 46734143692867) (lf 1144045712696787118)) (node (node (lf 48930482233365) (lf 1638472) (lf 48930482233365) (lf 48930482233365)) (lf 846777897163571364) (lf 6375989323) (lf 1157564759124213952)) (node (lf 106113677910169) (lf 32439015923739) (lf 15101239453) (lf 3178801)) (node (lf 31339370061861) (lf 69823350956079) (lf 136355080093896) (lf 3539297))) (node (node (node (lf 1679517) (lf 102266661453876) (lf 1679517) (lf 1679517)) (lf 3288719405) (lf 1892547) (lf 1851570)) (node (node (lf 102814874558611) (lf 126458467762266) (lf 102814874558611) (lf 102814874558611)) (lf 855785096552530086) (lf 6510223433) (lf 3547567)) (node (lf 11476967587) (lf 855786745484361882) (lf 69825364451407) (lf 3440955)) (node (lf 8560118005452542083208) (lf 140200686117047) (lf 130307900334251) (lf 3457393))) (node (node (node (lf 1220755) (lf 119858981978166) (lf 1220755) (lf 1220755)) (lf 105564995944616) (lf 58829979639883) (lf 208915598770236)) (node (node (lf 10537361557) (lf 138553901154406) (lf 10537361557) (lf 10537361557)) (lf 66524279119913) (lf 1531272257522401300) (lf 3326223)) (node (lf 99517413531813) (lf 68723570810925) (lf 6913024035) (lf 3195205)) (node (lf 102816082649251) (lf 35738356260921) (lf 13429788191944845393964) (lf 3506553))) (node (node (node (lf 117108257235091) (lf 136351925076026) (lf 117108257235091) (lf 117108257235091)) (lf 12282388643) (lf 5436448837) (lf 17181958382)) (node (lf 1319071) (lf 136902151184565) (lf 1558297154224275530) (lf 3457315)) (node (lf 127004935774371) (lf 139101174472877) (lf 15638257891) (lf 3539285)) (node (lf 15906218155) (lf 9445602264933595545776) (lf 8523735087) (lf 3506559)))) (node (node (node (node (lf 145138219417609) (lf 105564391079976) (lf 145138219417609) (lf 145138219417609)) (lf 11879702699) (lf 117111478853827) (lf 7449944145)) (node (node (lf 84628054252200188107194376) (lf 138551887888456) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 846777897163456660) (lf 1712335) (lf 3187075)) (node (lf 123708011454617) (lf 11584825526706189451290) (lf 16980287645) (lf 3391797)) (node (lf 89462576903014139050622984) (lf 69823216705591) (lf 1925227) (lf 3424615))) (node (node (node (lf 647199) (lf 119858847760436) (lf 647199) (lf 647199)) (lf 35737416605737) (lf 12101532535098593321028) (lf 206716306915384)) (node (node (lf 120409073901723) (lf 126458870415456) (lf 120409073901723) (lf 120409073901723)) (lf 31339772813337) (lf 123159329751244) (lf 3227913)) (node (lf 12013854883) (lf 35738222026781) (lf 53332690018385) (lf 3277117)) (node (lf 58827026571307) (lf 105015911309471) (lf 1071986469458690250) (lf 3359091))) (node (node (node (lf 1466515) (lf 128655075131446) (lf 1466515) (lf 1466515)) (lf 3557187619) (lf 129206375243971) (lf 17249050861)) (node (node (lf 12684894365) (lf 139653681234026) (lf 12684894365) (lf 12684894365)) (lf 66524816023577) (lf 66526963769429) (lf 3277077)) (node (lf 1368103) (lf 106115557187765) (lf 15772475619) (lf 3457353)) (node (lf 837765199746654370) (lf 11806208975238779568176) (lf 1135037413930401964) (lf 3375485))) (node (node (node (lf 117110136348821) (lf 116561118134336) (lf 117110136348821) (lf 117110136348821)) (lf 6863008549520194945170) (lf 14027432139) (lf 17114710206)) (node (lf 1564831) (lf 106115288604825) (lf 14698496154) (lf 3162407)) (node (lf 100617059360931) (lf 7084401006900703232156) (lf 7047274569) (lf 3440987)) (node (lf 12684992677) (lf 9445602263833815416992) (lf 69826438291503) (lf 100065759117336)))) (node (node (node (node (lf 11275534473) (lf 123156577386536) (lf 11275534473) (lf 11275534473)) (lf 11745452199) (lf 116561924366530) (lf 1657385143260282928)) (node (node (lf 10805780617) (lf 1736788) (lf 10805780617) (lf 10805780617)) (lf 11437260579666835947558) (lf 1958095) (lf 3260675)) (node (lf 2617548835) (lf 105015911276715) (lf 1135030266031079580) (lf 3522869)) (node (lf 89464347826477860678582280) (lf 69823216672799) (lf 13355938164705535475786) (lf 3441003))) (node (node (node (lf 1695903) (lf 128654940913716) (lf 1695903) (lf 1695903)) (lf 11215908654132681343016) (lf 13490495625) (lf 17181909224)) (node (node (lf 981886983818403986) (lf 139653010145376) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524816023607) (lf 6107586627) (lf 3260685)) (node (lf 8338730055520019054755) (lf 68723570860085) (lf 1585320401457315872) (lf 3350935)) (node (lf 58827831861283) (lf 140200551833775) (lf 1071985919098699946) (lf 3506547))) (node (node (node (lf 46732801122323) (lf 105565599039546) (lf 46732801122323) (lf 46732801122323)) (lf 3691405331) (lf 129207314800843) (lf 2089087)) (node (lf 1548445) (lf 101717107974297) (lf 66526426865689) (lf 3490073)) (node (lf 56628003266595) (lf 103916399665325) (lf 15772442787) (lf 3457357)) (node (lf 3288703013) (lf 106115691421881) (lf 7449960551) (lf 3473789))) (node (node (node (lf 12282224793) (lf 126456722931776) (lf 12282224793) (lf 12282224793)) (lf 11363464596172608782356) (lf 1712333) (lf 141304358969569)) (node (lf 53330676293663) (lf 7084382990303170461848) (lf 15101288605) (lf 3424553)) (node (lf 1035923583082487970) (lf 1564735) (lf 8121032777) (lf 3318163)) (node (lf 1433647) (lf 6644342851) (lf 131407411994799) (lf 116558433779736))))) (node (node (node (node (node (lf 141841429446674) (lf 128653061865496) (lf 141841429446674) (lf 141841429446674)) (lf 3154468903) (lf 1663171) (lf 1144045712696983758)) (node (node (lf 1499295) (lf 116561655005256) (lf 1499295) (lf 1499295)) (lf 99517816152213) (lf 5436465227) (lf 141304224555201)) (node (lf 10625612834976808796184) (lf 1531963) (lf 16980336797) (lf 3260715)) (node (lf 26940786663461) (lf 35738356211759) (lf 136904835915945) (lf 3473761))) (node (node (node (lf 630829) (lf 138549740404776) (lf 630829) (lf 630829)) (lf 16040583343) (lf 1892553) (lf 679987)) (node (node (lf 50031738707987) (lf 139652204838996) (lf 50031738707987) (lf 50031738707987)) (lf 12819308727) (lf 53331750395977) (lf 3449251)) (node (lf 6644129827) (lf 855787295844221082) (lf 53332690034719) (lf 3522871)) (node (lf 6789194545579406164104) (lf 140200686117051) (lf 131407546245323) (lf 3375473))) (node (node (node (lf 3422724115) (lf 105565330604086) (lf 3422724115) (lf 3422724115)) (lf 97318457409704) (lf 50032947060803) (lf 140754200363192)) (node (node (lf 4093911069) (lf 2080894) (lf 4093911069) (lf 4093911069)) (lf 35737953542169) (lf 1531272257522515988) (lf 3244303)) (node (lf 95119098552483) (lf 68723839311925) (lf 1859683) (lf 3522881)) (node (lf 102815948431523) (lf 9371810785588483047582) (lf 68726792478797) (lf 3424633))) (node (node (node (lf 10182836931263069331474) (lf 1523770) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12148170915) (lf 5436448843) (lf 1720444884026638398)) (node (lf 6375596059) (lf 136901614297241) (lf 12691900403601361141784) (lf 3178785)) (node (lf 10847144912193109418018) (lf 106115557138605) (lf 13208364209916567371814) (lf 3424597)) (node (lf 11879686315) (lf 141300197728441) (lf 7449927759) (lf 3408255)))) (node (node (node (node (lf 13020446866) (lf 98967321215016) (lf 13020446866) (lf 13020446866)) (lf 7449468967) (lf 46734412128323) (lf 1144045712428351662)) (node (node (lf 10330573028833030774804) (lf 126457259802696) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 846777897163571348) (lf 7449731147) (lf 1157564758855778496)) (node (lf 123708011454623) (lf 94902964506261946789871642) (lf 16980385997) (lf 3211569)) (node (lf 57727649128485) (lf 69823350956063) (lf 136355080093864) (lf 3309923))) (node (node (node (lf 1679533) (lf 105565196386356) (lf 1679533) (lf 1679533)) (lf 35737416622121) (lf 1892559) (lf 2039929)) (node (node (lf 120409073885339) (lf 136354072559706) (lf 120409073885339) (lf 120409073885339)) (lf 1515577) (lf 12396644407632502292552) (lf 3383707)) (node (lf 12013838499) (lf 1548349) (lf 69825364451359) (lf 3522875)) (node (lf 8560118009301034123400) (lf 140200686117039) (lf 131407411962059) (lf 3482023))) (node (node (node (lf 10403094675) (lf 123157516910646) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 58829979607107) (lf 25502392380)) (node (node (lf 12684861595) (lf 139653412798566) (lf 12684861595) (lf 12684861595)) (lf 66524279119897) (lf 14295802005) (lf 3178773)) (node (lf 94569275629730) (lf 68723570810909) (lf 7181459523) (lf 3227973)) (node (lf 129204361715875) (lf 35738356260897) (lf 139104127639757) (lf 3539321))) (node (node (node (lf 117110136283283) (lf 138550948364346) (lf 117110136283283) (lf 117110136283283)) (lf 12282388627) (lf 7315529805) (lf 140754603065534)) (node (lf 12819112095) (lf 101716973658265) (lf 1558297154224275482) (lf 3178789)) (node (lf 100617059377319) (lf 139101174472861) (lf 1071984270166999206) (lf 3277145)) (node (lf 11879686309) (lf 9445602264933595545760) (lf 69826438324327) (lf 3539327)))) (node (node (node (node (lf 145140366901257) (lf 109962437656616) (lf 145140366901257) (lf 145140366901257)) (lf 11879702695) (lf 117111747289283) (lf 7315726417)) (node (node (lf 10805780629) (lf 139651399532616) (lf 10805780629) (lf 10805780629)) (lf 1499191) (lf 16040730831) (lf 3195139)) (node (lf 1008894837821505688) (lf 11584834533905444192282) (lf 1135030266031145164) (lf 3424565)) (node (lf 89464347826477860678582308) (lf 69823216705583) (lf 61030076801099) (lf 3457383))) (node (node (node (lf 647215) (lf 123157382692916) (lf 647215) (lf 647215)) (lf 3288703017) (lf 12101532535098593320968) (lf 1693419987324829752)) (node (node (lf 120409073868947) (lf 128657893703776) (lf 120409073868947) (lf 120409073868947)) (lf 66524279136309) (lf 6107603027) (lf 3178765)) (node (lf 15235080355) (lf 68723839311931) (lf 53332690018337) (lf 3211583)) (node (lf 32438613270563) (lf 140200551866551) (lf 1071986469458690218) (lf 3391859))) (node (node (node (lf 1220629) (lf 136351656640566) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 129207314784459) (lf 17249050813)) (node (node (lf 1319069) (lf 138555109113976) (lf 1319069) (lf 1319069)) (lf 66524279021593) (lf 53332287332377) (lf 3375385)) (node (lf 56627600613411) (lf 106115557187757) (lf 15504007363) (lf 3162443)) (node (lf 1053937981860438178) (lf 11806208975238779568160) (lf 1135037413930401964) (lf 3391869))) (node (node (node (lf 810733705035423890) (lf 119859653066816) (lf 810733705035423890) (lf 810733705035423890)) (lf 1482805) (lf 13758980293) (lf 141304359002361)) (node (lf 1318945) (lf 136902151184553) (lf 15101288661) (lf 3211559)) (node (lf 127005338427555) (lf 9298023808194401632412) (lf 7047274537) (lf 3539291)) (node (lf 15906218149) (lf 1597507) (lf 110621361574202983892762670) (lf 102264782405656)))) (node (node (node (node (lf 13423018121) (lf 1376296) (lf 13423018121) (lf 13423018121)) (lf 12819226795) (lf 1646787) (lf 1657385142991847472)) (node (node (lf 828750302635262088) (lf 126458065109076) (lf 828750302635262088) (lf 828750302635262088)) (lf 1396149973103861810) (lf 1712209) (lf 3293443)) (node (lf 2885984291) (lf 105015911276699) (lf 1135026967093543068) (lf 3359031)) (node (lf 89464347826477860678565896) (lf 96111964126363120197550110) (lf 13355938164705535475754) (lf 3457387))) (node (node (node (lf 1695919) (lf 136351522422836) (lf 1695919) (lf 1695919)) (lf 97318524526761) (lf 15638012041) (lf 140754200363192)) (node (node (lf 2214830107) (lf 1884262) (lf 2214830107) (lf 2214830107)) (lf 31339772715033) (lf 6107586579) (lf 3293453)) (node (lf 1351717) (lf 68723570860077) (lf 1585320401457250336) (lf 3375425)) (node (lf 10994520702001000833058) (lf 140200551833759) (lf 1941613) (lf 3539315))) (node (node (node (lf 29139004497941) (lf 109963645616186) (lf 29139004497941) (lf 29139004497941)) (lf 3959840803) (lf 129207314768067) (lf 69826438225983)) (node (lf 1302559) (lf 136901614297269) (lf 66526963769417) (lf 3162395)) (node (lf 56628540137507) (lf 103916399665309) (lf 1053968771877191842) (lf 3178833)) (node (lf 7315267629) (lf 141300197744829) (lf 8523735147) (lf 3506557))) (node (node (node (lf 1302681) (lf 128655746220096) (lf 1302681) (lf 1302681)) (lf 11363446580124630417428) (lf 1679557) (lf 141304358969537)) (node (lf 35736342732825) (lf 9150449853405433594024) (lf 14698586317) (lf 3457321)) (node (lf 1035927981128999074) (lf 35738356244535) (lf 8121032745) (lf 3342687)) (node (lf 3288719403) (lf 6644392003) (lf 140203773485263) (lf 119856968712216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23764618573117d 0x237e15b82bd105d 0x237c42382c91055 0x238e2b9889e91c3) (w 0x211c472c2d31021 0x23a6164884691cf 0x1342475c5730c61 0x52414848ed80e6)) (q (w 0x23c62b9863291df 0x23ce20284030b69 0x192c47ac6a70fb5 0x23e6362803891ef) (w 0xe434b87d30d89 0x57c0b088fb800e 0x23fe1a3864c91fb 0xc9a480c3950cc5))) (q (q (w 0xc2481c26506aa 0x1c7a2e7c5d10b9e 0x241e3e189058fca 0x1f4435b4909853a) (w 0x242e00380290d26 0x24362ad855d001d 0x243e2ad845f0b75 0x159a488c693000d)) (q (w 0x1a6435c49138bba 0x1b1435cc0290d33 0x18042ff8040922b 0x7e423d8030922f) (w 0x3a48cc5b70b7a 0x2476138891b84e6 0x247e1b283630061 0xc21b2c3650b9d)))) (q (q (q (w 0x1abc3b149218a0a 0x1a943b284c69247 0x249e2aa862c924b 0xc9a494c15b0539) (w 0x374193492b874a 0x24be1dd8674925b 0x1c943cbc7af0f2d 0x24ce14e85671263)) (q (w 0x10249ac7d90f89 0x10249bc3bb0772 0x1f9437d4939816a 0x3a37dc1970f22) (w 0x10249dc45f03a6 0x74c2de493d844e 0x181424e8040927f 0x24f624e893c9283))) (q (q (w 0x250e3538723053d 0x251e12889458fd2 0x16ea4a4c3670061 0x37428e84790906) (w 0x25363f287909297 0x253e129833d04f5 0x1b94383c7a30e0d 0x254e1b5865a92a3)) (q (w 0x151249ac9350e29 0x1f243f449558d02 0x1aa43e5863892af 0xb8c32049598dfe) (w 0x1ca6357872892b7 0x1be24aec2e30c7d 0x1f243d546f98f82 0x25343e1495f8f8e))))) (q (q (q (q (w 0x1f8a4b1c56512c3 0x259e3e189658fca 0x179431c89698cc6 0x25b6178864292d7) (w 0x1c6a4b7c7d90ec9 0x9fc38dc76b0f16 0x25ce342864092e3 0x18d23b5c6ab0ed5)) (q (w 0xdb4018497592ce 0x1a943e2863492ef 0x1c724bdc76512f3 0x25e438a471d8d5a) (w 0x1abc3f1866292f3 0x66e4ac819a8d5f 0x1e4a4acc5250cc9 0xe9c48146a58d4a))) (q (q (w 0x25fe344863c92fb 0x1f143ebc7d90fad 0x18fa4c1c64f1303 0x13d24c2c58705ee) (w 0x1f943da498788ba 0x1bfa4c4c6290e26 0xcdc32746a98d52 0x1f2c3cb85668dff)) (q (w 0x26361b083269317 0x263e135835b064d 0x1b14370c7d30dc1 0x198a362c0390156) (w 0x25b24c8c6650922 0x1f243a149938b16 0x1f4436f49958f8e 0x265e35387c68dbf)))) (q (q (q (w 0x266638f87e50e7d 0x25a24abc9570cc5 0x1b724cdc8f10bca 0x1f6438a46dd8f16) (w 0x267617686408e2b 0x1d02245c48b0cc1 0xb7c320499f8e2a 0x248e49187e29343)) (q (w 0x102353c6a70f09 0x25943c049a38446 0x19b24d3c661134b 0xedc19349a98c06) (w 0x5cc2b749ab84d6 0x26be47a8766935b 0x1bf247ac8f50e2d 0x17cc33046fd8f92))) (q (q (w 0x1c0635687009363 0x10c24d9c2df0c85 0x1f643c149b58802 0x18ac2db47658eca) (w 0x26e619e8312936f 0x1a8e01c86a30d99 0xd5414646cd8efe 0x90c1f5477f84ca)) (q (w 0x122e244848a9377 0x1ce2399c7d30e65 0xe41cf86c90f46 0x26f611d819e8e73) (w 0x1992491c9230cc1 0x25943ea49bf8716 0x19024e1c64b1383 0xe2c33149c585e6)))))) (q (q (q (q (q (w 0x27264b787c4938f 0x18c23aac7af0ea9 0xa3a4e5c7e9132e 0xeb433849cd86d6) (w 0x24862838920939f 0x274616580130129 0x274e32d836d1241 0x27564468581103d)) (q (w 0x175a4ebc0870081 0x175e24180310a22 0x19b433883b11279 0x276e213889293b3) (w 0x25da4eec2e10559 0x5cc0d7436f86de 0x277e02a808892ef 0x278609582a90521))) (q (q (w 0x278e20184770839 0x199a3abc7d10ead 0x112c4854667870a 0x18c13e49e5889e) (w 0x27a61a3864e93cf 0x1f7c4f5c76b098d 0x27ae4f587cc93db 0x131a34ac6951221)) (q (w 0x23dc3e3491180c6 0x27be167863491ef 0x9ea35bc6b70051 0x27c616482530662) (w 0xf624f9c05f04f9 0x271a4fac0fd0712 0x94414f49f78bde 0x7840ee83da93f3)))) (q (q (q (w 0x245648a803893f7 0x1bdc34bc7d30d2d 0x255c39149fd800e 0x27fe1c58957853a) (w 0x1b5a500c32f0519 0xa7a36bc71f0fca 0x12ec485471f920e 0xdfc14f49078972)) (q (w 0x28162f785669407 0x1862503c4ad0c41 0x98c1464a09895a 0x96414f4a0b85be) (w 0x283e2f78564941b 0x18b2356c6ad0e8d 0x118c27a47478abe 0x284e178863e9423))) (q (q (w 0x199250ac5db0cd9 0x177c3304a1786fa 0x286e11d861a9433 0x67250ec1050a79) (w 0x1a9c3e34a1f8476 0x41431a853d0d4f 0x2c2af47c785aa 0x1aac3d84a218012)) (q (w 0x27ac31b46ab940e 0x131a3d8c4dd00c6 0x288e031897b92f6 0x1fa4512c7c90f29) (w 0x1c8e3e48722944f 0x28ae14e8a298fd2 0x18a42b386a50f6d 0x12b429d46a582b6))))) (q (q (q (q (w 0x56c2b34a2d89a6 0x28c6031827e945f 0x23aa50ec4d71439 0x1a9c3184a3389aa) (w 0x28d626a86308d4f 0xc0a2d8c5b10659 0x1f1a17fc2ff00e6 0x1bc14947c789c6)) (q (w 0x1aae3558788946f 0x13ba51cc26b0649 0x94413d4a3b8142 0x12b426f853a947b) (w 0x1a9e26f857d0d4e 0x28fe2ee85490ac9 0x1e0a520c4270b1d 0x14f43278a438fae))) (q (q (w 0x291e47b8632948b 0x192c524c9c10cc1 0x29364e0864e9497 0xc9a527c073013d) (w 0x1f943d34a5184ca 0x1f523f1c7e314a7 0x17943304a55929a 0x296619e864e94af)) (q (w 0x117c487832309e9 0x29764c0865294b7 0x297e00580b71421 0x1e22530c5c10c95) (w 0x19ec4e747898f16 0x298e4a286648f17 0x15f453089810c61 0x258e4b1863094cb)))) (q (q (q (w 0x198a363c6c70071 0x9a43164a67870a 0x18c44e484c494d3 0x1eb63d787ac9393) (w 0x1d12535c9670c65 0x9d431647458f5a 0x29ae535866494db 0x18c4537c9670cc1)) (q (w 0x29ce48e862c94e3 0x284253ac2f507d5 0x1c9a53bc00b00a6 0x250c3ed47278e92) (w 0x1d4e3e4875294f3 0x9444f482b114f1 0x29f62d984f494f7 0x1b6a53fc67f0c81))) (q (q (w 0x9ac31646db8f92 0x1d9e3e487669503 0x19b2541c23b0c41 0x94c13d4a858cee) (w 0x19b41d38690950f 0x100c2314a898cea 0x1b0e3e886c29517 0x2a3602083bf0ce1)) (q (w 0x102547c9370ce1 0x9444224a91875e 0xef40204a9384a6 0x2a5e1d88040952b) (w 0x15244994a998ce2 0x2a6e07a80409267 0x12dc3dbc7b70c51 0xdfc14e4a9d8fb2))))))) (q (q (q (q (q (q (w 0x2a8615c8259153f 0x2a8e435833710fd 0xa4414680d900f1 0x15d42e08618954b) (w 0xdd2553c4ad0bba 0xab2554c02d005e 0xc2555c3e707be 0xc2556c50f0a22)) (q (w 0x75a557c5150a26 0x31c29e4ab18442 0x2ace3ed87850c9e 0xf0e1e2803b0785) (w 0xf16016802b0ba5 0x198c2e9c385108d 0x1e542b34ab59202 0x5cc15647958f92))) (q (q (w 0xe4361870c956f 0xc9406789188e1b 0x1f5c3d44ab9865a 0x186c55ec64d1577) (w 0x1e465298790957f 0x294e07580cb022d 0xc92560c5c11141 0x14945384ac383a6)) (q (w 0x2b162f7866094e3 0x159a563c58b0c89 0xc920afc15f0a9a 0x196a564c1350266) (w 0x1f4c3a64acb86b6 0x2b360e883248e9b 0x2b3e10182010539 0xc923a7c7c10e9d)))) (q (q (q (w 0x1a6438749b7936e 0x1a34cc23d0052 0x2af430c46978d2e 0x2b4606b8030957b) (w 0x3a569c5c10c99 0x1df435f40b18162 0x2c419346bf8052 0xd3c13e4ad5923a)) (q (w 0x14ac332405f80be 0xa7256cc39d15af 0x193a56dc211041e 0x3dc2a14add869e) (w 0x2b860f681d695bf 0xc92361c6c30071 0x1640474ae38396 0x32e06583ee95cb))) (q (q (w 0x1c5a3cdc7d90f35 0x265c31a47178f92 0x18d2574c7db15cf 0x1ebc3cf4aeb94ba) (w 0x15542fd85b48f3f 0xbc1bd4aed88ba 0x2bc606e852115df 0x2bce08282c707ad)) (q (w 0x92257ac26b156d 0x1f443774af783ce 0x153400381450d26 0x11dc54546938a96) (w 0x2b2e3428aca9517 0x2b1a4c6c2651319 0x9b44f04af985f6 0x1ec616787b093c3))))) (q (q (q (q (w 0x24fa4a3c2b5128d 0x1a6c003493f8aba 0x1a7634e80068d37 0x1a34fc69f000d) (w 0x1af401440078d42 0x1aee35d80288d43 0xe2014c6c10051 0x1b2c01c46bd8d92)) (q (w 0x4a637681288073 0x11ca109c70b0425 0x1e3c2a944738eba 0x1b063dd86288aa7) (w 0x18a2364c7b50c51 0x1ef431446cb8f72 0x18a63df86288ddb 0x84a094c7af0251))) (q (q (w 0x1ebc23942138f5e 0x1c2e3a4872e88e7 0x1b22397c7e50ee1 0x1f6439546c98fca) (w 0x1d263ec87728e57 0x1b2a3aec7d90f6d 0x1f4437a46cb8f92 0x1c0e3e887028deb)) (q (w 0x1c12368c7d30da1 0x1f4c3ac47058fa6 0x1ad63e086b48eb3 0x1bc2369c7c10da5) (w 0x1f0434d46f18f82 0x1a763d1869c8d37 0x1af2350c7a30d41 0x1df434f46bd8f46)))) (q (q (q (w 0xe63be80388d3f 0xa2003c73d000d 0x85457b40298e7a 0x1dc61d0898e8e7b) (w 0xf523b9c57312d5 0xae40ad829d1332 0x3a3bec25906fe 0xb441ed478f84de)) (q (w 0x7b42de47a3820a 0xae41ea47af8b6a 0x161432147b586fe 0xa3c0fa814e8f6f) (w 0xb9c40147b98522 0x15fc31947bb90a2 0x16d43d785d88f7b 0x1f0652c88388f7f))) (q (q (w 0x105e20184170f7d 0x14743e4c0db09a1 0x22cc27188028fa3 0x1f662e088c08fa7) (w 0x1f9616882b90fe9 0x1f9440882bb0fe1 0xa54133814e8fcb 0x4c4146496b851e)) (q (w 0x230a4c7c2670c5a 0x13844494af78afe 0x1fea57dc8b91012 0x200257ec88b09c6) (w 0x2bf657e84df09ca 0x156c3164afb95f6 0x1574133862c95ff 0x2c0e1ca86649603)))))) (q (q (q (q (q (w 0x2c1642e89bf1089 0x1564583c557001d 0x2c2e2ee859c9613 0x2c365818a1910a9) (w 0x174e3328b030ba5 0x2c3e1c28395108d 0x28122e9c5d31609 0x2a9c3fd4a058a92)) (q (w 0x1ebc0ea4b05900a 0x2c0c46c4b118b7a 0x4f2589c85710da 0x205a58ac221044a) (w 0x1fc258bc81d09be 0x1fd258cc2c30582 0x2c6658c881105ae 0x2c6e03a8369051d))) (q (q (w 0x2c7625584a51229 0x14ec0808b1f81f6 0x2c8645c88090a7a 0xf5255cc1d31571) (w 0x16e2591c37f066e 0x96414e4b25838a 0x2ca65818850964f 0x2cae40782b71021)) (q (w 0x2cac16082cd1055 0x2cb61c2887a9657 0x1d642284b2f8cca 0x2cce37088f89663) (w 0x13bc26387670ee9 0x1bac08380bf018a 0x14ec29e848b0d7a 0x1b9c0834775896e)))) (q (q (q (w 0x41c35086ea966b 0x2c0c3ae87e6966f 0x2cee34d86e29673 0x1d4259ec2f90c81) (w 0x1df259fc413000e 0xdbc32d4b418476 0x2d0e28a85130b9e 0x242a5a2c5850c79)) (q (w 0xb9c3204b47814e 0xb8c17387f89693 0x1a7436a4b4b8c82 0xe641cb8914969b) (w 0x2d4650c88c0969f 0x19941c2887b1686 0x2d563dd864096a7 0x1b8a5abc395053d))) (q (q (w 0x2d6605580690da6 0xf5c05f804501c2 0x2d6e13e831315e6 0xf52323c2f90c8d) (w 0x2c9a5aec23b058a 0x1c8c5934b5f9452 0xacc0ad8b5e96c3 0x1fba5afcb03072a)) (q (w 0x37428c4b638d5a 0x17944d38a2c96cb 0x2da6256889096cf 0x12fc25e80a511f5) (w 0x2db60ad8a0496d7 0xcc45b7c23b0f45 0x67408e816696e3 0x50c13d4b73833e))))) (q (q (q (q (w 0x8ec1ea4b758672 0x2de65ae882496ef 0xf525bdc2cd0c69 0x129c29d418f831e) (w 0x2df65378632894f 0x5660ac815711f5 0x1a6c0de81410251 0x5642b385f10d8e)) (q (w 0x15243ae84bf097a 0x1d72094c79704a6 0x17c62a78159897a 0x28625bfc1050125) (w 0xb3431987c312ca 0x2e0e2c1888c9703 0x109c45f4b859702 0x2e145c0857b170f))) (q (q (w 0x2e1629288aa9703 0x2d5c4284b819702 0x187c11d887b05c6 0xabc12984ad0bbe) (w 0x2dc443d4b898c82 0x2d7c42887bb05c6 0x2e244468585117e 0x1fbc39187ad0d5a)) (q (w 0x18f432087e90fd6 0x2d7e5c088c316a6 0x2d7c2b8863d1185 0x231c4628b851702) (w 0x61c5934b5f903e 0x2bcc1ea8a870f76 0x1c8c35683850662 0x1fbc157887b0e2e)))) (q (q (q (w 0x2d4c3208b430fd2 0x22ac46188c10a4a 0x14542e74b53918a 0x63c3194b718cb6) (w 0x1c5c4cb86ad04f6 0xcc433287e90fde 0x14945a1887b070a 0xb3446288ab1182)) (q (w 0x94c5af881f16a6 0xb4c535418f918e 0x12fc34d4a6b870a 0x22cc0c7883896a7) (w 0x2d7e26b8910831f 0x2e0625684e10a75 0x2a1c0c3829d16a9 0xcc41628af307aa))) (q (q (w 0x1c8c38b8253070a 0x2d563f786ad0fd2 0x2e2643d82f91005 0x190444e84b716be) (w 0x2d565aa87e90ece 0x1a525c4cb890c81 0x22aa5c5c4b90976 0x2d7a5aac8c316aa)) (q (w 0xb2c4b8c06312e2 0x13bc184827c971b 0x1d8c3b6872f0e3a 0x94c165806316be) (w 0x22745c48309896e 0x22ac4618665070a 0x2e461fe8412971f 0x2e3a5c9c5e51201)))))))) (q (q (q (q (q (q (q (w 0x1dd25aacb55170a 0xe141cb83990612 0x25943c488ab0cca 0x135431a87c30f9a) (w 0x2e3e40f82cd113a 0xb345bac25316e9 0x2d545c28b8e972b 0x187a0c7c18f103e)) (q (w 0x63c4634b558456 0x2e3e2f288b4831f 0x22ca5cbc5df1201 0x196a0c7c839031e) (w 0x1145ac4b998b9e 0x2e6e36986c696b3 0x2272362c20b0d89 0xcc45ad4b9d8a02))) (q (q (w 0x1fa438b8253070a 0x1fbc35687e70e56 0x63c5ce88c496b7 0x2e7e16688c2973b) (w 0x10e25d0c1070a7d 0x11405544398026 0x1b8438281c1062a 0x2e96009819c9747)) (q (w 0x2e9e13e80c10625 0x11405581ff1665 0xc4c188827d07aa 0x1c5c12983850662) (w 0x1ab43f3872b0fd2 0x19413e4b338fde 0x2eae129833b1753 0x2eb619880fd07ad)))) (q (q (q (w 0x2ebe2ae81c90b6d 0x101c231800f0b9e 0x1ec05c84f50932 0x267c13e4bb180fe) (w 0x1b2a4cfc06315e6 0x1a6c5d9c4b90a9e 0x1b8c37287070382 0x5045dac05d0156)) (q (w 0xc4c188822f046a 0xcc41ea8a8704fa 0x1c5c5d58253070a 0x18641188b1c846b) (w 0x2ee62df8bb78c36 0x21425ddc7eb0f5a 0x15c40c4895d164e 0x2eac3918bbb0313))) (q (q (w 0x200a5dec7e90e2e 0x18c5dd85710c8e 0x196c43d8bbd04fe 0x8d438b8bab04a6) (w 0x1f9c39587ef0d5a 0x13a440f86610fd2 0x2e260318b88977b 0x2ef41978bbf84fa)) (q (w 0x1ab411a871704a6 0x1fa43f3872b0fde 0x2ef6274881f0cc2 0x1fbc356823510f5) (w 0x8d63f487e70e56 0x2eea5e0c4e90cc2 0x274c428895d0ae2 0x2ef41ca8bc10cc2))))) (q (q (q (q (w 0x19843f487171756 0x2eb443d495d903e 0x22fa5ddc7ef0d5a 0x22340c38a05168a) (w 0x173c4608a2d0c36 0x1c8c28381890b7e 0x1e243f587ad144a 0x61e33087e90fda)) (q (w 0x274a0c4cb4b10a1 0xe643308bbb030e 0x2ef659e8802830f 0x2eb40c38b8904fd) (w 0x1ab45ba895d0732 0x19843f487ef0e2e 0x21ea0c3c81f04a6 0x1c5c5d584e91666))) (q (q (w 0x15c431e495d8fd2 0x25744e98b339772 0x1fac38b87ad1756 0x61c294852b0fd2) (w 0x198a4aec81f0286 0x7cc4904b89965a 0xb8c4e9865907da 0x24041be8b8910a2)) (q (w 0x25764ae8b898cc6 0x2a1c1978b330cb5 0x1c5c3d68bab16ea 0x25745c487e90fd6) (w 0x61e40f81870a56 0x230211ac4e90469 0x141c2e7895d8bbe 0x2eea5c4c9d31667)))) (q (q (q (w 0x8d65c482350732 0x7025d8cbb11005 0x2ec24a8c0ab12a2 0x94c183827d00c6) (w 0x196c283832f0bb6 0x1d045798bb09773 0x176c1838bb90e2a 0x196c283832f0cbe)) (q (w 0x2ee62f2887c9763 0x141c1ba8bb110f5 0x2ccc183865b1552 0x8d65c48235165e) (w 0x207a1bac33110f5 0x2ef20c3c187046a 0x21ec40f82358596 0x61e40f8187058a))) (q (q (w 0x9f4117811f1769 0xf541898311150e 0x1cac1c28331175a 0x94c3f786ad0fce) (w 0x1fa438b8b751756 0x2cce26a8634845f 0x1fa44cb822f1102 0x2e26245853a845f)) (q (w 0x2cba5d8c6e70d86 0x230a597c4e9045e 0x2eee4cb8bb58c6a 0x2f0618986c50621) (w 0x9f402e8bbb0e5a 0xe1412984e91756 0x1f3c5da472d8662 0x2f02396c72d0e3a)))))) (q (q (q (q (q (w 0x18d43e28bbb8e56 0x20442b4bc19012 0x13545e2c8091787 0xe14198899f0e5a) (w 0x2eec390472d84a6 0x2eac13e805d053e 0x241414f4bbb84a6 0x2eee1298bbb0e26)) (q (w 0x8bc331872d0662 0x2cbc2958529070a 0x8be2748187103e 0x1cb625c840f0989) (w 0x2cbe25d805d12f5 0x21ea5e3c0810ff1 0x2cbc34d422f845e 0x1b0c36386b70e5a))) (q (q (w 0x14ac29483971793 0x25944b786610cc6 0x1f1438a8bab0f86 0xc5a5e5c4d50c6a) (w 0x1b9436380ab0416 0x1d725e6c69d0d36 0x12e42628bcf87fa 0x5041298b2f179a)) (q (w 0x1c545d5872b12de 0x14a429586630f8a 0x18d43e189650cca 0x25bc5e44bcd89aa) (w 0x2f2626a86350f8a 0x197c1cc83971712 0x1e245d58bcb179a 0x1f0c3e6871512ca)))) (q (q (q (w 0x230c26a86350f8a 0x2f4627481410286 0x9bc5e9c41f001d 0x1ad400b4bd584da) (w 0x65c05585830dc6 0x82c1078195062e 0x12ac2a14195840a 0x1b9c35b8317820e)) (q (w 0x14a40ca8bd78d86 0x1cac33186650a56 0x1f0c4b287cb0d52 0x2dd45d587cd0f12) (w 0x1c5413f806300ba 0x94c26a86350f8a 0x2ec4083853c832b 0x22325ecc4d51763))) (q (q (w 0x14a45eb4bdb884e 0x6541cc839717b2 0x2eac5ba827f00c6 0x1f3438a89650f12) (w 0x135431a87c50f86 0xf2c40f8bd11186 0x61c12984e9045e 0x2f462178040845f)) (q (w 0x207c1178187173d 0x8be136878e830f 0x1e3e442837f10b5 0x231a4cfc331133d) (w 0x173c4e94187830e 0x61c0c74bdd8a0e 0x197c5ec4187973a 0x2f345e58399072e))))) (q (q (q (q (w 0x1e243e189650282 0x1c545ba8bab0f9a 0x63e26a86350f8a 0x1025cecbcd13e1) (w 0x1c8414f4bcb8752 0x12e425d869697bf 0x23125f1cb5f17c3 0x177c45b4187830e)) (q (w 0x2f9e2f788b697cb 0x1a5a0c3c1871165 0x18402d86b70e5a 0x1cb45f0897a8e5b) (w 0x1cb626a86c311f2 0x20ea5f4c0610129 0x2c7429d4beb8bca 0x61e0c3883897db))) (q (q (w 0x20225c4c5291711 0x2ccc5e24bef8102 0x94c19e827d00c6 0x1f6c4cb8717072a) (w 0xb2c5e24bf194b2 0x2fc61ca8bf1059a 0x1f145f9c7d714b1 0x1374040880097eb)) (q (w 0x22e41668bf50c6a 0x2fc61ca8bf1109e 0x27bc5fbc0810fe1 0x135452c87db132e) (w 0x2fc440e88251022 0xcf45df4bf1872a 0x1f6c38b838504a6 0xe1443d823514b2)))) (q (q (q (w 0x8d60c38bf1103e 0x2efe25d805d098d 0xa04263814117c1 0x1b845df80ab00ca) (w 0x1d9c129833d11f2 0x2fc652c87db0e2e 0x2eac13e805d0155 0xacc5e14bf984a6)) (q (w 0x202447c86e117f2 0xcf45f884d509ae 0x29643ed871709d2 0x2f0e294852b103e) (w 0x2f825f8c0650501 0x19414084c7023e 0x1af447c86e50156 0x1c5c3b384e9177e))) (q (q (w 0xc4410583130fb6 0x198c19e82530e52 0x259433285290a56 0x7025fdca590faa) (w 0x1b9436587070b32 0x9f45fc81410986 0x1c5c1298a8716ea 0x2044234bf98416)) (q (w 0xacc162818897fb 0x1f6c274833d17f2 0x109c2f2882097f3 0x134c26b8bf9102e) (w 0x82c2958bc317f6 0xc4c18886630cca 0x29643ea872912ca 0x1f9a5e1c253067a))))))) (q (q (q (q (q (q (w 0x2fee4c88bf997e6 0x50c055805d0501 0x49c2cc81c10046 0x1b2c39483130622) (w 0x94c3ed87d50e2e 0x8d45e188b297ff 0x150211ac8c7030e 0x2e525e1c48b020e)) (q (w 0x2f0c47c497992f2 0x2f0e3f487850dd2 0xe54600c08110a1 0x23e42948bc29807) (w 0x1f1438a8b750d72 0x5044854bc38c6a 0x301e5438b75180b 0xe141cb83991785))) (q (q (w 0x300e60188029787 0x11436585990629 0x1b545d180690092 0x1ff22ccc6bd11f2) (w 0x302e4258c098102 0x20457e84271009 0x18cc2bd84e310a2 0x265c1ca8bb51186)) (q (w 0x296257eca590fb6 0x2cf45874bb58fb6 0x30361c28b4b1006 0x11242e3854f0b39) (w 0x23e434d86b91746 0xcf4294865f0d8e 0x11261cb839904a6 0x153e1cb839917d9)))) (q (q (q (w 0x1e7c39487890892 0x29643ee87d50fbe 0x17c543814116ea 0x94c38b827d00b2) (w 0x13a45da8c0d067a 0x171e58e853e8b3b 0x1e7c39487890892 0x29643ee87d50fbe)) (q (w 0x303402f808d00b2 0x2a1c5ba827d0282 0x94c19e8bb50e2e 0x16741cb839909d2) (w 0x50c140459d95fa 0x61c5cf859c981b 0x1b540008068981f 0x2d2a2ccc6bd0b32))) (q (q (w 0x2cf43fa4b4b870a 0xe541658b4b161e 0x16760c3859d181e 0x19845a5c5eb11f1) (w 0x138c5fa8634981f 0x30461ca881117ee 0x1b122cec59d103d 0xc4c188866300b2)) (q (w 0x1c5c394896504fa 0xcf452c87db0faa 0x304e294852b04a6 0x305656e88f500bd) (w 0x94c60bca7914b1 0x1c5c3948ba69833 0x2e9e56e87db0faa 0x1b8c3698c1300d1))))) (q (q (q (q (w 0x1994022852b0156 0x1ca44b2827d0626 0x29643ed87d50e2e 0x13a4129833d1837) (w 0x307e27189ee983b 0x2e9e129833d174d 0x13a4129833d1836 0xb3432088c29837)) (q (w 0x1b1260dcc1b055e 0xc4c1888663008a 0x1c5c394896504fa 0x14a452c87db0faa) (w 0x2e9c129833d0a56 0x30865fc86648d8b 0xb3c5fb46c58d8a 0x2092612cb2b1847))) (q (q (w 0xabc6128c278c82 0x61c2ce8c1b0d8a 0x231c459823509d2 0x123c1ff88fa846b) (w 0x1b1636186e68b3b 0x149461048fb820e 0x309660088029837 0x27a614c63509c6)) (q (w 0x12f42764c2b81ae 0x23e435c869708ce 0x119e2928b890a76 0x1f6c4cb8c291185) (w 0x21da616c39514b2 0xe141ca884d12b6 0x1b0c0628b34985f 0x171a59acb890a7a)))) (q (q (q (w 0x305402c8467011a 0x1cbc4b287890312 0x149452c87d50fbe 0x2dd413e8141185e) (w 0xe64129833d150e 0x30b41c28397072a 0x1c743f08a58811b 0x306c455408d811a)) (q (w 0x22cc11a8187011a 0x18d42718bf6811b 0x4842ce4467903a 0x12dc02e86cb09da) (w 0x119c4ad88248b3b 0x1f6c4088815132e 0x306c52c8395070a 0x61c046881d1036))) (q (q (w 0x6245cf808d846a 0x23416582c50566 0x20446118c268313 0x207440d8c1b072a) (w 0x61c04682af0312 0x111c276408d846a 0x23604688c6830f 0x62619b810507ad)) (q (w 0x15ec0ad89090c65 0xcfc2378914846b 0x193c325853b1712 0x111e33283970732) (w 0x18d2046c08d1071 0xe140c4446789c6 0x242612c8b568b8f 0x23e2611c48b086d)))))) (q (q (q (q (q (w 0x150a613c399072e 0x30be0838c2d963a 0xe5c294852b17ad 0x13545f74c31870a) (w 0x25e2618cc311867 0x30cc5f78979859a 0x2eaa618c7851862 0x30d61668635126a)) (q (w 0x2dec5f74c3797de 0x30dc6184c39932e 0x652618cc331872 0x2f020c7c2cd031e) (w 0xb34597818f0662 0x13a412980811012 0x198c61b85290a56 0x65644e8c331862))) (q (q (w 0x2dec3e6878917b1 0xe141cb8399186a 0x6cc2db4bc18cca 0x30cc5e08bee97b3) (w 0x6565fb81951812 0x1c5413f81410e59 0x27bc4bc87c512de 0x18c26b82cb04a6)) (q (w 0x14a41cb88c30e5b 0x2f3413f4bef8a56 0x94c4f787c50e2a 0x2f3603184d70596) (w 0x267a5fbc4e91186 0x2fbc5fb499f84a6 0x94c19d89f297df 0x207c5f7889c93e7)))) (q (q (q (w 0x1f343c48b8897df 0x302626b89ef0e5a 0x2f8c618c14104fd 0x2c843c287670e2e) (w 0xb2c26b80630116 0xc5401180aa9643 0x12ec5f08729036e 0x50c5ba8b8d0e26)) (q (w 0x309c3708b210672 0x19841298c090bd6 0xb2c33283970732 0x1e244f98bec8e27) (w 0x25e43e287cd0e2a 0x2c8645184e313de 0xe5c1cc82cb0e26 0xce458e4b8d8cca))) (q (q (w 0x1e245d5827d0a76 0x18c3e287cd0e2a 0x206416784d513de 0xe641cb8b8d104a) (w 0x94c0ca8bef0cca 0x1b9c18b419589d2 0xe5c1c286c31786 0x1e244cb85290a56)) (q (w 0xc5e1668b7b0f9a 0x1f1438a8b9d031d 0x63e16684d516f6 0xc5e26a8c35062e) (w 0x250e2a189430f09 0x41c4a184d313b5 0x232c3618b1d0dce 0xcec19c85e50bda))))) (q (q (q (q (w 0xacc4808bbb0662 0x94c18b8857072a 0x2274294852b09d2 0x1cb41cb8bcc862f) (w 0x2fda396c5290a56 0x13a43968857072a 0x276e1ca871e9287 0x228c42584e313de)) (q (w 0x94c18b82cb1286 0x2cac4ed8634862f 0x209440c881109aa 0x2f0218bc253062e) (w 0x204442584d5171a 0x65418b8b031626 0x7020cac4e9060e 0x2c742a043178e0a))) (q (q (w 0x1e245eb4107820e 0x63c3e68397070a 0x1cb44bc8b7b186a 0x206c44c88af09aa) (w 0x63e292852b0a52 0x1142396c4d51781 0x131427683fd08d2 0x1e0c3b386cb0e92)) (q (w 0x1dd625b87750f0a 0x1cb6581872d1789 0x41c59a833b04f9 0x1af4375838504a6) (w 0xe5c1cc86610bd6 0x2c0c60541078cca 0xc24389472d8e5a 0x1cb41658b210cca)))) (q (q (q (w 0xc2633283970732 0x1d643ba82cf1445 0x135450c85eb184e 0x206c4128819096e) (w 0xe641cb83850612 0x6540c786650cc2 0x211a0c7c8b304a6 0x14044554195978e)) (q (w 0x63c389c5250613 0x13c03b418f918a 0x153c332472d819a 0x27cc3e6878912f2) (w 0x138c4f787c50e2a 0x5d4156454f859a 0x226604088048eeb 0x1794581842710a6))) (q (q (w 0x20442449438cc2 0x250c26f8afb12f3 0x1c543c48b95020e 0x15fc31987c50f9a) (w 0x63c2a78b03059a 0x153e58e8ba0820f 0x207a4a1cb031849 0x10b40074107820e)) (q (w 0x9be137826d13b7 0x2344511c5550c5a 0x19842f288cb1432 0x63c08383071626) (w 0x63e05184ee820f 0x18b2589c0130125 0x2dee1368b218aba 0x2e3625485c30c31))))))))) (q (q (q (q (q (q (q (q (w 0x2d6a083c1071165 0xa5c6124b5b858a 0x2e8616687bc973b 0x207c08387e9132e) (w 0x2bce1988af2820f 0x41c4614bbb870a 0x2f061d48bd0820f 0x29643ed89971851)) (q (w 0x2bf460e4bc39606 0x22ac57e8ba70982 0x2bf60838bc30a4a 0x22725e1cbf51665) (w 0x2bf60838bc315fa 0x20843ed856316c1 0x2042138a591022 0x307c3198b170fe2))) (q (q (w 0x30443318bf50c6a 0x41c5fc810715fa 0x158e166881e820f 0x41e46188b3020e) (w 0x106a57ec49908c5 0x303221dc4010876 0x21ea58bc2530672 0x125425a4b5b96b6)) (q (w 0x2d861c28664892b 0xe145aec33116b9 0x27cc5ba86b8978b 0x1bac2a74bcd8596) (w 0x2e8c47c454f8d7a 0x39c29285ed0bbe 0x198c4c880c10282 0x2a1c5ba83130cca)))) (q (q (q (w 0x1c5c395896504fa 0xf543a187410e7e 0xe1419882c50476 0x2314129868510f6) (w 0x23640f8107011a 0x22fa4cfc2c7133d 0x2f8e3db8bd78bca 0x139a5f6c4e11119)) (q (w 0x139e29f853d095a 0xa0418a81410381 0x8c12980c5017e 0x1f9c3eb87c0817f) (w 0x2ca61718b2917df 0x2c7452c8a430a75 0x30545da871716ea 0xe5c1cc82530596))) (q (q (w 0x19943308be317da 0x23ea594cb2917f2 0x1dbc38284e7017e 0x1e2405fc6bd184e) (w 0x1f543ef87170e52 0xcf43178a590fb6 0x23459483cb0982 0xe5c1cc8a19020e)) (q (w 0x2fbc33085eb0cca 0x149422444e7811a 0x253c5ba80590282 0x1c5c3cf872904fa) (w 0x29643ed87dd0faa 0xb2c1298c15067a 0x17b42ef81c08edf 0x1b9438389650cc6))))) (q (q (q (q (w 0xc4402c81410156 0x9f44a78b750626 0x1f6c3ea87170e52 0xb2c60a876f14b2) (w 0x14ac292833d04a6 0x2ca62b886428e0f 0x2ed611b85cb0c35 0x40228b170381)) (q (w 0x7040a082808003 0x405580230182 0xe435e87090dca 0xc4433185ed0bbe) (w 0x1c5c39489650626 0x94c52c87db0faa 0x14a42958525067a 0x23427387071806))) (q (q (w 0x306c5ad86648003 0x304a273c4c1165a 0x94c1658c150a4a 0xb1415981948e0f) (w 0x9f45ac8312832b 0x1f6c3ea87170e52 0x1c1c0ca8ba714b2 0x139c292852b165a)) (q (w 0xcf412984c10002 0x18c44e4001811a 0x29643ed871704fa 0x65619e82530596) (w 0x2272273c5eb0b31 0xe64273459980ca 0x2ecc34b44e7872e 0x1742f58c271746)))) (q (q (q (w 0xcf41cb839909ce 0x9f42cc866104a6 0x139e19e82530e2e 0x504273859d1139) (w 0xe644a7827d16ea 0x1c5c3978729072e 0x1984129833d0fb6 0x139e52c87d512ca)) (q (w 0xe642a7c5eb0a9d 0x16663308385072e 0x308c2638be1184d 0x2e44265459d89a6) (w 0x1d9c3a68be10d96 0x1d342f58c268e9b 0x64c0c881410b3a 0x166401280650502))) (q (q (w 0x1c5c3a98767113a 0x1984129833d0fb6 0x1f7c3c487d512ca 0xe54605402594b2) (w 0x6dc0b381988323 0xc542f282370c2a 0x1be429f80ab002e 0x1b1c47d86e10d6a)) (q (w 0x17426985eb184e 0x50c58b8b350322 0xcf412980250046 0xe141cb83950732) (w 0x1ca43ed87170dfa 0x1e243ea89650cc2 0x2fa011ca590fbe 0xe5c1cc8a190bd6)))))) (q (q (q (q (q (w 0x963308717070a 0x165c0138b31184d 0x13b42a785eb07fe 0x9425b818f0d96) (w 0xe141cb83990c5e 0x1f7c3c4872f0e52 0x259433082530fb6 0x296427380230faa)) (q (w 0x9f2011c33d032a 0x174224402591ea 0x9f45ba8bab0282 0x94c19e8525129e) (w 0x131c29a861e804f 0x64c0c6814117c2 0x130c36540bf8502 0xe142248c2f024e))) (q (q (w 0x1f7c3c487dd0f3e 0xe5c35e86eb0fb6 0x149402e80ab062a 0x1942948c270dc2) (w 0x1f54394833d0732 0x13120b3c25314b2 0x1a6c29a86cb07fa 0x8dc0db861d17c2)) (q (w 0x2ac18a81670b96 0x9c05f805d00ca 0xe6461386c70dc2 0x1d9c32f8529072e) (w 0x1ca43ee879f0f5a 0x29643ed87170faa 0x302c2928253067a 0x8e1ca80230ede)))) (q (q (q (w 0x1992013c2cb13cd 0x306205fcbf90e0e 0x2fe05f8c0b0566 0x2f84055814117e1) (w 0x1c243728bff0976 0x1c5c01c86bd11f2 0xc4410583130fb6 0x198c12987d50e52)) (q (w 0x2fc52c87d512ca 0xcf4610852b0a52 0x41c00080231836 0x12b440b4001811a) (w 0x6000881e8047 0xc5a046c7d70e41 0x82c05fc8f90bbe 0x2644331814101ce))) (q (q (w 0x600088b2820f 0x4220b3c5c90c31 0x2f3447c41098d8a 0x600088c6831b) (w 0x18620c8c4b70989 0x150a0c9c4ab08e2 0x1e320cac53b01ca 0x1ad435d41998d5a)) (q (w 0x82e3c4853e836f 0x106a000c0011071 0x159a140c40308ee 0x2f2a0abc54d02ae) (w 0x4141ec43178756 0x21400743ff85a2 0x11de2e5864c8893 0x9b43ba44bb867e))))) (q (q (q (q (w 0xd061a0864e89cf 0x1adc29fc5c90c95 0x165e25d854f8682 0x23122ccc2d10b8d) (w 0xe1443d859d8d0e 0x18765d088d68c2b 0x1b16440833116f1 0x1ab430e86871742)) (q (w 0x19943f487ef132e 0xcc45bb46158c2a 0x1ab4384c87b0e0f 0xc423a6c2cb0f9e) (w 0x2dd45438313020e 0x1cfc38b872b12ca 0xcc4083c7430e82 0x18cc440876f8d8a))) (q (q (w 0xb2c5968af70e9a 0x2f1c587474d84a6 0x1ef44614775870a 0x1ab43de86c491eb) (w 0x198c3f487ef132e 0x1c1c213887c91f7 0x179447a87cf0d5a 0x1d363a6877511f6)) (q (w 0x23d616682c51101 0x430a859d0e9a 0x27cc0858b128b3b 0x185638a82cd09ca) (w 0x1bac30a80811015 0xe5c42c85eb0d7a 0x199458186610732 0x225446b83cb0a66)))) (q (q (q (w 0x1b743e189650f8a 0x10e247dc61d0f9a 0x2d3c254861908e2 0x3940c64a878cbe) (w 0x4c21b80930952 0x2a1c33185ed0127 0x4c27289f31846 0x6361668b750afe)) (q (w 0x202c0408b5710b1 0x259436e88fb031a 0x1c543d68755120a 0x1f143e587c30f9a) (w 0x235c30e8895059a 0x18761298687031b 0x17ac35e86eb0c29 0x19943308399072e))) (q (q (w 0x1f3443989650dba 0x1ef453587c50f86 0x2d8c33248d78afe 0x174a47dc3850e0e) (w 0x1f0c3fc89650102 0x23ec44087bd11ae 0x235e47a8533060e 0x4c2728c23150d)) (q (w 0x29ae2bf838510e6 0x17b443984e50125 0x29ac4c886630e0e 0x1b743568b7513e6) (w 0x1c543d6875512ca 0x1f2c3e187cd0f9e 0x24e2bf87bd0f8a 0x83c05fc0e7017d))))))) (q (q (q (q (q (q (w 0xc444c886630282 0x67c0ce8b750626 0x1bf438b872b12ca 0x1b143a187410e7e) (w 0xcc411d85810026 0x24c4408893070a 0x1312049c8f504a6 0x12dc35c819f8822)) (q (w 0x1af447c877b0a62 0x1ab43ba87088d8b 0x1dba384c7bd0f9e 0x24c3848881070a) (w 0x187447a809391ae 0x167612980010b3a 0x23a30ecb431181 0x18c26e86e70216))) (q (q (w 0x17ac30e889d0d86 0x198450c8399072e 0x259436e89f30cca 0x1f143e187cd0e2a) (w 0xb2c1e585330f7a 0x250a384c0011186 0xb343de87c312ca 0x12bc01487608edf)) (q (w 0x1c243b788c28ec3 0x1d72384c59d118a 0x1ac400b476f8a92 0x14b429781288eeb) (w 0x109c184861d117e 0x1f2c3e2857f113a 0x2e2094c2cd0f7a 0xdb4556477b80a6)))) (q (q (q (w 0x309246bcb9906db 0x23042ef89010f62 0x13ec45584b711ae 0x1f0c4b2857f0a22) (w 0x416687bd0252 0x167438488c3118a 0x23d447d887a8253 0x4a609488f50e9a)) (q (w 0x1b0c40386e70c29 0x14cc4488b0d0102 0x1f143e686dd0796 0x19941cb83991432) (w 0x1f0c4b286610bd6 0x10d230ac2cd0f7a 0x13645a784a90822 0x15fc44e8bab111a))) (q (q (w 0x18545a18b95059a 0x259433286610bd6 0x1f2c3e187150eaa 0x230c16687bd0f8a) (w 0x17b433144a98002 0x1b12373c3970c2b 0x22aa384c4d91756 0x1c2444e474d89f6)) (q (w 0x14cc248874d0a5e 0x25943738b9512de 0x1f1438a861d0f86 0x3092384c2cd0f7a) (w 0x2eac3628c230026 0x2e54166853309b2 0x24041cc86c5913a 0x187444687090cc6))))) (q (q (q (q (w 0x1d543e2871512de 0x1f2c3e189650dce 0x1876166857f0f7a 0xe6428586c51119) (w 0x18742ef86631202 0x1c543aa89650dce 0x1f143e587c312de 0x230c166857f0f7a)) (q (w 0x40c680010952 0x636094859d04a6 0x24a083c1070e0d 0x4a40c688f504a6) (w 0x144446b40938002 0x6363af84ae8253 0x4a2049c093103d 0xb2c5ab44a98d12))) (q (q (w 0x94c4ad8bbd10a2 0x2d443f487230d12 0x24c00088c50952 0x167616288fa8953) (w 0x2302254c4a910f6 0x187648085df0252 0x2142362c6cd0a61 0x2514344895b0c3a)) (q (w 0x1a244ad8851072a 0x256c42882b304a6 0x100420d461d8d12 0x1c26284843a8d9b) (w 0x214230ec61d1189 0x1c8c5a487b1853e 0x1c1c01387431006 0x227443d83850662)))) (q (q (q (w 0x9e34182530a16 0x1c1a46bc2af0c81 0x1c543a0887b070a 0x9e34188d7004e) (w 0xe1419882c5020d 0x12a430e80271106 0x9e04982530002 0xf52049c2c713cd)) (q (w 0x9c40f41078466 0x29c0518068804f 0x187638587e08953 0x1c1e3ea872f09d9) (w 0x2e7c4618bf50f79 0x108c020470b804e 0x23ee344895a91eb 0x2e8c34b8b6b030d))) (q (q (w 0xc5406080450d72 0x17ac47c87050382 0x2dd43308a190282 0x1cbc4b2894f04fa) (w 0x1f6c3ea87170e52 0xe6419e825314b2 0x1a2443d4187872e 0x30840c3859d11ae)) (q (w 0x16763448b3c830f 0x256c42848d79006 0x250e1ca8b2d0d12 0x1b9c3318141017d) (w 0x253c5ba83110626 0x1f5438b872912ca 0x94c5fd8a590fb6 0x235c5fe40bf867a)))))) (q (q (q (q (q (w 0xb1415982cb1006 0x1c2c0c38943017e 0x512013c0270002 0x76c0e040bf8242) (w 0x24d413e4187823e 0x137403189ef0383 0x235e013881e8e17 0x1da49ac11507dd)) (q (w 0x12dc2774943809a 0x29ae2968660929f 0x2c42543c52d1361 0x15244894b118c56) (w 0x2c4e58d89489227 0x16602c825704f9 0x2c5e0b982e50359 0x2cc614f820d0541))) (q (q (w 0x22259ac0e911f1 0x1a043384b5181e2 0x2d6633f8b3c96af 0x131a5adc2eb0efd) (w 0xab238dc27d0e36 0xedc1924b6b85be 0x8ec2bf861e96eb 0xcac10f8ae096f3)) (q (w 0x257c3194b9194a2 0xcdc5a04b958c32 0xc9c0f5832c973f 0x2e8e25b8b5e9743) (w 0x2e9e1b883730061 0xbcc5d9c073051d 0x6660cc83d6977b 0x190a5e3c6c90fa9)))) (q (q (q (w 0x19fc3384bcb8b16 0x290c3294bcd874e 0x2f8e08283470a86 0x110a3b2c7650a79) (w 0x3b408c4495892a 0x8ec3da40ed813e 0x2fb62f28abe8f6b 0x26725f7c2fb0c81)) (q (w 0xe2c14e4bf18d12 0x2fde4c089e897eb 0x7442db4bf98c6a 0x17ac294866097f7) (w 0x187c1e8854297fb 0x1f343c487cb0f5a 0x300e33c866c97ff 0x30261ec80c707a9))) (q (q (w 0x2762567cacf0c3d 0xb3c3854c0b8cf6 0x30361cc8ad68e17 0x91a5d6c3831759) (w 0x15243524c118436 0xd541924c138bba 0x30661ad8324982b 0x56c160898b0f79)) (q (w 0x262e36487c28f7b 0xd4260ec0190121 0xa821a8c6a10e6a 0x28419347278e4e) (w 0x149433284ef06fa 0x307e1ce829e8e6b 0x2a223bc34d08ed 0x943264c21808a))))) (q (q (q (q (w 0x309e3ed89e89847 0xd1c031827d0e2e 0x30be2c386429853 0x2ea2619c5df0cc5) (w 0x50c6024ba9868a 0x7441dc832c980b 0x30de11383c6986b 0x1d0461cc7d713d1)) (q (w 0x6de0db80149877 0xf5261ec1d10659 0xd0c13d81dd83ba 0x27f64fe8164987f) (w 0x8ec620c4ad0c3d 0x311625b84c69887 0x242a623c3610525 0x8041ea4c49881a))) (q (q (w 0x1f5c3a04c4b841a 0x8ec1a38abe989b 0x38c0728664989f 0x31462ff867481cb) (w 0x23a58bc587162d 0x17bc3314c53820a 0x315e34583ee98ab 0x17f62aa85fd17f5)) (q (w 0x2bd25fdc3ad16ad 0x4a257ac2e10742 0xbc40a741298d0e 0x2cd262cc28f0526) (w 0x34405d4b358912 0x317606b811698b7 0x1d0a62fc1e903a9 0x120420d4ae795ce)))) (q (q (q (w 0x37406883288903 0x318e11c891498c3 0x20ac4178b411059 0xa72632c80f1076) (w 0x2ea633c2510562 0x3a634c06f00ea 0x31b61338c6b84d2 0x19ba637c67f1309)) (q (w 0x19ec638c605075e 0x31d61d8867098e7 0x19ec4d48c731531 0x1284063891498e7) (w 0x1286253853b0a7a 0x2d4a253c2651765 0x3740184b53897a 0xbcc00e4c778906))) (q (q (w 0x161c4b64c7985e2 0x80e101861498f7 0xc230ac6a30f49 0xd7c01846a383f2) (w 0x994146835f86ba 0xa3406c86a28f4b 0x2c03c46a38522 0x31fe132832498fb)) (q (w 0xb9431f4c8186c2 0x95612a8c309907 0x2982618c4050835 0x2a9c3d48c858fae) (w 0x321e62683d6954f 0xcaa644c34704f9 0x10242184c8b816e 0x3ee07d853c991b)))))))) (q (q (q (q (q (q (q (w 0x323e148804d1549 0x1862648c57d0c61 0x1932244c4890922 0xb444de4491866e) (w 0x198a4dec5810026 0xb8455b4c938bea 0x17b41cd8662992b 0x172c11c861a992f)) (q (w 0x318e1198c629933 0x193a64dc2e70c85 0x101c2184c9d8696 0x328629289be993f) (w 0x2daa3cac15b0f29 0x11bc2a14b6b84c6 0x77c0f283da9947 0x329e5268662994b))) (q (q (w 0x2772654c00b00ed 0x18542fb4cab875a 0x185612882a08bef 0x4ae004812b1549) (w 0x28323bec3370ef9 0x5ac1564cad86fe 0x32c60398292995f 0x53a659c1d30b6d)) (q (w 0x31343da4cb5825a 0x32e633f863c996f 0x5ea393c7270f31 0xcf43264cbb826a) (w 0x1cc1778290997b 0x26c629489b0997f 0x9f2660c3370f69 0x308a661c063056a)))) (q (q (q (w 0x98c6474cc5867a 0x331e31184c6991f 0x332613583b70559 0x28f24afc95f0c71) (w 0x332e1a38a3d8562 0x33361978057051d 0xab2667c395164d 0x2d42668c2d9075a)) (q (w 0x4b462f4b5180a6 0x327e24c8c9e98bf 0x283a5bac26b16e9 0xb1c6144a0f8a92) (w 0x105e20284169853 0x1ef246bc27711ad 0x197401347bd8af6 0x145c016851a804f))) (q (q (w 0x181c01f86088a2f 0x181e32e88d68a37 0x304a013c185004d 0x89402046098aee) (w 0x304e1df8a9491af 0x2302669c0f51279 0x18043374cd5954e 0x335e2ff866c8cdf)) (q (w 0xdea66cc3bd0cdd 0xb1c62940d981b2 0x5bc1564c5380c6 0x4143b28b5e99b7) (w 0x11fc290476589ae 0x33764f184f501a2 0x11d624984750969 0x13d4068847d0a41))))) (q (q (q (q (w 0xdfc0c4449388ea 0x1fcc4168cdf8576 0x19b2670c82f1056 0x1482671c67119a6) (w 0x34405c4ce58056 0x3d41e04ce789ea 0x20b419b8c6499d3 0xb144084ceb905e)) (q (w 0x2f1c3254ced8562 0x33be1588a02978f 0x20aa678c47908c5 0x1242679c82d04b2) (w 0x277267aca671382 0x96415249dd82de 0xec454842a5872a 0x33de0d981fa9523))) (q (q (w 0x13c427680e71841 0x30863eb86fe81cf 0x4542a24cf98f8a 0xd2411c83d499f7) (w 0x2a7612c8a9c99fb 0x186237ac6f50ddd 0x2d340334cff894a 0x34062f7883c969b)) (q (w 0x1dea681c5e50cc5 0x181433a477b81e2 0x341e138800e9a0b 0x1182684c5870add) (w 0x2f72685c499080e 0x2e9c5cc4bdd8d0a 0x22ac686c5050a0e 0x157410f81d49a1f)))) (q (q (q (w 0x752688c5b50b72 0x7562dd85b50442 0x344e284850d0061 0xee419282210ce9) (w 0x345e02680889a2b 0x186268cc0d10ef5 0x334c2b74d1b9576 0x347e2e785b69a3b)) (q (w 0x348603882eb12d5 0xa52691cc4d0921 0xdda692c1f903ee 0x34a60fa8d2781ba) (w 0x2c4e5d982911626 0x19c433683bb1279 0x28fc498829e9a57 0x34be67c86329a5b))) (q (q (w 0x11f62a2847d0965 0x3242259c2bd1a5d 0x2abc2ea4d3189b2 0x34ce0fb82928bab) (w 0x16269acba70cb6 0x33c05d4059858e 0x10468a8221065a 0x2140438675093a)) (q (w 0x1cc5894d3784d6 0xb244c588f09627 0xb24478498b84a6 0x34ee0a4800e9a73) (w 0x34f628184ff0061 0xcac19280f318b5 0x34fe0f2835098b7 0x350640f857b117d)))))) (q (q (q (q (q (w 0x3cc1b181c70649 0x7726a1c0bb0062 0xe8415641dd83c2 0xa3417f82929a8b) (w 0x351e1b18aae85ff 0xc26a4c44b1229 0x2ea1acc35906ae 0x1026a5c32b01e6)) (q (w 0x1b0c2a741cf839e 0x19944c8852f0a9f 0x1b9c3e287d70976 0x153a6a6c7c312ca) (w 0x153e1cc84bb8976 0x35342a785eb14d5 0x1f0c3eb89650dce 0x524146454f8f8a))) (q (q (w 0x353611d83fe94d7 0x2d0a6a7c7d70c9d 0x25143314d518d0a 0x2e9a4a2c2b104a2) (w 0x355632d8d538a26 0x355e16a82c3108d 0x355c3fc82bd0fe9 0x162c17286429aaf)) (q (w 0x356e1b18ae29ab3 0x1bd60b286f50289 0x30924a4c3691291 0x357631982b7059e) (w 0x268a6afc4dd13dd 0x2f4a6b0c07f0846 0xa944334d638292 0x5546b083eb06aa)))) (q (q (q (w 0x358c0408851034e 0xa9600d807b022a 0x1fc152824311e9 0x21ec15e8c00854b) (w 0xa9615782a51ac3 0xa9440f82c11801 0x28d426c88b3111a 0xa3a152c6330c62)) (q (w 0x9145684d6380e2 0x2b4617b83ed07de 0xc46308215048d 0x2ea6b2c48303e6) (w 0x294c075827309f6 0xc40f68329064a 0xfc41f680d705f2 0x3ae24186851aca))) (q (q (w 0x47410381db0de9 0x1bd61db8674840f 0x19b24cac9950c71 0xef41564d658d22) (w 0x35a60f782469acf 0x66e16b80130335 0x53a6b5c7d70c95 0x2a9655280790056)) (q (w 0x35b613182db19b5 0x1041de88d70ce9 0x35c606d80789adf 0xcdc0c48d4f0e81) (w 0x15fc4ca8d4c9a9f 0x1a44338457f89c6 0x35ce19a8b1c932b 0x2ada6bac23b157d))))) (q (q (q (q (w 0x7526bbc26305b6 0x1bc435d4d7988be 0x2fa607f8be88de3 0xc9a6bdc0851611) (w 0xeac5e04d7d8742 0xecc1da80409783 0x36061a383d69aff 0x360e26e84d90ff5)) (q (w 0x69a6c2c0871281 0x1f2403b4d878486 0xefc0204d8989a2 0x363630e83129b17) (w 0x2f426c7c33d197a 0x19d26c8c3bd077e 0x207a6c9cd911b0a 0x31345ae4b839706))) (q (q (w 0xefe1df86749b2b 0x2dda6cbc22302f5 0x28c5a34d9985a6 0x137c4af8a06968f) (w 0x40c08281b692bf 0x366e03f8040836f 0x53414a4d9d885e 0x11fc5578ba71b3f)) (q (w 0x276a6d0c8ed00e6 0x19d26d1c26904ce 0x9843644da58bf2 0x36a623f89489b4f) (w 0x23e2623c265188d 0xcb21c8c3910726 0x34fa1c9c0f501e2 0x23f414e4dab88de)))) (q (q (q (w 0x36be2ac862c9b5b 0x18b24e5c9cb0cc9 0x152445f4db184e2 0xbc41464db39182) (w 0x36de1788a6a9b6b 0x36e646085ef117d 0xbac5d94dbb8cc6 0x2cae59586329b7b)) (q (w 0x25246dfc2d90519 0x370e1d68d649b83 0x26e26e2c5490f79 0x33405c49b984a6) (w 0x37260a580309b8f 0x20fa6e5c00110cd 0x87c2db483f804e 0x289c5b64dcd844e))) (q (q (w 0x22fc460885118aa 0x355c3194b6d903e 0x37461dd80409b9f 0x19026e9c7d91189) (w 0x8ec43d4dd58d1a 0x37661388dae9baf 0x20e26edc63b131d 0x19346eec87b068e)) (q (w 0xdda6efc7e70fae 0x22726f0c02d005e 0x13544594de3854a 0x19363ec864c9bcb) (w 0x1ee26e3c04f1b8d 0x98c4e64de785b2 0x23a646f88e89bd3 0x23a442b82b11101))))))) (q (q (q (q (q (q (w 0x244e0ad891291d3 0xa3a6f5c0b7001d 0xb943204ded85de 0x37c6037800e9bdf) (w 0x1040428429001d 0x20e415b88509be7 0x37de026800e9beb 0xa42680cd011075)) (q (w 0xfc1e04df984c6 0x94c19883129bf7 0x37fe2e088d49bfb 0x21a2700c9490525) (w 0x20fc4124e038bca 0x363a412c86d11b2 0x9a451b483f84a6 0x28de5138c5490db))) (q (q (w 0x31561138b251a21 0x363e42882c31005 0x18ca702cc3103a9 0xd7c1494e07857a) (w 0x34407980b89c13 0x383632588c49c17 0xf862a283e10c81 0x29b2705ce0b09e9)) (q (w 0x1a1459e4a6d974e 0x3846342895a9c1f 0x209a709ccc1103d 0x216444188cd1682) (w 0x1dec27a4e1590de 0xf2601f83c89c2f 0x10ea70cc14b001d 0x1bfc43d4e1b88fe)))) (q (q (q (w 0xcdc4174e1d90ce 0x2c040074e1f867a 0x187630e83109c43 0x3a70ac3311c29) (w 0x98c6f34e2394d2 0x38963e088669bcf 0x33ea713c2dd1bf1 0xb542bf4cfb8d02)) (q (w 0x37061318dc08aff 0xf22714c2db1bf1 0x37414943c9807a 0x181c4194e2b81b6) (w 0xc2716c861114e 0x1d944064e2f89fa 0x22f44538843110a 0x38ce00088709c63))) (q (q (w 0x382e005845f1c15 0x31ae3168b0118d5 0x1e211ac2c10469 0x38d6146829504d2) (w 0x2962420cceb1081 0x7ea30ece1f0c3a 0x170442a4ceb8396 0x38261328e089c6f)) (q (w 0x29ca71cc93d0cd9 0x72c2dd4e3b8aaa 0x265c6fa86329c7b 0x87c10c81fa9c7f) (w 0x390e176828e9c83 0x20da722ca2d10e5 0xdfc43d4e4799c2 0x106a724c86710a2))))) (q (q (q (q (w 0xe1443f4e4b88fe 0x17bc5334e4d90d6 0x2cb659688669c9f 0x2144728c39510cd) (w 0x39566dc86609ca7 0x237e46f88e91055 0x22e440484d71145 0x2cb433248e98fa6)) (q (w 0x3c0ba80409caf 0x2a4c6794e59855a 0x15740e485ba9527 0x2ce05984f499e7) (w 0x73e2ae81cf0b6d 0x396e42e838b1089 0x2a2a72ec1eb0525 0x99c6d74a8b8936))) (q (q (w 0x387e70f88669cbf 0x31aa730c14d0519 0x12cc43d4e638aaa 0x2312732c86710a2) (w 0x399e3e287d71c4a 0x214a734c03b0c1d 0x39ae2f288691606 0x2142736cb6110cd)) (q (w 0x231c737c8671202 0x16d411085ba9ce3 0x39d618187b89ce7 0x21d2586cb0d10cd) (w 0x7043194e7786fe 0x375e6eb881e8383 0x32a73bce771095 0x2dbc43a40cb819e)))) (q (q (q (w 0x186273cc7fd1032 0xa320efc61f03be 0x7ea73dc26305b6 0xfc273ec1c50482) (w 0x19820d2cc57034a 0xe2c42e4e6b9cd6 0x21a41c2887c9cff 0x1e3e3c788709d03)) (q (w 0x186a741c053001d 0x17bc7404e858b82 0x21ca726c6651c9a 0xab2743c85f070a) (w 0x16644034e898136 0x234c45b887f1046 0x393c43c459990d6 0x1982727c8b510ca))) (q (q (w 0x299a745cb611772 0x17045514e8d96c6 0x10c2551c64f0c96 0x2a82747c675093a) (w 0x17945334aa182b6 0x1bfc4e08a669d23 0xa3417980789383 0x38544414e938526)) (q (w 0x3a565808df09c2b 0x37e431681310f71 0x21426fcc26305be 0x3a5e40f887b173e) (w 0x216a046c08d0dfd 0x2e7e4148885173e 0x240274cc871119e 0x179415f83951456)))))) (q (q (q (q (q (w 0x203c3f9882b02b6 0x53a515c6071076 0xe545b64e9b8262 0x3a7e4338e9d90a2) (w 0x28ae5498a2b10cd 0xbdc3204ea1918e 0x219c30388389d47 0x236a753c8c71d4b)) (q (w 0x25c1f54e999d32 0x16d4739860e9d53 0x3ab62fe80409d57 0x36f2757c38b10f5) (w 0x3a758c26506aa 0x9943164eb39b5e 0x21ec1c58b6c9d6b 0x74c1964b6d90a2))) (q (q (w 0x2b4e1a38ad29d6f 0x214a75cc79b0b3d 0x214275dc87d0716 0x6841144ebd84a2) (w 0x3b06139862c9d7f 0x3b0e42a838b10fd 0x2b0a75bc2711d6d 0xc8c2dd4ac384e2)) (q (w 0x2144517881e8647 0x21fc4df88549d8b 0x223426c889c9d8f 0xaf416088149d93) (w 0x3afc0fd48e791ce 0x13644454ebf8386 0x21ec4df88509d97 0x3b3e3e189651d9b)))) (q (q (q (w 0xc92763ca191d8d 0x39343304ed186be 0x221c26f889a9c9b 0x227426d88029da7) (w 0x71c1964ed5911a 0x260c3184ed784e2 0x3b6e34289d29db3 0x16ea76ec3590651)) (q (w 0x137c45b4edf83d6 0x7a47684ee19122 0x21fa768ce0904ca 0x212a771c83d13d2) (w 0x221a772c81902b6 0x2112773c89b095a 0x21c4434885d13ee 0x2c3c3c74ee990d6))) (q (q (w 0x3bae4f48838961f 0x3bb602080b509e9 0x3bb2777c2ed0f71 0x71c0e1800f0852) (w 0x234a778c4f5016e 0x87c0eb4c27984e 0x3b2a779ca510656 0x3392765ced309aa)) (q (w 0x13e47174ce5805e 0x2b366e68acc9c5f 0x38bc06e84790a41 0x2e8419384f51a7a) (w 0x37dc2684ed3816e 0x270e4e186629deb 0x117c2da849d1d55 0x322e1398c8a9def))))) (q (q (q (q (w 0x9c419682291271 0x3be6057837a9273 0xc926bec26b1af9 0x3aea77dc35703da) (w 0x3bf633286610bca 0xc42683cc8b1a0d 0x187a77fc33d04a6 0x28945074f01847a)) (q (w 0x3c162448f038f56 0x3ba26bac3371ae9 0x36644234ee9956a 0x2da430c4d999022) (w 0xb543f84b69916e 0x139444342d385a6 0x2f4a6c1cd830ffa 0x1e5c5074f07810a))) (q (q (w 0x3c2e3198f098f96 0x112265ac1e91969 0x98c3168b010ab6 0x1f143eb8c9c9e1b) (w 0x23e464e86b89e1f 0x3962788c5290a56 0x108c20f8317010a 0x3a72cc2d904c6)) (q (w 0xe940204f1380da 0x9cc7694f158746 0x15741388ab89e2f 0x3c660e880409573) (w 0x3b4a78dc14d03f5 0x21f2769c2731536 0x3a78ec8690dfe 0x117c3d74f1f80f6)))) (q (q (q (w 0x4541fa4f218ab6 0x7240fd4f2385ea 0x156c6bc4f25828e 0x136443a4d79801a) (w 0x3c243184f2790e6 0x534132828c9e13 0x1944834f2986ba 0x3a483c4cd098a)) (q (w 0x9b46574f2b9e2e 0x21941298836995f 0xcc416483d49e5b 0x3cc665784489e5f) (w 0x137c3184f3385c2 0x3cde5108ec09e6b 0x3ce6174814d034d 0xc9279dc00900f1))) (q (q (w 0x94c36441c38386 0x3cfe10f83269e7b 0x1a527a0c2710655 0x1a25c5cb8b1b4e) (w 0x53471740698092 0x3d0e05780789b4f 0x200c1c584dd0ee5 0x39ec15782ef10a2)) (q (w 0x369c27c835f0f4a 0x230c2c7887b113a 0x3d1620f8c6c8f4b 0x34e06980d5051d) (w 0x3a464418e9110dd 0x21ec43385e51381 0x1e9645f87a5118a 0x21ec41c8bf71ab9)))))))))) (q (q (q (q (q (w 0x1e944618571118a 0x157409e47a589ee 0xe3429f8f1097ef 0x1eb44b28c990cc6) (w 0x1f143e587c30fae 0x381c60087d29abb 0x22cc4628d5d0c62 0xaf46124d5d8bca)) (q (w 0x35745be8c2585aa 0x1e9445f887b0bca 0x27e23d2c8c30ae2 0x5a46c34d5d856e) (w 0xfac1d18dc69b0f 0x90c08a801b013e 0x3d1c24280409e8f 0x325c1aa8a510d8a))) (q (q (w 0x2044288e6f00fe 0xdf4174853309d2 0xa527a3c66301d2 0x369c5288f171e86) (w 0x3a7a1c2e906aa 0x39bc042841f195e 0x198c1be8f471e86 0x3d0e17488bf0bca)) (q (w 0x18c47a3c4dd1005 0x1fa43918997054a 0x15c427b889d1e86 0x12141218040854b) (w 0x307c1be86c507d6 0x25944828663192e 0x18cc0e087c3065e 0x37d402b807f04a2)))) (q (q (q (w 0x6c040809f10a2 0x14cc27482f5022a 0x172435f4f439072 0x1b140a284890de6) (w 0x9440af8c971462 0x179433180e9059e 0x1bce20f8f328913 0x17c24484f71139)) (q (w 0xdf4379885104a2 0x1e5c4b284770cc6 0x1f0c3eb87150f5a 0xb3c31987c50f96) (w 0xa9441c8f431006 0x14cc0c2857109d2 0x17e46288bf0bca 0x13dc6f18f471139))) (q (q (w 0xb3c5ce42a58ae2 0x378e41c84899bea 0x1c8c4cb8631054a 0x17c3308b7d0fd2) (w 0x163c45f85e50ae2 0x17e3d288c30b1a 0xa964768da91b79 0x23b4152841518d9)) (q (w 0x22d42718804854b 0x23e45f084c69b53 0x24042e48d3f0192 0x13543278c9702be) (w 0x20444e88510c96 0x9dc2f283cb054a 0x6927a1c8b317fa 0x39bc1aa8a5114a6))))) (q (q (q (w 0x14ac1be8f430de6 0x1e5c4b286610cc6 0x1f2c3e1896f0fae 0x16342c785710f8a) (w 0x22cc34587a51186 0x231445f85e500be 0x1f4c152889c834b 0x15c40d28631146a)) (q (w 0x22cc3d288c30b1a 0x1c4478041a580be 0x214201cc039163a 0xdf401c8c970de6) (w 0x19845fe86630a56 0x1eb44b2847715ba 0x1f143e587c30fae 0x17941e581850ae2))) (q (q (w 0x37d201cc8c5117e 0x18c431987d30102 0x15c40d288390072 0x1e94461858d0b1e) (w 0x34f201cc05f1166 0xe4463405f8f5e 0x6967a2828c8073 0x14144908ba7029a)) (q (w 0xe42c6858f05de 0x3ba41be8c808de7 0x373c3e189651b76 0x53432d8e7b03da) (w 0x36e42828921174e 0x163c2b886f31a1a 0x379c0390d1e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1144037462735388731),(3,224854557343762),(17,900812290961055784),(18,14056689230934203318292),(19,810717755874910249),(20,224855228514332),(28,9372081032905629679835),(44,11363487116369768685587),(47,8781708649257691160778),(52,10182981076687983411221),(70,170982447259707),(73,93090424349585941761245209),(88,873801142920011931),(89,120410080534675),(95,1315105519970877477),(101,9445602264933326889115),(105,828761849185181853),(108,9298023808193998979221),(114,210015244001311),(115,856739739813442738857416294421),(117,626472924255299419897714925736),(118,67706930276891641863372936),(125,12986944728738331615257),(131,11806208975238779568175),(132,29017097570010325697396760),(148,139103993340097),(149,64079857656643871671869592),(171,13208364209916566904867),(172,1878054926790713394),(175,13208364209916567019555),(179,13577366648683770806349),(195,1342130966160039973),(196,792319407653467451461401509913),(198,14315105791298295660616),(199,12765570287405265018909),(200,1531273906991308868),(201,13577299091390355578949),(202,1585320401054597151),(204,13023694084103609974816),(205,299612924825327749172348354585),(207,12544182333624451440713),(210,905326891543994532),(219,29319255323512129057988617),(224,36573843236356631646584852),(225,7010609527555859275949),(231,8781713157804248031390),(234,71335294344902343740719266),(238,11806208975238511042597),(239,1657385142991847469),(257,210015244132399),(259,459390804176461861),(261,1932097572764778528),(265,128452426897000134244384806),(279,13020618931),(282,4464575970687882510377),(298,11363446580124026429460),(311,15503646899),(320,13624737989),(338,959377234502000793),(361,756688308402659385),(383,5030565002197725974164590453653668),(388,16980287578),(395,113262651236535),(401,71335294344902343807885467),(416,208915598368797),(424,22971952030670855738851356),(428,112163139592379),(431,112162871140533),(434,1139541013624758459),(438,139103321989309),(439,139101912703165),(442,105557210390581),(456,1765453939111059511),(457,102816283967647),(479,140203705950367),(481,1144019871287689398),(482,15906717853),(484,1144028117624897718),(496,9445854485755524030655),(511,96717644530288697490612249),(523,9298230999067840258243),(540,812120101089506725772176728089),(541,15638036677),(547,63478344985927296229721284363350925340),(548,13020618914),(563,1693419986854805529),(569,15680218895398507987012),(570,15034097867),(571,208915598319661),(574,1153045213491036320),(576,130305551278274),(580,98964167139381),(581,210015244394575),(584,1711436585125814331),(585,1135030266098254033),(586,8560298168681439461512),(592,7139648369266013069699832359518238),(595,7859159754946901352601),(596,83419239239165634297397269),(601,4612231011161266937911),(605,14020088488857593823262),(627,855785096552505507),(651,138553499271380),(653,139654017663206),(671,25502392397),(679,1697926886896394299),(681,14905446649199556313122),(689,92367097372725),(703,4464548950739855417369),(715,213330758180923),(716,53174231578040400452942991209448595562),(718,136904298733721),(728,72241988714110318246510746),(739,792320013149539043741067051033),(743,139104127639708),(745,14094177265709348806750),(746,1067481768843116716),(747,130307833209004),(760,1878059874593038386),(763,38085258972482823352860702),(766,1062978720179380399),(771,92367500042293),(772,3948067147619131342889),(778,1396146674501853222),(782,475423381359433957917560553514),(788,237501088940082),(803,1153058409375342745),(806,208922913775676),(819,14093884489946221781051),(823,1153061708111528111),(841,3800475159739217780754),(842,213859441066002),(843,216058464321554),(844,22971951976621062603735068),(845,218257487577106),(846,220456510832658),(847,222655534088210),(848,220457182003228),(849,8744675526429528965284),(850,272378244514564317867667767337),(851,66526963810377),(852,3481897),(853,13023887761979814256688),(854,3547457),(855,227057674862654),(858,3252489),(859,213310356422684),(860,216059135492124),(861,217708402933788),(862,220457316237342),(863,222656205258780),(864,233103042428978),(865,213860246470686),(866,3542202753600092225566),(867,217708537167902),(868,227055728476210),(869,231453774987314),(870,13691846853),(872,3219733),(873,3252501),(875,2547993),(877,3449113),(878,3514649),(879,3186971),(880,3219739),(883,210015244214319),(886,235302065684530),(888,161083554103324),(889,42208019480702364385703801268294639737),(890,140203705983159),(892,3252519),(893,108504929485408270180204580),(894,3449129),(895,208915598417979),(896,3547433),(897,3186987),(898,3219755),(899,1715923141182242890),(900,128108205875397),(901,4464494904794943995929),(902,167680758104094),(905,1139527812236714079),(906,3416373),(907,3449141),(909,217903139613430014108099821588),(910,3547445),(911,1697891148137685042),(913,3449143),(915,1616823056242982950),(916,3383611),(917,3416379),(918,98966449619093),(919,3383643),(921,3219773),(922,7748737179928536990979777939333202),(924,23576414949485369715179550),(926,12886352043),(930,3023169),(931,1053968769662468258),(932,3416411),(934,16980385882),(935,3252549),(937,3449161),(938,3481929),(939,3187019),(940,3219787),(942,229254751731762),(944,29017208394613598349262876),(946,29319919496391667548069913),(947,3449173),(949,3514709),(951,1878059875398467634),(952,1139516821147672730),(953,4686017986907892858936),(954,213310087823369),(957,12483526811),(958,37782732185002760940683305),(959,869297544769216676),(964,3514721),(965,140204712665271),(967,9371810782839703584831),(968,3023207),(970,127243501266566929411661865),(971,3481959),(973,3416427),(975,3481963),(977,96717644530287597978984473),(982,3481969),(983,1071985919098699949),(984,1396215944204189746),(986,11806208974139200823337),(987,136904701452472),(988,6789217068525479542932),(989,136901613240344),(990,4464607518428148195369),(991,9298230999068712730826),(992,208919289897019),(995,544988887534542873),(996,14295793821),(1000,9298167939327208292548),(1001,123155503849561),(1003,3416445),(1004,15704498285),(1009,3137905),(1010,819747501359243321),(1042,9372062984418702459000),(1055,4612172441275964235802),(1056,623991300118846993629502046260),(1078,959370086870974611),(1100,126456118951960),(1131,131405465313438),(1134,16644882537),(1135,9150449851756031451193),(1136,864791196093849657),(1137,1035944470648791124),(1138,6715371514092491055158),(1139,864791195288543289),(1140,1117015867118518361),(1141,206716307038296),(1142,117111143178393),(1143,6789217068525546659988),(1144,206716307038264),(1145,1071986469458452675),(1146,13490307230),(1147,25301065836),(1148,215509513912350),(1149,136904298733751),(1150,31132717844420014532444178),(1151,1711436585125814325),(1152,1720444884026351671),(1153,869299194237984922),(1154,3383607),(1155,841825826218378912262504415266),(1156,1396185707433099319),(1157,2804202360970796040210),(1158,15772442770),(1159,1062978719374139562),(1160,12544182333624451244057),(1161,13208350699117684908073),(1162,2878034374362090684444),(1163,140203773485214),(1164,8781708649255677542556),(1165,106665178718370),(1166,13020651699),(1167,139101912670395),(1168,16980336812),(1169,187475256262750),(1170,1878049428830044180),(1171,15772475570),(1172,93695551328666912121307177),(1173,7121289991998116454554),(1174,855786745484255386),(1175,140203705983135),(1176,2941239),(1177,2231330007005962436526535677984806),(1178,77379554359468630784540825),(1179,140201558532283),(1180,4827755765672994872631162500858019),(1181,8670956114574864375954),(1182,16040583326),(1183,1071985917487964323),(1184,140203773452446),(1185,98966516727957),(1186,4685968426419525967925),(1187,1724912745834782745),(1188,112163139592373),(1189,76170997623372957215072426),(1190,3383655),(1191,1558297154224300058),(1192,17614096474918247351157474233877225490),(1193,1153060608667033781),(1194,1148541613997826208),(1195,38387453335714659312222246),(1196,1720444883154198590),(1197,140754200043703),(1198,15704514671),(1199,36573991008490146257895472),(1200,3088743),(1201,4464607518978239905880),(1202,3383679),(1203,3137913),(1204,207266465562686),(1205,6936804533563573993620),(1206,136904768397481),(1207,3416405),(1208,240186060320548843008305692697),(1209,139104932602040),(1210,210564597612600),(1211,70126220762173494508462216),(1212,109961431023670),(1213,4464508429339667660820),(1214,1148524020402397338),(1215,136904768757953),(1216,3121529),(1217,25301065788),(1218,1153058409308233897),(1219,129207314800794),(1220,169881123831858),(1221,36573806514019564524101685),(1222,1139515171880214682),(1223,103366442524835),(1224,210015244378174),(1225,136902688022697),(1226,9408974521052444491966),(1227,3449209),(1228,2629943),(1229,572023680042254392),(1230,140754200043701),(1231,29319587364915352709799961),(1232,140754199961781),(1233,113262516822174),(1234,3137889),(1235,194072326029406),(1236,140754603008207),(1237,1148521271623344282),(1238,8781695141208057634985),(1239,3121493),(1240,1720444883556900943),(1241,136904768413877),(1242,126457663258821),(1243,71939794188723605458084010),(1244,11585118262331840045082),(1245,58337681405931764070031520),(1246,10920801290145732263961),(1247,1720444882952658999),(1248,572025879535296571),(1249,572025879535648830),(1250,140754199945369),(1251,1720444884026400823),(1252,4464580488583174570052),(1253,4686017987458051539006),(1254,9334921797192333541524),(1255,140754602696887),(1256,693273021061307823869334331412),(1257,1153060608667246785),(1258,13423149161),(1259,13825925294),(1260,17181958337),(1261,15503474834),(1262,7121298996998348071081),(1263,100067571908760),(1264,824258248819630228),(1265,14228742341),(1266,32342123319906909152313362),(1267,93090424327065744601137177),(1268,208915598417973),(1269,1697905443735224340),(1270,1715919842244706324),(1271,1693419986250801177),(1272,11363739320698083385380),(1273,11363460092572981239833),(1274,96717644530285399425548319),(1275,14093884488297558319159),(1276,1396149973103861813),(1277,11806208971939237896224),(1278,30830043577578349324943378),(1279,38387453349225458194333734),(1280,828761849185206333),(1281,11437274092115052650546),(1282,13208440772759567261734),(1283,13577290084191100805168),(1284,13577299093589848760393),(1285,1121499673590669476),(1286,1396149973305196599),(1287,1612358492768501863),(1288,8634062628077853753498),(1289,1153058409375244457),(1290,17181958255),(1291,210019539738718),(1292,210015244607582),(1293,13577299093589848498217),(1294,12986944728738130567193),(1295,89464347867014655371427848),(1296,128658297348243),(1297,15772475575),(1298,3449191),(1299,3137895),(1300,3137847),(1301,69520097636390697002270847),(1302,1585320401457291337),(1303,108202919607636519910039593),(1304,93090424309049696622772249),(1305,1693419987257794645),(1306,1693419987324903509),(1307,1616862092395864126),(1308,855787295844262058),(1309,1558330689530323026),(1310,11363487116369903132708),(1311,196819762872423),(1312,136355079856296),(1313,3121505),(1314,4612122919274195419168),(1315,563016481123401784),(1316,209465488818270),(1317,572025879535648862),(1318,25703718972),(1319,7859141737248246145160),(1320,855787295844245658),(1321,123156108107928),(1322,3121511),(1323,210015244574814),(1324,208915598368821),(1325,8707921669112951431347),(1326,207266331328572),(1327,8634062628077853696147),(1328,25502392427),(1329,4685896367175817945138),(1330,563016481056161865),(1331,1720444884026400827),(1332,15168086163),(1333,6936804533563976655011),(1334,626465971714333510317194363026),(1335,207266465562718),(1336,38387859380283454134116440),(1337,15168192699),(1338,58337681405927365620793497),(1339,1053962723154034835),(1340,1715905546647167026),(1341,562985691710414901),(1342,1058470721700061338),(1343,140204444229816),(1344,15168135351),(1345,13577290084189959888937),(1346,140204713124078),(1347,1720444883556851791),(1348,9408974521053384278203),(1349,131407344656581),(1350,1153061706165313710),(1351,140754602803387),(1352,140201558548671),(1353,102266796671027),(1354,1148531167496429726),(1355,1148531167630713006),(1356,1153061706165395630),(1357,13825990830),(1358,15385025960270732156983),(1359,93694149362606511313272870),(1360,11437445232199628939305),(1361,1711496514147663997),(1362,4300326452619072284963998948040850),(1363,563008784206405705),(1364,923343489412317364),(1365,9482495752530923241638),(1366,16980385964),(1367,16980287660),(1368,1076488965346123938),(1369,15495828025202067570717),(1370,14094177263506634424379),(1371,8523251547150365376681),(1372,1071985916682657955),(1373,3121521),(1374,4612181473767006535740),(1375,4612181473767006371888),(1376,1053958869426741332),(1377,1058450378654703779),(1378,1720444883825385566),(1379,1153058407294894249),(1380,855787295844130979),(1381,1139547610761666747),(1382,71335294344894647226482863),(1383,7464694290217468974271420028043311),(1384,77380439852725414145786025),(1385,1711436585058705461),(1386,7158192487895150117023),(1387,1720444883153960991),(1388,1720444883153903647),(1389,11437481256048577101871),(1390,208915598319645),(1391,1585355586030731344),(1392,1067481766225600674),(1393,8670825501939333480621),(1394,84628054252211733449089043),(1395,176479737151544),(1396,209465085984824),(1397,4612231013361833705528),(1398,1062978720179642575),(1399,9298082356639026282652),(1400,9298167936027264000180),(1401,96717644530288698228908057),(1402,1040437629345521833),(1403,16643858473),(1404,1153058407294771353),(1405,1117015866313211993),(1406,128656552321218),(1407,15772180658),(1408,15772065955),(1409,1720444882952609847),(1410,911193389528049968857140174872),(1411,127008828047506),(1412,15504007314),(1413,13355929156956256485450),(1414,14094366416893698367582),(1415,9371810782839703068731),(1416,71939757146614470708412578),(1417,623986162626835490324117602457),(1418,8818561578617231671459),(1419,9187518980837935972488),(1420,819747501359702073),(1421,7859182271295569412253),(1422,3579033167161190498332),(1423,29319439705384472763662361),(1424,15772041379),(1425,96718677547955176495046704),(1426,8781713157803979694253),(1427,11437260581316170539046),(1428,16711614569),(1429,13872771297529086025832),(1430,105565599555647),(1431,4464508429337922805779),(1432,1396146674501828655),(1433,1693419986855043128),(1434,1765463286167887918),(1435,22971951954095916701679640),(1436,38387010757986372278476850),(1437,155585324793874),(1438,140754200043673),(1439,2804229396314603143186),(1440,3800322046149255421993),(1441,1153060608600088769),(1442,140754200355017),(1443,27505866598602031528951835),(1444,140754199961753),(1445,1765480880367058974),(1446,19949194638162829280190482),(1447,38386272807148185243189276),(1448,12215083160),(1449,218259165700130),(1450,1657421977034227792),(1451,140202833617086),(1452,140204444229785),(1453,869297544567750809),(1454,11806208975238712434729),(1455,12544222866021097578521),(1456,1720444882952659003),(1457,3137857),(1458,1008926177527169213),(1459,4685936918816468148297),(1460,911194599339529463560217116776),(1461,1121500773102297254),(1462,70730646814520908402647144),(1463,11806353092076122742809),(1464,1153060608600088764),(1465,49187399129987718734583328971937882120),(1466,1148521271623344298),(1467,11806208975238779568169),(1468,13577348634283650588713),(1469,15772082339),(1470,4686017990757257560120),(1471,84628386437726846977253384),(1472,1585320401457192985),(1473,109962438058089),(1474,119855291048031),(1475,1646694),(1476,14094897809208430493775),(1477,124835942883499305475727394),(1478,13577299093040092782665),(1479,1035951068121260128),(1480,586854307718535750471763902618),(1481,1720444883556589623),(1482,4464607521177330122808),(1483,1720444883825025079),(1484,1153060608599883932),(1485,152287595315230),(1486,1499160),(1487,628931575111686198694438035515),(1488,855786745484386458),(1489,12544222869319833788441),(1490,732891938021731965830582026265),(1491,139101912670389),(1492,93090424349583742737989661),(1493,11363577187812761837597),(1494,96717644530287048760139807),(1495,1071986469458256035),(1496,520009945263114716914831351437450925015064),(1497,7859159753297432559769),(1498,13577366648683770519593),(1499,7464199113597291988908741446844444),(1500,1035933475935215680),(1501,96718751479049958145302553),(1502,9187437918794227794073),(1503,1531272257522278419),(1504,127006546583735),(1505,37783396411918896480059445),(1506,11806488200064876847145),(1507,563009333626552370),(1508,164712784203381060304669810682378391371804),(1509,136902688047273),(1510,140204444229819),(1511,1878046129221296178),(1512,15503573150),(1513,13490208914),(1514,13490380979),(1515,15436079215),(1516,1071986469458690091),(1517,1892424),(1518,1139547610694770881),(1519,1873531533605134386),(1520,216059739791394),(1521,309517654397539374764187361305),(1522,1053965466630742112),(1523,8634085102639039438944),(1524,693273021504083733080027897864),(1525,1035926878865449012),(1526,38388006945228844958187568),(1527,140754199847065),(1528,136904298733749),(1529,229256563482677),(1530,93696436785893249061896230),(1531,8670771448846790983843),(1532,4612231002365173891125),(1533,140202833617079),(1534,210015244525647),(1535,933440038918575794455566622783),(1536,1253430),(1537,140204713033953),(1538,22972025781609006702493714),(1539,51176819464275359883681238952865660946),(1540,11806208975238511067165),(1541,17114833089),(1542,1720444883153936415),(1543,14463967798671240970270),(1544,131403519197352),(1545,140201558532279),(1546,7121298999197572677802),(1547,37781219524965469725827122),(1548,9334921800491271078058),(1549,38388006895682099480059957),(1550,693326214350858766404102070292),(1551,11437553313642615029791),(1552,229256563531835),(1553,37782916629923850497703956),(1554,8120705081),(1555,15496400057672095244341),(1556,4612068860133399478297),(1557,828748653367820424),(1558,871539107354867515033613746204),(1559,136904701313193),(1560,124808261599429),(1561,210015244607550),(1562,9408897926320587399322),(1563,9372022455321329320094),(1564,229256563531829),(1565,176480005398581),(1566,8670825501388973662362),(1567,792374714829109685930913316909),(1568,13577299091390355546160),(1569,111225234156669792634282025),(1570,1531273906991308820),(1571,1139513522209980564),(1572,210472778962622732014591377426),(1573,11806208974138999431207),(1574,3121473),(1575,37782990633099316534091817),(1576,140203504820414),(1577,84628386437737842697740313),(1578,8707921659766834151599),(1579,5152356036068989946092376001282208),(1580,75262569062031781549850772),(1581,8043627195683594125458),(1582,123156108132504),(1583,102266259726501),(1584,104466155389085),(1585,2878034384807786692636),(1586,569510453373624978173438951476),(1587,11437274093764252966950),(1588,8043739782374401204373),(1589,129207784456373),(1590,13020602547),(1591,1148554809680863401),(1592,1153061707843117231),(1593,140204712976577),(1594,140754602696863),(1595,15906349228),(1596,136901614280841),(1597,136904701288617),(1598,954870333856481429),(1599,855787295844245674),(1600,1139515171880214698),(1601,1153058409375260841),(1602,27985420395),(1603,14056711752231344865312),(1604,93091900089109639502118932),(1605,986391685037899923),(1606,126459072594120),(1607,7822248250201748045976),(1608,206716306915401),(1609,1720444883556614191),(1610,8523265061247782371497),(1611,210015244181551),(1612,13577366648683770683437),(1613,136904768413849),(1614,208915598417949),(1615,15436701896),(1616,14093884482799194873911),(1617,12986998773583127879712),(1618,11806407135271382786080),(1619,572025879535271996),(1620,878300893853974677),(1621,9408708772937214533798),(1622,1396151622572638263),(1623,855785096552456355),(1624,7859159751647963676825),(1625,8781713157805590405283),(1626,11476992165),(1627,14056711751131766120489),(1628,140204444549313),(1629,819753550150434983),(1630,1711436585125765173),(1631,7859128224800700661913),(1632,11806479192865622122537),(1633,93090424327065194845323289),(1634,37782916625420250870333460),(1635,1531278305037819924),(1636,1148520721666203814),(1637,11363757335096324431908),(1638,828761849184362517),(1639,11437553315291949621286),(1640,9408708772937415934118),(1641,1958079),(1642,1053911039194439753),(1643,140754603040975),(1644,1153061708111470767),(1645,7010591510958326538409),(1646,1135030266098254021),(1647,96718677692073663307112473),(1648,6490846498365386159343272775655476),(1649,2097407),(1650,138553499222189),(1651,986399381552087186),(1652,864796144299327662),(1653,71335294173757310892351652),(1654,819747495520706613),(1655,11437274092114985525298),(1656,128656686538946),(1657,1062978718233108643),(1658,4686036005156035239995),(1659,8707709976289488437291),(1660,207266330976315),(1661,1148541613997826201),(1662,11806479192865823457325),(1663,13577299093589848760399),(1664,8634112153374935605300),(1665,210015244574782),(1666,140203236245679),(1667,8080547705979137319082),(1668,9187550532427431878822),(1669,14631403723),(1670,1153060608600137909),(1671,1153060608599826522),(1672,71939794188730202729169068),(1673,15101239468),(1674,1148521271623303343),(1675,100066162573461),(1676,1523867),(1677,1715931938416296016),(1678,1044962122311131302),(1679,9335124487216131555484),(1680,58337607587423674300604569),(1681,1445724207110955067),(1682,1067454278904684692),(1683,1135012671898730668),(1684,1135012671898730661),(1685,17181958331),(1686,32342603061363512248295474),(1687,4612231011161266937912),(1688,206716306890825),(1689,8744603467186022228116),(1690,77380587426671405947003028),(1691,1148537764499120311),(1692,1693419987257532469),(1693,873797844854939794),(1694,14698586284),(1695,32946032777861764011687964),(1696,126455112474729),(1697,5131989433243117727418520215707794),(1698,7121285486749557342374),(1699,139102516650171),(1700,264946674347497482404600463388),(1701,539799590273130441112164728978),(1702,11806353092076256960537),(1703,37782510824075525962006553),(1704,1139547610694721729),(1705,139102516650165),(1706,1153060608667197621),(1707,864791194214801465),(1708,136902688039081),(1709,9335110951675620638893),(1710,1396182409099534389),(1711,1693419986049474585),(1712,105563384913977),(1713,6936804533563976556697),(1714,9408974521053384278208),(1715,9408668240540568248486),(1716,97318457376933),(1717,27985420396),(1718,855784546662473897),(1719,1148531166959427742),(1720,116558434312338),(1721,240184850767562451169409597470),(1722,37782990633099316534140969),(1723,1040435979809628329),(1724,8707921669112951423148),(1725,15504007351),(1726,869298094726373530),(1727,113262516986039),(1728,96718677547956825762471968),(1729,954873082366861401),(1730,140203773452471),(1731,58337459986447837324140680),(1732,959374484850278546),(1733,1148531167496429742),(1734,14056698240332883968026),(1735,100065759666233),(1736,140203236253879),(1737,17114652855),(1738,14056711752231277731881),(1739,860287595661549730),(1740,792339660297356392228115152950),(1741,13825851545),(1742,15503573145),(1743,6936804533563641110676),(1744,9335011869184880877721),(1745,15503630515),(1746,140203505017022),(1747,1013430324829692069),(1748,8486511163793929453657),(1749,32946217245302501107204124),(1750,51509674117993261889267651377434443794),(1751,15503605923),(1752,15168135331),(1753,15705358435),(1754,9187325324955051434148),(1755,9187325324955051434147),(1756,128658296529007),(1757,1720503715952058430),(1758,7859182273494592667801),(1759,7121289989799294681252),(1760,918840439138066596),(1761,77078319276469324007071927),(1762,4464607520627506995241),(1763,102265185853589),(1764,918833840860192924),(1765,1144037463138140328),(1766,1062978719843868847),(1767,13872816334623797616744),(1768,1148531167496462510),(1769,16913350765),(1770,9372081033454781202616),(1771,12886278193),(1772,15503679651),(1773,9482747978299647369379),(1774,105565196886077),(1775,1724984222479786092),(1776,1135019818925662394),(1777,12080586809),(1778,123153423212629),(1779,7121267470700773654676),(1780,9334921797192467783828),(1781,986394983572717723),(1782,6936791021115222990996),(1783,140754199961769),(1784,959373385405841557),(1785,100616992211102),(1786,100067638714425),(1787,13020446869),(1788,1121496924677275796),(1789,7637816842660053696670),(1790,11584848046354197815322),(1791,1144042956669296749),(1792,7527140876319328600212),(1793,1035930177400332346),(1794,4787230559942928534560860313845922),(1795,1693419987324641335),(1796,918837140468826260),(1797,1058466322043101370),(1798,25503432812),(1799,139104932602009),(1800,139104932602039),(1801,11806672880635350573111),(1802,5111736730573594571806280740462645),(1803,120410080755868),(1804,873797845123375250),(1805,1908933),(1806,208920095703165),(1807,864793395117137981),(1808,129205636866194),(1809,124257834541218),(1810,208919693000829),(1811,824258248618221716),(1812,824258248953856148),(1813,99517749035165),(1814,9371900854832117121108),(1815,15101288620),(1816,5152286700545276938076911628435538),(1817,9371954898027645567102),(1818,64080005244108909296451736),(1819,1053942376752324662),(1820,140754602680478),(1821,129208120000699),(1822,8707921672961711890605),(1823,1896115510761693288),(1824,8707723493685574607012),(1825,9187347846801680384148),(1826,106392851688461312272801856),(1827,6490925728341436736077993987776564),(1828,105565600006207),(1829,13423386818),(1830,115461049885357062149365854),(1831,945855711513664509613915856992),(1832,102263104725047),(1833,102266796236863),(1834,1720503715952058462),(1835,1720480623255085150),(1836,905329640255955102),(1837,7084387493899240202298),(1838,6678523090535762395284),(1839,15503630499),(1840,6936804533563976687785),(1841,129208120000693),(1842,7084387493899106459752),(1843,207274854793396),(1844,1144045712428351647),(1845,14094348402495188885598),(1846,1720477320760508481),(1848,1720514708115996782),(1849,1062978719843958959),(1850,5030513005693503166717893411012756),(1851,7822284278442500808763),(1852,792345705295389363892958953532),(1853,846777347407683748),(1854,71335294196275858717909156),(1855,7084387463658375430199),(1856,8486367067297953923135),(1857,13020446875),(1858,13577366648683972329520),(1859,7379562422875380580415),(1860,7010587004609114611861),(1861,14094348405790032511035),(1862,1445725306756800571),(1863,1148544362240032958),(1864,115461713797003627358814311),(1865,616558219569349973360910762130),(1866,1058463023441027221),(1867,7084369471804015435835),(1868,628949710769975968588407046270),(1869,124806113853605),(1870,70730646769477212795895867),(1871,70730646787499310638424168),(1872,76775275885572457317597336),(1873,140754200043689),(1874,102266662355071),(1875,139650460450984),(1876,58337681405931764137009301),(1877,76775497467204114939756746),(1878,8707921675710759395486),(1879,105561639608375),(1880,959372836052836505),(1881,127006613586066),(1882,15168135349),(1883,1058450378587398298),(1884,15385080012813586153514),(1885,8486367065098930667583),(1886,12214247475),(1887,39549320100205198233345256197312585897),(1888,15168135315),(1889,8633941017688607113279),(1890,108205576227017358930927714),(1891,14094366420192233250910),(1892,116561655308377),(1893,1008922878186299481),(1894,1720480622986649694),(1895,1697962624849797214),(1896,7527127368819182772372),(1897,9298145414730256597139),(1898,116561655562329),(1899,855786745148760218),(1900,563016480854835260),(1901,1139547610761879745),(1902,7527140881267734954138),(1903,8707921672961711906989),(1904,8634085142771884965977),(1905,14020579443897260810346),(1906,7822239234750920949799),(1907,1008922878185996369),(1909,208919289897025),(1910,986401581649322158),(1911,75262753529472518376931476),(1912,986399381619318955),(1913,579412764798977389192006615194),(1914,117111143284898),(1915,76775497467204114939863235),(1916,623987975572856566946932818075),(1917,8744625990132565426349),(1918,14094348405793723768926),(1919,11585118262331840045098),(1921,1661898088669577319),(1922,38387379751426739206348879),(1923,13490380962),(1924,4686017989107990192216),(1925,4686017989107990192184),(1926,15772082357),(1927,207266330976285),(1928,7707630123940124206880991633326124),(1929,959373384130699413),(1930,113262651236539),(1931,1135027515372822675),(1932,1058459174680486046),(1933,71333560148283137287602345),(1934,14020561429499153981542),(1935,13020446873),(1936,1071985918628880557),(1937,77379554359467530467483801),(1938,71335294173751263377039523),(1939,7822320312739561152576),(1940,842274297536159913),(1941,9298145408133388263586),(1942,1008908583192756275),(1943,96718529974004236287385648),(1944,873802793664045225),(1945,873804443334140073),(1946,1693419987324903497),(1947,128658297020563),(1948,58337349310489194053025928),(1949,954852741670437013),(1950,1860040527677186101),(1951,6936818042713390014618),(1952,846779545692692634),(1954,13490364595),(1955,83571004612693)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39f46e08f250305 0x19540a682451e72 0x34341b585051242 0x53471a47118036) (w 0xdac28089210a0e 0x19540fd47a585d2 0x60c111821d07da 0x3ce46e0828d04ce)) (q (w 0x1414490814d048a 0x1a3a6e0c2e906d6 0x183a71acd0d09f6 0x347c2dd8e6f8936) (w 0x3ba62e8873d047e 0x7d60fa81f1034d 0x3c06282891f0cb5 0x3c9400781cb1915))) (q (q (w 0x3d0e0e5890f048a 0x226a7a4cacd0081 0x20027a5c4e309ba 0x3d367a587fd146a) (w 0x2ea27a7c5070b9d 0x1c4471a4f518c4e 0x1c4601c858d0b1e 0x219c71acf4f1e01)) (q (w 0x34e43e1896514ce 0x1794461868f10f6 0x107c78f4f01917e 0x17441228f251e9f) (w 0x3c04282892106de 0xe427d87111072 0x1a3a388c58f0b1a 0x2d3a3d2cd0d0f4a)))) (q (q (q (w 0x64c5fe86631756 0x18c7a184cd10ce 0x22741b781d90ba2 0xb3c28085051242) (w 0x20e478088031072 0x1c543d689650f4a 0x1f143e587c312de 0x15c438887d30c62)) (q (w 0x13ec45988bf0bca 0x1c462c780391186 0xe446184fb0de5 0x25944fb8c008de7) (w 0x1bcc41c8d390f86 0x230c38888c110f6 0x6c6e046f3917e 0x2046fa8f0a8f4b))) (q (q (w 0x1c4446086f30f4a 0x230c2c7858d0072 0x3c22379c571117e 0x1c4446086f30fa6) (w 0x15c445f88c309f6 0x65447c40398072 0x231a0cac5e90c22 0x1ac00740398072)) (q (w 0x1c467a686308de7 0x2bfa3d2c06f09a1 0x3c644db4b4f8506 0x2dc53e8c8a9757) (w 0xee455c800e94fb 0x21ec55088509a73 0x3bac43d4dc1903e 0xc442df8bd89dd7))))) (q (q (q (q (w 0xcdc3eb872b0922 0x17e22e805e97b3 0x3caa780c47909e9 0x108c2c64f098776) (w 0x15ac6d486309e17 0x23126d4ca25132e 0x36a43ed8f198c9e 0xcbc1f381f502aa)) (q (w 0x51c2d3824503f6 0x3c27a8d3d0392 0x10403f808301e2 0x2a4433a85db0c02) (w 0xf9e2b8841f087e 0xfaa2d3ca910d21 0xf9c3484a91848a 0xe42c7858d1e16))) (q (q (w 0x36a6079867487cf 0x19d21f3c4f707cd 0x169c33a4f2b875e 0x3d0e78585a78072) (w 0x28463bd841f1421 0x3c2c2c6850309fe 0x182c33a43e787ce 0xba40a482949ea7)) (q (w 0x219c52c88391eab 0x13d422b852101b6 0x10404180f1001e 0x193c1978601083e) (w 0x1c42290c7c50fae 0x163a388c5711b36 0x180438886910a42 0x3c2c1f380391e86)))) (q (q (q (w 0x15921f3c8c50b1a 0x1f6c3254521944a 0x22fc2ed8dd30a42 0x36cc78585710b4e) (w 0x2a521f3c8c507ce 0x21ec2598851077e 0x3c2c2b8867510ce 0x12ce01c83e70d02)) (q (w 0x15c402080871cc9 0x1fc6e745a78c02 0x12ca388c041010e 0xf9c3408f0b0b4e) (w 0x1f5c55144b38072 0x237a54ac7c50b4f 0x8641de81a71b4e 0x3d438889a3087e))) (q (q (w 0x15c431982af0072 0x1e4a21fc0390d02 0x176c2b885650b4e 0x36cc45f843f0cea) (w 0x163c2c68681152a 0xf9c78584b30072 0x11743df43e7918a 0x12ce6698670887f)) (q (w 0x12cc01c83e70cd9 0x19d21f3c03907ce 0x11743d745a79b86 0x1ebe2a48b0a8e23) (w 0x1efe0298f0114ed 0x182a53bc68118e9 0x118a54ac03d0076 0xcc441c4aa39bc2)))))) (q (q (q (q (q (w 0x334e0a68e7a9617 0x21426d3c9210cae 0x5347204dc386fe 0x13d42d589210cae) (w 0x3c13480530c5a 0x107c33a8b0119d2 0x39041e045ab9a1a 0x2042d588de9e17)) (q (w 0x15c431886331e9a 0x8ac67b4f438a02 0xcc4797813f0622 0x21ec41c825313e2) (w 0x195432b886719ef 0xdf439587151242 0x1ab43e2866d0cea 0xf9c2c68f430f9e))) (q (q (w 0x369c6864f438072 0xf9c2c68f430b56 0xb2443d45ab8072 0x19ec3364d0d9072) (w 0xf9c01c85ab1b4f 0x385e2d78e168b57 0x18b27a1c565117d 0x141c2c68e1717aa)) (q (w 0x392467b4bd587ce 0x1c5439586ad10ce 0x33de31987c50f9e 0x15c432b8bd511be) (w 0xf9c49085d10b56 0x7fc070895097ab 0x338a4a8c3d507ae 0x1025eac03917aa)))) (q (q (q (w 0x3d365e98e178106 0x17fc2c68bd51602 0x2f5601c85ab0c02 0x2a627abccf3001d) (w 0x17fc3008bd50cf6 0x13ec1f380390b56 0x13d22d5c58f07ce 0x18b451080b90932)) (q (w 0xf9c01e8507045e 0x2e427a4a218b56 0x2e601e800b08b2 0xf04339865719ed) (w 0xf405c8a2111be 0x141c49080390ae2 0x3d433a43c187ce 0x6f459d80aa88b3))) (q (q (w 0x3cf418883130092 0x36cc0e080c51182 0x2a4c3e2872b0f86 0x1f3c356837d07ae) (w 0x118c1fb88390c66 0x195c33980f309ea 0x24842748cf7065e 0x219c282804101be)) (q (w 0x1041df88df10f6 0x16ac01c85710782 0xef433a404987ce 0x12401f8a108157) (w 0x141c28285ab0b1a 0x19ec4e9404987ce 0x1261f380390092 0x19b2062c03d1bf5))))) (q (q (q (q (w 0xf9c01c80490caa 0x116432a8f0a8093 0xe4490866d0cea 0x24841b8814d1cf6) (w 0x369c024858f07ce 0x1c7a024c3e70072 0x127450840df86fe 0x16ac1f385070a0a)) (q (w 0x3632024c0490b1a 0x96419b849106fe 0x12602488c28783 0x18a21f3c67b0ce1) (w 0x346427a43f78d5a 0x18a66dc88c68b57 0x219a339cd011085 0x327c2d5471f84b2))) (q (q (w 0x18b42ad8df691bf 0x2c041318df913a7 0x273e33f89ce9423 0x288640c8d7510e9) (w 0xa4a59dcd1b0c95 0x8a412681ef03e2 0x16bc2d98eef0786 0x16ac7a6817f1bee)) (q (w 0x3d145088b010c5a 0x1644024841f0846 0x2f566fb87b882ff 0x2f542ae8aa31bb5) (w 0x338c316867f0c76 0x3d142d58423083e 0x237a551c0490b22 0x1245518cf78b16)))) (q (q (q (w 0x21c72c887a9547 0x5fc6e98e9d19ea 0x2a8c46385710b22 0x231c2f2804919ee) (w 0x2a8e4628aa310ce 0x34066dc85dd11a9 0x29fa68cce9710cd 0x4dc0fa4d1b85da)) (q (w 0x3636133898f0c5a 0x231a696c2bb1a59 0x120c2ec4ddb8bca 0x3a5e67b80489bf7) (w 0x60a734c03d1cd1 0x2a8c7534e9d8446 0xef42734eef9d2e 0x338c020800f0c76))) (q (q (w 0x2140438423083e 0x139e777804911be 0x346470ace1510dd 0x162c671867f1082) (w 0x12477784e711be 0x2b0451044e79546 0xacc16587f49443 0x139e27388be9547)) (q (w 0x2682028c05100f1 0x1441464ac18d06 0x118a028c1f71a4a 0x16ac20384990a0a) (w 0x5fe74b84e702fe 0x3a9a692c607118d 0x2d8c5dd417f82fe 0x200c1c2899e9777))))))) (q (q (q (q (q (q (w 0x20e4463889d1166 0x5fa74bc87b10ce 0x196a0bfc04919ee 0x14144908ba703ee) (w 0x19dc2598a8499ef 0x1260bf84e70092 0x18fa0bfc99f1005 0xbdc6e544b38092)) (q (w 0x31340c444e785da 0x21f474088051e3a 0x21a446688cf116a 0x3136024863c8313) (w 0x30a2777c2fb1d2d 0xbec3214f0b84a6 0x13c06680789e7b 0x1abe1be86ae9e9b))) (q (q (w 0x2f7a7acc0490c85 0x2a843f84f5b8562 0x1c8c35685c70fea 0x21ec37f87db0fc2) (w 0x2f7c42945c7973e 0x1f5c04082f31526 0x233c7408f1d0312 0x171a0c4c2af119a)) (q (w 0xabc16f82f105e6 0x171c7778ea68b8f 0x231427388b310ce 0x6267ac84e70312) (w 0x21ec41c8f0b1005 0xbec68c44e790ce 0x139c7ac88bf0102 0x346445f44e7913a)))) (q (q (q (w 0x3d6416f82f10b8f 0x12ca273c8c509ce 0x12ce0c484e70cfe 0x203c3f8833d13cd) (w 0x22fc4288b2702b6 0x1f043ed87170e46 0xbe444e88671526 0x12cc15782ed05ee)) (q (w 0x19fc338837d139e 0x626462818909ce 0x12ce15882b50ff1 0x191a273c2df0c7d) (w 0x19f467146478d12 0x231c6ed89c08f83 0x1f0443388bf10f6 0xbdc75049e78312))) (q (q (w 0x191c5f8864505c6 0x1243e089e70d12 0x1fd20c4c8c50312 0x16ea322c7f906fe) (w 0x1eca323ce7318be 0x1ac14747b38e02 0x12cc15d87f293cf 0x346602d8694973f)) (q (w 0x3a062ba8577102d 0x18f2750c0491971 0x6240248eef8cee 0x1a0c3428e969e3b) (w 0x3d6678e8189189a 0x1247ac8f3d1b95 0x62462686831e3a 0x3c761798642989b))))) (q (q (q (q (w 0x1fea7acc6830c79 0x222c4398831133e 0x278c2214e879d0e 0x190c2d58c7908ea) (w 0x1247ac8c4d11be 0x179c47c41898312 0x17a46258566989b 0x17a40ae85669897)) (q (w 0x159e07e853c82bb 0x1adc47c815d0d29 0x7e463b415d8d72 0x31e616c8de898ef) (w 0x2c3a5cfc3cb173d 0x1a044ec4b0f860e 0x956166825493b3 0x19b2166c4830ba9))) (q (q (w 0x99c6db45d58d02 0x34062b08d009b6f 0x34e26f4c2451e71 0x9446774d398c02) (w 0x33161298cc499df 0x314a69bc3b71a6d 0xbc7684c5389ae 0x9e13b80269da3)) (q (w 0x34825c8c2651721 0xbc69a4d218056 0x3ae32c80ea9a6b 0x66a32cc57d12bd) (w 0x994779419b89ca 0x2f66a180bc89cb 0x29b230ec2530c39 0x17e4336495f923e)))) (q (q (q (w 0x350e25b84f094db 0x244a6d0c2ef1b41 0xda469049138aee 0x3ae0758aca86d3) (w 0x2f20cdc5830335 0x9dc30e40bd8012 0x34860438d6e8c3b 0x131a6b7c65d1b95)) (q (w 0x125c3364ef380ca 0x320e2c58c829e73 0x207a7aec5dd1141 0x3d861988f5f9682) (w 0x223a337c3af0cdd 0x24c4014f6395f2 0xbdc5634f6590f6 0x2b1a7b4c6071ecf))) (q (q (w 0x85c0c14ac785e2 0x2ce27b5c1b1035a 0x340eb4b3984b2 0xcac769893b08c6) (w 0x13d423c8af119ca 0x2ae249dc03b016a 0x1994330837d0bb6 0x3dbe6728dfa9edb)) (q (w 0x33946fd83210b71 0x314422e85ff09ea 0x3dc622f85bc8643 0x18040e88d390ab6) (w 0x3dce22f8eec9a73 0x3c227bac58b1e79 0x3adc7bbc03b1ee6 0x2dc61a4f79816a)))))) (q (q (q (q (q (w 0x10461acd3904e6 0x3de269cc9371ef2 0x3df60208f7b8776 0x208a7bfc2330c35) (w 0x3e0654186190bba 0x14f22a0c0fd0a81 0x1d141ed41018202 0x9445fa4f838c36)) (q (w 0x2064162884b1dca 0x3e161dd86709dcb 0xab27c3cc630c3d 0x12b47c34f8984d6) (w 0xe1c11983d89f0f 0x3e2e5d081d68467 0xca2620c5751881 0x1e4450d4f8d89e6))) (q (q (w 0x37fc68085771226 0x236c46a885b1052 0x1ecc0cb4d01910a 0x13d422b835e8f67) (w 0x19a26ffc0b714fa 0x15dc5b64f8f9b72 0x2db645f88c7103e 0x233a7c8c28b0655)) (q (w 0x33544464d019a02 0x335645f88b3118a 0x2afa7c9c3b7195d 0x23042bb823b0bba) (w 0x22fc43d881f118a 0x3e5e012864e9f2b 0x286a7c6cf8d1c79 0x195452d4f998f5a)))) (q (q (q (w 0x296e1388273001e 0x2a0457f855d0891 0x296c3164f9b84d6 0x195c53e4a5b9c6a) (w 0x231452d8e35121a 0x19247b78ef6921b 0x2bc47b78f4894b7 0x24ee05b89871276)) (q (w 0x243271ac58b0c79 0x9cc49d4a5b94b6 0x296c6d8800e9277 0x24ee48686491276) (w 0x15740078af114f9 0x2434324893b0ab6 0x24ee6ff800e921b 0x994580862d15fe))) (q (q (w 0x2d4427a490d921a 0x3b0a53ec40714b7 0x3e3c75d8f8f158a 0x8fc18f8ebe958b) (w 0x24844af865509ea 0x10a403f80410a0a 0x18b4138800f080e 0xbec321808117de)) (q (w 0xfc1e3832492bf 0x2bc6218807f0cae 0x2bc24fcc2b113f1 0x1024315855f0276) (w 0x2045f7851b12be 0x243417d86430b16 0xac415c880e92bf 0x257c0408b6c95e3))))) (q (q (q (q (w 0x289c331495f921a 0x289e45f88c1141e 0x289a507ca37141d 0x10240078caf06fa) (w 0xecc66d4a379b72 0x28dc4634cdb84d6 0x243417286430ae2 0xa9c1924a379502)) (q (w 0x164431e86430cae 0x7c41264dff84d6 0x35fc49c8325049b 0x4dc09d8dff0846) (w 0x2a041358409001e 0x28de486851b146e 0x22427a803d19e1 0x28dc6ffca7d16a2))) (q (q (w 0x289a4afc90d12be 0x2144446838b0aea 0x289e6dc88bf10f6 0x257e4868f3712bd) (w 0x5d4192824d0451 0x21c6bf8041039a 0x320c1358f070846 0x257c346851b19aa)) (q (w 0x1a3471a4175921a 0x24344af8cd50453 0x257e67884f4849b 0x9345b64a3796a2) (w 0x223a0bac90d02ea 0x93674088210b02 0x190a0bac1750311 0x20ca486c2df0b22)))) (q (q (q (w 0x217a641c87513f2 0xaec4254cf19d0e 0x512740c8750ffa 0x130c13e41458dde) (w 0x20dc19880928987 0x219444d88791002 0xa7c4848e7e8127 0x39fe7ba8e968ddf)) (q (w 0x296a614c2511851 0x13843fe4a5b993e 0x135c3fd4e8789a6 0x28da743ce87110e) (w 0x104a51bca7d0846 0x20e253ec0290ea2 0x30a642888031852 0x21ea590c2711641))) (q (q (w 0x24ec3164c299852 0x1c9c517493b9602 0x3d347c8472782b6 0xb7c6478df9196a) (w 0x3c1a647c2650102 0x3cfc1954ebf9642 0x24ee132893a9d87 0x220c4138aa110b1)) (q (w 0x56c40a4f3f90de 0x3e3e204800e9e93 0x3e240428a81026e 0x3e260ba83a105c6) (w 0x10277bc4091ded 0xe941d18f91930e 0x3c78b80b71f3b 0x3bde0ba8f6f1dee)))))))) (q (q (q (q (q (q (q (w 0x2f7459e8f371bfd 0x37fe7c481750d0a 0x3bde6ff8b211ded 0x3c78b83a31da5) (w 0x3e7e211841f1642 0x37fe6ff8ef719a9 0x18b41f481371271 0x73413883250c82)) (q (w 0x10428d800f0746 0x1fc211841f0f7e 0x3e240ba8a3705f2 0x17620bacdff1dee) (w 0x6221f4c02d0056 0x3e1449e417582ea 0x1efe33b8a850ce2 0x2a52190c32119a9))) (q (q (w 0xf449783bb1ef2 0x10461a8cd49bff 0x5d40c487bf1bfe 0x5d40c487bf0642) (w 0x7431d84428643 0x1efe0408d591992 0x3dd466acdd31f29 0x337419787bf0112)) (q (w 0x235c00782711a2a 0xee461a86751e2e 0x19dc2498dff0082 0xc84211841f19c6) (w 0x5d60ba8189179a 0xc8601d803d1ee5 0x124e12882b11f2d 0x3c5c27a845d1afd)))) (q (q (q (w 0x2bfc590800f016e 0x377c33147bf84d6 0x330e1288cc291af 0x2fbc66ec5910c79) (w 0x3bde12889569bbf 0x3de6192832f19a9 0x374c6dc88d71189 0x341e6838ec29f0b)) (q (w 0x1f9c3eb8a611dc5 0x1a0c4624ee39b76 0x3e562bb8a1a9f13 0xc927d0c5490b3d) (w 0x3abc46b4fa3842a 0x16fc2ed88c5118e 0x2144204890f0b7a 0x13ec59087bf001e))) (q (q (w 0x13d405b8e2f1de2 0x235e0ba8189193e 0x2a041728caf1f1d 0x231c7578ee29f4b) (w 0x3de2757c851118a 0x2dc7178ef11f4a 0x3abc1358c9f09ea 0x5d40c484fb11ae)) (q (w 0x231477188c69d5f 0x13ec46b8eaf06fa 0x330c40148d782ea 0xcbc39087151d5f) (w 0x9441be8ec3053e 0x2dc03d8ed30966 0x3c4288f1704e6 0x3be23dfcb210f7e))))) (q (q (q (q (w 0x24e4192832d03e2 0x3e146804ed384e2 0xdf41d980891eea 0x4dc1c980411da6) (w 0x3c138862d0276 0x107c3df851b1e6e 0x227441c88d70846 0x146e0ba818909f6)) (q (w 0xd7c05b8e191d25 0x13e427e8e2f09ea 0x5d40c48265193e 0x323c49d8b6c8f7f) (w 0x18b420487bf1326 0x146e0c4851b04ca 0x23ec52d8f9f146d 0x13ec28d8689167a))) (q (q (w 0x336a0c4c1750312 0x18c401451b85ca 0x5d43e081888f7f 0x62624e856e82eb) (w 0x141c2e781cb1f19 0x235e282891f1242 0x24ee46085df118d 0x2c225f2cbe51179)) (q (w 0x3af441c4c8f94be 0x18b413889da9a03 0x386275ecb091c33 0x235e28288d714be) (w 0x141446b8555191d 0x3af246bc175085e 0x235e0ba88d71e2e 0x2612647cac3001d)))) (q (q (q (w 0x101c27a4e198d0a 0x3b04007862d063e 0x15ba46bc8d71b62 0x118a49ec9a3127a) (w 0x13d46d8c479080e 0x22145bb88289d83 0x297e7808a5e9da7 0x24f2771c1c70655)) (q (w 0xb45774ef181ea 0x297e05b8a5e95df 0x3be602080b512bd 0x5d2780ca5f1611) (w 0x15547808f17885e 0x3a46bc17511ae 0x85c2b74f0194be 0x3e2c1964f798436))) (q (q (w 0x293652686609f0b 0x34127c5c72313f1 0x1ea45414f8d8772 0x3e9617987b69f3f) (w 0x2e627a80d10171 0x1ee27d3c45f19cd 0x347455b4aa5954a 0x10fa55bc17305ca)) (q (w 0x19fc63a443f8bf6 0x3a865e68ea098eb 0x3a846388c750081 0x19fc75089a90cfe) (w 0x9ee1a3827a9d43 0x89e33682270ce1 0x3ca23c8c7911885 0x38e43384fa985e2)))))) (q (q (q (q (q (w 0x38527d5c03d1c73 0x24da70ac8410b8e 0x32247234fad8bfe 0x1f6c3f087170d5a) (w 0x9ec7234c899526 0x1f6c3f087170d5a 0x386c321427b9526 0x13427d7c2f311da)) (q (w 0x3ece0078fb180da 0x2c006827515fd 0x47c022895084eb 0x360477f89b90206) (w 0x219c7238dc3068e 0x322413d87290d5a 0x264c70e87d50fc2 0x165432182af0b8e))) (q (q (w 0x764462887b1166 0x13a446f8a371a7a 0x338c33b867d1d42 0x3ebc70a427b8092) (w 0xbec6718ea10cee 0x9ee13d80490c86 0x261a2e3c5dd1579 0x3c240078041016e)) (q (w 0x9447f40b7986a 0x26e601e8f7692a3 0x17a08cc0d70231 0x2dc020855b0bfe) (w 0x2de59089b9186a 0x17c27a855b1bd5 0x335202fc5ff08ba 0x3ebc7ba89b99bba)))) (q (q (q (w 0x32262008e4a957b 0x215425683470b8d 0x171e42788491056 0x23fc12882b10049) (w 0x962e38839068e 0x20ec249c3470925 0x2cea012c02510a6 0x21cc43f84ad0bba)) (q (w 0x374c012887d10f2 0x2c8402f8040804b 0x2ca401245c7986a 0x322426880570136) (w 0x19f47508a5b1f5e 0x338c33b8dff0b8e 0x2af451b402584f6 0x3a846ff85c7004a))) (q (q (w 0x231413d8ce30cee 0x1fc2012cce30cee 0x26e4462427b858a 0x2a042048e8e8b8f) (w 0x19f601288df076e 0x34845bd8b6b0b8d 0x108c7838d591826 0x338c33b80250cfa)) (q (w 0x9b46d740259d42 0x9441a389508b8f 0x19d40798ec08cfb 0x2af6082880292a3) (w 0x38241ae81e90655 0x1bc5844b2984ca 0x212433e88309a43 0x385608183d69b87))))) (q (q (q (q (w 0x391e427867d106d 0x2c1e3168daf160d 0x3a141c28300de 0x30d4139805f1ee6) (w 0x3c0401289271642 0x94216842f1bb2 0x257c016877a84e7 0x3e7a231c5ab08c6)) (q (w 0x20b440784ad17b2 0x2bc433e8e471b86 0x23142b8887b10a2 0x16fc010809f00ae) (w 0x4640448d090c76 0xaac4d1893d039e 0x154007837d01ea 0x249c6d2824f18da))) (q (q (w 0x9cc23185550bf2 0x10bc2168ce30cee 0x109c0128ea10f82 0x43453a4025804a) (w 0x20dc50388308233 0x9ce1608850839f 0xebc34842ab903e 0x1814682867d8cda)) (q (w 0x20b601e89508ef7 0x1a424a8c57d1119 0x1404388877b152e 0x36942aa80251a7a) (w 0x2a22388c5f90cda 0x276a4afc0250a02 0x25041dd80b51dae 0x257c3018a5f1a7a)))) (q (q (q (w 0x1dea53ac4f71283 0x13dc01280410a02 0x118a54bc42f105a 0x29d454b8603085a) (w 0x3e344978bd094eb 0x29d427b8710952f 0x1f143eb864c94eb 0x73449b83248c9b)) (q (w 0xa52684c2710082 0x3f46314dc380e6 0x9ac5558b749bb3 0x391e2ee88be9557) (w 0x18c22bcc5791119 0x23746e98ea191ee 0x1a446ff8e389d83 0x237c2808a75004a))) (q (q (w 0x26c7544e3994ea 0x1004020824109a2 0x3b0457d8e8f093a 0xd5c33a8dff118a) (w 0x140469e8a75074e 0x29d446f8e39004a 0x12b42ee86189bff 0x37fc01288c28c33)) (q (w 0x38e61978d089bff 0x37fa6d4ca951b51 0x19ec5a14dff89ee 0x18042808d649d1f) (w 0x3caa6b2c0251bfe 0x35966b28dff0c02 0x14044af85ff1ef9 0x29d446f8d651bfe))))))) (q (q (q (q (q (q (w 0x117449f805e92bf 0x16bc059405f8bfe 0x317c72e40b3801e 0x3c2dc8b1100de) (w 0x2ebc01f845d0172 0x16be27b895e8173 0x2f4a4afc13b0c59 0x1f6c329832f1a12)) (q (w 0xec6e988c51c7e 0x140401288dd007e 0x8947444b118b5e 0xee458885a704d6) (w 0x25040368501004a 0x14043058a8880db 0x1b42d78423004a 0x3622036c4d11282))) (q (q (w 0x1b60368a751e6e 0x2a2454586031dd9 0x194a2d3c0251f1a 0x297c3ed800f1c72) (w 0x194e01f803b1c7e 0x4dc34881c71555 0xedc31686710abe 0x108c77c494184d6)) (q (w 0x23744a088c50ca6 0x9403684150b4e 0x14046e98d3d0b5e 0xeec05a8ba080db) (w 0x9403688c28b4f 0x194e1dc81c280db 0x194c2d388f50b5d 0x1b41328d3d06ba)))) (q (q (q (w 0x12646d8406d8b56 0x1b627b806d0b4f 0x16bc26880990885 0x19f433a49418092) (w 0x9452fc6010cfb 0x3df253ac06d0a02 0x339a545c06d00be 0x2502555c03d08ba)) (q (w 0x13fc5458aab096a 0x29d403687110a02 0x108c70b49419b12 0x250653a85af1282) (w 0x1b42d7841f1c41 0x31dc6994a8b9282 0x25043d28a8a9623 0x1c46388806c8f4b))) (q (q (w 0x944a0ca5f0081 0xc0252fc50100da 0x51c0d581ad048a 0xc0603f8a5e8357) (w 0x4d40d58e671655 0x230c180862d087a 0x1242ae8b7b1a7a 0x140452f8f7b001e)) (q (w 0x1c4446e841500da 0x4d601285af0f4a 0x1b409a805f1555 0x375c3d1887a80bf) (w 0x4d64598803103e 0x140421180831281 0x17c03685af004a 0x1e9420a8e21004b))))) (q (q (q (q (w 0x21b202fc06d0b5e 0x6ae2ec81f903ee 0x1042ff80b91a79 0x2dc0d58a750106) (w 0x1064012805f0a02 0x9603685af0f4a 0x9202fc0f10081 0xee476b402589ee)) (q (w 0x2de10e832480db 0x13d205cca431c39 0xc0605a81ab8b4e 0x18ca21ec1d716e9) (w 0x155449e45a79a82 0x16be01d803f1b4a 0x1c462b9857d111d 0x2fe23d1c0251139))) (q (q (w 0x3541bc47a58592 0xfcc1ac894903f2 0x19ec33740d587da 0xfce19b8cb686f3) (w 0x2c4a0c40719cd 0x297e19986b89487 0x318c35c833307a9 0x2a2e5c68f8694eb)) (q (w 0x22d2472c2bd11c9 0xaf443d4aab8ae6 0x18d45e9c851175f 0x32de7c688be97f3) (w 0x1e5c2b98db30ac9 0x2274519ca330f96 0x32dc33a85db1f1a 0x22cc1dc8025186a)))) (q (q (q (w 0xfc5218462986b 0x30d465bc03b1487 0x1f2c3cb8a3e99cf 0x3b2c20f84629a13) (w 0x28fc45f4d33804a 0x87c2838d1e9acb 0x339c3008d050aaa 0xec7d3800e9b63)) (q (w 0x388661a88669bff 0x18cc3e189050f61 0x18b4580824f11c2 0xdf405583790aba) (w 0x28323d8c6010cea 0x21f44298e39857a 0x213c71c88789c7f 0x445bf87f49c73))) (q (q (w 0x2482008c44300f6 0x425bfcba71e36 0x1b743e18905141a 0x2392008c6310f9a) (w 0x4600888e116fe 0x20545bf88e1053d 0x444238259046a 0x1f0c4828e3f1c72)) (q (w 0x2002008c0490c62 0x4426e84d500f6 0x11d422b89e311be 0x1ec46ff865518aa) (w 0x1e8c10f866d004a 0x237433a837d0432 0xde430080ab1b62 0x467108c3519ce)))))) (q (q (q (q (q (w 0x22844718d0911d5 0x298445b4379913e 0x1f143eb8a331176 0x34cc1bc88bf11d6) (w 0x19f42ed877b007e 0xde60088025186a 0x11d64a0803f08c5 0xde430080110cf9)) (q (w 0xde66f2889c8023 0x290a008c0111185 0x44012803b11ae 0x15547b78dcc8cfb) (w 0x34143028a850cfa 0x46012801102ea 0x207a33ec9511185 0x104448a477b95ee))) (q (q (w 0x15640b681888f47 0x1ec608287fa8313 0x8de2e282370c35 0x65a450c5e31229) (w 0x302453a4197827e 0x8e42e2861a91cb 0x25460f481d69283 0x16e24f1c5590f71)) (q (w 0x117449086550396 0x102506c5ff0cda 0x362c6d24a338022 0x94c1ba830e9487) (w 0x1f1439588671072 0x371c62f8292861f 0x195427a85b90cae 0x19b4705822f007a)))) (q (q (q (w 0x369c22e8675018a 0x4cc0bd40c58bfe 0x44180804082f7 0x243c6e88c8e94eb) (w 0x17440e583631916 0x10b4305490f9242 0x29d423180110cea 0x118e008804101ea)) (q (w 0x118c02080f51b49 0x243c46f4a758022 0x2bde53a84630022 0x20e443d8e4902fd) (w 0x5fe54988670126 0x2ce6358b010165 0x1f1438a817f1139 0x107c03f80b31b9e))) (q (q (w 0x44487804115ee 0x2374012867507ce 0x1040438a7508c6 0x239447c40b38022) (w 0x10407a80b282ff 0x3d44ca40b38022 0xf9e00880410166 0x23966728dfb1af1)) (q (w 0x200c2cb8d19098d 0x219c311854b0a9a 0x1e5c4b78565118a 0x1f143eb88bf0f96) (w 0x176c46e889d0c62 0xf9c1d8807f0cea 0x440208f7b14ea 0x2ce23180250166))))) (q (q (q (q (w 0x3d2c3fe84d51001 0x104012807f0166 0x320c42540b38022 0xf9e21780b28763) (w 0x1f2c3cb8d651181 0x94765863108c7 0x2cc21183e711ba 0x243e24e86f487cf)) (q (w 0x23740d9830f0c61 0x108c21785b91d96 0x28432a837d018a 0x261c6288a0d1b4e) (w 0xf9c2ff845d19ae 0x3160598011004a 0x314059849d1511 0x33946fd8d10861f))) (q (q (w 0x31401283e708ba 0x2cc187849d0cea 0x3163c88a2e8167 0x3e5a059c0b31185) (w 0x26a4519430f856a 0x9405981750cee 0x2cc33b867101ea 0x5d40088bd087cf)) (q (w 0x23123c8c0250166 0x21ec6e988510782 0x261e7158e928783 0x284a506ca211149) (w 0x2840d54a138b0e 0x31d446b88670782 0x94059879107ce 0x5d43c8882d1b0a)))) (q (q (q (w 0x10fa1e0c0250166 0x15545218aed0906 0xf9c46b801119d2 0x17e4336867f1b4a) (w 0x2cc01281750782 0x4433c88c48023 0x15cc6848e068167 0x234c42c88cd1106)) (q (w 0x265c46e8e068783 0x214c43e8a610fb6 0x1a0433c8f8d0782 0x32143c943e78022) (w 0xf9c2b98a3f087f 0x1a0433c8f8d0782 0x258470343c18022 0x15cc6d983e78aca))) (q (q (w 0xf0442a887f1192 0xee47c686750bb6 0xee665b80110d02 0x1f6c4cb88dd0c65) (w 0x193447843c194c2 0xabc46283c11192 0x2dd419782251992 0xef468280ab0442)) (q (w 0x11d400886790772 0x230c01d83b9010a 0x13ec00843b9844e 0xb5c3fc43c1918a) (w 0x10946094475902a 0x238c70344259aee 0x15cc51f464d9096 0x265c3268d31111e))))))))) (q (q (q (q (q (q (q (q (w 0x108c53087db144a 0x243c21783c1004a 0xee40d580b50082 0x21d426c8a648c9b) (w 0x104211864d10e6 0xf041dc8025016a 0x960d580110d02 0x17e0d5842f00bd)) (q (w 0x36a4020842311bd 0xee401281ab00be 0xedc33840259182 0xf0653b804080bf) (w 0x941dc8a9b0ce1 0x9646180251f56 0x381c0aa85710add 0x2f6439087c5153e))) (q (q (w 0xdf42aa85f910ce 0x1c7c15e80b31b4a 0x1a0433c8d3910f6 0x2ce01288510022) (w 0xee643485731cc9 0x23c406fc25901bd 0x193615e88cd10de 0x1a0433c8d390772)) (q (w 0x23450143b98022 0xaf432683b904b2 0x23600886791a72 0x355c0d4807b1a75) (w 0x21ea0d4c2af11c2 0x2360088681011a 0xee603f8cf91b9d 0x1f146cc81a911e1)))) (q (q (q (w 0x268c10c8c210e82 0x104300867506fa 0x214c19b85730772 0x23442c8847108a) (w 0x34e402485ab08be 0x2cc00886810cf2 0x1804055408d804a 0x9404689d70167)) (q (w 0x13d47908dea811b 0x17fc008893f1c5e 0x23422e85ab08ba 0x89c54d408d804a) (w 0x23466b808d0ce2 0x2022012c8c3004a 0x35d440f408d8576 0x1f0401241a990f6))) (q (q (w 0x265c59940118022 0x231a012c7e9057a 0x38c14f42278022 0xe2c4b48e068773) (w 0x218c29288648b57 0x20aa326c5010a16 0xf5238fc845197a 0x1e461a3823b1876)) (q (w 0x2ea411989fb1859 0x149c38e86ad0f06 0x38c44b8876d12de 0x14cc0828ba309ae) (w 0x944442880d114e 0x143c5d3471d9086 0x1a0c422c65b105b 0xdac342865a90df))))) (q (q (q (q (w 0x56c37d8a2e91a7 0xbcc61546fb8572 0x32448548df80ea 0x5ac0d648e1808e) (w 0x367c01841ad8292 0x90c0d7490b9292 0x4401c417182e2 0x5246c388f48073)) (q (w 0xbd400d841f001e 0x1462121c07f00f6 0x5347b5490f8906 0x268e25b88aa92c3) (w 0x2ada501c93b1ce1 0x2ef2510c5550b0e 0x161c31f4a338cae 0x299663b8d549487))) (q (q (w 0x2ab253ac5510eb9 0x1a0c53bc65b06c6 0x22cc25b87649513 0x200254fc8391156) (w 0x2bb6743888b09b6 0x2bcc7698f751019 0x2ab257bc8850662 0x1346c44b758ba2)) (q (w 0x144c20d4b7f89a2 0x26d25dec0890016 0x2dfc5de89b5807a 0x161c17882e5177b) (w 0x38d431e864117de 0x30b6289843a97b3 0x216a61ace610061 0x233c46a878f1a5a)))) (q (q (q (w 0x2e044474c3b910a 0x28943c48565116a 0x31562e987e90fda 0x159445685251169) (w 0x193455a87e9144a 0x30ee61d8db918aa 0x201c62acb0f141d 0x30ec40688050fee)) (q (w 0x60c0d38ee91b66 0x1a1433b89df0076 0x14043e485710d06 0x39ec00f8d8d1f52) (w 0x3984127862b029a 0x2dfc5ec863b0cae 0x30b455785870b16 0x30b613a8f56849f))) (q (q (w 0x30ee3308a670c99 0x3aec41d89f910a5 0x1fa43918a250aca 0x315443e4c3b9876) (w 0x30ea62ac85d10fe 0x30b46dc8c551b66 0x19dc2b88685118e 0x3b8a616c655193e)) (q (w 0xe2c4284c3b84e2 0x33cc7c78e3c98ab 0x317c51388c698bf 0x10ec7d88655185a) (w 0xbc33b8685193e 0x93c6d08081155e 0x93e5ec858b0b0e 0x1e3c677899915ed)))))) (q (q (q (q (q (w 0x22f4421885b10e2 0x1bbc428443b910a 0x2ad432649999526 0x1c8c3f48efd144f) (w 0x157c59285db1332 0x19545d0862d0876 0x2404180550082 0x108c33b86830d0a)) (q (w 0x1fa45138ac495ef 0x10ec6dc89990e46 0x195c32a8cf31876 0x19dc3418685001e) (w 0xf0a21dcb51177a 0x10457b86571d86 0xc421d808300aa 0x2d4420a86850cee))) (q (q (w 0x2ef420c8d0b0846 0x2ad472d86628107 0x2f6428a80828787 0x25b432182e5055e) (w 0x20e280824f1e7a 0x2dfa21dcec3078d 0x93c4b68f3d0106 0x1d0c39186ee8107)) (q (w 0x26662928b808ddf 0x10b402a841b1b11 0x30c477a40558c5a 0x144c02a85570ab2) (w 0x3cf44b68083084e 0xb420d4055849e 0x1346c480770802 0x1de64484d0805b)))) (q (q (q (w 0x1494426402d805a 0x3e2c3f44083909e 0x34fa127c9bf0716 0x192c327846b0186) (w 0x2e8406c8326909b 0x289e0b78caa81b3 0x2ad60ad85e70ad5 0xf0e39187e90785)) (q (w 0x1e3e3c78b0f1cb5 0x2a9257bc06f1d65 0x32823dcc7b9009a 0x155475a49a5934a) (w 0x297e19a8a5e954b 0x388a587c1bb0621 0xac28e4bbd95fe 0x30b600888aa97b3))) (q (q (w 0xbcc4014c5f918e 0x1d4e3a9843698d7 0x4142a18c758f0a 0x320e2ba84ad0026) (w 0x321608180c307b5 0x253c246c48d08a1 0x322600180451a86 0xc2645c2e91e51)) (q (w 0x156c23f84031dbe 0x18ca647cc7701ba 0x1a247b349839306 0x297652e8a349957) (w 0x29be2f28a6f11d5 0x2ada65bcd231645 0x32f62c382631af6 0x1ee2664c5251459))))) (q (q (q (q (w 0xbb40bccb6b02f2 0x1842634ce584c6 0x4c63a8b8099cf 0x200c40f84ad0a4a) (w 0x284c4ea888d118e 0x31d64e28b451d0e 0x1d92674c3c5121d 0x235c44484b70a4a)) (q (w 0x130429987fb19e2 0x33c644b883110e6 0x2e8c679c9af13d1 0x4433b8889112a) (w 0x21cc41887fb19e2 0x33e615e8b3299e3 0x341634d854d0eb9 0x1e52688c47f09a1))) (q (q (w 0x198c4ab87e90c4a 0x12dc4b8479582b6 0x29de5ba8a7692e3 0x2112124c1f30491) (w 0x197c11a48458cf2 0x189c311857b145e 0x15ee2f9856a846b 0x17ce160815b199d)) (q (w 0x2d825bac3710cb5 0x13842a14b618a4a 0x335c54c4ccf820a 0xa3268cc67f0cde) (w 0x352c6404d2d996a 0x34e633b88c69a67 0x34ce13283611a65 0x156c03f80bb09c9)))) (q (q (q (w 0x235c00782650c5a 0xa3c0358071094e 0x32d269dc26505e6 0x7a469d4d4b985e) (w 0x235c0388d33025a 0xa3c035828d094e 0x129e132836105e6 0x261c06d812d18b1)) (q (w 0x316c0f68aaf0062 0xd8432d848304ca 0xac06d8c589a77 0x2e440278d349aab) (w 0x246aa8b990062 0xd8432d848304ca 0x35e628088d69a6b 0x316269acd351a76))) (q (q (w 0x4b40f48d5500f2 0x155c5b64079930e 0xa3400782df0c5a 0x3ea40e581e9038e) (w 0x35e462d8079155e 0x1a14253826506c2 0xa3a03ccd350cee 0x14c19544a785be)) (q (w 0xd844368055196a 0x1462029c07904ca 0xd8462c802f0056 0x2469a868304ca) (w 0x1e40268d7900f2 0x1e601f83c6809b 0x25ca026c0530099 0x3d9444e405385da))))))) (q (q (q (q (q (q (w 0x14445cc486d8662 0x316e2568b3a930f 0x199269ac5870c0d 0x2f1a108c6610422) (w 0x8442504d3b896e 0x2c0a250c52515b2 0x79c123497592ea 0x31c63408c709aab)) (q (w 0x26b46bdc42713a9 0x1a1c1b783ee935b 0x2c6c4a48c349b0b 0xc5c6bb4c3585d2) (w 0x36266c786349b0f 0x3d546c5c26913b5 0x36226c6c2e9051e 0x155c6fb4d998fa6))) (q (q (w 0xba44c789cd0c5a 0xba44c78d8b06d6 0x2145834d8b86d6 0x1f0c4b28a02960f) (w 0x2f065e08d769b4f 0xf2607783c91279 0xc926d8c67d0c61 0x3b9c29d4dc7874a)) (q (w 0x3c1338a6a9ba3 0xba46c6806b085a 0x231c5c288b280d7 0x2c0e2928b0294d7) (w 0x202445184db1125 0x53a6c1c4271b06 0x375c30f4d8d83ee 0x5dc58a856e9bff)))) (q (q (q (w 0x152c0ac41778ab2 0x1c1e383864a82b3 0xe5e2fa83970cc5 0x312258ac1d31e81) (w 0x13140cf806100b6 0x312625b84db188a 0x3112069c0d3022d 0x21c24d7c64b135e)) (q (w 0x221442d88291542 0x2bfc0074871919e 0x14ac25d4085810a 0x3bec06880308977) (w 0x14945254e0b864e 0x28b47b188049c43 0x1fb43b387891746 0x233c29286650fd2))) (q (q (w 0x388e45a88ad1076 0x200c46b8e0f0a2d 0x1d9c5d188389c57 0x1fa433288c69c5f) (w 0x2b441be83a71c5e 0x1a14565848306b6 0x38ac46b8517009a 0x2b441d38a6b113a)) (q (w 0x1a14565848306b6 0x38ae45988d70a2e 0x1eb46208bcb1111 0x29ac2f286650fd6) (w 0x388c71588b11152 0xe9c06b83f50456 0x2b444c2851906fa 0xd6c56586850906))))) (q (q (q (q (w 0x145c026889d05ee 0x235c535488991ae 0x2b4629288b29153 0x20c4711c4ad199d) (w 0x38ae3f98837105e 0x2a3a454cd2b1151 0xf1432d4d2b9352 0x1e0c3b28e449c5f)) (q (w 0x21ea3b2cb5f12de 0x13454fc803153e 0x2fbc44e88a91112 0xf1a454c8d70a2e) (w 0x38c6195832501e6 0x223239ac26b0e69 0x38fe3c48e39945a 0x9ac0424e458fda))) (q (q (w 0x391472a8efd1eda 0x3dd46178a6b118e 0x22a433b888905f6 0x396e44e88d70a2e) (w 0xb947118bcb19e1 0x1c744b7885b0f06 0x203425b82c71746 0x2a7a38ec8851162)) (q (w 0x396c33b871d170a 0x13444488a9113a 0x1c7645988d70a2e 0x20c47ba8a1d0fe5) (w 0x1cd441548b1945a 0x1e043a48965137e 0x12dc29288b10f06 0x20dc41a882f1086)))) (q (q (q (w 0x19dc32b871d1066 0x145c02688891152 0x2d9c45f451791ae 0x193a39ac88d0e3b) (w 0x1d9c3eb8c45199a 0x261a41ac7850f06 0x374444d482d905a 0xece1d98c3c9113)) (q (w 0xcaa454ca111a2d 0x274c14948b196a2 0xb7c4588cb503a6 0x3cc45448b184ca) (w 0xa3c65a83250656 0x22a613288b1051a 0x16dc2de847b08c1 0x16dc24d85ba88f7))) (q (q (w 0x274e132832a9163 0x246a03cc03d00f1 0x4e66838ec30272 0x3cf20ccc1991c45) (w 0x1f8c533491b8b0e 0x2b1c4b54a9f9886 0x91a61ec0db05da 0x8661f783f50432)) (q (w 0x167a1f7c2f31ac5 0x16046214ccd8b7e 0x33c67a6828e9887 0x341e03882dd051d) (w 0x21ca5b2cb650cb5 0x1c461547b18f62 0x335c66c8a8c9857 0x261c63b886e951b)))))) (q (q (q (q (q (w 0x2e642e88c3c90df 0x234e342836b11a6 0x196a4c3c3731c5d 0x2c7c29d490f921e) (w 0x170c0bf4b1f8a7a 0x1eb43a18a0713ea 0x5fe1bf87250e46 0x66608282bb0331)) (q (w 0xffa355c6ab1c45 0xffe1c28b6116c6 0xe041c183331ae5 0x9ac7d182468707) (w 0x91c0f38324848f 0x382a0f3c26b07d6 0x11f2123c48318ee 0x33469940d781ae))) (q (q (w 0xd84623832b009e 0x16040e749f584ca 0xa3a0e7c23b1062 0x12dc44e4b6385e2) (w 0x227a61ec8ab1733 0x2d9266cc8ad096e 0x3522554c65b1552 0x19dc695444d889a)) (q (w 0x22d45af883a96cb 0x34e471a4d49900a 0x2e7c259882e9a73 0x1b063d686c08967) (w 0x22525cfcce91551 0x220c40588bb1c46 0x21e45af87f89017 0x2d743f8489590ea)))) (q (q (q (w 0x8c7c04af395e6 0xb4440740239f2a 0xb1c40a4d63905e 0x1fca165cd630596) (w 0x9ee16587f904f6 0xb2e2e5834917d9 0x1b665f489250db1 0x11f2492ce911199)) (q (w 0x1982087c03d021e 0x2d7c40146298c52 0x2fb61ca8c1a97d3 0x10e611887a30871) (w 0x42260dc67714d9 0xf64604852f0bda 0x1ab44df89910cc6 0xe2c3ea87e112ca))) (q (q (w 0x2fac1c587948213 0x1584417880f1086 0x210e2f289fe8f2b 0x20f20c0c2230301) (w 0x290a111c80f0c12 0x101c57e49bf85f6 0x290e46b8dca93ff 0x1ab409a4afd8022)) (q (w 0x3026636862c97d7 0x3a5a477c2f111dd 0x358e008850111ae 0x207a6b9c2e5185d) (w 0x21ec459893b153e 0x5d254fc88d13aa 0x382e2808dd1884e 0x235c7d28f751b95))))) (q (q (q (q (w 0x38be28081750022 0x310a54fca9f10cd 0x217c2ef8c330fc6 0x21ac432885d1026) (w 0x235c54f82269027 0x44098e32844f 0x21763a28c429027 0xbcc409c78f1025)) (q (w 0x235c17c82fb05ce 0x13ec71780110a02 0x28f4103831090d7 0x1f9c39587170662) (w 0x30cc3f4872318ce 0x219c3c7885110f6 0x444608a931072 0x235c4098185118e))) (q (q (w 0x14040ba85610022 0x81e04084fb1c5e 0x21ac4c78a6913b5 0x81c1b8850102ea) (w 0x279c58448139242 0x81c1b888130c56 0x21ac490850102ea 0x3172103c86b12e6)) (q (w 0x3be1fa83ed01de 0x14040ba898515f9 0x3bc17684fb0d0a 0x3b6c342836f03e6) (w 0x81c28284fb1242 0x13ec1038d6281df 0x3bc113481381de 0x140470584fb0022)))) (q (q (q (w 0xa541348d7081df 0x3bc0a682f11b6a 0x2484103881306e2 0xb940d740ef8a02) (w 0x161c213801f0112 0xec0ba800f02da 0x5b42b7860d0436 0x161c008800f0312)) (q (w 0x276a044c1751612 0x2260ba8089001a 0x2f2c00f81711c2d 0x3c5c17b81750b0e) (w 0x33d443340898112 0x2314463887b1276 0x3bc6e9801111ae 0x7bc0a940898112))) (q (q (w 0x7c0a9cb1712ee 0x161c1728bcb0b8e 0x22448d817482e3 0x31ec48d802c8113) (w 0x211a0c4c4270112 0x12cc3fa882b058e 0x161c172815283df 0x81e07788c482a7)) (q (w 0x18f432182f70d19 0x13dc0778011044f 0x282444642698112 0x225a1b8cdd31b72) (w 0xdc446a88cf0c32 0x81c32587dd0f5a 0x3bc27b88b31ba6 0x9a42b8858b0022)))))))) (q (q (q (q (q (q (q (w 0x22f20c4c1890112 0x3b2103c8b517ce 0x6242c840ed80e6 0xdc602a822684d3) (w 0xb7c1318cbd02f1 0x1ee03d8ebc82f3 0x16d2259c37312d5 0x120614084170902)) (q (w 0x19a227dc0731c4d 0x1462306c39b15b6 0x173c24185d7059a 0x196c06d8cf703ee) (w 0x135426342cd86d6 0x7a469946198c4e 0x36c557850100de 0x259437384ba80df))) (q (q (w 0x1f143e185290fae 0x249225dc8eb14de 0x204e4668f3f1452 0x1ffe40085250ffd) (w 0xffa435c5251159 0x201443e88b50476 0xffe43488ad1042 0x1ff443a8d4f1135)) (q (w 0x211a410c8a510c2 0x1f943fc8815057e 0x21a61bf8d4e8fcb 0x22b640e8c4f10f1) (w 0x23365048a1b10e5 0x226a46acabb140d 0x21d2492ce8715da 0x28b243bc877096e)))) (q (q (q (w 0x1ffe3fd88010ffe 0x25ae3308e8b1c05 0x27223ffc7ff1019 0x28324bbc4b70822) (w 0x218644f88611eba 0x2ea4edccbd02e1 0x2c05d40098012 0x10e021800e8017)) (q (w 0x3a027c04f001d 0x2f74077400f815a 0x2ee210822e815b 0x34da117c26b0765) (w 0x98c68343b38022 0x99e13388ee8843 0xe2080c4d70201 0x13644bb403984d2))) (q (q (w 0x23be6368bd484d3 0x1e42049cf2d0125 0x18bc6d84791858a 0x26e632489b892ef) (w 0x1b62436c3cb10d9 0x130463a46d980c2 0x28363248cd493cf 0x2c3a21cc4db0871)) (q (w 0x1a6c34b86c70722 0x15442cf4a3d84b2 0x2a7e2b68c8c94d3 0x2bb62ab85591bed) (w 0x95e12b805d04fd 0x14f207dc52b01f5 0x198a13fc52b01ca 0x2c262f68afd871a))))) (q (q (q (q (w 0x25ea2fac5f515f9 0xd42284afd80c2 0x13bc2768c890152 0x17944e34035896e) (w 0x26a64d483c0961f 0xe2c58bc15b12ad 0x5d25eac2c504a2 0x29945b84bdd9f5e)) (q (w 0x2f562f28bd494cb 0x2f9e4948625145d 0x2ec5104c4f8aee 0x150629585409443) (w 0x37c2541c5811505 0x98c2e3862d0aae 0x30be17b8c2e98bb 0x9b4131801f02a5))) (q (q (w 0x161c55b8a211936 0x9b63418b4482a7 0x26a63408c711351 0x2886297838f0cc9) (w 0x2ade15b8251183d 0x2606318898115b9 0xab2072c0e50215 0x52c149410b9a3a)) (q (w 0x3a0c078800a983f 0x319c078800898cf 0x29d612d8a7498cf 0x39a638c90910cd) (w 0x3dd44014cf58dca 0x341e1d18bd099ef 0x22aa68ec4df17b5 0x26246614d3389ee)))) (q (q (q (w 0x584593498984a2 0x358e2048df09a6f 0x2eca643cc870c9d 0x11fc6184d7185ba) (w 0x2b5e1c78ad69b63 0x366a6dac2ef01d9 0xfe42094e038846 0x385e2ab84489c17)) (q (w 0x389e4b689b316d9 0x20aa717c5551501 0x2a8e55187f3057e 0x2b4a273c59109cd) (w 0x17a46264d959b2a 0x20ac57887948bd3 0x38ea3cac82f1076 0x2f5445f4c4d885a))) (q (q (w 0x2144463887b103e 0x38d66e98c4d1072 0x29e61c58a7911fd 0x20e443d88c51a02) (w 0x396e15788c70f76 0x396a53cc25114f1 0x326c79e8ea71c6a 0x22c4bf8f590c86)) (q (w 0x10b45394e358f82 0x38d42c8856d1cb7 0x39963e088c69cbb 0x3a9a733c0cd18cd) (w 0x329a72ec7c11cba 0x1e3c46388bf1bb6 0x161c70f8c01052e 0x1f0471a859d1cba)))))) (q (q (q (q (q (w 0x23fc4624e89918a 0x10a40208e730b7e 0x309c5908f1f0ab6 0x27e439187e91866) (w 0x20e43eb8c9f00fe 0x3a2404088510716 0x38d472e858710f6 0xac41c58bdf0b3a)) (q (w 0x204428825110f6 0x1f04463859d1072 0x20e469a886693f3 0x377c2b68e651cb6) (w 0x27e671a89f90d06 0x1d0c613c7231211 0x375c46288511646 0x2042c388670d06))) (q (q (w 0x214415c881e9bbf 0x21ec04085871bbe 0x27e478e89c50b3a 0x329a6efc7c1118e) (w 0x3e241c2833717ae 0x27e44e2859d10f6 0x1f0446388671bbe 0x37b457f86f29bbf)) (q (w 0x270c19787d91b6e 0x3e2445f8ddb194e 0x2144463887b0716 0x16743e085910102) (w 0x27e41328f1d138a 0x352c7184e359bbe 0x1f6419785fd051a 0x424325864f0b7e)))) (q (q (q (w 0x207c42888ab0572 0x1f04299887b1bae 0x235c13282f30116 0x3c742c38ddf0b3a) (w 0x231c71a808113f2 0x271434187c1118a 0x1c24476410993f2 0x4264fc8f1d0212)) (q (w 0x24224fcc42d1811 0x36e443d82bb0786 0x221415d8cb68787 0x21446e983c311b6) (w 0x92439e85b88787 0x69c11583c30c1e 0x53400688670306 0x164440184311f52))) (q (q (w 0xf401d8a9f13f2 0x18ec5f8801f1a2e 0x342c68986830f82 0x37ca124c4f70a12) (w 0x39840fa816f02d6 0x31742c8416f84c6 0x344c124808702de 0x7c31d870909a2)) (q (w 0x2bdc268416f8212 0x10b463685090836 0x21ec6108bde83eb 0x1e3c74c881304b2) (w 0x389a124c85110ce 0x22a21e1c7c117e2 0x142412483c306be 0x190c4b682af03ea))))) (q (q (q (q (w 0x4243e0816f1366 0x27e20b7c68317e2 0xbc42c881f58ada 0x5be0b7863d0c82) (w 0x1342124c42f08f9 0x142428689430d9a 0x1e520b7c10902de 0x20ec407865d0aee)) (q (w 0x10c649889288787 0x129a286c259162d 0x14b45be44a784c6 0x1cb406c460f8bd6) (w 0x1cf619784a68e13 0x1cf23cac55513f1 0xcf4661473d80ae 0x204e3418a76867b))) (q (q (w 0x391a442cc5d1bf1 0x230246dc8c10b0a 0x320a2eec8bf0bba 0x237c076493189c2) (w 0x281c44640ed85e6 0x8ec32587dd0f5a 0x12b455d8a8291bf 0x231446f887a93f3)) (q (w 0x298246fc81f1ba6 0x8ec462888d11aa 0x22cc40f88d590f6 0x374c2c388db0ae2) (w 0x24ea503c8c10bba 0x1f6a503ca070f82 0x4c2568a610ea6 0x1d4e3e085711166)))) (q (q (q (w 0x1d4c3e084e11165 0x13845ac880289c3 0x236c4468a071276 0x23142ee8587103e) (w 0x2a1449d44e19182 0x236e27087538bb6 0x2c1a503cbbb16c1 0x176c54b4a7784d6)) (q (w 0x2a5e6918cc09507 0x204438f89f91091 0x177238fc86706fe 0x1d140e749f99506) (w 0x170411d8d9507aa 0x28f42058472839f 0x29c0518c630e52 0x1f542cd81bd01c2))) (q (q (w 0x20fc6438cb70fba 0x203c2568ad30c3a 0x73c40d88171022 0x27e44338e1f0e3e) (w 0x109c04085e1055e 0x4417982fb0bba 0x22cc46085c10f82 0x2352070c8c50f82)) (q (w 0x21cc40a85c10b02 0x3840e7c88310f2 0x109c17d88c10f82 0x3864ae88c70bba) (w 0x25740708eef118d 0x392c26840e191b6 0xbee2ee842d084e 0x8ec2c0817f0535))))))) (q (q (q (q (q (q (w 0x1fd43f8864504b2 0x5fe40087f90ff6 0x1d0c5918d4d1175 0xdfc12c829b0e46) (w 0x1604355429b8476 0x216471b884f1092 0x66214dc23b0536 0x2074408833706fe)) (q (w 0x73c14d8827102e 0xbec6fb816d02fe 0x17842f182af0552 0x1d4c3e080e11182) (w 0x219c2b78155084e 0x236c2ed842d14e6 0x13420b6c93b0bba 0x109c6fb817f9b62))) (q (q (w 0x1774216816d0ab2 0x22cc4ea88de82db 0x1f043a985dd084e 0x2f8a0e7c2f11276) (w 0x22943fe88751dce 0x192c405429b924a 0x25bc3b387830fb6 0xa6c4d18be88553)) (q (w 0x109c41c82a91166 0x5b407085dd1ba6 0x24ec3e087530022 0x3bc433a40e1839e) (w 0x384321416d885e 0x19fc49d40e191b6 0x38646d80e10c7a 0xa3a0e7c2f90c85)))) (q (q (q (w 0x3494433429b9be2 0xbee3c8881e8553 0x5d2205cd7f0649 0x2c2c43d44738a02) (w 0x203c3568b768b37 0xe1453386070fde 0x22fc43d85e50b36 0x18f42c28867055e)) (q (w 0x16ec24d84608b37 0x1a2400045e18b6e 0x74c48c8b148c3b 0x22322c265177a) (w 0x1cf462246ab81e6 0x11446a1471f8c9e 0x2ee4286473d8eae 0x143640a884710fa))) (q (q (w 0x190a3a9c37d19c9 0x261c487480b85da 0xdac34288d31037 0x21341fc8b46907f) (w 0x13bc2768bb50996 0x1eb402b81570a7e 0x1d9c51287d70e92 0x1fa43f387eb1c86)) (q (w 0x17945268661065e 0x22ac45f881f187a 0x23140ba83cb04ee 0x20fc44e8f4514d6) (w 0x202c2b8858502ea 0x374a0abcbf1118e 0x329c4e1832f1152 0x2040958b6b06fa))))) (q (q (q (q (w 0x270443382df1e0e 0x2894762412b90f6 0x198c42187e90c4a 0x21441c582b902b6) (w 0x179440f85770256 0x22fc463815710f6 0x4ae2138f45118a 0x55e006855d0bc1)) (q (w 0x25606380c90129 0x1b9434d83f901cd 0x2dc2405c6a10d76 0x323c20d483f9a8e) (w 0x97c364484389a2 0x159e29385668d93 0x2b72426c57d1e69 0xfe422848838fae))) (q (q (w 0x22ee1318dbe914b 0x129625285230a75 0x1862469c0b51255 0x2bfc6f8427984f2) (w 0x105465484d091ab 0x237e07384ca91b7 0x1b7c35c846b08e2 0x147a359c6b10d66)) (q (w 0x2d0a36fc02f0056 0xfec5e749198d0e 0x24ae4f98c0687f7 0x1fc20a9c55502a5) (w 0x9dc5518811056a 0x78c37880be9347 0x1a0466b83c0817f 0x284a1e0c6810cde)))) (q (q (q (w 0x1a0c31f466f8d1a 0x1bc612280308c7f 0x30d24fcc2e90efd 0x80c11e4a3d98da) (w 0x2a7e20a84d09507 0x2742065c0cb18cd 0x39524e8c06309b6 0x98c6684aa38a4a)) (q (w 0x98c1b58dbe95a7 0x2c1e1358d4495ef 0x2c2e65f814d1a25 0x223217ac2f51269) (w 0x5b249ac8391326 0x5b62c385550bf2 0xec01e840b1c61 0x2b0c57f80b0807b))) (q (q (w 0x20ea058c3bb064e 0x15f450442238446 0x2c8e121881e962f 0x2d1e146898f029d) (w 0x2a7a5bbc6df0431 0x86254fcc6d00e6 0x196c1fac3f503e6 0x9ce1398b22976b)) (q (w 0x2c8e25b84d512f5 0x90c17581151769 0x2ec25dac68706d6 0x35525d8c2111566) (w 0x4441fa4215842a 0xbac33d890f0cb6 0xfd45ba4bb986d6 0x395210cc36b0432)))))) (q (q (q (w 0x1f0c4b288c7170a 0x18bc46e8eab0c66 0x2f946e24b7584e6 0x2dd440e88b5116e) (w 0x108c2138e9b1d56 0x1c428c802f08f2 0xbac7a289cd051a 0xa945dc836b10a2)) (q (w 0x195410c45198486 0x146628c824305d6 0x146417580971399 0x107c37945199e8a) (w 0x3d1414689210296 0x2732490c36b05d6 0x146417589211e8a 0x31fc0e68dea8a33))) (w 0x108c02083a31d86 0x7361328355083e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1144037462735388731),(3,224854557343762),(4,981874339568910491),(5,981891931754954907),(7,873801142919995547),(8,2089179),(17,61149234385180179301800394972059148353),(18,14130750949348447100983),(19,69822948220969),(20,224855228514332),(22,117111411605656),(26,3858478138927570461853956096910640642932310037),(28,1053970421346164936),(30,76773873942032803291283615),(33,13020446739),(36,128108541468858),(38,139104932552885),(39,106663500800149),(40,586847658626514359212085313688),(41,139104932602037),(42,139104932765865),(44,11363487116369768685587),(47,140754602647735),(52,10182981076687983411221),(53,8523265060148136452249),(54,9408681746941068206234),(55,9335011870834148286613),(59,14295826580),(60,1144028117692047542),(61,15503679641),(65,8265123229804727623734),(66,129204898644130),(68,1121524964774281385),(70,9150269673678358126647),(73,762638771867976949219611312224),(74,84628054274731380652056584),(85,140203705950383),(86,139104932815041),(88,9408897926870947217567),(89,140203504623791),(91,7010609527555859275943),(92,194076688728189),(93,127007083389107),(94,76472601789873624123146395),(95,4021836106215918444572),(98,2231322579063310959535825371979817),(101,9445714856573681467547),(105,67706635115487758793293976),(106,633901471185425953764293410992),(107,1153045213491036317),(108,623979815249778180857485541525),(111,1697892797606461495),(112,16712024175),(114,115463041669793476415594524),(115,856739739813442738857416294421),(117,9335174003719872667816),(118,75263897371727973898723464),(119,139104932937947),(125,12987079838376420171801),(128,12986944728738130272281),(131,11806208975238779568175),(132,136904298791065),(133,70126220951325229083672742),(135,1153045213088325791),(140,58337681405927365620785305),(148,139103993340097),(149,76776087826054971146018984),(154,11806925119055035826236),(156,8080547705979137286298),(162,1747420847360221218),(169,1121525515335164073),(171,8707921668563799457955),(172,1878057675569782834),(174,487301631484059932586579860380762268467218),(175,13208364209916567019555),(179,13577366648683770806349),(182,1148554809949610153),(183,136904298897608),(184,9187518980838674210968),(186,136904634491092),(187,8560329679583434801315),(188,75264155621640306827894936),(189,819750801170038951),(191,124808865579156),(192,1035932929870856359),(195,1342130966160039973),(196,136904902926505),(198,14315105791298295660616),(199,12765570287405265018909),(200,1531273906991308868),(201,13577299091390355578949),(202,970651380367532356242550489166),(203,89466598545432033873960998),(204,29319144643057583747686425),(205,4464440851153048338457),(207,12544182333624451440713),(210,905326891543994532),(212,58034638010521400604688443),(213,15705268378),(214,70124486763725866201800840),(219,29319255323512129057988617),(224,36573843236356631646584852),(225,7010609527555859275949),(230,8080579233925307998366),(231,136904768495769),(234,71335294344902343740719266),(238,11806208975238511042597),(239,1657385142991847469),(243,477902286077406527009322238112),(247,864791196094103609),(250,15638257845),(257,210015244132399),(259,9371999958216127406176),(261,1932097572764778528),(264,210015244501039),(265,128452426897000134244384806),(266,11879669928),(268,77380587377133459514654880),(273,579425458261770326186840719410),(275,9372081033455318335657),(276,76776087826061568215875753),(279,1058448729051619482),(281,11806208971939909066784),(282,886403455987681030135773323305),(283,13577299093040092520489),(289,905329640121639065),(291,1067459227311104178),(292,1153048513300988064),(294,126457260343401),(295,572008834085085237),(298,11363739314099805511700),(299,11363577186163292930067),(307,1121495824360300692),(308,4464580490232441970761),(310,1139547610426384585),(311,15503646899),(313,60755643698602216168300601),(314,1058453127299514548),(316,102763159216205214754709555),(317,864790095777169465),(319,14094897809208430493727),(320,13624737989),(321,1040448624327565461),(333,64382458077957500022702242),(338,959377234502000793),(340,139650460352565),(341,100066833408057),(357,38388006927213894142656557),(358,9445872482560035299477),(361,756688308402659385),(378,77379554359468630784417945),(381,756673461237563445),(383,5030565002197725974164590453653668),(384,128657558823071),(388,16980287578),(391,37781145719973126774923284),(395,113262651236535),(400,1058466322043068575),(401,71335294344902343807885467),(414,93091900179183281451212825),(416,208915598368797),(424,22971952030670855738851356),(428,112163139592379),(431,112162871140533),(434,1139541013624758459),(436,869294245160394905),(438,139103321989309),(439,139101912703165),(440,9372067513310050427049),(442,105557210390581),(444,123159530381401),(449,3579033177607826284603),(456,1765453939111059511),(457,102816283967647),(459,1720444883556589615),(472,93699573304412209983160382),(473,17114292407),(476,11437233557518980227103),(479,140203705950367),(480,140203504967873),(481,69520318997319581516685364),(482,15906717853),(484,628943666177924508726330835105),(496,9445854485755524030655),(499,36574064795469741308780599),(500,16913375389),(503,9187325324955051335833),(505,14056981969858187419689),(506,77379997081325300033585312),(507,176478193598514),(509,229252805451826),(511,4665508871871025604354516961976422),(517,7600905337914900496554),(523,9298230999067840258243),(528,846777347407585433),(530,9408879919618994905257),(536,108504892618946119511457833),(540,3657463784148331546736392676494278713982287897),(541,5152207466035754578351618797060250),(542,631420149132809441467375648930),(543,24093106283),(547,63478344985927296229721284363350925340),(548,13020618914),(550,32342123319908009335046172),(556,17114710175),(561,207273647194216),(563,1693419986854805529),(569,139104932905179),(570,7084306412612870471737),(571,208915598319661),(573,71939757254718455763452074),(574,1153045213491036320),(576,76171108344370895294890181),(580,98964167139381),(581,210015244394575),(582,12175328522440708546626),(584,1711436585125814331),(585,562985691240636436),(586,8560298168681439461512),(592,63477776521376308106462039461318811692),(594,1585320401255989327),(595,1121499673590669460),(596,83419239239165634297397269),(601,76471347307690522244784276),(605,38388007003775089955766331),(609,762597965935600999125800624178),(624,1135044011000406127),(626,70729097265500169176367258),(627,77380439969822852278296744),(637,959367338091905177),(646,4665429632827293254000164127334456),(651,1121519466746175657),(652,626465367140761250759768744057),(653,1121499123834806441),(656,1896075923242672226),(671,25502392397),(672,106390158035979637336055839),(679,1697926886896394299),(681,14905446649199556313122),(689,92367097372725),(691,12986944727089064452127),(700,109959283810407),(701,13208440771110232514598),(703,4464548950739855417369),(715,213330758180923),(716,53174231578040400452942991209448595562),(717,5192913413429998571038064187342975),(718,136904298733721),(723,1693479915003781176),(725,4686017990757257322551),(727,1148547113166889135),(728,72241988714110318246510746),(739,15503646883),(743,139104127639708),(745,14094177265709348806750),(746,140203706294465),(747,130307833209004),(750,15705358447),(752,71335294344911141041881258),(756,215511728971806),(760,1878059874593038386),(761,93696437038120666986373161),(762,1720444883556638767),(763,38085258972482823352860702),(766,1062978720179380399),(771,92367500042293),(772,3948067147619131342889),(774,945879886450947027661186547759),(775,4686017987457850138680),(778,1396146674501853222),(780,12544330959009425547284),(782,77682855977731791095398459),(788,14094456515277746069598),(799,1139547610493493432),(802,71939757254701411655188634),(803,8707921672961711882405),(806,9335011870280768020538),(809,9408686257138100986029),(812,4464598507928680857648),(819,14093884489946221781051),(823,628949711471127904666229579945),(825,9371999958213174616116),(830,16644636777),(841,3800475159739217780754),(842,213859441066002),(843,216058464321554),(844,22971951976621062603735068),(845,218257487577106),(846,220456510832658),(847,222655534088210),(848,220457182003228),(849,8744675526429528965284),(850,272378244514564317867667767337),(851,66526963810377),(852,3481897),(853,981889733067243675),(854,3547457),(855,227061969969262),(857,57496007493104020478560114231443030044),(858,3252489),(859,213310356422684),(860,216059135492124),(861,217708402933788),(862,220457316237342),(863,222656205258780),(864,202866472665138),(865,213860246470686),(866,3542202753600092225566),(867,217708537167902),(868,1860040527677186083),(869,231453774987314),(870,13691846853),(872,3219733),(873,3252501),(875,2547993),(876,217903139613452532104625856520),(877,3449113),(878,3514649),(879,138553096569005),(880,3219739),(883,210015244214319),(886,235302065684530),(887,97023381411537649175814194),(888,918840438735315100),(889,873797844385079445),(890,140203705983159),(892,3252519),(893,2231322579063310815410740550508580),(894,3449129),(895,208915598417979),(896,3547433),(897,3186987),(898,3219755),(899,4612172458870298001482),(900,623979815249778180857485525141),(901,4464494904794943995929),(902,167680758104094),(904,126457259958377),(905,1139527812236714079),(906,3416373),(907,3449141),(909,217903139613430014108099821588),(910,8486074284391692673097),(911,7708157523876733414248788852932693),(913,3449143),(915,272378244514564303574016606249),(916,3383611),(917,3416379),(918,98966449619093),(919,3383643),(921,3219773),(922,8486403063657366536277),(924,23576414949485369715179550),(926,7890714022367577188123653593120794),(930,3023169),(931,1053968769662468258),(932,3416411),(934,16980385882),(935,3252549),(937,5050891983687605488295915998609471),(938,3481929),(939,3187019),(940,3219787),(942,229254751731762),(944,29017208394613598349262876),(946,495234047732585347559408967705),(947,3449173),(949,3514709),(951,1878059875398467634),(952,1139516821147672730),(953,4686017986907892858936),(954,213310087823369),(957,16644374633),(958,37782732185002760940683305),(959,869297544769216676),(964,3514721),(965,140204712665271),(967,1144019870952112191),(968,562985691710398505),(970,15772475573),(971,3481959),(973,3416427),(975,3481963),(977,210473383425532540429361463324),(978,563016479780905013),(982,3481969),(983,1630362445917511754),(984,7379562404181669642273),(985,111527244034444843116970020),(986,11806208974139200823337),(987,136904701452472),(988,64079857656643871738970264),(989,136901613240344),(990,4464607518428148195369),(991,83568588398613),(992,17114800353),(995,544988887534542873),(996,14295793821),(1000,9298167939327208292548),(1001,123155503849561),(1003,3416445),(1004,15704498285),(1009,3137905),(1010,864791195288797241),(1023,871586562711576482183587209240),(1029,470965917450376662092883498898317918773266),(1033,1139547610694820027),(1037,633901773306290478717248962741),(1040,5111721881337973624250612071252024),(1042,9372062984418702459000),(1046,1153060608600187061),(1050,874041285001703811162932183125),(1055,1153060608600088763),(1056,623991300118846993629502046260),(1057,8670929093527728529556),(1058,1148557009039925429),(1062,206716306989129),(1070,11843305144611756318761),(1072,5111746645579663416925184821362772),(1076,37782510824073876493230105),(1077,8486484128450994774111),(1078,93095110214396580750336050),(1079,9445872513349985247413),(1080,767599599632848366691696312446),(1083,981901279884894272),(1089,229256563433501),(1090,9187518997331550052520),(1092,106393737222305467727544404),(1098,841866934382241268114880200757),(1100,126456118951960),(1104,33551639448860288771932188),(1106,12175328513094859710533),(1108,75264303087504856045650072),(1110,4543735170972556366277937896095797),(1112,1062978719843999914),(1117,869298094457921700),(1126,911184322289065793428577329193),(1129,8080543202379509940383),(1130,8670929080881868193941),(1131,136903896236219),(1133,7859218306139835039896),(1134,16644882537),(1135,57496007535188541426700333665955037212),(1136,22972025817643301749407765),(1137,1035944470648791124),(1138,76170997614363008778657978),(1139,864791195288543289),(1140,1117015867118518361),(1141,206716307038296),(1142,117111143178393),(1143,873799494927712418),(1144,206716307038264),(1145,1071986469458452675),(1146,13490307230),(1147,25301065836),(1148,215509513912350),(1149,136904298733751),(1150,31132717844420014532444178),(1151,1711436585125814325),(1152,1720444884026351671),(1153,869299194237984922),(1154,3383607),(1155,841825826218378912262504415266),(1156,1396185707433099319),(1157,61662338072320388378099860),(1158,9187514486585097101480),(1159,77380587516763741741351068),(1160,12544182333624451244057),(1161,1612347497383387177),(1162,2878034374362090684444),(1163,140203773485214),(1164,1139539913442238657),(1165,136904701190297),(1166,13020651699),(1167,139101912670395),(1169,187475256262750),(1170,1008922878186553433),(1171,15772475570),(1172,93695551328666912121307177),(1173,51176819464275359883681238952865636370),(1174,855786745484255386),(1175,140203705983135),(1176,3800466168484559396889),(1177,2231330007005962436526535677984806),(1178,136900539646004),(1179,140201558532283),(1180,4827755765672994872631162500858019),(1181,17047568495),(1182,8560329705973794463902),(1183,1071985917487964323),(1184,13577299093040092684333),(1185,98966516727957),(1186,4685968426419525967925),(1187,1724912745834782745),(1188,112163139592373),(1189,76170997623372957215072426),(1190,3383655),(1191,1558297154224300058),(1192,1053937981793280162),(1193,1153060608667033781),(1194,1148541613997826208),(1195,38387453335714659312222246),(1196,1720444883154198590),(1197,140754200043703),(1198,15704514671),(1199,11946778787),(1200,4706088536082561945644639861358728),(1201,4464607518978239905880),(1202,3383679),(1203,3137913),(1204,207266465562686),(1205,14094348405793992204382),(1206,136904768397481),(1207,3416405),(1208,240187873819958729394325061657),(1209,139104932602040),(1210,38387859308217061452742711),(1211,206721608786008),(1212,109961431023670),(1213,4464508429339667660820),(1214,1148524020402397338),(1215,136904768757953),(1216,4612231011162810392605),(1217,563016480854605880),(1218,1153058409308233897),(1219,1153060608532717725),(1220,29621818896379103888711705),(1221,36573806514019564524101685),(1222,1139515171880214682),(1223,103366442524835),(1224,210015244378174),(1225,136902688022697),(1226,9408974521052444491966),(1227,3449209),(1228,12987079838376621842457),(1229,572023680042254392),(1230,140754200043701),(1231,29319587364915352709799961),(1232,140754199961781),(1233,819747501359177781),(1234,13023973326524040880183),(1235,194072326029406),(1236,140203236532417),(1237,1148521271623344282),(1238,8781695141208057634921),(1239,4612172457220829257748),(1240,1720444883556900943),(1241,136904768413877),(1242,126457260581023),(1243,71939794188723605458084010),(1244,8634112159975562608765),(1245,58337681405931764070031520),(1246,10920801290145732263961),(1247,1153058409308037273),(1248,572025879535296571),(1249,572025879535648830),(1250,140754199945369),(1251,1720444884026400823),(1252,4464580488583174570052),(1253,4686017987458051539006),(1254,9334921797192333541524),(1255,140204444229815),(1256,84627943648308485461114905),(1257,846779546430947482),(1258,13423149161),(1259,13825925294),(1260,17114603713),(1261,1121523313090568344),(1262,7121298996998348071081),(1263,100067571908760),(1264,824258248819630228),(1265,69823841733316148160954516),(1266,32342123319906909152313362),(1267,633902076091179209434537353301),(1268,208915598417973),(1269,1697905443735224340),(1270,1715919842244706324),(1271,1693419986250801177),(1272,11363739320698083385380),(1273,11363460092572981239833),(1274,9335034388832285180068),(1275,14093884488297558319159),(1276,869297544567791780),(1277,11806208971939237896224),(1278,30830043577578349324943378),(1279,15705145547),(1280,828761849185206333),(1281,1720514711337255094),(1282,13208440772759567261734),(1283,38386973850978080128409625),(1284,13577299093589848760393),(1285,1121499673590669476),(1286,8634112159974756950076),(1287,572015983528304702),(1288,1121525512113922216),(1289,1153058409308135593),(1290,17181958255),(1291,210019539738718),(1292,210015244607582),(1293,13577299093589848498217),(1294,12986944728738130567193),(1295,89464347867014655371427848),(1296,1720444882751332383),(1297,15772475575),(1298,3449191),(1299,9408708772937214582953),(1300,3137847),(1301,69520097636390697002270847),(1302,1585320401457291337),(1303,108202919607636519910039593),(1304,93090424309049696622772249),(1305,77682819084254638859763865),(1306,1693419987324903509),(1307,1053962722818310296),(1308,855787295844262058),(1309,1558330689530323026),(1310,7859231816389833957545),(1311,196819762872423),(1312,136355079856296),(1313,76775977033004387233333416),(1314,4612122919274195419168),(1315,563016481123401784),(1316,209465488818270),(1317,572025879535648862),(1318,572025879535534140),(1319,7859141737248246145160),(1320,855787295844245658),(1321,123156108107928),(1322,3121511),(1323,210015244574814),(1324,208915598368821),(1325,1035948324241719448),(1326,37783396461468940291973180),(1327,1769956439361036347),(1328,25502392427),(1329,4685896367175817945138),(1330,1153060608600088757),(1331,1720444884026400827),(1332,13355938164705535016995),(1333,139653010899039),(1334,140754603040999),(1335,572023680042516568),(1336,38387859380283454134116440),(1337,15168192699),(1338,1878059873988960291),(1339,15503679671),(1340,38388006945207401327288373),(1341,562985691710414901),(1342,2804229396314603225116),(1343,140204444229816),(1344,15168135351),(1345,115463631965586241928658984),(1346,140204713124078),(1347,1720444883556851791),(1348,1139547610761928891),(1349,61146719136113135894722789364616904732),(1350,140754603040951),(1351,140754602803387),(1352,58337681405931763935813792),(1353,102266796671027),(1354,131407344877727),(1355,4612172442925231693865),(1356,1153061706165395630),(1357,13825990830),(1358,15385025960270732156983),(1359,959377233696678041),(1360,11437445232199628939305),(1361,14094366441079262945371),(1362,129208119943349),(1363,563008784206405705),(1364,5192923327529594511459018358603956),(1365,1035951067718557792),(1366,16980385964),(1367,16980287660),(1368,1076488965346123938),(1369,15495828025202067570717),(1370,13208337187767436369961),(1371,11437553349376742957087),(1372,1071985916682657955),(1373,3121521),(1374,83569393803297),(1375,4612181473767006371888),(1376,1139547610023387317),(1377,1058450378654703779),(1378,115461049885357061880930398),(1379,1153058407294869673),(1380,855787295844130979),(1381,1139547610761666747),(1382,71335294344894647226482863),(1383,7464694290217468974271420028043311),(1384,123153825914971),(1385,1148524020133961894),(1386,7158192487895150117023),(1387,1720444883153985567),(1388,1720444883153903647),(1389,11437481256048577101871),(1390,208915598319645),(1391,1585355586030731344),(1392,1067481766225600674),(1393,8670825501939333480621),(1394,84628054252211733449089043),(1395,176479737151544),(1396,209465085984824),(1397,4612231013361833705528),(1398,15504007317),(1399,1135019818925662388),(1400,810740296265965623),(1401,792332405635314273670624927797),(1402,1040437629345521833),(1403,1139516820879220900),(1404,1153058407294771353),(1405,1117015866313211993),(1406,36573253053150557477511193),(1407,15772180658),(1408,15772065955),(1409,14093884482799194824759),(1410,911193389528049968857140174872),(1411,869297544769233062),(1412,210015244263471),(1413,8301994199407677218969),(1414,14094366416893698367582),(1415,1720444883556638775),(1416,1067452629435916436),(1417,623986162626835490324117602457),(1418,1058449279075770522),(1419,13577348634285529899081),(1420,819747501359702073),(1421,7859182271295569412253),(1422,3579033167161190498332),(1423,871539107576417596202794844185),(1424,15772115107),(1425,4464548965035050205204),(1426,8781713157803979694253),(1427,11437260581316170539046),(1428,7527113854721228750996),(1429,13872771297529086025832),(1430,105565599555647),(1431,4464508429337922805779),(1432,1396146674501828655),(1433,1693419986855043128),(1434,1765463286167887918),(1435,22971951954095916701679640),(1436,4685914399168258334775),(1437,563010433809449040),(1438,140754200043673),(1439,2804229396314603143186),(1440,3800322046149255421993),(1441,1153060608600088769),(1442,140754200355017),(1443,6936804533563976679592),(1444,140754199961753),(1445,1765480880367058974),(1446,19949194638162829280190482),(1447,1058453127232397461),(1448,12215083160),(1449,218259165700130),(1450,1657421977034227792),(1451,140202833617086),(1452,140204444229785),(1453,869297544567750809),(1454,11806208975238712434729),(1455,12544222866021097578521),(1456,14093884482799194873915),(1457,9187325324955051434132),(1458,1148557009912389819),(1459,4685936918816468148297),(1460,911194599339529463560217116776),(1461,1121500773102297254),(1462,9371999958213980504232),(1463,11806353092076122742809),(1464,1153060608600088764),(1465,49187399129987718734583328971937882120),(1467,5192920846208906917971682884124832),(1468,13577348634283650588713),(1469,15772082339),(1470,4686017990757257560120),(1471,117111143170200),(1472,1585320401457192985),(1473,109962438058089),(1475,1646694),(1476,14094897809208430493775),(1477,124835942883499305475727394),(1478,13577299093040092782665),(1479,1035951068121260128),(1480,71637488735172821102379162),(1481,1720444883556589623),(1482,4464607521177330122808),(1483,1720444883825025079),(1484,14227824723),(1485,152287595315230),(1486,1499160),(1487,5192923326925131601651703771250868),(1488,855786745484386458),(1489,12544222869319833788441),(1490,732891938021731965830582026265),(1491,139101912670389),(1492,93090424349583742737989661),(1493,589330793994095834606241013918),(1494,96717644530287048760139807),(1495,105561236906039),(1496,571737854203698003389277927785964954173464),(1497,7859159753297432559769),(1498,9335065921727063564441),(1499,7464199113597291988908741446844444),(1502,1058470169394167970),(1503,1531272257522278419),(1504,1040437629077069993),(1505,37783396411918896480059445),(1506,11806488200064876847145),(1507,563009333626552370),(1508,164712784203381060304669810682378391371804),(1509,136902688047273),(1510,140204444229819),(1512,15503573150),(1513,105565331071033),(1514,4685936901221664596009),(1515,15436079215),(1516,1135030266031079597),(1517,1892424),(1518,1121522765750771865),(1519,1873531533605134386),(1520,216059739791394),(1523,7261870194180952373618037546737705),(1524,12544470570597874286645),(1525,15975889279713394491452),(1526,38388006895682099278700597),(1527,140754199847065),(1528,136904298733749),(1529,229256563482677),(1530,93696436785893249061896230),(1531,8670771448846790983843),(1532,1693459025222377560),(1533,140202833617079),(1534,210015244525647),(1535,933440038918575794455566622783),(1536,1253430),(1537,140204713033953),(1538,22972025781609006702493714),(1541,17114833089),(1542,1720444883153936415),(1543,14463967798671240970270),(1544,131403519197352),(1545,140201558532279),(1546,7121298999197572677802),(1547,37781219524965469725827122),(1548,9334921800491271078058),(1549,1148557009912422631),(1550,693326214350858766404102070292),(1551,6936791021115491508372),(1553,37782916629923850497703956),(1554,8120705081),(1555,1896085266071224375),(1556,7084369478402897322069),(1557,828761847775830152),(1558,2089050),(1559,136904701386921),(1560,124808261599429),(1561,210015244607550),(1562,7859231815839272812713),(1563,9372022455321329320094),(1564,229256563531829),(1565,846779545894019226),(1566,14631469139),(1567,792374714829109685930913316909),(1568,13577299090840599732272),(1569,13577299087540454170665),(1570,1531273906991308820),(1571,1139513522209980564),(1572,102762052357510998442393625),(1573,7261894951168312435797095747092527),(1574,15772475579),(1575,886458763938100011655152197673),(1576,140203504820414),(1577,10330613577174810533913),(1578,100064081485887),(1579,5152356036068989946092376001282208),(1580,75262569062031781549850772),(1581,4612181473767006675017),(1583,1032282),(1584,104466155389085),(1585,2878034384807786692636),(1586,569510453373624978173438951476),(1587,14631010459),(1588,8043739782374401204373),(1589,136901614280728),(1590,13020602547),(1591,1148554809680863401),(1592,1396218147589521463),(1593,140204712976577),(1594,633902076091179226482604777563),(1595,1941693),(1596,1139516820879220884),(1597,136904701288617),(1598,954870333856481429),(1600,1139515171880214698),(1601,31133418919783904647127065),(1602,96717644530285398955630619),(1604,856754247476720975063967506451),(1605,869297544567824553),(1606,126459072594120),(1608,206716306915401),(1609,1720444883556614191),(1610,8523265061247782371497),(1611,210015244181551),(1612,13577366648683770683437),(1613,136904768413849),(1614,208915598417949),(1615,15436701896),(1616,14093884482799194873911),(1617,12986998773583127879712),(1618,11806407135271382786080),(1620,878300893853974677),(1621,1121520015763841193),(1622,1396151622572638263),(1623,855785096552456355),(1624,7859159751647963676825),(1625,8781713157805590405283),(1626,11476992165),(1628,140204444549313),(1629,819753550150434983),(1630,1121523313090666665),(1631,7859128224800700661913),(1634,4612172439626495467540),(1635,1531278305037819924),(1636,12987079838376621940809),(1637,11363757335096324431908),(1638,13356510122957723156522),(1639,12986944721040743866393),(1641,846777347407716521),(1642,9298212981919142182972),(1643,140754603040975),(1644,1035947775290556499),(1645,842274297670394025),(1646,1153058409241182376),(1647,96718677692073663307112473),(1648,6490846498365386159343272775655476),(1649,2097407),(1650,5050891983687605519822213774377112),(1651,12544182333624451047449),(1652,1067481769581428948),(1653,71335294173757310892351652),(1654,819747495520706613),(1655,1396151622572630069),(1656,64080005244108910235967640),(1657,187475121676341),(1658,990456606869377642613317009429),(1659,136902687924248),(1660,13872496532316513378359),(1661,1148541613997826201),(1662,11806479192865823457325),(1663,13577299093589848760399),(1664,12215287859),(1665,210015244574782),(1666,126045163873535462872596498),(1667,1040437629613990046),(1668,207265123336295),(1669,14631403723),(1670,105565196853305),(1671,1153060608599826522),(1672,14295867540),(1673,15101239468),(1674,1148521271623303343),(1675,100066162573461),(1676,140204444573889),(1677,140204444229813),(1678,127001713975385),(1679,9335124487216131555484),(1680,1040456322788008085),(1683,1135012671898730668),(1684,1135012671898730661),(1685,140754603008187),(1686,6936804533563976671400),(1687,4612231011161266937912),(1688,206716306890825),(1689,15101239386),(1690,9187528014422650347573),(1691,93695551328668561455898671),(1692,1139547608412659838),(1693,4612172461069321281586),(1694,14698586284),(1695,32946032777861764011687964),(1696,126455112474729),(1697,1558295504554115098),(1700,841868748213638504633485402194),(1702,11806353092076256960537),(1703,37782510824075525962006553),(1704,1139547610694721729),(1705,139102516650165),(1707,864791194214801465),(1708,136902688039081),(1709,9335110951675620638893),(1710,1396182409099534389),(1711,1693419986049474585),(1712,105563384913977),(1713,1022434225549492373),(1714,196828017287272),(1715,9408668240540568248486),(1716,97318457376933),(1717,27985420396),(1718,855784546662473897),(1719,1008908583193346175),(1720,7859159752747676745881),(1721,136904701305001),(1722,37782990633099316534140969),(1723,1040435979809628329),(1724,139104932815035),(1725,15503523945),(1726,869298094726373530),(1728,96718677547956825762471968),(1729,1117019715409215577),(1730,76472860044298904206246048),(1731,8523323609692205654185),(1732,1693453525650972760),(1733,1139537712271237289),(1734,130303403532450),(1735,100065759666233),(1736,140203236253879),(1737,17114652855),(1739,860287595661549730),(1740,1693476617408675961),(1741,13825851545),(1742,15503573145),(1743,6936804533563641110676),(1744,1139527815861182617),(1745,15503630515),(1746,140203505017022),(1747,1697996713200402614),(1748,1148546563276267675),(1749,32946217245302501107204124),(1750,51509674117993261889267651377434443794),(1751,15503605923),(1753,15705358435),(1754,554661519984109810914585419912),(1755,1121499673456353443),(1756,128658296529007),(1757,1720503715952058430),(1758,7859182273494592667801),(1760,11437846116895210397755),(1761,7859159753297432445081),(1763,7121289991998116544671),(1764,918833840860192924),(1765,1144037463138140328),(1766,1062978719843868847),(1767,13872816334623797616744),(1768,136903896236233),(1769,16913350765),(1770,9372081033454781202616),(1771,12886278193),(1772,29319329160039565273341980),(1773,17046560871),(1774,105565196886077),(1776,1135019818925662394),(1777,12080586809),(1778,123153423212629),(1779,7121267470700773654676),(1780,7121258459103539544200),(1781,986394983572717723),(1782,6936791021115222990996),(1783,140754199961769),(1784,959373385405841557),(1785,100616992211102),(1786,100067638714425),(1787,13020446869),(1789,16913375404),(1790,11584848046354197815322),(1791,13577668421745044684880),(1792,7527140876319328600212),(1793,13490307225),(1794,4787230559942928534560860313845922),(1795,1693419987324641335),(1796,918837140468826260),(1797,1459208065743650885),(1798,25503432812),(1799,139104932602009),(1800,139104932602039),(1801,11806672880635350573111),(1802,96717644530288698296041501),(1803,127008828219554),(1804,1139547610426122409),(1805,1908933),(1806,208920095703165),(1807,864793395117137981),(1808,4686036005156035502171),(1809,1585320400047841305),(1810,208919693000829),(1812,824258248953856148),(1813,106393737168257879924473908),(1814,9371900854832117121108),(1815,129208119943351),(1816,628931575333132726761755623594),(1817,9371954898027645567102),(1820,1585377026507522133),(1821,129208120000699),(1822,8707921672961711890605),(1823,1932154197815050325),(1824,8707723493685574607012),(1825,9187347846801680384148),(1826,1724988614956007509),(1828,105565600006207),(1830,115461049885357062149365854),(1831,945855711513664509613915856992),(1832,102263104725047),(1833,102266796236863),(1834,1720503715952058462),(1835,1720480623255085150),(1836,905329640255955102),(1837,15503999163),(1839,15503630499),(1841,129208120000693),(1843,14631002261),(1844,139654017630367),(1845,14094348402495188885598),(1846,1720477320760508481),(1847,1144045712428327086),(1848,1720514708115996782),(1849,1062978719843958959),(1850,5030513005693503166717893411012756),(1851,7822284278442500808763),(1852,792345705295389363892958953532),(1853,846777347407683748),(1854,71335294196275858717909156),(1855,5152348601174756630295078925402281),(1856,7822284278447064383545),(1857,13020446875),(1858,13577366648683972329520),(1859,954873082366664793),(1862,1445725306756800571),(1863,1148557008972718273),(1866,1058463023441027221),(1867,76775054641742661075501208),(1870,1035932929870848162),(1871,70730646787499310638424168),(1872,563016481123401816),(1873,140754200043689),(1874,102266662355071),(1875,139650460450984),(1876,58337681405931764137009301),(1878,8707921675710759395486),(1879,11363878943281715273781),(1880,959372836052836505),(1882,15168135349),(1883,1058450378587398298),(1884,15385080012813586153514),(1885,8486367065098930667583),(1887,129206106677431),(1888,76171477274750962975580248),(1889,846779546229661850),(1890,108205576227017358930927714),(1891,14094366420192233250910),(1892,116561655308377),(1893,1008922878186299481),(1894,1720480622986649694),(1895,1697962624849797214),(1896,855786745685713044),(1898,116561655562329),(1900,563016480854835260),(1902,7527140881267734954138),(1904,8634085142771884965977),(1906,6288071918720998303148382148370485),(1907,1008922878185996369),(1909,208920095654013),(1911,140204713124072),(1913,12544182333624451244061),(1915,38387453335714659312246822),(1918,14094348405793723768926),(1921,1661898088669577319),(1922,38387379751426739206348879),(1923,13490380962),(1925,4612068860133802156057),(1926,15772082357),(1927,207266330976285),(1928,7707630123940124206880991633326124),(1929,959373384130699413),(1930,113262651236539),(1932,25503432764),(1934,136904768397465),(1935,13020446873),(1936,1071985918628880557),(1937,77379554359467530467483801),(1938,71335294173751263377039523),(1939,7822320312739561152576),(1943,96718529974004236287385648),(1944,873802793664045225),(1945,873804443334140073),(1948,140754602827983),(1949,954852741670437013),(1950,136904768299161),(1953,1612415117818658914),(1954,13490364595),(1955,83571004612693),(1956,7084306385671010312231),(1958,116558635663509),(1959,13490208921),(1960,93090424430653484034334749),(1961,9408893446362339197102),(1962,7121289988698977624212),(1964,139104932921569),(1965,15347983837390677909554),(1967,6198569915266183422007),(1968,6198569915266116280373),(1970,93094372344644627551658034),(1971,1153058407294967977),(1972,77380439839214611034759221),(1974,14094370921041806483550),(1976,8781708649257691013290),(1978,136902687924377),(1980,1044962122311016623),(1983,13577299093589848498223),(1985,272379453477128789761997537312),(1986,70729171052474814881349786),(1987,61146719128683379337840900113948721180),(1990,140203236221103),(1992,1058466320633544858),(1993,9408681751889541669027),(1994,13577299093589781389353),(1995,4611956265194912890900),(1996,15680227917992737382441),(1997,15772115127),(1998,8670956109077574803610),(2000,13355938164705535516714),(2002,1121523314298626201),(2004,1121499123700572329),(2006,1148549312391143611),(2007,136903493329049),(2009,959374485789884569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x248614a814b1e3d 0x1f0c4828c71118d 0x90c5bacd410c66 0x2dd446981cc970b) (w 0x90c213841f18da 0x2524008885104e6 0x90c3178a40839b 0x904608867491a7)) (q (w 0x12d4221809d07d6 0x108c02083af083a 0x90c175807f083e 0xe8c62b409d854a) (w 0xbac5ba807f0082 0x25c49042418c5e 0x108c12081110062 0x90c1758427083e))) (q (q (w 0x27428c885104e6 0xbac4c7409791a6 0x25c0178243029e 0x3c6204bc2eb034a) (w 0x350431987c50fae 0x146404b832f084e 0x2e1204bc2730486 0x25c08a84b112aa)) (q (w 0x2dda04ec27310a2 0x454152824305d6 0x1a045ba41a5976a 0x90c04e8949034a) (w 0x27604b885104e6 0xd5413286df168d 0x2ed41528243013a 0x73204ec2eb012e)))) (q (q (q (w 0x109c04b809d09f2 0x20c4808862812f 0x219204ec66114e2 0x198404e80831202) (w 0x2766d386368107 0x441b5867b1035 0x24142e98870834b 0x136444641cd92ca)) (q (w 0x9ce1aa8dc68483 0x21ec40f8bd51071 0xae45f343a3917e 0x25344828be6875f) (w 0xd161a28e14883b 0x2ec2221c9290d25 0x269c5c044b18f0a 0x34b42db44b58bca))) (q (q (w 0x18be75c87a88a33 0x230a31bc1d317ed 0x2e8236fc9970c72 0x2d448e8d3d01ea) (w 0x218e3ec864a9037 0x1342438cd41148d 0xc8440d48d38136 0x5244fc43018602)) (q (w 0xb8418b89ba8643 0x804502481b807e 0x17943d687970c36 0x8243178e848403) (w 0x8043f58c330406 0x283a100c5490bca 0x62c0b142098ae6 0x18cc30d82990246))))) (q (q (q (q (w 0x28944cb87ad140a 0x3e8432587db0fba 0x3a436386f90bca 0x48e2b982010412) (w 0x19840b1c5210fd1 0x62e2a485e51e0a 0x1e72100c57302c5 0x80450c81230a42)) (q (w 0x15cc0c585490bca 0xb4c2be86388247 0x32845148bf48317 0x20542c088728403) (w 0x70e72081c28413 0x154321868505f9 0xbbc6cf42998c7a 0x16061318d708a93))) (q (q (w 0x30c2317c1491c51 0x21743da479d8a26 0x2f6242ec88d10f6 0x56c1004921805e) (w 0x2abc32b85488403 0x3f4545495580e6 0x2a7c51949a78206 0x10c448949bb938a)) (q (w 0x6ec0dc844c8863 0xa3a0dcc0a3014a 0x30521b9c0db06e6 0x107439f444d84ca) (w 0x1cfe15d8d4d0aee 0xb8c1d080cb1af9 0x196c1e2890e8197 0x28162f48b78921f)))) (q (q (q (w 0x283e1a48ca515d5 0x6c1778c2b1b69 0x14040e4815685df 0x30ea0e4c513155e) (w 0x2abc280891f017a 0x14547d980bd8a26 0x28a620f8f12944b 0x28ce26884151e3d)) (q (w 0x3eca514c1c91452 0x1e762ad855d0f3a 0x290626884011e3d 0x46608c83ab04e9) (w 0x4640208d0b1ce5 0x9145208f130852 0x2abc28981c90cae 0x4663ce85011686))) (q (q (w 0x9d65a186551451 0x1a9a1d5cd0b1c79 0x209442f88650c9a 0xeac08c8e330002) (w 0x1e7455785130a02 0x24646a8865504ea 0x20a08ccb431d1e 0x21aa041c63112ce)) (q (w 0x354433e42758bca 0x193674788c68757 0x24646a8811915f5 0x223c2f28a708f3b) (w 0x149425a48259116 0x224c4658809115e 0x1a9a435c8b91013 0x140445588250a4a)))))) (q (q (q (q (q (w 0x24641d5879d0c9a 0x140443589191166 0x354448c81190c9a 0xf8c03789cc8c9b) (w 0x2abc0e58d5b13ea 0x1be5a182650a02 0x16dc2dd8dcd1cdd 0xf8c4e68df10ab6)) (q (w 0x1e760e48e8f1686 0x39f410d828907d5 0x39a424d81170082 0x37c42ad85b70b76) (w 0x2bec0418808822f 0x86c04188b88437 0x176c463808395f6 0xeac6a8855b0b6e))) (q (q (w 0x45c63c850100de 0x14545578dbd0f3a 0x2464747836b0392 0x1ef442d421b8c9a) (w 0x20c46c88cf1052 0x216c0ad819a8513 0x225c467880d1052 0x9d45c7419b91b2)) (q (w 0x39ac36f87e884eb 0x151c144819b04ea 0x4fc157821b0bc2 0x45c7008c79139a) (w 0x36f461a8afb0f3a 0x7241d589191aa2 0x1454747806f0a02 0x19341b58513155e)))) (q (q (q (w 0x39f414384d0822f 0x39a4201849b0082 0x18ac63685b70b76 0xdac5578e8f022e) (w 0xbac6e141178c9a 0x20e13a80828337 0x265c4618b190c71 0x231c0418e6b0fd2)) (q (w 0x66c57d801f1bd2 0x7a40e28af70306 0x14040e48aaf022e 0xeac74789191aa2) (w 0x1954326806f06d6 0x282440b40839686 0xeec0054117919a 0xa3c19280cd009e))) (q (q (w 0x219a066c26509ca 0x399c4d5418384ca 0xcbc19b84a710ce 0x7a60678c66838b) (w 0x239210dc53907b5 0x45c456427591ae 0x20ba144cbf30f52 0xa26144880f1aea)) (q (w 0x16d473985ff1b35 0x1f4401784791bf6 0x245a1d5c7c10022 0xeae1d58481136a) (w 0x5fc2ad855d1e25 0x30c424043ab8756 0x176c00884038fa2 0x37c2253c7c101c2))))) (q (q (q (q (w 0x13442da8b010ab6 0x139623f847916fe 0x444908dfb094e 0x129e3e080e10bb6) (w 0x1f0400884e50805 0x752201cdd30b7e 0x32344908b011d6a 0x1044da8b7f193e)) (q (w 0x374c20185ff0c02 0x100e3e080110b7e 0x190431e82f70b21 0x3c7c2ad8eb489cb) (w 0xfa46e4813c8bc3 0x11ec2db818108a6 0x15740e98ab9127e 0x4413285e1001a))) (q (q (w 0x5ee10e817a827b 0x2de09b80b702f9 0x2260ba81530111 0x18da0a9cc7d0e8d) (w 0x84447c416b82d6 0x96421841819442 0x21fc423887d102a 0x1344378e9e88a7)) (q (w 0x162c2b888c705fa 0x9b434186411eb2 0x10c4428447b8f82 0xabc02988bf1a02) (w 0x207c13686830c82 0x18067ac858b08f6 0x215441e815b1ded 0x38446386011046)))) (q (q (q (w 0x11ec0298129117e 0x162c3418641055e 0x180613687c11eb2 0x18041be80eb1ca5) (w 0x162c3e088c708f6 0x1b0450d447b9eb2 0x2a2428585bf187a 0x36cc2ef857108e6)) (q (w 0x231c7ac826d0b2a 0x181c43346018f82 0x162c43d86010c6f 0x1f044638e111eb2) (w 0x186c29087aa8c03 0x2a242df8dd7117e 0x20e4300825310ce 0x231c2ca85df1b66))) (q (q (w 0x162c2b887c104da 0x14867088ac11eb2 0x1f0446388130b35 0x3d642c586830c82) (w 0x166e23d8e111582 0x166c23d85211181 0x3d642c5881f118a 0xe8c3dd4521918a)) (q (w 0x148404589c505f2 0x9b47ac86410b16 0x1f0446388c50d06 0xa7c36b809084db) (w 0x227476a801300c6 0x21440b7881f072a 0xbdc41c8803111a 0x23ec3208a93055e))))))) (q (q (q (q (q (q (w 0x1a0c433887b17e2 0x9b408487c1118e 0x43c6834091918a 0x164432082fd01d6) (w 0x13408486831eb2 0x43e341887b1d46 0x14866bc835b0195 0x1a0c048810f10f6)) (q (w 0x18fa048c8c504da 0x43e2b889d505ca 0x103420880431809 0x171c26489bd0aae) (w 0x1d9c37e85911502 0x286c36c87ab1eb2 0x18c6f7881f0026 0x4244018ed5058e))) (q (q (w 0x204c070850b0122 0x9b40878a890b7e 0x1a0c6bc88ab096e 0x142c44e410f918a) (w 0x132408788388993 0x2314026826d111a 0x20e41c58944821f 0x204c070810f10a2)) (q (w 0x23143e088c7009a 0x12dc38d410f8122 0x11cc2c38f588993 0x2f1440f84c91156) (w 0xb1c03187150e82 0x200c44e8ed51eca 0xcc412983cb0212 0x5bc3e088c710ce)))) (q (q (q (w 0x24408788c504da 0x1fa43918cac84db 0x38446388671202 0xabc3e0868310de) (w 0x2b04341864110a2 0x244087826d1072 0x3e6438c4091918a 0x1c6a049c093103a)) (q (w 0x249444e84b700c6 0xcc40f783071526 0x1bb2087c8391006 0x96c132862d0a8e) (w 0x329423888671016 0xaec25b864b0dfe 0x7be030805b020a 0x1a6c45f854d0dd9))) (q (q (w 0x16c33b86bb1426 0x3284463840d0822 0x1d9c4b284c5098e 0x1e043c48333066a) (w 0x12dc71181990f0a 0xdfc6a788c504b2 0x20e4446826d8576 0x13041bf8925133e)) (q (w 0x6f42a88ccc858f 0x1aec33b869b0cb6 0x104402d8823118e 0x131c6218ca1081a) (w 0x1e6c3d68965098a 0xcbc19983350ece 0x1e143c187870f02 0xdfc25b8e230332))))) (q (q (q (q (w 0x19fc02f41bd81c2 0x13261088b1e88e7 0x20ac41789a51439 0x231c4c985250fe6) (w 0x15464558f751166 0x15442cdc2f70c85 0x15462608dd10b16 0x171e46384271cd5)) (q (w 0x171c2928dd11155 0x13044338bf30fce 0x171e2a888b3118e 0x14942c5859b1df9) (w 0x13042e388d71156 0x166e21388b3118e 0x1fa43b38ba319ed 0x235c45585510b36))) (q (q (w 0x154645984c10b8e 0xd3c4b287830991 0x3e5c3b1896f03c6 0x18c5af8971135e) (w 0x12dc40189a309ae 0x132642882510a4a 0xe7459b8b1d0415 0x17241a787ed0736)) (q (w 0x293433089570b96 0x17940ad82011496 0x22c40f82b3117e 0x214441c82510992) (w 0x22ac29286490256 0x109c46384c102ea 0x38e2105c8b30aa2 0x231c3f687890a4a)))) (q (q (q (w 0x130446b8e1c8993 0x154426488aa8aa3 0x3b32264c7e70fae 0x132626488c70a4a) (w 0xac440f866f1071 0x21ec12c8bdf0572 0x219c3c787d710a2 0x22ac0ba88d70aa2)) (q (w 0x22cc32484c10992 0x9d473144c98416 0x235c0ba8a0304eb 0x3cf419e88028aa3) (w 0x296469a87db0e2e 0x19242a888390002 0x130446b886702ea 0x20e219ec8c710a2))) (q (q (w 0x1f5c5f9886304ea 0x5d4324833d0fce 0x9d626088d710ce 0xcf60708a4910c5) (w 0x12841ca81831069 0x1994446885109a6 0x193c32581e50a4a 0x240c7284183918e)) (q (w 0x13bc51680a11092 0x1f543ef872f0f12 0x3914332837d0306 0x231c29284b705da) (w 0x149471f87de8307 0x2b7448a44a1918e 0x14fc428883915b2 0x193c32581e50bd6)))))) (q (q (q (q (q (w 0x391433082110942 0x82c0c188c70a4a 0x22cc13a88ab0992 0x11406080a88307) (w 0x2e8c5168830808b 0x2a645587ff0a4a 0x3522060c0810305 0x28b43c2876716ce)) (q (w 0x5d44558525096e 0x82e45988c70982 0x1fec2f289231745 0x1494105888f1062) (w 0x3044ed81751156 0x231c26082e51796 0x28ea060c1831166 0x21ec3b18d7d0e5e))) (q (q (w 0x200c6b789e91746 0x22ac25b85251072 0x193c197818302ea 0x82e45988c70982) (w 0x218c2aa8a811c49 0x20410542118306 0x82e06081830422 0x14940408a571a91)) (q (w 0x13040ba88ab096e 0x1d9c0c188b3118e 0x82c3ea89650fb6 0x2a605488c68423) (w 0x9d641880630ff5 0x2042138a430151 0x1f7c3b387890422 0x1304060820b0fb6)))) (q (q (q (w 0x270a060c1831166 0x13044e0887b0ea6 0x1f640708183118e 0x22ac46b879510ce) (w 0x32f445988c70a4a 0x60c04084c10182 0x1a3450b8ce48417 0x109c10589a11c8a)) (q (w 0x19242608cbd0102 0x60c06088b3118e 0x1924095890c8417 0x8445e587348423) (w 0x82c0ba88ab0a4a 0x231c26080c105be 0x1fea060c1831166 0x170462d41838102))) (q (q (w 0x84662d888c8417 0x1db43568ddd0269 0x22ac25b88b317d2 0x128641c80c10022) (w 0x21ec0e28a111419 0x26cc25044c98942 0x3044e780810b22 0x11242148c128943)) (q (w 0x38a431781a116d6 0x1f6c3b384c700ae 0x22ac25b81c50c9e 0xb9432180c10022) (w 0x20e46798be88343 0x3a1c43d84a10342 0x22ac25b88b30982 0x3044e780810022))))) (q (q (q (q (w 0x6846ac84c88343 0x3044e780810022 0x440e2887a8343 0x5e66c88178838b) (w 0x6860608d930341 0xa22250c7d9022d 0x27143ec80e113aa 0x304695886714da)) (q (w 0x3045ac89bf168a 0x2aec2b884a08513 0x12862c380e110c6 0x13264468c43103d) (w 0xcbc2df82650a31 0x193c3258e1d1dd6 0x15467c68d9c8a33 0x21442a88e1310cd))) (q (q (w 0x155428c87e10d5a 0x161c31d887b0942 0x19ac33f81a11166 0x36ba2a8c0c10512) (w 0x16bc2b78d971976 0x1f64108459b8aaa 0x2aec26445af93aa 0x171e070887b10c6)) (q (w 0x19fc0d088b30b36 0x154406082890cd6 0x154621385511e7a 0x3cf407085af1165) (w 0x166e06085511b4a 0x19fc2cd8da50941 0x22cc2a880c10512 0x15542e34289884e)))) (q (q (q (w 0x171c45944a19166 0xbf46d18927084e 0x15460d082890c86 0x109c4598a6d0b8d) (w 0x82c43f459b8182 0x8ca105c8730412 0x12942b385f7157a 0x1eb43c486ad0992)) (q (w 0x14643ee87df0fc2 0x1304743887b10a2 0x154431d85950fca 0x22ac32e88b30bf2) (w 0x109c25085610022 0x166c06081a10512 0x128621388b30b8e 0x2a6228cc67f0cd9))) (q (q (w 0x19fc28c86030c0a 0x30a2250c0c10942 0x3042508c6f18f6 0x29f2144c2890342) (w 0x128629f84ed07f2 0x219a28cc289117d 0x377443d8b41151e 0x18244608d1919ae)) (q (w 0x12dc4288d01103e 0x68406080111156 0x2be461445518a32 0x166e2a881a11ece) (w 0x230468c8bef1851 0x15442cd888d154e 0x68406088b30a32 0x149c59888f88a33)))))))) (q (q (q (q (q (q (q (w 0x33bc02245518a46 0xee41c48d808b37 0x1b8c2a884ef0b36 0x152c2a686970d36) (w 0x1c8c365872f0d5a 0x1f6c3ea87e100ba 0x21ec77582b10926 0x12dc45f88511a02)) (q (w 0xa2441c85190cfe 0x30400888ab0342 0x21a440a43899166 0x2af443d43b98fe2) (w 0x6d42e58a688a33 0x1b0c01484510bc6 0x2cfc3a587510eae 0x2940dac3f90826))) (q (q (w 0x13b4277818f014e 0x1d9c3cf872f098a 0x38743ed87dd0faa 0x28b429d84a50956) (w 0x4445584b70172 0x346c43388b30182 0x207a05cc3890182 0x21ec45f88510efa)) (q (w 0x17a444744139eea 0x8b419f8abf0826 0x1b5436886c30d42 0x6d426580670d9e) (w 0x9dc14481a1096e 0x1e7c3ed87671a36 0x44455864b0fba 0xe2478e85710182)))) (q (q (q (w 0x121c2478b3a845b 0x19c1028b9a8827 0x12ac2658b3b0c42 0x104c116841308d2) (w 0xe2413b8f1d0ae2 0x1c1c05c84d709a6 0x1f743d687db0ece 0x13bc05280a7031e)) (q (w 0x22cc32587d50e5e 0x444558867096e 0x2a5c3f842058182 0x3a1c3fa87f91326) (w 0x219c0d084c1040a 0x2e468d88b309ae 0x132a102c3890182 0x1b543a780671c16))) (q (q (w 0x63c05386a10d76 0x1d9c39784ed09de 0x387425b87db0faa 0x346c10285cb0b92) (w 0x219c05c84d309ae 0x9dc06080111156 0xcaa05cc8b30712 0x2f3443d418f8d56)) (q (w 0x1aca102c0b90182 0x186c64c8017190a 0x1ab42ed819d09de 0x1d9c37e87ad0e5e) (w 0x1f743ea87e1027a 0x19243278cd50fb6 0xae46eb8307096e 0x214445f881f02b6))))) (q (q (q (q (w 0x32d463389d2802f 0x5c19783ef051a 0x22ac459888d1eea 0x2f3414481a10022) (w 0xbcc05c82650182 0x8141c48f1d0ae2 0x134c41a8a2c802f 0x176c09e80e0845b)) (q (w 0xbcc1168016827b 0x22cc06080111156 0x200c1c480b904ca 0x20444988848802f) (w 0x15c0f78b6310a6 0x1ab419784c7098a 0x29143b387d70e92 0x1e143c1878d0f12))) (q (q (w 0x22ac25b8a1d020a 0x30414481a10022 0x135c1c480b904ca 0x2f3443d88b3002e) (w 0x131205cc0b90182 0x1d241a583490942 0x1e0c52287670fae 0x81450e81050f0a)) (q (w 0x5c26b80b90866 0x30400888ab096e 0x114407340179166 0x1b943ab8005800a) (w 0x298435086b71016 0x33d205cc4b70a7e 0x150c25586a1036a 0x1f743ef879f0f12)))) (q (q (q (w 0x214205cc4b70172 0x1e0c2a18b1d0466 0x1ddc3a481b58d5a 0x131c262805b0172) (w 0x5c2938523096e 0xcdc21980111156 0x22cc08283490696 0x346c0d0808b0fca)) (q (w 0x2e61c489930182 0x2e43b6896f0369 0x68404581050fca 0x22cc00888ab0a4e) (w 0x30468d80171326 0x2e61a4834b0712 0x214440f8387075d 0x150c30b8611117e))) (q (q (w 0x4f4627881e836b 0xf4c40188bf10a2 0x1adc36181b5079e 0x1e0c3ed864b0a7e) (w 0x25bc3b3894d120a 0xa240d086490ec6 0x22ac00b85270a46 0x3044c988b30022)) (q (w 0x219c1a4834b0712 0xa3a0dac0b9066e 0x6d4263805718d6 0x4445584b70172) (w 0xe247a2832f0182 0x187c09f87b28173 0x200c09e82f3051a 0x346c6eb84d70a6a)))))) (q (q (q (q (q (w 0x264c40f815b0aee 0x2e47a28851117e 0x1924428881f0572 0x219c19789931166) (w 0xa241c48017066e 0xf6a05cc0c10342 0x21446eb881f0572 0x193c3f086ad0a6e)) (q (w 0x56c0cb8290827b 0x207c17985770572 0x4d445f88511bae 0x68409e84c700ae) (w 0x5c7a289930512 0x1ab437e83891a36 0x193c3ed87670fc2 0x4445584b70172))) (q (q (w 0x346c43d88b30182 0x223200bc3890182 0x22fc4598017154e 0x1f8205cc8c10512) (w 0xcbc327813d97d6 0x214443488671152 0x164478e87e51006 0xe2414481a110f6)) (q (w 0x2e468c80171166 0x388c446413f8182 0x13044928803106a 0x15c4f6864e832f) (w 0x17846db8267065e 0x21ec1328197096e 0x4fc17880b91a32 0x444558389002e)))) (q (q (q (w 0x22cc26988b30182 0x29c0518b4c832f 0x131c2a5854d0626 0x1f543b386cb0e52) (w 0x9b419b82590fb6 0x22fc72488671c3a 0x2234269819710a2 0x2e468c813f10f6)) (q (w 0x22ac25b88b3002e 0xa240d080c10022 0x4aa00bc38904ee 0x3063e080b99326) (w 0x1a942a3841f14e5 0x22ac25b85e50aee 0x231c12884c111ae 0x207c45f80170f82))) (q (q (w 0x5c060883910a2 0x632095c6490982 0x2a1c361861f0b92 0xe3c1c685771f2a) (w 0x8ec3c888bf1bb6 0x25943ee87ad103e 0x23ec43d89e90faa 0x231c29988390256)) (q (w 0x235c45584330f82 0x192426080170182 0x3abc428412b884e 0x3d6a09fcd591eea) (w 0x4fa0c6c2510716 0x27a41a387db0e2e 0x4ac655883910f6 0x192426080170182))))) (q (q (q (q (w 0x3046558ea68183 0x130400b87c10172 0x3c2c43d412b8c92 0x219c1548f751006) (w 0x5c3e080c10256 0x5c3e080b91072 0x214205cc6490982 0x3bac3eb887b031a)) (q (w 0x20e400b87c1118e 0x2e408480168183 0x4944e881648257 0x1be423284af1006) (w 0x1b1c28f86150ebe 0x35c1cd80f70d86 0x1b6c391842f0492 0x14bc29689c3178e))) (q (q (w 0x138459d82510fb6 0x1f644288863067a 0x16442b0842d1c76 0x235c45584b712fe) (w 0x20e44d1860710ce 0x1f04463853313aa 0x1a2405c86490982 0x1a2475180170182)) (q (w 0x1a2459e80170182 0x32a060c0170182 0x219c43d832f0d12 0x1f6c52c89e90c9e) (w 0x18c26d8c450ece 0x22ac401888d1072 0x30400b84c10112 0x2442044c0b90256)))) (q (q (q (w 0x3bac3ed88030ece 0x30400b883911f6 0x3b5445584b70256 0x30609580b90982) (w 0x22406088d71d49 0x5c3e088c70982 0x3064548e1c8113 0x32e0448bf1002d)) (q (w 0x2244b787d70e3d 0x22475a8e1c81af 0x17b41c58b728257 0xb2c64c8cfd0dee) (w 0x287c08e8c490d2e 0x375c1688013137a 0x21ec44689d5103e 0x2c2464c89148027))) (q (q (w 0x15c46ed8a871442 0x4c63d896d117e 0x67c206805b00c2 0x3b5440184c5188a) (w 0x2594356888d10f6 0x1f843b386fd0f5a 0x4ac3ed87dd0faa 0x13043e088c7096e)) (q (w 0x22405c80170212 0x1f644ea81a88257 0x219c3ca895d027f 0x22ac0ba88d718f6) (w 0x5c3e088c70256 0x2fc404480b90982 0xa3a095c0170112 0xcbc2ae855b1bee))))))) (q (q (q (q (q (q (w 0x4ac315864f10c6 0xb2a0c6c08902cb 0x21ec2ba81978472 0x18406588bf1016) (w 0x131412c825d04b6 0x1b2c3978c45033e 0x151c3ed87d50ece 0x223440184db0256)) (q (w 0x22ac25b88c70172 0x1f0442884c102ea 0xbc406041a1802e 0x218c0c6832f05da) (w 0x30604481a10c9e 0x59604482df02c9 0x65c5438a2102b9 0x32c45f887b081a))) (q (q (w 0x67c262806100b6 0x5943ed8767188a 0x1e4c25b812b0a8e 0x22ac06080d70fce) (w 0x200c26d84c102ea 0x1f0446380b9111a 0x25b44ea4061802e 0x22405c80610ae2)) (q (w 0x103463d801280c3 0x131444688030196 0x155c02180890172 0x1bf43b384b70ab2) (w 0x1ab43ee87ad0fb6 0x15543ec864b0fc2 0x1f04463812b00c2 0x2e42608ed5002e)))) (q (q (q (w 0x2245f8813e8027 0x6243e088c712ba 0x130446b88670aaa 0x4ac03080131156) (w 0x278a009c0170172 0x10e2ac85570de6 0x2e400b81090025 0x1b0a00bc89d0027)) (q (w 0x5ba030ca21150e 0x2e642880899ab2 0x2e2060c2771371 0x1f044638dbb0716) (w 0x23fc3ea89650182 0x5a05cc0170fb2 0x376c33140c182de 0x200c1c589470197))) (q (q (w 0x3046ac8f7510a2 0x2f7a060c7c1118e 0x33b4128838b1872 0x5bc5908f0710a2) (w 0x1f04463860710ce 0x22fc06080b9002e 0x34449640b990f6 0x18f2060c47f0a3a)) (q (w 0x30426840d78d1a 0x241448440c18e12 0x259413f41098f86 0x4ae3e687890f86) (w 0x357209fc2511661 0x79a0aec7c3120a 0x45416e83550742 0x63616b8ba482cb))))) (q (q (q (q (w 0x38e1ea80e307b5 0xa720cbc6130bd2 0x11d20b0c161070e 0x1b8402241a185a6) (w 0x193c2238daa8353 0x1fa4559853b0c96 0x12c20dac7850fb6 0xc920f3c9970256)) (q (w 0x3241a841ef83d2 0x8b60408096840b 0x152211cc24305dd 0x9260398d1306ce) (w 0x4a44a981f70bad 0x44c37841f78d0e 0x1a1c1b78d8507da 0x7a60f4832c8227))) (q (q (w 0x311a12dc26b0816 0x189c4bd425d9e9a 0x1f1438a8ba900ca 0x19626c82c90c66) (w 0x22133c38316dd 0x145405e426d819e 0xb6413182ac817b 0xfac04380d284ff)) (q (w 0x34e13182d90102 0xa4c14782e9029d 0x324a144c35504ca 0x12ac0b3429d8736) (w 0x6562f3819482cf 0xaa61a685cb14b9 0x3252164c42f1e29 0x10bc18b826f84de)))) (q (q (q (w 0xb4e1d38da48597 0xb764db81cb155d 0x37b2177c83f0caa 0x319c4d5434d80e6) (w 0x2b9c66f43518842 0x186414f436789c6 0x1b0c10782a286df 0x11e023829e841f)) (q (w 0x11c03380c91c29 0x192a107c20f0d9e 0x1574659429f9946 0x15cc2f38cfe8547) (w 0x40c58e8a048707 0x15cc62583db01c6 0x178c7bf40e38476 0x38c424d840a8713))) (q (q (w 0xe3e56685bb0b6e 0xf6c11983431229 0x22ca119cc630562 0xebe3f587ad022e) (w 0xc9202fc67700bd 0x1a14290418f831e 0x2443b288b2879f 0x29ac45584b70026)) (q (w 0x24404088391006 0x4c46283cf009a 0x356444643d3884e 0x1fb43c48a2d07b7) (w 0x22ac29280e10cc2 0x244459889d118e 0x5c46243ef8c92 0x235c7cd83ee8827)))))) (q (q (q (q (q (w 0x22721f7c41300be 0xf4e46b8b6507a6 0x149449280a91111 0x1d9c3c488c71156) (w 0x149472a87e90fda 0xf4c02f88c71166 0x20402688d71156 0x2a67cd86490122)) (q (w 0x156c2d6800f0655 0x108675f80a887a7 0x2792223cf070151 0xb142bb8237190a) (w 0x21ec460881f1bae 0x253c276804b1072 0x1b2c3a487ad0d5a 0x1fa43f387eb0fde))) (q (q (w 0x227445f84b70cc2 0x22cc29284470236 0x3846d9805f118e 0x22ac05484270842) (w 0xf3c02683ef11ae 0x1fea025c6490122 0x14945b388310eca 0x320c3fe40a9896e)) (q (w 0x21d440c889b110e 0x12e0258412858b 0x1f621f7ce2f0fb1 0x284446044219422) (w 0x207c2108a1b1e06 0x26cc6ed85710112 0x231c41c887b117e 0x22602588fb0172)))) (q (q (q (w 0x23040708d7b1d09 0x38bc40f887b0476 0x20e447f87dd0f5a 0xfbe6b9887b07de) (w 0xfbc16f87b702dd 0x22602588fb0112 0x22cc19ec5250679 0x22446388ab1c5e)) (q (w 0x22cc19e88c687df 0x35ac3f38628867b 0x22cc29288c70fb2 0x231c1f788ab1f36) (w 0x15dc40f40898112 0x9ac05e43ef917e 0x108604488c50096 0x72c0fd81c30495))) (q (q (w 0x236a0e1c3630ba2 0xac0e1855f0102 0x1346ac8151155e 0x12c135862d079e) (w 0x157c2028b7e82a3 0x12c135862d009a 0x5442c88c9b1f36 0x15404488c50842)) (q (w 0x385c04488c50096 0x22613584210c5a 0x4d20a8c91b02e1 0x9ac6d741718e82) (w 0x4cc0f48ac88387 0x15740e9894a8267 0x4cc5b541e99586 0x4ce04483b704d6))))) (q (q (q (q (w 0x220fdc0dd06f5 0x7ec4d58da901a2 0x24840f481c30266 0x1f04025826b017a) (w 0x4ce04483b708e6 0x70e4d580d118cd 0x8740be89271f09 0x7ec5b58c67065a)) (q (w 0x9ac49081c301ba 0x2241db84730f82 0x17e044805f0266 0x319c01580cf0879) (w 0x146c7c98f9b1f0a 0x2241db805f05ca 0x161c01c405f84d6 0x3564172805f0c86))) (q (q (w 0x190c2b680388113 0xe6135805f0c5a 0xe845838359016d 0x34f401784f71baa) (w 0x18b400880390f6e 0x17c077826b0096 0xa9c5d040398112 0xac46d826b1bd6)) (q (w 0xb9c025805f1a7a 0xe2044c03905be 0x167c46040b7854e 0x14a447c8705037e) (w 0x176c0fe8a4d0a56 0x108c45989390082 0xc1c192832f03e2 0x7642a388c70602)))) (q (q (q (w 0x4ec09b811b0fb2 0x18b443187dd0f3e 0x34f404484f704d6 0x3bc46280110096) (w 0x5fa044c0b700be 0x12c31681ab0e5a 0x17c04482e704d6 0x3e4201cc03905be)) (q (w 0x2bfc5bd8deb045e 0x12c02f83010072 0xbf46ea403984d6 0x2c9478f8c9f0452) (w 0x29cc09c855518ee 0xe427b8d3d1e42 0x12e0088b210a02 0x12a02fc0b91071))) (q (q (w 0x4401c83c7186e 0x13fc1af404b8602 0xf1c025821f13a6 0xe400883011f3a) (w 0x274c23c835e8097 0x245c61b40898b66 0x16e4241835e816f 0xc6462c40cf93a6)) (q (w 0x22405b80cf0396 0x2c8475a8e9501ea 0x2261328aff0072 0x2241aa8e951c85) (w 0x106a044c26515fe 0x4443e8809f0882 0x33e17c859d0c86 0x29ac12882b514c5))))))))) (q (q (q (q (q (q (q (q (w 0x33c68988391006 0x72c6fb8d110062 0x2241be891d0656 0xe9c463804b1aa2) (w 0xf82067c03910a2 0x16fc71088b30d12 0x16f42dd85db092e 0x2bfc2ad845b063a)) (q (w 0x231478a804b1156 0x4461d388c71aa2 0x33c1ef83dd0c81 0x3d405b40cf8222) (w 0x2312088c0cf0072 0x7ec21d411b80be 0x247401c892101ea 0x1554044804b0236))) (q (q (w 0x16e2099c0cf14e6 0x2a6c10f8ec306ca 0x33c01c80790266 0x20fa03cc111123a) (w 0x124c43d41118cee 0x21ec53d88388267 0x1e408888c510a2 0x33c044837d0072)) (q (w 0x12c5778d0a80f3 0x16cc19580cf0112 0x12e48e8a7300f2 0xcac0258657107d) (w 0x247453980790b66 0x2dc20385bc8097 0x2bfc2ad831d01ea 0x12e01c80cf0096)))) (q (q (q (w 0x12a03cce211165 0x2bfc741404b9642 0x12e025831f1642 0x356c044c11b0a39) (w 0xc4768862b0aaa 0x105c26840cf8096 0x33c5398d1f0223 0xc94088891c819f)) (q (w 0x31840678d5106b2 0x11e42dc40cf8096 0x33e06781118906 0x18ac2ad804f01b1) (w 0x16dc1af891f06b2 0xca206ccab9136e 0xc406c81f918ce 0x33c0258c610222))) (q (q (w 0x2bfc6f5832c819f 0x18ac7b8891c81b3 0x12c55c80cf01b2 0x13c6888030819f) (w 0x2ae457f81cb001e 0xc3a08dc0cf0096 0x3c4c41c880304a2 0x214468880571d2a)) (q (w 0xc41978aff0072 0x231408d832701ba 0x2ae406781cb155e 0x1f2401840dd8096) (w 0x46e2da88f308aa 0xc409bc4010f91 0x18ac48e811b0906 0x33e06781cb01ba))))) (q (q (q (q (w 0x20e409988d31d51 0x100426880570e5a 0xc42e781f3118a 0x3ad4539832918c2) (w 0x169424185a918ee 0x33c025803910a2 0x24742038e3c81bb 0x72c192811b8c56)) (q (w 0x36471d80888273 0xbc590831b15fe 0xd5c1b1835d0396 0x22602580dd0272) (w 0x374044811b1741 0x115419140898096 0x3660278aff0ab6 0x10a47398d9b1951))) (q (q (w 0x2bfc2ad845504ca 0x37404480311a22 0x24742d88a728237 0x344406c811b02fb) (w 0x33c02580890062 0x5f2044c0dd1642 0x2c840448137001e 0x21ea007c0cf0096)) (q (w 0x29ac4288839049e 0x13446b8039118e 0x12e00786850cee 0x3372044c62b07a5) (w 0x3c0258517083e 0x18b448e842d123a 0x2c841b285cf0112 0x19dc7d686708097)))) (q (q (q (w 0x313445a40cf950a 0x21e428b881d17aa 0xe44288525106e 0x13400788d71156) (w 0x231a06cc04b1596 0x3bf206cc0d9019e 0x3b9466c40dd989a 0x94436584b710ee)) (q (w 0x22ac2a385550786 0xe8c428411b8e46 0x10b402688c70072 0x3743f4811b14e6) (w 0x2b2c02680d90a2e 0x231c01c88510096 0x12e00788d7019e 0x12e025800f0825))) (q (q (w 0x244009800f1139 0x244459400f8096 0x20e2025c89d0026 0x22ac0258525049e) (w 0x2144463804d11ae 0x227400988c50072 0xd6c487404b90f6 0x235c007804b0d0a)) (q (w 0x227400988c50122 0x227400988c516ca 0x1ec2067c0550097 0x36629d853d095a) (w 0x38ac03b80570265 0x1f6432587df0f12 0x3c42887c1084e 0x33c462891b0072)))))) (q (q (q (q (q (w 0x161c06b40dd8096 0x374213804b02de 0x33e63d8c2f019e 0x109c3168d2100ed) (w 0x35aa06ec04b04ca 0x109c0b7411b8fb2 0x3aa09bc04b0267 0x19820bec0cf0592)) (q (w 0x5f44598525075e 0x38409b80cf13aa 0x5f621388c7001e 0x5f40bfc33d1189) (w 0x45a0bec00f026e 0x1eb421388b313aa 0x2f34462864b0fba 0x4dc067817d16ca))) (q (q (w 0x1da067c00f01c2 0xc0401c807b1a2e 0x33c45584270096 0xa642b68a72819f) (w 0x133c216891d144a 0x37602580dd0072 0x37426884270d99 0x33c3ec88c50a26)) (q (w 0x20da025c04b001e 0x21ea067c6731c42 0x3c42880cf14f2 0x33e0258039118e) (w 0x3765308a551225 0x231400982c5113d 0x26244014117924a 0x4c0488516826f)))) (q (q (q (w 0x2e449a417d913a 0x23140b784331956 0x247406040b980aa 0x108c7ba8415126e) (w 0x12c0be80b900aa 0x308c02b84d100ee 0x21ec1588347019e 0x9dc02580b90fb2)) (q (w 0x231401c885104a2 0x624455817d00aa 0x1e446340c1801e 0x22ac06082f714fe) (w 0x3c3ec80e10312 0x154462804b0172 0x3c0bf407982fa 0x3c6db80cc8183))) (q (q (w 0x36a463440cd85e2 0xcbc1eb837d065a 0x6cc15d8105019a 0x15c45b4859f160a) (w 0x3ea44b6887b00ee 0xe442882651326 0x30407087d91b66 0x3c0c488ab118a)) (q (w 0x5f402a804b0172 0x1ab43ee879f0f5a 0x1f6432588390fc2 0x154462800f00f2) (w 0x3ebc41840cd82fa 0x3cf47ba857118b6 0x38403c87d9019a 0x5f402a800f118a))))) (q (q (q (q (w 0x12c0be80b91166 0xbdc53f80c080f3 0x2e40c488ab00f2 0x12c007817d00aa) (w 0x2e601c89de80f3 0x28dc025803914b5 0x2eda066c00f0072 0x1f7461187ad069e)) (q (w 0x192c0ec8057073a 0xacc26882511386 0x15c470d88391a7a 0x3340e78eb1103e) (w 0x1e442880c11156 0x3c6e988c501c2 0x2f344598039118e 0x28bc21f88c08183))) (q (q (w 0x15c440f88bf1b66 0xe442880c112fe 0x231407080790096 0x2314009889d001e) (w 0x236c0c787468183 0xf1427281ed0172 0x2444878aaf01ea 0xd6c34280eb1596)) (q (w 0x1924077804d1c1e 0x1e4025800f0182 0xe43e08b6c8173 0x2e403c804b001e) (w 0x207c06e88be8183 0x12c01c88511182 0x1dd2066c00f00f2 0x12fc34a819d0116)))) (q (q (q (w 0x5042f8870105fa 0x1e4c3cc86410c12 0x244c06286770df6 0x2db46eb8af102b6) (w 0x20e4680881f117e 0xe4428887b1182 0x22ac02583ef1b66 0x231402688b301de)) (q (w 0x38403c80b9019a 0x2542007c0c1001e 0xbdc4b94039825a 0x2a8408d87208097) (w 0x21ea026c00f10ce 0x61402685911972 0x1e633b8cdc809b 0x13602688c5030a))) (q (q (w 0x2d3c74a40b99a32 0x190c1d5807705fa 0x2e4060c5911dde 0x1360c28297009a) (w 0x12443ee87ad1411 0x374c2ba800f10ce 0x21ec45988c501c2 0x15403c40b98f82)) (q (w 0x19fc27240b98172 0x386c5bf40b98172 0x18f45f782f1018b 0x6e418940cd8c82) (w 0x1e7c39487af1f42 0xcdc24887dd0faa 0x33433f887306fe 0x224402a88c50b82))))))) (q (q (q (q (q (q (w 0x96407080b9102e 0x3c43380111156 0x1541d5404d809a 0x3a542ad81d48173) (w 0x14745bf84791602 0x1dc6fd80db099e 0x30402a80b91242 0x1f04008800f1a32)) (q (w 0x13614b804d0173 0x3a9a02fc05f0121 0x21ea060c7c1001e 0x1f0446386ef1c26) (w 0xb7c42882590122 0x33e00788670182 0x22fc1ea8ddb1d19 0xcdc1c2881f0476))) (q (q (w 0x1edc43d800f10ce 0x2443e088c7019e 0x13ec6948d70819f 0xb44428880304c6) (w 0x33c43d881f0572 0x244324800f0182 0x264c0b740c182de 0x33c099805e819f)) (q (w 0x5c048405f8182 0x190202fc05f002f 0xdf433840c18cee 0x33e007886715e6) (w 0x203c4188c830fe5 0x20408b8677019e 0x243443d88bf00be 0x129c26488b2819f)))) (q (q (q (w 0x231402f8bf30f52 0x2aa206dc00f10ce 0x33a06ec05f001e 0x16fc04980230e8a) (w 0x19dc54680e101ba 0x3c0408117124a 0x4445f824d00be 0x20c449887f28047)) (q (w 0x19dc06d880f106e 0x17c011808119ba 0x17c4594023917e 0x33e0078dca8127) (w 0x36e02f80551ba9 0x35a021c62b0085 0x39dc41040d780be 0x4c02f800f10ce))) (q (q (w 0xfcc37f40eb918a 0x214400788670772 0x3d646280930fca 0x1e5404980e10415) (w 0x3c7421388c501ea 0x3d60fa89b312da 0x109c320828300ed 0x22342568dfe822f)) (q (w 0x2214763412d93aa 0x149409687a712ca 0x109c04980ef1156 0x45c33b88c700aa) (w 0x21ea08bc79501ea 0x362099c9650cce 0x149406cc7ed0f12 0x19dc42888c71202))))) (q (q (q (q (w 0x3c4338a1313b6 0x109c08b80931d0e 0x3d43ca80ef1156 0x19a43f1812c8283) (w 0x21ec46383850a4a 0x24c00788670cee 0x31d20bec0ef1156 0x221a0bfc0930cba)) (q (w 0x200a0c4c7fd0332 0x22ac0078867037a 0x21ec0c4888d01de 0x243c428837d065e) (w 0x5fc46381790ce2 0x3bc455814102fa 0x17c2138e870f2a 0x50608b80f50126))) (q (q (w 0x22744468cc91155 0x1e243ca817981de 0x214446389010fda 0x27147d280810cee) (w 0x3c43381170282 0x38207ac0f50126 0x12ca07ac0f50f2a 0xc4208bc02b00e2)) (q (w 0x3d140d98cb51402 0x2ce422285470b76 0x173c44e84b709da 0x1f9c3958749022e) (w 0x5d445585250ba6 0x1e3c2c88faf04b2 0x2714040868d10a2 0xbcc07a80931e3a)))) (q (q (q (w 0x3c43388c700be 0xbcc02f8dd4822f 0x5f64aa8bee8283 0x5f40bfce391139) (w 0x174c3f687890282 0x3dd445585250102 0x3d4049811717ba 0x376208bc00f118e)) (q (w 0x19dc4e241418206 0x62608b841302fb 0x2a7c5d98d290521 0x63e03982f3001e) (w 0x66614a8de11085 0x19dc0c780210346 0x3b432180730c82 0x3c17981170312))) (q (q (w 0x55c6f840ed80be 0xddc57f86a303d6 0x440078de1050a 0x282c05c411780ea) (w 0x3d40078199022e 0x55e14388d4822f 0xa0423f8dfb1c09 0x5340a4815709a2)) (q (w 0x45c00786430b22 0xb7c05c411781ea 0x17c34680f5022e 0x18f417885908173) (w 0x2e605c80f50c82 0x1dc3218b4f1be1 0x2e402a8b010b22 0x80440f40b981ea)))))) (q (q (q (q (q (w 0x231c3c783ff0a1a 0x299428086771156 0x1f9407a809300be 0x96407680b91326) (w 0x45e007886710a2 0x6260078d2718b1 0x24840088e1b01ad 0x3a5426881170312)) (q (w 0x3d14580805f15fe 0x264c50840d78172 0x2e606b80b9022f 0x3a1c00780d912d5) (w 0x5d445588c70a4a 0x1e2466740d78126 0x1ff44438ee70fbe 0x23140098e1d10ea))) (q (q (w 0x17c06b8a8d0cee 0x3d405c80ed0126 0x3a0206cc117001e 0x3ae46280eb0026) (w 0x370208bc0b91139 0x388c40b41898e46 0x1d0c3c28d4d0333 0x17c16388bf0312)) (q (w 0x3c433837f0126 0x364401811710a2 0x3b405c81751156 0x1f9208bc87b01ea) (w 0x3b406c82af1796 0x309c3f4419d822e 0x231c3c785250cca 0x3c43388510cee)))) (q (q (q (w 0x6243f441a38126 0x1e3c292866507fe 0x22ac049805f118e 0x207a0c4c00f10ce) (w 0x22fc43d88030e7e 0x6243388a1506fa 0x22ac0d188510126 0x68c563817501d6)) (q (w 0x45c07680d901d6 0x2e40ba88ab033a 0xfbc51740b981ea 0x1c943cb8db301c2) (w 0x96405c80f51252 0x1f94007886710a2 0x264c40f800f1c92 0x14940b1896a81b3))) (q (q (w 0x36cc049800f118e 0x3b605c80e101ea 0x374c0e2813d0ca1 0x15c40768677118a) (w 0x3644c989a11366 0x3d2206cc0b900be 0x1f5c2f789570922 0x9643778bdf0b32)) (q (w 0xabc16f88510f1e 0x264c4628dd50fb2 0x219c00880ef118e 0x45e05c805f001e) (w 0x22fc08b80d91155 0x3d427340d981ea 0x934076411781b2 0x45c33b80d901ea))))) (q (q (q (q (w 0xffc05c80ef1156 0x3c08b8677118e 0x2e407780f500be 0x1e040cc87f081db) (w 0x114c1ff81cd02b6 0x231c3c7852512ae 0x3d4070809300be 0x2e407788ab01b2)) (q (w 0x3b442882590fca 0x205a08bc00f10ce 0x219c40c87f1037a 0x3a1c07788ab001e) (w 0x1e9c6218890827b 0x4f40ad841d1266 0x219c12c80e106fe 0x182440a413d801e))) (q (q (w 0x13409e887710fe 0x1f9412c8117117e 0x3bc12680ed10a2 0x3d4049800f10ce) (w 0x2142076c0d90172 0x3d44864117809a 0x934430811701b2 0x3c00980b901b2)) (q (w 0x22fc07688c501ea 0x3d445f411781ea 0x56c66f87f0827b 0x9644ab84530dde) (w 0x268415788510f1e 0x231c346813d0c82 0x3c43380e1022e 0x2e407a809300be)))) (q (q (q (w 0x35a076c0ed118a 0x30446240d781b6 0x36417880d70026 0x30644e80ed01ea) (w 0x231420185710421 0x35c06080550c86 0x36407682f101c2 0x30605c80f50126)) (q (w 0x316c44340d99f5e 0x3844628dd30026 0x45e0be80c081db 0x199c3f6878902f1) (w 0x21ec08b88c70a4a 0x3b4070800f10ce 0x36407a81751156 0x3c742b880930172))) (q (q (w 0x2ce460040d98182 0x231433b88c70a4a 0x22ac44e8013096e 0x24c007886702ea) (w 0x3d44e280b91b66 0x26ec0c740b98182 0x2e606080d90172 0x219c060c05f0002)) (q (w 0x2e441c40d9801e 0x45e05c815081eb 0x94c09ec71710d9 0x1c5c2e1892a82a3) (w 0x230428c87431f06 0xcc411d8803026a 0x20e425f84bd10f6 0xcc409a416384f6)))))))) (q (q (q (q (q (w 0x20e412983f710f6 0x207c2b08db302c6 0x3c433809300be 0x2d2454680e10172) (w 0xfbc00888ab0cee 0x15406c80550ac2 0x1ab4040813482c7 0x387c02f864f0fc2)) (q (w 0x2e40b1800f118a 0x21ea09ac89d07b6 0x158405c80238046 0x219c00081350866) (w 0x58e05c805f001e 0x58c17280db1139 0x3745468ce881b7 0x100c2538c5a81bb))) (q (q (w 0x2040498055118a 0x15842ba889d0866 0x36e06d8163026a 0x149409681330f4d) (w 0x140451180e11156 0x231c049800f10ce 0x5c2096c117084e 0x231470f883917e6)) (q (w 0x219c08b8081025a 0x22fc02f80b9001e 0x36c45f411781b6 0x1d0a08bc1171b26) (w 0x2046b98e79027a 0x21d444f82530662 0x219c06d81171066 0x36e05c8093001e)))) (q (q (q (w 0x18c13a8c430fe1 0xcc40a8871b0f56 0x45e12984c11d0e 0x1d5430f833b0871) (w 0x50c29185270f5a 0x1d943b484ad0e36 0x2054104806312e2 0x45c3fc889510e6)) (q (w 0x17c007886704a6 0x2e413d84c11d0e 0x231a08bc093096e 0x1d942ed8525150a) (w 0x231404984b7022e 0x2046b984270026 0x288c077411781b6 0x4c46281171156))) (q (q (w 0x20e4040880301b6 0x19dc06e40ef8172 0x2e402f80d701bb 0xb9426080ef02ea) (w 0x20406d8013118a 0x2a401188c681af 0x2e406b88bf0102 0x130407781751156)) (q (w 0x372011c0db0126 0x4c46280b900be 0x36c26080ef02ea 0x219c0118d590002) (w 0x8e05c805f001e 0x2e44338e7f0001 0xdc2054c00f00be 0x4054805f0b16))))) (q (w 0x2e402f800f10ce 0x3384677887a8153 0x8c42888671e7a 0x1ab43ed87230b16) (w 0x231470f864f0fc2 0x2a432e8d390172 0x6bc093001e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1144037462735388731),(2,3858478138927570454423595519849804646370738197),(3,224854557343762),(4,981874339568910491),(5,981891931754954907),(7,2039995),(8,2089179),(9,16711131221),(11,16711950548),(17,16711680183),(18,14130750949348447100983),(19,69822948220969),(20,224855228514332),(22,117111411605656),(26,3858478138927570461853956096910640642932310037),(28,128654538793125),(30,76773873942032803291283615),(33,8523418180336443785369),(34,1270046982769172501),(35,11437260579666835709971),(36,128108541468858),(37,139104932602025),(38,77078208514926342950412343),(39,106663500800149),(40,586847658626514359212085313688),(41,139104932602037),(42,139104932765865),(44,11363487116369768685587),(47,16711950528),(48,117582129842008784969932846),(50,36573843348955968985014301),(52,10182981076687983411221),(53,8523265060148136452249),(54,9408681746941068206234),(55,9335110964320407085237),(59,14295826580),(60,9408979025202230395048),(61,15503679641),(65,9335110973667598205121),(66,129204898644130),(68,71637525804301904147398813),(70,9150269673678358126647),(72,16711950460),(73,16711680096),(74,84628054274731380652056584),(75,7416460412427028340857),(78,628944268980429152535043571768),(84,139654688481472),(85,140203705950383),(86,139104932815041),(88,9408897926870947217567),(89,140203504623791),(91,8818602118711533289630),(92,16711680181),(93,127007083389107),(94,1139527816263909539),(95,4021836106215918444572),(96,1144051207436042299),(98,128107400298648),(101,1720514704155926590),(102,140754200207529),(103,1144051209583624360),(105,67706967197418981246279856),(106,633901471185425953764293410992),(107,136902688112809),(108,139654688407720),(111,1697892797606461495),(112,16712024175),(113,35810893939061172135690204600386142714716685172777),(114,115463041669793476415594524),(115,856739739813442738857416294421),(117,9298280526017948205208),(118,76171514168229219823059041),(122,16711680052),(125,12987079838376420171801),(128,12986944728738130272281),(131,11806208975238779568175),(132,1697926882466922551),(133,70126220951325229083672742),(135,37222684248047669464355660997352497211),(136,130857655967914),(137,76472860044298904206246057),(140,9335110964320407027865),(141,27986313341),(145,4686036011203349536871),(148,139103993340097),(149,1697926885017321503),(155,45942797090045408041164853),(156,8707921653169563066541),(159,1396146674501853231),(160,3579019672856392245281),(162,1747420847360221218),(169,579425459442407026887769653397),(171,8670929080880995778709),(172,1878057675569782834),(174,1697923584133357621),(175,13208364209916567019555),(176,93695551342177711003418671),(178,68009198638809090744451225),(179,13577366648683770945613),(181,71031291808899631072706723),(182,1148554809949610153),(183,136904298897608),(186,136904634491092),(187,8560329679583434801315),(189,100067035119783),(191,1585383630489526366),(192,118488824206714809048744001),(193,109963444289560),(195,1342130966160039973),(197,113645225834397578551697473),(198,732897077100240021768232026137),(200,1531273906991308868),(201,13577299091390355578949),(202,118487717330021039580389464),(203,970641708960975439207005126712),(205,7859182273494592553113),(207,12544182333624451440713),(208,864783497633407033),(210,77078356106899379256303797),(212,1769946541407297557),(214,70124486763725866201800840),(218,1039908021006615114665756721204),(219,29319255323512129057988617),(224,36573843236356631646584852),(228,1139540463869141155),(231,136904768495769),(238,11806208975238511042597),(239,1657385142991847469),(243,7748813913772566174358874423296024),(247,8043636202882848866459),(250,15638257845),(251,1139534413736353957),(257,210015244132399),(258,22971952030670855738851349),(259,9371999958216127406176),(263,29233489513225319995195104603709084842662048235541),(265,128452426897000134244384806),(266,11879669928),(268,77380587377133459514654880),(269,792310945099015232005712838704),(273,579425458261770326186840719410),(275,9372081033455318335657),(278,905329640121507961),(279,1058448729051619482),(281,6490564214786651952120659947274268),(282,886403455987681030135773323305),(283,13577299093040092520489),(284,8265100722255575720089),(288,109959283679317),(289,905329640121639065),(291,1067459227311104178),(292,8301994206004948312217),(298,11363739314099805511700),(299,11363577186163292930067),(301,8043708262126758322346),(302,76472380352385195277770904),(307,792310944582434339248228605977),(308,4464580490232441970761),(310,981888633555632283),(311,1040437629546848425),(313,7121285485099954290847),(316,102763159216205214754709555),(319,869299193969549478),(320,13624737989),(324,7121285485099551572116),(333,64382458077957500022702242),(334,1720444883556556847),(335,114860939934220948762894368),(337,1071986469458370723),(338,959377234502000793),(340,37783396443450692686225453),(341,100066833408057),(357,127006546518185),(358,9445872482560035299477),(361,1148547113099468987),(366,626469599672591155348932886715),(375,76473339799267404219383995),(378,77379554359468630784417945),(381,756673461237563445),(383,5030565002197725974164590453653668),(388,16980287578),(395,113262651236535),(400,869297544567791779),(416,208915598368797),(418,96717644530288698027581469),(422,7859159751647963717785),(424,77077064627628293817278617),(428,112163139592379),(431,112162871140533),(435,309521583406349527972099579929),(436,869294245160394905),(438,139103321989309),(439,6896786824639509974445392027639828),(440,9372067513310050427049),(441,1139511872942653597),(442,105557210390581),(444,123159530381401),(449,13577348633185682726991),(452,13577290085840837943343),(455,5152316418058797682647630043562154),(456,1765453939111059511),(457,102816283967647),(459,1720444883556589615),(472,93699573304412209983160382),(473,17114292407),(479,140203705950367),(480,140203504967873),(482,15906717853),(484,628943666177924508726330835105),(499,36574064795469741308780599),(500,16913375389),(506,77379997081325300033585312),(509,229252805451826),(517,7600905337914900496554),(521,16913473748),(526,1022571721747150181550805934121),(530,9408879919618994905257),(536,32342565983224481504968745),(545,51509674169985534392068573060699299858),(548,13020618914),(550,869299194237984938),(556,17114710175),(561,207273647194216),(563,1693419986854805529),(571,208915598319661),(573,9335174021312796868760),(574,1153045213491036320),(576,76171108344370895294890181),(580,98964167139381),(581,210015244394575),(582,12175328522440708546626),(586,8560298168681439461512),(594,1585320401255989327),(596,83419239239165634297397269),(602,4685936918816468049945),(605,38388007003775089955766331),(609,762597965935600999125800624178),(652,105563317608481),(671,25502392397),(672,106390158035979637336055839),(676,6936791018366443921556),(679,1697926886896394299),(681,14905446649199556313122),(689,92367097372725),(691,12986944727089064452127),(700,109959283810407),(701,13208440771110232514598),(703,4464548950739855417369),(704,959370087005331609),(715,213330758180923),(723,1693479915003781176),(725,4686017990757257322551),(743,139104127639708),(745,14094177265709348806750),(746,140203706294465),(750,15705358447),(756,215511728971806),(760,1878059874593038386),(761,93696437038120666986373161),(762,1720444883556638767),(763,38085258972482823352860702),(766,1062978720179380399),(771,92367500042293),(774,945879886450947027661186547759),(775,4686017987457850138680),(782,77682855977731791095398459),(795,102265856712757),(802,71939757254701411655188634),(803,8707921672961711882405),(809,9408686257138100986029),(812,4464598507928680857648),(830,16644636777),(841,3800475159739217780754),(842,213859441066002),(843,216058464321554),(844,22971951976621062603735068),(845,218257487577106),(846,220456510832658),(847,222655534088210),(848,220457182003228),(851,66526963810377),(852,3481897),(854,3547457),(855,227061969969262),(858,3252489),(859,213310356422684),(860,216059135492124),(861,217708402933788),(862,220457316237342),(863,222656205258780),(865,213860246470686),(866,3542202753600092225566),(867,217708537167902),(868,1860040527677186083),(870,13691846853),(873,3252501),(878,3514649),(880,3219739),(883,210015244214319),(886,235302065684530),(889,873797844385079445),(890,140203705983159),(897,3186987),(901,4464494904794943995929),(902,167680758104094),(904,126457259958377),(905,1139527812236714079),(906,3416373),(907,3449141),(910,8486074284391692673097),(913,3449143),(915,272378244514564303574016606249),(917,3416379),(921,3219773),(924,23576414949485369715179550),(926,7890714022367577188123653593120794),(932,3416411),(934,16980385882),(938,3481929),(939,3187019),(940,3219787),(942,229254751731762),(944,29017208394613598349262876),(947,3449173),(949,3514709),(951,1878059875398467634),(952,1139516821147672730),(953,4686017986907892858936),(957,16644374633),(959,869297544769216676),(964,3514721),(965,140204712665271),(967,1144019870952112191),(968,562985691710398505),(970,15772475573),(971,3481959),(973,3416427),(977,210473383425532540429361463324),(978,563016479780905013),(982,3481969),(986,11806208974139200823337),(988,64079857656643871738970264),(990,4464607518428148195369),(991,83568588398613),(992,17114800353),(995,544988887534542873),(1001,123155503849561),(1003,3416445),(1004,15704498285),(1029,470965917450376662092883498898317918773266),(1037,7121289989798891954336),(1046,1153060608600187061),(1055,1153060608600088763),(1056,623991300118846993629502046260),(1058,1148557009039925429),(1062,206716306989129),(1070,495234048212214190529300586537),(1073,25503285373),(1080,8486258947371389780024),(1089,229256563433501),(1100,126456118951960),(1104,33551639448860288771932188),(1106,12175328513094859710533),(1112,1062978719843999914),(1117,869298094457921700),(1133,7859218306139835039896),(1134,16644882537),(1135,57496007535188541426700333665955037212),(1136,22972025817643301749407765),(1137,1035944470648791124),(1139,864791195288543289),(1140,1117015867118518361),(1141,206716307038296),(1142,117111143178393),(1143,873799494927712418),(1144,206716307038264),(1146,13490307230),(1147,25301065836),(1148,215509513912350),(1150,31132717844420014532444178),(1151,1711436585125814325),(1152,1720444884026351671),(1153,869299194237984922),(1154,3383607),(1155,841825826218378912262504415266),(1156,1396185707433099319),(1157,61662338072320388378099860),(1159,77380587561803036952789180),(1161,1612347497383387177),(1162,2878034374362090684444),(1163,140203773485214),(1165,136904701190297),(1166,13020651699),(1167,139101912670395),(1175,140203705983135),(1179,140201558532283),(1181,17047568495),(1182,8560329705973794463902),(1184,13577299093040092684333),(1185,98966516727957),(1188,112163139592373),(1191,1558297154224300058),(1193,1153060608667033781),(1194,9482765981702570713241),(1195,38387453335714659312222246),(1196,1720444883154198590),(1197,140754200043703),(1198,15704514671),(1199,11946778787),(1200,4706088536082561945644639861358728),(1201,4464607518978239905880),(1202,3383679),(1203,3137913),(1204,207266465562686),(1207,3416405),(1210,38387859308217061452742711),(1211,206721608786008),(1212,109961431023670),(1213,4464508429339667660820),(1214,1148524020402397338),(1216,4612231011162810392605),(1217,563016480854605880),(1218,1153058409308233897),(1219,1153060608532717725),(1221,36573806514019564524101685),(1222,1139515171880214682),(1223,103366442524835),(1224,210015244378174),(1226,9408974521052444491966),(1227,3449209),(1228,12987079838376621842457),(1229,572023680042254392),(1230,140754200043701),(1235,7464199113295060534023777998610465),(1236,140203236532417),(1238,8781695141208057634921),(1240,1720444883556900943),(1251,1720444884026400823),(1252,4464580488583174570052),(1253,4686017987458051539006),(1254,9334921797192333541524),(1255,140204444229815),(1256,84627943648308485461114905),(1257,846779546430947482),(1258,13423149161),(1259,13825925294),(1260,17114603713),(1262,7121298996998348071081),(1264,824258248819630228),(1266,32342123319906909152313362),(1267,633902076091179209434537353301),(1269,1697905443735224340),(1271,1693419986250801177),(1272,11363739320698083385380),(1273,11363460092572981239833),(1275,14093884488297558319159),(1276,869297544567791780),(1277,11806208971939237896224),(1278,30830043577578349324943378),(1279,15705145547),(1281,1720514711337255094),(1283,38386973850978080128409625),(1287,792319408539014751439955533856),(1292,210015244607582),(1296,1720444882751332383),(1299,9408708772937214582953),(1301,69520097636390697002270847),(1302,1585320401457291337),(1303,108202919607636519910039593),(1304,93090424309049696622772249),(1305,959377232421396628),(1306,1693419987324903509),(1308,855787295844262058),(1310,7859231816389833957545),(1311,196819762872423),(1314,4612122919274195419168),(1315,563016481123401784),(1319,7859141737248246145160),(1320,855787295844245658),(1321,123156108107928),(1327,1769956439361036347),(1330,1153060608600088757),(1331,1720444884026400827),(1333,139653010899039),(1334,140754603040999),(1335,572023680042516568),(1336,38387859380283454134116440),(1338,1878059873988960291),(1339,15503679671),(1343,140204444229816),(1344,15168135351),(1345,115463631965586241928658984),(1347,1720444883556851791),(1350,140754603040951),(1352,58337681405931763935813792),(1353,102266796671027),(1354,131407344877727),(1358,15385025960270732156983),(1359,959377233696678041),(1361,14094366441079262945371),(1362,129208119943349),(1365,1035951067718557792),(1366,16980385964),(1367,16980287660),(1368,1076488965346123938),(1370,13208337187767436369961),(1371,11437553349376742957087),(1372,1071985916682657955),(1377,1058450378654703779),(1378,115461049885357061880930398),(1382,71335294344894647226482863),(1383,7464694290217468974271420028043311),(1384,123153825914971),(1385,1148524020133961894),(1386,7158192487895150117023),(1387,1720444883153985567),(1388,1720444883153903647),(1389,11437481256048577101871),(1390,208915598319645),(1391,1585355586030731344),(1392,1067481766225600674),(1393,8670825501939333480621),(1394,84628054252211733449089043),(1396,209465085984824),(1397,4612231013361833705528),(1398,15504007317),(1400,810740296265965623),(1402,1040437629345521833),(1403,1139516820879220900),(1405,1117015866313211993),(1406,36573253053150557477511193),(1407,15772180658),(1408,15772065955),(1409,14093884482799194824759),(1412,210015244263471),(1413,8301994199407677218969),(1414,14094366416893698367582),(1415,1720444883556638775),(1416,1067452629435916436),(1417,623986162626835490324117602457),(1418,1058449279075770522),(1419,13577348634285529899081),(1420,819747501359702073),(1421,7859182271295569412253),(1423,871539107576417596202794844185),(1424,15772115107),(1425,4464548965035050205204),(1427,11437260581316170539046),(1428,7527113854721228750996),(1429,13872771297529086025832),(1430,105565599555647),(1431,4464508429337922805779),(1433,1693419986855043128),(1434,1765463286167887918),(1435,22971951954095916701679640),(1438,140754200043673),(1439,2804229396314603143186),(1441,1153060608600088769),(1442,140754200355017),(1445,1765480880367058974),(1448,12215083160),(1449,218259165700130),(1450,1657421977034227792),(1451,140202833617086),(1452,140204444229785),(1453,869297544567750809),(1454,11806208975238712434729),(1455,12544222866021097578521),(1456,14093884482799194873915),(1464,1153060608600088764),(1468,13577348634283650588713),(1469,15772082339),(1470,4686017990757257560120),(1472,1585320401457192985),(1473,109962438058089),(1475,1646694),(1476,14094897809208430493775),(1477,124835942883499305475727394),(1478,13577299093040092782665),(1479,1035951068121260128),(1480,71637488735172821102379162),(1481,1720444883556589623),(1482,4464607521177330122808),(1483,1720444883825025079),(1484,14227824723),(1486,1499160),(1487,5192923326925131601651703771250868),(1489,12544222869319833788441),(1491,139101912670389),(1493,589330793994095834606241013918),(1494,96717644530287048760139807),(1495,105561236906039),(1502,1058470169394167970),(1503,1531272257522278419),(1504,1040437629077069993),(1505,37783396411918896480059445),(1508,164712784203381060304669810682378391371804),(1509,136902688047273),(1512,15503573150),(1513,105565331071033),(1515,15436079215),(1517,1892424),(1520,216059739791394),(1524,12544470570597874286645),(1526,38388006895682099278700597),(1527,140754199847065),(1528,136904298733749),(1529,229256563482677),(1532,1693459025222377560),(1533,140202833617079),(1534,210015244525647),(1535,933440038918575794455566622783),(1536,1253430),(1537,140204713033953),(1541,17114833089),(1542,1720444883153936415),(1543,14463967798671240970270),(1545,140201558532279),(1547,37781219524965469725827122),(1548,9334921800491271078058),(1549,1148557009912422631),(1550,693326214350858766404102070292),(1551,6936791021115491508372),(1554,8120705081),(1558,2089050),(1560,124808261599429),(1561,210015244607550),(1562,7859231815839272812713),(1565,846779545894019226),(1567,792374714829109685930913316909),(1568,13577299090840599732272),(1570,1531273906991308820),(1571,1139513522209980564),(1573,7261894951168312435797095747092527),(1574,15772475579),(1576,140203504820414),(1577,10330613577174810533913),(1578,100064081485887),(1581,4612181473767006675017),(1583,1032282),(1585,2878034384807786692636),(1586,569510453373624978173438951476),(1587,14631010459),(1590,13020602547),(1591,1148554809680863401),(1592,1396218147589521463),(1593,140204712976577),(1596,1139516820879220884),(1598,954870333856481429),(1600,1139515171880214698),(1604,856754247476720975063967506451),(1605,869297544567824553),(1608,206716306915401),(1611,210015244181551),(1614,208915598417949),(1616,14093884482799194873911),(1623,855785096552456355),(1624,7859159751647963676825),(1626,11476992165),(1628,140204444549313),(1631,7859128224800700661913),(1634,4612172439626495467540),(1635,1531278305037819924),(1637,11363757335096324431908),(1641,846777347407716521),(1643,140754603040975),(1645,842274297670394025),(1649,2097407),(1651,12544182333624451047449),(1653,71335294173757310892351652),(1656,64080005244108910235967640),(1660,13872496532316513378359),(1661,1148541613997826201),(1664,12215287859),(1665,210015244574782),(1666,126045163873535462872596498),(1668,207265123336295),(1670,105565196853305),(1671,1153060608599826522),(1673,15101239468),(1674,1148521271623303343),(1675,100066162573461),(1676,140204444573889),(1677,140204444229813),(1678,127001713975385),(1680,1040456322788008085),(1684,1135012671898730661),(1687,4612231011161266937912),(1688,206716306890825),(1689,15101239386),(1691,93695551328668561455898671),(1693,4612172461069321281586),(1695,32946032777861764011687964),(1696,126455112474729),(1697,1558295504554115098),(1705,139102516650165),(1707,864791194214801465),(1709,9335110951675620638893),(1711,1693419986049474585),(1712,105563384913977),(1713,1022434225549492373),(1714,196828017287272),(1715,9408668240540568248486),(1716,97318457376933),(1718,855784546662473897),(1721,136904701305001),(1723,1040435979809628329),(1726,869298094726373530),(1729,1117019715409215577),(1731,8523323609692205654185),(1732,1693453525650972760),(1733,1139537712271237289),(1734,130303403532450),(1735,100065759666233),(1737,17114652855),(1740,1693476617408675961),(1741,13825851545),(1744,1139527815861182617),(1745,15503630515),(1748,1148546563276267675),(1750,51509674117993261889267651377434443794),(1753,15705358435),(1756,128658296529007),(1758,7859182273494592667801),(1763,7121289991998116544671),(1765,1144037463138140328),(1767,13872816334623797616744),(1769,16913350765),(1773,17046560871),(1774,105565196886077),(1777,12080586809),(1778,123153423212629),(1779,7121267470700773654676),(1781,986394983572717723),(1784,959373385405841557),(1785,100616992211102),(1786,100067638714425),(1787,13020446869),(1790,11584848046354197815322),(1793,13490307225),(1795,1693419987324641335),(1796,918837140468826260),(1798,25503432812),(1799,139104932602009),(1800,139104932602039),(1803,127008828219554),(1804,1139547610426122409),(1806,208920095703165),(1807,864793395117137981),(1809,1585320400047841305),(1814,9371900854832117121108),(1815,129208119943351),(1816,628931575333132726761755623594),(1820,1585377026507522133),(1821,129208120000699),(1822,8707921672961711890605),(1828,105565600006207),(1830,115461049885357062149365854),(1831,945855711513664509613915856992),(1835,1720480623255085150),(1836,905329640255955102),(1837,15503999163),(1839,15503630499),(1845,14094348402495188885598),(1846,1720477320760508481),(1848,1720514708115996782),(1850,5030513005693503166717893411012756),(1851,7822284278442500808763),(1853,846777347407683748),(1866,1058463023441027221),(1867,76775054641742661075501208),(1870,1035932929870848162),(1872,563016481123401816),(1878,8707921675710759395486),(1880,959372836052836505),(1882,15168135349),(1883,1058450378587398298),(1885,8486367065098930667583),(1888,76171477274750962975580248),(1889,846779546229661850),(1890,108205576227017358930927714),(1892,116561655308377),(1893,1008922878186299481),(1894,1720480622986649694),(1895,1697962624849797214),(1896,855786745685713044),(1898,116561655562329),(1900,563016480854835260),(1902,7527140881267734954138),(1904,8634085142771884965977),(1909,208920095654013),(1913,12544182333624451244061),(1926,15772082357),(1927,207266330976285),(1928,7707630123940124206880991633326124),(1930,113262651236539),(1935,13020446873),(1937,77379554359467530467483801),(1938,71335294173751263377039523),(1939,7822320312739561152576),(1943,96718529974004236287385648),(1944,873802793664045225),(1945,873804443334140073),(1948,140754602827983),(1949,954852741670437013),(1953,1612415117818658914),(1954,13490364595),(1955,83571004612693),(1958,116558635663509),(1959,13490208921),(1960,93090424430653484034334749),(1961,9408893446362339197102),(1962,7121289988698977624212),(1967,6198569915266183422007),(1968,6198569915266116280373),(1971,1153058407294967977),(1972,77380439839214611034759221),(1974,14094370921041806483550),(1980,1044962122311016623),(1986,70729171052474814881349786),(1987,61146719128683379337840900113948721180),(1997,15772115127),(2007,136903493329049),(2009,959374485789884569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c41987911031 0x3c433837f0172 0x20e206dc02310a2 0x3c43388bf1ec2) (w 0x2d1405c802310a2 0x2a406d88c50cee 0x210206ec87b01ae 0xdfc33b88c505f6)) (q (w 0x109c43d800f10ce 0x35c01188510152 0x387c7af40a98172 0x214405c800f10ce) (w 0x3d8443340ef8046 0x214406b887b001e 0x2dc441e41178046 0x3194407832f0862))) (q (q (w 0x2a4c07788c5022e 0x2bc4007886706fe 0x2a4428842710f6 0x2e401180d701ba) (w 0x382054c427117e 0x242442e88c71836 0x1d043918bf3118a 0x2a40498b5d0e86)) (q (w 0x3c433833106fe 0x22fc01188510562 0x15460b88c481af 0x219c1bf80b91526) (w 0x8c42882b1001e 0x35e07a80d7103e 0x2a42b0804d0181 0x219c011885101ae)))) (q (q (q (w 0x1a3406640c1801e 0x158402680c100aa 0x8c428805f01ae 0x2e7a026c87b0152) (w 0x17c00780c18cee 0x336008804d0172 0x5b4066891b01d5 0x3a5a066c04d0046)) (q (w 0x3c02f80cd1236 0x3b2066c04d0172 0x24c02f800f0182 0x4402680a90172) (w 0x4c06d88748183 0x3045368677118a 0x33405489d5009a 0x30645f80cd01b2))) (q (q (w 0x174c3f6878902fd 0x2a404988c70a4a 0x15840ba88ab0046 0x24e007804d0182) (w 0xec2066c67717dd 0x193c73b87db0e46 0x2e446280131c3e 0x3c433804d0046)) (q (w 0x22ac054810e81af 0x134060856102ea 0x2e4007802310ce 0x24c066887b00be) (w 0x24c06b807901ae 0x8e06085610152 0x38431e85710e4d 0xabc68c88bf1b66))))) (q (q (q (q (w 0x2a4c33f8b4514fe 0x273c4288d1b001e 0x19fc7b3881f0046 0x3da4433404d8046) (w 0x219a02fc023001e 0x1e6011800f0c3a 0x24e01182f71795 0x20e4463807900bd)) (q (w 0xafc4ab405f8126 0x24c40f85e502b6 0x8c02f82a51006 0x219c428839504b2) (w 0x109c45f88c7001e 0x8c0438e5880f3 0x2a621183168127 0x13402f809300f1))) (q (q (w 0x3844209404d911a 0x11ec000405f8046 0x104c707804b00a6 0x8c02f800f10ce) (w 0x32e4011404b809a 0x12dc09b822280a7 0x104c487832f113a 0x9643e080111156)) (q (w 0x26742c5800f10ce 0x34642c28db30cfe 0x13402580530046 0x14c707841280a7) (w 0x8a026c04d0046 0x12c0268851139e 0x13638e804b911a 0x14e45588c70a4a)))) (q (q (q (w 0x131c41c8b590f7d 0x36cc54986ed0ed6 0x1a1425b800f12b6 0x22ac0118013118a) (w 0x3464029804b09a6 0x24445980530046 0x31431e40538026 0x8c3448b3d00bf)) (q (w 0x1e4029889c80f3 0x12c219802c80f3 0x1e603c88b2805b 0x8c33f8b5900bd) (w 0x23145f6883880bf 0x219c428802d1c1e 0x231c4558023001e 0x200a016c07900be))) (q (q (w 0x1e4292804b096a 0x17c04088c71156 0x2e0444c4093805a 0x24c41d8bf30f06) (w 0x14940168e11118a 0x3c433805f118e 0x1e4455804b0046 0x28aa016c053113a)) (q (w 0x73c321837105c6 0x8c2998175001e 0x14e0168011118e 0x17e01684f702e9) (w 0x3c459804900a5 0x89a016c05f005a 0x3c43380010b0e 0x12c219802d02de)))))) (q (q (q (q (q (w 0x316c41b40538c92 0x12c0078867198a 0x3844ea82af00ae 0x31bc53f80770fb2) (w 0xb40b780531a32 0x14e02584330046 0x231402a8c730001 0x3c433816f00a6)) (q (w 0xb402584330046 0xb4639802280a7 0x38b202ac0530826 0x23140098055001e) (w 0xad4484405f80a6 0x246c6b987fd10a2 0x154463802d00be 0x4c4198bf30e42))) (q (q (w 0x3c43388c500a6 0x15470c80ce80bf 0x156011805f005a 0x1e143b38be91071) (w 0x38b202fc525145a 0x8c344802d130a 0x24402980130f82 0x132016c00f00aa)) (q (w 0x231c4598a6b13ce 0x231405688ab0d0a 0x8c016889d0026 0x34640d2404d802e) (w 0x227400988c5009a 0x4e00b8023005a 0x3c321804914d5 0x8c0168bf105da)))) (q (q (q (w 0x22cc25a804a801f 0x15844638bf1001e 0xbb453f8023005a 0x200a007c023005a) (w 0xb4009800f1f5e 0xbb40fa8642801f 0x3c45f8023005a 0x36841af8d28801f)) (q (w 0x23b423f834d197e 0x3c7c22483028027 0xa4c2028131029a 0x5e00784d1051e) (w 0xe4c192826d0659 0x75c0158c668047 0x3c461402d9f0a 0x3e1401681ee8093))) (q (q (w 0xb44af8022805b 0x8e1358011076e 0x4412d82210de9 0x8e011803f076e) (w 0x355c42b808d1101 0x2ebc024402d801e 0xb54233403f90a2 0x13613180848097)) (q (w 0x14e007808111d1 0x15645985190a85 0x1de1a581031489 0x163a03cc00f11b9) (w 0x3c2c94085801e 0x246007858c811b 0x1a42049c00f1145 0x3c34540ad801e))))) (q (q (q (q (w 0x30600788d08173 0x22e2062c00f0d1d 0x3c18240cd801e 0x35e0078302819f) (w 0xbfa06cc00f15f5 0x3c3bd40db801e 0x3860078ec081bb 0x19f2075c00f1329)) (q (w 0x3c47440ed801e 0x3d60078d8281df 0x2012007c00f1ce9 0x3b2c4bb410f8586) (w 0x4b627a88aa822f 0x24a098c6031825 0x1f4c024409391c6 0x30677080c08267))) (q (q (w 0x33209acdf50091 0x9c405e40cd9556 0x4de174890a817b 0x102a09ec2db0359) (w 0x994139414384d6 0x58e138816a82a3 0x2ca20b5c3a913b9 0x15dc55a402f805e)) (q (w 0xf66e3803c82db 0xd420b7c5830319 0x7e402840118022 0x5c66cc804880a3) (w 0x110a0bac4dd15f9 0x192407041798c4a 0x17e25b805e81c3 0x22aa0bec4571155)))) (q (q (q (w 0x1174455417f88be 0x63627c88aa8313 0x22aa0c7c4fd1155 0x2d445541998a0a) (w 0x2be05788aa816b 0x22aa0cec4f31155 0x140c45541a38a0e 0x6ae27f88aa834b)) (q (w 0x11820d6cdeb1155 0x13a400541b389d2 0x2627480088017 0x48a0dcc4e90a39) (w 0xac02841238b82 0x1962be806480a3 0x6f630d846f0c3d 0x150a0dfc0871be5))) (q (q (w 0x6dc2a141418282 0x137c21b84350326 0x6de25681df16f2 0x144c49b891f05dd) (w 0x1d6445241c38846 0x3f429c88f909da 0xc3427840fd88da 0x1d2431386250b46)) (q (w 0x50432c41c58f36 0x269a0a0c4df095a 0x17142e181031142 0x73e33c8670839b) (w 0x22ca0eacb7b1be5 0x1d543c485dd036e 0x62c3e587cd0f5a 0x108c44680d900f2))))))) (q (q (q (q (q (q (w 0x1e2c601804910f6 0x54a0c5c6751826 0xdcc0a4814d155e 0xb6c1318e7b051e) (w 0x3c340c5865702a7 0x182a0c5c0810cda 0x62e786818b093a 0x62c6e98087122d)) (q (w 0x7641df81d483b3 0x364c41c818b1ba6 0x2ce0598dd28317 0x1eb4356826716f1) (w 0x18e42bf87cb0f9e 0x4cc4018867103e 0xabc459887b0092 0x88413f8d671902))) (q (q (w 0x211405585db044a 0xef40408d6d0166 0x16fc41c82630316 0xba055cd9300f2) (w 0x155c01881ad15da 0x397c31681a30332 0xb6c65a40b384ca 0x26347a6828f0526)) (q (w 0xe20c5c3611902 0x1bca0eac9d31d86 0xc20ecc00b0012 0x240a581e98332) (w 0x170c35b40d181a2 0x3d340ea41eb8b8a 0x13e005804e83df 0x7c60c6818f0061)))) (q (q (q (w 0x258a0fac6c91715 0x7e62f2857309aa 0x1f0c4b2852503cd 0x80c3868a8283cf) (w 0x14a432f861f03be 0x6242da41fb8a56 0x28d426a89ea83fb 0x1abc3e14201896e)) (q (w 0x3c8c1228aac8413 0x17ec0fe420b8d0e 0x2b6460741fd8aaa 0x17b45a54211992e) (w 0x1041ac8ad4843b 0x6240bf817d1e2a 0x17f42aa82a30b6a 0x5f42fd8d9a82fb))) (q (q (w 0xdc298417d8bfa 0x1c3c3bc823d0066 0x198459a86628067 0x152c2b2417f992e) (w 0x17a410fc15f0d36 0x28c05386b90d76 0x1332052c575014a 0x67476e42218326)) (q (w 0x6760e58e3d1e2a 0x18ac2ad81ad0655 0x88c458819c8447 0x10405a8a50844b) (w 0xd540fe85fd1e2a 0x15742ad829a816b 0xdd40e042278c56 0x69a114c25301ba))))) (q (q (q (q (w 0x26c0a38169047e 0x250c6fb801b1c06 0x219a00dc02b083e 0x1fc701800900da) (w 0x20e468689430452 0x37dc0158057185a 0x1e5c7a1406d883e 0x19d42ed86330f96)) (q (w 0x263c06d82af054e 0x1b47a28ba70296 0x36cc03c85130cf6 0x124213841f1bee) (w 0x345c54a845880db 0x51c11c8ba71cf6 0x107c6fb806d0036 0x6e2898679084e))) (q (q (w 0x2df2036c52711f1 0x3fc631409b8a4a 0xf541eb846501ff 0x6820a3c32f123e) (w 0xa3403a8031029a 0xabc5d38581051e 0xfe024803f04c6 0x5a643d82d51005)) (q (w 0x5a01fc513007d 0x109c7a940179a42 0x69e2118653126e 0xa4a114cf4515fd) (w 0x23b211ecaff1d2a 0x307c2af423f8d9a 0x21424a8409099e 0x334c00e82631b26)))) (q (q (q (w 0xe2c619401d8b02 0xec570803c810b 0x360068b910016 0x3a01dc5251c99) (w 0x213a007c293029a 0x22f443c82070b56 0xa4c0a5800e840f 0x92e05e8d62801f)) (q (w 0x21ec4468e231165 0x18e43e687891006 0x142c024803f01b2 0x8fe289823f01da) (w 0x71c61d803d0011 0xec72788b6807b 0x37c20e3c8c70077 0x5c2126c0bd083e))) (q (q (w 0x109c01d87e9132e 0x142c184824d118e 0x92c0e3403b847e 0x259413183090c5a) (w 0x334c21385a70f86 0x1d428980310076 0xfc024850b047e 0x3c0a584488077)) (q (w 0x134420a8c6d0526 0xee11f803b155e 0x32c4557814b1465 0xec01fc073153e) (w 0x6c671403b847e 0x6e01d823f155e 0x2abc007cf45001d 0x18b200dc01b047e)))))) (q (q (q (q (q (w 0x98c5578513003a 0xec285823f0036 0x18b400b855e8037 0x2abc0a584d1082a) (w 0x6c0398a9f1962 0x8a46f84017847e 0x299432a81c9047e 0x2abc11f800f002e)) (q (w 0x19540e4804c801f 0x5c007801b94ca 0x3c01f823e801f 0xf5c07c80fe801f) (w 0x109403c401787aa 0x354c007401d81ba 0xee0158aae801f 0xfe1408c310b75))) (q (q (w 0x18d2026c67919c5 0x2b4418440759d9e 0x1d207fc50b01f3 0x36e203acd0d01b2) (w 0x2594330807514ee 0x343406c86350f86 0x1d6007850b01fe 0x1d404080ff1d99)) (q (w 0x15e403d888e81ff 0x265c31a863309be 0x1d445980ff0fd2 0x124007850b1a1a) (w 0x142c062883e80eb 0x223203ac8c700ea 0x1fa44cb863509be 0x343456888b30ba6)))) (q (q (q (w 0x25945b0886681ff 0x22cc26f86350f86 0x142c03a83091a1a 0x281c0c1414b801e) (w 0x22cc0a5883110be 0x142c03a830901fe 0x231c024887b001e 0x3fe28588b280eb)) (q (w 0x157a0a5c4271589 0xc9409d8e17083e 0x247c0a5826b1502 0xdf42ed82ef0a26) (w 0x144c48f89590cc2 0xc2407f852500ea 0x200c05e8f4e8277 0x265c31a84e300ea))) (q (q (w 0x343407f813b0fd2 0x176c16e4075801e 0x2f6332866106fa 0x1d646380750091) (w 0x1d41848ad11cad 0x17c40c340ff8a16 0x12a436787030d2a 0xc4408f80a703fe)) (q (w 0x27c46fe8f2f04fa 0x219c12983850662 0x265c39586ad0096 0x1fa43f387ef0e2e) (w 0x343426088b301fe 0x142c03a83091072 0x231c024887b001e 0x137c25680548097))))) (q (q (q (q (w 0x1ec02ac88d1166 0x3b431987cd0f12 0x1d6007850b1a1a 0xfc49b84291f65) (w 0x144c32b81cb0272 0x20fc5908655155e 0x22cc0db85dd00aa 0x1d543d6887b111a)) (q (w 0x1d43e687890f96 0x3c2858d0d0c66 0x247202ac04b01da 0x247c55781a7083e) (w 0x107c56a40758a26 0x70c59080ff922e 0x108c48f893700ea 0x12402580550a26))) (q (q (w 0x1d60ae863480ab 0x214403a8d1d1165 0x12c41c8d931c92 0x3c2858d0d00aa) (w 0x4e624c81b280eb 0x1a209dc69f0aa5 0x47c3e3869d0daa 0xc4425f84eb0146)) (q (w 0x1d744f8827d1bfa 0x94c38a872b02b2 0x342431940698662 0x22fc68688c100f2) (w 0x5e2051c00f00ea 0x21440348c3f008e 0x1c544f882531c92 0x512034c87b10ce)))) (q (q (q (w 0x38e34b869501c6 0xe0a08ec11d0ad1 0x2d4c07186c703c6 0x262c62584bf023a) (w 0x38e4598bad0662 0x17a430d81bd0b99 0x1c34b823b0f42 0x2e72003c1210d26)) (q (w 0x27c4198800700b2 0x1af436a84a8800f 0xe040828383062a 0x7744fd81e303b6) (w 0x2eb403480e3000e 0x1e5c48286ad13e2 0x1c5439581590f5a 0x1f143e587c30f9e))) (q (q (w 0x165403c86330382 0x22fc12983310146 0x1d443d88b310ce 0x142c26086491a1a) (w 0x3c0258839185a 0xe04083400780aa 0x1e0038048801f 0x2304463808510a1)) (q (w 0x1f0c4b2804b90f6 0x3cec7a68b9080ab 0x1944a0891480b3 0x30cc07485df1612) (w 0x1c44e40699432 0x216040818a80eb 0x2594619804b06fa 0x9940038d310f86)))))))) (q (q (q (q (q (q (q (w 0x28e4638075111a 0x187c03183d1011d 0x1a4040848b1006 0x2e346198d0d0096) (w 0x259436e883910f6 0x1f2c3e187cd0f5a 0x177c07684d91a62 0x1c051889d111a)) (q (w 0x1a602488c1118e 0x2594047cb2d1865 0x25e2051c8c70f86 0x227469888730b56) (w 0x25dc76a80ed0bbe 0x229c698889681c7 0x1c02480a301c6 0x1d32034c8c100d2))) (q (q (w 0x1b1473640a39442 0x30fc35c40e38a66 0x3ad441c8d0100ca 0x1f1438a874d04d2) (w 0x31c469887cf0d5a 0x179445f855510a2 0x87469887c3120a 0x1041da8ad480cb)) (q (w 0x51c0a181d103a6 0x2e72083c0811006 0x38c1348a5f002e 0x10b4217810710ce) (w 0x17b42f580ed00ca 0x1f0c4b285e5117e 0x223469887cf0d5a 0x8740038069113a)))) (q (q (q (w 0x1f0c4b28c250146 0x1c44e888d1a62 0x1963b0861e802f 0x1d444689691a61) (w 0x356c5564017802e 0x219c1be8c5504d6 0x21ec00b838500d2 0x16200bc049118e)) (q (w 0x2c4401e800d0de6 0xd841328aad0e9a 0xf61328084801b 0x1e2034c08f1181) (w 0x266c5c34085884e 0x1960de8064811f 0x16240b980bb0215 0x109c00b40a38aaa))) (q (q (w 0x214458788be8177 0x38e31987c312ca 0x137403181851839 0x20e40408803019e) (w 0xdf40aa803d055a 0x22fc6ed899b0ad6 0x2ec071826b113a 0x288458486c70d6a)) (q (w 0x1f2c3cb84330c1e 0x1f3436e87c312ca 0x5c04280070c66 0x23a05dc8c70e9a) (w 0x231c05d8017165a 0x12443d8c2510f6 0x212c04985aa802f 0x12dc779408f9b72))))) (q (q (q (q (w 0x1c54261875c8127 0x10340fa86b68177 0xd8432d40cf8822 0x2f245f08ef281c7) (w 0x29dc025410791f2 0x343431a87c312ca 0x12c2138eca8097 0x1642ab86f28097)) (q (w 0xc45888e5f0c5a 0x12c1b082650906 0x16600b8007078a 0x1c02c80e30095) (w 0x231a025c017018a 0x25da025c04b00d2 0x12c3f48997084e 0x1c00b889d1bca))) (q (q (w 0x12c03c84628097 0x1a6029820680b3 0x1a451a8053011d 0x1a603c8631118e) (w 0x23e43a84d510f1 0x1e402c863100d2 0x12e0258017000e 0x381c4758053109d)) (q (w 0x14e43c88b5019a 0x22ca025c04b0091 0x15c44d64059802e 0x33667c885080d3) (w 0x12b421a85410f45 0xd1421380ed111a 0x343c41c8d01187e 0x21441c58ca1057a)))) (q (q (q (w 0x1c543aa87890d5a 0x1f143e587cd0f9e 0x135402580c5019a 0x17b42f5805900ea) (w 0x602085c017118e 0x1494100894f0352 0x1d246878ad716c2 0x2e7208eca350f8a)) (q (w 0x47441c811f98a6 0x1a451a87cd0dba 0x231c2ed85eb0216 0x12c2aa8017018a) (w 0x2142034c05900ea 0x1b7441c811f138e 0x3b2085cb330f9a 0x3434085411f884e))) (q (q (w 0x1a45338867154a 0x16402588c700ea 0x37415780a280d3 0x227451a8b33019a) (w 0x1a43f48997022e 0x1640258017000e 0xf4427405990f6 0x198c432837d0716)) (q (w 0x14c3e1896514ce 0x1644638007171e 0x2e2408e403d802e 0x1f0c3e689650f12) (w 0xf444e84d5146a 0x5c06288c7000e 0xf602c80790096 0x12e463805917ad)))))) (q (q (q (q (q (w 0x318c0ef83430435 0x12ac5ff4053922a 0x28e7a88ef280d3 0x198c2fa806900a5) (w 0x1f0c4b287cb0f5a 0x135405187cf0d5a 0x14a43e2896f0e2a 0x20e45be86330a56)) (q (w 0x22cc025889d117e 0x231c003803d1a1a 0x21ec02c8079002e 0x27dc42840178092) (w 0x3b340128850807b 0x131c022894e804b 0x11625b896f0e92 0x12e081833507ad))) (q (q (w 0x213a029cde500e9 0x22ca02cc84b09aa 0x24027406999f2 0x2c4464089d30776) (w 0xd841328aad03da 0x27f2027c845185a 0x3c3da8313014e 0x37c31a400f84b2)) (q (w 0x219c43d8851057a 0x5c33c8987009e 0x25dc00e8630809f 0x300c09881ce803b) (w 0x28c03c8d648147 0x230400e87cb0f2e 0x19e44168017009e 0x159c363404f802e)))) (q (q (q (w 0x7342a140a38712 0x2cfc2be84ad0282 0xe4640837d008e 0x13c4225844f1a2a) (w 0x99462381d50142 0x25ec02b88c106c2 0x12942b382bd096e 0x6ec2d04039985a)) (q (w 0x23e40f589e50bc6 0x3c34b86950666 0x11c12c876f0be2 0x3924433804b164e) (w 0x13142b384a50072 0x1eb448287890d5a 0x1cac3a4879b14ea 0x1f343e7897b12de))) (q (q (w 0xaf43e287cb0f86 0x230442880cd096e 0x1c43d88b3113a 0x3e0278017185a) (w 0xd841db80110315 0x461318017000e 0x2cfc34d857d0145 0x71412f844b089e)) (q (w 0x36ca01cc4a504c2 0x131401c875d1b26 0x1f344b787ad0f12 0x12dc00e87c50f96) (w 0x22cc44e88c110ce 0x9dc61680ab10f6 0x5c003800f0022 0x318c1ec400f809e))))) (q (q (q (q (w 0x23f40828ce7081e 0x11c1f38569041e 0xff46d64011857a 0x11c008801d8c4a) (w 0x19d403c88bf06fa 0x13142b384a5154a 0x1e5c48287890d5a 0x1f343e78b2312de)) (q (w 0xaf43e287cb0f86 0x227442880cd096e 0x2c448b887b1166 0x30b4003836104ca) (w 0x13c00b800f04ee 0xfec092813a8023 0x2c9c2b384a5003a 0x24143c48047098a))) (q (q (w 0x1f34591875d12de 0xaf412c87c50f86 0x392443380cd096e 0x21ec459889d10a2) (w 0x165461680070022 0x3c340278017001e 0x13400b400f801e 0x12400780530023)) (q (w 0x76291806c801f 0xd8458a814904b9 0x1a6c09f86c68073 0x29d42528b2f008f) (w 0x230442885670be2 0x24143e284b71166 0x18d43e687890f86 0x20e46868d0110f6)))) (q (q (q (w 0x30b403a800f0022 0x12e0088053002e 0x84a026cadb0bed 0x3f40928127070e) (w 0x3e1c119861f167e 0xff43d6819318c6 0x14e04280ec809f 0x1314252804d009e)) (q (w 0x21442b3875d165e 0x1f2c2ca88b31a02 0x1e243e189050e92 0x24c3e786ad0f9a) (w 0x21ec31a87c512de 0x197444e8d0d0ac2 0x30b45cc8839185a 0x13e0ac8d04809b))) (q (q (w 0x12940b08b2f0d8e 0x340442888bf0ace 0x227425b887b1166 0x1f344828789009a) (w 0x30b431a87c50f86 0x12c1bc8d0d1072 0x3c0088017000e 0x25bc5d18b9c8097)) (q (w 0x18d43e288b3185a 0x343403a804b1072 0xde400b8011001e 0x1e0248011000e) (w 0x4a4343800d01c5 0x2bda006c511000e 0x4a4003400f83ee 0x25dc1168d888023))))))) (q (q (q (q (q (q (w 0x3450187e9132e 0xd4a00bc50b000e 0x17412b827d03c2 0x12e00383cb0c92) (w 0x12dc2f88a750d2d 0x24c47c87330096 0xe6c1ce874d0a5a 0x230448086631432)) (q (w 0x214441c8d011276 0x25bc38a8965113a 0x4d431a87c50f86 0x5e463850b002e) (w 0x3e00b800f000d 0x83411b816f00c9 0x1ce440f88030406 0xf2c1838af50102))) (q (q (w 0x286461980e9052e 0x1341378636809b 0x1d341be852d0126 0x1aa44b28c331432) (w 0x1f2c3e1896f0f5a 0x1c29986310f8a 0x24ec285889d002e 0x47c00788391182)) (q (w 0x36cc4b188be801f 0x231c49d800f00f2 0x82c003400f8022 0x227426e88030023) (w 0x2f6a00bc00706b6 0x3c285889d09b2 0xbac08a8218809b 0xfc424f8b5480af)))) (q (q (q (w 0x177c619837d0a8a 0x201c5cb87f480bb 0x1f0c26e89650fee 0x254a036c633113a) (w 0xba40088aad00a2 0x142c003868706d6 0x142c00b806c80a3 0x4d40268079001e)) (q (w 0x2ec44e401780a2 0xcbc1ad88391526 0x18cc3e280170022 0x3c0038051026a) (w 0x142c0268db300f2 0x15c58c806c8023 0x3c0038687001a 0x44285804d00f2))) (q (q (w 0x1fc43de87f4801b 0x36cc44e84dd100a 0x208c51788c8802f 0xdb402e405190aa) (w 0x259400b811500a2 0x1f2c3e187ad0f2e 0x4400681350c66 0x1a1c6d98db90a16)) (q (w 0x13403c800f000e 0x44a006c0070252 0x1c170850f0152 0x440408ed48023) (w 0x181c3f94011801e 0x5e716886709ba 0x31e463e8f3b0891 0x91c32d404d800e))))) (q (q (q (q (w 0x13400b83a104d6 0x1c343836d0a22 0x3c006850b0022 0x36463800d0102) (w 0x1c007cc8b155d 0x463e189651406 0x3b40088d8f0c71 0x177c04d88b28023)) (q (w 0x22444cc8806802f 0x3b41848017116e 0x3431a87cd0f12 0x20a008c011026a) (w 0x13600380111b16 0x1c0088c4d0105 0x4d44ba88668023 0xc24006885115a2))) (q (q (w 0x266a008c04d0022 0x14946ad88b506fa 0x236c05e891d1c76 0x3455785150caa) (w 0x1360038b4306b6 0x18d43e189650022 0x22da028c309026a 0x109c03c8aa3002e)) (q (w 0x4d431a87c312ca 0x440288309001a 0x39aa007c007001e 0x44213801795a2) (w 0x4d431a87c312ca 0x30d2007c00d001e 0x1c28980519e8a 0x4cc1848011001e)))) (q (q (q (w 0x2e8c459400f801a 0x20dc02f88308023 0x200402f87fa80af 0x1f144b780570022) (w 0x4644e80ef12ee 0x72c1228f250449 0x68c0cc85cf0062 0x214202bc00706b6)) (q (w 0x25dc433805d8212 0x4402b80ef026a 0x6ba02fc00d001e 0xf9462680911d3a) (w 0x27347a682cd1206 0x7c132877f0072 0x1c02f82e9001e 0x25946c580168073))) (q (q (w 0x3c07789770f86 0xe4003805f001a 0xe66c58006802f 0x4dc0188f3b12c1) (w 0xe404881a30332 0x17c174800f003e 0x4b200bc017000e 0x5c0cc8b5113fe)) (q (w 0x46006800f0022 0x9943bf81ef1399 0x37da02fc00706d6 0x66409b8c7d1e76) (w 0x17c58685250346 0x5c459801105d2 0x1c4bb87c312ca 0x46006800f01de)))))) (q (q (q (q (q (w 0x11433086e10439 0x1f1445985250256 0x4d431a87c312ca 0xc1c44e805701de) (w 0x39c200bc00f001a 0x18d43e1896517ae 0x5c0088427026a 0x5e006800f01de)) (q (w 0x28c408081e1163d 0x20f4128860d0e16 0x4d450c8855100e 0x36cc0fc88be80bf) (w 0x22cc008842700db 0x340078017113a 0x240c1d28d168023 0x3c13289cd1e9a))) (q (q (w 0x5e003801105d2 0x1d6433890910a1 0x219c4288b93021d 0x2414008803900ea) (w 0x3bc6c487c312ca 0x3e0068017001e 0x2c640268e5b0105 0x37459587c312ca)) (q (w 0x224003806f001e 0xc247b680bd0b9e 0x1bc59587c312ca 0x1c1ad800f01ba) (w 0x5e71c88b28023 0x3b12026ca6f170d 0x5a03ac8bf0bca 0x1f343c4889d009a)))) (q (q (q (w 0x4406e80ef0c62 0x33c2008c00d001e 0x72c6ad89d307c6 0x343c0d181990062) (w 0x5e003835b04ca 0x136008800d01f1 0x8d45af4085913a 0x20e440f8c4d117e)) (q (w 0x1e5c4b780851006 0x18c43e288b30f96 0x3c02680dd01de 0x2164288011001a) (w 0x1340428ad1002d 0xc22008c00d0022 0x37449d813314e2 0x3c008800d1166))) (q (q (w 0xe6c12a8106802f 0x207c3318063046e 0x24ec46088031072 0x227402f852b0a52) (w 0x25bc58c801701de 0x25943e587ad0e2a 0x1f343c487c3120a 0x2cac3e280111166)) (q (w 0x2144007800d01ba 0x22fc29280b2802f 0x1e5c4b289131432 0x207c31c87cb0f86) (w 0x3446088b30266 0x440078b1901ba 0x112008c851002e 0x5e56c82110dc2))))) (q (q (q (q (w 0xe543b98795117d 0x372c428813310ce 0x440078b19001a 0x114099809c808b) (w 0x3c06e8b190022 0x149400b400f801a 0x463e189650f8a 0x674018401789aa)) (q (w 0x1c2aa81fd0332 0x88c45840458b9e 0xdf478a80d112b2 0x32d4226815113a6) (w 0xd6c1b48b5b0b9e 0x464003404d800e 0x135400b863480bf 0x22cc183805f113a))) (q (q (w 0x2272042c00d00ae 0x1bc76589770022 0xc1c0078007012e 0x3402b88511166) (w 0x4409a80848023 0x2272008c851001e 0x22cc183805f002e 0x1cc40254017801a)) (q (w 0x15ec77980470d86 0x188c2a5839b073a 0x179420e815f02b6 0x227445f807509aa) (w 0x5c18481a3008a 0x25bc38a8797120a 0x20e43e287cb0f86 0xc1c0078b2b1a02)))) (q (q (q (w 0xb0406e800d1166 0x5e4288011103e 0x134765896712ed 0x4400b809700de) (w 0x3c00680071166 0x5e2be8bda8023 0x22cc04d804580f2 0x12e5ed806c808f)) (q (w 0x15f4026c4ad03f5 0x25943318a190096 0x18d43e587c30f5a 0x11c184889d09aa) (w 0x24ec00383cb030a 0x11e460800d1166 0x1e5c489807b117d 0x37440f8b2b0f96))) (q (q (w 0x21440078135008e 0xfaa023c0111182 0x198c115837d15be 0x1eb44b287890c3e) (w 0x1f2c3e187cd095a 0x3b2c0768977111a 0x11c04b82eb1d62 0x34008893b1166)) (q (w 0x46003835b001e 0x109c765810912ed 0x4d44cd88bf0232 0xe54006800f000e) (w 0x11e428801110ce 0x22fc01c82c1103d 0x25944828b931212 0x223426f89770f86))))))))) (q (q (q (q (q (q (q (q (w 0x3c0038047012e 0x44433800d1166 0x2f6c03c403990a2 0x22cc09a884d0c66) (w 0x254c4aa881e808f 0x2c5c31c85bf0582 0x3b4446811709be 0x265c3d68047012e)) (q (w 0x24ec50187e90fd6 0x1c45988510072 0x3e008800f001a 0x1c1d08d5b155d) (w 0xec46d401184d6 0xe600382e11e62 0xee00782cb000d 0x20c00380a90071))) (q (q (w 0xe600780070076 0xe4000801110cd 0x2862000c00f001a 0x259400088c10e26) (w 0x200c41c89ef0f86 0x600688b30266 0x75a008c0af03d1 0x306440d8a91195e)) (q (w 0xe843b8826b14a6 0xe600382e106b6 0x1dc41358d5b0021 0x3072008c0070742) (w 0xce448a84cd0822 0x2ff4361870b0d62 0x1b9c60689f304a6 0x25bc1678063004e)))) (q (q (q (w 0x1f0c4b287c50e2a 0x9e6af87cd0dba 0x2cfa01cc0110071 0x2cbc5af89070972) (w 0x88411b825502de 0x83401c80dd103e 0x2ff429587390406 0x24ec4608a191866)) (q (w 0x259401388670022 0x25bc38a87ad0d52 0x1f143e587c31646 0x22746af8063059e) (w 0x3bc45988031072 0x3400383cb0002 0x3a000c00f052e 0x600080118102))) (q (q (w 0x3bc31882091e61 0x98c31681570ab6 0x2c043dc40278292 0x1c16c82630036) (w 0x22fc2f280268037 0x2bdc63c82cb00f2 0x44007800705b2 0x4400d800d0002)) (q (w 0x37da008c00f0002 0x54a00dcd870856 0x52400d800706d6 0x1c0008af718f2) (w 0x35a200dc011001e 0xdf406982ad042e 0x18e43e189651866 0x200c460881f05ae))))) (q (q (q (q (w 0x3400d80dd0266 0xb6457b826306d6 0x4400780070002 0x6463800f0102) (w 0x66c6de812f1b19 0x46058006801b 0x25c76540018092 0x4462400781de)) (q (w 0x94c0118866801f 0x2f6a008c8391a02 0x2744401401b8866 0x9e57a8081103e) (w 0x1f644e8817d1005 0x187c5ca80330b7e 0x874251860f0cc2 0x214464b8ab7122a))) (q (q (w 0x24143e587ad004e 0x2fcc43387cd0dba 0x14fc35c86e901ca 0x25943e287d708ee) (w 0x13644c08c910f86 0x6c0768839111a 0x14cc1e588c7118a 0x2bd42b140278002)) (q (w 0x2fcc4338027026a 0x223426c8c910f8a 0x441c801b118a 0xdc10180648037) (w 0x2a1c0ad8032804f 0x2cd448a856b0c3e 0x3a439b8027073e 0x376c4cd86b90cc2)))) (q (q (q (w 0x2fcc56e84770a7e 0x1f5c3d6879712ca 0x1f0c46288c7117e 0x378c31987c50f96) (w 0x20e41e585330866 0x9e000801b00f2 0x198c019c20d0ad5 0x5415b8ae4806f)) (q (w 0x245410f843702da 0x39401b839f166a 0x3a435a873b0dd6 0x1aec35f86a10d72) (w 0x1b7423b853f0cc6 0x2fcc3aa879712ca 0x1f2c3e187cd0fae 0x376c53789810f8a))) (q (q (w 0x231c45f84d91922 0x1e401388c5111a 0xf2c29988390036 0xf043ec40158002) (w 0x6e00088c5148e 0x446d98dd31a75 0x1e400d8135151a 0x30b434088c51352)) (q (w 0x2142008c001002a 0x5c4c140159c5e 0x260a00bc001118a 0x3774686801700f2) (w 0x22740008011118a 0x245464b80148023 0x1f0c4b28bfd0256 0x23143e287d710c6)))))) (q (q (q (q (q (w 0xb4c46340158002 0x11dc29f8863002a 0x1f1443387d71106 0x1e9443d8b331786) (w 0x446288b309aa 0x227400888390912 0x5e0198914802b 0x231c095877317fa)) (q (w 0x1f0c4b287cb0f2e 0x1f5c32586b9032a 0x1f343c488c50f8a 0x12dc027401b8002) (w 0x30b4244801a804f 0x14fc13c86bb004e 0x25bc3eb8bbf0c9e 0x28d415489810f8a))) (q (q (w 0x22cc41c88bf09aa 0x5403c8011118a 0x46024889d0002 0x231200ac0c71a7d) (w 0x3ab200dc00111ee 0x374c00d403383fa 0x1724523401b8002 0x219c626801a806f)) (q (w 0x18cc3e2800f17e6 0x6e41c842701da 0x18435b834b1305 0xe631987c312ca) (w 0x383201dc1890259 0x59c00b40478002 0x1e5c3d689b115ba 0x1f143eb84770f96)))) (q (q (q (w 0x1f0c4b2866101d2 0x44cd88c511e2 0x2b7430780168097 0x1f2c3cb8d33006e) (w 0x3a43e287d708ee 0x23c43e189650cc2 0x12c459899b118a 0x22fc03c88c71bb6)) (q (w 0x20e400d80110002 0x3fc4978baa8023 0x214200bcac30846 0xfac09f881f05c2) (w 0x310407b822b0462 0x137c00e81950a86 0x1f2c3d686a7095a 0x1f343c487c3120a))) (q (q (w 0x11dc01b8add0d72 0xcbc47887c50fae 0x12e00088c51306 0xcbc02580171119) (w 0x1f647758983074e 0x219c45980470b7e 0x23c43e287d717e6 0x446168839117e)) (q (w 0x4462801b00f2 0x2fcc43383a716ae 0x6c45f88f10f8a 0x400888c51072) (w 0xf9c0ad80be802f 0x214468082a11996 0x1f0c48287150766 0x37740cb8bf310ce))))) (q (q (q (q (w 0x1ae400b887b11fe 0x1e4008803715ba 0x20e43e287d708ee 0x231447887cf0d5a) (w 0x46000801b117e 0x176200bc001104d 0x4056401b8002 0x12e0008858808f)) (q (w 0x2c4a027c0010171 0x46e940578002 0x18600080ea80bf 0x1202031c00101a9) (w 0x41f440658002 0x600081b880db 0x1be135816b13ad 0xc94529821507e1))) (q (q (w 0xe8413580811afa 0x4600880488107 0x18666b893700c1 0x3cca042c3a11471) (w 0x1be1d0806f0852 0x11c423586e111bd 0x193a01cc03911f2 0x20409a408995d2)) (q (w 0xb3c40140938022 0x4641c80930022 0x107c21183171e65 0x4600880488127) (w 0x137c0608123111d 0x1a640bf861e8137 0x15cc2f28c970d72 0x13c40018450813b)))) (q (q (q (w 0x2744c180c3043e 0x1eb43e287490246 0x1e5c0af8b53006e 0x23e43ac86c70f96) (w 0x18cc3e18965053a 0x183c01b89148007 0x23e429f86b8813b 0x2b6c56740a197fa)) (q (w 0xd624680348147 0x182053c35715c5 0x9dc00840a9808e 0x2be7868010815b) (w 0x2bc3ec87d315d5 0x219c00883370472 0x55a058c09310f6 0xa3c43180110292))) (q (q (w 0x98c4c1832f1cf6 0x18cc3e287d705b6 0x2c600880b10e22 0x2dec57f8df11bcd) (w 0x1f5c431801104c6 0x2c42d387c510f6 0x2e6788853c8167 0x2c46a08d2f10cd)) (q (w 0x18ca058c00f0166 0x2ce05888c700ba 0x2cc38881ab00a1 0x2c0c42840518022) (w 0x1f0c4b288c71166 0x14403c80b38c66 0x146058886710f6 0x22cc42883671005))))))) (q (q (q (q (q (q (w 0x34bc00887110472 0x146058805110ce 0x22fc40f85f310a1 0x317c2d387c3120a) (w 0x2cc43340bb90ce 0x3c0288d410176 0x231a028cd330162 0x14403c86330a9e)) (q (w 0x12ea028c00f10ce 0x22cc433889d09aa 0x3c02888bf118e 0x1b140aa857a8163) (w 0x19841be839904fe 0xe5c6ed854f1336 0x1f2c3e1879712ca 0x22fc46388670c66))) (q (q (w 0x44058853300f2 0x231c596899a8163 0x2c600780b1117e 0x2b432782051889) (w 0x1c4404b88028167 0x4431a863309ba 0x231c433889d00ba 0x231a028c0b100a2)) (q (w 0x1443c788bf1336 0x2a7444e40518162 0x387202ec86710a2 0x1e431987c50fae) (w 0x2ee00882430163 0x1043258c510fb1 0x98c1d6807d144e 0x4431987c50fae)))) (q (q (q (w 0x30c448b806480fb 0x23b403f847f10c6 0x28c00e40658022 0x12b435c88510c4a) (w 0x67c4e480cf145a 0xd0444e833f096e 0x25bc0288c2d0c9e 0x24143e587ad0fae)) (q (w 0x1f143e687890f86 0x2234051c8b30c66 0x1f443380651d96 0x18cc3e287d700a2) (w 0x1f5c70e80bb0e22 0x2ec38886330f8a 0x1cc4f08de680fb 0x8b400840bb8022))) (q (q (w 0x2ee05d8ad2817b 0x1f5c70e80bd00c9 0x14403e85a70f8a 0x192c05580a2817f) (w 0x2f444680bf1d96 0x1f143eb88671c3a 0x1f40288d410b4e 0x149c59b407d815a)) (q (w 0x1f400740a38a86 0x2b4055864a80fb 0x10640158000817f 0x55c17484d1029e) (w 0x8f43168b01044e 0xcbc0088c2d1e8a 0x1f143eb864f10c6 0x602880790c66))))) (q (q (q (q (w 0x238418583f91a85 0x1d5c644802704be 0x272423886b70d76 0x22740f284b7188a) (w 0x1f642ca83410c9e 0x25bc07788bf0c96 0x1f5c43380790e92 0xe4469b801c804f)) (q (w 0x1a9c35c88bf10a2 0x193c0f28037094a 0x14461683410c96 0x1e243e189050fae) (w 0x1e431987c50f9a 0x406c888d1166 0x1f5c4338027017e 0x30b403c86330f8a))) (q (q (w 0x3c058807d00a2 0xf0451f88c08003 0x1e431987cb0f2e 0x2c445f80510002) (w 0x33ec79c847c8003 0x3a00ec1150d02 0x9e21380018002 0x291a015c8f70c69)) (q (w 0x1e54008403781ba 0x4da000c00100a3 0x3b2c015407d9e9a 0x280c1be8d768057) (w 0x2c6008895d0cc6 0x1f6401380ed148d 0x7476a40018002 0x6000800e803b)))) (q (q (q (w 0x23b423f84011479 0x30d423f88ec804f 0xb0442740bf8022 0xb5c40f40c1903a) (w 0x4c00840c39006 0x5c160804a8027 0x259406588be802f 0x137c1ca86310f86)) (q (w 0x219c459888d10a2 0x2041218711118e 0x5ac0df404b8022 0x7c048813d04c6) (w 0x363c02580930022 0x2f0400fc0010096 0x109c00f404b8022 0x446d180be8127))) (q (q (w 0x1f5c0288862817f 0x7c05f81170f8a 0x46c7800f0126 0x30d4284801f8096) (w 0x4b2025c01104c6 0x6240c7818d00fa 0x18c42a780e10022 0x227426e88c700f2)) (q (w 0x5ac4eb800f1006 0x204025801104c6 0x42025c01f10ce 0x7c0008d8f0492) (w 0x240203ec04b003f 0x34c43e189651bb6 0x24e44688bf118e 0x21446c7889d0486)))))) (q (q (q (q (q (w 0x1f4025800110ce 0x445e0804b8022 0x90444e801f00fb 0x2c200fc0110486) (w 0x1f0c4b2804b00a2 0x90c076801f0c62 0x1f46c788c70022 0xa94008401f8002)) (q (w 0x191c04d80e08097 0x304006819b1b46 0x252402b8c31002e 0x23b4140847f0102) (w 0x7c00082af0096 0x293a006c011118e 0x840068011022a 0x7c00082af0096))) (q (q (w 0x3600f80010186 0x7cc1fa83c900c5 0x4442db89490036 0x22fc021856f02f6) (w 0x218c73885db1bb6 0x1f5c4b28081002e 0x23408b87c50f86 0x7c00082af017a)) (q (w 0x30c008800d009e 0x214200bc01f0002 0x2274040822d0126 0x36008800d10ce) (w 0x3de40bb828b07d5 0x10bc0088041127a 0x10b404f8f1f00fe 0x10c00b81151b46)))) (q (q (q (w 0x8400082af001a 0x7c0408097011a 0x7c00080c30022 0x205c1608848801b) (w 0x40068d60802f 0x36000800d02d2 0xabc1d68caf037d 0x341318a270002)) (q (w 0x9c008401b8022 0x7e00d80011b1e 0x165c2a584a50e79 0x1743cb8789014a) (w 0x214444687d70e92 0x17242e588b3117e 0x1f143e587cd0b2a 0x45c0708ea1113a))) (q (q (w 0x30b407688671d96 0xf040704021801a 0x6c0068021003a 0x760088243003e) (w 0x12b435383410145 0x22cc44687d70f12 0x1f143e685c90b96 0x3b2c43381171d42)) (q (w 0x86076800d185a 0xf2c006801d1352 0x44121808b003e 0x400d8d8f001e) (w 0x7605d80108037 0x18c43e287d700c9 0x400b80c109be 0x3400e80971706))))) (q (q (q (q (w 0x344ec80110036 0x20404b8020802f 0x4400b808b0796 0x5c5fd82aa802f) (w 0x3c00d800d0002 0x36000801b0186 0x212200bc0011ac2 0x5a200dc84b1a62)) (q (w 0x6000800d002e 0x36008835500d5 0x6d40268d03117d 0x231c0c2888d1166) (w 0x1f2c3d689971d96 0x3b408b87c312ca 0x41e58eb10486 0x40068011015a))) (q (q (w 0x152404c81b0802f 0xd540f8814d048a 0x34048801105d6 0x441218001002e) (w 0x2cc2e5864a801b 0x2234208896f0fae 0xc1c4bb89c90f8a 0x90425b80ed0002)) (q (w 0x22741e5800d002f 0x4412180011d62 0x25bc3eb80b2801b 0x1f142e485cb003b) (w 0xc1c76581171d42 0xbd200fc0ed0002 0x30b41d3801f0d02 0x90c1aa83cb001a)))) (q (q (q (w 0x440008eb1113a 0x854042400d801e 0xbac1aa83a107da 0x542a1401f8022) (w 0x192c2568ed90a7e 0x2b400083071166 0x1f5c3c4888d002b 0x1c08b87c50f9a)) (q (w 0xf2c027801f012e 0x3406e80011d62 0x25c12040078022 0x44000800d02ca) (w 0x3246638074803f 0x218c2df8d3f016a 0x231c29f8ed90c96 0x1f2c4b787d70f2e))) (q (q (w 0x227400f89770f8a 0x37475883cb060e 0x40038165012e 0x7e0568011001a) (w 0x25c00f80171139 0x3ac41e5800702ca 0x1e008800d0002 0xfac038810d03b1)) (q (w 0x113465a8215052a 0xd54616897d074e 0x3a00bc01105d6 0x40068017000e) (w 0x3601d8040800f 0x218c3ed899717f1 0x440a48162802f 0x41328012803f)))))))) (q (q (q (q (q (w 0xe2010c011000e 0xc1c1c68ebb150e 0x12dc4b787490002 0x2884325864f03ca) (w 0x1f5c64e87c312ca 0x162013c6330f8a 0x227400b808f00d2 0x1f6432587db132e)) (q (w 0x4c4738870802f 0x44003800104ca 0xae5e9802a8073 0x4201dc2db0021) (w 0x534008404385d2 0x1361aa80108097 0x19a028c35d0021 0x9940084057815a))) (q (q (w 0x176147801080b3 0x42031c2950021 0x2c6c008406580e6 0x1a61af801080cf) (w 0x42035c0ad1a7d 0x3824008407181b6 0x1d6768801080e7 0x4203ec8ef0021)) (q (w 0xbc008408d9eaa 0x23e5888010805f 0x42048cc8b0021 0x37c40084093986a) (w 0x2664be8010812f 0x4204dc6450021 0x22ec008409f8b02 0x2964fc80108147)))) (q (q (q (w 0x42058cb0b0021 0xc8400840b3889a 0x2ee05681b4816b 0x4205ec2890021) (w 0x2b410740bf9d2a 0x3160ab80108183 0x2aa063cbbd0021 0x89c00840ab815a)) (q (w 0x4611e8010815b 0x3284065c55d0445 0x231c4b2838f10f6 0x1cc03087c3196a) (w 0x22cc42885a700d2 0x239c23f85bf00be 0x4c04084d10072 0x11c000805900ca))) (q (q (w 0x3041b74013800e 0x22c15e838b0cc6 0x1e243568b891802 0x1f3c4b78965120a) (w 0x4ac3e287c30f9a 0x22cc43d84d50c62 0x1c61688c7113a 0x27201cc01300f2)) (q (w 0x3a841c683cd0b96 0x272c03b8ed90256 0x21ec29284d50c62 0x1c463889d1166) (w 0x8c00b406980f2 0x4c01c806900c2 0x4e00380470002 0x1d6c3698c8900ad))))) (q (q (q (q (w 0x25ec06480290d76 0xcc02f40178116 0x313443140338b7e 0x37431987c50fae) (w 0x4c040802111ce 0xca010c001000e 0xce000801300fe 0xde00388e7006d)) (q (w 0x1f6c4cb8427022d 0x8400980330c96 0x79c012889c8067 0x1c0458ecb022e) (w 0xcc29280210102 0x22cc03088c7084e 0x1c023800100be 0x109c01540258026))) (q (q (w 0x2040098007004a 0x4e42dc40138042 0xfc07980b7082a 0xdc02f802f00ea) (w 0x23c039809f196a 0x1344689850900a2 0x16403280b11a66 0x8600980070002)) (q (w 0x72c02880cb071d 0x1642df805f03e2 0x2ebc5234025985a 0x20403c802b90a2) (w 0x40038013004a 0x272009c00100f6 0x25940f28a21192e 0xaf478787c31306)))) (q (q (w 0x1e4003887b1c0e 0x231c009808110a2 0x24dc0788eb68067 0x3d3c15185ff122e) (w 0x1f143a48016806f 0x3b2470382bd1db2 0x17242e5887b10a2 0x12dc02f8595000e)) (q (w 0xdc0194017913a 0x5c02f85bf0002 0x84009808100f2 0x1e4003802a8067) (w 0x5a015c0810066 0x4c0108053084e 0x9c02b0102 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523833),(1,95044101796691105066926040558880058014021173324873758),(2,3858478138927570454423595519849804646370738197),(3,12953264249),(4,734173611150237787),(5,878288799226093659),(6,1058441580548145242),(7,124),(8,1058463023038349476),(9,84121029124205),(10,7708187226879749798243881066242112),(13,13872906416513962942518),(14,8458074317238877317892269236764716),(15,1058448729051570339),(16,117108257038457),(17,140203437547703),(18,1013415481824878682),(19,2564847064931330021664631008479573982065451064),(20,224855228514332),(21,126454105874553),(22,105565331324985),(23,102815948292244),(26,3858478138927570454424502140423040123376205845),(29,12416639145),(30,14094132197272448720961),(33,12953526441),(34,991337),(36,120),(37,11611218085),(38,12953559227),(39,17249059040),(42,1697996713200451766),(44,1532083),(46,103366442500244),(49,103366442385556),(51,959372835851485341),(53,4021732516828828614684),(54,1941661),(55,106115422937257),(56,64382384290980105471459492),(62,106664977301666),(65,77379517465979383786692776),(66,869298094726373546),(68,563016479780864056),(70,869298093518250132),(72,106115422855337),(73,959378883769417897),(74,84628054274731380652056584),(75,117111008805013),(76,140200686084250),(77,8781708649255543210138),(80,7748821341412801886614132585906204),(81,106115490046116),(82,106115422822564),(83,8670839013837727219885),(84,1148547112629698747),(85,17114259565),(86,1058470721297547448),(87,1925303),(89,106115624296618),(90,106115422822563),(92,517287686327816534756018754638004974092320),(93,126941897095534071614472256),(94,869297543963754644),(95,129206912041109),(97,92369178271801),(98,1058463021494714517),(99,129207784325282),(101,8670992135125546123354),(107,864792845495894168),(112,1053968765031489624),(115,856739739813442738857416294421),(118,1638505),(119,123159530635353),(122,127007821332569),(125,12987079838376420171801),(141,27986313341),(145,572025880273838183),(180,105563317805113),(186,4464494916889773056025),(200,1531273906991308868),(208,864783497633407033),(210,14295474266),(213,14295867482),(214,873801142919979098),(248,15100903514),(279,1058448729051619482),(282,886403455987681030135773323305),(335,114860939934220948762894368),(337,1071986469458370723),(480,140203504967873),(723,1693479915003781176),(746,140203706294465),(775,4686017987457850138680),(848,220457182003228),(854,3547457),(858,3252489),(859,213310356422684),(865,213860246470686),(867,217708537167902),(878,3514649),(932,3416411),(964,3514721),(971,3481959),(1003,3416445),(1004,15704498285),(1029,470965917450376662092883498898317918773266),(1073,25503285373),(1080,8486258947371389780024),(1112,1062978719843999914),(1146,13490307230),(1202,3383679),(1207,3416405),(1217,563016480854605880),(1224,210015244378174),(1227,3449209),(1229,572023680042254392),(1252,4464580488583174570052),(1287,792319408539014751439955533856),(1296,1720444882751332383),(1315,563016481123401784),(1368,1076488965346123938),(1372,1071985916682657955),(1377,1058450378654703779),(1382,71335294344894647226482863),(1412,210015244263471),(1420,819747501359702073),(1448,12215083160),(1512,15503573150),(1534,210015244525647),(1558,2089050),(1570,1531273906991308820),(1574,15772475579),(1611,210015244181551),(1626,11476992165),(1645,842274297670394025),(1653,71335294173757310892351652),(1673,15101239468),(1689,15101239386),(1735,100065759666233),(1748,1148546563276267675),(1767,13872816334623797616744),(1773,17046560871),(1816,628931575333132726761755623594),(1872,563016481123401816),(1898,116561655562329),(1900,563016480854835260),(1930,113262651236539),(1939,7822320312739561152576),(1955,83571004612693),(1958,116558635663509),(1997,15772115127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2444153 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x18c479382bd0035 0x192c52387db132e 0x84003842701da 0x1e009802b0102) (w 0x31a009c38b1335 0x1642aa85f90546 0x1e003800e802f 0x6e02c81ab0125)) (q (w 0xba010c0910179 0x840548d1316a2 0x18b42ad855d017e 0x400380590156) (w 0x6c30780028057 0x266c1c5839d10f6 0x21446c788c71bb6 0x1c0008f9b0056))) (q (q (w 0x22fc2e587d9030a 0x21ec01e88c08007 0x29406280208037 0x4c43d4021816a) (w 0x363c01088bf118e 0x1c0008f9b10a2 0x231c09188c08027 0x4e0098021917e)) (q (w 0x2b42af8da90015 0x10c05a80670132 0x1643168c2d009a 0xae0168a468017) (w 0xb600080071f36 0x4017c0230055 0x4c005802d000e 0x231a001c0030002)))) (q (q (q (w 0x1f0c4b288bf0036 0x33aa005c0071b9e 0x4e026804b048a 0x1ac35a80190129) (w 0x172464b86c7002a 0x22cc07d8bfd0112 0x259436e878903e2 0x1f143e187cd0fae)) (q (w 0x21446c7863309ba 0x1c18388c71006 0xc44e83cb030a 0x42df801300de) (w 0x794238801c8027 0x18c476c89c90f8a 0x5625b8001060e 0xf2c00380131e8e))) (q (q (w 0x291a009c003113a 0x4c00cc0071b1e 0x382009c00100de 0x4c003880309ba) (w 0x192a009c003113a 0x18c43e287d7002a 0x21c117800c802b 0x1c47a8ed4801b)) (q (w 0x401d8cdb010e 0x760038f468037 0x10a40d6402d913a 0x21c020801f001a) (w 0x1b0a006c03b19b6 0x11c451086b71612 0x6440ba81e5118e 0x12dc00a864f0c96))))) (q (q (q (q (w 0x336c0208485001a 0x1374000803b010e 0x25bc4018003113a 0x1f143e189650fae) (w 0x4c00381690c66 0x4143088542801b 0x21ec1c588b30cc6 0x137400088c7004a)) (q (w 0x21440038803113a 0x25943eb80030c96 0x1f143e687890f86 0x4c00381690c66) (w 0x2644002401f801a 0x9c405875b0dca 0x231c23880290d42 0x6440ba805b0692))) (q (q (w 0x311400a864f0c96 0x2594006801f096e 0x1f0c4b787d70e92 0x227431984dd0f8a) (w 0x4183880302d2 0x16540098003000e 0x18c408d87c4800b 0x3600280030036)) (q (w 0x3400280130015 0xf040778014800b 0x2e1e58c2d000e 0x2ac42ea80ef1d41) (w 0x18c025800b0fb2 0xe9c7a680b3011a 0x134021889d0132 0x2272005c001000e)))) (q (q (q (w 0xfe401a400d8006 0x1a843ad86e501ce 0x311432584710052 0xd244b787d70e92) (w 0x3b644e487c50696 0x41838631002a 0x3400e8013896e 0x360028c2d0b2a)) (q (w 0x2c00687d9005d 0x1c0008003000a 0x21465a80a28007 0x32d40384005809a) (w 0xcbc0568acd1c62 0x16443889830b7e 0x1c06b81a10002 0x4c44e400b8006))) (q (q (w 0x32c458400d805a 0x5605381cb1e2a 0x6ac2df81a50062 0x16402680050032) (w 0x22ca00cc0010006 0x1c40184e31a66 0x2c2414f80b88037 0x22cc4638105141e)) (q (w 0x7643d80071006 0x1e24356801b1a66 0x1f343e787d712ca 0x6842d387c50f86) (w 0x6600180070032 0x28445f823502e9 0x2ec4288c97103e 0x13c459808301f6)))))) (q (q (q (q (w 0x1341e5880309ba 0x231c06181e50002 0x7c200dc0070c96 0x192c2df801b002a) (w 0x402c804d1db2 0x1f2c3cb87d7132e 0x1f343c487c312ca 0x227426e86310f8a)) (q (w 0xc00388030032 0x740128870802b 0x1e2435680150342 0x1f343e787d712ca) (w 0x137431887c50f86 0x40018019113a 0x15aa00ac0071006 0x22fc40f8ddb02b6))) (q (q (w 0x169c3e5879710a2 0x1c00080051632 0x2bc00540198006 0x1374009400b8032) (w 0x200c00a800b113a 0x2e01080070b2a 0x2c0118b1910e1 0x1f6400180070002)) (q (w 0x29c0a780108027 0x16402683a71586 0x157406b807c8023 0x16431680ab0ab6) (w 0x2a00ac001000e 0x4600180010022 0xc00880150015 0x1c00881a110e2)))) (q (q (q (w 0x30b42ca800d0006 0x3134001c0130016 0x21c5e8400b8002 0xc000803b19b6) (w 0x1742168096801b 0x1640268043016a 0x4402a8dce8023 0xc0038001001a)) (q (w 0x684523400d8016 0x3400587d9000e 0x5658c8a468027 0x1c0008013000a) (w 0x16006800b0fb2 0x1f143eb800b10c5 0x14005c0f50c62 0x22002c003000e))) (q (q (w 0x1b455c809b0776 0x155400b85f9018e 0x52004cc2d00b2 0x8c3ec80070022) (w 0x400280030012 0x1f6401180070056 0x1400080030012 0x3c00380030016)) (w 0x49008a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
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
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4024,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1116 7),(R u99 (R u65 Z1670 65) 99),Z2847⟩,⟨⟨(R u107 (R u75 Z510 75) 107),Z4099,(R u107 (R u75 Z510 75) 107),(R u107 (R u75 Z510 75) 107)⟩,(R Z1294 u58 58),(R u70 Z1950 70),Z3300⟩,⟨Z752,Z1424,(R u110 Z2361 110),Z3515⟩,⟨(R Z949 u67 67),Z1536,(R u56 Z2666 56),Z3758⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4042,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u71 Z1152 71),(R u99 Z1775 99),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z580,Z4118,Z580,Z580⟩,(R (R Z1346 u11 11) u59 59),Z2016,Z3327⟩,⟨(R u1 Z802 1),Z1468,(R u110 Z2381 110),Z3574⟩,⟨Z981,Z1561,(R Z2724 u61 61),Z3817⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4061,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1191,Z1841,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u6 Z638 6),(R (R Z4148 u50 50) u114 114),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1384,Z2117,Z3380⟩,⟨Z847,Z1491,(R Z2460 u64 64),Z3615⟩,⟨(R Z1027 u5 5),Z1581,(R u56 Z2755 56),Z3854⟩⟩,⟨⟨⟨Z434,Z4079,Z434,Z434⟩,(R u57 Z1235 57),(R Z1900 u69 69),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z688 7),Z1406,Z2241,Z3443⟩,⟨Z916,Z1514,Z2594,Z3696⟩,⟨(R u6 Z1074 6),Z1619,(R u56 Z2809 56),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4029,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1124 7),(R u99 (R u65 Z1682 65) 99),(R Z2854 u120 120)⟩,⟨⟨(R u75 (R Z521 u67 67) 75),Z4104,(R u75 (R Z521 u67 67) 75),(R u75 (R Z521 u67 67) 75)⟩,Z1309,(R u7 Z1967 7),Z3309⟩,⟨(R Z761 u8 8),Z1431,(R u110 Z2366 110),Z3524⟩,⟨Z955,Z1540,Z2683,Z3762⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4047,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1158,(R u107 (R u99 Z1783 99) 107),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z601 u5 5),Z4132,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u75 Z1356 75),(R u56 Z2023 56),Z3335⟩,⟨Z814,(R Z1478 u125 125),Z2390,Z3589⟩,⟨Z999,Z1565,Z2730,Z3827⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4065,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R Z1213 u72 72) u120 120),Z1858,Z3158⟩,⟨⟨(R u6 Z650 6),Z4153,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1388,(R Z2141 u58 58),Z3386⟩,⟨Z873,Z1496,(R u57 Z2499 57),Z3620⟩,⟨Z1037,Z1586,(R u56 Z2767 56),Z3861⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4084,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u121 Z1252 121),(R u6 Z1912 6),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u7 Z706 7),Z1412,Z2276,Z3470⟩,⟨Z925,Z1519,(R (R Z2618 u35 35) u59 59),Z3712⟩,⟨(R u70 Z1089 70),Z1628,(R u56 Z2813 56),Z3883⟩⟩⟩,⟨⟨⟨⟨Z141,Z4033,Z141,Z141⟩,(R u7 Z1130 7),Z1704,(R u56 Z2862 56)⟩,⟨⟨(R Z551 u11 11),Z4108,(R Z551 u11 11),(R Z551 u11 11)⟩,(R Z1319 u122 122),(R u7 Z1978 7),(R Z3316 u120 120)⟩,⟨Z777,(R Z1450 u61 61),(R u110 Z2371 110),Z3550⟩,⟨Z965,Z1545,(R (R Z2696 u114 114) u120 120),Z3784⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4051,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u56 Z1170 56),(R u99 (R Z1795 u67 67) 99),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨Z618,Z4139,Z618,Z618⟩,Z1376,Z2048,Z3351⟩,⟨(R u65 Z828 65),Z1482,(R Z2404 u43 43),Z3598⟩,⟨Z1003,Z1570,Z2739,Z3831⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R Z4070 u50 50) u114 114),(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1220 57),(R Z1875 u5 5),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4159,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1392,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3413⟩,⟨(R (R Z895 u66 66) u114 114),Z1502,(R u57 Z2506 57),Z3641⟩,⟨Z1045,Z1595,Z2788,Z3866⟩⟩,⟨⟨⟨Z459,Z4089,Z459,Z459⟩,(R u121 Z1260 121),(R u6 Z1924 6),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨(R u75 (R u71 Z723 71) 75),Z1416,(R (R Z2301 u46 46) u61 61),Z3491⟩,⟨Z931,Z1525,Z2647,Z3733⟩,⟨(R u70 Z1097 70),Z1637,Z2819,Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4037,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u71 Z1144 71),Z1730,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u75 Z555 75),Z4114,(R u75 Z555 75),(R u75 Z555 75)⟩,Z1327,(R u99 (R u71 Z1997 71) 99),Z3320⟩,⟨(R Z789 u72 72),Z1456,(R u110 Z2377 110),Z3568⟩,⟨Z974,Z1550,Z2713,Z3792⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z4056 u50 50) u114 114),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u56 Z1178 56),Z1825,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R Z627 u69 69),Z4144,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1380,(R u57 Z2072 57),Z3373⟩,⟨(R u65 Z835 65),Z1486,Z2444,Z3610⟩,⟨Z1013,Z1575,(R Z2750 u125 125),Z3837⟩⟩,⟨⟨⟨Z424,Z4075,Z424,Z424⟩,(R u57 Z1229 57),Z1889,(R u110 Z3204 110)⟩,⟨⟨(R u70 Z676 70),Z4166,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1402,Z2237,Z3433⟩,⟨Z905,Z1510,(R u121 Z2529 121),Z3663⟩,⟨Z1057,(R Z1612 u64 64),(R (R Z2805 u114 114) u120 120),Z3875⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4094,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1275,(R u110 (R u70 Z1940 70) 110),Z3293⟩,⟨Z745,Z1420,(R u110 Z2357 110),Z3501⟩,⟨Z939,Z1532,Z2655,Z3752⟩,⟨(R u70 Z1103 70),(R u1 Z1647 1),Z2843,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4025 u50 50) u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1118 7),(R u65 Z1673 65),Z2849⟩,⟨⟨(R u107 (R u75 Z513 75) 107),Z4100,(R u107 (R u75 Z513 75) 107),(R u107 (R u75 Z513 75) 107)⟩,Z1298,(R u110 (R u70 Z1951 70) 110),Z3302⟩,⟨Z755,Z1426,(R u110 Z2362 110),Z3517⟩,⟨(R Z950 u67 67),Z1537,Z2667,Z3759⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4043,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1153 71),(R u107 (R u99 Z1777 99) 107),(R u57 Z2926 57)⟩,⟨⟨Z590,Z4120,Z590,Z590⟩,(R (R Z1347 u11 11) u59 59),(R u56 Z2017 56),Z3328⟩,⟨(R u1 Z804 1),Z1471,Z2384,Z3575⟩,⟨Z993,Z1562,(R Z2725 u61 61),Z3823⟩⟩,⟨⟨⟨Z368,Z4062,Z368,Z368⟩,Z1194,(R Z1851 u108 108),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u6 Z641 6),(R (R Z4150 u50 50) u114 114),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1385,Z2121,Z3382⟩,⟨Z856,Z1492,(R (R Z2461 u46 46) u64 64),Z3616⟩,⟨Z1032,Z1582,(R u56 Z2756 56),Z3858⟩⟩,⟨⟨⟨Z437,Z4081,Z437,Z437⟩,(R u121 Z1246 121),(R Z1901 u69 69),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z694 7),Z1408,Z2242,Z3445⟩,⟨(R Z919 u3 3),Z1516,Z2601,Z3707⟩,⟨(R u6 Z1076 6),Z1620,(R u56 Z2810 56),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4030,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1126 7),Z1694,(R Z2855 u120 120)⟩,⟨⟨Z527,Z4105,Z527,Z527⟩,Z1312,(R u7 Z1968 7),(R Z3311 u120 120)⟩,⟨(R Z763 u8 8),Z1434,(R u110 Z2367 110),Z3540⟩,⟨Z956,Z1541,Z2693,Z3763⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4048,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1163,(R u99 Z1784 99),(R u121 Z2943 121)⟩,⟨⟨(R Z602 u5 5),(R (R Z4133 u50 50) u114 114),(R Z602 u5 5),(R Z602 u5 5)⟩,(R u75 Z1360 75),(R u56 Z2025 56),Z3337⟩,⟨(R u65 Z821 65),(R Z1479 u125 125),Z2392,Z3591⟩,⟨Z1000,Z1566,Z2732,Z3828⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4066,(R u1 Z385 1),(R u1 Z385 1)⟩,(R (R Z1214 u72 72) u120 120),Z1860,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z661 70),Z4155,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1389,(R (R Z2142 u46 46) u58 58),Z3388⟩,⟨Z876,Z1497,(R u57 Z2502 57),Z3632⟩,⟨Z1039,Z1587,(R u56 Z2768 56),Z3862⟩⟩,⟨⟨⟨Z450,Z4085,Z450,Z450⟩,(R u121 Z1255 121),(R u6 Z1915 6),Z3246⟩,⟨(R u71 Z714 71),Z1413,Z2289,Z3472⟩,⟨Z926,Z1520,(R (R Z2619 u35 35) u59 59),Z3713⟩,⟨(R u70 Z1091 70),Z1634,(R u56 Z2814 56),Z3884⟩⟩⟩,⟨⟨⟨⟨Z161,Z4034,Z161,Z161⟩,Z1132,(R (R Z1716 u2 2) u50 50),(R u56 Z2863 56)⟩,⟨⟨(R Z552 u11 11),Z4110,(R Z552 u11 11),(R Z552 u11 11)⟩,(R Z1320 u122 122),(R u71 Z1988 71),Z3317⟩,⟨Z781,(R Z1451 u61 61),(R u110 Z2372 110),Z3563⟩,⟨Z966,Z1546,(R (R Z2699 u114 114) u120 120),Z3786⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4052,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u56 Z1172 56),Z1799,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z619,(R (R Z4140 u50 50) u114 114),Z619,Z619⟩,Z1377,(R (R Z2060 u72 72) u120 120),Z3352⟩,⟨(R u65 Z830 65),Z1483,Z2435,Z3599⟩,⟨Z1004,Z1571,Z2745,Z3832⟩⟩,⟨⟨⟨(R u75 (R u65 Z405 65) 75),Z4071,(R u75 (R u65 Z405 65) 75),(R u75 (R u65 Z405 65) 75)⟩,(R u57 Z1223 57),Z1881,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u70 Z670 70),Z4160,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1393,Z2234,Z3415⟩,⟨(R (R Z896 u66 66) u114 114),Z1505,(R Z2511 u50 50),Z3654⟩,⟨Z1048,Z1599,(R (R Z2802 u114 114) u120 120),Z3868⟩⟩,⟨⟨⟨Z463,Z4090,Z463,Z463⟩,(R u121 Z1261 121),(R Z1926 u46 46),(R (R Z3261 u111 111) u125 125)⟩,⟨(R u71 Z726 71),Z1417,(R u110 Z2311 110),Z3495⟩,⟨Z933,Z1526,(R u56 Z2652 56),Z3735⟩,⟨(R u70 Z1099 70),Z1638,Z2823,Z4016⟩⟩⟩,⟨⟨⟨⟨Z187,Z4039,Z187,Z187⟩,(R u71 Z1146 71),(R (R Z1742 u66 66) u114 114),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u75 Z556 75),Z4115,(R u75 Z556 75),(R u75 Z556 75)⟩,(R Z1343 u11 11),(R u71 Z2000 71),Z3321⟩,⟨Z792,Z1460,(R u110 Z2378 110),Z3569⟩,⟨Z975,Z1552,Z2716,Z3803⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4057,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u56 Z1181 56),(R u99 Z1828 99),Z3096⟩,⟨⟨(R Z628 u69 69),Z4145,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1381,(R u57 Z2074 57),Z3375⟩,⟨(R u65 Z837 65),Z1487,(R (R Z2456 u46 46) u64 64),Z3611⟩,⟨Z1019,Z1576,(R Z2751 u125 125),Z3839⟩⟩,⟨⟨⟨Z425,Z4076,Z425,Z425⟩,(R u57 Z1231 57),Z1890,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z4167,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1403,Z2238,Z3434⟩,⟨Z907,Z1511,(R u121 Z2531 121),Z3670⟩,⟨(R u6 Z1063 6),(R Z1613 u64 64),Z2806,Z3876⟩⟩,⟨⟨⟨(R u107 (R u75 Z504 75) 107),(R (R Z4095 u50 50) u114 114),(R u107 (R u75 Z504 75) 107),(R u107 (R u75 Z504 75) 107)⟩,(R Z1291 u58 58),(R u70 Z1941 70),Z3294⟩,⟨Z746,Z1421,(R u110 Z2358 110),Z3508⟩,⟨(R Z945 u67 67),Z1533,Z2656,Z3754⟩,⟨Z1105,(R u1 Z1649 1),Z2844,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4026,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1120 7),(R u65 Z1676 65),Z2850⟩,⟨⟨(R u107 (R u75 Z516 75) 107),Z4101,(R u107 (R u75 Z516 75) 107),(R u107 (R u75 Z516 75) 107)⟩,Z1301,Z1958,Z3303⟩,⟨Z758,Z1427,(R u110 Z2363 110),Z3519⟩,⟨Z951,Z1538,Z2681,Z3760⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4045,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1155 71),(R u99 Z1778 99),(R u57 Z2927 57)⟩,⟨⟨Z596,Z4121,Z596,Z596⟩,(R (R Z1348 u11 11) u59 59),(R u56 Z2019 56),Z3331⟩,⟨(R u1 Z808 1),(R Z1476 u125 125),Z2385,Z3577⟩,⟨Z995,Z1563,Z2727,Z3825⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4063,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1200,Z1852,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u6 Z644 6),(R (R Z4151 u50 50) u114 114),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1386,(R (R Z2138 u46 46) u58 58),Z3384⟩,⟨(R (R Z868 u2 2) u50 50),Z1493,(R (R Z2486 u108 108) u111 111),Z3617⟩,⟨Z1034,Z1583,(R u56 Z2757 56),Z3859⟩⟩,⟨⟨⟨Z440,Z4082,Z440,Z440⟩,(R u121 Z1249 121),Z1905,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z695 7),Z1410,Z2243,Z3446⟩,⟨(R Z921 u3 3),Z1517,(R (R Z2615 u35 35) u59 59),Z3708⟩,⟨(R u6 Z1077 6),Z1622,(R u56 Z2811 56),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4031,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1127 7),Z1695,(R Z2856 u120 120)⟩,⟨⟨Z540,(R (R Z4106 u50 50) u114 114),Z540,Z540⟩,(R Z1317 u122 122),(R u7 Z1973 7),(R Z3314 u120 120)⟩,⟨Z771,Z1445,(R u110 Z2368 110),Z3545⟩,⟨Z962,Z1543,(R (R Z2694 u114 114) u120 120),Z3764⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4049,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u56 Z1167 56),(R u107 (R u99 Z1786 99) 107),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z612,Z4134,Z612,Z612⟩,(R Z1370 u123 123),(R u56 Z2028 56),Z3339⟩,⟨(R u65 Z824 65),(R Z1480 u125 125),Z2396,Z3593⟩,⟨Z1001,Z1567,Z2733,Z3829⟩⟩,⟨⟨⟨(R u75 (R u65 Z396 65) 75),Z4068,(R u75 (R u65 Z396 65) 75),(R u75 (R u65 Z396 65) 75)⟩,(R (R Z1215 u72 72) u120 120),Z1866,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z664 70),Z4156,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1390,(R (R Z2143 u46 46) u58 58),Z3390⟩,⟨Z882,Z1499,(R u57 Z2503 57),Z3633⟩,⟨Z1041,Z1588,(R Z2778 u50 50),Z3863⟩⟩,⟨⟨⟨Z451,Z4087,Z451,Z451⟩,(R u121 Z1257 121),(R u6 Z1918 6),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨(R u75 (R u71 Z717 71) 75),Z1414,(R (R Z2297 u46 46) u61 61),Z3483⟩,⟨Z928,Z1522,(R u99 Z2623 99),Z3715⟩,⟨(R u70 Z1093 70),Z1635,(R u56 Z2815 56),Z3885⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4035,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u71 Z1139 71),Z1721,(R u56 Z2865 56)⟩,⟨⟨Z553,Z4111,Z553,Z553⟩,(R Z1321 u122 122),(R u99 (R u71 Z1991 71) 99),Z3318⟩,⟨Z784,(R Z1453 u61 61),(R u110 Z2374 110),Z3564⟩,⟨Z972,Z1547,Z2700,Z3787⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4054,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1174,(R Z1820 u35 35),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z622,Z4141,Z622,Z622⟩,Z1378,(R (R Z2061 u72 72) u120 120),Z3353⟩,⟨(R u65 Z832 65),Z1484,Z2440,Z3602⟩,⟨Z1008,Z1572,(R Z2747 u125 125),Z3833⟩⟩,⟨⟨⟨(R u75 (R u65 Z408 65) 75),Z4072,(R u75 (R u65 Z408 65) 75),(R u75 (R u65 Z408 65) 75)⟩,(R u57 Z1225 57),Z1884,(R u110 Z3198 110)⟩,⟨⟨(R u70 Z673 70),Z4161,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1394,Z2235,Z3417⟩,⟨Z898,Z1508,(R u121 Z2525 121),Z3656⟩,⟨(R Z1051 u69 69),(R Z1609 u64 64),(R Z2803 u120 120),Z3873⟩⟩,⟨⟨⟨Z466,Z4091,Z466,Z466⟩,Z1263,(R u70 Z1935 70),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨(R u75 (R u71 Z729 71) 75),Z1418,(R (R (R Z2328 u105 105) u111 111) u125 125),Z3498⟩,⟨Z935,Z1528,(R u56 Z2653 56),Z3737⟩,⟨(R u70 Z1100 70),Z1639,Z2824,Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4040,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u71 Z1148 71),(R (R Z1744 u66 66) u114 114),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u75 Z558 75),(R (R Z4116 u50 50) u114 114),(R u75 Z558 75),(R u75 Z558 75)⟩,(R Z1344 u59 59),(R u99 (R u71 Z2003 71) 99),Z3323⟩,⟨(R u1 Z795 1),Z1465,(R u110 Z2379 110),Z3570⟩,⟨Z976,Z1553,(R Z2721 u61 61),Z3805⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4058,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1184 u8 8),(R u99 Z1829 99),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z631 u69 69),Z4146,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1382,(R u57 Z2081 57),Z3376⟩,⟨Z840,Z1488,(R (R Z2458 u46 46) u64 64),Z3613⟩,⟨Z1022,Z1578,(R Z2752 u125 125),Z3840⟩⟩,⟨⟨⟨Z431,Z4077,Z431,Z431⟩,(R u57 Z1232 57),Z1892,Z3211⟩,⟨(R u110 (R u70 Z679 70) 110),Z1404,Z2239,Z3437⟩,⟨Z911,Z1512,(R u121 Z2532 121),Z3675⟩,⟨(R u6 Z1069 6),Z1614,(R u56 Z2807 56),Z3877⟩⟩,⟨⟨⟨(R u75 Z506 75),Z4096,(R u75 Z506 75),(R u75 Z506 75)⟩,(R Z1292 u58 58),(R u110 (R u70 Z1946 70) 110),Z3296⟩,⟨Z749,Z1422,(R u110 Z2359 110),Z3510⟩,⟨(R Z947 u67 67),Z1534,(R u56 Z2664 56),Z3756⟩,⟨Z1110,(R u1 Z1650 1),Z2845,Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4027,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1122 7),(R u99 (R u65 Z1679 65) 99),(R Z2853 u120 120)⟩,⟨⟨(R u107 (R u75 Z519 75) 107),Z4102,(R u107 (R u75 Z519 75) 107),(R u107 (R u75 Z519 75) 107)⟩,Z1303,(R u7 Z1962 7),Z3306⟩,⟨(R Z760 u8 8),Z1428,(R u110 Z2365 110),Z3522⟩,⟨Z952,Z1539,Z2682,Z3761⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4046,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1156 71),(R u107 (R u99 Z1780 99) 107),(R u57 Z2928 57)⟩,⟨⟨Z599,Z4122,Z599,Z599⟩,(R u75 Z1354 75),Z2022,Z3333⟩,⟨(R u1 Z811 1),(R Z1477 u125 125),Z2386,Z3579⟩,⟨Z998,Z1564,Z2729,Z3826⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4064,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R Z1212 u72 72) u120 120),Z1857,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u6 Z647 6),(R (R Z4152 u50 50) u114 114),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1387,(R (R Z2140 u46 46) u58 58),Z3385⟩,⟨Z872,Z1494,Z2488,Z3619⟩,⟨Z1035,Z1585,Z2761,Z3860⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z4083 u50 50) u114 114),(R Z442 u2 2),(R Z442 u2 2)⟩,(R u121 Z1251 121),(R u6 Z1909 6),(R (R Z3235 u61 61) u64 64)⟩,⟨(R u7 Z701 7),Z1411,(R Z2247 u43 43),Z3469⟩,⟨(R Z924 u3 3),Z1518,(R Z2616 u59 59),Z3710⟩,⟨(R u70 Z1086 70),Z1626,(R u56 Z2812 56),Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4032,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1129 7),Z1698,(R Z2857 u120 120)⟩,⟨⟨(R Z550 u11 11),Z4107,(R Z550 u11 11),(R Z550 u11 11)⟩,(R Z1318 u122 122),(R u7 Z1974 7),(R Z3315 u120 120)⟩,⟨Z775,Z1449,(R u110 Z2369 110),Z3546⟩,⟨Z964,Z1544,(R (R Z2695 u114 114) u120 120),Z3773⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4050,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1168,(R u107 (R u99 Z1789 99) 107),Z3052⟩,⟨⟨Z616,Z4137,Z616,Z616⟩,Z1375,(R Z2033 u8 8),Z3341⟩,⟨(R u65 Z826 65),Z1481,Z2398,Z3596⟩,⟨Z1002,Z1569,Z2738,Z3830⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4069,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1216,Z1869,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z667 70),Z4157,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1391,(R u110 Z2161 110),Z3412⟩,⟨(R (R Z894 u66 66) u114 114),Z1500,(R u57 Z2505 57),Z3635⟩,⟨Z1043,Z1590,Z2787,Z3864⟩⟩,⟨⟨⟨Z457,Z4088,Z457,Z457⟩,(R u121 Z1258 121),(R u6 Z1921 6),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u71 Z720 71),Z1415,(R (R Z2299 u46 46) u61 61),Z3488⟩,⟨Z929,Z1523,(R Z2642 u123 123),Z3729⟩,⟨(R u70 Z1095 70),Z1636,Z2817,Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4036,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u71 Z1142 71),Z1724,(R u56 Z2871 56)⟩,⟨⟨(R u75 Z554 75),Z4112,(R u75 Z554 75),(R u75 Z554 75)⟩,Z1322,(R u71 Z1994 71),Z3319⟩,⟨(R Z787 u72 72),(R Z1454 u61 61),(R u110 Z2376 110),Z3566⟩,⟨Z973,Z1549,Z2712,Z3789⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4055,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u56 Z1176 56),(R Z1824 u35 35),(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z625,Z4142,Z625,Z625⟩,Z1379,(R u57 Z2070 57),Z3372⟩,⟨(R u65 Z834 65),Z1485,Z2442,Z3608⟩,⟨Z1009,Z1573,(R Z2748 u125 125),Z3835⟩⟩,⟨⟨⟨Z421,Z4074,Z421,Z421⟩,(R u57 Z1226 57),Z1886,(R u110 Z3200 110)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4165,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1395,Z2236,Z3432⟩,⟨Z902,Z1509,(R u121 Z2528 121),Z3661⟩,⟨(R Z1053 u69 69),(R Z1610 u64 64),(R Z2804 u114 114),Z3874⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4093,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1269,(R u70 Z1938 70),Z3291⟩,⟨Z739,Z1419,(R u110 Z2356 110),Z3500⟩,⟨Z937,Z1531,(R u56 Z2654 56),Z3741⟩,⟨(R u70 Z1102 70),Z1640,Z2832,Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z4041 u50 50) u114 114),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u71 Z1150 71),(R u107 (R u99 Z1774 99) 107),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R Z579 u108 108),Z4117,(R Z579 u108 108),(R Z579 u108 108)⟩,(R (R Z1345 u11 11) u59 59),Z2011,Z3325⟩,⟨(R u1 Z798 1),Z1466,(R u110 Z2380 110),Z3572⟩,⟨Z977,Z1555,(R Z2722 u61 61),Z3806⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4060,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1190,(R u99 Z1835 99),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u6 Z635 6),(R (R Z4147 u50 50) u114 114),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1383,(R u57 Z2083 57),Z3378⟩,⟨Z845,Z1490,(R (R Z2459 u46 46) u64 64),Z3614⟩,⟨(R Z1025 u5 5),Z1579,Z2753,Z3841⟩⟩,⟨⟨⟨Z433,Z4078,Z433,Z433⟩,(R u57 Z1234 57),Z1895,Z3231⟩,⟨Z686,Z1405,Z2240,Z3441⟩,⟨Z913,Z1513,(R Z2537 u114 114),Z3689⟩,⟨(R u6 Z1073 6),Z1617,(R u56 Z2808 56),Z3878⟩⟩,⟨⟨⟨(R u107 (R u75 Z507 75) 107),Z4097,(R u107 (R u75 Z507 75) 107),(R u107 (R u75 Z507 75) 107)⟩,(R Z1293 u58 58),(R u110 (R u70 Z1949 70) 110),Z3297⟩,⟨Z751,Z1423,(R u110 Z2360 110),Z3512⟩,⟨(R Z948 u67 67),Z1535,(R u56 Z2665 56),Z3757⟩,⟨(R u7 Z1113 7),(R u1 Z1659 1),Z2846,Z4023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
