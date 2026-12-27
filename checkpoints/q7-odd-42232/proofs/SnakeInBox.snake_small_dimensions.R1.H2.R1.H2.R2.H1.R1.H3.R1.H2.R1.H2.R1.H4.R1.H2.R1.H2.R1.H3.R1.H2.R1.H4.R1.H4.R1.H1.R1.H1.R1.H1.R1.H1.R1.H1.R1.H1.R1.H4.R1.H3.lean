import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138550679928886) (lf 286739) (lf 286739)) (lf 4228243495) (lf 7315497035) (lf 8855513644349823500462)) (node (lf 810733705035423890) (lf 66524279136309) (lf 120960776315028) (lf 3195139)) (node (lf 1302559) (lf 106115557187765) (lf 14967070879) (lf 3522875)) (node (lf 127005875314855) (lf 13356277955) (lf 61030076801067) (lf 3449251))) (node (node (node (lf 368669) (lf 1572928) (lf 368669) (lf 368669)) (lf 62125695688745) (lf 5436465227) (lf 8892402629997261095088)) (node (lf 13745439023113) (lf 66524279021593) (lf 119311307448473) (lf 3244301)) (node (lf 12819095703) (lf 1564735) (lf 7181459523) (lf 3457353)) (node (lf 101716168335497) (lf 116561924366530) (lf 62129722712109) (lf 3473791))) (node (node (node (lf 1812111379) (lf 128657088397396) (lf 1812111379) (lf 1812111379)) (lf 864788446912544936) (lf 16040714439) (lf 208915598639164)) (node (lf 32437539397651) (lf 136901614182553) (lf 999920078253801626) (lf 3490073)) (node (lf 2885984291) (lf 69823216672799) (lf 130857454854310) (lf 3277149)) (node (lf 129204361715875) (lf 126457663258823) (lf 1135039063399170220) (lf 139648178307096))) (node (node (node (lf 46732801122323) (lf 128658296356966) (lf 46732801122323) (lf 46732801122323)) (lf 1387141674136010772) (lf 5704933443) (lf 17114833089)) (node (lf 4093878299) (lf 35738222026805) (lf 139103053766869) (lf 3244331)) (node (lf 94569275629730) (lf 9371810785588751483038) (lf 132506789404841) (lf 3309933)) (node (lf 12684992683) (lf 8560262142083443769480) (lf 110620845065368920025317422) (lf 126455917625396)))) (node (node (node (node (lf 1335443) (lf 116560715481146) (lf 1335443) (lf 1335443)) (lf 11879702695) (lf 6241755205) (lf 1974385)) (node (lf 1677910035) (lf 31339772715033) (lf 6376022087) (lf 3293443)) (node (lf 6375612447) (lf 139100906021045) (lf 140202699612319) (lf 3309887)) (node (lf 1035923583082487970) (lf 1613893) (lf 13355938164155175485482) (lf 3187075))) (node (node (node (lf 1679517) (lf 136352327729216) (lf 1679517) (lf 1679517)) (lf 62126769446957) (lf 6375989323) (lf 25233924200)) (node (lf 10330428896601853558792) (lf 136901614297269) (lf 16711884953) (lf 3162383)) (node (lf 1318945) (lf 69823350956091) (lf 61029808365607) (lf 3211601)) (node (lf 8560081976655523119240) (lf 56629748359235) (lf 68727060930605) (lf 98966247473176))) (node (node (node (lf 5570256915) (lf 139652204838996) (lf 5570256915) (lf 5570256915)) (lf 1482915) (lf 62127843418185) (lf 139104060407996)) (node (lf 10404224882845128286226) (lf 11584834534455803985946) (lf 68725718605909) (lf 3178785)) (node (lf 6644129827) (lf 106115691405471) (lf 1908841) (lf 3342687)) (node (lf 1417261) (lf 12101532526851584983048) (lf 62129856929871) (lf 105564391079976))) (node (node (node (lf 46732801187861) (lf 139653412798566) (lf 46732801187861) (lf 46732801187861)) (lf 1499191) (lf 679955) (lf 2089201)) (node (lf 4093878293) (lf 33539064504365) (lf 14832803997) (lf 3375413)) (node (lf 56627600613411) (lf 35738356260913) (lf 136905372803273) (lf 3309935)) (node (lf 12684992677) (lf 12175328513094859710530) (lf 140203907735783) (lf 138550545711156)))) (node (node (node (node (lf 1122313) (lf 128655343566906) (lf 1122313) (lf 1122313)) (lf 12819226795) (lf 14832738507) (lf 13577312605488510992432)) (node (lf 10256632915856673923090) (lf 35737953542169) (lf 188022797254726) (lf 3449251)) (node (lf 4228112407) (lf 106115557138589) (lf 1810649) (lf 3440961)) (node (lf 31339370061863) (lf 1459208065542299714) (lf 130857723322570) (lf 3416479))) (node (node (node (lf 647199) (lf 128656283091016) (lf 647199) (lf 647199)) (lf 97318524526761) (lf 7449862223) (lf 206716307046456)) (node (lf 88520954912905) (lf 136901614297257) (lf 51133398278171) (lf 3293455)) (node (lf 106113677910169) (lf 69823350956079) (lf 13208337187768711561254) (lf 3424597)) (node (lf 1400875) (lf 6912794691) (lf 132507057873101) (lf 109961363914776))) (node (node (node (lf 1220755) (lf 138553095848026) (lf 1220755) (lf 1220755)) (lf 1499283) (lf 14027448521) (lf 210015244632126)) (node (lf 120407060603027) (lf 1414164371814563866) (lf 68725718556701) (lf 3309861)) (node (lf 1368227) (lf 140200551866551) (lf 66527500755017) (lf 3408231)) (node (lf 7315234859) (lf 128107132035269) (lf 69826572574799) (lf 138549740404776))) (node (node (node (lf 99516071190675) (lf 139653681234026) (lf 99516071190675) (lf 99516071190675)) (lf 1396149973103861782) (lf 51132995624981) (lf 2072769)) (node (lf 10537361557) (lf 68723570860061) (lf 8523604059) (lf 3522869)) (node (lf 56628540203047) (lf 11806208974138999439392) (lf 1117024664621465800) (lf 3482023)) (node (lf 1433647) (lf 129207314784459) (lf 131407411994831) (lf 109963377180726)))) (node (node (node (node (lf 110512261243017) (lf 139650460008506) (lf 110512261243017) (lf 110512261243017)) (lf 16040583343) (lf 15906480325) (lf 16175194345)) (node (lf 100065759912082) (lf 66524279119897) (lf 14564368585) (lf 3178761)) (node (lf 12819112095) (lf 7084401006900703232156) (lf 999920078052524192) (lf 3227973)) (node (lf 89464347826474012186542088) (lf 117111747289283) (lf 130857655943338) (lf 3359103))) (node (node (node (lf 1695903) (lf 139651399532616) (lf 1695903) (lf 1695903)) (lf 106114751766697) (lf 13893198023) (lf 2072701)) (node (lf 7969822186296669536392) (lf 101716973658265) (lf 12765570287405265141786) (lf 3195157)) (node (lf 10805813401) (lf 69823216705591) (lf 131407277777063) (lf 3359067)) (node (lf 102816082665643) (lf 127007083520195) (lf 1135039063399416012) (lf 128653061865496))) (node (node (node (lf 1220629) (lf 1966192) (lf 1220629) (lf 1220629)) (lf 33538661720085) (lf 16174948553) (lf 17114587327)) (node (lf 120409073868947) (lf 105015911211163) (lf 14832853197) (lf 3424553)) (node (lf 1315075283132653602) (lf 140200551833759) (lf 62129453998121) (lf 3441003)) (node (lf 7315234853) (lf 8560262142083443769540) (lf 69826438324303) (lf 105565196386356))) (node (node (node (lf 99516339658901) (lf 138555109113976) (lf 99516339658901) (lf 99516339658901)) (lf 855785096552431766) (lf 119311307415701) (lf 1974465)) (node (lf 12684861589) (lf 68723839311917) (lf 8523603999) (lf 3309881)) (node (lf 100616656707747) (lf 7121298999747529801888) (lf 1117024664621220008) (lf 3252619)) (node (lf 7449485359) (lf 129207314768067) (lf 140203773452495) (lf 126456051843126))))) (node (node (node (node (node (lf 548883) (lf 139650191573046) (lf 548883) (lf 548883)) (lf 7449468967) (lf 5436448837) (lf 9372026984762365821102)) (node (lf 954862087519248530) (lf 35737953558569) (lf 118761551593620) (lf 3219847)) (node (lf 2214846491) (lf 106115557187757) (lf 17114587343) (lf 3162431)) (node (lf 127005338427555) (lf 13624713411) (lf 13355938164705535475786) (lf 3473785))) (node (node (node (lf 630829) (lf 126456722931776) (lf 630829) (lf 630829)) (lf 62126769446959) (lf 6376005711) (lf 811091)) (node (lf 31337759301641) (lf 94298575369917379513745432) (lf 136903762026649) (lf 3260685)) (node (lf 14966579351) (lf 35738356244535) (lf 7181459491) (lf 3162443)) (node (lf 128104984289445) (lf 116561924391109) (lf 68726792478797) (lf 3506559))) (node (node (node (lf 5570207763) (lf 131955623329876) (lf 5570207763) (lf 5570207763)) (lf 1080969475564880040) (lf 16040845519) (lf 1711436585126035516)) (node (lf 50031738724379) (lf 9150449853405433594024) (lf 120960977551514) (lf 3162395)) (node (lf 6644080675) (lf 96111964126363120197550110) (lf 127558852591782) (lf 3342685)) (node (lf 129205167055019) (lf 126457663250626) (lf 1957999) (lf 98967321215016))) (node (node (node (lf 29139004497941) (lf 131956831289446) (lf 29139004497941) (lf 29139004497941)) (lf 11363464596172608667668) (lf 5704933395) (lf 17114800369)) (node (lf 6241361947) (lf 35738222026797) (lf 121510733455517) (lf 3260715)) (node (lf 98967322140834) (lf 9371810785588483047582) (lf 136904835915977) (lf 3342701)) (node (lf 15906218155) (lf 8560262142083443753096) (lf 132507192090855) (lf 128654940913716)))) (node (node (node (node (lf 1597587) (lf 119859250413626) (lf 1597587) (lf 1597587)) (lf 12819243183) (lf 7315497029) (lf 62129856946281)) (node (lf 3691192343) (lf 66524279136297) (lf 6376022039) (lf 3326211)) (node (lf 2080595991) (lf 139100906021037) (lf 1827037) (lf 3350935)) (node (lf 1035927981531652258) (lf 46734143692867) (lf 131407546245323) (lf 3219847))) (node (node (node (lf 1679533) (lf 138551351017536) (lf 1679533) (lf 1679533)) (lf 62126769446953) (lf 7449731147) (lf 206716307046456)) (node (lf 10330428900450345598984) (lf 106115288719529) (lf 136903761928345) (lf 3211535)) (node (lf 1297054836638056472) (lf 35738356211759) (lf 56631493189671) (lf 3342673)) (node (lf 8560118005452542083208) (lf 5302198343) (lf 13429734148749316948012) (lf 100065759117336))) (node (node (node (lf 10109185061857406386195) (lf 1785946) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 1482899) (lf 1513254010252525640) (lf 2089087)) (node (lf 10404368998033204142098) (lf 1414164371881812010) (lf 68725718605901) (lf 3211553)) (node (lf 11476967587) (lf 106115691372719) (lf 66528037642343) (lf 3514795)) (node (lf 3288703019) (lf 12101532530700077023240) (lf 62129856929839) (lf 1376296))) (node (node (node (lf 10182836931263069331474) (lf 131957099724906) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 34638441930791) (lf 6107586627) (lf 2089153)) (node (lf 6241361941) (lf 33539064504349) (lf 139103053717709) (lf 3391797)) (node (lf 56628003282983) (lf 11806208975238779568176) (lf 136905372803241) (lf 3408241)) (node (lf 15906218149) (lf 120410416455883) (lf 132507192058063) (lf 139650057355316)))) (node (node (node (node (lf 40134926082057) (lf 131953878499386) (lf 40134926082057) (lf 40134926082057)) (lf 16040452267) (lf 15906480331) (lf 13577312605488242360368)) (node (lf 87421443301523) (lf 66524816023605) (lf 188022797254678) (lf 3482023)) (node (lf 6375596055) (lf 139101174472861) (lf 1810593) (lf 3522881)) (node (lf 26940786647049) (lf 1459212463857246274) (lf 130857723322538) (lf 3441021))) (node (node (node (lf 647215) (lf 131954818023496) (lf 647215) (lf 647215)) (lf 106114751783085) (lf 14027448519) (lf 16712016089)) (node (lf 101715094446217) (lf 136901614297241) (lf 12765570287955625001034) (lf 3326223)) (node (lf 10805829785) (lf 69823350956063) (lf 13208364209916567142438) (lf 3490133)) (node (lf 58827831894059) (lf 6912860231) (lf 132507057873069) (lf 119856968712216))) (node (node (node (lf 10403111059) (lf 139652607492186) (lf 10403111059) (lf 10403111059)) (lf 1532067) (lf 132505178595529) (lf 210015244501054)) (node (lf 120409073885339) (lf 12685107355) (lf 12839352759550854397980) (lf 3211559)) (node (lf 1351717) (lf 140200551866543) (lf 66527500754985) (lf 3424615)) (node (lf 3288703013) (lf 114912455598217) (lf 69826572574767) (lf 139649252048936))) (node (node (node (lf 117108257235091) (lf 136355548954736) (lf 117108257235091) (lf 117108257235091)) (lf 1396146674501730326) (lf 1531274456545771588) (lf 2040049)) (node (lf 12684861595) (lf 35738221977645) (lf 69825364451407) (lf 3359031)) (node (lf 10846928735012546469922) (lf 12953559225) (lf 1117024664621465768) (lf 3359091)) (node (lf 3288719403) (lf 120410416439491) (lf 131407411994799) (lf 116560447045686)))) (node (node (node (node (lf 11275534473) (lf 109964048269376) (lf 11275534473) (lf 11275534473)) (lf 8781505959783715651750) (lf 15906611405) (lf 16175177961)) (node (lf 100066162565266) (lf 35737953443865) (lf 16711885013) (lf 3227913)) (node (lf 10671579287) (lf 9298023808194401697964) (lf 7181492323) (lf 3342661)) (node (lf 89464347826477860678582280) (lf 117111747322053) (lf 1941613) (lf 3383707))) (node (node (node (lf 1695919) (lf 119860995244116) (lf 1695919) (lf 1695919)) (lf 132503030833321) (lf 14966972619) (lf 68726792364093)) (node (lf 7969822190145161576584) (lf 136901614280873) (lf 122610379350219) (lf 3227925)) (node (lf 12953329817) (lf 69823216705583) (lf 128108608413863) (lf 3391835)) (node (lf 129204361732267) (lf 127007486189767) (lf 1135039063399415980) (lf 131951596797976))) (node (node (node (lf 29138736029715) (lf 2031736) (lf 29138736029715) (lf 29138736029715)) (lf 1387141674337476644) (lf 1080978823360118984) (lf 140203706269886)) (node (lf 837756402579759250) (lf 12550758555) (lf 16980353243) (lf 3457321)) (node (lf 95119098552483) (lf 7084410014100092207262) (lf 66527500509225) (lf 3457387)) (node (lf 7315365933) (lf 7969930299079227113608) (lf 69826438324271) (lf 109963242962996))) (node (node (node (lf 117108525703317) (lf 139654620758136) (lf 117108525703317) (lf 117108525703317)) (lf 1515577) (lf 121510330671253) (lf 1144052860462170304)) (node (lf 14832345237) (lf 68723839311901) (lf 12913288357382577569822) (lf 3359035)) (node (lf 127004935774371) (lf 4765294659) (lf 1925227) (lf 3375481)) (node (lf 3154468903) (lf 1053955576194228418) (lf 140203773452463) (lf 128655075131446))))) (node (node (node (node (node (lf 548899) (lf 105565599039546) (lf 548899) (lf 548899)) (lf 7449600047) (lf 6241787981) (lf 9372026984762097385646)) (node (lf 1237015) (lf 35737953558553) (lf 120960574849172) (lf 3227907)) (node (lf 2214846487) (lf 106115557187741) (lf 17114587295) (lf 3211583)) (node (lf 127005875364007) (lf 13624729795) (lf 13355938164705535475754) (lf 3506553))) (node (node (node (lf 147339658756124) (lf 128655746220096) (lf 147339658756124) (lf 147339658756124)) (lf 35737416605737) (lf 7449747535) (lf 24831082578)) (node (lf 18143619751945) (lf 106115288719541) (lf 16711885001) (lf 3293453)) (node (lf 14966841503) (lf 35738356244527) (lf 13060772241828601151522) (lf 3195211)) (node (lf 128105521160357) (lf 1630279) (lf 68726792478765) (lf 3539327))) (node (node (node (lf 1812127763) (lf 136353669906516) (lf 1812127763) (lf 1812127763)) (lf 1499317) (lf 8781650092566125297862) (lf 16980484317)) (node (lf 32437673615379) (lf 9150449853405433495704) (lf 122060489179290) (lf 3195163)) (node (lf 2886000675) (lf 96114251522628260181950494) (lf 1071984270166769830) (lf 3162463)) (node (lf 129205167022243) (lf 1646665) (lf 62129856929895) (lf 100066832859176))) (node (node (node (lf 46731190542357) (lf 136354877866086) (lf 46731190542357) (lf 46731190542357)) (lf 12148056213) (lf 745555) (lf 2089209)) (node (lf 2214830101) (lf 35738222026781) (lf 14832804045) (lf 3309867)) (node (lf 98967590576290) (lf 9371806279240076607646) (lf 136904835915945) (lf 3162479)) (node (lf 11879686309) (lf 1663051) (lf 132507192090831) (lf 131953475846196)))) (node (node (node (node (lf 1597603) (lf 1523770) (lf 1597603) (lf 1597603)) (lf 16040468655) (lf 7315628109) (lf 62129856913457)) (node (lf 3691175955) (lf 66524279136281) (lf 5570617367) (lf 3350935)) (node (lf 4228112411) (lf 139100906021021) (lf 1827033) (lf 3375425)) (node (lf 1384489) (lf 46734412128323) (lf 131407546245291) (lf 3375485))) (node (node (node (lf 13691617436) (lf 139650862661696) (lf 13691617436) (lf 13691617436)) (lf 11215908654132681343016) (lf 6375989319) (lf 25233924152)) (node (lf 10330428900450345582600) (lf 106115288719513) (lf 1794139) (lf 3244303)) (node (lf 1297071879269629980) (lf 35738356211743) (lf 13208364209916567371846) (lf 3375445)) (node (lf 8560118009301034123400) (lf 56630151028807) (lf 13429788191944845393964) (lf 102264782405656))) (node (node (node (lf 10134659219) (lf 131956025983066) (lf 10134659219) (lf 10134659219)) (lf 1532087) (lf 1513271052884099148) (lf 69826438225983)) (node (lf 10404369013426501156891) (lf 1414164371881811994) (lf 68725718605853) (lf 3277089)) (node (lf 1351843) (lf 106115691372703) (lf 62129454243913) (lf 3195235)) (node (lf 3020251173) (lf 12101532530700077006856) (lf 69826572574823) (lf 131952670539816))) (node (node (node (lf 10182981046451145187346) (lf 136355146301546) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 34638307581975) (lf 6107586579) (lf 2072825)) (node (lf 6241624093) (lf 68723570860085) (lf 139103053717661) (lf 3424565)) (node (lf 56628540153895) (lf 11806208975238779568160) (lf 132506789159081) (lf 3441009)) (node (lf 15906349229) (lf 120410282221763) (lf 132507192058031) (lf 102266795671606)))) (node (node (node (node (lf 145138219417609) (lf 136351925076026) (lf 145138219417609) (lf 145138219417609)) (lf 12819226791) (lf 14027432133) (lf 13577312604388730732592)) (node (lf 100615582834835) (lf 31339638497305) (lf 188021991850006) (lf 3547567)) (node (lf 6375858207) (lf 139100905971885) (lf 1777825) (lf 3547567)) (node (lf 57727649128485) (lf 112713432342723) (lf 1071986469458493610) (lf 3473789))) (node (node (node (lf 148439304618014) (lf 136352864600136) (lf 148439304618014) (lf 148439304618014)) (lf 106114751783081) (lf 14966989007) (lf 16712016057)) (node (lf 7969714099905612644488) (lf 106115288703145) (lf 12765570287955625000986) (lf 3522835)) (node (lf 12953329823) (lf 34638576148527) (lf 13208364209366475784230) (lf 3359063)) (node (lf 10994520702001000833058) (lf 12027736546106405347394) (lf 139104127639757) (lf 1245208))) (node (node (node (lf 1237139) (lf 1884262) (lf 1237139) (lf 1237139)) (lf 1532051) (lf 14027432137) (lf 1720444884026638398)) (node (lf 120407194820755) (lf 12819325099) (lf 12839492372788972978204) (lf 3227943)) (node (lf 29139809902627) (lf 140200551866527) (lf 66528037642313) (lf 3457383)) (node (lf 4094042157) (lf 128107668906181) (lf 69826438324327) (lf 100067638165556))) (node (node (node (lf 117108525670547) (lf 138554572243056) (lf 117108525670547) (lf 117108525670547)) (lf 1396149973036613654) (lf 1531274456545771540) (lf 16712081601)) (node (lf 14832345243) (lf 35738221977629) (lf 69825364451359) (lf 3408183)) (node (lf 10847144907794660253730) (lf 12953559217) (lf 1080992019110232232) (lf 3391859)) (node (lf 3288719399) (lf 129206509461699) (lf 140203773485263) (lf 119858981978166)))) (node (node (node (node (lf 13423018121) (lf 116561118134336) (lf 13423018121) (lf 13423018121)) (lf 1450033) (lf 8707854109071898132676) (lf 16175177905)) (node (lf 1253401) (lf 66524816023593) (lf 14564368537) (lf 3178765)) (node (lf 12819095707) (lf 9298023808194401697948) (lf 6913024067) (lf 3227975)) (node (lf 89464347826477860678565896) (lf 112163609419970) (lf 68727060930667) (lf 3408255))) (node (node (node (lf 13825851550) (lf 1736788) (lf 13825851550) (lf 13825851550)) (lf 132504104607917) (lf 16040714443) (lf 208915598770268)) (node (lf 7969822190145161560200) (lf 136901614280857) (lf 122060556427466) (lf 3277077)) (node (lf 864779649745649816) (lf 69823216705567) (lf 131407143297191) (lf 3490139)) (node (lf 129204227498147) (lf 127007486173379) (lf 1080994218401956012) (lf 136349643374616))) (node (node (node (lf 46730922074131) (lf 2064508) (lf 46730922074131) (lf 46730922074131)) (lf 1387141674337476628) (lf 696403) (lf 17114833145)) (node (lf 981886983952621714) (lf 855787295844155546) (lf 14832853149) (lf 3162411)) (node (lf 99517145063587) (lf 9371810785588751548590) (lf 136905372803303) (lf 3178861)) (node (lf 11879686315) (lf 8560226109437932765320) (lf 69826438291535) (lf 119858847760436))) (node (node (node (lf 117110136316053) (lf 139654889193596) (lf 117110136316053) (lf 117110136316053)) (lf 35737953558581) (lf 120960776315076) (lf 3162371)) (node (lf 14832607389) (lf 68723570810925) (lf 14967070927) (lf 3391803)) (node (lf 100617059377319) (lf 5033746499) (lf 59930565173323) (lf 3408249)) (node (lf 4228243499) (lf 1679437) (lf 9372026984762366017742) (lf 131953610063926))))) (node (node (node (node (node (lf 141841429446674) (lf 109963645616186) (lf 141841429446674) (lf 141841429446674)) (lf 11879702699) (lf 7315529805) (lf 9372022478413690945710)) (node (lf 30238247673875) (lf 66524816023607) (lf 990910679573102740) (lf 3260675)) (node (lf 4228128799) (lf 139101174472891) (lf 140202699612367) (lf 3277119)) (node (lf 819750800968704162) (lf 111063963566275) (lf 13355938164705535279146) (lf 3539321))) (node (node (node (lf 1417373) (lf 131954281152576) (lf 1417373) (lf 1417373)) (lf 62125695672361) (lf 5302214727) (lf 2039929)) (node (lf 10330428900450345598996) (lf 101717107974313) (lf 14564270233) (lf 3326221)) (node (lf 8191210140627843104918) (lf 35738356244511) (lf 1892455) (lf 3178833)) (node (lf 6789194545579406164104) (lf 4899528771) (lf 68727060930637) (lf 92369177608216))) (node (node (node (lf 5570224147) (lf 138552693194836) (lf 5570224147) (lf 5570224147)) (lf 1532085) (lf 1712209) (lf 16980484285)) (node (lf 50031738707987) (lf 1531963) (lf 1810525) (lf 3277083)) (node (lf 6644097059) (lf 106115691405487) (lf 130857387475110) (lf 3318163)) (node (lf 837765199746654370) (lf 12101532530700077023300) (lf 69826572574827) (lf 102265856147496))) (node (node (node (lf 46732801155093) (lf 138553901154406) (lf 46732801155093) (lf 46732801155093)) (lf 846777897163456660) (lf 680003) (lf 17114800321)) (node (lf 6241394717) (lf 68723839311931) (lf 16980353237) (lf 3178801)) (node (lf 1368103) (lf 1581121) (lf 128108608430249) (lf 3285391)) (node (lf 12685025453) (lf 12175256455500821782594) (lf 132507192090799) (lf 136351522422836)))) (node (node (node (node (lf 13020446866) (lf 126456320278586) (lf 13020446866) (lf 13020446866)) (lf 11745452199) (lf 13758980293) (lf 13577312605488510992464)) (node (lf 3691241495) (lf 35737953542185) (lf 6375923735) (lf 3416479)) (node (lf 6375596059) (lf 106115557138605) (lf 1826977) (lf 3408193)) (node (lf 26940786663461) (lf 46734412161093) (lf 130307900137643) (lf 3391869))) (node (node (node (lf 385055) (lf 1638472) (lf 385055) (lf 385055)) (lf 11216124835161333661736) (lf 7449731143) (lf 206716307046456)) (node (lf 88520954929301) (lf 101717107875993) (lf 52233044189211) (lf 3260687)) (node (lf 106113677910173) (lf 69823350956087) (lf 13208364209916567371814) (lf 3391829)) (node (lf 8560118009301034107016) (lf 6912811079) (lf 139104396091627) (lf 105563317338136))) (node (node (node (lf 10403094675) (lf 136354072559706) (lf 10403094675) (lf 10403094675)) (lf 1499299) (lf 114912858317001) (lf 210015244632158)) (node (lf 120407194837147) (lf 1414163272302936090) (lf 68725718556749) (lf 3227941)) (node (lf 11476983971) (lf 105015911309487) (lf 62129454243881) (lf 3359079)) (node (lf 4094009387) (lf 128106595147973) (lf 62129856897103) (lf 136350717116456))) (node (node (node (lf 86321931657363) (lf 138554169589866) (lf 86321931657363) (lf 86321931657363)) (lf 1396149973103861798) (lf 1744981) (lf 2072817)) (node (lf 10805813403) (lf 68723570860077) (lf 1826911) (lf 3506485)) (node (lf 56628540137507) (lf 11806208975238511067168) (lf 136904835670185) (lf 3457393)) (node (lf 8707709976289488486564) (lf 129206375243971) (lf 140203773485287) (lf 105565330604086)))) (node (node (node (node (lf 145140366901257) (lf 138550948364346) (lf 145140366901257) (lf 145140366901257)) (lf 16040452263) (lf 14832738501) (lf 16175194349)) (node (lf 100615985504407) (lf 66524279119913) (lf 188022797156374) (lf 3383707)) (node (lf 10805829787) (lf 139100905971869) (lf 1712289) (lf 3178821)) (node (lf 89464347826477860678582308) (lf 117111478853827) (lf 129758144315562) (lf 3539325))) (node (node (node (lf 1433759) (lf 138551887888456) (lf 1433759) (lf 1433759)) (lf 132503030849705) (lf 16040730831) (lf 136904768684216)) (node (lf 7969822190145161576596) (lf 106115288703129) (lf 12765561280206010400794) (lf 3178773)) (node (lf 106113677893785) (lf 34638576148511) (lf 131407277777095) (lf 3424599)) (node (lf 10994736874783114616866) (lf 113812943986883) (lf 139104127639725) (lf 126454038577176))) (node (node (node (lf 1269907) (lf 1917034) (lf 1269907) (lf 1269907)) (lf 1482805) (lf 16174948557) (lf 1720444884026638398)) (node (lf 120409073901723) (lf 12819325083) (lf 14832853205) (lf 3309863)) (node (lf 29140078370853) (lf 140200551833775) (lf 66528037642281) (lf 3391851)) (node (lf 7315267629) (lf 128106595131529) (lf 61030076833839) (lf 102266661453876))) (node (node (node (lf 117110136283283) (lf 139654083887216) (lf 117110136283283) (lf 117110136283283)) (lf 105015642742935) (lf 1531270608053633044) (lf 2040001)) (node (lf 10805813397) (lf 68723839311925) (lf 8523604047) (lf 3424567)) (node (lf 10847144912193109418018) (lf 12953460897) (lf 1117020816129196200) (lf 3424627)) (node (lf 4228259887) (lf 129207314800843) (lf 140203773485231) (lf 1490998)))) (node (node (node (node (lf 13423149193) (lf 119859653066816) (lf 13423149193) (lf 13423149193)) (lf 35737416622121) (lf 1695823) (lf 16175145137)) (node (lf 18143619768341) (lf 66524816023577) (lf 136903762026697) (lf 3195149)) (node (lf 14966579355) (lf 9298023808194401632412) (lf 6913024035) (lf 3342663)) (node (lf 97318121824421) (lf 116561655931074) (lf 62129722712141) (lf 3441023))) (node (node (node (lf 1543675923) (lf 126458065109076) (lf 1543675923) (lf 1543675923)) (lf 132504104607913) (lf 14966972615) (lf 208915598770236)) (node (lf 1269787) (lf 106115288604825) (lf 122060556427418) (lf 3277079)) (node (lf 2617548835) (lf 69823216672815) (lf 130857454854342) (lf 3195229)) (node (lf 129205167038635) (lf 113263121064130) (lf 1135037413930401964) (lf 138548666662936))) (node (node (node (lf 46731190509587) (lf 2080894) (lf 46731190509587) (lf 46731190509587)) (lf 1387139475112755220) (lf 6107603027) (lf 2089213)) (node (lf 1946378261) (lf 1548349) (lf 121510733455565) (lf 3195179)) (node (lf 99517413531813) (lf 9371810785588751548574) (lf 132506789404873) (lf 3195245)) (node (lf 11611234469) (lf 8560262138234951729288) (lf 69826438291503) (lf 1474612))) (node (node (lf 117110136348821) (lf 31339772813337) (lf 990910679573102740) (lf 3187075)) (node (lf 8117414157133615939732) (lf 68723570810909) (lf 17114587355) (lf 3440955)) (node (lf 127005338443943) (lf 6644359235) (lf 59930565173291) (lf 3424633)) (node (lf 7449468971) (lf 6241755211) (lf 9372026984762366017710) (lf 136351656640566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x216243fc0f10059 0x220642d88550a96 0x220e14082870fb1 0x220c3f782930fa9) (w 0x20fc2a58842910b 0x222614e87c4910f 0x18a2445c2930fdd 0x6042a1488d8a96)) (q (w 0x22462a5862a911f 0x2ea449c17b0a85 0xa1c4134895855e 0x225e314862d0a96) (w 0x1dea44cc3830b21 0x1e4a44dc7730f36 0x227e31e889d8d22 0x1aaa450c6ab0069))) (q (q (w 0x1c01a86810f16 0x22960b781711147 0x18fa453c3f3070d 0xce432848a985ee) (w 0x22b628384bc9157 0x16d401648af87ee 0x1dec31448b18b6e 0x1e6c37948b38d2e)) (q (w 0x9bc45bc77b116b 0x22ee3c4867c9173 0x9433e87890d39 0x22fe03488bd800e) (w 0x1a460c3f90b2d 0x19fc030867d8cfa 0x94341869e9187 0x1b2a462c6ab0d07)))) (q (q (q (w 0x94095869f0f16 0x17dc2fa803c8d3f 0x23261f8802c918f 0x94c465c255001d) (w 0x233e185802c919b 0xc3445848d1861a 0x1a3c375825c91a7 0x235e283803c91ab)) (q (w 0x12fa46cc08b04e1 0x1dc43aa48db81b2 0x23c04688a48eab 0x237e3c8877c91bb) (w 0x23861aa83530079 0xb2471c2d3097d 0xf2472c41303c6 0x7142cc48e78bd6))) (q (q (w 0xdb404f827091d3 0x1ba438686f704ba 0x1e643cf86970d22 0x23ae187802c813f) (w 0x1d3a476c0770901 0xbb412d48ef8f36 0x1b1c3b386e291e3 0x237e46f86ea8dc7)) (q (w 0x1e7a38ec7790e39 0x23d639b88f38f02 0xecc24884310a59 0x1bee34b86fa91ef) (w 0x1de436a48f98596 0x1c843b887828dab 0x1dfc3c0876c91f7 0x14b4477877a91fb))))) (q (q (q (q (w 0x24063cd879891ff 0x241632889038ef6 0x1cba483c2bb0c6d 0x1d2c37749098f22) (w 0x242e481862c8ddf 0x1a3c486c77d0c59 0x1bc2397c72f0d1f 0x135c25f46f18d2a)) (q (w 0x1a3e34786ea921f 0x1df4488c7910f1d 0x193a48ac6411227 0x1e6637486970f32) (w 0x1902349c6930db5 0x117423b46db85ce 0x24662e8864e922f 0x246e248842f0c9d))) (q (q (w 0x1aac362c78b0d89 0x1942355c0350196 0x241a48ec6530862 0x1e24361491f8ade) (w 0x1a46348877e8d87 0x1bce379879b0e19 0x14d2490c39b08f9 0x23cc32845358baa)) (q (w 0x22442e6890491e7 0x1b063a586c09247 0x193a375c7910dd5 0x1bac3874425884a) (w 0x249e10a803c924b 0x1cc2494c1810a81 0x2274376492b913a 0x1b663c086d8913b)))) (q (q (q (w 0xb32496c5dd0c9d 0x1a34359492f85da 0x8d41bc468d806a 0x1d163c487448d67) (w 0x14b2212c4230849 0x146c2a58931875e 0x1abc3b387069267 0x1cd2383c0350686)) (q (w 0x1e0439b49358f36 0x24de47a84908e6f 0x1e3249cc32f0ca5 0x24f631e893b9202) (w 0x24fe34b87350921 0x18c44a0c9090ef9 0x251648286289287 0x18a2390c7710e41))) (q (q (w 0x25263cf89478d22 0x18b24a5c77d0c51 0x8e40d7494d850e 0x2546149862c929f) (w 0x14fa473c5ed11cd 0x4ec05d49538776 0x4c0564955857e 0x20bc2ac87ca815b)) (q (w 0x105c1d0495790b2 0x256e0c081ac92b3 0xc6e18e80270635 0xc761c1840f0741) (w 0x1952391c7890e45 0x1d1c3b446558652 0x1da601a85e10d62 0x12424aec2f70c81)))))) (q (q (q (q (q (w 0x19fc33e495f875e 0x19fe03384748cfb 0x227c3bf496188ba 0x227e14c862c8eff) (w 0x14fa4b1c69d0049 0xb8412d49658ace 0xb841b649678526 0x1d3e459874e92d3)) (q (w 0x972459c067122d 0x231401a406380c6 0x1a063c58680918b 0x23ce13788f30ded) (w 0x22c48bc32304e1 0x25b6150863092d7 0x14b24b7c5d50a5d 0x1a5438949718baa))) (q (q (w 0x1e94389c36d0d2b 0x25d61fd84c492e7 0x226e312889b0c5d 0x941f387230d39) (w 0x25de22e84748d3b 0x11ca4bcc5c70c9d 0x8ac308497b88ba 0x1a5c39a849292fb)) (q (w 0x124a34bc72d0116 0x156c31747358116 0x260649a877a92ff 0x11d24c1c29f0c59) (w 0x1e043a9472f8e5e 0x1bda4c2c79f0ea7 0x5b429746f78f02 0x2626033825e930f)))) (q (q (q (w 0xb16161807d0589 0x17144c5c51b0a59 0x1dfe3bf862a931b 0x263e31e893b0c9d) (w 0x2f24c8c93b0c81 0x22ec364499380fa 0xbb432048bb800e 0x265e2328734932b)) (q (w 0xfe446082db0989 0x2c06c89749183 0x26662ce863c92eb 0x15544cc89130c51) (w 0x23fe47f86289337 0xd24cec3af0929 0x237413746ad8d5a 0x9b4299499f84e2))) (q (q (w 0x268e49b864e9343 0x18ba4d2c5cd075e 0xca432849a78efa 0x1ccc377825c9353) (w 0x1cce4a084728ddf 0x1dc43b749ab8c52 0x194c481862a8edf 0x26be481864e935b)) (q (w 0x15c06d49b18c52 0x1e4c37b82709367 0x26de24783ca936b 0x1852398c7810e61) (w 0x13404d49b98456 0x1afa4ddc0bb017a 0xd404886af0ece 0x1d963c48764937b))))) (q (q (q (q (w 0x1aa24dfc38307f5 0x79c18c46a98f12 0x1dd63ba86249383 0xa0c4e1c32304dd) (w 0x20441738824938b 0x13b4275802c938f 0x272627c865289db 0x260424b49cb8682)) (q (w 0x27362a883af0c52 0xd761af803706b9 0xd7e01480270b79 0x19444e7c3290fdd) (w 0xce416649d19156 0xd435486e693a7 0x16e401585ba8dcf 0x16ee2cd85928b73))) (q (q (w 0x184431f89110ed5 0x275e2d8859093ab 0x20ea4ecc6230929 0x740d7483b88ca) (w 0x27664ec852c93b7 0x193a4eec4430079 0x115428c49df8baa 0x5bc28f852e93c3)) (q (w 0x2796287837893c7 0x1e3e3c8878f0c7d 0x1c624f3c8f50e69 0x1a0400347198ef2) (w 0x27a62ce863e8d03 0x27ae27884650921 0x1a9601287470d49 0x9724f6c385077d)))) (q (q (q (w 0x80c13749ef81d6 0xbfc32049f1840a 0xf341bd839293e7 0xebc4c5437b8796) (w 0x262e1d789d88727 0x1902354c6a90069 0x16cc01649d981d6 0x179401e49f58b62)) (q (w 0x1e3c3be49f78bce 0x1d5e3c887568f1f 0x25e2376c7810dd9 0x2f24fcc77b1202) (w 0x1a4431649fb8032 0x1e3e3c7862c93fb 0x23623adc7710eb5 0xfdc222477184fe))) (q (q (w 0x280600c83e093ff 0x280e1fb85f10b21 0x2ea502c3f70b21 0x103c4df4a078032) (w 0x14d628d8534937f 0x27a499c5c51265 0x1a14003409f84fe 0x1a1e34380068d0b)) (q (w 0x1a344c689000d 0x1a8c01240078d16 0x1a8635080248d17 0xd2012c6a70049) (w 0x1ac401a46a38d5e 0x12e35a804a806b 0x1892292c74d0a49 0x1ddc31246a78ee6))))))) (q (q (q (q (q (q (w 0x1abe3a5873c8c4b 0x12a358c7150e01 0x1e6c39c404b8e2a 0x1a9e3cd86a68d6b) (w 0x1cea37ec7910df9 0x1e443ba47018f22 0x18963c086248e2b 0x1c0a36ec7890db9)) (q (w 0x1e2c35c47038f12 0x1b7e3c586de8d73 0x1cfa392c78b0e49 0x1e2c3af47398f16) (w 0x14963c585248e77 0x1aea34dc7790d35 0x1de436746bb8ef2 0x1a163bc86848d9f))) (q (q (w 0x1a2a343c7670d0d 0x1d9c351468b8ece 0x1a263a386888d47 0x1a01ac7470069) (w 0x1c2c01240078e16 0x9bc379836a804b 0x1bce191828302da 0x1662128c251001d)) (q (w 0xe1a0f1c59103c6 0xa0c1b5470b87f2 0x158c31b473d8646 0xe7423e473f893e) (w 0x1d1e1fc83f10976 0x17023a5c5570c55 0x36a3a6c59103c6 0x26543ef475f8052)))) (q (q (q (w 0xe0c1cc874c8ecf 0x120c07d847c8ee7 0x1ecc04587f48eeb 0x1de62ce88568eef) (w 0xa6e14d82830f55 0xa6c3e282850f4d 0x1e062ab885a8537 0x1e2630c861b0b21)) (q (w 0x21623c5c3390ca5 0x24e43f647798ef2 0x47c06d4791900a 0x1ece2e285828f37) (w 0x1e2c3fe89790ff5 0x194c3c589ce9413 0xca419c87ee939f 0x1e464e787909417))) (q (q (w 0x14fa4b7c51b12dd 0x78c0e349cf8abe 0xec21d8a0d8b32 0x7144fa8592941f) (w 0x60e0c185469423 0x284e146828b0f4d 0x284c3e282a10f55 0xc8c173836a9427)) (q (w 0x10d421f83e0942b 0x1f0c14087c4886b 0xa2c14b87d48f8b 0xca441047c58f8a) (w 0x1f2414b87d8942f 0xa7414987c29433 0x1b144504a199432 0x287638a879c9437))))) (q (q (q (q (w 0x26f250fc24f0311 0xc4c45849bd8676 0x32650d80c88627 0x1e1c880070e35) (w 0x22f2379c22b0de5 0xa5c3164a1b818e 0xcf419d88c49443 0x88611086129447)) (q (w 0xdaa512c33904e1 0x1e92513c22b051e 0x24fc3bd4a298d2a 0x1c8e3918962927f) (w 0x5da515c16d12dd 0x5de0ce819b027e 0xba4516c15704b5 0x28be115836a85d3))) (q (q (w 0x28c63e78a2710e5 0x6564b3819506d5 0x1c52519c9af0c55 0x28de2908a3588d6) (w 0x1d8a51cc55b105d 0xa744d64a3b804a 0x11b434249ad8652 0x1184231867c88db)) (q (w 0x28fe14b82e8947b 0x290616686b10f49 0x1aaa521c43b137d 0xa5c42d46ab83fe) (w 0xf3600983cc948b 0x972523c6cf02b1 0x292e1758a4980d2 0x164a526c45d0925)))) (q (q (q (w 0x171c42b4a4f837a 0x1b8c0db4a5190b2 0x173441146e38196 0x11841c6847294a7) (w 0x295634d8016871b 0x200a52bc24f04a1 0xf252cc82d0646 0xcf44de4a5b8696)) (q (w 0x29760a781c6937b 0x118623084630d01 0x297e4bb840908ed 0xe364b1838d0d01) (w 0x29863f185c70fc9 0x298e3f285cd0fc1 0xe36354838d1141 0x24b2532c1b7059d))) (q (q (w 0x124249bc4f7126e 0x13dc48d442f885e 0x118c03084749237 0x97403080ca88c7) (w 0x16040db4a679496 0x1bec53382cc8b03 0x29a63c9878d0dda 0xba40e888f90dd1)) (q (w 0x133c268896311f3 0x1b1c53489950c7e 0x29a617686a30d52 0x133c53386c312c5) (w 0x292c1748995059a 0x1e7437689110dfa 0xbb4534891d0f3e 0x10436380ca94cf)))))) (q (q (q (q (q (w 0x29ae174825d0d16 0x29b623480450925 0x96c17481551179 0x1a943b085aa94df) (w 0x29ce2bf81b694e3 0x125c24880470121 0x24652386a0808f 0x125e269868b0e81)) (q (w 0xb3412e86ed0dfd 0x23e424b80e301d6 0xbb44ca863f081a 0x29d60868a6a91f3) (w 0x42e08580450195 0x194a53bc93b0ca5 0x1bf448082cd095e 0x18aa53cc77d0ef6))) (q (q (w 0x22e62a9816d1172 0x29ee19e833b1141 0xb2a110c5d30441 0x29f6177863f03a2) (w 0x164a53fc385001d 0xbac0314a818362 0x2a0e0aa825e80c7 0x6da542c1b705a1)) (q (w 0x10343414a878dbe 0x193453d860f1513 0xbae17589ee9517 0x11cc28f838f0769) (w 0x1c7422e84950e2a 0xe343568683000a 0xcf44848a7b137a 0x1a0a002c33b0672)))) (q (q (q (w 0xe3653d8a8b080a 0xb2c030810f0d55 0x1922355c25d059a 0xb7c1fd871d9162) (w 0xe0c207825d0072 0x164078804f01b6 0x11f424084bf097a 0x1bf438743fb89c2)) (q (w 0x3c40278080937b 0x2a2e29f885493df 0x1c54546c37f0921 0x2a3e044868108ce) (w 0x3a0c2c1850a8d 0x12fc1fc8057049e 0x47c2614a91897a 0x2a561cb800e9527))) (q (q (w 0x2a5e2f885f30079 0x2a66224859f0c1d 0x65254dc33911b1 0x1b740db419585c2) (w 0x2a7e14b87ca953b 0xe72549ca930979 0x194a550c381079e 0xb845134aa38652)) (q (w 0x18c1748682944f 0xdfc1da4aa5852a 0x2a9e22e849086ff 0x6da554c5cd10a9) (w 0x1242555c2cf02aa 0x29d45554aad88ce 0x227412e4a7591e2 0x22842e38a86913b))))) (q (q (q (q (w 0x55408781ff150f 0x29d2555c91d0ca2 0x29d635286e505da 0x29ca557c6ed04b9) (w 0x13842404a738292 0x2ace0fb819a9563 0x1212556c3a71559 0x103c1ce4ab593de)) (q (w 0x11f455cc383156f 0x147c0b4852e9577 0x296e1a68a5a82d3 0x18fa55ec1d90c7d) (w 0x2b061778abf8b52 0x89e2d482270c29 0x1242561c2f10c81 0x2172562c52d0c46))) (q (q (w 0xca44108ac78ce2 0x21d414b874a9593 0x6544134acb90f2 0xb84518419590e6) (w 0x155c0ca4a319052 0xa5c3158195852e 0x1a5456586711462 0x1e7c3d286ed0d22)) (q (w 0x12564cac90ca6 0x2424525838d08c6 0xde2002c4f70dd6 0xe3630982df043a) (w 0x66406581471509 0x1a0c52f825900c2 0x117452586ab0d4e 0x1b7c3628a3f052e)))) (q (q (q (w 0x12641fd42599142 0x28ba362c81d0d57 0x297e41086df85c2 0x2a1614a87870d2a) (w 0x96c1668aab0595 0x1bb437e890105d2 0x2aae388870f0e1a 0x20a4566ca3105c2)) (q (w 0x285c3c08a850c56 0x207a542c859052a 0xb1c27880050d8a 0x1df4375832909de) (w 0x1dec49a87830ede 0x1df43758a3f0c56 0x20a414b85570c56 0x295412c46c58652))) (q (q (w 0x65436f881d0d5a 0x1bf434986951462 0x1e0c3bd87871212 0x1d2c42d41958efa) (w 0x212c355819504b3 0xf1416385c70ba6 0x216454286c509de 0x65627884f709f2)) (q (w 0x1a54355c74b1461 0x19443cf87a50d22 0x216454286c5032a 0xa5c1478828832b) (w 0x1e1c38786aa947f 0x28fc0ca86f10dd6 0x19ec42c8a850d8a 0x6620cacac9158e)))))))) (q (q (q (q (q (q (q (w 0x12340aa8715028e 0x112405583cb151e 0x4c0318aa5025a 0x6663758557052e) (w 0x11c1d285790a7d 0xcf4246c6a30d7e 0x1b340cc88670676 0x17342e886a31142)) (q (w 0x193c19e833b0b86 0x21e41b386530f16 0x1a4c3be883710ea 0x240449a87830e42) (w 0x2b2c3c286c10ef6 0x183c20583cc8d57 0x1b163268a230892 0x4b422489b70155))) (q (q (w 0x1a8c45086cd154a 0x13dc36286510ba6 0x18c00982e909f2 0x109421683ca8157) (w 0xa5c2ab80aa936f 0x111c1c6825c94ab 0x135c05e851900b2 0x200442382ad093a)) (q (w 0xc8419c864d000a 0x1efc09d84ef0dd6 0x116a156c4f110a2 0x12f428c83f707e2) (w 0xb421c6c49d09ae 0x18429280cb0292 0xe3c1e38477074e 0x292c38a86830892)))) (q (q (q (w 0x1b1c1c6884708ba 0x174c43786a31142 0xab432889230b8e 0x13e427b84f110a2) (w 0x242443a8557106e 0xa5c37582e90dfa 0x29543df813b09de 0x24d448086c10d56)) (q (w 0x1e14375876f0e42 0x20dc3be87830ef6 0x19c443c88751596 0x26b20a4c01f06ce) (w 0x21cc41388330ab6 0x1a8c3668198855b 0xcf419d85d114f6 0x240436086530c9e))) (q (q (w 0x206c3498721126a 0x1df43c1877b0f0a 0x6662ab874b135a 0xca436f8a290ca5) (w 0x17442468822871b 0xcf419d85c30b9a 0x2404329878b0c9e 0x1d2c0cc877b126a)) (q (w 0x28fc156838d1052 0x6dc51b80ca8333 0x228434086e50d8e 0x37c0ff80350d46) (w 0x19440aa810f0082 0x97416682cb123a 0x1bf448082e912ce 0x18ac3be877b0dd6))))) (q (q (q (q (w 0x20cc19482e10ab6 0x37e51f8873104e 0x206c00989b70d89 0x206a0ffc5570652) (w 0x18c0ff86df0156 0x2404360869505d2 0x1e1c375876f0e42 0x1df43c1877b0f0a)) (q (w 0x2a1a055c5570e96 0x55410181ff821e 0xb34165891d0ca2 0x24040ce819b05d2) (w 0x1c3436c86ed0dfa 0x4c51887110e1e 0xca4170822b0ab2 0x28fc0558829106a))) (q (q (w 0x12741fd40ab81be 0x13c4002881f103a 0x1ebc37584ef058e 0x1a541748a5f0652) (w 0x1e1c375876f126a 0x1d2c3be87830ef6 0xca456640058aae 0x37c05580051052)) (q (w 0x52433d8a3f0332 0x230c4b14005832a 0x112c012872a8157 0x5262e3865081bf) (w 0x19420cac38f078d 0x67619d81998ba6 0x1f2a156caab0dbd 0xf1e33b8005800a)))) (q (q (q (w 0x20841c6c28f0719 0x10e41df43fb90b2 0xf1c1fd448d870a 0xfee26b8480878f) (w 0xca4170828f0559 0x19dc33688751056 0x163e58005078e 0x31e06380c300d9)) (q (w 0xab6378878704b1 0x12ca1e3c6b10f2d 0x288a292c78d0d6a 0x288a2acc4cb099a) (w 0x265431f82eb0b4e 0xbb43a5877d1222 0x962355c5d105d2 0x194c3cf8691148a))) (q (q (w 0x2404355864e84b3 0xab442d874b0ef6 0x1442c8259148a 0x1b742578a6484b3) (w 0xbac176896314ea 0x29e40878a6a855b 0x16740aa82ad059a 0x96c0ce82eb0b4e)) (q (w 0x24044ca863f1582 0x1dec48886eb0dfa 0xbb414b874b0efa 0x29a2156c85910b6) (w 0xb340ce891d021e 0x43e17686fb1202 0x299c5358a410339 0x1e940ce46ab85da)))))) (q (q (q (q (q (w 0xb3434186b11142 0x2b0425784cb099a 0x13d427982ed132a 0x1415682588d63) (w 0xab601a86e484b3 0xe34362c6771041 0x19dc50b438d90b2 0x247449d88f88db3)) (q (w 0x1ac447c46df89e6 0x19440aa81fe8d63 0xba416582cd033a 0x1bb437d890111e2) (w 0x1ac40aac7930f1a 0x299a0ffc2ed0dbe 0xba6018803309e6 0x133c26484f90d55))) (q (q (w 0x1aae0ff899509a2 0x43e4ca84c9021d 0x7fc08786e90d55 0x7fc17682e902aa) (w 0x5560718496821f 0x1b64087828f0d89 0x1412c838d10b2 0x43e0a18158800b)) (q (w 0x7fe2e883ab1345 0x7360a081cd036d 0x1f2a12cc8df04b9 0x13c442542e9800a) (w 0x1aae279864e871b 0xba2358c62b10b5 0x1b6619488210cf2 0x208236fc5e30a81)))) (q (q (q (w 0x16c12e46f18cf2 0x60415881aa8df7 0x119c1d384948e97 0x9c41008272874f) (w 0x214608a88a088cf 0x237e34188c3885a 0x27bc25f87470985 0x37a3a3c3fb09ae)) (q (w 0x18f417d82f9080a 0x5140da48f98c7e 0x45c28c496783f6 0x183c47e862a9347) (w 0x26d604589b4936f 0x1bd2511c2e70de5 0xe041e148d591aa 0x28fe22c83e09463))) (q (q (w 0xb2520c0590901 0x228a522c315062e 0x16fa525c3b10766 0x1a1252ac029004e) (w 0x5b428e8273011a 0x299621d84c294bf 0x2632533c56f0c6d 0x8ac39e4a69875e)) (q (w 0x29d6319851894d7 0x9ba4eac5cd13a9 0x244c4ae4a79865e 0x70c2c94a7b8c5a) (w 0xcfc4f88650950b 0xbdc030825c93e3 0x2a3e176878e950f 0x195a0ffc4f703fd))))) (q (q (q (q (w 0x3a44bb4aa58b86 0x3944bb4aab81da 0x25de555836d01ce 0x2b1e201840512f5) (w 0x1aa2564c6a70ef5 0x133c31e41fb83f6 0x2b364c084949597 0xbf455f4acf8c5a)) (q (w 0x9c40898652957f 0x10e42a343418682 0x2b4e212844a95a3 0x151a2ecc5d90d51) (w 0x13c434b4ad5830e 0x258234bc45f12c2 0x18da377c0670dde 0xc8c4b44ad78aca))) (q (q (w 0xbd4524496984fa 0xcb404782709493 0xbdc1b54ad984fa 0x13c453b895c95b7) (w 0x63c56d4a778992 0x1a5412d826f031f 0x1e7c3d286ed0dee 0x2b7617b832f04fa)) (q (w 0x14b256fc21906c5 0x1840254ae1885a 0x96c0e9836a95c7 0xbcc51641d385e6) (w 0x117c2648474945b 0x2b96264864088eb 0xdaa45ec03f1179 0x4fc12d4ae783ea)))) (q (q (q (w 0x2b9e1008ae695d3 0x196a575c9110e1d 0x42432946198c32 0x141c32d4109820e) (w 0x110c2c84aed8bea 0x117438a4aef897a 0x1d2e2b2874a95e3 0x2312579c4f10ca5)) (q (w 0x170c2c94af58666 0x2be6212844c95ef 0x188257dc4f10925 0x17543284afd843a) (w 0x2bee2328afa95ff 0x1902580c4f71259 0x24a2581c2fb099a 0x13c44bc4b058ac2))) (q (q (w 0x2c262f98a84960f 0x124a4a0c94108ed 0xf72585c495085a 0x190a1eec4590abe) (w 0xccc32b464385ee 0x108c4284b0d89f2 0x77e0ef81c690a3 0x18a2587c0f301b5)) (q (w 0x13c43274b119592 0x2c5620c839c9627 0x2c5e07e80f505b9 0x9ba58cc2291189) (w 0x299425f4b1b84fa 0x2c762b085c094cb 0xe1429f8547030e 0x9141238a0d0826))))))) (q (q (q (q (q (q (w 0x2c7e1258249001e 0x20ac40b89c31001 0x4240fc88a09643 0x3a0fcc651123a) (w 0x1502591c2490496 0x38c0644b2582fe 0x32625c84b3021a 0xb2235c46b08d9)) (q (w 0x1e8a07ec41b01fa 0x24d4562446d8d5e 0xbc44b144b991de 0xbc631e86410b4e) (w 0x662357c565120d 0x7142cb419983ee 0x1cf44de82ca8f47 0x28ac408473d8646))) (q (q (w 0x2ada477c7ed1032 0xb9c3f649079132 0x91c12287ef137b 0xd436b8172956f) (w 0xf8451883e2958b 0x6a60bd81a89463 0x61a593c07d0901 0x3642614b2982a2)) (q (w 0x2cb617b825c9657 0x244417f89d904c5 0x1d3c49949d98dd6 0x24ce0eb836a8e9f) (w 0x12f2597c5550c51 0xcbc46c4b3187f2 0x108c218860e9667 0x2cd617c836a8847)))) (q (q (q (w 0x246a59bc2e70c7d 0x10ba48dc9351202 0x19c131442f8862 0xbe42d4878e84c7) (w 0x1a343a484fa8863 0x174c19f86508e93 0xbdc46a8b32867f 0x9e259cc28500ce)) (q (w 0x8a43084a1f943e 0x88c58c4b3b8b52 0xace15986369633 0xe3e267838f08e5) (w 0x1e1c0eb869506e1 0x2cf617c862d0f1e 0xbec59fc4d10c81 0x26ae22e89aa9683))) (q (q (w 0x124e32981110925 0x2d0e26684cb0d05 0x257a5a2c0eb092d 0x264a5a3c46509e2) (w 0x39c1b64993893a 0x75c0ed83709693 0x2d364c886509697 0xf8a5a7c00b0101)) (q (w 0x1f44fd4b518742 0x164a5a9c2b90942 0xbb431f41c5838a 0x224e1df889296ab) (w 0x2142535c2e714d5 0x2c06d4b578d06 0x2d6e004808096b3 0xf25aec33904dd))))) (q (q (q (q (w 0x10cc1f1495392a6 0x52c0ef443387be 0x77e1078a5c8297 0x151a52ec1d114e5) (w 0x15345344a738bde 0x25c628d897094d3 0x28b2507c443141d 0x15443a74a2d851e)) (q (w 0x1632580048e9f 0x17fa36cc18d0db1 0x2cca2fec5fd0076 0x192c17445ff850a) (w 0x160c6800485d3 0x6b2599c2170079 0x640d74b5f8032 0x166c2c8877896c3))) (q (q (w 0xf8420a83a096c7 0x23625b2c3c307be 0x14c06d48d591aa 0x814215876896cf) (w 0x1ad4329864f0966 0x24ec5514b699202 0xf25b6cb3716d7 0x5ec0d54b6f89fa)) (q (w 0x26a449d8b3696e3 0x7760ee824096e7 0x9d25bac093001d 0x51454e4b778672) (w 0x38c2ce896315ce 0x9bc16682cb081a 0xb9c36d8b371582 0x22d43be86fd1222)))) (q (q (q (w 0x2a763c386950ef6 0x2b9e17c822906d5 0xf25afc56d16bd 0x1f8a5bcc219024a) (w 0x3dc09e4b7b8b3a 0x2d9e08d8b6696fb 0x3a5bfc5fb0cb5 0x3040254b8184a6)) (q (w 0x12e341868100be 0x12fa02fc5650a81 0xfc401684dd019e 0x164410981c68183) (w 0xcbc32b4b838b2e 0x1394274802c8caf 0x121424c839c89d3 0x85c0c34b858902))) (q (q (w 0x18a25c3c5430a7e 0x22c42c94b899102 0x25341918a9c9717 0x2e3e190865a971b) (w 0x2cda35cc6b90d95 0x7ac13346cb95d6 0x242c5794b9183da 0xa1c54e862a9727)) (q (w 0x21dc1978826953b 0x106420d8484972b 0x2e6614886fa972f 0x22425cdc1e902c9) (w 0x22425cec2931592 0xa7c3184b9f8526 0x138c26f802c9743 0x1174564862c89bf)))))) (q (q (q (q (q (w 0x1f2c2a9885489c7 0x240e48189a88aa7 0x1da2499c1db1265 0xb25d1c651123a) (w 0x2e72182c3050606 0x70401e4ba58a36 0x2a761918a9c8383 0x1aa44508b4305e1)) (q (w 0x2b04329891d09ea 0x24040ce877d1222 0x1aa41784b438ef6 0x156619e8ac10ab2) (w 0x2d0c2ac85d10d55 0x1dec4888901033a 0x103445e45598efa 0x74c12e8ae901d6))) (q (q (w 0x9bc138895d1152 0x1bb437b89110d2a 0x19443cf879d0f4a 0x20920e9c2f704fa) (w 0x1fba355c7b9053e 0x1eaa45ec29f051a 0x22f645e87af050e 0x15bc24f82b10c6d)) (q (w 0xdac492825a9687 0x7e40738a88924b 0xdb4454895d03ae 0x1c443c9879f15b6) (w 0x14740e941d785ee 0x23220e9c32f0a52 0x7e625f84bd01a6 0x12da188c31111d5)))) (q (q (q (w 0x2b3431444b78992 0x2b1c0ca452988ba 0x17662ed85d8832b 0x1882464c249001d) (w 0x140406048eb846e 0x2a261a8865a8183 0x1274566c4e90901 0x2e0e1fc8b82974f)) (q (w 0x2de25d4c6cf0d41 0x25c13c4b798886 0x11f25d6c3591757 0xabc5d6450b8a16) (w 0x159c1dc888e975f 0x142e286850a911f 0xb325d8c3590079 0x28e43e543c7878e))) (q (q (w 0xd64282865a9473 0x28be14e8a2e86b3 0x99a061c0c31435 0x17bc32d4a1b82be) (w 0x2dc60ae8b709767 0x121402c868f04b9 0x29944df84c28d1f 0x8fc2b081ac976b)) (q (w 0x5ac2eb852e976f 0x2ee63ab87508baf 0xcd619a83371141 0x14e08d80530135) (w 0x146219bc41b0b21 0x116433c83fb16fa 0x125a5bec4d70932 0x23443244bbb880a))))) (q (q (q (q (w 0x216c4a48652977b 0x2f062a48bbf90be 0x21525e1c4ef0642 0x216a5e2c8570a36) (w 0x1e7c3488bc78c52 0x18c25e5c6511793 0x175442a4bcd9432 0x2f2e5e58bcf90ae)) (q (w 0x217a5e8cbcf0ca1 0x1f143154bd39796 0x2efe2778bbe97ab 0x215441783af12e1) (w 0x2f663a98bd790ae 0xe8401480db0985 0xe418e8009001a 0x11744044bdb84a6))) (q (q (w 0x2f7e22e884297bb 0x151a4a0c9410c51 0x29a43ed415182a2 0x12025f0c7e10fc6) (w 0x36c5324be387aa 0x34004839d0052 0x36a5f2c03904a6 0x29942408be781e2)) (q (w 0x2f941ea80390012 0x13025edc25317b6 0xe7a5f2c125023a 0x19642604be9801a) (w 0x2f4a5f5c00901b6 0x2fbe1908bed8a92 0x208442c82e713d1 0x2444406885710ba)))) (q (q (q (w 0x217c329879d17e3 0xd7433683210696 0x60c5f785690cee 0x13042c884ef17d6) (w 0x2401e80db0432 0xe8418e8be50052 0x2f6c5f483cf001a 0x2fae00287e697d3)) (q (w 0x2fbe10c82110b25 0x1fdc57f89851455 0x2fce3e5885510ae 0x2fde2b78bf590be) (w 0xd4c1a7818317da 0x130406b803d0432 0x2fe63d183210a92 0x2f0a5fdc8bd0c55))) (q (q (w 0x2fdc092803d06a6 0xf41a9834f0306 0xf3c5fc812516f2 0x152418e839f0f46) (w 0x2fa45ed800d0642 0x1e8e5f1839c869f 0x2ed406d8be70052 0xdc1a7800d0012)) (q (w 0xbb43ef434f97de 0x21743bc863f101a 0x2f0e329879d1222 0x20825f4c77910b9) (w 0x47425f4bf98456 0x1d3c43a4bfd824a 0x2ffe41b886f10ce 0x2f6c5fe834f0079))))))))) (q (q (q (q (q (q (q (q (w 0x2f6e17b878e869f 0x300641082f70fbd 0x300e3ce89110c7e 0x1de442f8c058ca6) (w 0xd3e129834e980f 0x30261e78381073d 0xc7e014802b063d 0x302e1e884150745)) (q (w 0xe7c1d1800b0ebd 0x30363bc863e8ebf 0x15a4190865917d9 0x2fb601b875f0abe) (w 0x21746068ab7180d 0x9a4329879d1222 0x13bc190835d10be 0xd7618e84bd0cb2))) (q (q (w 0x151a55bc04f17cd 0x2f4c10a82191812 0x2fda5e9c3210a92 0xd741a58bd30ac6) (w 0xc842a48bed0cb2 0xc74261875f097a 0x2c3c324435d806e 0x130c1ae803700ae)) (q (w 0x13f425e435d863a 0xc745f2803d17a7 0x1a44358435d86ba 0x217c32986b18f3e) (w 0x220e441888a97cf 0x220c3ff827d1051 0xc7416b84c29107 0x3a1aec35d1117)))) (q (q (q (w 0x2fde2618bed81b2 0x1e8a56ac56515a9 0x2adc25e840f0706 0x19641ae8bb5023a) (w 0x301e1c083be8f47 0x12f2604ca8f0fbd 0xfea607c03b137e 0x1434608cbb5156e)) (q (w 0x2ff43d18361181e 0x9ec5f3436186ba 0xf3e1e78c069827 0x1204603c077001d) (w 0x305e55c84bc982b 0x152442f8bcb0abe 0x15a460b4bcb8642 0x19d45e04bcb9796))) (q (q (w 0x1e8c1908bcb09de 0xa043fb4bc186c2 0x1340074bcb8fbe 0x200c14087ea982f) (w 0x12f41c182509833 0x9465fe834b16de 0x3c0af83990059 0x7403b807f034e)) (q (w 0x2f0c2868b270902 0x13bc2bc8c1310be 0x2f0c42f434b8a92 0xf541cb800f11da) (w 0x30421a5c4ef0696 0x82c607834b0936 0x2f041288365042a 0xd3c19087a306c2))))) (q (q (q (q (w 0x12f210ac35d17fa 0x2ac41ea8ab90a1a 0x2ff410a8bb5156e 0xe0c007421586ba) (w 0x85416b8bb484a3 0xd2e01d835a842b 0x206c4118a69104d 0x21c42ce887686bb)) (q (w 0x203c2e6881286c3 0x23b653087ea8f47 0x205443d8beb0f9d 0x203c47787c694c3) (w 0x1fac1b08b5491df 0x1f421b0c81910fa 0x21bc40088671456 0xf421d8b2a9457))) (q (q (w 0x236c12884bc8877 0x86610c859084a3 0x86401e8a0f0979 0x1ed2507c31d17ca) (w 0x2242146c7f7051a 0x21a443b87eb04b2 0x2a8c557879e9657 0x205443d88290fce)) (q (w 0x2f0e5f782149783 0x12fc55c8ab717c5 0x241c2c84be5897a 0x29942218ab717c6) (w 0x283c5fe8be5007a 0x241e5e1834f042a 0x241a507cb790b21 0xa1c315488b9116)))) (q (q (q (w 0x2cc446d800e94cb 0x241c10a834f17d7 0x2a5455c8a0e981f 0x2f0c21d8215069e) (w 0x222c5fe8907181e 0x3d408e80da842b 0x244431e885c81eb 0x3d432c84c4869f)) (q (w 0x2f4442f46598016 0x2fa431e878d1202 0x2c07a84c49117 0x85407ac959063a) (w 0x158c445885c920f 0x19644838bbf0ad2 0xc7426383210a92 0x85420b83a312b2))) (q (q (w 0x20f44d5885a8cb3 0x85426d86589117 0x4744df84c48cb3 0x2fa41a749078072) (w 0x252e42d894b069f 0x19624d5c1810a8d 0x208232cc21509ae 0x1f42507c80d0db6)) (q (w 0x200443388791172 0xbb417387d89173 0x85426b80f4952b 0x2efe09288d681eb) (w 0x4945df8a5706c9 0x85407a84bb0432 0x277444c4bbf8cb2 0x49425d8219177e)))))) (q (q (q (q (q (w 0x3d610a865901ea 0x21d210cc94312f5 0x21bc41b886714d2 0x250e5f087e48cb3) (w 0x1ff25dfc4dd0059 0x27fa5e1c7fb0b3a 0x58a5e8c5070bea 0x233407a4be184a6)) (q (w 0x241e0928906981f 0x165a609c56d0739 0x25743ef4c1b837e 0xb5c2624c1d9042) (w 0x235e1a988d6983f 0x131c1c485491115 0x2772611c2151843 0x226416c84c5024a))) (q (q (w 0xb661c1859717de 0x277610a84d71845 0x82e108820b03dd 0x307a108c24717c1) (w 0x9345fa48d791ae 0x13f42224be18642 0x152446b8be097eb 0x105c1d1856f0ac6)) (q (w 0x241c1c189dd042a 0x135c07a8c0f05b2 0x175443540f5842a 0x171c430421590c6) (w 0x208210ac2150b9a 0xa44d942d98646 0x26fa483c4c311af 0x12f45f289dd8072)))) (q (q (q (w 0xa2c19188b897c3 0x21e43e888011056 0x135c4ac48b9902e 0x308e2708958981f) (w 0x309640883291049 0x18a43c1875517ad 0xe7420b84bc97af 0x27745be4c279572)) (q (w 0x20324eecb27097a 0x2f8418e4a17942e 0x30a66078b7d897a 0x21bc40085d51155) (w 0x2032615c81710ce 0x2f9c616c7f70672 0x30c65e7864e985f 0x216c314877b1202))) (q (q (w 0x240450b86529867 0x30d642d86290ef6 0x1e6a61bca130c55 0x26cc261405780ae) (w 0x13f44df8c398a02 0x284c59387c49877 0x127450947c5985e 0x1f1642d8c2f0f8a)) (q (w 0x303c1ce80291875 0x285c5f34a139852 0x9ec1338a18985f 0x19e418f8c2f985e) (w 0x1e6c55b800902c2 0x130c015802909de 0x13f442f89bf0742 0x14046088c0f0a02))))) (q (q (q (q (w 0xf542b6885b181e 0x19a42a48c291426 0x130c0148056863f 0x2df455c839d00af) (w 0x2ada509c31f1846 0x2ed45588c11823e 0xe8418e80569563 0x2df450983d51562)) (q (w 0xf202bc31f1846 0x1d4007431f8376 0x146028800e80eb 0x13c509ca4f001d) (w 0x12f2558c4bf10fe 0xe8418e80291872 0x15dc2f1859096fb 0x30442614c299572))) (q (q (w 0x284c0164c39897a 0x1d603a802c9427 0xc7e2c981c1063e 0x164261dca191465) (w 0xfdc18f4c3d863a 0x30f41cd84811872 0x27dc02b8c2907aa 0x2c8c040431f80ae)) (q (w 0x13c5b381170176 0xb1428084bf01e2 0xc7c549831d0902 0x30a41eb83d514ae) (w 0x354509405780ae 0x14342404081819e 0xe7c6138c39019f 0x15c609856d081e)))) (q (q (q (w 0x7042c94057981e 0x15e33c80568383 0x1fb2162c2ed059d 0x2df218fc805065e) (w 0x131c4a54a1392b2 0x2f9c616885e9297 0x304e2808b6e97cf 0x26fa614cbc90c9d)) (q (w 0x30442404c2d887a 0x30a261ecbe1176a 0x1f7a614c85f042a 0x235c1ce48839106) (w 0x2ed461e811f07aa 0x15244a58b7d17c2 0x2a74410411f80ae 0x235e40687f710b2))) (q (q (w 0x18124a5c1bb0b25 0x12045f28ab1006e 0x1efa54ec4bd07ee 0x2ac642387e91166) (w 0x241e1d0831d120d 0x9725bec1c1001d 0x2f863fe87e50502 0x1dec480864f10bd)) (q (w 0x3106551880c987f 0xc7428c811717c9 0x12f425f83d507a2 0x310e60784ff184e) (w 0x311640688ab0fed 0x2f9418e4c4790be 0x151a624cc0f097a 0xf42f98593041e))))))) (q (q (q (q (q (q (w 0x31241e7c4fd079e 0x84c2cb4c4b823e 0x6ec03a42138b22 0x84c1f881c10b26) (w 0x3e41bc867a8377 0x56c02841c181ee 0x9ec0d381c1005a 0x85c1068c3f0c56)) (q (w 0x216c24081bb0b86 0xc7401e821307e2 0xf5c01e8c0f0426 0x312c2b8857307aa) (w 0x152462484ef09fa 0x15c08f8c4301ea 0xf541e889a280a3 0x1442808c27097e))) (q (q (w 0x3cc4d94051981e 0x308c3248bb5023f 0x282440641bb80a2 0x241e61189068383) (w 0x14239ac45d0e69 0xf3c5f24907920e 0x14461189070376 0x2f045198b2a879f)) (q (w 0x170c59981a704f6 0x7841e785731716 0x29141eb81e703d2 0x3e41f88ab9005a) (w 0x13f41fd80591872 0x19c416f850d09de 0x310c483864917ca 0x308c02b85490376)))) (q (q (q (w 0x964315405780a2 0x14044d184be8377 0x2a4c55c83d507a2 0x1460288c2300ae) (w 0x184402bcbf90f95 0x209c19187fc84b3 0x241e09b80b4879f 0x268e149859d151d)) (q (w 0x1ff43fc874f0ff5 0xbdc40249b38fe2 0xb340fe81b69413 0x43406541b7859e) (w 0xfdc5e94b2b8596 0x2f4e17584969783 0x7ba529ca53104d 0xfdc57742338466))) (q (q (w 0x2fe603d848095df 0x208a611c32f1009 0x206261fc80f0652 0x18a45304a5994b2) (w 0x2dee5bd87e494c3 0x310e40882e90fc5 0x312640982e90fc9 0xf32625c59d0c21)) (q (w 0x175461f43cd91f6 0x2c9a47dc653184a 0x26146154b27893a 0x294c32749859456) (w 0x28a44d44a2b9546 0x204c36d88269453 0x190431e89c70b3a 0x1f5a626c6591857))))) (q (q (q (q (w 0x5b44e24a099412 0x1b6c49d89a8938b 0x2dae5b586da9277 0x1fda603c249180d) (w 0x295c3e588211446 0x198c406885510b2 0x288e42e80510ade 0x105c61c86330901)) (q (w 0x313e55c839d0c67 0x284c62786671445 0x1974028466780a2 0xe74319839e8cbb) (w 0x197433385631572 0x27143ea439f80a2 0xba43f087c30fb2 0x197601c8ab68c67))) (q (q (w 0x199e61c8bb5137e 0x24043fb88ab11dd 0x23be3c9878d0ea6 0x284c24d8c0707f5) (w 0x18cc40649c580a2 0x295c3c8879f0dee 0x126c6078a9d09de 0x271442f8a130736)) (q (w 0x199c1cf80510ade 0x284c24d83fb181e 0xe7e028867700a2 0xe7c319cab91871) (w 0x284c24d83fb181e 0x15a4319439f80a2 0x126c1fd8c0f073e 0x1f7a1cfc0511426)))) (q (q (q (w 0x2716406866785d2 0x158c3194a2390be 0x303c24d83fb073e 0x1ffa028c0511426) (w 0x84c302439f9366 0x84c01e49b38b22 0x35c28084c09427 0x301e584803c953b)) (q (w 0x1fdc607c32f1041 0x20841978bf2989f 0xbdc4f44bf38fee 0x314e3ab858498a3) (w 0x3156411832f0ff1 0x217a5cacb950ff9 0x110c2a34c5797e6 0x23340284c59887e))) (q (q (w 0x316e17e88c480a3 0x31763fd832f1049 0x2fde1288a4317ed 0x30c262fc2150c9d) (w 0x1f2a618cbd90f3e 0x130a4c3c7f7130e 0x2bbc5094c6185a6 0x24e43fd4a139526)) (q (w 0x8242a34aef904a 0xa1c14587c898c7 0x319e22e895e98cb 0x152442f84ef1865) (w 0x7bc0dc8b6e9867 0x2dbe0068163005a 0x24e440e87350f5d 0x143c16189bb0fee)))))) (q (q (q (q (q (w 0x240449a86790a1a 0x7c2778bd50ef6 0xe64126885b10be 0x24e43fb450f96de) (w 0x1dec48087359042 0x1ffc19788289273 0x1524123850e96df 0x15842af861f01a6)) (q (w 0xe0c630450f9866 0x284c54984c30a1e 0x30a2287c0510706 0xe0c50984ef0a92) (w 0x8ca30fc50f00a2 0x25e45ca42338372 0x8ca577c65315de 0x6944f24c298606))) (q (q (w 0x8e427e803d0466 0x2bbc0c08c58834b 0x13bc314877b1202 0x28cc12388829867) (w 0x8c410d85c3049a 0x30cc01e817f0372 0x69442f885b09de 0xe5c2bc80f50a92)) (q (w 0x8c60698399005a 0x193c57785c31355 0x18fc42f878d1202 0xe0411882df060a) (w 0xe64277885d17d2 0x8ca118c3970af2 0x23b20d2c1a50422 0x2aac48d89cb18b6)))) (q (q (q (w 0x240431f864f08ba 0x1df43bd89091222 0x84642e8be90c52 0x216c10882b513c9) (w 0x93411a885f0fee 0xb41fe83950af2 0x13bc41e80f5034a 0x8c427e803d03e2)) (q (w 0x696169854901a6 0x93457788830d61 0x2f24577421190be 0x694108824510be) (w 0x13bc2a4850f0c3e 0xe0c50984c31526 0x233a0d2c4ff00a2 0x1f52108c6490732))) (q (q (w 0x24e43144231865e 0x217c277824d10b6 0x6942a48649060e 0x23ec32741a589fe) (w 0x241c3488c368467 0x7060e080530f3e 0x298462489f91885 0x9ec1558be6860f)) (q (w 0x2524119450f86f2 0x13bc2a4885f10b6 0x17b40c287c48c3f 0x217c27784fd007a) (w 0x15241d1861f0ac2 0x1e6c33c80290702 0x2a4c50984c30016 0x61602881a50706))))) (q (q (q (q (w 0x217c0b08c2f10b5 0x152433c81850ada 0x2c3c61c84ef001a 0x2c3cd80271526) (w 0x1440d283830986 0xf411a850e830b 0x143e2a484ef09fa 0xc1c0e082a504cd)) (q (w 0xf541eb885f10b6 0x1524287857902c2 0x9c58784ef001a 0x706005879b01de) (w 0x13bc2a48c3510bd 0x2a4c07a81850382 0x130c0d28a131872 0x20320c2c0510706))) (q (q (w 0x13fc0c241a585b2 0x6160288383097a 0x30c20e0c75f0985 0x198c2a4885f09de) (w 0x15a402883831426 0x8ca152c1850aba 0x8ce42f8bd90f3e 0x208216cc20d18c5)) (q (w 0x216442b87df18a2 0xc1e3ce891110ba 0x91c1838aef10bd 0x19941eac4ef049a) (w 0x284c0c282a50cee 0x21621ebc0510706 0xd74412450f8b8e 0x17b6280803c86bb)))) (q (q (q (w 0x70230fc49b1879 0x91418341c1806e 0x19dc62b885f18be 0x15bc2b184ef0a92) (w 0x187c60983830382 0x1441c18a13030a 0x61433283d7054a 0x2a4c1698b0e830b)) (q (w 0x12f20e0c6490986 0x2c1c181c1030a 0x12ec3c4405180a2 0x135c028418580a2) (w 0x70461080508383 0x217c33a8bf2854b 0x19d41194307849a 0x13bc2a48185060e))) (q (q (w 0xa942b4856b0aba 0x1e720c2c2a50cc6 0x158c42f8c5f069e 0x135c60983a30426) (w 0x12ec2778417098e 0x136c0c282a500a2 0xe5c466418580a2 0x61433282a48427)) (q (w 0x8ce2b483a2830b 0x7ba183c5630745 0x206211ec23d060a 0x244450743d785ce) (w 0x29622aec79d0977 0x184442c45699416 0x14bc0b3821b043a 0x85442a87510ed6)))))))) (q (q (q (q (q (q (q (w 0x2fa45e2885f069e 0x111401e81b90bfa 0x35c0168c1b0bfa 0x3d42a484c509ba) (w 0xc745508185098e 0x105c15282331816 0x283a10dc1c100a2 0x9e44c2821511de)) (q (w 0x62431a867710be 0x36c01c80371366 0x152426284dd16ce 0xc740c284c701ea) (w 0x8cc1d0800d0016 0x105c1d182a50ade 0x199410d81c100a2 0x136c02840f5854a))) (q (q (w 0x35c26240f581ea 0x135c1834185807a 0x3d41528051082e 0x6260eb886e80a3) (w 0x3a0e0c3f30079 0x135c23e421b87e6 0xfdc2f285908467 0xc1e26c8bbe854b)) (q (w 0x293a1a7c5e71509 0x11744ce44178b86 0x34c1f6802c888b 0x12122b5c4bf097a) (w 0x24f432845e589be 0x86e10d88ac8bcf 0x3a21dc43b11b5 0x2dbc43d461f870e)))) (q (q (q (w 0x198e10a86508c6b 0x193c5ca85cd18a9 0xfe446646b18ca6 0x2c9a3afc4c30ea3) (w 0x100c226478989ae 0x2aca1e4c3c90796 0xa843d4440382d6 0xbb4165444d852e)) (q (w 0xcf428f8ac48f37 0x241449885330676 0x1f161d787830eaa 0xb2c32881b115ed) (w 0xf2237fc6ff0f3e 0x12fa1e4c68d0e56 0x1fc2f240d181a2 0xebc4d0898a8bcb))) (q (q (w 0x2d542cd86fe9107 0x1df4488869105da 0x1db43a989708dff 0x14b23b6c423085a) (w 0x25400748ad8a3a 0x13442678962919f 0x1e4c348888c91db 0x23ee28084be91df)) (q (w 0x30ec244c4890e29 0x1d543be85d512e2 0x2f1442a8bcd0f06 0x261a483c54910ae) (w 0x1e0c3aa8bc50baa 0x138a498c85517aa 0x1c1a49cc83d052e 0x2bfc21681150db2))))) (q (q (q (q (w 0x1d5448089710bae 0x18ac51987830ef6 0x17543e587df052e 0x21544988269178a) (w 0x241c1b3854910ae 0x16264b38588885b 0x241e08b80ef0279 0x24c646184610e29)) (q (w 0x25c42eb816915fe 0x1e0c3bd87551202 0x2f143158a330efa 0x1bc24b3c83d0baa) (w 0x259e4b38985853a 0x126426b89dd08f9 0x1fda4c3ca3309de 0x2676145898b848a))) (q (q (w 0x15dc2a48967130e 0x10b63e585d5085a 0x175657f8247142d 0x1902216c42d10a9) (w 0x1a0c4b3c4d11556 0x2bd24c3c4f91142 0x126411949a19682 0x10b621688568467)) (q (w 0x297c3428a870685 0x45401a86ad0e12 0x26ae28f851d0db2 0x1a4414b81d70de1) (w 0x277617f8b3e9367 0x1b0c33e80cd15c5 0x5c2678960819b 0x123c066869912c6)))) (q (q (q (w 0x100c299819702ae 0x2c044d5816b03ee 0x26cc32686d9022a 0x1e1c14b83c5095a) (w 0x1d5434986eb1212 0x188c3bd88b50f06 0x24444ee851f0a3a 0x24e42a486290efa)) (q (w 0x5e42e883d0fbe 0x14bc296816b1261 0x1d543be864d02d2 0x102c31e40cd8f06) (w 0x261c267888b02d3 0x5ae4888909107a 0x10720cbc2251669 0x65c37841f787e2))) (q (q (w 0x1e1c34a877d02d6 0x33432885df123a 0x3364c28549107a 0x19e4410829d1679) (w 0xe444a0805d0256 0x1a1436680210046 0x1ab4351816b0e32 0x2032011c83d078a)) (q (w 0x177c328833b048e 0x13e4580802280bb 0x17428f851d0c46 0x5c2a4877d019a) (w 0x18a43bd890110ba 0x21543e5866f0a92 0x2d2432040178aee 0x1a543be891105f6)))))) (q (q (q (q (q (w 0x136420e40238f0e 0x1cd202ec5b107e2 0x20343bd8901049a 0xd9c14e89ad0c56) (w 0x5c3e585490de2 0x1ce039800e802f 0x33602882330aed 0x137c2f2807f17c5)) (q (w 0x100e069875e844b 0x5a20ec4df03f1 0x100c40640cd819a 0x18ac3be891116aa) (w 0x137c11287df052e 0x16bc2d989f510ba 0x5c3e580cd0b36 0x5e2bb8549085a))) (q (q (w 0x3361a383490079 0x75c112c3311341 0x5c42d43478f26 0x17622b805c802f) (w 0x6121a4c34f0079 0xa961fc82a5069e 0x8f412a815b001d 0xd2211ec95d1042)) (q (w 0x131c25f8bc101ae 0x8f615281bf047a 0x8f4152c30703f1 0x1df4488885d00ba) (w 0x152431482470fbe 0x8f600b84ef00a2 0x166c31e84c703f1 0x18a43be891110ba)))) (q (q (q (w 0x13bc2a4823d0b66 0xd261fc81e2847b 0x35401e89f71295 0x7ba1a7c4bf1782) (w 0x283a0adc15b037a 0x3a0dec4c70cf2 0x20841a789a9082e 0x20340de8b310cf2)) (q (w 0x1df43bd89111202 0x13bc42e85490c52 0x345c141bd847a 0x924068800e869f) (w 0x14402e8307005a 0x8f40de834f09de 0x193419c87c480bb 0x1743ef84f70dfe))) (q (q (w 0x21540c685490c52 0x217400b856d105e 0x2f5c30d823d101a 0x216c00b856d0a92) (w 0x97c15387de80bb 0x1fdc05080a304f2 0x59c46e813f008e 0x1ab429886850d7e)) (q (w 0xf2431184690d46 0x2ab42ef83210222 0x12e4329892d12be 0x1c843aa8901126a) (w 0x1df43c1877b0dd6 0xebc4e68629010a 0x18242a4882f10aa 0x216c02e80170ada))))) (q (q (q (q (w 0x57c0d340178cde 0x5c42f4047856a 0x9c202ec67b002f 0xe6c11940a18502) (w 0x943a184d48147 0x6642028b5681a3 0x1844307865103aa 0x91c622413f81da)) (q (w 0x1dec12285cd1202 0x215442c885b0c52 0x184a0dec0170a92 0x13740cc8519088e) (w 0x13dc277808302d6 0x244455f87830ede 0x2ada0eac7df0efa 0xde425f83050236))) (q (q (w 0x28c03d802d0472 0x13427781d509ae 0x6409d80bd0176 0x194419082bf094e) (w 0x15244a485490c52 0x2b4a026c85d0b9a 0x133c30986830e52 0x5ac4ee89610332)) (q (w 0x1dbc48484f7107a 0x2afc3bd89010f06 0xa64315877d1222 0x18f409f863e8147) (w 0x27bc23f80f50b36 0x28c26b8499097e 0x1dec488876f1202 0xa64315877d0f06)))) (q (q (q (w 0x6f43ef804d0f6a 0x17341e2854909de 0x17442e885510b2 0x5c2b9857110b6) (w 0x216442a85cd1362 0x13600b885b0a92 0x217a02ec1e30839 0x11540fb404d809a)) (q (w 0x136c52286470147 0x1e409c89fa817b 0x192207ac4a70572 0x136c4588051017a) (w 0x208c14987e0817b 0x5ae12689ba827f 0x69a0dec32f0141 0x2ed20eac1e903ce))) (q (q (w 0xcb44cf41e793de 0x25cc57f41f7850e 0x285c14f8922847b 0x3d412388210f6a) (w 0x2ef205ec0bd0ce2 0x28e26d80510146 0x195c0b582af0fed 0x4e40fc84ef0a02)) (q (w 0x203405188b10b6e 0x2e7c3bd89011352 0x6425386711042 0x2f43ef84db0b9a) (w 0x193a07ac85910aa 0x28c2db81f909de 0x21642e689a9101a 0x2082051c4db10aa))))))) (q (q (q (q (q (q (w 0x1dec48080a30ce2 0x3d43da82990c56 0x21642a480bd0fbe 0x25242ea40a390aa) (w 0x25c205ec6710a92 0x1e0c51987550912 0x1f7c5cf82930efa 0x15243388821017a)) (q (w 0x28c5e288570b9a 0x13442d885510b2 0x5e00b85730ae2 0x217a026c1050255) (w 0x1c40074017802e 0x2f625d877c8147 0x5a07ac0270bc9 0xfe450941058cd2))) (q (q (w 0x9e655b848482d7 0x2f626380bd0c51 0x24443eb88a91009 0x2a5431f42a78efa) (w 0x1df448882a7060b 0x208459b880c854f 0x1174353434f8b36 0xb2c2cd8a808793)) (q (w 0xb9c48886fd166e 0x1761fb805c8807 0x2ada13cc279097d 0x105e25f8485023a) (w 0xf220ec4110989 0x25843f4442d822e 0x106c25e4457908e 0xf261e488468913)))) (q (q (q (w 0x17144098b37104d 0x1d5c31f89c70b06 0xb9c40744b99222 0x244425c863f1046) (w 0x12f41f286290efa 0x2f65f48bc5017a 0xde225dcbe504f1 0x47432d44d58472)) (q (w 0xcde1f883368a63 0x15c615a815d04cd 0x15ce08c81210175 0x29342bbcb0b09f5) (w 0x283c2638a908b63 0x15243be891111ae 0x19ac08285490c52 0xb9c41045b7802e))) (q (q (w 0x16dc05e45d5901a 0x5c33581050a92 0xfdc3a640bd90ba 0x16de1fb81e2820b) (w 0x1a9a2f2c51b0f65 0x30425e461b8a36 0x17d450240c1860e 0x201c3a788108c8f)) (q (w 0x180232bc80f1026 0x187a34cc039006e 0x1b8235fc441087a 0xa4c41046e1948e) (w 0x1b8a37fc7df0de3 0xdac1b681f30206 0xfcc06d84c48207 0x26320f9c0390016))))) (q (q (q (q (w 0xd5c32d436d8766 0xd2e01c834a8dc7 0x1eba38cc8d90f71 0x1d0e40e87d91312) (w 0x218c5ef861b10d5 0x5c32f80bc8c37 0x2cdc19183c6817b 0x2f442d43c785ce)) (q (w 0x1ece28e8684817b 0xfae26c83eb0979 0x2f23e2cbcf10bd 0x1bcc4c548078ce6) (w 0x1f2c33b882105ce 0x201c42c880d017a 0x14cc0fd82ca8de7 0x13443a986fd12c6))) (q (q (w 0x16a42d3879f0f3a 0xb9c5b989a91276 0x17344068821142e 0x7fc27c867703f7) (w 0x15bc41783af134a 0x2f42a4885f0de6 0x199422e880710b2 0x1bce42e80bd107a)) (q (w 0x135c445c49b08f9 0x2c8a498c0bd11bb 0x201c2ba8931072e 0x24c602888dc8aeb) (w 0x15d437949398b72 0x1c2c0f983c08aeb 0x2f42b780f51646 0x170423d8b9081eb)))) (q (q (q (w 0x309c02884bd0732 0x15bc40380f51572 0x201c49c80bd0576 0x3d605e85750de6) (w 0x1f020f9c5cd10bd 0x17022bac8490dde 0x115c3df46ef8836 0x12a428980b688af)) (q (w 0x7ce0f988588de7 0x24e643a85cd10f9 0x3d640380f51445 0x26940ff84f903f5) (w 0x217c22e83af03f7 0x217442c883d105e 0x15bc40385490cee 0x2f207ac0f5017a))) (q (q (w 0x2a4a07ac0f50cca 0x135c46e84bb1572 0x12ea0ffc0f5017a 0xf4453a890f022e) (w 0x7fc07a84d70466 0x217a07ac855017a 0x19b407a41ff85d2 0xb0431b40bd817a)) (q (w 0xf4655781d681eb 0x75a25dc29100ce 0x55416648078c4a 0x9fc3d7415594fa) (w 0xaa4511494b84fa 0xa144b5495f8562 0x12ee17384ba92d7 0x42c52e817116ed)))))) (q (q (q (q (q (w 0x1bdc4e986250596 0x1fdc4af863692e3 0x1a9436386e512e2 0x16a426886fd0d16) (w 0x24ec3cf879d0b4e 0x7cc50b865116e6 0x2f4256866510be 0x2084173867310b2)) (q (w 0x24ee22e8855101a 0xebc33281fb10bd 0x24ec252882f0a9a 0x20f442a885908ba) (w 0x7ee42e86770ce6 0x1ea21a5c34b0cb5 0x12ea142c94b050a 0x12a415944bb8652))) (q (q (w 0x153622586128567 0x9fe033827f11a9 0x1faa068c40901a1 0x19b40fd45758aea) (w 0x235602081b683f7 0x3f249dc2bf16c1 0xb4c08f40fd83da 0xa161b38284823f)) (q (w 0x2a0a169c2c70ad1 0x8e40234569852e 0x257e0068b86808f 0x24da2ebc51b0bad) (w 0x192c36c43b38766 0x24de1438b8c8db3 0x12a4b9c64b15dd 0x117c25b404b88c2)))) (q (q (q (w 0x12de2a8888288c3 0x25c2178cac105e1 0xa3c0ac48838672 0x1b3c030825d04c2) (w 0x1b3e4b186a10cfa 0x25c625384591401 0x28aa4c2c1fb10b5 0x5524c3c85f143a)) (q (w 0x10343ce89110dfa 0x2dac1948b6d1546 0x2074424884705c2 0x1174339898682ab) (w 0x13bc33b84ad02aa 0x2034336898509fe 0x74e0e98a78930f 0x277453e84cf0d9d))) (q (q (w 0x285c410876705da 0x147c28e825710ba 0x1e7437689110dfa 0x19cc42f8a2b0f3e) (w 0x12b427784ff02aa 0x1a943728a5c8d9f 0x244437e8a7d0f36 0x194c26784d10f3a)) (q (w 0x7c461f8b6b16da 0xf4434882310ce 0x13bc25681550d9e 0x55627f84fd0a02) (w 0x188c42c89a5105d 0x19dc336815483e3 0x5564c28987101a 0x8240c5462390b6))))) (q (q (q (q (w 0x262a367c1af0356 0x258c36186dd1106 0x1e7448886fd14fa 0x2a8c26784d10f3e) (w 0xb9c5b58b6d0652 0x1174410885d10be 0x13fc41e84ef095a 0x21543ef866d03f6)) (q (w 0x9f440341fb901a 0xfe42cc4767865e 0x201e2fb81c31702 0x3d2434c3f90309) (w 0x12ae25580f58ade 0xdc28488691195 0x201a441c2530a13 0x220c01e880784aa))) (q (q (w 0x261e441803c930b 0x1fda4c4c2230c21 0x2444321498d849a 0x9f40e987668c87) (w 0x22b61d888ac83a7 0x261e4038aed130d 0x217c3e5854f17e5 0x3a4cfc85510b2)) (q (w 0x130a4d0c8db0ad6 0x227432049ab87ee 0x26b613e8270913b 0x1f0e13e82830f85) (w 0x16b24d8c2b114cd 0x289461145ad9476 0x1c6c1c849b384e2 0x5f40d649cd804a)))) (q (q (q (w 0x170211bc23713a7 0x21a24f2c029004e 0x2334434c0370072 0x280613e889c93f3) (w 0x12fa502c0d7097d 0x22a44a14a0b898e 0x1d4c488835d0cb2 0x854328879f0f3a)) (q (w 0x28ee60186509427 0x1d3438586bf0781 0xfe459884d90746 0xf061298255001e) (w 0x217c60782471425 0x9343fb83c117d2 0x3f460d43c18cda 0x1afe1fc8b31060e))) (q (q (w 0xf02509cbb90b05 0x7c442a43c18cee 0x1ac43cf845d0c4a 0x13bc126885f107a) (w 0x7ea0f8c6770782 0x7c40aac1550cee 0x9fc3df41f18c4e 0x15aa0fdc8470fd2)) (q (w 0x19cc0f843c1860e 0x189628089f883e3 0x7bc328859b1279 0x131c18385c3037e) (w 0xedc59889ff0d7e 0x114427e800f02c6 0x189401e825504a6 0x287433142438486)))))))))) (q (q (q (q (w 0x11741218663978a 0x12ac42e885f181e 0x7c4336883d0fee 0x26d431e46bf849a) (w 0x24f63fb87b5181e 0x20b43f582f70ae9 0x18dc13d885d127a 0x131c1838c1b0b36)) (q (w 0x19b412684a51662 0x2e041fb84fd03e2 0x1afc312803d04aa 0x49c28988fa8c4b) (w 0x140406b82550132 0xedc0e08bf4927b 0xcbc0fd49b588a2 0x26d45c041fb9056))) (q (q (w 0x17f449e803d04aa 0x7c435f824d0c4a 0x303c121899e8bfb 0x17f42b7885d10be) (w 0x9340f8866d0fee 0x28c428b89ba8487 0x12942b780190582 0x166c2e185e68a2f)) (q (w 0x2cc44608599098e 0x954129800f07f2 0x74c3ef45fd8386 0x189637b882110aa) (w 0x1fdc42e86b10f3e 0x13bc2fe86628d7f 0x217c607845d0d7e 0x19b441e87f710ba)))) (q (q (w 0x1f7a121c243049a 0x20f43da8c0f04fe 0x28ec42e45fd8fee 0x198e42f8be9042a) (w 0x15cc1b1803b0a2d 0x145e25280190582 0x242422b80d11561 0x1dc417a82f30dea)) (q (w 0x20043f487bf03f6 0x9fa068c87d1056 0x200c3f587c105ee 0x23ca13fc849105a) (w 0x1f4449c87c302da 0x219c43e882b1002 0x5e7 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1080933733517140009),(3,2804229396314603143186),(11,1144050660432199899),(17,13909408017268712341533),(18,224855228514332),(26,222656339492894),(35,7121258459103539544200),(37,8783256404944529471645318285377558),(38,1297054836503805975),(40,129758010237125),(41,12215083159),(43,105564391481393),(46,71939757236704607479652539),(47,1121527164602491046),(49,11363460092572981239833),(57,959373384130699413),(58,7859231816388424515733),(64,589330793994154389098380648603),(72,2804103279580172009500),(79,115757045584086491657052185),(80,11437526295343385714710),(81,873797844385079445),(85,210472778704296257388619726869),(86,84627500849882925092773908),(94,1049465171914481850),(96,1058467972921000095),(97,27505866598602031528951835),(99,83419239239165634297397269),(100,57491017589530227767376192838092308498),(102,113262651236539),(103,122610312192148),(104,42208100558335810997411021963249008702),(111,2988723862498156314652),(122,1121515067961319577),(126,15906611389),(129,29231214808626033813761762493379106538569716686866),(130,76171182144862937220243660),(132,210015244001311),(133,1270064574820999191),(135,1315105519970877477),(143,12684869787),(159,8486367063999016386617),(164,1720444884228071486),(165,102266259726501),(168,130857387475107),(170,9187514497032403763320),(173,71335294173751263377039523),(180,1711436584052170821),(181,1062978719441445059),(187,49187399129987718734583328971937882120),(193,1071983718196175011),(194,8191340770308690239662),(196,8519236026040347807584222435541045),(199,6490680577825688097965428208623653),(202,102770796199776928974577734),(203,96718677547956825762406441),(204,1720444884227596335),(206,1720444884227678255),(210,105565599031351),(212,70126220726137000102748296),(219,777516413555760094552778883098),(221,4464580473188065386516),(222,93696437038099775996993558),(224,986399931912011934),(226,1071986469458370723),(230,1342130966160039973),(233,767561212363858469187100270645),(234,6973698017312745242760),(235,126941897095516477280682037),(238,864788446912536744),(239,102266125508775),(241,130857655943341),(243,70730278001244871293337749),(248,9372067512210203246792),(249,139654083764327),(251,767559398163359709213340655647),(252,8670969634721742938284),(253,5111692164731958802056971047895095),(255,1144046258022211637),(261,8707723493685574607012),(264,626468994619286449688080244892),(265,117111478853819),(266,1080992568865448047),(268,4464580490782197710904),(269,9408830389920308936850),(272,111225861386504544165683241),(274,7707630123939681408462028938928172),(275,111225787599528249327460393),(280,6715425560586554433588),(281,120410819076292),(283,72846340749794557503545480),(286,314469112544483328403635109920),(289,42208039780443128402870583130251026612),(296,8191345281054807646370),(300,111228259710937055728861288),(305,93090424327065744601022489),(316,67103500542409780936261790),(319,5152256983939336055995693985144894),(322,810731500172943415),(326,100065759666233),(333,819747501359243321),(338,1058467972921122988),(339,13909709824972119056492),(342,164382223220766),(345,136904768413849),(354,11585118260682169860122),(361,1144019870682701883),(364,127006882013359),(372,1080956278068961333),(373,11363613216609780801565),(376,14316384837784073633851),(377,42208100627671938361622560404321304638),(386,14020390286112150356027),(387,14832853164),(392,112163139592373),(393,1139541013624791229),(397,1135012671898730676),(398,14228742341),(399,7084387493899240202298),(410,1765453939111059511),(411,1071985918763294925),(415,1720444884227645487),(416,14094708658021329199135),(419,69787045954238449462639976368631619628),(420,1071985918628880557),(421,77077802650524625250238646),(423,1711498163415105661),(428,140203705950367),(430,108207716346633461786214464),(431,131957302050973),(432,940911205944674543591455359102),(438,13208377722364784074831),(445,812186592599899358982828531720),(447,12027736557651680100423),(454,14630772831),(455,12544348966810664149065),(457,13208364211565901963337),(463,74962256307231159481712694),(467,188021387845654),(473,69825901248591),(480,999919526887252140),(483,4612172442925231693850),(484,1860125198797209698),(486,113945095781774238230585369),(487,8855301946572114747451),(488,314474551308705532734333165588),(490,76776087785534670604075195),(491,9371783728252764823613),(494,8892371085556134215816),(501,122060489220301),(509,120411020501140),(513,126039298403418813481074747),(523,67103500542409780936302778),(526,999920628009640090),(529,13577312604388730855503),(530,210015244394575),(534,113261375922331),(535,188023938105423),(536,4612231016109069238317),(537,8560262141533687939208),(538,8560293671679284551816),(541,8117553783566612283539),(546,1540287703114391574),(550,810731503931039785),(560,12765709898993914953754),(561,1531274456545533971),(563,1396146674501804054),(565,218259165700130),(566,3137883),(570,1531292598890307604),(580,1067475172176011466),(582,13624737991),(585,14094852773211955413023),(587,3431499767861028945948),(597,136902687924377),(603,886468435750516846048680861751),(604,69290877638007589963663965964513067082),(605,38388006841624610099077145),(618,58337681405931763935813792),(623,121510733455532),(625,66527030845496),(628,14832804012),(630,139103053717676),(644,77077691956548834019262623),(645,14967021764),(647,131949919068267),(651,5152348602987739490814454406652057),(658,14056842373115293614154),(660,544992735221301270),(664,1148548761762652315),(666,13208440772759499882534),(678,7464758664006427647784058272415792),(681,126455112474729),(684,13909417057456738754619),(686,1724984222882439260),(692,11363739314099805511700),(693,8191345281054673428652),(696,7121289988698977624212),(698,628937619666925237949220487224),(699,866661395306350641246757961750),(704,90069069184355891866329122),(708,7342970122034726864140270297251879),(726,4575283480918569091100),(728,866661395306328120499842039830),(731,1071985918628978861),(732,138554573168874),(733,130857655681133),(746,105565599539261),(747,13208350699117684842537),(748,1751970081485447198),(754,13355951675504417628234),(755,4686036005156035461182),(758,122610245025966),(766,64080152809053749156765756),(767,1396185707835744281),(780,1148550411768807614),(781,15238091597452955779184),(783,909835989534654610),(785,8486488678785503658037),(786,1042415033397278474707380355127),(793,8117553790714981597333),(794,9372062987717371166783),(801,15385147566806989807669),(803,1148547663123931343),(810,14093884489946221781051),(811,72544183289042124493758522),(812,108208159095515029616263292),(814,113811936993429),(817,628949711139100025436874637374),(819,1080962877890748475),(830,213859441066002),(831,12544200348022960726041),(832,216058464321554),(833,216059135492124),(834,218257487577106),(835,220456510832658),(836,222655534088210),(837,220457182003228),(838,224855362748446),(839,66498779274552056322916405),(840,3449209),(841,3481897),(842,3547457),(843,38386789383548337880735769),(844,1080995317913796767),(845,3252489),(846,27203708975719462916685852),(847,2804103275731411501080),(848,217708402933788),(849,220457316237342),(850,222656205258780),(851,27716763730),(852,213860246470686),(853,8633941001195530043449),(854,217708537167902),(855,1121523315305259177),(856,945862965659049147835735859294),(857,58337681405931764070031520),(858,3383643),(860,2367765),(861,3252501),(863,42208100627671938361622560401569595474),(864,3514649),(865,3186971),(866,2039872),(869,1445724207110955067),(871,574473698252265855907775398024),(874,3252519),(876,571991791252185129),(877,1711436584052072507),(878,3186987),(879,1085496718383702182),(880,1346600480524247074),(881,1148548761762848943),(883,167680758104094),(885,3416373),(886,3449141),(887,1135039063399309484),(888,105561236906037),(889,9187473945390344224916),(891,3449143),(893,11363464596172608577555),(894,3416379),(895,105565196853305),(896,3416411),(897,3187007),(899,23576414949485369715179550),(901,1058466322244468931),(905,15975173135897138233376),(906,27985199186),(908,93700384780965678747680823),(910,1139539913106489500),(912,3481929),(913,181974275031068),(914,3219787),(919,4464526443738177142804),(920,3449173),(921,1697907642758479940),(922,1720480622986649694),(923,3449175),(924,3219805),(925,3219821),(926,19647258443769187041361961),(927,1121523315104096440),(929,762635144352594280488693596196),(930,3187039),(931,71032472549158379721228440),(932,4649007398022665322526),(933,9187518980837935972488),(934,9298240007917838893258),(935,544997684500291657),(936,129207314768059),(937,3449191),(938,3481959),(939,3416427),(941,3481963),(943,1058466873409495194),(946,3187055),(947,38388006900180751506399285),(948,33854018603831621241389086),(950,314470926117869365361472430159),(951,3481969),(952,1396149973036736537),(953,76171182144862936817508547),(954,118761551593629),(955,981884784526180375),(956,131957099831405),(959,4612231013362907709496),(960,136347026006057),(964,120410818912409),(965,1720444882952609847),(967,563016481123041336),(968,14094177265709348806750),(972,169883070218334),(973,11585118262331840045098),(977,8855473085557985108026),(985,1787985683558973458),(994,139653682085999),(1027,1148547112294113455),(1053,119860995194963),(1064,1765463286167887918),(1076,8670969634170376511647),(1087,112161730027669),(1088,136355549855849),(1089,9408897943914652590239),(1090,864791196093849657),(1091,8855473099851233566804),(1092,6715371514092491055158),(1093,136903963353284),(1094,206716307120231),(1095,1040442027928903849),(1096,1693419987928932408),(1097,70126220861262033367408803),(1098,65288746528717261354745992),(1099,13873032512901389017143),(1100,1071986469458452675),(1101,544992736093814840),(1102,4612100382582213353492),(1103,206716306628633),(1104,215509513912350),(1105,2877989338365145890834),(1106,31132717844420014532444178),(1107,986402131136774339),(1108,1711436585125814325),(1109,1720444884026351671),(1110,1612349146718330947),(1111,1148547112361484495),(1112,139104127639708),(1113,1531270607113986073),(1114,3383607),(1115,3088695),(1116,623996741687014832859635843196),(1117,158883859677202),(1118,864791194214801465),(1119,210472778704296257388619669522),(1121,1765463285496799278),(1122,2878034374362090684444),(1123,140203773485214),(1124,13020602514),(1125,13020651682),(1126,1589435),(1127,873798943896707223),(1128,139101912670395),(1129,1139541013624758459),(1130,6369414459848786694576364610297875),(1131,72542633564371649588830312),(1132,1396149973103861785),(1133,999920078253678739),(1134,136903896244420),(1135,28714792440736857998065692),(1136,140201558532283),(1137,999920078253695163),(1138,130305752391836),(1139,132507192058014),(1140,1071985917487964323),(1141,72846562344937562890952873),(1142,1747465381138309164),(1143,209465086189671),(1144,11363757331797856657444),(1146,3137879),(1147,108211478896886721142210639),(1148,114852565035841494197010497),(1149,120960977199258),(1150,3088753),(1151,4464607518978239905862),(1152,3383679),(1153,1697926885889548347),(1154,207266465562686),(1155,105563922063512),(1156,3416405),(1157,25703686200),(1158,27918278712),(1159,122060489269402),(1160,3416445),(1161,3121529),(1162,207266331197500),(1163,11437274092115052650518),(1164,1720444884227965007),(1165,227057674633295),(1166,210015244378174),(1167,1121515067961417897),(1168,990910679573176521),(1169,4686017992406457630776),(1170,19647332235249631598346276),(1171,113262516822174),(1172,1071984270166646953),(1173,3121493),(1174,1720444883556876367),(1175,11585118262331840045082),(1176,1121526065225490645),(1177,11806407135271785529389),(1178,3383639),(1179,4612231016109069262903),(1181,70125113998057619821199513),(1183,207264250740806),(1184,4464580486933705687060),(1185,108207716346633461786116148),(1186,572023680512360510),(1187,28253823080),(1188,25703686248),(1189,864774695164502069),(1190,206716306726967),(1191,70124818809618394554597512),(1192,206716306726965),(1193,8781695141206379839646),(1194,7969862727489610236040),(1195,131954818482281),(1196,121510263562434),(1197,70126220762173494508462216),(1198,1711436584052072501),(1199,8560329690579893403816),(1200,1531274456545533977),(1201,213310356422684),(1202,1071983718397690025),(1203,1711554783766814749),(1204,11806208973589176557600),(1205,1396151622572630041),(1206,1693419987324444697),(1207,13208440772759567261734),(1208,8892375589155761365145),(1209,115461271264300344905031774),(1210,70730351788226115544768659),(1211,102770500966292360578662429),(1212,1720444884228071518),(1213,186923151433796),(1214,111225344864161882050142249),(1215,1693419985244192809),(1216,3088727),(1217,206716306726937),(1218,1148547112294269115),(1219,1148547112294138043),(1220,111225344864161882050142255),(1221,1482806),(1222,1531958),(1223,4686036005156035477596),(1224,210564866080828),(1225,7859141737248246145160),(1226,1711436584052023349),(1227,1540282755714572313),(1228,1711436585461702748),(1229,4612231016111888105545),(1230,99513922953257),(1232,8191345281054136434850),(1233,37783396483988585548570677),(1234,4685981958111276712009),(1235,228706539601976),(1236,1720444884026400827),(1237,1058466873409659034),(1238,11437274093764252966934),(1239,207266465562718),(1240,1121515067961434281),(1241,93698835407597418945372182),(1243,36574175502958530512158776),(1244,111225344855152482161532969),(1245,65288783480752204265234568),(1246,6863008519275973943350),(1247,128656686538949),(1248,7084401006900703273116),(1249,11437274092115052650534),(1250,1080966177231274111),(1251,8633941019887496151101),(1252,210015244238879),(1253,210015244181535),(1254,2804229396314603225116),(1255,1085498367583789254),(1256,14094177263506634424379),(1257,70124486763723117825433736),(1258,314474553079800153585719148592),(1259,1085498367852257482),(1260,15385147538217070002205),(1261,70125077064037075755761816),(1262,1711436583582212125),(1263,1720444883825385566),(1264,8191345279406077190304),(1265,13208364209916567019555),(1266,138554573168797),(1267,1724930339832782873),(1268,1711436585461702716),(1269,188025011920966),(1270,113263322398919),(1271,98966449619093),(1272,14094708658021329199151),(1273,1711436584051974173),(1274,132507057873052),(1275,132507192090782),(1277,65289410679062857581273236),(1278,28253823032),(1280,37782326356633689086402580),(1281,1062978720179642575),(1282,999920078253678751),(1283,65289410679062857581273238),(1284,7084387492799594340410),(1285,122060488786013),(1286,8781708636061336715426),(1287,1711473424000327772),(1288,8892402629444485013660),(1289,13245257700263278166090),(1290,96718677547955176495046704),(1291,105565599555647),(1292,864790095776915513),(1293,6936804533563641110676),(1295,69520245219352135603650710),(1296,206716306628649),(1297,1144046259231162536),(1298,11437553315291949621270),(1299,96718234826099056934559785),(1300,1445725306756800571),(1301,115461271246285942704291899),(1302,1387144422915153961),(1303,96718530190178667869995049),(1304,70126184012814281074090120),(1305,4686017990757257560120),(1306,229254751805507),(1307,229255355785283),(1308,109962438058089),(1309,58035080741394615360127038),(1310,213860716535842),(1311,8892375597402300137608),(1312,120960776314901),(1313,128657827389637),(1314,139101912670389),(1316,11363577191111296720925),(1317,3800349060048760324114),(1318,188022797279254),(1320,131957099847791),(1321,8855473088856519991360),(1322,138554371817629),(1323,1589431),(1324,9371810782839703584831),(1325,113262651236535),(1326,1342132618984276011),(1329,8855473082259450224692),(1330,1693419987324641335),(1332,1612350796187099209),(1333,96718677764131257345040425),(1334,188022796804115),(1335,51176819464275359883681238952865660946),(1336,4132561623149539852316),(1337,1148547113099509926),(1339,38388006868657203382304821),(1340,11437553318590484504614),(1341,4612231004564197146677),(1342,14020939695025891532845),(1343,111613786210450),(1348,1148548761762881719),(1349,130857454583910),(1350,1540285504695189571),(1351,4612231013359887515701),(1355,131407411994782),(1356,111225344864161332294426697),(1357,11437553315291949621273),(1358,990912328102273183),(1359,92367097372725),(1360,128106796474565),(1361,1720444882952659003),(1362,1720506457818644542),(1363,188022797279302),(1364,126452360945775),(1370,8117526766917053014168),(1371,102265185853589),(1372,13624737989),(1373,990910679573160136),(1374,1711436581904424997),(1375,1711436585461260333),(1376,1711436585461309485),(1377,1711436584052023325),(1379,186922681638989),(1380,25300844626),(1381,1711436585125978189),(1382,118761551397012),(1383,544980639586648086),(1384,1071983718800384166),(1386,616566079247609626062098907298),(1387,1121523315305283753),(1388,1396151622304178207),(1389,96718677547956825762471984),(1390,115759333264081156944863273),(1391,9372022455321329320094),(1392,108202919607636519910367311),(1394,1711436583985127484),(1395,96718677764131257546375213),(1396,11363464596172608692259),(1397,3121473),(1398,1148547112294277310),(1400,27985199189),(1401,210015244476478),(1404,14094825751615399141452),(1405,188025011920918),(1406,8892402629997261094961),(1407,1720444883825385534),(1408,210015244574799),(1409,1711436583984963613),(1410,1085498367583641769),(1411,1720444884228071515),(1412,1062978720179380399),(1413,188021991923734),(1414,1720444884026400799),(1416,66527433605202),(1417,210015244632155),(1418,130305551278274),(1419,995399983804268701),(1420,34155032438498081972142108),(1421,11437274093764252966950),(1422,76171071441878296795906217),(1423,623993719630913892841554297004),(1424,767598993767958985974502326310),(1425,1589429),(1426,1071984270166581417),(1428,100067236446375),(1429,6369374840931826283947951225266194),(1430,11363757335096391540756),(1431,206716307120201),(1432,1058467972988494019),(1433,131405465313438),(1435,1711436585125814331),(1436,38388006841624609830641689),(1437,111225787599531549473120301),(1440,1711436583582310429),(1441,1121513418693992617),(1442,3431499767861028945941),(1443,1540300898462031945),(1445,11806407135271382786080),(1446,4686036005154961473596),(1447,878300893853974677),(1448,574469468045031985667647225992),(1449,7859218298442515480729),(1450,1711436585125765173),(1452,878304192523108507),(1453,810737553594581141),(1454,11437553315291949621286),(1455,72845197051658138817970329),(1457,1080994766009639021),(1458,574473699432992604957456220296),(1460,68623971425746554798507030023783464990),(1464,70126220762172394527023240),(1465,4686036005156035239995),(1466,873787398823288983),(1467,11437553315291882373142),(1468,16040845503),(1469,8855491096657825472564),(1470,71939794188732401953521810),(1471,1148544913472209071),(1474,990909029701664916),(1476,1693489815441162361),(1477,1139541563380416668),(1479,140203706269759),(1480,1067454278904684692),(1481,572023679236948024),(1482,9372026958920352137279),(1483,130306423758996),(1484,11363487116369768685587),(1485,103915929772194),(1486,36574175471427834085908533),(1487,13872496541113814360117),(1488,1693419987324641305),(1489,945824577541351404649922805790),(1490,36574175489444981374459957),(1491,117109532336276),(1492,161083554103324),(1493,7010591510957521100953),(1494,9408668240539762811033),(1495,9408663729243554046105),(1496,1148531167496429742),(1497,1148547113099706558),(1499,72846303896839356083912840),(1501,3431499767861364490268),(1502,1139540462862434491),(1505,8855491097757337100342),(1506,15705358435),(1507,25234964584),(1509,100067638714425),(1511,128658296529007),(1512,9408897943914786971846),(1513,6247212441975951907946435300466732),(1515,8634112164370051965032),(1517,4612231013360290168885),(1518,116560715472954),(1520,762643606464396684379516534804),(1524,138554573144173),(1525,8670969634721742938274),(1526,986394983572717723),(1527,129758144225455),(1528,15385719596536963793082),(1531,70730278001244872233148578),(1532,990910679572783257),(1533,13872816334623797616744),(1534,120960977461407),(1535,76171182126845788655943801),(1536,105565196886077),(1538,58035080741394615225794622),(1539,8707921675710759395486),(1540,6641390883016561614904),(1542,1711499815500619836),(1543,105561639608375),(1544,122608030015637),(1546,8117540287062723698850),(1547,106663500767381),(1548,9371765743541136859193),(1549,1062978718233223341),(1550,1711473423597674588),(1551,999919527357046971),(1554,8633941019887630368831),(1555,999919527222878402),(1556,8707732500335073534116),(1557,114856808354493030586097756),(1558,131407344656581),(1568,1720477320760508481),(1570,1720477324451766382),(1571,1720514708115996782),(1572,8855274923878597517424),(1573,111225787599531549674766384),(1574,63145591526415935244063309153332314204),(1575,105565331120191),(1576,14020088508102268690485),(1577,15385080012813586153514),(1580,127008559980710),(1582,8633941017688607113279),(1586,864783495552507959),(1587,1540287703718469705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34413f8c010bf9 0x90c19084ad0cda 0x18943c9427f849a 0x6fc2dd863d08af) (w 0x181450284c7060e 0x117442f83630072 0x166c5f7436389de 0x294c22b88a88ae7)) (q (w 0xd8c2b98a3b14c6 0xbcc42f845d0d7e 0xc8433687f7107a 0x90c126827f0a2e) (w 0x19b433141f183e2 0x91c121832103e2 0x90e28d858483e3 0x55433b867303e1))) (q (q (w 0x13640fc41558c4e 0x19940aa41f18056 0x1504220854282ab 0x9fe1268b2883f3) (w 0xbce21e84390a7d 0xd8e2a18b330a7d 0x10f642b850f10bd 0x257a22bc60315a9)) (q (w 0x85c301450f8772 0x12f210bc5430a7e 0x145e01d80390382 0xef44534573919a) (w 0x35c53f83628b77 0x25d22fec4bd097e 0x2b74328441d883a 0x36420e88da8c07)))) (q (q (q (w 0x181643488ca883b 0xfe401e85f30e99 0x7c43028255001e 0x1f2a0f8c1550cda) (w 0x208442f87f70c06 0x94c0f842558fbe 0x180e326897283e3 0x16e40b1811f03dd)) (q (w 0xdc123820902fe 0xdc08f42098372 0x181616086f2823f 0x1d0a0fdc1fb1001) (w 0x1e4c376825b0462 0x15d40fd8641169a 0x20ac19780d083f7 0x7ec600887d1002))) (q (q (w 0x181400e81ad04f6 0x9340a9816300a6 0x91c256811f03de 0x170c18381b9098e) (w 0x16e40aa8541041a 0x20c10486770cda 0x13741838185098a 0x3c2fe83850772)) (q (w 0x55410b8247083a 0x2e52029c1f10cda 0x1dbc21e825504b2 0x131c42e86410f2a) (w 0x152416f824d11c6 0x91c0f88be90aca 0xb72041c66d02aa 0xc1c22b81b90416))))) (q (q (q (q (w 0x16e426284bf070a 0x159412381630cda 0xb62068c41d001e 0x15ac25e81ef070a) (w 0x1dbc21e8610823f 0x2b6a0a9c63d0f2a 0x209c3e687fd0506 0x1a540a98b950fca)) (q (w 0x18f40f78797043a 0xf408f84c7060e 0x217406880d705b6 0x2fa42a48083049a) (w 0x159412381630b72 0x7c420e800f00a6 0x342041c66d02aa 0xc0c01e80d7049a))) (q (q (w 0x3c04183c11852 0x1594123841d02c6 0x7c40aa80530b72 0x164a029c2530cda) (w 0x14a041c1bf0b66 0xc1c25e40538ce6 0x3461fb85f10b6e 0x12941f081a10c6d)) (q (w 0x9340c3411f8746 0xe1c29f8437023e 0x136406c800f077a 0x7e417984bd098a) (w 0x3660aa80530076 0x16e402885bb1199 0x14c068866d01b2 0x1ed2029c25302aa)))) (q (q (q (w 0x1f7c068c7f70ee2 0x14e339805281b3 0x110c29f856504fd 0x55401d8c59087e) (w 0xf54029411f80a6 0x58e3a8859882a7 0x54c2f685f30386 0x19b40aa811f00a6)) (q (w 0x193a029c6770ce6 0x1994029411f9322 0x17e41de853e82a7 0x68602b836a830b) (w 0x60a0dcc35316fd 0x3401e83bf0bf6 0x7be2f881048307 0x16620f8c5f31649))) (q (q (w 0x127c48f41f99572 0x82601c850883f7 0xf428385f500b9 0x1761298209100e) (w 0x2802104c8a504e5 0xd444c3420b85ee 0x9562fc834a8463 0x14fa139c3bf0a7d)) (q (w 0xbdc0dd427f870a 0x35c179803c85b3 0x6e426b890f097a 0x17e4568430389fe) (w 0x704007818302f6 0x243c25e88db01ae 0x15e427f81b909ae 0x18620c1c3030cca)))))) (q (q (q (q (q (w 0x60c27f8303183e 0x151c0a881868383 0x158401e81c10872 0x18641aa81b9049a) (w 0x60c2f484ff0606 0x60e14587f682a3 0x19ac5f8877d178d 0x19942a481510cbe)) (q (w 0x224c00741c18cd2 0xc0e2aa882e8517 0x1ffa1a5c8bd0c59 0x21e440a8829078e) (w 0x60428c849d0696 0xe141f6854308b6 0x20a2145c4d70516 0x18a443987cf12fa))) (q (q (w 0x1df406a828b12ae 0x2fc401e842d0ed6 0x19ac2e185f917d2 0x105c5bf865b0cd2) (w 0x197c25e80bf1572 0x54433284d7121e 0x29ca0a8c1c109fe 0x2ecc08e83bf124e)) (q (w 0x13fc48788af1662 0x219a0a8c15109ae 0x31320e0c823126e 0x1df43c189110eaa) (w 0x6bc0f586208517 0x22a43ef43518476 0xe1603e826686a7 0x2e221d1c551105d)))) (q (q (q (w 0x6ba1dec7930d22 0x21720afc23b02be 0x94c4d043bf8cbe 0x1f842ce8bda8783) (w 0x2f821eac82310c6 0xbdc62885a3168a 0xd744a188a912ba 0x1e0c48886eb0eaa)) (q (w 0xf542a8862b0efa 0x12b41e081c9110a 0x9341df815108de 0x31421e0c4ff09ae) (w 0x206c3ed8b9f1226 0x5441ea83c11066 0xf061268885077e 0xfb626b8ab908fd))) (q (q (w 0x2e642e783a70411 0x1c643dc84b70116 0x16456c83ed093a 0x1bac3aa88b5126a) (w 0x1df43c1877b0376 0x20942a88b9f05ee 0x2184418886b0fc6 0xefc0a8839f0782)) (q (w 0x135c25e824d110a 0x2e82104c66509fe 0x1efc2a887550f06 0x219c41b882b0cb2) (w 0x19a41238208873f 0x2adc34c85308413 0x12f4487815107da 0xf521d3c4ff09ae))))) (q (q (q (q (w 0xa4c5e9413f827e 0x2dec2d185a506ba 0xa2c37584b90eaa 0x1544314877d0f06) (w 0x195c5ff813f0a36 0x169c3758bd2827f 0x10c4547877d0516 0x1f8c41286ab173e)) (q (w 0x195c5ff886110d6 0x206c4d187da8783 0x12741e0813f1066 0x12b45ff8657074e) (w 0x12f41f2815108de 0x13fc32f820909ae 0xa7c3c7413f8cd2 0x1edc1d3c2e70b3a))) (q (q (w 0x2e3a1e0c82310c6 0xe4c14f80230b86 0x16941ae87bb092e 0x12e43aa859d0b46) (w 0x18a43be87830516 0x195c1e0851b0aa2 0xe9c3d8428b873e 0x195c14588331036)) (q (w 0x2fa43c7428b873e 0xe7c14589c70d56 0x82409f87890cd2 0x197c0a8846f095a) (w 0x13fc26b84bd07ca 0x16745098a68827f 0x21ca104c51b0b8a 0x219443c82090cd2)))) (q (q (q (w 0x199409f883510da 0x12f41f2865f02a2 0x4fe33584ff09ae 0x5465608aeb15cd) (w 0x1f8443382a712a1 0x7043fc42099046 0x2020e0c863101e 0x164459884bf07e2)) (q (w 0x2d544ca859b098e 0xa2e55a84be8103 0x9e202ec05d027d 0x17409f8b31184e) (w 0xa2a02ec4ff09ae 0x146424e8b31184e 0x116c487805d022e 0x135c45784bd07e2))) (q (q (w 0x3c12484ff027e 0x2cc4487805d01aa 0x19a409f84d709fe 0x1fdc0d280d080bb) (w 0x3561dc838681a3 0x21d43f282ed1025 0x69615f8a06827f 0xfea119c23300b9)) (q (w 0x19ac077813d0162 0x114421c851907c2 0x8cc4df80510072 0x243c32f84bd0b72) (w 0x17426b84ff0932 0x17041fc8b7c8163 0x3be01480270e9a 0x36e01b880701b5))))))) (q (q (q (q (q (q (w 0x2172068c0d10fbd 0x2063ef880d0102 0x36a09ec0191461 0x36e01b85f701de) (w 0x287c45c88d710b5 0xf0c1ef80190166 0x46c5d98881017a 0xf4441866b023a)) (q (w 0x199424c847f13de 0x135c4578b3101b6 0x13fc487805d0cbe 0x4fc5f040b38162) (w 0x162c0ad821d0c26 0x1bac3b780810b86 0xb0c3be87831222 0x27bc44280bb0c56))) (q (q (w 0x2cc45c2824f00b2 0x46c06084bd07e2 0x111c332885b1102 0x45c335831b0a32) (w 0x220c02e8499121e 0x197c05884d7115e 0x2ecc28c83d309fe 0xf40078bfd022e)) (q (w 0x2cc406d84990166 0x17432f84d7115e 0x232405884ff121e 0x2c427f84d71662) (w 0x20402783fa8103 0x13fc02e890f0932 0xabc00c8236809f 0x20644f87b480bb)))) (q (q (q (w 0x2c63bd88b501b1 0x2ce30e82070b25 0x20f4027c669009d 0x3061e4877a8177) (w 0x29ea06cc3a310a9 0x2cdc40440db8526 0x45e171868281df 0x2c6434182e306d5)) (q (w 0xdac0e582c88237 0x25dc08d413f85c6 0x13c30d877a82b7 0x81e14388888397) (w 0x1fdc119c2871041 0x146c060888c846f 0x216a060c86f10ea 0xa2e42c82798606))) (q (q (w 0x2164153c7810f95 0xb2614387f68587 0x1aa433e808d1615 0xc0e0c08bae85c7) (w 0x1ea218dc2450fbd 0xf41228a190606 0x2c62181c65b0bf2 0xd76308860f158e)) (q (w 0x8a611485a10c21 0x183a1c9c51b1591 0x234233439f91f2 0x6160c28a568747) (w 0xb8a1d3c0cb059d 0x1a844b186850746 0x306060886685c7 0xb8c36380cb027d))))) (q (q (q (q (w 0x4fe138808d0d0e 0x61a1d1cbb11765 0x23b4178414f829e 0x12240f741879582) (w 0x7be1d183f71406 0xbc62ea82330f1d 0x216c3fb8be910ba 0x13fc0dc85fb0dc6)) (q (w 0x6e632f866b0cd2 0x24443aa836d11f1 0x17143be8783136e 0x1674143862b0e9e) (w 0x20fc40e88871086 0xdb642388410fe6 0xa1c47b88f9136d 0x215c42a874f0b8a))) (q (q (w 0x1d5449a88591042 0x1df43c1877b1222 0x2fa45e288810c52 0x197c0dc836d08ba) (w 0xefc02786690cd6 0xb8c01881f68783 0x1174271851d0a3e 0xb8e1e087f683ef)) (q (w 0x20921c9c393112d 0xe4c4358811126e 0x23bc59b439388ba 0x1fbc3f687fd1786) (w 0xdb406081c10726 0x706171885a8183 0x11745d242e3849a 0x219c41588750fd2)))) (q (q (q (w 0x27a21b6c84710de 0x1df448883051412 0x1674104854b0c52 0x1f940e589508413) (w 0x147c05541cb904e 0x13440dd84310a3a 0xa4c5ce878f081a 0x1f8c22e80db0a96)) (q (w 0x210441289c710c2 0x13c1b681cb0412 0x2ac31187e68157 0x6e40e082e3048a) (w 0x13c32f866b0cd2 0x6e62ea89e88157 0x35c27f8a0b1331 0x25343be891110b2))) (q (q (w 0x19ac41041c18cd2 0x72c0e087f68397 0xefc055803d10ae 0x94c10d41c1849a) (w 0x70405580390876 0x24445f4863c8413 0x86e31c862d0efa 0x1ff400c899b0fe1)) (q (w 0x206a103c287040e 0x1fbc4cd8c650032 0x22f44dd8207104e 0x144c288821b04f6) (w 0x19ac3348209098e 0x13fc2fc8a890072 0x81e42b83bf0382 0x1e0c488876f073d)))))) (q (q (q (q (q (w 0x17143a7888d0efa 0x2074443859d0413 0x231210dc83f1086 0x15ca171c32b065a) (w 0x1df44888999098e 0xefc0e084ff0c5a 0x1fe42a58208860b 0xc14143824d0b3a)) (q (w 0xefc0e0841f040e 0xc1633488588413 0xc12089c11309f5 0x73c39142098412) (w 0x90c26884cf07ce 0x1d5c4cc89e90bca 0x23fc3be83b11222 0x146c2a585c5111a))) (q (q (w 0x82441388230b3a 0x19a402784ad0436 0x81c0e0841f0cd6 0x169c56541c1877e) (w 0x319c0898444840f 0x7060e088568413 0x16743c782e71019 0x1f5c12287ec8437)) (q (w 0xb245d88302860b 0xb2614f82930cd6 0x180406083590079 0xb2433586690c72) (w 0x30627f804f0436 0x86e1df81c10435 0x1a4431485490309 0x9540dc81858f26)))) (q (q (q (w 0x956060866b09fe 0x129c00c851716a1 0x1f1c32b84c708a2 0xfac59b8c2b0f5a) (w 0x19a402784ff017a 0xa7412a83bd0cd6 0x1674060821b053e 0x70433483bf0156)) (q (w 0x1e3a05ec66910b2 0x209c2ce80c18baa 0x1fba10dc66b0cd2 0x19ac413859d05e2) (w 0x2eb43d742558cd2 0x1f6450c82990302 0x209a164c27b048a 0xefc334866b0372))) (q (q (w 0x954164803d030a 0x70405e821b0cd6 0x2232055c0ab077e 0x2ac411851b1592) (w 0x2f4413881d08ba 0x215c3358669009e 0x168c2d286a08157 0x14ac19a8274817b)) (q (w 0x2ae055885a830b 0x29940b385490a81 0x100c37a877d1386 0x2ecc19085ef101a) (w 0x208414383bf09fe 0x2ac3fb866b130a 0x102c20682188373 0x10bc21188ad027e))))) (q (q (q (q (w 0x2345258aa70e92 0x9c40b8816f011e 0x24d434a89771642 0x1bf43b78755116a) (w 0x1e0c3bd87871212 0x223419182870efa 0x211c40b854b08ba 0x4fe40088671056)) (q (w 0x706407854b11ad 0xb340a280450205 0x270c48b80230596 0x704173832302a2) (w 0x1dec45a877d0dfa 0xa1c31687870d2a 0x12c5858184808b 0x147c33e808d0a52))) (q (q (w 0x2b040c382070a3a 0x244438a88b5126a 0x22343be877b0f0e 0x2074411845d0a96) (w 0x15da022c045100a 0x6dc0858a6d018a 0x1c5428e851f0cfa 0x1d1436e86c30dfa)) (q (w 0x4fc02287f68097 0x13c256857b0c96 0x19a4335865f130a 0x29f426781f6808b) (w 0x1bf445a89350db6 0x1df43bd80231222 0x209c1e782870c5a 0x21d442188630ffa)))) (q (q (q (w 0x26140dc80451026 0x197c33586690156 0xd5c1d14045809e 0x8242a6408d9766) (w 0x1ca41a280330446 0x258c34187030e8a 0x1df448882071682 0x152c59d877b126a)) (q (w 0x40444687830ede 0x196c2e185f7007a 0x1b8a062c64b0642 0xb6418241038bee) (w 0x1d1433e85b1007e 0x81c44d89630a3e 0xf4080854b0c96 0x1dec49a877d1222))) (q (q (w 0x1df44848977111a 0x1dbc59d87870d2a 0x22343c18755115a 0xa4c182413f8a96) (w 0x3141ac85c3027e 0x205c5ee880f007a 0x40c04682691012 0x13fc0468854818b)) (q (w 0x11740258186811b 0x24d45a089111582 0x18a43be877b1222 0x192c256854b05ce) (w 0xefc04680bb0af6 0x8c402784ad018a 0x13fc05580450cbe 0x19a442c866b1042)))))))) (q (q (q (q (q (q (q (w 0x13141a48bec808b 0x17d427f88e9054a 0x13fc0f7404b87ee 0x7bc1ad408d8076) (w 0x12c01c84ff15da 0x197c42a80bb8076 0x2ac02286690cd6 0x114025880c818b)) (q (w 0x166c32341038156 0x1df4488813f966e 0xefc0628103111a 0x2a9a062c0ab008a) (w 0x2f441d285290226 0x1d14104881b08a2 0x1dec4888935030e 0x208c2a5888d0efa))) (q (q (w 0x314402881d0176 0x19a432584ad077e 0x107c027865f0cd6 0x13e05580450096) (w 0x209c04683bd027d 0xd6c027881310ea 0xe401d804b15da 0x19a4335865f008a)) (q (w 0x116332885b0156 0x12e3cf828713f9 0x75a027c04510bd 0x63c53c408d8dee) (w 0x1bb437b869504b6 0xcbc4ae81d70f2e 0x11ac24b40ab85ee 0x16c12f40bb8d42)))) (q (q (q (w 0x2c04d40c58532 0x6aa089c3c30207 0x26c09fc15d02f2 0x44a0c2c00f02a3) (w 0x44e0c5803b006e 0x63e1888a1b0059 0xf841ef8137082a 0x6e615f801913f6)) (q (w 0x8d40d6892706f1 0x62a0e0c03b006e 0x7040d6837904ee 0x7be125809a8383) (w 0x7de0bf82350359 0x82618884d50059 0x1e41f083df082a 0x4c400789fb0772))) (q (q (w 0x2dc425380930242 0x24e2b382bf0032 0x1c421b89290135 0xf41dd81b907c2) (w 0x642b381f70126 0x702049c4a7057e 0xe54188802d0472 0x8d44e941c1982e)) (q (w 0xf7c1db803d0136 0x2bc0a88c170382 0xafc00c807100f2 0x44a038c093094e) (w 0x24ec0d6815d02fa 0x24c15f8019046a 0x6b204dc4a70372 0x2404a818b06ee))))) (q (q (q (q (w 0x26c01e83b7030a 0x6403889fb0372 0x2604984a7057e 0x25c00c82650d9d) (w 0x2409889fb0126 0x2d92038c4a7057e 0x4c45a98071001a 0x129c00c80090072)) (q (w 0x11541ed40098126 0x8241248c17072a 0x14a442d40718242 0x1c41d28093907a) (w 0x6409889fb00f2 0x15242538085057e 0x5a004c0090ade 0x26045264017808a))) (q (q (w 0x2409d89ba80e3 0x2625382bf0032 0x245a9813103dd 0x4dc4fd4009848a) (w 0x2400c8954812b 0x10f46234009894e 0x20641e3882c8137 0x44e17b83d0815f)) (q (w 0x4de2d585230e29 0x228a0a8c5210b55 0x19420aec3a9075a 0x14ca0c2c9d1063e) (w 0x5b60b683ad0b9e 0x62e41584c91039 0x207a0dcc45d1075 0x20f20e0c7f5065e)))) (q (q (q (w 0x13c40e041ef8992 0x826328864f0383 0xc7a10cc47510b9 0x200210dca5905a6) (w 0x1ed2111c7ef137a 0x8c63cf86f70bfe 0x9ca12ac3d71059 0x45a139c27f05e6)) (q (w 0x15743c8411785ca 0x9fe022884a84ef 0x126c1fd42a590be 0x118c09b867c8593) (w 0x4de48484730816 0x10438a857d08c1 0xe2c2d5813700d6 0x117c239840b0e02))) (q (q (w 0xc1c842d39212 0x4dc0a8871485cb 0x1d8c16982e500d6 0x1a2c01286bd0e36) (w 0x76c074840b12c6 0x117c572863d08e6 0x18aa035c9111212 0x26bc44640e9922a)) (q (w 0x1b2c50a41378b9a 0x76e27289e082a3 0xb4e342851f0e29 0x2e2a038c0710c59) (w 0x1202172c027037e 0x9f408942f189ce 0x13c44d24113865e 0x15b41f042f388ca)))))) (q (q (q (q (q (w 0xa4c0eb430388b2 0x12441be83e8860b 0xc7e23284f10192 0x21fa191c499147d) (w 0xcae23e84810832 0x81632782050ca5 0xcb657988f515f5 0x1f419ac49d05e1)) (q (w 0x129c00c8302868b 0x1e2c2458a248607 0x273a1abc901116a 0x1324427435b8776) (w 0x158436f436d908a 0x129c0d243778302 0x2e4458f41a58276 0xfd45064393856a))) (q (q (w 0x15c4123824b001e 0xf42f883930626 0x2a842424393826a 0x2e442da84ed0a8e) (w 0x170420c8484872b 0x5fc1ca839f8dde 0x158415a8b910be6 0xad45c8839e872b)) (q (w 0x4741b2439f8ac2 0x3fc12381a306f2 0xc4c276824504ce 0xe4c1cf86611162) (w 0x68e15a8b91072a 0x4bc07f811d06f1 0x150c2f8819f1666 0x12141cb838103f2)))) (q (q (q (w 0x91c125800f0296 0xc4c27682670ae2 0x68c15a8b911162 0x17042f18b1e823b) (w 0x4745cb82b51722 0x6aa08ec1a303e2 0xe1c06a853d003a 0x7c40158413163e)) (q (w 0xb400e894e825f 0x14fa0a5c419072e 0x741dc80d50b16 0x4bc0168239035e) (w 0x1dc15a800f0296 0x92403f88b100fa 0x1e2a03bc11d04ca 0x2054278846513ce))) (q (q (w 0x21ec3de884f0ffe 0x1fd45bb880a825f 0x9d20cfcaf30eee 0x67c3e088030116) (w 0x18a43bd8901116a 0x4d41bc8321025e 0xf43358245048e 0x3c385838707ea)) (q (w 0x11c0b3817f0a76 0x1f4016801d0472 0x92415a811d00fe 0x15942b385490496) (w 0x19c42dc412f8622 0x2c7a097c561025e 0x14ec29b81a7046a 0x187c2b085b9056a))))) (q (q (q (q (w 0x1f4132801d0ce2 0xac209841b090a 0x159c1258249025e 0x1f400e80468057) (w 0x2c743b9811d0a72 0x10641ce85610b72 0xae01586710ace 0x741dc86170a7d)) (q (w 0x63c016807d02be 0x92c124800f056a 0xac03b85b914aa 0x9944ed40478ce2) (w 0x106c06a848500fa 0x16e411f80470826 0x92c124800f056a 0x11e338802b00ee))) (q (q (w 0x63c03e82650295 0x19c4023841914aa 0x92c015800f00ee 0x21ca015c2b50492) (w 0xee459140478b8e 0x356145862880ef 0x58208ec4c91095 0xe5c1ec412f83d6)) (q (w 0x147451a41358772 0x58649584748297 0x98a0bfc5cd1625 0xabc5d5418f85ee) (w 0x140c282803c833f 0x69e23684b28347 0x2a8a0f5c42101bd 0x252c3ec423589e2)))) (q (q (q (w 0xbe44ea4239850a 0x5844ae423f8b52 0x2ae14780aa82c3 0x2032124c2b115ad) (w 0x217c410843d16e6 0x2fa4022805310ba 0x14e33986770cda 0x1d2c4ad81e502c9)) (q (w 0x128c1608ad682cb 0x237426b81e68497 0xcbc3f541e78592 0xa443f742638fb2) (w 0x8e611c87ab0faa 0x5962b282b102c9 0x18da132cc0f1809 0x79a133c0530936))) (q (q (w 0x14c13382c10576 0x14c33685b91262 0xc42f040538ce6 0x23458d4031805e) (w 0x1dcc58a8590811b 0xe4423b41e79572 0xf42f8895284cf 0x1174399862c84eb)) (q (w 0xac622e891a850b 0xad622e893f0c59 0x1fba13ac1f104e9 0xa6c3d787c90512) (w 0x15602a80988513 0x11d204cc2630fa9 0x28ac3d1429b80b2 0x6444a42bb8c9e))))))) (q (q (q (q (q (q (w 0xc460c5881e85f3 0x3a005c00b01b9 0x223c52b400f80de 0x2ce10680b280df) (w 0x35206ec291031d 0x9f404640d58c4e 0x63e030825e811b 0x1ae484806b08e9)) (q (w 0x174c106c3310ca1 0xc4e19989c884bf 0xa12106c5df0419 0x1df448884cf02d2) (w 0x19439741698c5a 0x13dc48c406589a2 0xe462518b4e86cb 0x93c122801d02c9))) (q (q (w 0xace2b2806f0566 0xe4e27a83330ca5 0xd021cac32f0609 0x244c4ee439f8502) (w 0x42409643a38c52 0x24b42ee8ae08753 0xec633a8be8875b 0xa7442d867317d1)) (q (w 0x216a14ec7cb1042 0x2fa43ef82970cea 0xa721dec7cb053a 0x13e4249429d8762) (w 0xa744ce885a8763 0x231214ec7cb077a 0x20321dec8570b4a 0xf063fb83bf849a)))) (q (q (q (w 0x1de21e1c2470fbd 0x19cc3bc43c78cf2 0x1ae264806a8793 0x20843fb8c4f0119) (w 0x93433c8a16811b 0x1de43bd89010ca2 0xa7c5db8820879f 0x9ec3bc87b5003a)) (q (w 0x1bfa1e8c639053a 0xf440cf8245069a 0xf3c316829d0302 0xef20cfc639078a) (w 0x13dc011836b043e 0x20844068aa30652 0x1e1c34a877b1202 0x2444507840d0c76))) (q (q (w 0x17a41ac434d8efa 0x1f2c3bc834d10be 0x40431c806f053a 0x20f4459831a8203) (w 0x24241ee83230712 0x274316801b0efa 0x157c42d806f053a 0x6e31c87790772)) (q (w 0xa7431686790201 0x40631c877900de 0x131c2648a9d1095 0xe244df883d050a) (w 0x129c08083d9026a 0x216c00d87b508b2 0x157c1b1806f053a 0x19cc31c87790772))))) (q (q (q (q (w 0x6e417877914ae 0x20bc00d85eb06b5 0x27ac425401b8ef2 0x6c0cf885a8203) (w 0x17a442f88e70b86 0x67e3bc86730ef2 0x1de218dc6690ef1 0x20320cfc19f160a)) (q (w 0x176c1de4323919a 0x8c0c4891d0ca2 0x1dec48086910c72 0x1df4488895d081a) (w 0x133448d83bc8313 0xdea1a6c40d08ca 0x39c57c83710326 0x1c5c3938b4113b2))) (q (q (w 0x1de430486a9077a 0x1a543bd89010e42 0x156c3c182f70f0e 0x1df4488895d081a) (w 0x28b45a2419392fe 0xd340c982b105b2 0x257420681890662 0x1df437589110ab6)) (q (w 0x25fc3bd89010626 0x4c3c487b48313 0xac421283cb107a 0x64e480855b0756) (w 0x20f43c480ad0f69 0xef45a080e701d6 0x10341a6884b0326 0x1e0c390877d1222)))) (q (q (q (w 0x240418987850d82 0x215a16cc97f0ef6 0x64c080434d8b46 0x3a2080c9350756) (w 0xd3416c83bd05f6 0x40448083130ab6 0x25fc3bd87830e42 0x66c009869e81d3)) (q (w 0x8c32881970406 0x3a410f833106de 0x1a5418981890fbe 0x1dec3c386931202) (w 0x216c2ad897f0f06 0x67c3e5829d0792 0x217c00d834d1042 0x6e1e386390636))) (q (q (w 0xef2074c5db10ad 0x313c48e834d0626 0x3a400d83c71042 0xf1c00d8c4f0ca2) (w 0x208400d87f70096 0x39c389404b878e 0xbec3288b4d0f4a 0x12c011894c81d3)) (q (w 0x6c3fb8287189e 0x217a00dc3c71042 0x216a00dc01b0636 0x6e3bc801b0ce6) (w 0x2152025c0d917ad 0x13344f941018036 0xef42eb88568313 0x1c520c9c101069a)))))) (q (q (q (q (q (w 0x2e20cbc77d08ca 0x313c579419f80e6 0x2f140cb8628843f 0x6c1e4885b01b2) (w 0x65e022884b078a 0x6c1e4804b10b5 0x12e0cb885f078a 0x1f415c815f174d)) (q (w 0x1742208606832f 0x8f40168c4f06a2 0x6c4fd81290272 0x192c1e388210202) (w 0x20bc4b8801908b2 0x2ea02ec7790096 0x1d9c5a680e902de 0xd343fb8c4f011a))) (q (q (w 0x2f3c4108101178a 0x1f7c42b85a50036 0x2d7a046c3c71802 0x1cc01681790476) (w 0x234157805d00f6 0xe5c1cd81971802 0x11bc1e3801907c6 0x20bc3bc845910ae)) (q (w 0x233c05c405d8096 0x25c41f183810146 0x6409f8459094e 0x23614987f70fbe) (w 0x25342a4855304f6 0x6c3bc86290c5a 0x260c3da804b105e 0x23205dc3c71042)))) (q (q (q (w 0x20843bc827b050e 0x236025882f078e 0x212c487805d120d 0x131c26684990a32) (w 0xbec5a08641107a 0x24444ef845909de 0x2ec3bd89010efa 0xf1c410810110ae)) (q (w 0x176025882f0ef2 0x1b7421485890a69 0x1744b183bd11be 0x2bfc4ef89a90666) (w 0xd3442b8bcf0b4a 0x1df43ab801b178a 0x240410687830eaa 0xf1c41080bb0ef6))) (q (q (w 0x2343da405d8202 0xf1c410805d053e 0x12f461683d880bb 0x28cc29684ef074a) (w 0xdc410e86210b86 0x133407384991096 0x2d04320883d098e 0x4045e2859b05f6)) (q (w 0x1df448883c71042 0x1e1c34a87830eaa 0x20bc3bc84590176 0x154c31c829d0096) (w 0x2bf2046c01b00ba 0x424328836f0b86 0x2341d681930666 0x1743e5829d0aa6))))) (q (q (q (q (w 0x6c5e2859b0c72 0x1d541e388210202 0x1a543bd89010f06 0x1de422c80bb0f0e) (w 0x64a02ec04b105e 0x212c3e583931606 0x152400b856d075a 0x24443aa890100ba)) (q (w 0x2ec3be87830ef6 0x40400d8bc50ef2 0x2084313804b105e 0x19a442f4017878e) (w 0x5e3bc80170037 0x216a025c06702c1 0x1b6a00bc0170792 0x1334350405d8992))) (q (q (w 0x2ee07c82dc811b 0x28ca073c66510bd 0x24a2074c5d109e6 0x446a41018ace) (w 0x156c4b6410980da 0x13540be81d48253 0x96a09fca5b007a 0x295a0b0c2fd157a)) (q (w 0x2944073416f8772 0x5f60ff880c81cf 0x84208fc4f1023d 0x120423e807b1162) (w 0x9142878b228327 0x209c4b587fc832f 0x5541c641d58f76 0x12ca108c85f03ff)))) (q (q (q (w 0x153c11f861303d6 0x1f2c02b81b90992 0x2d04103884b10aa 0x2444380876f10ba) (w 0x2aa4327879d0f42 0x208441e821110b2 0x19dc1e2885f02aa 0x6e42b181968373)) (q (w 0x135c06b88fa832f 0x18a447e86148373 0x1bec0318a6e83d7 0x242031c29505da) (w 0x974130828f0282 0x32c25786548423 0x1c3401785d31202 0x31246288a27039a))) (q (q (w 0xca412b82c7031a 0x5040ac895d01c6 0xbc52e8714847b 0x1b402e84710196) (w 0x1b0c11e825b0522 0x258c36886e50d76 0x84402086a50d42 0x1e6c53e86eb05da)) (q (w 0x24bc07188a9081a 0x24444ae86fd0652 0x1c5425884d280bb 0x24bc07188a9081a) (w 0x24444ae86fd0652 0x16ac2bd80168423 0x103453e86a50ec2 0xca449780e31152))))))))) (q (q (q (q (q (q (q (q (w 0x1824488895d0dfa 0x17633b882100ba 0x217a11ec02f0195 0x174027423f80ba) (w 0x214c5728848809f 0x17448882ed0cca 0x2ea4087404f809e 0x199411f428f83b2)) (q (w 0x30e06182ce847f 0x12c423581410589 0x28dc2bf80c28523 0x47441e40c38dfa) (w 0x148c2d280c2823b 0x30c14887148187 0x2f420686fd05da 0xbb45aa8641099a))) (q (q (w 0x8fc42d40bd9222 0xa5614787148187 0x6dc2578a8d14dd 0x1dec0878143126a) (w 0x1bf4232862d0e2a 0x76435286e50da2 0xbac5aa840d11e2 0x30c37886fb0c82)) (q (w 0xbb437589110cd6 0xc9405281768287 0x24dc1158a2706e2 0x1a0c369851d1042) (w 0x1e1c34a87830d26 0x1b4408785570c5a 0x97423789e90212 0x1a2c35e86a50dca)))) (q (q (q (w 0x190417586fd081a 0x1bc45aa88f103b2 0x1bac488866b0186 0x1c54087806305da) (w 0x42424b86d10962 0x1b9412e846f13d2 0x103434586bd0d4a 0xbb432082eb0dfa)) (q (w 0x30c37888f103b2 0x24443358b550dd6 0xb140fe81cc80c7 0x18c052c2ed059a) (w 0x1a9437286fd13d2 0x2d5420688f103b2 0x1bac06186f105d6 0x2444176866b0c82))) (q (q (w 0x18c05e85aa80c7 0x943b1846f092e 0x2d5420688f103b2 0x1bc4176864105d6) (w 0x1bac488866b0186 0x2134572884280c7 0xc9c0e6879a817b 0x50c063402f805e)) (q (w 0x10401780cb15ca 0xc4405e89e9014a 0x1b1c35e86e500c6 0xbac0ec868b0d4a) (w 0x30c37888f104ba 0x19ac5aa8641081a 0xbb431c80450cd2 0xbe37e86eb1222))))) (q (q (q (q (w 0x103437e82910529 0xbb432084cd16aa 0xa6408440639222 0x14031825b04c2) (w 0x1a9435086bd0dca 0x13341b688490d16 0x1bf437584ad15ca 0x2d542068abf13d2)) (q (w 0x8fc01786090c82 0x297205ec91105da 0x31e3cd892f047a 0xcec19e8a5d074d) (w 0x30640b58a568287 0x31c0a1836110a6 0x42423880610e2a 0x1a9436386bd0dca))) (q (q (w 0x98414c80eb0d16 0x1bac12b82c704b6 0x166c55f89e90dfa 0x19042638b55081a) (w 0xbb401786390c12 0x43406341779222 0x11c403087150196 0xbb43208b550dfa)) (q (w 0x2caa063c91113ba 0x56400081b78282 0x294063825d052e 0x1a9436186dd0da2) (w 0x1bf437589dd030e 0x19042068abf13d2 0x5dc4888b5505da 0x29402481b6839b)))) (q (q (q (w 0x1b44372871502b2 0x1a2c352828f0d8e 0x103455f89e90dfa 0x24445aa82ed0c82) (w 0x2940a086e08093 0x56602480e3058a 0x5dc0e68849000a 0xbb44f486410dfa)) (q (w 0x24440178609157e 0x50c16641b7817a 0x11c403080c70e2a 0x1bac002804904c2) (w 0xbb43208b550dfa 0x1b0c4ee887b017a 0x182442281870dba 0x244411f81b7005e))) (q (q (w 0x27a437e81588093 0x24441768641157e 0x2f4a05ec0c302ee 0x1bac06180bd052e) (w 0x19045aa840d157e 0x124237891105da 0x43c002885e817b 0x29425886d10e2a)) (q (w 0x103426686a50dca 0x27a455f864116aa 0x2444176802f0c12 0x216a002c0bd0dfa) (w 0x1b9408480a58532 0x98434586a50d7a 0x2f4266800504b6 0x2afc206804908de)))))) (q (q (q (q (q (w 0xbb45aa864113d2 0x8fc37e86eb1222 0x1b2024c859000b 0x1af4372814315ca) (w 0x147434386890d8e 0xb3c42a80410a3e 0x74453e87cb06ee 0x217c53882971796)) (q (w 0x8fc37e825710b6 0x12412d8005005e 0x98432080eb081a 0x5c2bd86eb05da) (w 0x29438a891116aa 0x1bac176825b047e 0xcf425880ca8083 0x74453e885f059e))) (q (q (w 0x1adc35e86c30d16 0x2d54206802f0dfa 0x2f648882ed0c82 0x10c05e80a500d9) (w 0x96c11f804108e2 0x984488864101d6 0x1e6a020c6eb05da 0x1bf438a86d90afe)) (q (w 0x125a021c91116aa 0x18c04640a58962 0x7641768641081a 0x18e020891116aa) (w 0x29c402184710149 0xa5c497825d05d6 0x1437e86eb0db2 0x7641768641081a)))) (q (q (q (w 0x10e020891116aa 0x9742388063092d 0xa3c38a81d90dd6 0xbb43208b55081a) (w 0x23617580411222 0x242024c6790091 0x7641768641081a 0x246020891116aa)) (q (w 0xb2c167833d0195 0x18c04880010282 0x7642bf85aa8003 0x1c5451e821080c7) (w 0x258c3b0874100c6 0x50407186a50d16 0x20a4194879b125e 0x1040ec80050dfa))) (q (q (w 0x2d541768641081a 0x16488823f0092 0x1bf434586c70001 0x1904206804103b2) (w 0x64888b5505da 0x40718a170599 0x190437e82c7031a 0x648882ed0092)) (q (w 0x95c50c80430119 0xbb402486410dd6 0x217c00080051222 0xf340944001805e) (w 0xb42748920800b 0x5ac60d8306805f 0xa5c4d3404187f2 0x66411640438002))))) (q (q (q (q (w 0x18e1cb84828093 0x295c046c39708f9 0x8240a981848123 0x2f608e8c1c814b) (w 0x6b40d7817b1735 0x27b43a640c386ea 0x2e2063c53f020a 0x4cc59182450206)) (q (w 0x1f45a980190572 0x32e00487ca8173 0x2c8c031c07d00c5 0x32e0c180ca81c7) (w 0x18e59184a100c5 0x3ae22a84d90a31 0x66a081c2270d05 0x874038855704da))) (q (q (w 0xde43e388091026 0x18b43c18693048e 0xc0440641058642 0x24043c58653020a) (w 0x2442f862d0ef6 0x13bc3c487f70196 0x129c09d89bb0022 0x4615b85010cf2)) (q (w 0xb2c16880e10215 0xb40a381c90b02 0x1e436386e50d4e 0x2dc351803506ae) (w 0x2d744558085123a 0x217c51289f10672 0x240437e84ad056e 0x259c08140e1916a)))) (q (q (q (w 0x1a34450872b0896 0xcfc15881690aae 0x20643e388091026 0x244448480e1102e) (w 0x24043c1876f0efa 0x217a070c62d0ef6 0x240412380e11396 0x241e2862d0ef6)) (q (w 0x19e43c487f70196 0x4ec00880eb0ce2 0xa6c05b4011894e 0x24d457d808510ba) (w 0x1df4484883d1096 0xadc42f862d0ef6 0x38c008813b0196 0xed2008c671094e))) (q (q (w 0x19ac00840b78e3e 0x32e2b382748023 0x20843e580ab10b9 0x1ed2055c7df0fee) (w 0xcb43ee40e18116 0x38e197808b1672 0x9f40eb86f703a5 0x40e23287dc81d7)) (q (w 0x21b2082cc530ed5 0x5c31e4047808e 0x42e07684968213 0xec1558a5b0d65) (w 0x164c07380468077 0x7d44b740478b86 0x17343b787550c22 0x7f40828c4a821f))))))) (q (q (q (q (q (q (w 0x43c3d081490332 0x2512082c51b0b9a 0x2522087c54b0b9a 0xffc341411d8a96) (w 0x18fc31e80ed039e 0x5140c881728253 0x25bc315861104d6 0x1e543a986910ede)) (q (w 0x179412181290f26 0x1ab436a88a10b9a 0x152c082810f022a 0x4144a38758820b) (w 0x4162a5811d12f2 0x1d5c29684270bc9 0x193c3cf879d0ea6 0x41428d85cd0eda))) (q (q (w 0x2d0c00e41058a96 0x2fe4458401d82ca 0xae450d410f8c8a 0x4a6173873c823b) (w 0x1cdc2ff8afb103d 0x2a6a0a0c08b0dee 0x2dd405a41438dee 0x93c00e40b58266)) (q (w 0x4ce2e888a0803b 0xf8a0a2c2af13f5 0x6b20acc39b089e 0x67a0b2c1ab03ca) (w 0xe5c0b28179119e 0xabc0ac802d0866 0x25c17c41598032 0xeec22983e082cb)))) (q (q (q (w 0x25615f809482e7 0x2520bbc0190351 0xadc1c2409580f6 0xcdc1f884bc82f3) (w 0x18603088be82f7 0x5520a7c20f029d 0x81445041838566 0xbcc42a41918726)) (q (w 0x67e336885c8337 0x1c1a0d4c24d1389 0x12cc25a810d0856 0x1ad4329864f040a) (w 0x247c0cb410d9202 0x132431c80aa832f 0x54c425824d0157 0x11bc33984a5032e))) (q (q (w 0x6ae332885f0c72 0x212c26489610f69 0x1e4c39887df01ea 0x212c26481ab183a) (w 0x1294339819702a6 0x19dc31c846f0cca 0x217c25d88208357 0x5f407a87b50cca)) (q (w 0x12940d58677101a 0x12940cb87df0cca 0x19cc31c846f0cca 0x12c34b87ee81eb) (w 0xcbc53b404b8992 0x12e02587af0f56 0x1f643d480e30fa9 0x1cb2025c4ad0096))))) (q (q (q (q (w 0x17a071c961021a 0x212a02fc5c302ce 0x12e332885f0096 0x9bc455805f05d1) (w 0x13c37a879d0fee 0x5540a9880d0436 0x11bc42f82390096 0x7fc3c8404b8cca)) (q (w 0x13c160879d15ae 0x199442f880d02fa 0x1f7c02584a908de 0x2b5c1c686b0809f) (w 0x2ac3c682c11202 0x13c0a9884b017a 0x199442f804b0952 0x19dc33987df08de))) (q (q (w 0x19940d4885e8097 0x20ba027c04b0ce6 0x60c124884b0336 0x12a43398859009e) (w 0x3d4237866510be 0x2574362404f8096 0x19c10c87310f26 0x212c3da87df0992)) (q (w 0x12c23786390306 0x1cc433f405f809e 0x11bc05e87930f6a 0x199c1c680e28157) (w 0x1f7c05583670f6a 0x12c134866510be 0x132422f805f009e 0x54c4e2404b9096)))) (q (q (q (w 0x217c237805f0096 0x2162025c6730cca 0x8c4052404f8ce6 0x17e332846f10be) (w 0x2ae2b2817b018d 0x2ac14488d90f4d 0x1e74535865309de 0x170c20186f50e1e)) (q (w 0x3d431c885f00be 0x86c0aa804f0ce6 0x11bc0a9880d0cca 0x208202fc7f71042) (w 0x17c00b8a5116e6 0x11bc42f8153101a 0xcb202fc6650ce6 0x212c3fb8c0f01c2))) (q (q (w 0x17e332885f00be 0x217c278824704ed 0x212c264804b0cca 0xfe01f82708157) (w 0x166c48080470149 0x4a40a8870d0362 0x1f2c02b828314d6 0x19cc42f86271042)) (q (w 0x11bc3328153101a 0x2ac0aa8ad70fee 0x13c02f84a9057a 0x12c122804b08de) (w 0x12e41e80478cee 0x3aa027ca410225 0x217c197884b08ca 0x17c26b804e80bf)))))) (q (q (q (q (q (w 0x199442f849b009f 0xb24126863280bf 0x1e72052c4d711ba 0x93440682bb047e) (w 0x17c3fb80a5071a 0x12c339866510be 0x27c0f9865080bf 0x12ac3fb87b5065e)) (q (w 0x126c339805f1362 0x199442f82f70096 0x17c17483be80bf 0x1fda02fc66510be) (w 0x12c24d805f009e 0x2154339866510be 0x4ac1b8404b9042 0xdac0838370809f))) (q (q (w 0x27e00189cc80bf 0x1d2052c16b1199 0x1d623e84810736 0x1c2055c5e30c41) (w 0x9c40b48acf11be 0x1bac488816113ba 0x22d448089f10efa 0x231205ec62d0ef6)) (q (w 0x18b43bd891b02d2 0x102c321877c818f 0x133c14982850c5a 0x38e00b88a881c3) (w 0x61a075c13102c9 0x47207ac19d0d52 0x1f603e8ba7061e 0x14841ff84290d39)))) (q (q (q (w 0x7f4083c5850b0e 0x1764450864f0ca2 0x11a438a410d8762 0x4760468c148227) (w 0xe7203ac08d00e9 0x127403d84870326 0x1bac524408d8052 0x4a6149862b0efa)) (q (w 0x1df43758a490b59 0x44c525413183b2 0x5462e589888227 0xd4a03ac4ed00e9) (w 0x54e589879d1222 0x233200ec24b0039 0x1f7a0aac4df0692 0x5543af41658096))) (q (q (w 0x6e4022824d15be 0x13145bc85b6808b 0x3344d583f709be 0x231c56f4045808a) (w 0x55624d8518819b 0x2bca0b5c20b1041 0x5ac08184f1034e 0x164081c3e51096)) (q (w 0x126c23e8483098e 0xe0c1fa88e110be 0x114190824d0fee 0x21744668677048e) (w 0xe6422d8154808b 0x179c263847d072e 0x4941aa885f0936 0x166c30b80390232))))) (q (q (q (q (w 0x16642cb85c3019a 0xc84126885d008a 0x19b446682d50cee 0x121424f81f88073) (w 0xe616b8038808b 0x1dcc066c49b0905 0xb44668b8b0106 0x11602284808107)) (q (w 0xe40228b170105 0x106c20885948107 0x40a022c0450106 0x19dc42f816b04c6) (w 0x217412386650b32 0x131c58b85931162 0x16401c824d0fee 0x27bc05d4083808a))) (q (q (w 0xe0c23e84a3169e 0xe412388cd0b32 0x1160b18083008a 0x67c31c867303cd) (w 0x163c4668387072e 0x6fc2744083808a 0x20c1c0888b008a 0x126c3ba4083919a)) (q (w 0x22641f7802d0177 0x23340df80830b22 0x2c5c1954045808a 0xe0c60d4083804e) (w 0x9c5664103919a 0x10dc28c41198936 0x5043d741258886 0x1e7c37687df165a)))) (q (q (q (w 0x13bc33b864f0472 0x217c092803d024e 0x217405d84790cca 0x29432480550386) (w 0x3ec03d80f705ba 0x1fdc08c805901f2 0x11412385c3049a 0x2cb43ef40558072)) (q (w 0x296362819f048e 0x1b14052827d0fbd 0x1e64123824d0fee 0x212c332885f09e2) (w 0x1142e18041014b 0x2ee466804180b2 0x3341cc81030059 0x15646680550176))) (q (q (w 0x121423e80f90721 0xe6430b85c08177 0x7b407e88d30176 0x91c02a858d05ba) (w 0x1560228039119a 0xb6c01c849b0105 0x13bc132408380aa 0x199442f80a517d6)) (q (w 0x1142e1824d0fee 0x19dc123885d04a6 0x22c424d848100b2 0x292041c59b0106) (w 0x170c02c847b11ba 0x179a052c083008a 0xb2442f898f0382 0x19dc42e84c70cca)))))))) (q (q (q (q (q (q (w 0x20c58b88b1014a 0x170c01c824d0b36 0xe602a82db008a 0xe0c24d80410905) (w 0x15416d80390b2e 0x67c023883d119a 0x20f4023819e8073 0xe0402882168083)) (q (w 0x9445fb85b909fa 0xe426b88dd04a6 0x104339866d0cca 0x19dc0a98820808b) (w 0x217c022884b01ce 0x91c332819f0ce6 0x5c0cf40458072 0x6d201cc039008a))) (q (q (w 0x19dc0254045855a 0xe61e18039033e 0x288a023c165033d 0x1c42025c6650072) (w 0x1f2c53587b50286 0x20340cf885f1042 0x12c15487f7057a 0x14642c86650072)) (q (w 0x21541b581f31451 0xb9c19487cb0456 0x208401c880d10b2 0x199442f80510e7e) (w 0xa0c4c54051833e 0x12c02888210f96 0x1fdc12289c48097 0xe4332885f0506)))) (q (q (q (w 0x2372028c8210f96 0x1561fd84d70c66 0x12e01c804b0936 0x2bcc3d286950341) (w 0x12c42582e70652 0x20340cf866510be 0x208442c80510072 0x17446c87a88097)) (q (w 0x2bcc3cf879d0dee 0x23ec06540519096 0x135c02989ef0e8e 0x144125849b07f6) (w 0x92c3fb821b04f6 0x2034023801d15ae 0x199442f819f0072 0x215200ec04b0936))) (q (q (w 0x1e7c39b882f168e 0x7ec425832915e6 0x12c00e86af1042 0x2034332885f0936) (w 0x740fd80550072 0x19cc025849b0072 0x2eca00ec6770082 0x7442d40398346)) (q (w 0x11e3fb82330083 0x2202025c56d0279 0x742bc4051803a 0x15600e87bc80a7) (w 0x21ca02ec01d0fcd 0x743ff4083803a 0x2ee00e886c814b 0x19ea066c01d1051))))) (q (q (q (q (w 0x7431a40e7803a 0x3ee00e82a681ef 0x24a07ec01d04f1 0x741454093803a) (w 0x7600e82c28207 0x10208cc4c11095 0x12640ed41259796 0x4f62af8172824f)) (q (w 0x5b204ac4a10129 0x156c00241418a9e 0x2e625380b8800b 0xba056c2a10159) (w 0x235c020402f8932 0x4fe155813e8287 0x24a0a9c4a102b1 0xdcc061409380a2))) (q (q (w 0x55614089f08187 0x212a0acc3f11095 0xfdc425416387f2 0x5ae26b884a82cb) (w 0x212a0b6c4d91095 0x1374425417389b6 0x5f627e884a82f7 0x212a0c1c5011095)) (q (w 0x35c425418789c2 0x34e069884a81af 0x212a0cbc3f31095 0x12fc425419b97da) (w 0x68625e884a833f 0x2a0d1c4c31095 0x1674082400b895a 0x4a62aa8128820b)))) (q (q (q (w 0x1462024c049045d 0x184a0d3c13902f6 0x2b1a0d4c611080e 0x6ae314877d1212) (w 0x24820d6c1f10071 0x19740cf41af8942 0x68a0d8ca43137e 0x1120dac1a11822)) (q (w 0xb84406404583fa 0x5b40bd802c836f 0x6e60cd819e82db 0x68a0dfc1730341) (w 0x5f40d041c181a6 0x73e2d38682839b 0x9cc0f1816d0341 0x5960b2859082db))) (q (q (w 0x3fc00781630345 0x2282007c0d304a6 0x74648082b11396 0x49c01680c309a9) (w 0x30e4dd81230242 0x4862c881590059 0x592091c4ef0341 0x174c09941278be2)) (q (w 0x5960b188cc8267 0x14bc296817102b9 0x5764f187b313c6 0x6409d80c30349) (w 0x30e25080950ace 0x66a0b8c1630b21 0x66e06981711422 0x3c40e9cab90909)))))) (q (q (q (q (w 0xb72078c1870e3a 0x1b20c3c1a311ca 0x103c0d0403f807e 0x1b624084850a1a) (w 0x68c0cf840f0a15 0x11a0edc06d13de 0x2ae40d04047848a 0x3459141e38a1a)) (q (w 0x2404579885e801b 0x79e197814883cb 0x1fea0f6c4f112e5 0x75440941f18e32) (w 0x7540a481f083ab 0x240445a82470436 0x217c08186310ef6 0x104023866f068a))) (q (q (w 0x65e0cb81cc83e3 0x2a8c6128b071025 0x7c20e6c4f115e6 0x2c1c41341f1848a) (w 0x217c0e6c1cd104a 0x2bca0fac77b1202 0x197c0f841fb942e 0x7fe2e18c4683fb)) (q (w 0x2c01b81c703f2 0x40c318877b1202 0x2ae407f81a1048e 0x12145c285150a1a) (w 0x104023800d0902 0x1c7403f80270052 0x9140fe86490b5e 0x217a005c4e70cbe)))) (q (q (q (w 0xd2c3bd890103da 0x1264006811c8053 0x11f2005c00b09ce 0x67a006c1b50362) (w 0x1b201bc1a31486 0xc54017406d89d6 0x25ac40c407f862e 0x2c03f81f0823b)) (q (w 0x36006848080ff 0xc240ac81b500d9 0x200a036ca4509d6 0x47641687c1023a) (w 0x1dec48088b515e6 0x11c081821b0c62 0x1b433783090082 0xc54017800b00fe))) (q (q (w 0x91432f800b062e 0x2c45fd400b868a 0x11241718802805f 0x184430a86030b92) (w 0x2645ca836905ea 0x24043c1876f005e 0x282023cbfb0ef6 0x1fec438808b18ba)) (w 0x36c7e30f72 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,229256563482677),(2,4464472393944639283225),(3,2804229396314603143186),(4,905329640121639065),(5,139102516674741),(6,8634067137175643177050),(7,581898316321025566623774482522),(8,7416460412427028340857),(11,15704498285),(13,1974398),(14,16107503721),(17,13909408017268712341533),(18,224855228514332),(20,628946084140091075089522434139),(21,8744797139563191902377),(23,58035154767076534594109502),(24,13503521126143666995231),(26,222656339492894),(27,1053963272305459290),(28,1148547113099444398),(29,7121289989798891954336),(31,6288230345423433221739562450223125),(32,120),(33,4612231011160864235561),(34,23576378033471526839533598),(35,1557195080217540866701657398501672312827125251252702126124),(36,115463631965586241928658984),(37,596756620140111435507130769561),(38,1297054836503805975),(39,6491084146278421344956000967557144),(40,16108011625),(41,131957033337000),(42,10201530392),(43,105564391481393),(46,12080578612),(47,11806208974138999439391),(48,25692477869176789232009237),(49,117111478722713),(50,37783396357874051482624025),(53,15385147569005946118168),(54,6288175921401219621537506271371370),(55,127007083389097),(56,544987237663047702),(57,959373384130699413),(58,9335025395928023793826),(59,127007083520181),(62,959372835650085017),(64,206718387560501),(65,16107110512),(70,626468692387831547679516893337),(72,990910679573143735),(73,1080990368633765910),(74,7859218305039585222809),(76,9371810780640545595444),(77,14094456518576549871798),(79,2804229396313126699027),(81,873797844385079445),(82,12214796342),(85,72846488553457669969150128),(86,84629271813875194875027476),(87,628931575259070999548867829786),(89,132506923180207),(90,65289152325561135817457800),(91,15053002574194771812418),(92,959377233696596121),(93,15704457322),(94,2576175541246725848071048314396694),(96,7084387462562756526136),(97,4685764041655915147538889065177241),(98,11363739314099469885459),(99,21104030033893178147398022843131478044),(100,57491017589530227767376192838092308498),(101,1058472919515340958),(102,12885884992),(103,122610312192148),(104,11437846119095173808280),(105,102814874558554),(106,206724293787769),(107,102815008776282),(108,126457259958377),(109,563016480049340469),(110,93091900179186579851739161),(111,2988723862498156314652),(112,4612231000716711829557),(113,1711496509650378805),(115,139654890127552),(116,38387859393794252613476408),(117,65289410719602951413031065),(119,114855775120615281863065665),(120,626468692129532094651376558170),(122,7748821341412801958693169382514718),(123,1144019870683168831),(125,11275214953),(126,13422698601),(128,1071983718397567145),(129,16107765865),(130,4686036011203685081191),(131,60149798141751235689260992635097923612),(132,208922913775708),(133,3431499767861029085228),(134,293364761637354265486074679933609449913528516161667100),(135,9335119983615833448601),(137,126034317165496074863132702),(139,1769956439361036347),(140,999920077112557658),(141,534977052211652088030097241057227310350364),(142,93701122830916600743526526),(143,4686036005154961711164),(144,8781713157801966272602),(145,120959835824218),(146,12215287865),(147,1062978720179544154),(148,36574175390349295756943389),(151,130303403532450),(152,62642384590057981552445966616199864357),(153,1765480880501809182),(154,70126220906305177406480579),(155,572023680713678942),(158,8892371093803075444872),(159,510089633608660625748821000328),(160,108203030283584166722723881),(161,8855301948775836131432),(162,65289410674559257953902740),(164,1720444884228071486),(165,229255087349827),(167,100067035119783),(168,111225344855154133039587375),(169,574468561166168297214259200153),(170,115463853326546462927396911),(172,129206375243866),(173,4382559268701691877777309921146697961510993950),(174,8053003010967138916664417909456914),(175,72846340749793457857699976),(176,14020912673427724607533),(177,129206240960602),(178,129206240895066),(180,563016479579676728),(181,14832803930),(182,71939757281747201427046490),(183,127007083520183),(184,1071986469458436186),(185,16980353114),(187,574474001110883036473429614745),(188,7859182273494592553113),(189,14832345178),(190,14966972506),(191,1720444884228038747),(193,14966579290),(194,14094177265709348806766),(195,586850076551958582461176430682),(196,1711436583984865309),(197,9298113881829974696000),(199,11363577186163292930067),(200,118488824206714809048744001),(201,626468692387845065625761702041),(202,102770796199776928974577734),(203,120960172187738),(204,1720444884227596335),(205,72846562344939210748944474),(206,1720444884227678255),(207,122060555894874),(208,122060556288090),(209,120959836307546),(210,905329639316201622),(211,8191327260606299578458),(212,13577312605488242335792),(213,544992735221391437),(214,9408897951063155916969),(215,990909029768831129),(218,990902981179383898),(219,102258943959093),(220,8191345267310241005658),(221,4464580473188065386516),(222,93696437038099775996993558),(223,139103120736346),(224,990902981246558298),(226,1071986469458370723),(229,2089024),(230,115461271264300345173467227),(231,14499703854018851078172),(232,15238776085762711937070),(233,990909029634605204),(234,93700606322082536876081264),(235,126941897095516477280682037),(237,8117526771864855314522),(238,864788446912536744),(239,102266125508775),(241,990911228456509530),(242,227066197532734),(243,14093884491596361637943),(245,4464621031976212234288),(246,115461271264300344905031771),(247,116556621914203),(249,139654083764327),(250,113950630525660810484072539),(251,70126220802706440843501704),(253,1720480623255085147),(255,1720514711672799414),(258,210015244501039),(259,1711436585461522509),(262,1720444883556638767),(265,117111478853819),(266,1080992568865448047),(269,1144019870952112191),(271,1720480622986649691),(272,111225861386504544165683241),(273,9298023806544864845878),(274,7707630123939681408462028938928172),(276,111225344864161332294328365),(282,1720444882751332411),(283,105565331071033),(298,9371810782835945480253),(300,111228259710937055728861288),(303,1720444884227727407),(307,841897152841763201380898062356),(319,2089050),(326,100065759666233),(327,4021836106215918444572),(338,1032282),(344,227057674657871),(346,544987237663162424),(361,15386372543156184432658),(370,1139541563380555949),(372,1080956278068961333),(376,139102718173332),(385,1085478024403820697),(386,126941897095547263807635509),(393,210015244263455),(398,14228742341),(399,3858494480456976601921934945988250538143498258),(401,1589306),(410,139102516355220),(415,1720444884227645487),(416,14094708658021329199135),(419,69787045954238449462639976368631619628),(421,1693459025222631545),(423,1711498163415105661),(430,500952138589626941808801810717314870657052),(431,131957302050973),(434,210015244656719),(443,1085496718316200105),(447,12027736557651680100423),(455,12544348966810664149065),(457,1720444882751332383),(458,126941897095547263807578165),(463,115463853326546462927396895),(465,4612231011162609066013),(468,14094609578830063738908),(472,1720563082667376671),(473,69825901248591),(479,1499194),(480,475190),(538,8560293671679284551816),(542,139654084771951),(550,810731503931039785),(561,1531274456545533971),(582,13624737991),(625,66527030845496),(645,14967021764),(658,14056842373115293614154),(681,126455112474729),(684,13909417057456738754619),(692,11363739314099805511700),(767,1396185707835744281),(832,216058464321554),(833,216059135492124),(837,220457182003228),(838,224855362748446),(839,66498779274552056322916405),(840,3449209),(842,3547457),(845,3252489),(848,217708402933788),(850,222656205258780),(852,213860246470686),(860,2367765),(864,3514649),(879,1085496718383702182),(883,167680758104094),(885,3416373),(891,3449143),(895,105565196853305),(896,3416411),(906,27985199186),(910,1139539913106489500),(912,3481929),(914,3219787),(922,1720480622986649694),(924,3219805),(925,3219821),(934,9298240007917838893258),(938,3481959),(939,3416427),(941,3481963),(946,3187055),(948,33854018603831621241389086),(951,3481969),(959,4612231013362907709496),(967,563016481123041336),(968,14094177265709348806750),(994,139653682085999),(1064,1765463286167887918),(1096,1693419987928932408),(1101,544992736093814840),(1102,4612100382582213353492),(1104,215509513912350),(1108,1711436585125814325),(1110,1612349146718330947),(1112,139104127639708),(1113,1531270607113986073),(1114,3383607),(1115,3088695),(1117,158883859677202),(1121,1765463285496799278),(1122,2878034374362090684444),(1128,139101912670395),(1139,132507192058014),(1141,72846562344937562890952873),(1151,4464607518978239905862),(1152,3383679),(1153,1697926885889548347),(1154,207266465562686),(1156,3416405),(1157,25703686200),(1158,27918278712),(1160,3416445),(1165,227057674633295),(1169,4686017992406457630776),(1170,19647332235249631598346276),(1177,11806407135271785529389),(1178,3383639),(1184,4464580486933705687060),(1188,25703686248),(1196,121510263562434),(1198,1711436584052072501),(1201,213310356422684),(1202,1071983718397690025),(1203,1711554783766814749),(1204,11806208973589176557600),(1209,115461271264300344905031774),(1211,102770500966292360578662429),(1212,1720444884228071518),(1213,186923151433796),(1216,3088727),(1222,1531958),(1225,7859141737248246145160),(1227,1540282755714572313),(1236,1720444884026400827),(1238,11437274093764252966934),(1241,93698835407597418945372182),(1243,36574175502958530512158776),(1244,111225344855152482161532969),(1248,7084401006900703273116),(1249,11437274092115052650534),(1251,8633941019887496151101),(1253,210015244181535),(1255,1085498367583789254),(1259,1085498367852257482),(1262,1711436583582212125),(1263,1720444883825385566),(1266,138554573168797),(1271,98966449619093),(1272,14094708658021329199151),(1274,132507057873052),(1275,132507192090782),(1287,1711473424000327772),(1291,105565599555647),(1296,206716306628649),(1303,96718530190178667869995049),(1308,109962438058089),(1312,120960776314901),(1316,11363577191111296720925),(1323,1589431),(1336,4132561623149539852316),(1337,1148547113099509926),(1349,130857454583910),(1355,131407411994782),(1356,111225344864161332294426697),(1357,11437553315291949621273),(1359,92367097372725),(1361,1720444882952659003),(1362,1720506457818644542),(1372,13624737989),(1373,990910679573160136),(1375,1711436585461260333),(1376,1711436585461309485),(1377,1711436584052023325),(1396,11363464596172608692259),(1400,27985199189),(1401,210015244476478),(1405,188025011920918),(1407,1720444883825385534),(1408,210015244574799),(1412,1062978720179380399),(1414,1720444884026400799),(1416,66527433605202),(1417,210015244632155),(1425,1589429),(1431,206716307120201),(1435,1711436585125814331),(1445,11806407135271382786080),(1452,878304192523108507),(1453,810737553594581141),(1454,11437553315291949621286),(1457,1080994766009639021),(1460,68623971425746554798507030023783464990),(1464,70126220762172394527023240),(1481,572023679236948024),(1484,11363487116369768685587),(1489,945824577541351404649922805790),(1501,3431499767861364490268),(1502,1139540462862434491),(1506,15705358435),(1524,138554573144173),(1528,15385719596536963793082),(1533,13872816334623797616744),(1536,105565196886077),(1539,8707921675710759395486),(1540,6641390883016561614904),(1542,1711499815500619836),(1568,1720477320760508481),(1570,1720477324451766382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x27bc34781e30901 0xbc1908099030e 0xd7c2cd8125008e 0x1b40ed85bd0392) (w 0x40c5fd877b116a 0x20e404581bc808f 0x11c3ed87f10f62 0x40c5fd877b116a)) (q (w 0x27bc0cf40479042 0x11c10d802e80ff 0x40c00584e70c92 0x139c0ed88d0805f) (w 0x7540a4806c808f 0xbc023821b023a 0x2fec3bd8901116a 0x142a017c00b0206))) (q (q (w 0x67a036c19f006e 0x34c55c80998a16 0x3c40d040a18382 0x4743c884ef033e) (w 0x2404273871d0142 0x494316877b116a 0x74a017c02f0016 0x67c050c1a113de)) (q (w 0x11c08e879109de 0x22d448084e7005e 0x2c092862d0ef6 0xbc10f885e805f) (w 0x494316877b1202 0xbe33780410016 0x11f417889ef006d 0x2c014803789ce)))) (q (q (q (w 0x1d2014c02f0932 0x9e38e8253004e 0x3e41858b5b00e9 0x3442408027804e) (w 0xa4017849909ce 0x2c1a5877b116a 0x9c0db825c8053 0x52405d82f100b2)) (q (w 0x1bd437b86eb0f3e 0x15424c84e70bfe 0x3dc42f808300ba 0x49401480cd014a) (w 0x9e337802f0016 0x2ae40d084ef12e5 0x127427381ed08fa 0x1dec480885f004e))) (q (q (w 0x2c09281030c56 0x94c03983348053 0xbe24e84e70326 0x13bc5798abb0341) (w 0x139c017821b0f22 0x24040148027093a 0x2c092862b0ef6 0x29040dd402f8206)) (q (w 0x139c046871d05be 0x1ae401f4047893a 0x25a40dd80e5009a 0x86c40c89ad05c2) (w 0x1fac4168803008e 0x1e1c45a8695005e 0x11bc081862b0ef6 0x9c04e800b024a))))) (q (q (q (q (w 0x2ae42cb40298052 0xfe18c81e1005f 0xfa014c0290081 0xa201fc71d1162) (w 0x84c23e40298cde 0xa4013849d09ce 0x3448581cc808f 0x2c09284e7008e)) (q (w 0x1f7a006c027093a 0x43c5de40478016 0x5dc00e4055835e 0x27040dd854900a2) (w 0x1c740f4807305be 0x16403d802d072e 0x2c19a81af08fa 0x11c02a849d09ce))) (q (q (w 0x2c09284e7001a 0x217c0148027093a 0x3632f866f0082 0x10f45894027849a) (w 0x284036402990be 0x11e273800b0a1a 0x15608181f50c51 0xda023c027008e)) (q (w 0x1dec48080470052 0xa6081800b0c52 0xde0da80cf0341 0xdc55c80f10131) (w 0x2ae40d1403789ce 0x11e07c80f3090a 0xbc242850b00fd 0x11c18c88b103c2)))) (q (q (q (w 0xbe273800b006e 0x18a43bd890103f5 0x9c014802f0206 0xfc02a402990be) (w 0x1ec55c8027036a 0x139c005833508fa 0x2e0208029093a 0x3400584990121)) (q (w 0x2e32f866f09ce 0x360cd80d713ed 0xe001837d0191 0x9e02d8087014d) (w 0x8744808aa50c41 0xb8412d89250dd2 0x79c3fb40298652 0x208442b885f10b2))) (q (q (w 0x4a411488c4805f 0x2a6418982b104be 0x20bc42c883d087a 0x1e0c3b7882110ae) (w 0x1f7c42f877b1202 0x91c02081030c52 0x2c41e40378016 0x240450b8148807f)) (q (w 0x10406a885f0ef6 0x46a01bc03710b2 0x11e4bb848f032a 0x6e201bc03710ad) (w 0x5cc0df816304a6 0x3e09c800e80ab 0x1c202dc8b10241 0x1ed202ec4f9011e)))))) (q (q (q (q (q (w 0x16c18685ff001e 0x1fdc57982e502e6 0x1dec45a89010b86 0x11c4d9400f8c52) (w 0x20bc3fb8aa3050e 0x3c1898133101a 0x1c843be89090ba2 0x1dec45a89010f06)) (q (w 0x3e31487870d2a 0x14a023c4f91881 0x215454585470302 0x16c24681be80b7) (w 0x9344068aa309de 0x1dec480800f15e6 0x17342e181030c52 0x2c01b8859107a))) (q (q (w 0x5642c58bbc801f 0x17c401e80d70232 0x37c30940378be6 0x20bc4828b2e80db) (w 0xf2007c859001e 0x17c401b80718306 0xca41e040378be6 0x3e410800f065e)) (q (w 0x217a039c2871385 0x5942cc400f801e 0x60c0be803d0386 0xde0b98055006e) (w 0x962007c00f0081 0x2404017806f003a 0x18b43c1877b0ede 0x10442c843d0dfe)))) (q (q (q (w 0x44c1b48ae8805f 0x52447f852f0dfe 0x21543ef8151161a 0x2404308882110ae) (w 0x1dec375876f0eaa 0x2164314877d0f06 0x217c10a8051178a 0x2312017c02f0082)) (q (w 0x2c34158825f1492 0x215c21e85a10b3e 0x1dec480877d0dd6 0x208442c80410c5a) (w 0x1043ef86ff107a 0x91c005800f005e 0x25240a4402f90be 0x1fda02ac857142e))) (q (q (w 0x18b403ac28700de 0x20344d4879f0d22 0x15400e8821087a 0x104017800f10b2) (w 0x204c481862880f7 0x8540288055104e 0x217c017807b0082 0x1a3400180b6805f)) (q (w 0x1c04480839315e6 0x13c43be877b056a 0x117437f80370c5a 0x174c123803f10aa) (w 0x3c1e285cd0ba2 0xe42c82c7005e 0x63c231840d0261 0x292428f835d0d02))))) (q (q (q (q (w 0xac412f88a11622 0x1df4375890908ba 0x1dec4808b0d0ede 0x18b43c18755115a) (w 0x102c206897a80ab 0x14402a885480f7 0x1dec4808b13006e 0x91c3ef86ff0c5a)) (q (w 0x18e442c8003007e 0xe410802f0af6 0x102017c1a900d9 0x51c0ba40038006) (w 0x4043fb80730e2a 0x6ac0f589b900ae 0x215422e882100f6 0x1e0c3b7877d1212))) (q (q (w 0xde314877b116a 0x4043fb828702b5 0xdc08b8a2f0f96 0x1df43c389090d2a) (w 0x1b5c42a88210c52 0x1341b74035806a 0x1a5424a89770bfe 0xdfc48488b5126a)) (q (w 0x138c3be877b0f0e 0x4043fb82870c5a 0x1c7c01a801d0c1a 0x4cc354868d0d92) (w 0x20842e183c5008e 0x174c2e8880d142e 0xd642a845d10b2 0x7414381010fed)))) (q (q (q (w 0x1e7c34886290c5a 0x20f40f98855006a 0x3c00585c31042 0x1d400e400b8006) (w 0x1a44314862d00a2 0x208450b86510f3e 0x104001800f0016 0x67a001c66f10be)) (q (w 0x2c4a005c0d70306 0x197c001400f8f8a 0xd60a582d28007 0x22ea001c6710005) (w 0x2b4054812d0112 0x11343e540138026 0xfe0b88b22806f 0x11e0bc814d025d))) (q (q (w 0x1fda003c09f000d 0xc42e404d96ba 0x15a41c5801280ab 0x19c459845d0762) (w 0xe8c3e587b5105e 0x24043be86eb1212 0x1e14360877b126a 0xdc42e8a390c52)) (q (w 0x38c42e40138006 0x244401bc0031042 0x1f7c37f862d0efa 0x178c0b789ce80af) (w 0x3840ab8a7080cf 0x1f2c3da88a901ba 0x15ec30480670026 0x1bac1bb805513ba))))))) (q (q (q (q (q (q (w 0x1bfc316877d1222 0x20f402b87df10be 0x2f2009c6790082 0x1ed43fb845d0116) (w 0x20f402a885f024a 0x19a402080130fbe 0x258c08681088027 0x240449a82b10d06)) (q (w 0xbfc488875700d6 0x1e3c3be877b05fa 0x217c22e81690c5a 0x4c04e860910ae) (w 0x15e02a80170fbe 0x15c036c6790dfd 0x1ce0b88a5680af 0xee418e89d70741))) (q (q (w 0x178c00c830307c6 0x116400984a70abe 0x19e41ca88208027 0x1f2c3fb8a210d22) (w 0x15c033801310be 0xefa009c0550fbe 0x1d63be80678002 0x15c1bb8a390c5e)) (q (w 0x4c02a87df00da 0x24041d880c68027 0x15e316877b126a 0x259c0b081551189) (w 0x1bac48088b50562 0x1df43bd89091222 0x1fdc0b4805d0c5a 0x1b402a801310be)))) (q (q (q (w 0x72a009c83d0fbe 0x1f7c13f84c901b6 0x10441e801300aa 0x17622e8b108027) (w 0x99a003c161000d 0x58401280610e36 0x147428f806d02d2 0x242448886eb00ba)) (q (w 0x117431483a30efa 0xc1e2885d10aa 0x147428f8006804b 0x244437588b315e2) (w 0x1943be81691212 0x21743da80810532 0x2032003c00308ba 0xdc08c8419001a))) (q (q (w 0xe84488800100d6 0xedc3be867912b2 0x18b41f18439086a 0x1b400c83030096) (w 0x1824003809d094e 0x11641e2885d10aa 0x1f7c01285530a92 0xd1a003c0030026)) (q (w 0x19e441086ff02c2 0x215422e83b3071e 0x1bac48889090d22 0x217441786290efa) (w 0x217c003800301b2 0x20f433480130fbe 0x1344034889c800f 0x1c020400d85fe))))) (q (q (q (q (w 0x4940378a9e800f 0x217403a862c8027 0x1a0c0e840258006 0x240455f8207067e) (w 0x21743be877b1222 0x1fdc006862d0006 0x217442c885f004a 0xc3ef80070026)) (q (w 0x15c19f898c801b 0x20343bd890108ba 0x1df44888abf0002 0x20bc1d18859165e) (w 0xc42e80070206 0x9642f800d0fbe 0x2034012824d0249 0x2164597877d0002))) (q (q (w 0x1c006885d105e 0xea006c0030fbe 0xf409f802d01f2 0xe241ed845108aa) (w 0x11740498941074a 0x640a2808500b2 0x129c09d80eb034a 0x49454f82990f6a)) (q (w 0x1c00680510fbe 0xcc0cc802e804b 0xb40e88342805b 0x1a0c32781150e0a) (w 0x2afc10381f31246 0x1dbc480800113ba 0x216442f88551222 0x1df43c1877b10ba)))) (q (q (q (w 0xd9c1e280250c56 0x1c00680510fbe 0xebc29940258006 0x9a016c6510402) (w 0xf2c0a080150502 0x230c42888c502ba 0x1b341d4802d0686 0x1a0c08a869b0e12)) (q (w 0x194435086a50d16 0x24043608abf040e 0x244400087210eaa 0x1df43c1877b0f0a) (w 0x2cbc0f981370746 0x20bc42c885f10aa 0x34028802510ba 0xc1b380070fbe))) (q (q (w 0xd94112400d8cd6 0x24040eb8abf040e 0x1df43bd86911222 0xc410885910ba) (w 0x132406d40158c5a 0x208442e8015054a 0x343ef86ff0006 0x1e020883d000e)) (q (w 0x2632006c67910b1 0x20340068821072a 0x1f2c31580430d22 0x2da200ac00310ba) (w 0x1e3408f87650062 0x16ac0c484cd0eba 0x96278846514e2 0x9040148b091019)))))) (q (q (q (q (q (w 0x20843e581c902ae 0x14944ae40278156 0x9c012840d0802 0x19e422c88211802) (w 0x152451c846509e2 0x166c00b857b002a 0xc42c885d0a4e 0x34600878e802b)) (q (w 0x1f7c42e885f002a 0x8143b440158006 0x13c4589891b0762 0x9649a890108ca) (w 0x7dc04b81530079 0x2540d280190186 0x1cd2013c007057e 0x2444480803706ee))) (q (q (w 0x13c4316877d0ef6 0x5442f800d10b2 0x246c46240158fbe 0xa649a89010762) (w 0x2c240e280710371 0xb62f1812702e2 0x116431080b303b9 0xbe2f185930abe)) (q (w 0x2c018c127180d 0x4016880c8067 0x1e3c3be859b002e 0x1f7c003816b0c5a) (w 0x2164001885d1802 0x263200ac015001a 0x112c11086a9073e 0x169c4b186830e52)))) (q (q (q (w 0x194c0888afa805b 0x112c4db813309ea 0x1dfc26586830e52 0x1dbc07483c5005a) (w 0x24d445a89010f06 0x244455f81890ef6 0x1f2c406862b0efa 0x1f7c07d82e900aa)) (q (w 0x265a016c0150c12 0x1fdc316898109e2 0x159c01387b500de 0x73c0c84027805a) (w 0x62455f863f06ca 0x1df43bd89111202 0x543ef862d09e2 0x1540138c011042))) (q (q (w 0x169c265877e804f 0x13c41028028805b 0x6243bd890108ca 0x18ac3be8911157e) (w 0x40c02a802d0fbe 0x9e00a8609004e 0xbfc5dd843d136d 0x11bc5f48c0d0212)) (q (w 0x244455f8609000e 0xc07d862b0efa 0x182417483228053 0x27940e18b588077) (w 0x2a5c01e85910b32 0x65c0d081a30306 0x5ac014803b02c6 0x9c00a86090fbe))))) (q (q (q (q (w 0xa60018055000e 0x174402483410dcd 0x42c606403b8ba6 0x1df42028911157e) (w 0x2fa4315877f136e 0x26a024c0030c12 0x2afc022404b8122 0x1d5c2c185870a46)) (q (w 0xf94316877d1222 0x13e402582c70342 0x25e40a4836509de 0x126442b8be902d6) (w 0x182421e804901fa 0x1f7c00a802700aa 0x242c001800708de 0x26dc01d8614808b))) (q (q (w 0xbfc1268bbb0fee 0x166c3bf88a90c7e 0x2afc406800b0062 0x43b78901116a) (w 0x1df43c1877b1222 0x543ef846f0c56 0x5ac014818d00aa 0xc60228007004e)) (q (w 0x182c01980911889 0x3f424c816b0b36 0xee60480548067 0x1c0b5800b0195) (w 0xec3ce80328017 0x3f4005880d0002 0x1f7c00380450062 0xa402a8027002a)))) (q (q (q (w 0xd540d6400b90be 0xda00ac5670196 0x1f7c48689110cd6 0x2c2401c40278016) (w 0x18fc517859b0642 0x1e1c40689110d2a 0x1f2c31580430efa 0x19a442c885d01f6)) (q (w 0x1fda014c0031042 0x16c190816704de 0x2c24246803914e6 0x20342cd8b63002a) (w 0x244400088b50c7e 0x1f7c293877d0ef6 0x19ac60085ef0cd2 0xa4316800310ba))) (q (q (w 0x1f7c013866b1802 0x2e001885d0016 0x134c09580c5063d 0x16ac0108b4b03b2) (w 0x1c9439c873b0d92 0xc4c10688a10d52 0x24d434a83051602 0x1dec3c386911202)) (q (w 0x103400087010dd6 0x18b4488895d1152 0x21543ef800708de 0x217442f86090016) (w 0xc2bd86791042 0x860b581a0802b 0x48a00ac0151219 0x3c4ef83e502d6)))))))) (q (q (q (q (q (q (w 0x1e343ad89010b06 0x215c00b80370f2a 0x19e400a87c5178a 0x1f7c42e800710be) (w 0x19a4001800b10aa 0x5fc0b28020801f 0x215c3be8001101a 0x240432784ef020a)) (q (w 0x7cc42e88910ef6 0xc42a885910be 0x1f7c005800f000e 0x13a00ac66b000f) (w 0xa3c5cc822b00be 0x119444d825b006a 0x544108c011152 0x624350868b0d9a))) (q (q (w 0x2afc003827f005a 0x1e1c48886eb0d2a 0x216402888910efa 0x21743ef8855001e) (w 0x16fa003c0030016 0xc073400b8006 0x86001874c801f 0x88a013c00317e1)) (q (w 0xc0c540298006 0x1b400380408007 0x19c02a402d8082 0xb402886290efa) (w 0x1df4000880c8063 0xc43ef40018c52 0xc409280068063 0x13e419e86528063)))) (q (q (q (w 0x1dfc20480048067 0x2002c5a70892 0x4c126802d0206 0x1f7c00a81250062) (w 0x1a000c04100aa 0x602080010dfe 0x914000400784ae 0x562688ac28027)) (q (w 0xb631688b71535 0x1fdc19c89230019 0x4c42a885f101a 0x8e1948022801b) (w 0x2bfc499840d14e1 0x240434a8a0f166e 0x1dec3c380231222 0x285c40688210efa))) (q (q (w 0x215450b89230c5a 0x3602a885f001a 0xa011c0170181 0x19a40064031966e) (w 0x36335800c806b 0x14401bc0130285 0x283a006c035001a 0xd63be891103de)) (q (w 0x41a006c00d00a9 0x31c10285db0366 0xbbc40e803308ba 0x1d5c488880d166e) (w 0x18b43be877b1202 0x202201cc78f01da 0xc2648849046a 0x126409a8b228077))))) (q (q (q (q (w 0x23ac01e40438abe 0x10c006403d91ce 0x1b7a021c00108b2 0x8ec2f1859303be) (w 0x1164006855f0156 0xf405180b4808b 0xc0c5b8813d0772 0x157c25382b90032)) (q (w 0x47201ec00108b2 0x1dec45a80130072 0x12633c80430c5a 0x12400184c901dd) (w 0x1df44e38911141e 0xf4001c62d0f1e 0x19e40068045002e 0x272c5d1403d8086))) (q (q (w 0xa445a826f0406 0x18b43c781850ef6 0x149c2bd801b1216 0x4c10d8609001a) (w 0x11601e859b0cf2 0x57c1f184190015 0x116425382b90032 0x166c02280030002)) (q (w 0x19e4006855f007a 0xe412a40038086 0x1df44e389110c7a 0x1e32005c62d0f1e) (w 0x7bc507801983ca 0x2e00b800a8073 0x10c009821b0072 0x3433c8003005e)))) (q (q (q (w 0x20340188a0e8007 0x2ba00bc911002e 0x240407f8791017e 0x1e3c3bd82df0052) (w 0x69c0bd84ef0c5a 0x27d403c81390b36 0x6431e402f8002 0x166c10d802f03de)) (q (w 0x10c00184a70016 0x2e22c86790026 0x2444480803b0c79 0x2c316877d0ef6) (w 0xc2cd80430cf2 0x9bc0b386de8017 0x1e3c014821b0abe 0x18b43bd88b50026))) (q (q (w 0x19e4001859b001a 0x271c00b80488033 0x1df4488863d0032 0x166c005862d0f1e) (w 0x19a433c80430006 0x22d4026880c8007 0x2e00e862b0ef6 0x217c3fb802d0f69)) (q (w 0x40098011101a 0x17bc03b89648023 0x19ac00840178002 0x6600e81428023) (w 0x3e0018011001d 0xc00880170031 0x5e009800f001a 0x1df2014c0350c59)))))) (q (q (q (q (q (w 0x4405c834b004e 0x400980170006 0x4c00180110032 0x44007827f0052) (w 0x27c41a08ba28007 0xfc000400f8672 0x5e0a785468023 0x24043c884ef02d9)) (q (w 0x158400d862d0ef6 0x342f1800306ee 0x178c03940198cf2 0x164c2468017001a) (w 0x6400185e30b22 0x1df4488834f001a 0xc00c8a390c56 0x7fc00840178cf2))) (q (q (w 0x40c315877b1202 0x4c13f80170006 0x3e00787fc8023 0x3c1b280f51079) (w 0x217c45a89010066 0xac00cc013101a 0x1dec2bd800d0a4e 0x18ac3be89110022)) (q (w 0x9fc00b80030206 0x59c00540278002 0x170c010848d0a8a 0x15ec293800f0c1e) (w 0x22d448087830ede 0x3b45dd80530ef6 0x2034177810b07fa 0x18fc006801308de)))) (q (q (q (w 0x442cd863d004e 0x40c315877d1222 0x1f02005c0170006 0x21dc41c87d3000a) (w 0x2034177810b0016 0xb7c31e846f008e 0x2444008859b0c7e 0xc081862b0efa)) (q (w 0x4013827f002e 0x15ec00685270032 0x18ac3bd877d1222 0x9fc00b80030206) (w 0x5c0018103006e 0x342938024800b 0x20342ac800e8017 0x15ec006852710be))) (q (q (w 0x1dec45a8901000a 0xc33c81030c56 0x2e4a007c66b0026 0x341bb801b0436) (w 0x15ec005400d8cd2 0x28e4315877b0c12 0x3c0018005001a 0xda002c66910be)) (q (w 0xc0028103001e 0x19e4005c023000b 0x2404009809a801b 0xc081862b0ef6) (w 0x2c335800d000a 0xa843e5400380aa 0x19e411b40058f6a 0x2162005c0030026))))) (q (q (q (w 0x2444158803301ea 0x1f4000400d9202 0x3e0098003051a 0x1a0c37c81d10545) (w 0x20f410380150d4a 0x244442c8ac1033a 0x3543be877b1202 0xc406885f000e)) (q (w 0x27400480550016 0x4007818d06ce 0x1e0018013051a 0x264a004c0630001) (w 0x2400f80010276 0x14003800304f6 0x152002c0070006 0x18a43bd877d001a))) (q (w 0x203441e801d10be 0x1600280070016 0x14003c013046d 0xc003866b0006) (w 0x208001048e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h44 h50 h58 h59 h61 h64 h89 h107 h112 h114 h122 h123 h125 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u48 := (R u112 Z2435 112)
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
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4075,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1127 7),(R u6 Z1915 6),Z2855⟩,⟨(R Z468 u66 66),Z1379,(R (R Z2166 u105 105) u122 122),Z3319⟩,⟨Z686,Z1508,(R u112 Z2412 112),Z3596⟩,⟨Z933,(R u65 Z1670 65),Z2713,Z3861⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z4095 u50 50) u114 114),(R u6 Z261 6),(R u6 Z261 6)⟩,Z1170,(R u7 Z1962 7),Z2908⟩,⟨Z529,Z1395,Z2264,Z3375⟩,⟨(R u71 Z729 71),Z1534,(R u57 Z2505 57),Z3656⟩,⟨Z985,(R (R Z1744 u66 66) u114 114),Z2757,Z3884⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4118,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1210 u72 72),(R u71 Z2003 71),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z586,Z1421,(R Z2326 u125 125),Z3437⟩,⟨(R u1 Z798 1),Z1553,(R (R Z2642 u113 113) u123 123),Z3746⟩,⟨Z1043,(R (R Z1797 u67 67) u107 107),(R Z2805 u114 114),Z4031⟩⟩,⟨⟨⟨Z431,Z4153,Z431,Z431⟩,(R (R Z1294 u25 25) u58 58),(R u57 Z2072 57),(R u128 Z3294 128)⟩,⟨(R u6 Z641 6),Z1482,Z2361,Z3521⟩,⟨(R (R Z894 u66 66) u114 114),Z1584,Z2680,Z3816⟩,⟨(R u70 Z1091 70),Z1850,Z2829,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4079,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1142 71),(R u6 Z1923 6),Z2859⟩,⟨(R u43 Z478 43),Z1383,(R u43 Z2181 43),Z3325⟩,⟨(R u7 Z695 7),Z1514,Z2424,Z3611⟩,⟨(R Z947 u67 67),Z1693,(R Z2726 u61 61),Z3866⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4099,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1178,(R u7 Z1973 7),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R Z551 u44 44),Z1405,(R u112 Z2268 112),Z3382⟩,⟨Z739,Z1538,Z2607,Z3690⟩,⟨Z1000,Z1749,Z2768,Z4016⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4122,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u121 (R u89 Z1251 89) 121),Z2023,(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z601 u5 5),(R Z1449 u25 25),Z2335,Z3469⟩,⟨(R u1 Z811 1),Z1563,Z2647,Z3757⟩,⟨Z1057,(R Z1823 u44 44),Z2809,Z4035⟩⟩,⟨⟨⟨Z440,Z4157,Z440,Z440⟩,Z1322,(R u57 (R u43 Z2080 43) 57),(R u128 (R u112 Z3298 112) 128)⟩,⟨(R u6 Z650 6),Z1486,(R u112 Z2368 112),Z3563⟩,⟨Z902,Z1589,Z2690,Z3824⟩,⟨(R u70 Z1100 70),(R Z1875 u5 5),Z2837,Z4061⟩⟩⟩,⟨⟨⟨⟨Z141,Z4085,Z141,Z141⟩,(R u71 Z1150 71),(R u70 Z1940 70),(R Z2881 u64 64)⟩,⟨(R Z495 u3 3),Z1387,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3333⟩,⟨(R u7 Z703 7),Z1519,(R u128 (R u112 Z2473 112) 128),Z3616⟩,⟨Z956,(R (R Z1716 u2 2) u50 50),(R (R Z2747 u113 113) u125 125),Z3875⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4108,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1190,(R u7 Z1978 7),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨Z564,Z1410,Z2283,Z3388⟩,⟨Z771,Z1543,(R Z2618 u59 59),Z3710⟩,⟨Z1004,(R u43 Z1760 43),Z2782,Z4020⟩⟩,⟨⟨⟨(R u89 (R u65 Z402 65) 89),Z4138,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,(R u121 (R u89 Z1258 89) 121),(R u112 Z2042 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z613,(R (R Z1454 u25 25) u61 61),Z2348,Z3495⟩,⟨(R u89 (R u65 Z832 65) 89),Z1573,Z2655,Z3786⟩,⟨(R u6 Z1067 6),Z1837,Z2814,Z4046⟩⟩,⟨⟨⟨Z450,Z4161,Z450,Z450⟩,(R (R Z1345 u25 25) u59 59),Z2124,(R u128 (R u112 Z3306 112) 128)⟩,⟨(R u70 Z664 70),Z1491,(R u43 Z2394 43),Z3570⟩,⟨Z916,(R Z1613 u64 64),(R Z2694 u114 114),Z3830⟩,⟨Z1110,Z1886,Z2844,Z4065⟩⟩⟩,⟨⟨⟨⟨Z187,Z4089,Z187,Z187⟩,(R u71 Z1156 71),(R u70 Z1950 70),(R u128 Z2890 128)⟩,⟨(R (R Z524 u67 67) u107 107),Z1391,(R u112 Z2260 112),Z3351⟩,⟨(R u71 Z720 71),Z1528,(R u112 Z2483 112),Z3635⟩,⟨Z975,Z1724,(R (R Z2752 u113 113) u125 125),Z3880⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4112,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1200,(R u71 Z1997 71),Z3158⟩,⟨Z577,Z1415,(R Z2302 u61 61),Z3413⟩,⟨(R u112 Z778 112),Z1547,Z2627,Z3733⟩,⟨Z1032,Z1775,(R Z2800 u114 114),Z4027⟩⟩,⟨⟨⟨Z421,(R (R Z4149 u50 50) u114 114),Z421,Z421⟩,Z1286,(R u112 Z2054 112),(R u128 Z3247 128)⟩,⟨Z625,Z1468,(R u112 Z2357 112),Z3510⟩,⟨(R (R Z868 u2 2) u50 50),Z1579,Z2666,Z3805⟩,⟨(R u6 Z1076 6),Z1846,Z2820,Z4050⟩⟩,⟨⟨⟨Z459,Z4165,Z459,Z459⟩,(R Z1373 u123 123),Z2158,(R u128 (R u112 Z3310 112) 128)⟩,⟨(R u70 Z676 70),Z1496,(R u43 Z2401 43),Z3586⟩,⟨Z926,Z1634,(R Z2699 u114 114),Z3854⟩,⟨(R u7 Z1120 7),Z1895,Z2849,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4076,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1129 7),(R u6 Z1918 6),Z2856⟩,⟨(R Z472 u66 66),Z1380,(R (R Z2167 u105 105) u122 122),Z3320⟩,⟨(R u7 Z688 7),Z1509,(R u112 Z2416 112),Z3606⟩,⟨Z937,(R u65 Z1673 65),(R Z2721 u61 61),Z3862⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4096,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1172,(R u7 Z1967 7),(R u57 Z2926 57)⟩,⟨Z535,Z1396,Z2265,Z3376⟩,⟨(R u71 Z730 71),Z1535,(R u57 Z2506 57),Z3661⟩,⟨Z990,(R (R Z1745 u66 66) u114 114),Z2761,Z3885⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4119,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1214 u72 72),(R u71 Z2004 71),(R (R Z3184 u58 58) u64 64)⟩,⟨Z590,Z1423,(R (R Z2327 u105 105) u125 125),Z3441⟩,⟨(R u1 Z802 1),Z1555,(R (R Z2644 u113 113) u123 123),Z3749⟩,⟨Z1045,(R (R Z1798 u67 67) u107 107),Z2806,Z4032⟩⟩,⟨⟨⟨Z433,Z4154,Z433,Z433⟩,(R Z1295 u58 58),(R u57 Z2074 57),(R u128 Z3295 128)⟩,⟨(R u6 Z642 6),Z1483,Z2362,Z3522⟩,⟨(R (R Z895 u66 66) u114 114),Z1585,Z2681,Z3817⟩,⟨(R u70 Z1093 70),Z1851,Z2833,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4081,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1144 71),(R u6 Z1924 6),Z2860⟩,⟨(R u43 Z484 43),Z1384,(R u43 Z2183 43),Z3327⟩,⟨(R u7 Z697 7),Z1516,(R u128 (R u112 Z2464 112) 128),Z3613⟩,⟨(R Z950 u67 67),Z1695,Z2729,Z3868⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4100,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1181,(R u7 Z1974 7),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨(R Z552 u44 44),Z1406,Z2269,Z3384⟩,⟨(R (R Z761 u8 8) u48 48),Z1539,Z2610,Z3696⟩,⟨Z1001,(R u43 Z1751 43),(R Z2776 u50 50),Z4017⟩⟩,⟨⟨⟨(R Z391 u25 25),(R (R Z4133 u50 50) u114 114),(R Z391 u25 25),(R Z391 u25 25)⟩,(R u121 (R u89 Z1252 89) 121),(R (R Z2033 u8 8) u48 48),Z3211⟩,⟨(R Z602 u5 5),(R (R Z1450 u25 25) u61 61),Z2337,Z3470⟩,⟨(R u65 Z824 65),Z1565,Z2652,Z3763⟩,⟨(R u6 Z1060 6),(R Z1824 u44 44),Z2810,(R (R Z4041 u50 50) u114 114)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4158,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1327,(R u57 Z2081 57),(R u128 (R u112 Z3300 112) 128)⟩,⟨(R u6 Z651 6),Z1487,Z2372,Z3564⟩,⟨Z905,(R Z1609 u64 64),Z2691,Z3827⟩,⟨(R u70 Z1102 70),Z1880,Z2838,Z4062⟩⟩⟩,⟨⟨⟨⟨Z161,Z4086,Z161,Z161⟩,(R u71 Z1152 71),(R u70 Z1941 70),(R Z2884 u64 64)⟩,⟨Z501,Z1388,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3335⟩,⟨(R u7 Z704 7),Z1523,(R u128 (R u112 Z2477 112) 128),Z3619⟩,⟨Z963,(R (R Z1718 u2 2) u50 50),(R (R Z2748 u113 113) u125 125),Z3876⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4109,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1191,(R u71 Z1991 71),(R u128 Z3095 128)⟩,⟨Z567,Z1411,(R Z2297 u61 61),Z3390⟩,⟨(R u112 Z772 112),Z1544,(R Z2619 u59 59),Z3713⟩,⟨Z1019,(R u43 Z1763 43),Z2783,Z4023⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4139,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 (R u89 Z1260 89) 121),Z2043,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z616,(R u89 Z1460 89),(R Z2351 u48 48),Z3500⟩,⟨Z845,Z1575,Z2656,Z3787⟩,⟨(R u6 Z1069 6),Z1838,Z2815,Z4047⟩⟩,⟨⟨⟨Z451,Z4162,Z451,Z451⟩,(R (R Z1346 u25 25) u59 59),(R (R Z2138 u44 44) u58 58),(R u128 (R u112 Z3307 112) 128)⟩,⟨(R u70 Z667 70),Z1492,Z2396,Z3572⟩,⟨(R Z919 u3 3),(R u128 Z1626 128),(R Z2695 u114 114),Z3833⟩,⟨(R u7 Z1113 7),Z1889,Z2845,Z4066⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4090,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1158,(R u70 Z1951 70),(R u128 Z2896 128)⟩,⟨(R (R Z526 u67 67) u107 107),Z1392,(R u112 Z2261 112),Z3353⟩,⟨(R u71 Z723 71),Z1529,(R u57 Z2499 57),Z3641⟩,⟨Z976,Z1730,Z2753,Z3881⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4114,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1202,(R u71 Z1999 71),Z3178⟩,⟨Z578,Z1416,Z2304,Z3415⟩,⟨(R u112 Z784 112),Z1549,Z2630,Z3735⟩,⟨Z1034,Z1778,(R Z2801 u114 114),Z4028⟩⟩,⟨⟨⟨Z424,(R (R Z4150 u50 50) u114 114),Z424,Z424⟩,(R (R Z1291 u25 25) u58 58),(R Z2060 u72 72),(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z627 u69 69),(R u89 Z1471 89),(R u112 Z2358 112),Z3512⟩,⟨Z872,Z1581,Z2667,Z3806⟩,⟨(R u6 Z1077 6),Z1847,Z2821,Z4051⟩⟩,⟨⟨⟨Z460,Z4166,Z460,Z460⟩,Z1375,Z2161,(R u128 Z3312 128)⟩,⟨(R u70 Z677 70),Z1497,(R Z2406 u48 48),Z3589⟩,⟨Z928,(R u1 Z1644 1),Z2700,Z3858⟩,⟨(R u7 Z1122 7),(R Z1901 u69 69),Z2850,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4077,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1130 7),(R u6 Z1920 6),Z2857⟩,⟨Z474,Z1381,(R (R Z2168 u105 105) u122 122),Z3321⟩,⟨(R u7 Z691 7),Z1510,(R u112 Z2418 112),Z3608⟩,⟨Z942,(R u65 Z1679 65),(R Z2722 u61 61),Z3863⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4097,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1174,(R u7 Z1968 7),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨Z538,Z1402,(R u112 Z2266 112),Z3378⟩,⟨(R u71 Z732 71),Z1536,(R Z2511 u50 50),Z3663⟩,⟨Z992,Z1746,Z2762,Z3886⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4120,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 (R u89 Z1246 89) 121),Z2005,(R u128 Z3198 128)⟩,⟨Z592,Z1426,(R (R Z2328 u105 105) u125 125),Z3443⟩,⟨(R u1 Z804 1),Z1560,(R Z2645 u123 123),Z3750⟩,⟨Z1048,Z1799,Z2807,Z4033⟩⟩,⟨⟨⟨Z434,Z4155,Z434,Z434⟩,(R u89 Z1303 89),(R u57 (R u43 Z2076 43) 57),(R u128 (R u112 Z3296 112) 128)⟩,⟨(R u6 Z644 6),Z1484,(R u112 Z2366 112),Z3524⟩,⟨(R (R Z896 u66 66) u114 114),Z1586,Z2682,Z3818⟩,⟨(R u70 Z1095 70),Z1852,Z2835,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4083 u50 50) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1146 71),(R u6 Z1925 6),Z2866⟩,⟨(R u43 Z490 43),Z1385,(R u43 Z2185 43),Z3328⟩,⟨(R u7 Z700 7),Z1517,(R u128 (R u112 Z2467 112) 128),Z3614⟩,⟨Z951,Z1698,Z2730,Z3873⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4101,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R Z1184 u8 8),(R u7 Z1976 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R Z553 u44 44),Z1407,Z2276,Z3385⟩,⟨(R (R Z763 u8 8) u48 48),Z1540,(R Z2615 u59 59),Z3707⟩,⟨Z1002,Z1752,(R Z2778 u50 50),Z4018⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4136,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 (R u89 Z1255 89) 121),(R (R Z2035 u8 8) u48 48),Z3231⟩,⟨(R Z604 u5 5),(R (R Z1451 u25 25) u61 61),Z2339,Z3472⟩,⟨(R u89 (R u65 Z826 65) 89),Z1566,Z2653,Z3767⟩,⟨(R u6 Z1063 6),(R Z1825 u44 44),Z2811,Z4044⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4159,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1339,(R u57 Z2083 57),(R u128 (R u112 Z3302 112) 128)⟩,⟨(R u6 Z653 6),Z1488,Z2374,Z3566⟩,⟨Z907,(R Z1610 u64 64),Z2692,Z3828⟩,⟨(R u70 Z1103 70),Z1883,Z2839,Z4063⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4087,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u71 Z1153 71),(R u70 Z1944 70),(R Z2885 u64 64)⟩,⟨Z503,Z1389,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3339⟩,⟨(R u7 Z706 7),Z1525,(R u128 (R u112 Z2480 112) 128),Z3620⟩,⟨Z964,Z1720,(R Z2750 u125 125),Z3877⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4110,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1194,(R u71 Z1993 71),(R u128 Z3096 128)⟩,⟨Z575,Z1412,(R Z2299 u61 61),Z3410⟩,⟨(R u112 Z775 112),Z1545,(R Z2620 u59 59),Z3716⟩,⟨(R Z1025 u5 5),(R Z1769 u3 3),Z2787,(R (R Z4025 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u89 (R u65 Z408 65) 89),(R (R Z4147 u50 50) u114 114),(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,(R u121 (R u89 Z1261 89) 121),(R u112 Z2048 112),(R (R Z3235 u61 61) u64 64)⟩,⟨Z619,(R u89 Z1465 89),(R Z2353 u48 48),Z3501⟩,⟨Z847,Z1576,Z2664,Z3789⟩,⟨(R u6 Z1071 6),Z1839,Z2817,Z4048⟩⟩,⟨⟨⟨Z454,Z4163,Z454,Z454⟩,(R (R Z1348 u25 25) u59 59),(R (R Z2140 u44 44) u58 58),(R u128 Z3308 128)⟩,⟨(R u70 Z668 70),Z1493,Z2398,Z3574⟩,⟨(R Z921 u3 3),(R u128 Z1628 128),(R Z2696 u114 114),Z3835⟩,⟨(R u7 Z1116 7),Z1890,Z2846,Z4068⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4091,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1163,Z1952,(R u128 Z2900 128)⟩,⟨Z527,Z1393,(R u112 Z2262 112),Z3372⟩,⟨(R u71 Z726 71),Z1530,(R u57 Z2502 57),Z3645⟩,⟨Z977,(R (R Z1742 u66 66) u114 114),Z2755,Z3882⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4116 u50 50) u114 114),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1204,(R u71 Z2000 71),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z579,Z1417,(R (R Z2323 u105 105) u125 125),Z3417⟩,⟨(R Z786 u72 72),Z1550,Z2639,Z3739⟩,⟨Z1037,Z1784,(R Z2802 u114 114),Z4029⟩⟩,⟨⟨⟨Z425,(R (R Z4151 u50 50) u114 114),Z425,Z425⟩,(R (R Z1292 u25 25) u58 58),(R u57 (R u43 Z2067 43) 57),(R u128 Z3291 128)⟩,⟨(R Z632 u69 69),(R Z1478 u125 125),(R u112 Z2359 112),Z3517⟩,⟨Z873,Z1582,Z2678,Z3810⟩,⟨(R u70 Z1086 70),Z1848,Z2823,Z4054⟩⟩,⟨⟨⟨Z463,Z4167,Z463,Z463⟩,Z1376,(R (R Z2164 u105 105) u122 122),Z3317⟩,⟨(R u70 Z679 70),Z1499,(R u112 Z2410 112),Z3591⟩,⟨Z929,(R u1 Z1653 1),Z2706,Z3859⟩,⟨(R u7 Z1124 7),Z1905,Z2853,Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4078,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1139 71),(R u6 Z1921 6),Z2858⟩,⟨Z477,Z1382,(R Z2169 u122 122),Z3323⟩,⟨(R u7 Z694 7),Z1511,Z2422,Z3610⟩,⟨(R Z945 u67 67),(R (R Z1687 u105 105) u113 113),(R Z2724 u61 61),Z3864⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4098,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1176,(R u7 Z1971 7),Z3052⟩,⟨(R Z550 u44 44),Z1403,(R u112 Z2267 112),Z3380⟩,⟨Z735,Z1537,Z2594,Z3689⟩,⟨Z998,(R u43 Z1748 43),Z2767,Z4015⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4121,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u121 (R u89 Z1249 89) 121),Z2011,(R u128 Z3199 128)⟩,⟨Z599,Z1428,Z2329,Z3446⟩,⟨(R u1 Z808 1),Z1562,(R (R Z2646 u113 113) u123 123),Z3756⟩,⟨(R Z1051 u69 69),(R Z1820 u44 44),Z2808,Z4034⟩⟩,⟨⟨⟨Z437,Z4156,Z437,Z437⟩,(R Z1321 u122 122),(R u57 (R u43 Z2078 43) 57),(R u128 Z3297 128)⟩,⟨(R u6 Z648 6),Z1485,(R u112 Z2367 112),Z3545⟩,⟨Z898,Z1587,Z2683,Z3823⟩,⟨(R u70 Z1097 70),(R Z1874 u5 5),Z2836,Z4060⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4084,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1148 71),(R u70 Z1938 70),(R Z2880 u64 64)⟩,⟨(R u43 Z493 43),Z1386,(R u43 Z2188 43),Z3331⟩,⟨(R u7 Z701 7),Z1518,(R u128 (R u112 Z2471 112) 128),Z3615⟩,⟨Z952,Z1704,Z2736,Z3874⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z4106 u50 50) u114 114),(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1189 u8 8),(R u7 Z1977 7),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨Z554,Z1409,Z2280,Z3386⟩,⟨Z768,Z1541,(R Z2616 u59 59),Z3708⟩,⟨Z1003,(R u43 Z1754 43),Z2781,Z4019⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4137,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 (R u89 Z1257 89) 121),Z2038,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z610,(R (R Z1453 u25 25) u61 61),Z2346,Z3491⟩,⟨(R u65 Z830 65),Z1571,Z2654,Z3784⟩,⟨(R u6 Z1065 6),Z1828,Z2812,Z4045⟩⟩,⟨⟨⟨Z448,Z4160,Z448,Z448⟩,(R (R Z1344 u25 25) u59 59),Z2117,(R u128 (R u112 Z3304 112) 128)⟩,⟨(R u70 Z661 70),Z1490,Z2382,Z3569⟩,⟨Z913,(R Z1612 u64 64),Z2693,Z3829⟩,⟨Z1105,Z1884,Z2843,Z4064⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4088,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u71 Z1155 71),(R u70 Z1949 70),(R u128 Z2887 128)⟩,⟨Z506,Z1390,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3341⟩,⟨(R u71 Z714 71),Z1526,(R u128 (R u112 Z2481 112) 128),Z3632⟩,⟨Z973,Z1721,(R (R Z2751 u113 113) u125 125),Z3879⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4111,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1196,(R u71 Z1994 71),(R (R Z3102 u122 122) u123 123)⟩,⟨Z576,Z1413,(R Z2301 u61 61),Z3412⟩,⟨Z777,Z1546,Z2626,Z3719⟩,⟨(R Z1027 u5 5),Z1773,Z2788,Z4026⟩⟩,⟨⟨⟨(R u89 (R u65 Z411 65) 89),(R (R Z4148 u50 50) u114 114),(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,Z1269,(R u112 Z2051 112),(R (R Z3236 u59 59) u64 64)⟩,⟨Z622,(R u89 Z1466 89),(R u112 Z2356 112),Z3505⟩,⟨Z856,Z1578,Z2665,Z3803⟩,⟨(R u6 Z1073 6),Z1841,Z2819,Z4049⟩⟩,⟨⟨⟨Z457,Z4164,Z457,Z457⟩,Z1365,(R (R Z2141 u44 44) u58 58),(R u128 (R u112 Z3309 112) 128)⟩,⟨(R u70 Z670 70),Z1494,(R u43 Z2399 43),Z3575⟩,⟨(R Z924 u3 3),(R u128 Z1633 128),(R Z2697 u114 114),Z3837⟩,⟨(R u7 Z1118 7),Z1892,Z2847,(R (R Z4070 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4093,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1168,Z1958,(R u128 Z2903 128)⟩,⟨Z528,Z1394,Z2263,Z3373⟩,⟨(R u71 Z727 71),Z1531,(R u57 Z2503 57),Z3651⟩,⟨Z978,(R (R Z1743 u66 66) u114 114),Z2756,Z3883⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4117,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1207,(R u71 Z2002 71),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z580,Z1418,(R (R Z2325 u105 105) u125 125),Z3427⟩,⟨(R u1 Z795 1),Z1552,(R (R Z2641 u113 113) u123 123),Z3743⟩,⟨Z1039,(R (R Z1794 u67 67) u107 107),(R Z2804 u114 114),Z4030⟩⟩,⟨⟨⟨Z428,(R (R Z4152 u50 50) u114 114),Z428,Z428⟩,(R (R Z1293 u25 25) u58 58),(R u57 Z2070 57),(R u128 (R u112 Z3293 112) 128)⟩,⟨(R u6 Z638 6),Z1481,Z2360,Z3519⟩,⟨Z882,Z1583,Z2679,Z3811⟩,⟨(R u70 Z1089 70),Z1849,Z2824,(R (R Z4056 u50 50) u114 114)⟩⟩,⟨⟨Z466,Z1378,(R Z2165 u105 105),Z3318⟩,⟨Z682,Z1500,(R u112 Z2411 112),Z3593⟩,⟨Z931,(R u1 Z1656 1),Z2707,Z3860⟩,⟨(R u7 Z1126 7),(R u6 Z1914 6),Z2854,Z4074⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
