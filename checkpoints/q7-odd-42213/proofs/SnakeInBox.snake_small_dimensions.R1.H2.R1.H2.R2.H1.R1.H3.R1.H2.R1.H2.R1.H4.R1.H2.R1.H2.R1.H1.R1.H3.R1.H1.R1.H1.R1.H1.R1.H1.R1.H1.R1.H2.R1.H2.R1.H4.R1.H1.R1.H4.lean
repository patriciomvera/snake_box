import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
import Mathlib
namespace Q7.Orbit003456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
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
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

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
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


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
private def s2724521 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15435874334) (lf 155653) (lf 155653)) (lf 1532079) (lf 1053962173398220994) (lf 69826438291535)) (node (node (lf 1187977) (lf 117659958689846) (lf 1187977) (lf 1187977)) (lf 92484965266054652776169490) (lf 14765670548) (lf 17114833147)) (node (node (lf 963870385950048390) (lf 16643981419) (lf 963870385950048390) (lf 963870385950048390)) (lf 35738221977629) (lf 53332690034775) (lf 3293443)) (node (lf 1368227) (lf 17248559281) (lf 1892455) (lf 3277149))) (node (node (node (lf 1597587) (lf 1335363) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 1695823) (lf 17248936145)) (node (node (lf 7674638247921714299016) (lf 15772155968) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 103915996881045) (lf 999917328870719638) (lf 141304224653533)) (node (lf 119857237680274) (lf 106115557073053) (lf 123710025162959) (lf 3293467)) (node (lf 125906229436549) (lf 1876165) (lf 9076870068535266164902) (lf 3187075))) (node (node (node (lf 13221666949) (lf 17046683683) (lf 13221666949) (lf 13221666949)) (lf 4058562945784431820814) (lf 16040714383) (lf 679987)) (node (node (lf 1243008891726479364) (lf 16643981379) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 1499305) (lf 14967070875) (lf 141304358756543)) (node (lf 8117414157133615890572) (lf 69823350956087) (lf 436900847076114464) (lf 3227955)) (node (lf 127005875314855) (lf 127008023109831) (lf 15638257833) (lf 15771762704))) (node (node (node (lf 13356032135) (lf 100067638165556) (lf 13356032135) (lf 13356032135)) (lf 11215908654132681342992) (lf 1843409) (lf 16712130743)) (node (node (lf 30238650327059) (lf 15033262176) (lf 30238650327059) (lf 30238650327059)) (lf 8254906427) (lf 123709890977949) (lf 17249050873)) (node (lf 53330676293649) (lf 140200551833775) (lf 1876069) (lf 3227975)) (node (lf 11879653543) (lf 127557309071496) (lf 1925347) (lf 126454307012636)))) (node (node (node (node (lf 286727) (lf 16912449566) (lf 286727) (lf 286727)) (lf 1053944579064430754) (lf 7315529805) (lf 17114718439)) (node (node (lf 112709673787525) (lf 12214689846) (lf 112709673787525) (lf 112709673787525)) (lf 12550856883) (lf 1761367) (lf 17114816699)) (node (node (lf 1319063) (lf 17046683755) (lf 1319063) (lf 1319063)) (lf 68723839311901) (lf 69825498701911) (lf 3178761)) (node (lf 29140078370853) (lf 565315) (lf 61029808136231) (lf 3293535))) (node (node (node (lf 2483101701) (lf 15033172003) (lf 2483101701) (lf 2483101701)) (lf 15906218125) (lf 5436465167) (lf 15638077617)) (node (node (lf 1543675923) (lf 14362001475) (lf 1543675923) (lf 1543675923)) (lf 34088551858214) (lf 9076798001593970114710) (lf 1153060609606910140)) (node (lf 1286173) (lf 139100905971885) (lf 140202699579599) (lf 3211559)) (node (lf 8412526040113556504708) (lf 15369543813) (lf 57731273498665) (lf 9663963152))) (node (node (node (lf 2617319431) (lf 105564391079976) (lf 2617319431) (lf 2617319431)) (lf 12819226791) (lf 53331750395921) (lf 2023635)) (node (node (lf 1220755) (lf 17046683715) (lf 1220755) (lf 1220755)) (lf 1581237) (lf 1810525) (lf 9445881521099197104318)) (node (lf 3468267126628559306766) (lf 34638576148511) (lf 141302345474257) (lf 3309885)) (node (lf 6715398561535624495238) (lf 8486466157489704943750) (lf 16712016101) (lf 10469228572))) (node (node (node (lf 22541129293829) (lf 117659824472116) (lf 22541129293829) (lf 22541129293829)) (lf 12953460909) (lf 1728595) (lf 16577781975)) (node (node (lf 47830836371463) (lf 139653010145376) (lf 47830836371463) (lf 47830836371463)) (lf 12685107355) (lf 15101305037) (lf 141304224555201)) (node (lf 123705863938193) (lf 35738356260913) (lf 486445941139456068) (lf 3195211)) (node (lf 8560081976655523119240) (lf 647235) (lf 68726792429613) (lf 139648446742556)))) (node (node (node (node (lf 1106053) (lf 12080021539) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 14027432133) (lf 17114718383)) (node (node (lf 918828892453707908) (lf 139650191573046) (lf 918828892453707908) (lf 918828892453707908)) (lf 32988906012708) (lf 52232641372183) (lf 68726792364093)) (node (node (lf 1220745) (lf 139654889193596) (lf 1220745) (lf 1220745)) (lf 95509714830349899919687724) (lf 69825364451415) (lf 3293461)) (node (lf 55528088969221) (lf 1614019) (lf 131407277777063) (lf 3309933))) (node (node (node (lf 4630814725) (lf 15436374118) (lf 4630814725) (lf 4630814725)) (lf 4228259887) (lf 14027448519) (lf 1153052362329948336)) (node (node (lf 10134659219) (lf 15301640259) (lf 10134659219) (lf 10134659219)) (lf 12819292311) (lf 6241869907) (lf 2089087)) (node (lf 51131384569877) (lf 9298023808194401697964) (lf 1144037465621479630) (lf 3162411)) (node (lf 30239321546759) (lf 12027664488512300269574) (lf 136904835916005) (lf 100065222246416))) (node (node (node (lf 4765048839) (lf 123156577386536) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 14027448465) (lf 2056371)) (node (node (lf 12147990677) (lf 126458199326806) (lf 12147990677) (lf 12147990677)) (lf 2039989) (lf 68725987057741) (lf 17249067261)) (node (lf 35736342749213) (lf 69823216672815) (lf 1153045214564941984) (lf 3277119)) (node (lf 1384489) (lf 14027382921) (lf 1908905) (lf 98966515908636))) (node (node (node (lf 11342520455) (lf 12080472116) (lf 11342520455) (lf 11342520455)) (lf 12953460881) (lf 1761491) (lf 17249018089)) (node (node (lf 10256777031044682629126) (lf 136354743648356) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1548349) (lf 123709890863261) (lf 17248821441)) (node (lf 15101075617) (lf 292768064666468384) (lf 486445941139210276) (lf 3342667)) (node (lf 876591) (lf 1679555) (lf 15906676941) (lf 12080021534)))) (node (node (node (node (lf 1204359) (lf 12885426211) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 15906480325) (lf 9372022478413690945710)) (node (node (lf 113811198713999) (lf 123158187999296) (lf 113811198713999) (lf 113811198713999)) (lf 32988905898004) (lf 423386749323493398) (lf 563017030879117372)) (node (lf 50029859676187) (lf 103916399665309) (lf 69825364353055) (lf 3227927)) (node (lf 88255274378863047984037892) (lf 1613893) (lf 9076870068535266394310) (lf 3285391))) (node (node (node (lf 13221568645) (lf 16643981347) (lf 13221568645) (lf 13221568645)) (lf 3154436111) (lf 16040714439) (lf 1007699)) (node (node (lf 7748434236364146507923) (lf 876611) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953510069) (lf 16846135515) (lf 69827176546398)) (node (lf 103914654638229) (lf 35738356244511) (lf 53332690051105) (lf 3309867)) (node (lf 56628540137479) (lf 13893165191) (lf 1908967) (lf 117657408552976))) (node (node (node (lf 10134610055) (lf 15771959336) (lf 10134610055) (lf 10134610055)) (lf 35737416605737) (lf 15101206733) (lf 1126035161941164210)) (node (node (lf 10537312389) (lf 138552827412566) (lf 10537312389) (lf 10537312389)) (lf 2039977) (lf 12839366271999406604316) (lf 141304358969569)) (node (lf 53330676293663) (lf 140200686117051) (lf 1859683) (lf 3260741)) (node (lf 468400752277372936) (lf 127557309087940) (lf 876643) (lf 13087506460))) (node (node (node (lf 9731907717) (lf 139650057355316) (lf 9731907717) (lf 9731907717)) (lf 3959857203) (lf 14430134419) (lf 8389615707)) (node (node (lf 14429642887) (lf 15772467302) (lf 14429642887) (lf 14429642887)) (lf 33539064504349) (lf 16980353181) (lf 3195139)) (node (lf 319523) (lf 35738289045536) (lf 1062977070778040484) (lf 3293521)) (node (lf 1417379) (lf 1794255) (lf 15906480301) (lf 1597470))))) (node (node (node (node (node (lf 286725) (lf 876574) (lf 286725) (lf 286725)) (lf 1925295) (lf 1679437) (lf 69826438291503)) (node (node (lf 1384585) (lf 123157516910646) (lf 1384585) (lf 1384585)) (lf 12282405043) (lf 14094467220) (lf 16980599003)) (node (node (lf 10805764245) (lf 16644923512) (lf 10805764245) (lf 10805764245)) (lf 68723839311925) (lf 69825498701915) (lf 3318163)) (node (lf 1466531) (lf 17248559265) (lf 61029942616103) (lf 3293533))) (node (node (node (lf 873787397950718084) (lf 1597603) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611185293) (lf 5436465223) (lf 17248919785)) (node (node (lf 7674638256168252850312) (lf 136352327729216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 846776247694688404) (lf 1108007568553951382) (lf 141304224522429)) (node (lf 119859250954395) (lf 139101174472877) (lf 140202833862871) (lf 3178789)) (node (lf 6641602578041397330052) (lf 1613957) (lf 9076870067985174806694) (lf 3219847))) (node (node (node (lf 13221798021) (lf 17046986878) (lf 13221798021) (lf 13221798021)) (lf 11879702695) (lf 8781650092566125265038) (lf 67076786634802)) (node (node (lf 1243022085866012676) (lf 16644595832) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 16711606441) (lf 14698569883) (lf 9445881521099734106334)) (node (lf 34636831121431) (lf 35738356146207) (lf 436900846807679008) (lf 3309875)) (node (lf 127004935774343) (lf 118211393151111) (lf 16712016101) (lf 136349106503696))) (node (node (node (lf 7305658333200028598407) (lf 105565196386356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702697) (lf 15101206673) (lf 17114783975)) (node (node (lf 47830836371475) (lf 15772418144) (lf 47830836371475) (lf 47830836371475)) (lf 4501284810151336230938) (lf 16980353243) (lf 141304224751841)) (node (lf 10805813393) (lf 864796144299327662) (lf 59930162520101) (lf 3293511)) (node (lf 97318121824393) (lf 647245) (lf 2056427) (lf 15771861020)))) (node (node (node (node (lf 286739) (lf 17046683678) (lf 286739) (lf 286739)) (lf 1417261) (lf 6241755205) (lf 16040911055)) (node (node (lf 95118293082253) (lf 15772074038) (lf 95118293082253) (lf 95118293082253)) (lf 12282388627) (lf 48934106587207) (lf 16846119099)) (node (node (lf 1237129) (lf 17047576702) (lf 1237129) (lf 1237129)) (lf 33538661785629) (lf 53332690001951) (lf 3178773)) (node (lf 55528357437477) (lf 581699) (lf 495453140528414790) (lf 3318163))) (node (node (node (lf 4630585349) (lf 15033720928) (lf 4630585349) (lf 4630585349)) (lf 8707709976289488437388) (lf 6375989319) (lf 1153052362330144976)) (node (node (lf 5570207763) (lf 14362894422) (lf 5570207763) (lf 5570207763)) (lf 34088551858198) (lf 66526963769431) (lf 1153060609606779068)) (node (lf 33537319477269) (lf 139100905971869) (lf 9371954918371161194702) (lf 3227943)) (node (lf 1368103) (lf 1630279) (lf 66527500754985) (lf 10939924496))) (node (node (node (lf 4764803079) (lf 11274838056) (lf 4764803079) (lf 4764803079)) (lf 11745419407) (lf 1513254010252525584) (lf 2023603)) (node (node (lf 10537312403) (lf 17047249022) (lf 10537312403) (lf 10537312403)) (lf 16711688373) (lf 68725987057755) (lf 9445881518900173848766)) (node (lf 3468267126628559273998) (lf 69823216705591) (lf 123709890896033) (lf 3162431)) (node (lf 8486322024707362447522) (lf 14027382981) (lf 15638241449) (lf 10469269532))) (node (node (node (lf 1188959098322862084) (lf 123157382692916) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11879686289) (lf 6107619411) (lf 16577781943)) (node (node (lf 47832447049751) (lf 126459138850916) (lf 47832447049751) (lf 47832447049751)) (lf 12819325083) (lf 16980386013) (lf 17249018081)) (node (lf 123708011454621) (lf 35738356260897) (lf 486445941139456036) (lf 3244363)) (node (lf 385069) (lf 745551) (lf 13429720636300764741676) (lf 286750)))) (node (node (node (node (lf 1204357) (lf 12080930868) (lf 1204357) (lf 1204357)) (lf 4094009381) (lf 14832771277) (lf 16040714415)) (node (node (lf 1171471) (lf 12885450816) (lf 1171471) (lf 1171471)) (lf 32988906012692) (lf 423386749323591750) (lf 68727664902236)) (node (lf 1319049) (lf 95509714830349899919622172) (lf 69825364451359) (lf 3326229)) (node (lf 29140078338053) (lf 1630403) (lf 128108608413863) (lf 3342701))) (node (node (node (lf 9463472261) (lf 1925155) (lf 9463472261) (lf 9463472261)) (lf 3288719375) (lf 14966989007) (lf 1153052362061512880)) (node (node (lf 10403094675) (lf 15302418532) (lf 10403094675) (lf 10403094675)) (lf 12282290327) (lf 6376087635) (lf 69827243663455)) (node (lf 2213753419977885646860) (lf 9298023808194401632412) (lf 1144037465621446862) (lf 3195179)) (node (lf 56628540153895) (lf 12027736546106338197510) (lf 15638257893) (lf 105562780467216))) (node (node (node (lf 10134560903) (lf 125355600674856) (lf 10134560903) (lf 10134560903)) (lf 35737416622121) (lf 15101206735) (lf 1859795)) (node (node (lf 1286293) (lf 14362173526) (lf 1286293) (lf 1286293)) (lf 1581225) (lf 53332555702301) (lf 141304359002337)) (node (lf 53328528793629) (lf 69823216672799) (lf 9445746397716005126304) (lf 3309887)) (node (lf 26940786663461) (lf 15637995657) (lf 1925227) (lf 100066027552796))) (node (node (node (lf 1122439) (lf 15772057652) (lf 1122439) (lf 1122439)) (lf 7084346957107568115856) (lf 1794259) (lf 140754200477928)) (node (node (lf 12282159251) (lf 138553766936676) (lf 12282159251) (lf 12282159251)) (lf 35738222026805) (lf 139103322218653) (lf 9482770506747171569856)) (node (lf 1008911880453062800) (lf 35738289143856) (lf 130307766132933) (lf 3178833)) (node (lf 483363) (lf 1794253) (lf 15906676909) (lf 12214255646)))) (node (node (node (node (lf 1335431) (lf 12886237248) (lf 1335431) (lf 1335431)) (lf 12685025453) (lf 13758931085) (lf 17248936173)) (node (node (lf 113261375774854) (lf 125357211287616) (lf 113261375774854) (lf 113261375774854)) (lf 12685058213) (lf 423386199232135190) (lf 68726725247036)) (node (lf 10404224882845128286226) (lf 139100906021045) (lf 105785658228184424664121374) (lf 3277079)) (node (lf 125905692598437) (lf 1459208065340948484) (lf 9076870068535266394278) (lf 3309935))) (node (node (node (lf 11074117765) (lf 16644333688) (lf 11074117765) (lf 11074117765)) (lf 7449468967) (lf 13893165199) (lf 1007667)) (node (node (lf 1220629) (lf 1925187) (lf 1220629) (lf 1220629)) (lf 1499317) (lf 14832853147) (lf 69827176546366)) (node (lf 6936696433977169445004) (lf 69823350956091) (lf 436900847076180048) (lf 3326251)) (node (lf 88859811084653856798556166) (lf 15503909063) (lf 15638257833) (lf 123154966773776))) (node (node (node (lf 13355835527) (lf 136350717116456) (lf 13355835527) (lf 13355835527)) (lf 35737416605713) (lf 1712333) (lf 17114800375)) (node (node (lf 12147990677) (lf 139652339056726) (lf 12147990677) (lf 12147990677)) (lf 1116998272919437480) (lf 12839492372788972978204) (lf 17249067233)) (node (lf 35736342732817) (lf 140200686117047) (lf 6913040483) (lf 3293509)) (node (lf 468400752277356552) (lf 114362498449544) (lf 1007723) (lf 117658213859356))) (node (node (node (lf 11342520453) (lf 105565330604086) (lf 11342520453) (lf 11342520453)) (lf 3557187603) (lf 14698569875) (lf 8389615675)) (node (node (lf 14429905047) (lf 136354877866086) (lf 14429905047) (lf 14429905047)) (lf 68723570860085) (lf 139103053652125) (lf 3227907)) (node (lf 417827) (lf 35738154827808) (lf 1044961022799544484) (lf 3277139)) (node (lf 1532077) (lf 1925327) (lf 139104127590573) (lf 14362001438))))) (node (node (node (node (node (lf 548869) (lf 1925150) (lf 548869) (lf 548869)) (lf 1532067) (lf 5436448837) (lf 13503516619794991923246)) (node (node (lf 1155085) (lf 125356540198966) (lf 1155085) (lf 1155085)) (lf 12550840499) (lf 120960373522580) (lf 16980598971)) (node (node (lf 10134659209) (lf 16912449643) (lf 10134659209) (lf 10134659209)) (lf 35738221912093) (lf 53332690034719) (lf 3326211)) (node (lf 1859747) (lf 9445602264933595480224) (lf 61029808365639) (lf 3342685))) (node (node (node (lf 1089541) (lf 14362001443) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 6376005711) (lf 17248919761)) (node (node (lf 7674638256168252833928) (lf 138551351017536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1499191) (lf 1108003719927611542) (lf 139104127525053)) (node (lf 981886983818403986) (lf 139101174472861) (lf 140202833862863) (lf 3227941)) (node (lf 8412490009117514285188) (lf 15369543813) (lf 1908841) (lf 85771570872336))) (node (node (node (lf 1105927) (lf 98967321215016) (lf 1105927) (lf 1105927)) (lf 12819243183) (lf 1712209) (lf 2056439)) (node (node (lf 10537312403) (lf 16912449603) (lf 10537312403) (lf 10537312403)) (lf 2039991) (lf 16846119067) (lf 9445881521099734106302)) (node (lf 52231030448159) (lf 69823350956079) (lf 436899747296051232) (lf 3244349)) (node (lf 127005875364007) (lf 127007486173319) (lf 1908965) (lf 138548129792016))) (node (node (node (lf 1122313) (lf 12080144436) (lf 1122313) (lf 1122313)) (lf 12953460911) (lf 1712273) (lf 17114783959)) (node (node (lf 47832446984211) (lf 136354475212896) (lf 47832446984211) (lf 47832446984211)) (lf 12819341499) (lf 14832853149) (lf 17249050849)) (node (lf 12953329821) (lf 1144019871287689390) (lf 59930430971941) (lf 3342663)) (node (lf 128104984289447) (lf 630851) (lf 1941613) (lf 136349911810076)))) (node (node (node (node (lf 548883) (lf 11274616867) (lf 548883) (lf 548883)) (lf 3288703013) (lf 7315497029) (lf 16040911023)) (node (node (lf 112711552966797) (lf 136351656640566) (lf 112711552966797) (lf 112711552966797)) (lf 6863008549520194945170) (lf 52232775720983) (lf 2072701)) (node (node (lf 10805747849) (lf 138555109113976) (lf 10805747849) (lf 10805747849)) (lf 68723570810925) (lf 69825498701903) (lf 3227925)) (node (lf 29139809902597) (lf 680003) (lf 495453140528414758) (lf 3178861))) (node (node (node (lf 2483200005) (lf 15301640227) (lf 2483200005) (lf 2483200005)) (lf 1433647) (lf 7449731143) (lf 1153052362330144944)) (node (node (lf 3422740499) (lf 15033172035) (lf 3422740499) (lf 3422740499)) (lf 30239925518358) (lf 189122443157590) (lf 1139548160517701820)) (node (lf 51129505521685) (lf 139100905906333) (lf 1008928926708973774) (lf 3309863)) (node (lf 30239724216359) (lf 56630687948871) (lf 66527500738601) (lf 92368640737296))) (node (node (node (lf 2617434119) (lf 13087604776) (lf 2617434119) (lf 2617434119)) (lf 16040452263) (lf 15101206735) (lf 2056419)) (node (node (lf 12147925139) (lf 123159664394326) (lf 12147925139) (lf 12147925139)) (lf 1482921) (lf 53332555816989) (lf 9408965512754617893054)) (node (lf 1318945) (lf 69823216705567) (lf 1153045214564942032) (lf 3211583)) (node (lf 8486285992611741450374) (lf 15637995717) (lf 2040041) (lf 10940022812))) (node (node (node (lf 9731907719) (lf 125356405981236) (lf 9731907719) (lf 9731907719)) (lf 12953460905) (lf 5839151123) (lf 16577650871)) (node (node (lf 47832446984199) (lf 15301697636) (lf 47832446984199) (lf 47832446984199)) (lf 12550824091) (lf 15101304989) (lf 17249018049)) (node (lf 12953329809) (lf 35738356162593) (lf 468429893160960036) (lf 3260747)) (node (lf 368675) (lf 12175328519692063703106) (lf 13429788191944845393964) (lf 1335326)))) (node (node (node (node (lf 1335429) (lf 12214255651) (lf 1335429) (lf 1335429)) (lf 7315234853) (lf 15906513101) (lf 140203773452495)) (node (node (lf 96216999387271) (lf 13087801408) (lf 96216999387271) (lf 96216999387271)) (lf 29140413874196) (lf 423386749323591702) (lf 68727664902204)) (node (lf 87970997764232) (lf 106115557187741) (lf 69825364418639) (lf 3162391)) (node (lf 55528894341157) (lf 1728707) (lf 127008828350631) (lf 3211631))) (node (node (node (lf 10000343173) (lf 1335403) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 16040730831) (lf 1153051262549885104)) (node (node (lf 10403111059) (lf 15435874371) (lf 10403111059) (lf 10403111059)) (lf 16577388695) (lf 4501428942933745877018) (lf 69827243663423)) (node (lf 121506840682651) (lf 1564735) (lf 1144036915530088654) (lf 3244331)) (node (lf 56627600613383) (lf 14430101703) (lf 128108608659625) (lf 9664225296))) (node (node (node (lf 11208302727) (lf 126455112319016) (lf 11208302727) (lf 11208302727)) (lf 26941189333009) (lf 123709085573265) (lf 1859763)) (node (node (lf 1220741) (lf 15772336214) (lf 1220741) (lf 1220741)) (lf 16711688361) (lf 68725987057693) (lf 141304359002305)) (node (lf 35736342749201) (lf 96111964126363120197550110) (lf 1153045214564843680) (lf 3350935)) (node (lf 468400752277372964) (lf 14027366537) (lf 893035) (lf 105563585773596))) (node (node (node (lf 11342520455) (lf 136351522422836) (lf 11342520455) (lf 11342520455)) (lf 1466419) (lf 1728659) (lf 2056315)) (node (node (lf 14429642899) (lf 139653278580836) (lf 14429642899) (lf 14429642899)) (lf 35738222026781) (lf 16980353229) (lf 3162371)) (node (lf 1335331) (lf 35738289143840) (lf 128108474179749) (lf 3211601)) (node (lf 10994736881380318609442) (lf 1925325) (lf 16980484301) (lf 12885426206)))) (node (node (node (node (lf 1597575) (lf 548899) (lf 1597575) (lf 1597575)) (lf 11879686285) (lf 15906611405) (lf 16040960209)) (node (node (lf 1187857) (lf 126456722931776) (lf 1187857) (lf 1187857)) (lf 12685058197) (lf 122609976533143) (lf 141304224768221)) (node (lf 10404369013426366930962) (lf 139100906021021) (lf 123710025195735) (lf 3293463)) (node (lf 99517145063557) (lf 1679557) (lf 8781695141208057757862) (lf 3342703))) (node (node (node (lf 13221601413) (lf 16912449571) (lf 13221601413) (lf 13221601413)) (lf 4228243471) (lf 16040845519) (lf 811091)) (node (node (lf 29139004465171) (lf 1597547) (lf 29139004465171) (lf 29139004465171)) (lf 1581239) (lf 14967070931) (lf 69827176415294)) (node (lf 8117288054694580748428) (lf 35738356211759) (lf 3579091739248066953248) (lf 3178801)) (node (lf 88859811120685952352403462) (lf 14430036103) (lf 16712016103) (lf 125353990062096))) (node (node (node (lf 11208417415) (lf 138549740404776) (lf 11208417415) (lf 11208417415)) (lf 35737416572945) (lf 14027432081) (lf 16712130791)) (node (node (lf 12147925125) (lf 125359358771296) (lf 12147925125) (lf 12147925125)) (lf 4228358203) (lf 15101305051) (lf 17249067201)) (node (lf 53328528777233) (lf 140200686117039) (lf 15504023779) (lf 3342661)) (node (lf 97318121824421) (lf 127556637982856) (lf 1941739) (lf 123155772080156))) (node (node (node (lf 1122437) (lf 12214362166) (lf 1122437) (lf 1122437)) (lf 3959873587) (lf 14832672917) (lf 8523833435)) (node (node (lf 118209782145171) (lf 138553901154406) (lf 118209782145171) (lf 118209782145171)) (lf 68723570860061) (lf 9298167940976811278492) (lf 3252619)) (node (lf 811043) (lf 12953575601) (lf 1062975421309026468) (lf 3293529)) (node (lf 1925293) (lf 1794243) (lf 9298226494919463764140) (lf 15033171998))))) (node (node (node (node (node (lf 155655) (lf 16643981342) (lf 155655) (lf 155655)) (lf 1925307) (lf 6241787981) (lf 13503584176538449985582)) (node (node (lf 86321394720901) (lf 126456051843126) (lf 86321394720901) (lf 86321394720901)) (lf 12148170899) (lf 14765555860) (lf 17114816731)) (node (node (lf 1237141) (lf 16913358972) (lf 1237141) (lf 1237141)) (lf 68723839311917) (lf 53332690001999) (lf 3350935)) (node (lf 1351717) (lf 1597507) (lf 56631493189671) (lf 3211615))) (node (node (node (lf 1409359877) (lf 14362632278) (lf 1409359877) (lf 1409359877)) (lf 15906349229) (lf 7449747535) (lf 17248886961)) (node (node (lf 1204243) (lf 139650862661696) (lf 1204243) (lf 1204243)) (lf 34638307581975) (lf 1108007568553853078) (lf 1153060609606910172)) (node (lf 119859250946194) (lf 103915996946589) (lf 140202699612375) (lf 3309861)) (node (lf 8412526037914533249156) (lf 15369609413) (lf 66527500755045) (lf 9663922192))) (node (node (node (lf 1543577607) (lf 100066832859176) (lf 1543577607) (lf 1543577607)) (lf 11879702671) (lf 53331750412305) (lf 2023651)) (node (node (lf 12147925139) (lf 16913031292) (lf 12147925139) (lf 12147925139)) (lf 12953493673) (lf 9224371956933029675162) (lf 9445881521099733975230)) (node (lf 2287540397372235497486) (lf 69823350956063) (lf 123710025113761) (lf 3277117)) (node (lf 127005875298439) (lf 127008023044231) (lf 15638241449) (lf 139647641436176))) (node (node (node (lf 22541129293831) (lf 13087703092) (lf 22541129293831) (lf 22541129293831)) (lf 11879702673) (lf 15101206673) (lf 17114783927)) (node (node (lf 30238650327047) (lf 138553498501216) (lf 30238650327047) (lf 30238650327047)) (lf 12685107379) (lf 139103053766813) (lf 17249050817)) (node (lf 15100813469) (lf 1581121) (lf 59930162274341) (lf 3162443)) (node (lf 11342766217) (lf 745549) (lf 68726792429645) (lf 138548935098396)))) (node (node (node (node (lf 9518817198302440767492) (lf 11275624488) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094042157) (lf 7315628109) (lf 17114718415)) (node (node (lf 918828891648401540) (lf 138550679928886) (lf 918828891648401540) (lf 918828891648401540)) (lf 1482805) (lf 48934106488855) (lf 68727732019293)) (node (node (lf 1319061) (lf 139654620758136) (lf 1319061) (lf 1319061)) (lf 68723570810909) (lf 69825498701855) (lf 3277077)) (node (lf 55528894308389) (lf 811075) (lf 468430992672604198) (lf 3260781))) (node (node (node (lf 4630683653) (lf 15302156388) (lf 4630683653) (lf 4630683653)) (lf 3288719399) (lf 7449862223) (lf 1071986469257216176)) (node (node (lf 5570224147) (lf 15033983072) (lf 5570224147) (lf 5570224147)) (lf 34088551759894) (lf 6376104027) (lf 1153060608667254972)) (node (lf 51131384602653) (lf 7084401006900703232156) (lf 1144037465621479638) (lf 3326247)) (node (lf 56628003282983) (lf 56630687883271) (lf 15638257893) (lf 98965710602256))) (node (node (node (lf 4764917767) (lf 117659019165736) (lf 4764917767) (lf 4764917767)) (lf 16040583343) (lf 1712335) (lf 2056403)) (node (node (lf 10537312389) (lf 125358687682646) (lf 10537312389) (lf 10537312389)) (lf 16711590057) (lf 68725718605853) (lf 141304359002361)) (node (lf 18144022470673) (lf 34638307647519) (lf 1013431976714698912) (lf 3244351)) (node (lf 8486322024707295297670) (lf 13356277897) (lf 16712016041) (lf 92369446043676))) (node (node (node (lf 9731907719) (lf 126455917625396) (lf 9731907719) (lf 9731907719)) (lf 11879653521) (lf 12470404365078690807826) (lf 2039929)) (node (node (lf 10256632915856606773254) (lf 15772450916) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 16845856923) (lf 139103322218701) (lf 141303956119745)) (node (lf 15100813457) (lf 35738221944865) (lf 486444291670442020) (lf 3293515)) (node (lf 385059) (lf 1695949) (lf 16980484325) (lf 11274616862)))) (node (node (node (node (lf 1597573) (lf 12215148598) (lf 1597573) (lf 1597573)) (lf 7315365933) (lf 14832738501) (lf 140203773452463)) (node (node (lf 113809185431687) (lf 117660629778496) (lf 113809185431687) (lf 113809185431687)) (lf 270245118056103956) (lf 396364601467912214) (lf 68727664771132)) (node (lf 32437673631771) (lf 139101174472891) (lf 69825364418591) (lf 3211543)) (node (lf 55528894275589) (lf 1859779) (lf 131407143297191) (lf 3244399))) (node (node (node (lf 11074084997) (lf 1925283) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 14966972615) (lf 1007715)) (node (node (lf 14161240211) (lf 15436636262) (lf 14161240211) (lf 14161240211)) (lf 9076653868811560468630) (lf 14967087323) (lf 69826438225983)) (node (lf 88521223348365) (lf 35738356244535) (lf 1843297) (lf 3260715)) (node (lf 56628540203047) (lf 15503843527) (lf 16712016103) (lf 13087408144))) (node (node (node (lf 13355786375) (lf 11275165736) (lf 13355786375) (lf 13355786375)) (lf 35737416622097) (lf 14027448465) (lf 1728691)) (node (node (lf 1482901) (lf 136353804124246) (lf 1482901) (lf 1482901)) (lf 2040001) (lf 68725718491165) (lf 17249067257)) (node (lf 53328528793617) (lf 96114251527134608856825886) (lf 1153045214430625952) (lf 3227973)) (node (lf 468396903785332744) (lf 15637979273) (lf 909419) (lf 10469531676))) (node (node (node (lf 9731907717) (lf 138550545711156) (lf 9731907717) (lf 9731907717)) (lf 3691421747) (lf 14698602707) (lf 8523849851)) (node (node (lf 12282159239) (lf 15435915366) (lf 12282159239) (lf 12282159239)) (lf 68723839311931) (lf 14832738461) (lf 3187075)) (node (lf 303139) (lf 292768064666468384) (lf 1062977070778040516) (lf 3260753)) (node (lf 1433773) (lf 1695939) (lf 16980484269) (lf 548894)))) (node (node (node (node (lf 1335443) (lf 1597475) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 8707854109071898083468) (lf 16040927441)) (node (node (lf 7674566190327676371080) (lf 12885778496) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12148056213) (lf 1108007568553951430) (lf 139105067180221)) (node (lf 120407060603027) (lf 139101174472885) (lf 140202833862875) (lf 3244315)) (node (lf 125906229502117) (lf 15369609413) (lf 9076843046387410583718) (lf 3252619))) (node (node (node (lf 11074183301) (lf 16912769148) (lf 11074183301) (lf 11074183301)) (lf 7449600047) (lf 14966972559) (lf 811059)) (node (node (lf 29139004465157) (lf 1925315) (lf 29139004465157) (lf 29139004465157)) (lf 16711688375) (lf 16846151899) (lf 69826371108926)) (node (lf 8117414157133615939732) (lf 35738356211743) (lf 436900847076180000) (lf 3211569)) (node (lf 127005338443943) (lf 15503777927) (lf 136904835915945) (lf 126453501706256))) (node (node (node (lf 13355901063) (lf 139649252048936) (lf 13355901063) (lf 13355901063)) (lf 11215841098488869093392) (lf 15101206733) (lf 16712130775)) (node (node (lf 1237015) (lf 126458870415456) (lf 1237015) (lf 1237015)) (lf 4228341811) (lf 139103322218715) (lf 141304358772929)) (node (lf 53330676293661) (lf 140200551866551) (lf 8634112179769926238370) (lf 3211591)) (node (lf 92919941079177) (lf 127557309087880) (lf 1958123) (lf 125354795368476))) (node (node (node (lf 11342520453) (lf 13087719478) (lf 11342520453) (lf 11342520453)) (lf 3691405331) (lf 14765670596) (lf 8523833403)) (node (node (lf 118209782145159) (lf 139653412798566) (lf 118209782145159) (lf 118209782145159)) (lf 35738221977645) (lf 1826911) (lf 3260675)) (node (lf 1351843) (lf 12953559217) (lf 1062977070777794724) (lf 3178845)) (node (lf 1433763) (lf 1925339) (lf 1957999) (lf 15301640222))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x544489c33f06e9 0x22042558882922b 0xeb42838492922f 0x1ab427c87e49233) (w 0x1af248dc2f10602 0x247e1a9891d8cee 0x248611082230275 0xd661ac835d0411)) (q (w 0x8a491c6390d79 0x155a492c07300fa 0x106c04749278dbe 0x1994294849e9253) (w 0x163c31f82ac9257 0x24be287891e925b 0x7d41a881ad0551 0x1bf439187350332))) (q (q (w 0x3c37a86fb0dee 0x192c32a859a9263 0x24404b80a09267 0x193c36149358802) (w 0xba409349378c92 0xaaa09ec13d0282 0x24ee35e89398c76 0x120249ec6410929)) (q (w 0x2506353893f8c9e 0x3ac4a1c2770555 0x251e34086a6928b 0x1a5a4a4c6650945) (w 0x3ac24b494b8cee 0x128432484a6929b 0x129e29083b50943 0x3744a7c3a30905)))) (q (q (q (w 0x228c16c884892a3 0x2556367894692a7 0x21224abc6450d4d 0x162a4acc2cd0592) (w 0x1b54355495b8ab6 0x35c240495d8d02 0x258616b895292bf 0x229c44d85ef128d)) (q (w 0x1e8c3b44963914a 0x2584169885a92cb 0x1e643c7495392a6 0x25860b887fc8f1f) (w 0x1aaa4b3c4610a99 0x1b7c2a849698d02 0xb34168885a92d7 0x25be255854292db))) (q (q (w 0x18a4b8c6cf0ce5 0x17bc2bb4973877a 0x15da4bbc3a112eb 0xb0443d49798b96) (w 0x211a4bec84912f7 0x25f44bfc2bd05a6 0x26061dd84a492fb 0x11fa4c1c6390d71)) (q (w 0xb6443a4985873a 0x1aa24b6c96d108a 0xef425049878d02 0x262e1a086bc9313) (w 0x23724c6c6d312d1 0x5943e4498f8b4e 0x1c5c07749918fea 0x265606b87d09327))))) (q (q (q (q (w 0x8e611e82390551 0x155a11ec39d090d 0x9dc14a499788c2 0x266e06b88449333) (w 0x21d24cec0d710c1 0x17bc357499f81ae 0x1c0e381871c9343 0x218c38ec2d31089)) (q (w 0x35c43c49a392b2 0x1ce43c5876e934b 0x8a4d3c1f507da 0xc7c35549a9877a) (w 0x26b617886aa9357 0x1cee0fa87070e75 0x12024d7c16510c5 0x248c24949b188e2))) (q (q (w 0x26d631f856c9367 0x21a24dbc32b0d55 0x1c624dcc84f059a 0x34c4ca47198f3e) (w 0x26ee27c8480932b 0x26f642282c110c1 0x26f416682bb108d 0xf7420883de937b)) (q (w 0x20ec4618022937f 0x215c16088889187 0x13ec2fa86ae9383 0x270e1de84a489f7) (w 0xe7427b80cb090d 0xd7e1af8208938b 0x271e435817110c5 0x225a4d4c3931351)))) (q (q (q (w 0x22624e4c8cd02e2 0x1ff24e5c16702ca 0x179435749cd82ce 0x274628e8988939f) (w 0x1af24e9c1670229 0x1a0c26349d58cfa 0x1ce639c81f493af 0x276642882d911c9)) (q (w 0x276e25b84170801 0x277623d811f098d 0x8a4efc9230929 0x3d43fcc7ed0ff2) (w 0x8a4f0c7fb01f2 0x12624f1c0f701e6 0x278c44849e58956 0xc3c34b49e39196))) (q (q (w 0xa4a4f4c4d513cf 0x135434b49eb84ee 0x27be25c865893db 0x121a4f8c4f70479) (w 0x24941ce83e10826 0x249623984750802 0x100427185fd0c5d 0x12041ce83a10796)) (q (w 0x24961c989250906 0x27ce06a80c90045 0x452492c393124a 0x90c49249f58102) (w 0xb6416281c903ee 0x165c2c980610302 0xea424149f7876e 0x120c4ed848093f3)))))) (q (q (q (q (q (w 0x276e23884a313e6 0x21824f9c3410551 0x19624fdc2c505a2 0x3d4240828d0d3a) (w 0x41e23889db020e 0x2492146c33f06e5 0x164c0308181076e 0x1e8439845978b2e)) (q (w 0x1a7606081f50e16 0xf82492c3a10af5 0x27f61ce89db88b6 0x121a4ffc2770551) (w 0x18ec34b4a0189ee 0xfb44b287949407 0x262a502c60512cb 0x28264f98a078c76))) (q (q (w 0xd1c1bc4a0b8a12 0x1b0a507c159141b 0x1e7c37d4a118d02 0x822509c00f0e6a) (w 0x1a5a50ac31b0652 0x9dc1484a178612 0x286e31b856a9433 0x82250ec5090925)) (q (w 0x1c1218ec31d065a 0xa1c05c47058e0e 0x287e14486588e0f 0x1af2510c07907c1) (w 0x752511c3350cea 0xd044ff4a25831e 0x28a63418658944f 0x18b421885f90801)))) (q (q (q (w 0x18aa515c3930c66 0x17f410fc633043e 0x7840e44a2d8c56 0x1a241044a2f8486) (w 0x28ce181837a9463 0x164c51ac65d0ce5 0x28e62228544946f 0x1bee37e86fb001d)) (q (w 0x18b431984150bf9 0x28ee17886968dfb 0x1a4a51ec73b0f39 0x6fc1044a3f881a) (w 0x284e50981f4837f 0x7d2520c5e50d25 0x18fc15447358e6a 0x291631b85689487))) (q (q (w 0x8223b5c76b07d9 0x242a193c3270632 0x1b844884a478dae 0x9d41514a498dae) (w 0x293631d86bc9497 0x1bd637b86f5001d 0x28c237bc0df0931 0xcfc1574a318bc6)) (q (w 0x294634086c4949f 0x28f2517c181145d 0x1af411f86050676 0x9dc1564a538d72) (w 0x295e3468a4894ab 0xab252cc6e1146d 0xa4a52dc4970c82 0x1b5c4484a5d9406))))) (q (q (q (q (w 0x298633b89e894bf 0x217a531c6ed1149 0x21e2532c84f0a12 0xf040834a678dae) (w 0x80443c8a0b10d2 0x21cc0e488630d9e 0xb4416c82d710ee 0x6ac33982c513f6)) (q (w 0x1841c9865d0302 0x27a083c5950b26 0x1b84319459580ee 0x29ae370867294d3) (w 0x6ac3768a271149 0x29640838a49111e 0x164c32e8673058a 0x296619f89fe820f))) (q (q (w 0x29b63c587790895 0x128a537c1530a7d 0xbb432c4a7188e2 0x20144fb4a7385de) (w 0x29d61a386bc93ef 0x19dc16b892f10f6 0xb144fb81070a1e 0x7dc4858596820f)) (q (w 0xb1416c8a2f0392 0x41c2cbc0610302 0x16560438594820f 0x1f524fbc25d06f5) (w 0x18e42494a77861e 0x41e36b810694f3 0x19ca53dc92f0fe1 0x41e2c9865d020e)))) (q (q (q (w 0x121a2c9c6eb11d1 0x29fe2b48a7d8732 0x165a540c4710905 0x29d22cbca370dae) (w 0x18fc2b54a378a2e 0x18b2542c2951507 0x269a543c633082a 0x167a08cc1170232)) (q (w 0x2a2632e85b10aba 0x127a30bc6170411 0x147424f4a8b8a42 0x11e42524a8d88ee) (w 0x2a4633680fd151f 0x18d2549c0fd1185 0x8222c8c6310b22 0x50218ac3150642))) (q (q (w 0x180c4d34a958446 0x18f42c74a978c02 0x2a6e2ae859a9533 0x155a54ec517123d) (w 0x2a862778a9f88b2 0x1552551c5e50d51 0x14842aa4aa588a6 0x13842a84aa788a6)) (q (w 0xeac2d144e18a3a 0x2a6654c84969553 0x15b2555c3ab0b1d 0x17bc3544aad8732) (w 0x2ac602b859e955f 0x1b12559c0d70905 0x198c2d18ab58c9a 0x2ae633485a2956f))))))) (q (q (q (q (q (q (w 0x3a55dc4711565 0x198c2cd47058e0a 0x2afe28e84a0957b 0x16321afc36106bd) (w 0xefc1ef4ac18ab6 0x2b1629189489587 0x2b1e00980110201 0x1b12564c55b0b1d)) (q (w 0x16e41ef4acb9462 0x13ac2404acd88c2 0x17c41cf8576959f 0xc8c18b820895a3) (w 0x2b5601c848295a7 0x2b3256bc6770d75 0x19dc51b4ad9877e 0x223c18487d295b7))) (q (q (w 0x1b1c3088a3095bb 0x3ac4474adf8d96 0x19342be4ae19012 0x19143654ae38d4e) (w 0x3ac44346c98d92 0xa1c08046cb9002 0x88c0d241018506 0xf44944ae58076)) (q (w 0x2b960bf8ae49253 0x18620e5c1810395 0xe4c1e446198bbe 0x157e1cb855e8793) (w 0x73a0e4c1810391 0x6040e641cf8302 0x17f62ee85fc839b 0x68a0d2c17f0349)))) (q (q (q (w 0x5fc0d341a382fe 0x6a60bf81a8834f 0x17b2573c65f0ce5 0x17542f545ed8baa) (w 0x6f60bc81bc8bd7 0xa020ddc1790375 0xe34237428182f6 0xec61c583b088df)) (q (w 0x181a1d9c38b0765 0xe241cd46078bae 0x18162eb86048737 0x278a0ccc1770331) (w 0x58c2ca49e39086 0x293e0758a4e8b2b 0x2a5a515c1fd1455 0x7449a4a978bae))) (q (q (w 0x24c60bb8930926b 0x3a380c701001d 0x1bfc00746f98df2 0x1bfe39881f4801f) (w 0x7d2398c73303e9 0x1d0414041f58e6e 0xa063a182808e67 0xfb239bc76707d9)) (q (w 0x1db41f647418ed2 0x1d9e3b783ec8e87 0x11ba1f6c77107d9 0x1e843a5446f8ef6) (w 0x1c563d087148e97 0x1cda37fc7a10dfd 0x1e8c37c47378f42 0x1cc63d187308df3))))) (q (q (q (q (w 0x1c323a0c7a30e81 0x1e7c392470d8f3e 0x1cae3cf872a8e4b 0x1d823abc79f0ead) (w 0x1e7c39947618f3e 0x1d663cc87588e67 0x3a3b4c7990eed 0x1e640fa400f8f32)) (q (w 0x1d0e3cc874283eb 0x1c82388c78b0e21 0x1e2c3ad47218f16 0x1d8e3c587628eb7) (w 0x1df23b6c78b0ef1 0x1e2c3c1476f8f16 0x1dde3c587888ee3 0x1d9a380c78b0e01))) (q (q (w 0x1d5439747678f16 0x1c4e3aa87128e5f 0x8a3aac8bf0045 0xe5401143f787ee) (w 0xe461c88022872b 0x8a3bcc81f0045 0xe1c011477b917a 0xe4e1c98022870f)) (q (w 0x8a1cbc3970045 0xff401143f187e2 0x1df6426802287fb 0x8a3c1c8b30045) (w 0x231c0114789912a 0x1e6646580228f17 0x8a3cfc8ab0045 0x22dc01147a190fe)))) (q (q (q (w 0x207e45780228f47 0x8a426c8670045 0x1f6401147b78f6e 0x8601084008047) (w 0x10023ecc8230801 0x742004017802e 0x100641b87d8803b 0x157a3aac8370ea9)) (q (w 0x5d43bc455f830a 0x1dee41a877a8ef3 0xe5a1c3c821070d 0x203c3be4397830a) (w 0x1e0e41787828efb 0x1e2a3c4c81b0f11 0x210c3cc478b907e 0x1e7e413879e8f33))) (q (q (w 0x1e8a3d0c8170f41 0x20ac40f47a39062 0x207e409884c8fb3 0x8a3d5c7ab0f6d) (w 0x4449a40238f9a 0x208e0c78a848f6f 0x213600e80170729 0x219e23a89370c1e)) (q (w 0x21fe07b80f30f11 0x194c34d85e50af9 0x225624384830992 0x15c2455c33f1289) (w 0x26d414848af831e 0x149442648b3831e 0x11cc2ee85f510ce 0x13ac240894108ea)))))) (q (q (q (q (q (w 0x219e0398ad8909b 0x22de23a83a30729 0x22f62758481090e 0x22fe18083030fcd) (w 0x231e13d82791425 0x232e14c8293031a 0x24d62e283a107c1 0x8446149b588c2)) (q (w 0x2a164818017003a 0x171423083a507c1 0x3dc079839095b3 0x3dc07988c295d3) (w 0xcfc07582aa95d7 0x2bbe335859e95db 0x149400e4af18382 0x89c3554af38a3e))) (q (q (w 0x2bde1a9894495eb 0xdea57cc34706e9 0x3543be4afb8602 0x17441ef4afd8192) (w 0x2be2580c46115ff 0x10344d34b038602 0x15ac2b685d50422 0x16ec304862c960b)) (q (w 0xd1c19f8890960f 0xc0c18487d09613 0x2c36229854c9617 0x11d41c84b0f8a4a) (w 0x1df2588c48712be 0x2452589c0f701e6 0x3cc40f4b158612 0xc0448a4b1781ee)))) (q (q (q (w 0x2c6e0e0859a9633 0x1a4a58ec3990909 0x284a58fc56b0c6e 0x1b1a590c1af036a) (w 0x140c4ea4b238d02 0x2c9632784a493ab 0x14fa593c1b31581 0xeec2d145058a0a)) (q (w 0x2cae13f82aa9653 0x2c8a281c5030a7d 0x149c5424b2d8cca 0x2cc60c382a2965f) (w 0x140a599c6850d55 0x106c0484503899a 0x2cde06d8480966b 0x6cc2c74b3989f2))) (q (q (w 0x1afa59ec55b1677 0xe1a59fc3530a1e 0x24aa5a0c0cd01ba 0x13d44c24b43876a) (w 0x740108788968b 0x18ec1544b47802e 0x2d2e06f84a29693 0x1e625a6c1b10559)) (q (w 0x2d3e4858017003a 0x21e04380790149 0x1af25a8c6d51645 0x1a54482434d869a) (w 0x1d425a9c5d50bb6 0x1d4616e835703ea 0x1a4a5aac0bb0901 0x19ec34b4b578bb6))))) (q (q (q (q (w 0x2a4a17ec2fd16b3 0x8d435d4a9381fe 0x8d435f4b5b8462 0x1b544c34b5d8462) (w 0x1cdc3c685ec96bf 0x1754108840916c3 0x2d862ea8b6096c7 0x8c41178b4916b5)) (q (w 0x2d9630286b89693 0x98613086ff0e79 0x1dca5b3c02f0ae1 0x127a3b9c44b0e6e) (w 0x17b25b4c6690776 0x1c143ae4b6b8422 0x2db61c4802f0736 0x28425b7c66d14e1))) (q (q (w 0x17642b54b718da2 0x2dd63688b2c96e7 0xb7e16f87330e69 0xaa2399c63f0b1d) (w 0x17545ab4b778462 0x5e40bb81d696af 0x2dee107869a96f3 0x18ba5bec2f716b1)) (q (w 0x158c3214b7f8b72 0x2e063348a708ac7 0x2b025c1c04f0b1d 0x15aa5c2c235045e) (w 0x10bc2c54b878ab6 0x1345c14b898856 0x2e2e202839a9707 0x15a25c6c6090c65)))) (q (q (q (w 0x4740a44b8f8ab6 0x2d9e0c88b669723 0x2e4e1f583e70895 0x2e5644786e710f5) (w 0x2e5e205840f0ae1 0x2e6646286e71125 0x17545b5873b0f25 0x176c2eb86b88f27)) (q (w 0x2e6e3ad839a96d7 0xcec5cec67f0d79 0x1b4437388a6973f 0x229436e89109743) (w 0x18243644ba19742 0x16e4232862e9747 0x2e9e1dd8598974b 0x2e0a5d4c6090b72))) (q (q (w 0xbc41ba4bab8ab6 0x2ebe3558335175b 0x14342a184270d71 0x2dce2ea8b729763) (w 0x2ece2f4820f0d29 0x2cda5dac33b06e9 0x1a3c2b14bb788e2 0x291652286948d1f)) (q (w 0xdd25dcc0430721 0x2e425ddc2f70672 0x286c5d942338466 0xb40eb4b918bd2) (w 0x8400e87829767 0x8445bd4bbd802e 0x2efe30486cc96f7 0x24725dbcbb70fa5)))))))) (q (q (q (q (q (q (q (w 0x13fc48e4bc18a1e 0x11c406d84849787 0x2ee60bf8bb8978b 0x2d1a5e3c4ff0941) (w 0xeac5e34b479142 0x1b325e4c0df178f 0x9c43d84bcb8cea 0x2f3e1a18378979b)) (q (w 0x2f462ea85d90ad1 0x1f225e9c67f0d75 0x105c27e4bd589f2 0x183c5084bd78906) (w 0x2f6e2fb898697b3 0x1b444b44bdd8652 0x2f7e010839292d3 0x166a5f0c79d0c09))) (q (q (w 0x2ed25f1c5b90c12 0x96439c4bb585ee 0x7142cd4be584a6 0x1b445ee4be78c1a) (w 0x5c00e879e97d3 0xdd25f5c8d50042 0x1b325f6c2f7066e 0x2a4c2514bef8c9a)) (q (w 0x3fc2524bf18cda 0xf6a5f9c66d077a 0x14c542845b073a 0x2d0c24f84a50a4e) (w 0x2fd61de84710cca 0x1b1a5fbc6771315 0x1a043688bdd06be 0x281e50382aa97f3)))) (q (q (q (w 0x2fee36e835915bd 0x9a413283591595 0x156c2b64acb8dba 0x2c9c216858e97fb) (w 0x2ffe0d9855b0b52 0x2b2c2dc8609150d 0x120a600c6dd0c12 0x11c45b44c03873a)) (q (w 0x30161dd83de96d3 0x116c5424c078b72 0x1a143544c09889e 0x303600e8bb89817) (w 0x1824361864d0b35 0x1662607c5b70dae 0x182408386c30c9a 0x303e36b85b7181e))) (q (q (w 0x14fa50bc4d5142d 0xedc2d04c118d22 0x845a74c138c16 0x1b5c5734b4f9216) (w 0x305e2ff86be982b 0x14fa60cc4490a89 0x9941044c1b89aa 0x1b0c4854c1d84d2)) (q (w 0xd6260fc5df0bc6 0x194c2cf4bdd97ba 0xef45ef4c218952 0xc241ba4bdf876a) (w 0x10142b44c23867e 0x309e0668392984b 0xf7a614c47112a1 0xd045034c2b80de))))) (q (q (q (q (w 0x60c5148400940f 0xf7a514c3970726 0x722616c46500f2 0x9362cf8599049a) (w 0x1be037846507bd 0x30be25b844f0a61 0xf62618c5e10abd 0xde2619c3df0072)) (q (w 0x3342414c358682 0xef41e68393186f 0x2a8a61ccc2908e2 0x17343394aa385e2) (w 0x30f623c83949877 0x28b261fc6770d71 0x13d44a34c418c1e 0x1b5c3394c438bea))) (q (q (w 0x195c1514c458cb6 0x312623e82a2988f 0x181a5e7c257179d 0xde251ec1b7147a) (w 0x313619e8c4b970a 0x150a627c33f0555 0x1441d84b899712 0xcf40db82a898a3)) (q (w 0x31560dc82ac98a7 0x315e21384230b15 0x96c1bd4b899712 0x316e293849e98b3) (w 0x317630485b90b31 0x166a5d4c6651751 0x196c35885990b2e 0x317e18186948b2f)))) (q (q (q (w 0x26a630c3a10349 0xf22631c43f00b2 0x199c5284c65886e 0x31a627f86bc98cf) (w 0x121a635c6e50d4d 0x17bc3534c6d89d6 0x198c3048aca98df 0x2ac602a8ab09597)) (q (w 0x15a2638c0f50ef9 0x3ec2514c738bca 0x31de1d1877c98eb 0xe5263cc6d514a1) (w 0xe8c6304c7b80e6 0x31f6239848498c3 0x31fe2f9819f0af1 0x41e2cc81070b35))) (q (q (w 0x32060ac850b0a85 0x1292641c55d0af1 0x31842434c8588e2 0x32262228630990f) (w 0x322e19284f912b9 0x19742d8855d020d 0x323e10a8b60991b 0x11fa648c3bb07b1)) (q (w 0xe8423f4c9388e2 0x325e27586ae992b 0x321264cc4610c69 0x2dec1bd4c9b81fe) (w 0x11842aa4c9d860e 0x5e40bd82a8993f 0x328e1d1847e9943 0xe1a652c6eb0a99)))))) (q (q (q (q (q (w 0x328c2408ca78166 0x32ae25d84c31953 0x162a653c0d5194d 0x17fc30488b50b4e) (w 0x190c33b88c90d86 0x22c41c7838d0716 0x29be2858a6e995b 0x32be25d84c10aa1)) (q (w 0x121a658c30f13d5 0x32d606c8cb38746 0x259a65bc33f0fed 0x32e625d84c10dca) (w 0x232465dc6770c85 0xe342a686db197b 0x118465fc277071e 0xe341c5894c9983))) (q (q (w 0x330e255894d8fee 0x198c5df4cc59152 0x331e1db8598977f 0x15b2664c6630c2a) (w 0x18243614ccb8b5a 0xe2c50e4ccd8cc6 0x8bc34e4ccf871a 0x19ec0af853916f6)) (q (w 0x190c1ba83730526 0xe3413b830313fe 0x3400288b9103a 0x330c43e4005871e) (w 0xe8c5008016801b 0x1a7645d83870242 0x1f5c46283031229 0x2aec27b84f510ca)))) (q (q (q (w 0x1a74010839d090e 0x11c445d8b430fee 0x9dc321469d994e 0x28b2500c38f071a) (w 0x10f408a843307ae 0x2d401081350942 0xe841c384fd17be 0x21945598951082e)) (q (w 0x1a3433b86f31402 0x11c433788bb1042 0x224c34e88c9194e 0x15a4107879287af) (w 0x2e7c1ba8379189a 0xe3c1c4881d0b4e 0x22d21f2c34107ca 0x128427f83e50cd2))) (q (q (w 0xe1c5ef80b5094a 0xe841d1815f1162 0x13e427a84830fae 0x22ec41083d7118a) (w 0x1a744648ca708e2 0x329c2408893115a 0x22b400688a908e2 0x32a21ebccab10fa)) (q (w 0x59c09043e588e2 0x1a763348ba6882f 0x2dee1c6838b0935 0x22f44328cc11189) (w 0x3ac5bd84ff12be 0x105c3fb80b3016e 0xf961f288a91042 0x105e08a808305b5))))) (q (q (q (q (w 0xe8c1c38b11016a 0x19bc65384871042 0x21f465583d707ca 0x183c29286c887cb) (w 0x48c01082eb174f 0x5c1c34c4d8242 0x33062298ca98042 0x1b6c27484ed1899)) (q (w 0xc244a54c4d9176 0x13b446287d71987 0x313446484c909d6 0x224c65583d707ca) (w 0xf96285853e87af 0x482626c18f17f9 0x1f408a4cd182ca 0x1292668c38719a2))) (q (q (w 0x63c6654cd38cd2 0x120a665c38f0712 0x11c46538cd58742 0x335c66588b099af) (w 0xb4c42582c910ca 0x8940d14cd787ae 0x24942bb807d19b3 0x22c42ae83a1136a)) (q (w 0x16942d585ad116a 0xe8444a4cdb9096 0xa444588187112b 0x1f5c1878cdb1166) (w 0x22b427584ed118a 0x9dc65383890956 0x335266dc84b10ca 0x22c406f8cd1016e)))) (q (q (q (w 0xe341c58ccb092e 0x336c1648865194e 0x32ac1648cd71152 0xf5c169884b10fa) (w 0x335e19286ae99a3 0x22c466582d31095 0x121c16488650742 0x19a44c04cdb994e)) (q (w 0xe3c1c58b3a9303 0x337e19286aa99bb 0xf5e6688cdb07ad 0x30ca660c45f1981) (w 0x22a2668c3bb08c2 0x13e43564cdb88e2 0x338e33a864299c3 0xe1a672c38f071a))) (q (q (w 0x1aaa06cc0b301b2 0x142c5bd4ce789d6 0x13e46594ce981d6 0xe1c0908cb381aa) (w 0x504019811499d7 0x32ac6754033819e 0x33b61da84a499d7 0x22b2677c65f0945)) (q (w 0xc041ba4cf189d6 0x33d62e68c4499e7 0x57c1688cf310c9 0x33c465b84f90fae) (w 0x224c05980b70902 0x13d44d84cb785ae 0x33de2de8a3499e3 0x230443e8cb719d5))))))) (q (q (q (q (q (q (w 0x2f5c2404cb787ae 0x2f5c05b812097af 0x33a43fb4ca7994e 0x21f423888a919d7) (w 0x33e61c380d9129e 0x33ee45a8cdd1095 0x32ac65b8cf9194d 0x14a46774cf9915a)) (q (w 0x24bc67488c91152 0x2d43fb8c030042 0x329c06c8cf9016e 0x2304655887d1176) (w 0x22b465b88c507ae 0x2de0ac853e816b 0x330206cc25d06f1 0xbac56f4ca79176))) (q (q (w 0x15540b3812303f6 0x2192175c821194e 0x2b7e33b82d11402 0xbaa660c6771401) (w 0xbae464865b0db2 0x1fdc45480eb0935 0xe341c5852319d3 0x2fdc4644cf989fe)) (q (w 0x33fe27f8cf919fb 0x2d467f8adf05d5 0xf5c4608cb7118a 0x224a05ac87d1956) (w 0x230405a82eb85ae 0x16c451a40b587ae 0x127c02f84a287af 0x157c5398126946b)))) (q (q (q (w 0x130400c85c90b7a 0x22ec238865f146a 0xf0c250455f816a 0xcfc0ac83788787) (w 0x197c2388a348b93 0x32ae32f8a6a95bf 0x7265bc4330039 0x1294250843308ee)) (q (w 0x17432f83df137e 0x1bac3394d0180aa 0x1fda682c65f1a07 0x1b8446488c5125e) (w 0x22b432f8673188a 0x17bc2bc4d079a0a 0x3406680859e9a13 0x157e43e855f1a0d))) (q (q (w 0x2dea685c05d0949 0x16dc6224b7b81d6 0x343e0af8cf29a1b 0x33dc67586eb1159) (w 0x33ae2af88a910fa 0x1bb44628bf71125 0xa745674d118dc2 0x19cc32286490d56)) (q (w 0x13fc5bd4d1389d6 0x22a445689670fee 0x155427f849a96f7 0x13c409a801d089a) (w 0xe2c5bd84bb0242 0x22b400c838d1176 0x4d645487f701d6 0x23244628adb1125))))) (q (q (q (q (w 0x4d436c86e30dde 0x2d445688a90fee 0x232209ac87d0abe 0xe842bb46ef988a) (w 0x34560d98a2696f7 0xb4416c88651096 0x196c46482d71126 0x21f42e68d178ce6)) (q (w 0x2fda675cceb116a 0x14246884d198a12 0x344436b88c89a23 0x346e05d82929a23) (w 0x22a409a8d1119d5 0xa4a09ac87d0abe 0x33ae13b855f8602 0x492688c4711689))) (q (q (w 0x26ea262c685098a 0x347e2388d1d81a6 0xef425084c10241 0xe0c08a4d218032) (w 0x3e468e8d208707 0x11c44e14d2188e2 0x32f2692c0f91a47 0x1294432866504ee)) (q (w 0x348423882c9118a 0x3e41c7838d077a 0x13fc3328cfc997b 0x348425084a5118a) (w 0x224c23880f9077a 0x193c3554cbd997a 0x21f465e80b49a43 0x130c25d8480997b)))) (q (q (q (w 0x230465e8cc49a4f 0x49209ac87d026a 0x131435582e91972 0x2d400c86e509d6) (w 0x32da092c135115a 0x1a9c2ab85510832 0x1204636864f0dca 0x22ec0b380d31a4e)) (q (w 0x22b409284f3016a 0x5c42a84125826a 0x3e44e844c58dd2 0x231456d87f693a3) (w 0x130436d8550996f 0x24543eb4cb98976 0x335265ec1670fee 0x32f465c4d278176))) (q (q (w 0x23244af88650606 0x12ec26188c5196e 0x1282261c9d11152 0x274607c83bd19fe) (w 0x34c4328b0b13d5 0xa8a65cc0bb01ae 0x219416684ed190e 0x7ec17682e91156)) (q (w 0x32e43fb8121024e 0x6446289d11152 0x4d445681250986 0x1202176c87d016a) (w 0x32c43eb44c389da 0x2ec06b80d310ca 0x154422c8af293a3 0x32bc09084ed124e)))))) (q (q (q (q (q (w 0x1fdc54e88c90dbe 0x274408a80f91152 0x1cc0b880191176 0x49446282ed1126) (w 0x2d443e8135115a 0x11d402b83948033 0x3254492803707b2 0x208423089b50742)) (q (w 0x4862388c94816b 0x1b6c4498cfd1189 0x155c27f86f10dca 0x7465341258a9e) (w 0xbb61d08486826b 0x194c64a492781ae 0x33ea05ac5c5016a 0x166a653c5b90ba2))) (q (q (w 0x9cc1218245156a 0x198c304821f0c66 0x97450688c90db6 0x5bc3fb88930f6a) (w 0x32be425814d02e2 0x212c66e88b5024a 0x219c45b895e824b 0x11e405c48b79042)) (q (w 0x32e607a80c7050e 0x21f465382cd0249 0x22dc1f0412588c2 0x16b445a884b0106) (w 0x118409285a50b4e 0x120205ac0b51162 0x11c44c0412588ea 0x22d42dc8cae916f)))) (q (q (q (w 0x746544caf99ba 0x16bc2e38cfa9953 0x17bc6054cbd8b4a 0x114c45d81349817) (w 0xc243eb41358826 0x232433b869709da 0x33ee37286db118a 0xe341c58aa719d1)) (q (w 0x22ec6544ce989fe 0x32a467485549953 0x13a4674c4dd026a 0x5c4378887d016a) (w 0x34a6122863099fb 0x212c2d6854b195d 0x33ec674454b9162 0x224c27484c90a96))) (q (q (w 0xb3405a887d19fa 0xf0e07c83c2816b 0x335423a807d0729 0xe841ec80571682) (w 0x17142308821136a 0x2b6603e8ad88a97 0x335205ac54b0169 0x1484654454b88ea)) (q (w 0xd041b94b418a3a 0x147c34384c6995f 0x10cc21a86c899d3 0xc0448a87f699f7) (w 0xedc1ec4cfd9126 0xe3c1c68cba9a57 0x1fdc48a88929977 0x1b6c292855502e2))))) (q (q (q (q (w 0x1f5c1878cbb1192 0x13b427488c51952 0x34b613b84eb09ba 0x4d669684dd0269) (w 0x5c467eccfd0fad 0x114c2a7886502ce 0x22a2696c865026a 0x14843fb88c915ee)) (q (w 0x34b64328d2d0a4a 0x2322697c171153d 0x21943fb8af719f2 0x2312698c87d016a) (w 0x2324654891f1a22 0x22a4291851d0fee 0x2d469684ff1a62 0x193c3534d3190fa))) (q (q (w 0x1046208841508fe 0x275e654847313ad 0xe342398ce3098d 0x117c65f4ce3871e) (w 0x34b46988ce31952 0x2d44328277026a 0x33f265fc01910fa 0x4d411e80d3098a)) (q (w 0x34c465f88c513ae 0x219409a80191a5a 0x329205ac87d016a 0x43c678413589d2) (w 0x33fc67c88c50a6a 0x1bac2ab81711126 0xfcc1f7813509d2 0x131632d8c3a826b)))) (q (q (q (w 0x21f24ebc65f1875 0x4d605a88c1026a 0x9dc65fc3410555 0x232457b87f699c7) (w 0x33c267cc51f19e3 0x22a467c8ca90a4a 0xb444324cf19682 0x344c65b4cf199e2)) (q (w 0x311468288c91152 0xb2e16588930b9a 0x31144628cc11191 0x219405a88c109d6) (w 0x153416585cd10fa 0x2d4460813519e2 0x2d446086eb10fa 0x4d60648386816b))) (q (q (w 0xa4205ac4610169 0x11e44c042cb8606 0x197c680824c996f 0x33062ae85bd0776) (w 0x21f2678cd1b1361 0x22b267cc5cd1a0e 0x1bbc43e80b51a32 0x1bbe67c88a90b9a)) (q (w 0x19cc68b865d1169 0x231437085cd10fa 0x26c2175c2eb0dde 0x113c31946ef81a6) (w 0x18d421a862c99f3 0x1d16386874499fb 0xf6267fc0bb13d5 0xed422785c50742))))))))) (q (q (q (q (q (q (q (q (w 0x32f665e887c9a03 0x13d42718d011951 0x30cc65c83869a0b 0x20c4258ccb10ca) (w 0xed422783df00e6 0x341e17588c10032 0x341c653c5a5194d 0x32a443e8d051162)) (q (w 0x21f2682c4f509c6 0x183c3154d07994e 0x4d466a4d138da2 0xf8432983b9006e) (w 0xe842bb857f07b2 0x345e1db83de826b 0x169c42588b50106 0x34b617588c10b5a))) (q (q (w 0x4d622785ef0269 0x28742f28d131191 0x4d44588d2d0ad2 0xe341c58d07089e) (w 0x2d4456838f0712 0x344e0af8374826b 0x32a468281351151 0xf6a09ac4f509c6)) (q (w 0x3e425080730866 0x354064847d07ee 0x1cc1fb4d05876a 0x192c1ef80b91a5b) (w 0xed425084a50866 0x3e407a83869a63 0x341c1d18d311a67 0x22a42388d050906)))) (q (q (q (w 0x13d465481350956 0x22b400c882109c6 0x4d617588c1016a 0x9444498b0b06f5) (w 0x7a416982cd029a 0x32a404184e5022a 0x61c69881ab1096 0x15b46538ac919ba)) (q (w 0x34cc4c088b50b4e 0x120c60188b10746 0xe24410838b19aa 0x231443e8019071e) (w 0x12ac4548471026a 0xbac46080b5115a 0x23144e8887c9a0b 0x65451e49d1826a))) (q (q (w 0x15b433d8ac90b16 0xe2c2d38cbb0c86 0x22e440e838d07d2 0xbac460838f0712) (w 0x34121f4c87d04ee 0x14449467b93a2 0x32b436686dd066a 0x9dc05a88ad09fe)) (q (w 0x182433185610cea 0x19dc46483e9116a 0x21f417588c11402 0x1b7427b8a2c800b) (w 0x2dc0a988930fae 0x14fc29d84450fee 0x212c2dd8609000a 0x15841f48ccb116a))))) (q (q (q (q (w 0x132405a88ad1176 0x19ec50086771192 0x231443e82eb1182 0x183c3194005826a) (w 0x139427b82711952 0x224c3eb87b50dba 0x1fdc05b815302ae 0x22b429f853b088a)) (q (w 0x207633d84c9016a 0x34cc45cc0d513f1 0x274623886650946 0x27444a6c94d1151) (w 0x232465e881d09fe 0x21f433d8a010cee 0x144588135118a 0x1fdc05b8892800b))) (q (q (w 0x2de05a88ad0592 0xe1a09ac0730229 0x32e44a88d331312 0x2dc27f801908e2) (w 0x219405bc87d129a 0x16264867b000a 0x2d0a33dccfb0c61 0x249c458481d88e2)) (q (w 0x2304166884b0b5a 0x249a4a6c00505d6 0xefc2cc4989800a 0x194c23a838713a3) (w 0x121c4af83a30c92 0x337445a860d194e 0xa8c19382cd1096 0x1a3c26a82750fae)))) (q (q (q (w 0x15b42b48187016e 0xe241c688bb1042 0x22b4002887d071e 0x262445880d7016a) (w 0x257a05bc8c5129a 0x22b405b84ab19b6 0x1417588c1016a 0x11c40028480816f)) (q (w 0x34cc4e18386864f 0x11c419380d50192 0xe841f488b0864f 0xc9c334847f116a) (w 0x2dc432800508e2 0x2d44568cc5118a 0x2de43e82eb1182 0x230405a800d1159))) (q (q (w 0x169c2b4400d85d6 0x232205ac38f0712 0x131c449852713e6 0x168423b81ab05a6) (w 0x301c227861d1952 0x19a42fa80830776 0x19d442588b50b4a 0x190c66580b50ad2)) (q (w 0x641c78389071a 0x3445480b7000a 0xbac460887d04ee 0x339435640198bca) (w 0x21f413b80b7000a 0xbc467840198032 0x3445480050032 0x26c200cc87d04ee)))))) (q (q (q (q (q (w 0x6443280b581ae 0x3445480051162 0x22a400281208033 0xf72002c019001a) (w 0x2f7c6548a911a5a 0x3600288bb1042 0xe1c14580c90171 0x11dc2518bf30982)) (q (w 0x1407d866d001a 0x44466a400d93b6 0x34039838708f2 0x6623b84a2801b) (w 0x19b422c8ca91682 0x11943da40b7800a 0x1fdc0ac8a0d04ba 0x11dc25185271192))) (q (q (w 0x32a2175c0050cda 0x224c42582eb08b6 0x2dc45682bd0582 0x1f41f083dd0862) (w 0x36006800501f6 0x15da05bc6530aed 0x194c175c57b19b2 0x1cc2a58386864f)) (q (w 0xf821c3c11100fa 0x57c57d438988c2 0x13ac0e988ad07d3 0x22d446285ab0b1e) (w 0x15ec2f2855d0d32 0xa6431d81870afe 0x13241c7838b0526 0x11fc05d87d70602)))) (q (q (q (w 0xb04425848301a6 0xaec43282c51182 0xe3e00282bd1126 0x12ac456844d07c1) (w 0x231445f869a8d1f 0x1a6626484eb09da 0x1a64456850b0fed 0x1074654868f0926)) (q (w 0x15dc06a85e5090e 0xe3c3298473064e 0x224c43288c1070e 0xaf415d82c50582) (w 0x22a4002838d0716 0x3242a5400d801a 0xe3e274823c870f 0x1a9a006c5c50019))) (q (q (w 0x152e34085ef0da2 0x21944608ccb1095 0x1415d82c50582 0x36006868f9162) (w 0x11fa34cc08307c1 0x1b4c4a347b589d6 0x1fde12e8afa8faf 0x3600683a10d1d)) (q (w 0x124a347c3f30a61 0x21f61c6838b0a16 0x1b0a449c1511605 0x14945ec48b58a46) (w 0x253639581bc9183 0x2e24c4c2230345 0xdd208fc47b023e 0x1e41ed49c38606))))) (q (q (q (q (w 0xfbc2298c4080f3 0x24f415649db8db6 0x128c1e38c3c93f3 0x284a500c6690942) (w 0x314c15683370152 0x15c1e44a3d8552 0x2d061ec83e10872 0x16825ecc6630b31)) (q (w 0x269a61ec6090cc6 0x68a620c34b06a2 0xcac3ea4ca78086 0x5840ac87a69953) (w 0x319e1af8c66995b 0x82265dc93d0555 0x1aac353822705ca 0x32f6255853e85cb))) (q (q (w 0x316a463c8c70525 0x1a5a62dc66508ee 0x13a44c24cc5861a 0x3b45a68198930b) (w 0x1ce439a87010e4a 0xa4410a869a99b3 0x14424b4cdb861a 0xeca66ec0ed055a)) (q (w 0x14244ef4ce58846 0x27cc4204cf18682 0x5dc0bd82ca9a0b 0x277a696c8111a0f) (w 0xeac24c4d31868e 0x34d607d84a49a67 0xdd269bc4c91295 0x34ee1848d3982a2)))) (q (q (q (w 0x18ba698c5171a61 0x71454d4d3d88c2 0x34fe2f2856a9537 0x33526a0c7610f2d) (w 0x3ec45b4d4388e2 0x119c0b780a29a8b 0x352607587ea9a8f 0x5c00e80210ef1)) (q (w 0x24ee1a9893a8ef3 0x352e304866314a1 0x2064650833f0fd5 0x353615d88150592) (w 0x30ea237c74308dd 0x354632f8d4f8dd6 0x1ae26a9c4ff0d91 0x257a6aac6770a12))) (q (q (w 0x1faa6abc47109da 0x352415647eb86a6 0x1bf26a4c17b02f2 0x1f2a37ec6dd0c12) (w 0x2ec0698297061e 0x3534408817702f6 0x15ac2f3839a852f 0x5f40bb80030ada)) (q (w 0x16b416b88389ab3 0x356c169880c9ab7 0x30438787591ab2 0xc0c1878819052a) (w 0x5dc005800302f6 0x20b41488d4d1022 0x20440bb817b19aa 0x11a414bc2971a9a))))))) (q (q (q (q (q (q (w 0x35660bd817d0c86 0x33e2696cd4d1a59 0x3ac1ab4cf98c1e 0x20543a58ca1055a) (w 0xc3c06082bd0e16 0x5ec0bc82950522 0x7bc0bb800b0006 0x19dc6a6881103e6)) (q (w 0x7be6ac8d2d1032 0x165a3a5c2ad1029 0xbc44e745978c12 0x5dc0bd8294939f) (w 0x1aaa650cd4d1022 0x13e43e54d5989e6 0x356e17883010d56 0x198432d8d051029))) (q (q (w 0xb5c40c817b02f2 0x2ec53e4d058ce6 0x20f43708d0494fb 0x2042682c5cd03de) (w 0x2b4a6adcd4d1ab6 0x34845674d5d8c22 0x15bc4164d5f89d6 0x1abc4d083990bca)) (q (w 0x1f2c32784f9090a 0xaf440c83011ab6 0x3534408817d02ee 0x2ec0f7883d05e2) (w 0xc4c3a280c08adf 0x7cc0f6800b0006 0xa442b7829483db 0x3534408817702f6)))) (q (q (q (w 0x155a0f9cd49102a 0x1b9441e456f8866 0x14fa3a2c1f303de 0x4c409588410a12) (w 0x20f440c81ed0daa 0x341441c84ab03de 0x11ac33e86428257 0x277a0bec17d02f6)) (q (w 0x32040f6c36b01de 0x12ac005800912de 0x356e2848d051072 0x7b26b0c40709b5) (w 0x356c6b08cbd02b2 0x1b44420850902fa 0x1c2c38987150f0a 0xa4409583010182))) (q (q (w 0x1d1441484ab1942 0xc0bd8d4903e6 0x20f40bb800b0012 0x2044682883903de) (w 0x19ac54d40039a9a 0x2e222896e8013 0x20f2095c5b70b2d 0x353440886e11a0e)) (q (w 0x5f6001882513ae 0x5f440c86ed13ad 0x1de20bec003104a 0x3d465b41ed9066) (w 0x37c07d874a83df 0xc412817b02f2 0x18d421a861883e7 0x17d45af45978c5a))))) (q (q (q (q (w 0x183c2938ad303da 0x5d45288b2d0c22 0x199400188251066 0x209419a87eb1082) (w 0xaf440a89ff0006 0x5d66a6881102f2 0xa441808d1f0f95 0xc412817702f6)) (q (w 0x5d440c8d4d1022 0x17d422f863482eb 0x5bc233855483db 0x5d60ba883c8e27) (w 0x1c560b584ed132d 0xc4128471052d 0x1b9c0bac175052f 0x1d1414b883c8e8b))) (q (q (w 0x1d1607d8cec852f 0x5e44f982c11029 0xa5e14b881902f6 0x20f469686dd1031) (w 0x210436881748e97 0x21040ba874b052e 0x58c3d44297852e 0x2064180825d0f96)) (q (w 0x7540f98383022a 0x2de4032829102f2 0x20340ba82950176 0x3534408817b052e) (w 0x11c4693417582ee 0x5d42d6882d1942 0x5f441c8297101a 0x33ba001c003104a)))) (q (q (q (w 0x1b446a5417588e2 0x5e636d8b0e82ef 0x2b020bdc5a71591 0x169c5d5417d8b4e) (w 0xa5e3318c0e83e7 0x1042083c65d020d 0x19b464d43838826 0x1d2e2d38b868823)) (q (w 0x276a3bcc155179d 0x2e844b1478587f6 0x1f2e36d884c8f53 0x2fe23f5c0d71621) (w 0x198c600480d8cce 0x205636e8bdc9023 0x2ff240cc5a9164d 0x8345c848258b52))) (q (q (w 0x14bc1fc85329053 0x167432385a08a5f 0xfd61fa88108a67 0x16762d585ad11d5) (w 0x168642d80751185 0x2662408c0b1151d 0x84606482d831e 0x36c49f89b69067)) (q (w 0x169c626483989f2 0x2a45c18a12907b 0xa54148823105ba 0x9dc4ff82ad03aa) (w 0xa42420c0030366 0x9dc42081d5041e 0x9c14a48418366 0xa9400282771082)))))) (q (q (q (q (q (w 0xac206839a9083 0x210642081d6909b 0x63c2ad81b30b52 0xe6a4b1c8190bae) (w 0xa524dbc76b0eae 0x1b4c50849d7832e 0x284e0d982ac93b7 0x155a547c1b313f1)) (q (w 0x290c2c6446388c6 0x2ef2521c2350462 0x199c32c4a9b91de 0xca43574ac98d02) (w 0x1bc438a43298bee 0x3e407a87988e2b 0x2c462d6885e961f 0x1e1e3a087870a35))) (q (q (w 0x120406ec0dd184d 0x39413f82ac964f 0x143c28588da965b 0x1fec284880a96f3) (w 0xd4c4ef4b7996f2 0x2de25c8c0eb0a2e 0x193c32484ff0d8e 0x2f3e2558494977b)) (q (w 0x2f763d3815d0f91 0x2f740a981570f49 0x168c2ef861697bb 0x8542f646178cc6) (w 0x2fe631e856d0ad2 0x28422b7c56f0aa1 0x13cc3564c018d9e 0x303e1838696981b)))) (q (q (q (w 0xaac154804d01e1 0x14c02b84a0984f 0x19a41dd8a8c9937 0x1e61d180789943) (w 0x32de33e85110d71 0xeca49cc9390d75 0x14544d34cef8eca 0x1212682c0030a22)) (q (w 0x101c29f4d078ca6 0xc52944078a86 0x466001811894a7 0x232a54bc003152d) (w 0xc59048cb8006 0x2c160018b049643 0x3a37ac0030de9 0xc37c400f8006))) (q (q (w 0x1c1600187048df3 0x1c0237dc0030df5 0xc39c47018006 0x1cee001873a8e73) (w 0x1bfa39ac0030e69 0xc39846ff8006 0x7d600181f48e63 0xb7a4d3c003134d)) (q (w 0xc5f242df8006 0x986001826097cb 0x1e4a5b6c00316d9 0xc3a847938006) (w 0x28f60018a3c8ea3 0x231a620c0031881 0xc66c48c78006 0x336625b852c8007))))) (q (q (q (q (w 0x349e12884450c69 0x269c3ba825b0895 0x347c3f047758e82 0x35260ca8a969a5b) (w 0x6ea6a5c3a307b9 0x221a396c7010e5a 0x223a6a6c8850b4e 0x1d0c3c04d5b8582)) (q (w 0xdd26b1cd610e87 0x359e1a38d6582b2 0x10dc6b4c4b70a61 0x17144924d6b894a) (w 0x35be38087389adb 0x18143cbc6fb0f2d 0xeec15985329ae3 0x63c4274d73916e))) (q (q (w 0x16f46b94d75919e 0x18bc22080a09ae7 0x17b26bbc5f70446 0x156c626856b081a) (w 0x1bd43844d79831e 0x66438087268e13 0x1ce438f82329af7 0x3002119c7010df6)) (q (w 0x743ec471f8cb6 0x30064718021002e 0x2f926bec70507d9 0x35fe1ba837b066e) (w 0x28726c0c15f1835 0x63c14a4d838956 0x31e66ae8c789b0b 0xd46aec41307b5)))) (q (q (q (w 0x361e1ce8c031946 0x8a611482270281 0x2dba0dfc181037d 0x1dfc26c4b6f81f6) (w 0xb46bd44d98e6e 0x21e26bdc2910526 0x1a5c31d86770526 0x264e37c89929b13)) (q (w 0x8060fb8201065d 0x362e28385010ed5 0x1b326c6c2350c09 0x3542434d8f86be) (w 0xd41ed4d918746 0x168a6c9c3a3090e 0x9b442c4d958382 0x11843154d978b5a))) (q (q (w 0x1aa26ccc5dd0bbe 0x2dea6cdc5dd0bc6 0x36762f085dd0b66 0x20126cfc5091239) (w 0x36744774da1928a 0x2c6a6cbcd971b47 0x2ec4cc4b1b8cd6 0x369e2d7859a9b4b)) (q (w 0x27422dac5b50af1 0xeca4e8c5e10bbe 0xaa26d4c76b0ec2 0x2dea6d5c2770366) (w 0x7626d6c5e10bba 0x144c54b4daf8366 0x36b26d8c6bb123a 0x5ea6d9c8ef0b8a)))))))) (q (q (q (q (q (q (q (w 0x3243aa4db58756 0x6cc1a982ae9b6f 0x37c07d88051116 0x36ee0d98a249b73) (w 0x6cc6dec2bd1115 0x16a4128818f03aa 0x21ca6d9cdb310b2 0x36ce6d98dbf8592)) (q (w 0x178c238866d0cb1 0x36ca6e0c2830bc2 0x198c3624db384da 0x33be3828cee9b87) (w 0x23e26e2c6770d25 0x2ca26e3cdb30b72 0xeac37b4b298cd2 0x33843f146f7856e))) (q (q (w 0x329c2bb4dc9920e 0x17740fe8ca78af2 0x2e444024dcb8bc2 0x198c445890b1b9b) (w 0x1a7446a859b0cd6 0x36cc47c85df0bc2 0x63c2bc88ee9b9f 0x373c0d581d5030e)) (q (w 0x9b442c85dd04a2 0xb5c4818d970bc2 0x371e6e38db311f2 0x21ca6e7c0e50929) (w 0x14b215ccdc70572 0x198c36286cd0dbe 0x177c2f18b911216 0x374624483ff07f6)))) (q (q (q (w 0x222c4858a9d120d 0xdfc15e8dc3192e 0x17742ef85e30702 0x20146d988f906fa) (w 0xb5c4814dd391aa 0x23546e988e30956 0xae46e8888a9ba7 0x23e41be88d51ba6)) (q (w 0xe4a15cc8051b66 0xeec15c4dd18192 0x14ca15ccdb311f2 0x19242614dd38b72) (w 0x2ec18785a30fc6 0x7544cc82910356 0x238c6ce88ef031e 0x9dc48384ab1b2e))) (q (q (w 0x366c42c89031116 0xb4c16b82bd10e6 0x177c164838106fe 0x36cc47c82510bc2) (w 0x1740e4437f8572 0x12940f280fb0703 0x19a423885a30b32 0x80c2ef837f11aa)) (q (w 0xae46d988f90bc2 0xae46e38dbe8573 0xdfe0a88a0c8573 0x242c261cadb1009) (w 0x366437286db120e 0xae445084ab11c6 0x36ce1dd88d49b2f 0x177c2dc85991b2e))))) (q (q (q (q (w 0x16e46cb4dbf8bc2 0x240c6df866911aa 0x36fe0f0859a9b2f 0x19742f085df0b7e) (w 0x119c31545bf9b2e 0x371e08388e30dd6 0x365c2df82730b6e 0x177410185df03fa)) (q (w 0x371a2dfc2b90bc2 0x365e2f085dd0bbe 0x19626e3c3471009 0x37562f085e308d2) (w 0x23526ebc4ed0a9d 0x1b9448383bb0986 0x18ac36d890b1142 0x9cc2ef85dd08ce))) (q (q (w 0x376610181fd0572 0x19a44458dcd11a9 0x16fc2f085990cd6 0x119c31586db1216) (w 0xae413985df0bba 0x37666ec820303fa 0xde46edc1591009 0x377e28588049bbb)) (q (w 0x378643982831ba9 0x222c40281591869 0x2f64335890b1bc7 0x9442f085df0b32) (w 0xae44508dd911c6 0x10405983929bcb 0x379e50788048083 0x376447182511216)))) (q (q (q (w 0x37826f4c2b91142 0x23bc2d681d5031e 0x240c6ef84931b3a 0x166c0d583ab1b2e) (w 0x36cc2ef85e10cc6 0x198c2cd89d10392 0x37644718de51bd2 0x16fc12885e10bbe)) (q (w 0xae40fe827310b2 0x366c4834d978406 0x9441bd82f10612 0x365a6cdc2b91142) (w 0xbc46704d978b72 0x17742f186a69b3b 0x17842ef8b1a9b67 0x16e44858de31637))) (q (q (w 0xae445088e304a2 0x29341544dd99b2e 0x37643318dbe9bc3 0x365c2f085df0b72) (w 0x37660f08d969b7f 0x1f8a6f1c2cd1b2d 0xc0c1808907181a 0x17742f1837305e2)) (q (w 0x303615c88a104a2 0xd0448586630d99 0x37962ef85e3066a 0x36fc6f18c0d10e5) (w 0x303615c88a11bca 0x303444585c11635 0xd044d94c0d9b2e 0x36524d9c6631216)))))) (q (q (q (q (q (w 0x36562f085df0cd6 0x242a6dfc5df1ba5 0x6ac0f28bd91412 0x177c6ca888b1b7e) (w 0x365c15c88a10bc2 0x36da504cc0d09fe 0x26cc2cd4d9581aa 0x2c6c46a888b1bb2)) (q (w 0x28241d585b90776 0x16fc6cb8c0d09fe 0xae445085e10bbe 0x241c18188728b7f) (w 0x282655684849367 0x222c556c33f1009 0x3722606c6671637 0x178c17883010606))) (q (q (w 0x148c3664d978bba 0x1b326dbc5df0bc6 0x12441574dbf8a5a 0x20126e9c17b1b93) (w 0x85c2b54dd995da 0x352c3aa4de38426 0xdcc1608b1a9bcb 0xb3443982511b2e)) (q (w 0x23ba58dc2b91142 0x22d26f4c5a71b5a 0x22d62ef85e30cca 0x36ea6f5c6eb11c5) (w 0xb444394dbb8b52 0x23e412888ef1b76 0x372a6f6c8590b7e 0x2c826f6cded05a2)))) (q (q (q (w 0x222a590c27904f6 0x37b658d8ded058a 0x27ca6f7c4650c55 0x2012399c1b30e66) (w 0x29d65b784ff14ea 0x10b41d887050ec9 0x11c014827f0922 0x1ccc0ea82af0d76)) (q (w 0xd045fb8daf13e6 0x12462d586770366 0x30b4548806f0721 0xd9415b476587b2) (w 0x81c10180fd0516 0xe8c3aa43658cda 0xd943aa8a21077a 0x1ac441b8765077a))) (q (q (w 0x1b9448384911116 0x177413984670c56 0x238c10181fd0bbe 0x2c6c42c8ded1206) (w 0xae445085bf11f2 0x20121b2c8bb04a2 0x19dc1b288d5146e 0x119c31586e5120e)) (q (w 0x9cc2ee85df11c6 0x228458d820303fa 0x9446f343658572 0xd961b282b91142) (w 0x21cc6e5818f11dd 0x3772248c8590576 0xae44508251066a 0xfec07d852c8ecb))))) (q (q (q (q (w 0x1b6c3154a2187fe 0x30b62ee85df08ce 0x37c3f180d113e9 0xabc0a6815f10e6) (w 0x944556837913fe 0x1aa068c2b91142 0x3b454c406b8e12 0x12444454709875e)) (q (w 0x16ac12881d501a2 0x238c2df88f910b2 0x9cc1b2890b185a 0xae410181fd1636) (w 0x9d416588729533 0x288424882b70576 0x222c33387650d9a 0x1b444838a990366))) (q (q (w 0x177c2f184650c56 0x16fc47c88a10bba 0x242c61688e310b2 0xae458d827306ca) (w 0x37ba165c20303fa 0x242c16589030dae 0x7f458d827306ca 0xae42ee82030bbe)) (q (w 0x222c0d980d08597 0x80c0fe82730cce 0xae40e885bf11f2 0x3443b286c481a3) (w 0xb2a068c5df0bc6 0x189c06888590ba2 0x189c16540d18596 0xcd460686c486cb)))) (q (q (q (w 0x366a248c5df0bc6 0x201427687e302a2 0xae4450816f132e 0xae410181fd04e6) (w 0xd9416585d10ecb 0x282a068c0d111c6 0x13fc6f043658366 0x28860d98de09417)) (q (w 0x9bc2aa885909fe 0x238c3e086270c52 0xde4507814d02aa 0x16fc47c82cb04a2) (w 0x2284068890b0682 0x3782314c8050572 0x1aa44d94a99978e 0xbc42ee85e30576))) (q (q (w 0x222c450825106e6 0xb2c15c86270c52 0x242c15c88a11b8e 0x37246f040d181a2) (w 0xb2e0d983410e66 0x13ac3f18cc3120d 0x5bc2ab84c909da 0x2352314c4ab11c6)) (q (w 0x1bc31386290822 0x22840fe827308ca 0x73403081cb0572 0x78406885bf0406) (w 0x2dbc1b141e181a2 0x81c10185231b6e 0x78c0e646298cca 0x18420841e380aa))))))) (q (q (q (q (q (q (w 0x342a208c1cd0396 0x2a446f249b380c2 0x23bc4d981cf1b6a 0x11c420881e51b5a) (w 0x78c0d588f90cca 0x242c10185bf01a2 0x7943b241cf83c2 0x12ac47186db1b32)) (q (w 0x242c06881cf11aa 0x7742bc41cf83c2 0x3442f085dd03ca 0x20f415d887283bb) (w 0xf6c1cc83a111de 0x9cc23281cb03c6 0x80c0e6806103fa 0x23e442c82b901a2))) (q (q (w 0xeac58041e18b7e 0x80c0f181ab02f6 0x23bc2df88f901a2 0x1e723b2c1e103ba) (w 0x30363038bc78e76 0xde416e8de3047e 0x174c3e0816106f6 0x2b04216855b04a2)) (q (w 0x22843b288e302f6 0x23bc0f28de90572 0x16fc47c81e103ba 0x78413780d10356) (w 0x2d8417b83768ecb 0x12bc20786b7152e 0x15a42a28543042a 0xf7c1cc84450ada)))) (q (q (q (w 0x94445d816107ba 0x156c0e7820303c6 0x1f040bd83ab0c02 0xae44508ac104de) (w 0x3440d581e51bd2 0x23e43b281dd11de 0x238a0e7c1e10b7e 0x5ec1d581cf1602)) (q (w 0x6ac0f081dd11de 0x23e410180d103c6 0x22ec5b041cf8b7e 0x73c162890283bb) (w 0x3441018b1b0396 0x19dc34a40d18b7e 0x17742ef862c839f 0x78e37681e181a2))) (q (q (w 0x21cc0d98a27148d 0xb64168888b10b2 0x177c08388f9058a 0x78c45081e10bc2) (w 0x2a5a0f0c1e11bd6 0x63c14841e38996 0xae60c3829883cb 0x14ea0f0c5cd03c1)) (q (w 0x16e431643778a12 0x1ade0c3857c8b7f 0xa423b2c03f0345 0x9f41544a4784f2) (w 0x143430086b89637 0x2d8637f878c8a1b 0x30b60c5825903b5 0x330e0da83af02f5))))) (q (q (q (q (w 0x1bea685c4610c61 0x1b226ccc7350362 0x13ac6d94d9b866a 0xfec2968c1e9b5b) (w 0x307e485866707fe 0x36ce2f085dd0af9 0xdd26dac7310e51 0x36d40dd4db7866a)) (q (w 0xd1419d87389b6b 0x241c3728dac9b8f 0x130e26188a09b93 0x76407680290df5) (w 0x2012014cb2d03aa 0xaec4458dcb953a 0xeec47c4ddd9b92 0x13fc25083ab0e66))) (q (q (w 0x377446a88a117ee 0x37966e482bb1116 0x37946f3c2cd10b1 0x36e40d88d709bcb) (w 0x8ec155827f1176 0x941a080df055e 0x379c07c80f50eaa 0x1aec5fb842f1bca)) (q (w 0x228415d888b0682 0x377446a8dc90cee 0x177c3788d0a9ae3 0x35c66b880d10bba) (w 0x36e627f891f1009 0x121a6e4cdc911c5 0x130c6e44ddd8072 0x130c53a88d48987)))) (q (q (q (w 0x130e6e488a10cee 0x10bc257812d09b1 0x2fdc4f586bb06ea 0x103c261888b0682) (w 0x19dc18186951296 0x22ec2e988a11b92 0x130e4718d7110e6 0x241a53ac6e91b59)) (q (w 0xaf44458a751b96 0x372e1a988049b93 0x4526f2c0df0556 0x132405d854f07a2) (w 0x12840b8869713d6 0x23e46e58daa87a3 0x379441b80cf1402 0xf3c2bf4dcb84ee))) (q (q (w 0x61c0c788ef07a6 0x23e26f3c4a10bba 0x379c0eb81b31702 0x37946e5811500ca) (w 0x372e6b8887304ee 0x1f8c6e582d310b1 0x36e46f283d1061e 0x222c13b8dc911aa)) (q (w 0x29d44838677057a 0x35c443984c302e2 0x119c2c843d191c6 0x73412e87c10db6) (w 0x80c032805503b2 0x21640d580d10bba 0x130e3698dac839b 0x23e430b83d30b35)))))) (q (q (q (q (q (w 0x2043e0825d1b5e 0x81c41b85df03fa 0x75a2c8c0650bc2 0x13b40d983331662) (w 0x192c331848111f2 0x1940e685910c92 0x130c06b820703fa 0x216415d888b1142)) (q (w 0x201458a87e2839b 0x73408a459182ce 0xaec445859101ae 0x73645084c3120e) (w 0x177c2c8c5b90b35 0x293c4024a758bc2 0x29d653a88f90366 0x1f8c15683091405))) (q (q (w 0x23e426484ed0366 0x29d432486630902 0x21640e680df0702 0x130c48380d70406) (w 0x242c15d888b1142 0xb2416688e307a2 0x29d619a8da0839b 0x1f0436d84670c61)) (q (w 0x3442ee85df04ba 0xdcc36d84909663 0x2162248c3031662 0x130c48384910582) (w 0x3762248c8731142 0x2284248888b04ee 0x21cc1e8890b11c6 0x177c68541cd839a)))) (q (q (q (w 0x73436f80d10bba 0x7361e8890b11c6 0x235445a86df0c51 0x238c1e8890b039a) (w 0x17742ef8d3c839b 0x7342d288e301a2 0x35ec1068290839b 0x25bc0b087c087a3)) (q (w 0x784481844508ca 0x130e3188491839a 0x12ac15d8dcd1115 0x78448181cd1216) (w 0x22d6248862e8c53 0x76c13d802f00d5 0xdac1b682910532 0x1ae0e688bb02c2))) (q (q (w 0x365c1bd82590f25 0x330c5cf834500d6 0x20f40c7874b081a 0x16e447c85c511de) (w 0x34428484910c5e 0x240c0e685dd0bbe 0xbfc0ee406b83c2 0x29344ea89190522)) (q (w 0x1d2c206806b1246 0x23e4477818f107a 0x124431785b90b8a 0x12ac06885dd0bbe) (w 0x73428481e11206 0x18a4439890b0d1a 0x1bcc261406b90b2 0x3442ee85df00d6))))) (q (q (q (q (w 0x73448585090a6e 0x1632035c36703c2 0x174445a41dd8c6e 0x130e06885dd0bbe) (w 0x269a45ac1cd0a12 0x22d403548e3884e 0x2bdc6de406b9216 0x18a4439890b100a)) (q (w 0x36fa035c06b1142 0x177c2f18667066a 0x14dc24483fb07fe 0x269a314c1cd00d6) (w 0x1b444838bbb0996 0x14fc203825904a6 0x564640842306f2 0xa0c6ea88050926))) (q (q (w 0x240c25588bb0ba6 0x307c6ef866703c2 0x73429b86b10912 0xc0c3688906916b) (w 0x21cc402815906ea 0x122460f8859116a 0x73429b806b0d62 0x228426186291142)) (q (w 0x307c36e81cd1bbe 0x1ac40e684890a6e 0x12445bf462980d6 0x124606885dd0bbe) (w 0x6ac1538d330c2d 0x1784103883703fa 0x78448181cd0956 0x17742ef8ba4840f)))) (q (q (q (w 0x24f4576483781a2 0x306245ac50b01d6 0x22d440248bb89a2 0x240c0e684ab1142) (w 0x241e314888b03c2 0xaac0d9820711f1 0x142c07589f9127a 0x78448181cd0956)) (q (w 0xb244834207900a 0xcd46a9480590e6 0x2dfe07686fa9663 0x21625d2c3370e69) (w 0x1ac314888b040e 0x14b436442078986 0x14dc1ff83fb0bbe 0x228453a86dd039a))) (q (q (w 0x222c0358489040e 0x1c22103c8050c52 0x8fc2c643fb8372 0x1b7436443ff846e) (w 0x81c27f890714ea 0x1ac314888b100a 0x370446a406b8bbe 0x2ec4a7420780d6)) (q (w 0x9d414582930eaa 0xadc16084108987 0x22dc2388bf30986 0x19b407d8203066a) (w 0x81c439806b11aa 0x1f8c06989f4840f 0x9740a6815f0f82 0x73442c837306ea)))))))))) (q (q (w 0x228403588d501f6 0xa42103c2c1040e 0x74e1b989ff03a6 0x1046613800f0e35) (w 0x222c5568ddb06e9 0x81e0e688a1040e 0x12742d144c3857a 0x6cc33286cd11f2)) (q (w 0xe046f282ad1216 0x80c2ef85e301be 0x80e44588590bc2 0xa440c78d4311dd) (w 0x21cc13b89eb0176 0x81c261888b0592 0xb4c42c806b11aa 0x207840e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1182075622925584638699248678375628351238979588),(2,1491011),(4,8781695141208258961583),(5,7711284011698127298592),(6,67),(7,1805979735667294212),(11,1053962173398220933),(12,1108007568822427798),(14,1053962173398220935),(16,1053962173398220947),(17,702641815212294172),(20,8052374130474456311964522525278231),(25,8117414157133615906949),(32,7342691439533838475398),(53,15771435095),(55,127556637565063),(60,114362498031749),(67,7674638256169058181253),(90,14765711541),(91,1062977070777917636),(104,1925297),(108,292768063391268881),(110,896315842521899142),(128,963869838073323654),(131,9187550532977523703905),(140,2150128559605231334346751075393563),(143,8080475631340185878675),(144,15369732311),(146,14765162643),(149,140204444541154),(154,87970997764231),(158,66498963579883003948712076),(186,136904097587350),(187,140204712976574),(188,140202833838287),(189,544992186539229222),(190,544996034964398118),(204,10773348923201055662084),(209,810742502202318980),(210,1026915284316102788),(211,1026919682362613892),(212,1026919682631049348),(221,10847144907794660253702),(222,10847144912193109417990),(223,8634116660276118233255),(228,819750800968704134),(229,1035927981531660455),(230,1925216),(231,69827377856572),(233,19647332235249081842548777),(238,554003234286264358),(240,2040043),(241,21104030009139818081447655068085469228),(242,454896551270432809),(246,9445872504003465158832),(247,15503909011),(249,544992186538844167),(250,1806001728584532012),(256,864795044384989340),(257,71032324858095155155230770),(259,15771435068),(271,1153052362061512877),(276,8744747577974843482260),(281,79327204186965461012833467434564999974414723166814212),(284,30239925592079),(286,14765629588),(294,609136625549358428175966994566),(304,32038895664264827462058000),(320,14905230450026009223186),(326,292766964819296287),(331,1148554809681100897),(348,90713736257556),(357,38387232159450402621153321),(367,262462330902642123870004674578),(370,633901773896631326170330546338),(373,70126147164355531113824388),(374,15369732244),(382,68725651234845),(394,8633945525139679756445),(398,9335106447525364908189),(403,70126147096801536703266948),(404,1153060607593193645),(422,572024229194063903),(428,9408893426020367302818),(431,9408893424920318804130),(434,38387195238940657437827113),(443,4685909894469522219088),(447,571992890025435165),(448,819750800968704151),(449,140754468610253),(451,1876115),(452,127558449922184),(455,15101173908),(456,887298196832829572),(457,896305396087570564),(458,950348591616016516),(459,124804368744580),(461,178125984538628),(472,1468220762757849094),(473,1468229558850871302),(481,122060220784775),(484,1035945575865442438),(488,2028404386586195586889184733970438),(491,140754200355045),(498,3579082729849721454623),(500,436884901540003869),(502,15053020595190753755202),(504,923326993851793540),(506,1148544912331382946),(507,932334193106534532),(509,3837386686477556441095),(510,986377388634980484),(511,468430992672546863),(512,119860593524899),(515,436900846807654432),(520,1744450652739608897727085804568580),(523,74960485185585412266180756),(561,1153045214430232721),(567,262470492332655769768214151186),(584,1058472912334020673),(592,122060220711062),(595,123709488226454),(610,17181958393),(620,262472305979671133941301526556),(624,9445746396066401747101),(637,1153060606586618013),(641,4685909893919765954589),(642,3579082731499056005151),(646,572024229798355023),(663,139653010940118),(665,1071984270166769830),(677,140204712960220),(687,292763116192899092),(689,4501496501875354517541),(695,1153045214430617760),(712,1108016365720846502),(713,1157564758922084448),(714,936835043887792261),(715,77380624464302782478155950),(718,1035953266741813289),(720,9150242661430939549736),(730,8707903660214080315556),(735,1153052362330136752),(740,436884901674221599),(757,1639370194458083372),(758,1639378441399271468),(766,1135037413527748780),(770,1648378493358686254),(771,1648386740299874350),(779,631419243840446821342454792354),(780,1144045712428351662),(829,77380661366800326631866544),(839,1144037465621381325),(844,127557309071529),(846,1071984270166999255),(859,1062975421309026341),(868,1153061708313116862),(869,1035927976699158551),(887,14765711517),(890,1751936540138848260),(891,4989965520064675247398296608243799),(892,1769950938648330244),(893,1787965337157812228),(894,5172638441441696566927977390407852),(895,1751958533056086060),(896,1823994134176776196),(897,3318039),(898,1842008532686258180),(899,7748447747163028619411),(902,3252501),(904,3318037),(905,140752589668497),(906,15101075613),(908,3252503),(910,106114952101928),(911,1148557009912447198),(912,3318043),(914,3252517),(917,3252519),(918,252559716987521837668862312452),(919,3350823),(920,1769972931565568044),(921,38387232159441056772317225),(922,1783483730447679532),(923,14352044320389790793794),(924,1819512527466643500),(925,1842030525603495980),(928,14499618272979467206722),(929,12876304794493026664514),(930,1108003719927685303),(933,544994935452770340),(936,311992928795602618697247981598),(939,3252549),(940,3285317),(941,3318085),(944,3252551),(945,3318087),(946,810742502202318997),(947,14942340130748496445506),(948,3285329),(949,14610298737421724516418),(950,3318097),(951,3318105),(952,3318109),(953,32039854998555396720312336),(954,17614096561584327188230061121174118446),(955,3318111),(956,35737282273297),(957,80273342496875),(958,756685010740740136),(961,1026900988382969956),(962,9408974512256620175567),(963,2555846082366163931527589801771038),(964,864771401797632064),(965,1134987379439861884),(967,3285357),(969,37480722140567033904218156),(971,1652857348336697348),(972,1143994578694602878),(975,963850593599782998),(976,819735405523927094),(977,1035908187637710950),(980,8117432152838212714560),(981,657604719426961424),(986,139103322128580),(987,38884340957047103400135936313234882695),(997,1148557008301211796),(1003,1148557009039925468),(1004,1008886589873487968),(1013,990891434696556676),(1019,2398315442904628437009),(1020,80273342496798),(1030,77078356106898277798420642),(1032,1108003719121903763),(1034,77078356106882335416688802),(1036,495452590638030889),(1038,17114521807),(1039,810728206269186100),(1041,3984965149811403989012),(1042,463926291520102436),(1044,563007134804353069),(1046,454893802491289620),(1049,8634058124478226407589),(1051,15772475537),(1052,140754468380829),(1054,4464575992129231691817),(1056,2150192940648704088677855290245156),(1062,178128199131145),(1075,15503990919),(1086,436897548205580319),(1087,864791743903596608),(1097,571992890360979485),(1098,1031414484554457148),(1109,391848905400557599),(1111,3984965149812410720297),(1113,3837377668281373466665),(1114,3579064714899979952159),(1115,15503909014),(1116,15369650309),(1117,4612122915974922108945),(1118,1139534411655708806),(1119,1134992872366907445),(1120,9445881522749001441487),(1121,1116972980930379896),(1123,2150098844208105591415719610859524),(1125,2150098844208105591415721020260358),(1137,2251609936497483573855380341899308),(1161,292766964819165215),(1162,292766964819157021),(1163,8265105215405815439414),(1164,3800466176732373336143),(1165,626473226892776309469433274421),(1166,69827377741886),(1167,572025878461472799),(1168,6383316631413488566420),(1169,69825297276990),(1170,127558718603428),(1171,15369732277),(1172,108313439240333),(1173,1148536116574019782),(1174,3837386676579804168214),(1175,572025878662799391),(1176,1416241616446957777358985134688689933623803908),(1177,1071984270166614182),(1178,15369633928),(1179,1153061708313116883),(1180,572017629976780822),(1181,572008833413799958),(1182,423386749323337750),(1183,16846127252),(1184,1153060608667254932),(1185,34088551882774),(1186,391847256133115935),(1187,1153061709319864540),(1188,1148539965200285846),(1189,69827377725500),(1190,14647174191377277050886),(1191,14094073989),(1192,14094344325),(1193,8053588008),(1194,1148557009912430812),(1195,1153060609405583580),(1196,12147228712),(1197,495453140528439366),(1198,1148557007965921468),(1199,14765670581),(1200,106113677393950),(1201,463926290647785513),(1202,13540387581146570522690),(1203,140752589668572),(1204,140204712886460),(1205,9408852909568585900192),(1206,8053489704),(1207,4464548966684452061216),(1208,1148557009912512744),(1209,7932847631706153353351),(1210,1139538264443338948),(1211,139103792046306),(1212,1062975421309026473),(1213,105564458188854),(1214,4295409704),(1215,12952453160),(1216,127008023134358),(1217,69826371108947),(1218,15101214925),(1219,1153061709319864508),(1220,810740302977540228),(1221,572024229194113079),(1222,1148557008301686972),(1223,8412724170455587283040),(1224,88514981249052),(1225,19949268407121976427069444),(1226,9999646748),(1227,140752589652128),(1228,30240126828564),(1229,92368976379944),(1230,100065557790772),(1231,136349442048052),(1232,1153060608197492924),(1233,4295393320),(1234,139647976980532),(1235,262470492037476332793191841836),(1236,968383332164452484),(1237,9445872513898734166197),(1238,1153060609606778941),(1239,810736454149341236),(1240,14765711508),(1241,1108003719927357575),(1242,15369773192),(1243,32039854985043497856811012),(1244,117653515960360),(1245,139102315061396),(1246,3624304680),(1247,127557107761288),(1248,7181090856),(1249,562985691710398496),(1250,13758603411),(1251,810736450055700532),(1252,963858837386477632),(1253,88521222914112),(1254,88521222914078),(1255,1153060607592603709),(1256,1108014716520554631),(1257,1013396237888684168),(1258,69825498669118),(1259,454892702778163205),(1260,123153356161064),(1261,9408979023553500029150),(1262,9224371956933029240979),(1263,4685896381471549538326),(1264,83021986971678),(1265,1143997327339405366),(1266,4464548966684451979286),(1267,563017029805056029),(1268,563017030140600349),(1269,32989040254996),(1270,563017030140657693),(1271,9076816019291618558130),(1272,13758603412),(1273,571992890495352870),(1274,87970997764241),(1275,292766963879641105),(1276,3468384250457051414550),(1277,16710549556),(1278,15570935944),(1279,34088551882790),(1280,8523395679379461947524),(1281,68725651243059),(1282,274854729019115366590001463342),(1283,572008834085085206),(1284,66498668377905488854794276),(1285,1004372540053184550),(1286,571992890025443359),(1287,572010483352469535),(1288,9445881522749001547998),(1289,463901001544704022),(1290,9335106447525834768546),(1291,563017030140698653),(1292,32989040255012),(1293,554002134774620196),(1294,4685909892270431813702),(1295,9224480046622017282231),(1296,4685936917165052977193),(1297,138001528119390),(1298,3837377660034230853670),(1299,571992890495377446),(1300,5132058759699407531524040141357188),(1301,77380034150470326601253037),(1302,633901471222454571343560704204),(1303,100067437764742),(1304,1148555905367113890),(1305,562985691106377760),(1306,1108007568553951367),(1307,572024228724351007),(1308,941305654609117216),(1309,103912238432348),(1310,144296838723723621971026709771024144056324),(1311,563017029805252677),(1312,130300517498972),(1313,3837386668333064380454),(1314,4612172464368527114300),(1315,32989308690468),(1316,141303955308668),(1317,846776246755033139),(1318,69825297104947),(1319,391848905400434719),(1320,9445881522749001547966),(1321,314473646127153998484904353836),(1322,30240126844950),(1323,141304224751742),(1324,292764215905927199),(1325,3247018808627060588566),(1326,563000534983155732),(1327,1157562005646721078),(1328,572025878662783005),(1329,1157563659410440256),(1330,9371909852130196578344),(1331,1157562005512503348),(1332,9335174028461703037104),(1333,139104933036264),(1334,1824002384541089808),(1335,3579082729849721446429),(1336,135254830145686),(1337,1108009767241474203),(1339,7084252354570109820981),(1340,553994437119369286),(1341,6641399892414101381172),(1342,14764515349),(1343,8117233984557661593698),(1344,14430011540),(1345,486445941139071012),(1346,1117012568181407864),(1347,1153052362061488304),(1348,1121523316177813670),(1349,9076811512392852299974),(1350,1108009218089869510),(1351,31133308239327158300123158),(1352,118210789040275),(1353,9150553435095270719608),(1354,66497856833789775383339156),(1355,314470321470415540720478142508),(1356,64985297399504620505980966),(1357,1026940575633997924),(1358,572025877991710751),(1359,1153045214430601376),(1360,1153060607928934560),(1361,1153060609605869629),(1362,1153045214564835488),(1363,1153045214095073440),(1364,9076870067985174544455),(1365,896273507364388902),(1366,129196978855991),(1367,1153060609606852796),(1368,9076843046387410083975),(1369,14094467253),(1370,9445881518900173889726),(1371,77380661366797577248817318),(1372,8781690634858913120422),(1373,14430011573),(1374,9408911461862038323366),(1375,1013430327111630998),(1376,495453140528439334),(1377,1044962121102721159),(1378,1148541614467727510),(1379,117659959222405),(1380,9408979012556504359090),(1381,9408893446911222489250),(1382,127008694124680),(1383,139103322128532),(1384,127558718603469),(1385,9335106449725394895010),(1386,115458654150789),(1387,69827377872958),(1388,15369773189),(1389,572025877991792671),(1390,9297978754048064987190),(1391,136904097587335),(1392,1135007169977704471),(1393,77380587570812985120686244),(1394,125355601207437),(1395,140754200363223),(1396,887309742778802308),(1397,1116993323036344440),(1398,391848905400533023),(1399,8560329705973257527462),(1400,8560329705973257527465),(1401,9408893443614701092999),(1402,9445872513899875238061),(1403,572004985123282975),(1404,571992890830749727),(1405,292763116058705949),(1406,92368977051688),(1407,114362498228360),(1408,123708347064456),(1409,4685765757837211066397),(1410,17282012711237326575327518455906025508),(1411,9445881513402145570985),(1412,1144014365272825887),(1413,810733703222796349),(1414,1153045214564942031),(1415,1144032512986611838),(1416,9371702663459204046949),(1417,824251100920053800),(1418,562985691240456221),(1419,824257697989820468),(1420,292764215905869853),(1421,34088820334630),(1422,120960373129285),(1423,4612172464368527310884),(1424,2150190453584401461496005454520324),(1425,9445881522749001416894),(1426,1130538760830238870),(1427,8117513257767505510534),(1428,1071983720075550886),(1429,34088551628819),(1430,47832447107091),(1431,77078171589914098054824056),(1432,1153061708312076351),(1433,1153060607593251003),(1434,887303695062114436),(1435,120960373399709),(1436,139102315258013),(1437,3837386691973973729321),(1438,3837386693623241170985),(1439,572017632325591071),(1440,8818588628804915822788),(1441,140202162667727),(1442,16980263117),(1443,981897982156210240),(1444,69822679752751),(1445,1108007568553951255),(1446,247725470047715335),(1447,1144034165945630846),(1448,9408979023552426025150),(1449,16912310332),(1450,14765670421),(1451,8389484636),(1452,68725651243067),(1453,69827176046639),(1454,69825296998447),(1455,1148557009039663292),(1456,1643872141999194156),(1457,37480722203630075017445425),(1458,110621398517228527652814894),(1459,3984965149810598518789),(1460,15503966423),(1461,8523702366),(1462,342311506240749574),(1463,14899929271),(1464,1148557009711120606),(1465,58830852235300),(1466,1148557008100319422),(1467,247725470584791078),(1468,139652338819167),(1469,129757943210210),(1470,68725651284027),(1471,119989097627488584571437060),(1472,127008492937366),(1473,468430992672219143),(1474,468430992873758767),(1475,486445941273698340),(1476,31435871780665638412476448),(1477,178126320082948),(1478,9445881511203122577584),(1479,486445941273698372),(1480,572005537026596895),(1481,184724061036560),(1482,1157525168114368566),(1483,468429892825489444),(1484,141295566217280),(1485,222656205463556),(1486,69825297104955),(1487,69825297129531),(1488,141295700901952),(1489,1153061707843354814),(1490,119687567144360528807575596),(1491,1153061707440578750),(1492,140203236540631),(1493,468430992873545735),(1494,103908211408928),(1495,77380587633858430154317856),(1496,4686022487208985485344),(1497,3837107435808439205893),(1498,572025876515348512),(1499,8117535766419792642076),(1500,108312969494662),(1501,562985691508899871),(1502,9445696852070775922783),(1503,1148555359436914878),(1504,572025878662856735),(1505,122604070346814),(1506,990910128676315293),(1507,1652879341253935148),(1508,118203875909655),(1509,9408947493956987895931),(1510,869294795519344656),(1511,4464548966684452077590),(1512,58830852235332),(1513,69826370846779),(1514,139103052218396),(1515,9298167939327006572692),(1516,9408911461862038323398),(1517,1153061709319471277),(1518,85771571437601),(1519,70730204196258027511496836),(1520,1837529677708247086),(1521,1148553160413692070),(1522,14905446628855839596585),(1523,9076843046387410460847),(1524,140204712566957),(1525,981902380337037398),(1526,562985691509088288),(1527,9408947493957323702462),(1528,74961592138865116760277112),(1529,118211594346631),(1530,1148554258850832504),(1531,572025878461554743),(1532,110016824845891427021455428),(1533,77078097852481246535712930),(1534,468430992873914404),(1535,463926292258414633),(1536,1008926177124515936),(1537,14094540948),(1538,1044962121573073032),(1539,127008023117960),(1540,136354073288824),(1541,1153060608197230779),(1542,38085258972469627871150124),(1543,563017029805154349),(1544,37782953690066077199343648),(1545,1108013067185807526),(1546,140204444549335),(1547,131400163115070),(1549,4612122919274195189789),(1550,1053948428160475298),(1552,609136625549340423124380074134),(1553,4611978782641884487709),(1554,3984965149814424215629),(1555,84023517582450822507380754),(1556,14429888645),(1557,1044949476047986823),(1558,3837377666631099293704),(1559,1144037465621504209),(1560,15436906723),(1561,127557309087877),(1562,571992890495336480),(1563,115461875736723),(1564,1049456924033458338),(1565,17181909238),(1566,1148545463832068262),(1567,69827377872990),(1568,2576128490155799620174094440783916),(1569,140754603188429),(1570,17114800360),(1571,950362887616233620),(1572,8154348193072454975652),(1573,31435871794158843363450912),(1574,3837386693623106936873),(1575,292764215704543254),(1576,1468220762757849127),(1577,463906499438460975),(1578,463901001544548359),(1579,468430992672694351),(1580,292766964148076561),(1581,140202431144134),(1582,1148553160413692102),(1583,563017030878896181),(1584,108313439436965),(1585,122607224676495),(1586,1035950524204638342),(1587,633902378470239620021729198242),(1588,122604070322238),(1589,1139548160517742812),(1590,139103322013844),(1591,1153060609606852828),(1592,7932856639454627004456),(1593,1067410293070250052),(1594,1108007568553951415),(1595,887301495367712808),(1596,631425893670486598187381924002),(1597,950348591616041092),(1598,120960977502356),(1599,1044961022799421613),(1600,3579064714900986667039),(1601,1062977070912282788),(1602,135254360244374),(1603,990886487297138836),(1604,1153052362329686097),(1605,140204712665245),(1606,1121527164602982497),(1607,37480722203628425615786021),(1608,1044962121573073092),(1609,14765711556),(1610,15369732306),(1611,1153060608667295932),(1612,1153051262550024368),(1613,122060220211335),(1614,563000535318634528),(1615,140752589668512),(1616,127008694296791),(1617,14765670533),(1618,1121520017173348560),(1619,71335183677961894102401192),(1620,9334917296341484306460),(1621,139104932921559),(1622,79171347292193),(1623,571992890830938160),(1624,562980193548083220),(1625,16979828869),(1626,14765236357),(1627,69826371084375),(1628,118209647952019),(1629,3468384250457521315862),(1630,4464548966684787662880),(1631,571992890495352854),(1632,75264266387694584629477544),(1633,4464575992130506661895),(1634,563017029805056045),(1635,9076870068535266394319),(1636,1148545463832297679),(1637,544991084745760809),(1638,1153061709118496990),(1639,572010484896292931),(1640,1044962122244219013),(1641,1040449725517054102),(1642,15369650324),(1643,9445872506202152771741),(1644,1008928926910300366),(1645,563000534513369133),(1646,3247018815224130453511),(1647,9445872513898734166173),(1648,1139548160517439645),(1649,571992890495377430),(1650,1468229559052197894),(1651,1153060609606820028),(1652,9408852908469007302810),(1653,292764215905853460),(1654,1108003719927685270),(1655,30830486412040401280090116),(1656,38386973837479376276873238),(1657,292768064196575261),(1658,2089209),(1659,17181909223),(1660,1153061707910340784),(1661,1153061706366836926),(1662,1153051262549876912),(1663,81917643251765),(1664,15369691343),(1665,136905708339425),(1666,2576128491667288936085707345477676),(1667,124809335308436),(1668,1139538264443338916),(1670,17114800359),(1671,436884902144024605),(1672,16980304077),(1673,436884902144081949),(1674,4685936901221664596009),(1675,1044962121103302792),(1676,4686035998007800373303),(1677,81917643235378),(1678,16980263069),(1679,16980304029),(1680,1153060607593439420),(1681,135254359851143),(1682,16510541959),(1683,1153051262548844593),(1684,9445804952206936891567),(1685,1044962121103302852),(1686,1139537163991171100),(1687,1153045214430601409),(1688,4685869359322552852502),(1690,1108003719927611575),(1691,121504558719036),(1692,292768064666329117),(1693,562985691710218269),(1695,1067410293070250020),(1696,3006791),(1697,15369691284),(1698,15503909047),(1699,1013406682913554568),(1700,21103746035597721608254844369900052517),(1701,127556637491333),(1702,8486529194685113376822),(1703,16712122593),(1704,16711950551),(1706,572025879535558743),(1707,123709488013469),(1708,9445872513899069669533),(1709,138549807513654),(1710,995408230879887496),(1711,1153060607928795284),(1712,12839492372788973019164),(1713,2515281262251981717995589676318748),(1714,436884902144081951),(1715,572010483352567839),(1716,1144037465621504206),(1717,628947897160025248592247275670),(1718,15369781412),(1719,262463237744553761983627837444),(1721,1121527164602867895),(1722,8412679160296561352741),(1723,5132024096773881398442093855252616),(1724,901257829137551587253078556713),(1725,2028404386586195586886435954900998),(1726,262470492037476332790507159556),(1727,122105418783588137889505312),(1728,4612122919274195460125),(1729,4686017983609291030598),(1730,454892702778335252),(1731,115462479855749),(1732,9371756706103030153236),(1733,119687567288493311217205314),(1734,1648378493358686257),(1735,5172633493308538258687149508755618),(1736,1802373),(1737,120960239321221),(1738,15771803782),(1739,129196978839605),(1740,17613609726801645310645872814238875652),(1741,1153061708313116735),(1742,1139548160517185597),(1743,572025878663061566),(1745,15772475492),(1746,81917307691044),(1747,9076870067985376362662),(1748,262474119257666047147430658054),(1749,463904850171043881),(1751,3837386668332997222408),(1752,21104030036374498170841165133007650847),(1753,129207985799332),(1754,262474118076930293647676858374),(1755,105007723020320),(1757,3800484172986658979881),(1760,129207046168757),(1761,9445881521099197178046),(1762,69827377856604),(1763,14905541226988472623148),(1767,3468384250458863493139),(1768,896305396288897156),(1769,299612623073587295913683378214),(1771,1013431975908999325),(1774,120956212289669),(1776,572008833883758630),(1777,468429893160902701),(1780,1058473463901921383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2724521,get4 s2724521 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2724521 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ac0d98b2911f1 0x292a261c5e10bbe 0x130c55d82a918c2 0x2ab406b885903fa) (w 0x1ac46a8dc11116 0xb34439820705e2 0x111c4d345e390e6 0x178a384c7790c53)) (q (w 0x81e10388a11b2e 0x156c42045e38592 0x33544778755831e 0x23bc1d08db28fc7) (w 0x3544cc81a3031e 0x216443981fd0176 0xaf444584c30fc6 0x81c2e9898111f2))) (q (q (w 0x216423885e310e6 0x80a0fec06b11aa 0x222c06f82ab066a 0x3ec445827701f6) (w 0x21cc03588d503fa 0x1ae10382d30bc6 0x27420fec16101b1 0x80e03585a50cc6)) (q (w 0x37a447c85ad1b45 0x1ac2d281e11206 0xf2c6ca8486840f 0x15145ec82030992) (w 0x1f0428481611216 0x18bc41b8491088a 0x3442f085dd0bbe 0x1ac2d28de911f2)))) (q (q (q (w 0x78448181cd0956 0xb4c45040d191aa 0x1a74103885901a2 0x1ac2d28de911f2) (w 0x177c2f081e11206 0x3461828dc680d7 0x124c0e6c42d187d 0x339424941e18a2a)) (q (w 0x81e2f486948407 0x75a248c31f1951 0x6cc52744c380a2 0x17762c48a248ba7) (w 0x63c2efc3010531 0xc4c0fa87468bc3 0xa02189c20f03eb 0x65414c42818e02))) (q (q (w 0xc1c10345e385fe 0x16e423083d8840f 0x1d1e039878a8d3b 0x14ca3e0c5c50c69) (w 0xaec43d47e3982e 0x20de4a68734900b 0x2eca420c1c70b3d 0xb40ed4859804e)) (q (w 0xaec4474027804e 0x222e2dc8c3c90e7 0x22860c482ff0531 0x17b21a6c67f0699) (w 0x63c4118299042e 0x235615e88848bdb 0x63c13b81891261 0x23e6402886291df))))) (q (q (q (q (w 0x240e33f82dd0d79 0x265a483c20f03a9 0xc9443d490b82ce 0xaf444849318fa6) (w 0xd6c40d494d914e 0x1ac3338a5118ce 0xd6c40d835e93a3 0x17142bf4a4b80d6)) (q (w 0xbec5234a758bde 0xce41a18734948f 0xaa41708642955b 0x235646a889a85c3) (w 0x21e4436854b10ed 0xbc415c8ae29653 0x242a15cc5ef1342 0x12c2614bb389e6))) (q (q (w 0x13402381d68987 0x2262261c4c3092e 0x262260bc6e50dce 0xd6c5a849898076) (w 0x1b4c44c4b518cce 0xc2c14c4c198daa 0x18246d34c1f8312 0x21aa61ec6630aba)) (q (w 0x3dc3c54c618dca 0x342e43988769953 0x2caa699c5af0aed 0x17ec0d14b2b81ca) (w 0x4c409683748bf7 0x34ce2ae8d329a7b 0x8221acc06b06b1 0x1ac3db420980d6)))) (q (q (q (w 0xc76035831c8f6f 0x28b218ac06b0629 0x1ac1af4a2d80d6 0x2b4e0358ad286bf) (w 0x5a50ac06b1429 0x1ac00e401780d6 0x860358020803b 0x2032579c06b15e5)) (q (w 0x1ac5fd480d80d6 0x30760358c1c97f7 0x2b2a40ac06b1029 0x1ac5ef4acb80d6) (w 0xb9603582e497bf 0x3302633c06b18cd 0x1ac4194cc180d6 0x1bf603586fc9067))) (q (q (w 0x6fa6a9c06b1b1d 0x1ac63c41bf80d6 0xb8613e82e080d7 0x31e600680a91325) (w 0x1ce26b8c017103d 0xaf43d04d8f867a 0x269c1a487869b2b 0xaec3f947879882)) (q (w 0x5c01087a09b2f 0x368e010878a9b43 0x5c010801d0f45 0x17fc6cd8dd29b4f) (w 0xe226cdc8190366 0x35c26d6c0830ba2 0x15e26d9c021003a 0x171c0cd8db98be6)))))) (q (q (q (q (q (w 0x5400d8d948337 0xf9c28d4dbd803e 0x843be43e787c6 0xc0c34d451b802e) (w 0x370631d82909b7f 0x28b26e4c1610f8d 0x746d14dcb8c12 0x8341b94da3802e)) (q (w 0x1ce26e6c2911af6 0x1f3a6e9c2f305fe 0x370434b4dd58612 0x2c060418b009bb3) (w 0x1e9a4e6c9cd0f91 0x32626edc7c902c6 0x33c3ec4c998ba2 0x1c8c0cc4ddf818a))) (q (q (w 0x5c40b387d48e47 0x294421e852c9bcb 0x17441ee4de79646 0x8400e80229bd3) (w 0x87c5254deb802e 0x11842e886329bdb 0x32a6654888e9bdf 0x37c617f81950521)) (q (w 0x368228dc01d0a35 0x8dc0dd4da1803a 0x37d65968b2b1be7 0x1fba6fbc0b1103d) (w 0x8541484df995f2 0x1aec6c683729bf7 0x37fe5ad83729bfb 0x462700c36105c9)))) (q (q (q (w 0x1b8c6ac4e03875a 0x3816306859a9ab3 0x149428f84f11509 0x382637284629c0f) (w 0x3412705c6130c61 0x198c4ed4e0d8bd2 0xe7c2bf49db8c2a 0x14945424e0f8be2)) (q (w 0x6fc7024e118a3e 0x13bc6d941bf8412 0xd146ff4e1389be 0xf8421883c89bff) (w 0x17fc2994e1587ba 0x3866323857a9c2f 0xf6a70dc1610895 0x8dc3a8443b8876))) (q (q (w 0x2d842f54e1d855a 0x80e101853a96c3 0x35f270fc195134d 0x35ba1d7c3af075a) (w 0xeac70b41b98372 0xa5417f81989adf 0xcdc6c74d7d8526 0x385e1af8de69b1f)) (q (w 0x7d2702ce050411 0x1aaa109c2dd0426 0x63447742dd863a 0x38862f288ae91df) (w 0x63c2b54e238d5e 0x2c8a713c55b1c4b 0x38a634086c5087a 0x232a715c2f10531))))) (q (q (q (q (w 0x273c41148cb983e 0x182c29949cf8532 0x38b62fb8358983f 0x18ca717c2d110c5) (w 0x37c24a4e318c16 0x15dc2fd857a9c67 0x5dc716862c8bf7 0x15ea716cacb0c12)) (q (w 0x167a0d0c3a50342 0x33f4419405d80ba 0x15dc3418c1d073e 0x16b446e43a58af2) (w 0x3424417483390a2 0x5fc0c2880f0b5a 0x19341d24cfd8b4a 0xe962f78aaf1816))) (q (q (w 0x2112588cb1111e9 0x38b2684c86d0b5a 0xedc2994e2d8b72 0xe962e283a49c6b) (w 0x302c60e4e3791ba 0x307e1db8c1e9c73 0x2d3a718c44f1c61 0x82271dc6090c16)) (q (w 0x86c3164e3d8bee 0x182c6634e3f8bee 0x39062278db2998f 0xc74196861118cd) (w 0x2e1e2d48b86865b 0xdd2721c6130c55 0x8842bc4e458682 0x19143238aaf194e)))) (q (q (q (w 0x391e2e186e10bde 0x392665382190af1 0x392e34184e70d59 0x14ca726c1ab1add) (w 0x320a727c5ff0356 0x111c2a14c838b5e 0x394e3808dd29ca3 0x329a72ac7671b8d)) (q (w 0xa4272bc6a70c9a 0x59c2ab4e5991de 0x397626482e49cb7 0xa424d6c6751359) (w 0xf459a4e5f8312 0x26460948990966b 0x307a707c5c51c1d 0x102c5b64c1f8b72))) (q (q (w 0x230636988c09cc3 0x7b2626c5a91899 0x1b945d941ed8dca 0x2f9e3358be69767) (w 0x1e4a663c5b9198d 0x16ac6d747938422 0x354e3338d529b5f 0x264a610c6691841)) (q (w 0xe2c6774993801a 0xcb6368832c99df 0xeba6d4c38b1b51 0x6dc521438b8716) (w 0x290e2d48d78875f 0x37d26bbc26b1aed 0x16a47134d79800e 0x294e5b58a529beb))))))) (q (q (q (q (q (q (w 0x16626bbc4571aed 0x1a1471e4e278862 0x38f618e86ab0d5e 0x398e22786130c65) (w 0x25d25a0cb410c55 0x1cc1ef49758b8a 0x35066a086049ccb 0x399e22c844d002d)) (q (w 0x307c71882430391 0x14945524e698b72 0x39ae2ff8818954b 0x25c2736c6e119ed) (w 0x846b849718cb6 0x35c6292851f15e6 0x2152737c9290281 0x39c62ce88530b4e))) (q (q (w 0x39ce42885ab11bd 0x39d65f4835f02ed 0xd7c2fb8e3f0d51 0x1a0436881770c12) (w 0x378472686be9c7f 0x329a726c509143a 0x39de2ae8c830442 0x39e647a85a711fd)) (q (w 0x39ee43685a710dd 0x1afa4c7c98f11bd 0x19542ff82b7066a 0xeac06f859f0a66) (w 0x14243358a1d092a 0x285459982089cfb 0x20bc2d388309667 0x210c3048abc9cff)))) (q (q (q (w 0x1aaa55ec181030a 0x29ac41d4e818c9a 0x63c4e74a6b8b72 0xa640cb88c6939f) (w 0x12c424945e38bc6 0x12c63b1876719ca 0x1a9a0dec0490379 0xfc64348c78d06)) (q (w 0x15dc2fd82250d42 0x1a861d089250ce6 0x25de2ae85b312ed 0x3a0e27184f50a35) (w 0x3a1606584751375 0x121a66bc4f919ad 0x2bd44a34e87807e 0x1b444054af58d02))) (q (q (w 0x2ec431c8d829d13 0x3a2e2a18bb18846 0x23a2746c6e71091 0x3a463728e8f8da2) (w 0x24f424b842b19dd 0x2492677c64104f6 0x28a749c55d0b66 0x13d45424e958866)) (q (w 0x15742da4e9789c6 0x1a0c5a28a848b6b 0x24cc37b4e998c9e 0x1ae419a85ff0a66) (w 0x142473e86391246 0x13ac4cb46f78cd6 0xc1439c49338dca 0x19f425a4e7d85ea))))) (q (q (q (q (w 0x1ce225ac51108d6 0x15b274dc2f90616 0x193c6354e9d8056 0x1bda74fc5f5168a) (w 0xa4a0e0c1c10b76 0x32c4614ea184f2 0xa64106837a9d47 0x2bb44034ea585fe)) (q (w 0xd4c4034ea784ee 0x14244918e4c9d53 0xab402889e49c9b 0x13e416e405181da) (w 0x3aae329848085bb 0xe42756c64f1929 0xe9c200801d0042 0x71471e43a78752))) (q (q (w 0x6240014eaf8302 0x2f92758c18f0007 0x3ace1bd83750676 0xa9400282771d61) (w 0x138c27a8db29d63 0xf401c809e9d6b 0x3ae623584949d6f 0x3437a870b0181)) (q (w 0x3aec01682909d77 0x373e2368dce9d7b 0x3aec63c846d0929 0x6ac6b78a1c98f3) (w 0x14244f989230d7e 0x6b44ff4a1d8682 0x10345cd4d6f86a2 0x3afe69887f89737)))) (q (q (q (w 0x34c606f8d310ff9 0x1e62760c0bd0e01 0x37c07b8d911d7e 0x168c22080629d7f) (w 0x3543ec4063878a 0x5441bc43c58192 0x1e8467580229d87 0x145c0758a069d8b)) (q (w 0x3b2618087dc9d8f 0x1fba5a6c0ed1699 0x28da765c7cf1126 0xc0435589cd0cea) (w 0xbc44594ecd85e2 0x2a0e54181e49d9f 0x1a9c46e85e5031e 0x2ec58e46a798de))) (q (q (w 0x237258ec9cf1166 0x38962f285ef1c4a 0x106c03681fb011d 0x45423987d9024e) (w 0xcc0a0813f090e 0x1f740698d1d1d0a 0xa62019c2f10602 0x23e0c788b314fa)) (q (w 0x106e42888dd1066 0x1ab414c864f16a9 0x16bc6418e77030e 0xce019841b0bde) (w 0xbc261899319dd 0x22cc14c864104f6 0x2374419818f03ca 0x389c3174a7d90a2)))))) (q (q (q (q (q (w 0x15742f785af1c92 0xc04449860b14fa 0x138c27a87dd1802 0x1604160803309f2) (w 0xce698866b054a 0x10b453ec73b17c1 0x1afc491849316ba 0x27341a38517141a)) (q (w 0x53418082f305fe 0x2d5657c87fc8a2f 0x1604019814d0a2e 0xaf444c403391c2) (w 0x1c02019c0330a2f 0x1ff25f0c0bd017e 0x2394019888315ee 0x2f865f08e9a8067))) (q (q (w 0x39a2641c27703c9 0x1202677c3b71cca 0x3242404d3188e6 0x392616b88a69c4f) (w 0xe842e280b719a9 0x69415140b78bde 0x3b46324864b12a2 0x275a769c2d71c5d)) (q (w 0x9ec5b649d7817e 0x11cc23f4ed58532 0x10cc3184ed789c6 0x3b6e1a78db49db3) (w 0x2572509c2771425 0x30944d34edd89c6 0x161c235885710a6 0x6cc0db853d075a)))) (q (q (q (w 0x17944fc8499092a 0x2abc5af84c91ce2 0xbc418582f912ba 0x309615280050d02) (w 0x1ce40ca80b710a5 0x6dc1a4870110ae 0x27e44a283fb0366 0xfee07582a5000a)) (q (w 0x2fc1fd80b71ce1 0x27ac14880bb017a 0x54c07582d3184a 0x1ffa1fdc2770a16) (w 0x30961788aaf12c6 0x1ffc76fc0bb016d 0x1fbc61281e513d6 0x9dc34083fb05a6))) (q (q (w 0x2abc6c288ea87f7 0x309647b82f117c2 0x27ac14880bf0005 0x6b41a48c2503ca) (w 0x27e44a28b4d1b9e 0x200428582d310aa 0x1a041fd88f70d96 0xe152800504ee)) (q (w 0x3ac1698a8f0f9d 0xc3f087c90a16 0x134c64740039916 0x226c29e85690ada) (w 0x54c1cc83a1088a 0x17443ea83dd07be 0x11a42358d1d0106 0x12541d583ad0b0e))))) (q (q (q (q (w 0x1434689f90932 0xfee075850b054a 0x2dc269c2f119fd 0x161e2d3889b155e) (w 0x161c1fd8a8f1091 0x18c21fdc50b01d6 0xfec3fa4587889e 0xe3408003113a)) (q (w 0xfee6f3806b1db9 0x13243528c890a79 0x1b2e1cc8b8e8a7b 0x11fc4428c258bca) (w 0x14f629e854b128e 0x138c352867b0a59 0x192429e452d8d92 0xd6460e861100d6))) (q (q (w 0x14f6191831715a6 0x22142f2818f0e95 0x16ac29e8aaf16be 0x142c0a982d3108e) (w 0x36f415e87f30fa6 0xfea29ecc8b0d02 0x221c418866706b6 0xc29b84890a7a)) (q (w 0x1a9410d8ed887f7 0x183c1728a4b1422 0x206c3408b471bce 0x20f4424453d8cce) (w 0x3b5c16087a90732 0x3226358868d09c6 0xd842fb853d130d 0x12246448de71496)))) (q (q (q (w 0x199c44e8c430a6e 0xe00183fb10f6 0x25121fdc5b91579 0x38b43fa8177066a) (w 0x14f600186b107f6 0x17bc525c5af1ced 0x2a3e0758a8e9913 0x323e35883fb1c59)) (q (w 0x282273bc0eb0931 0x3092504c4690c7a 0x2ca44a3847f1cf6 0x1ac29686490a96) (w 0x307410483590c22 0xc8c18b881310de 0x14b6647868d063e 0xb243f88a8f0e39))) (q (q (w 0x1c74164886e8e3b 0x39ac364471d991e 0x1ffc16388150fde 0x142c3f887ed1002) (w 0x2abc647871d09fe 0x1a0424485370a5a 0x199c1648860858f 0xd6c40b83588e3b)) (q (w 0x17dc163871d1bce 0x14b44ae8b5f09c6 0x21e2163c5370912 0xcd465d452d8592) (w 0x20562e2862a8e3b 0x1c7644e871d02ed 0x1c744318a8f12b1 0x1c763fa850b01d6)))))))) (q (q (q (q (q (q (q (w 0x1aa4accc490af9 0x1962035c32306b2 0x6142008c2588e6 0xa245644c498306) (w 0xcbc17386588513 0x11cc2a58af51862 0x1a040bb8de709c6 0x17dc10d863085cf)) (q (w 0x1aac16e82e68437 0x379c52884e30c22 0x10cc10d42dd8d02 0x7dc0fd836285cf) (w 0x17de723867286c7 0x1cd413080690df5 0x2d346b782110696 0x37d44ff81d7165a))) (q (q (w 0x9dc0d98dbb0b52 0x2b260c782a5000a 0x337a65dc2f10d51 0x4ac4184cdf89f2) (w 0x5c44994e47830a 0x2c7432786a69cd7 0x3b661cc88ae8d4f 0x3b7632785e5090a)) (q (w 0xbc4357c6ab0d5e 0x1a9e4e780bb0d4e 0x2b24770c2bd1105 0x2374470836711be) (w 0x2f82771c86b10a2 0x9dc6b78999169a 0x161e30985869dcb 0x237c22785b919dd)))) (q (q (q (w 0xd9c15e88831592 0x31aa564c85111c2 0x794327863f1a7e 0x2c760c784eb163a) (w 0xbc464b8edd0d55 0x13ac4e780bb163a 0x33be50c8882963b 0x388269fc64f08fd)) (q (w 0x1a0c76b8c6b0732 0x2c744174e2189d6 0x171472b4edd99fa 0x300272bc3230bde) (w 0x395c27184f50b0e 0x20ac18b8ad3183a 0x15844158e370bde 0x121405d82b88b0f))) (q (q (w 0x15f43b284848573 0x2b4c60e8e0a8afb 0xd7c16e4317862e 0x2b4e41587658cce) (w 0x63c2448af519de 0xb9c5084c1d90d6 0xb9e307866718ce 0x259a677c8ab0ff9)) (q (w 0x13ac42f8e0b8a3e 0x388470588f49caf 0x3332705c4eb1cae 0x2c447388e218a3e) (w 0x1ed234fc69f1c16 0x843dac391072a 0x5e2705c01d002e 0x2c7442f4e5789d6))))) (q (q (q (q (w 0x395c773c8f51622 0x1a7e2fa869f1c16 0x382e27589471dcd 0x382c34f8edd101d) (w 0x156c06b8a7e8d3f 0x10dc124861711be 0x11cc49b8a511802 0x17944af86490ca6)) (q (w 0x184418d8c43128e 0x9264158be9142a 0x237c18dc5d30ff9 0x3004227862b0b72) (w 0x220c12484e30d4a 0x20ac50a861118ce 0x2aca124cbe91886 0x15ac1cc8187188e))) (q (q (w 0x185e06b855b0ad2 0x16e4734805507bd 0x10dc30b88df1116 0x179406b8ed11422) (w 0x183c633844f130e 0x2374419882b17d2 0x310c4b484e31802 0x214416488990492)) (q (w 0x92647288dd1066 0x1584415831f1c6d 0x18c422b87ba8c2f 0x1f2a53fc25104ba) (w 0x311e407885f01ae 0x13ac3e581791891 0x38de19f83709c17 0x229c3e3880b04ba)))) (q (q (q (w 0x193c20c82f11c16 0x25040a6816f0c92 0x24cc4af8c6d1abe 0x311c72bc4eb01ae) (w 0x382c15d8890988f 0x2504324864f0832 0x13ac06b895f18da 0x30042e88e629cd3)) (q (w 0x1ff45c888829cc7 0x33be67788829da3 0x2264244886b15a6 0x11cc7314edd95ea) (w 0x3b74599826312be 0x398e621882b15ea 0x20ac56982e717b5 0x3b7622783de95a7))) (q (q (w 0x16944c783b70106 0x21ac5698cee9dcf 0xb3447488990912 0x310c73184e31802) (w 0x13d46004e6391d2 0x2bcc6e84ee989c6 0xba46744dd18f96 0x2bd46d9832f08e6)) (q (w 0x24cc0b38c43131a 0x202a674c4eb10f2 0xe746e888a71156 0x13ac5808dad1b22) (w 0x33a667484eb12ce 0x3744775c2c11121 0x2c046d68d91073a 0x33a62758ce912ce)))))) (q (q (q (q (q (w 0x18445a7847312bd 0x98c2e88def03da 0x7b627583291666 0x14d4239810f0901) (w 0x259c21b8b0084c7 0x11642a64def89d6 0x1aac1788c1c88b3 0xbc468d4c1d8d02)) (q (w 0x227268dc6ab0902 0x10041ca4eed9cd6 0x276e29289da9ddf 0x1d52194c3291665) (w 0xd2c39c47558366 0xbc476a81e49667 0x10342f28b5f1de3 0x63c6618c4d0ad6))) (q (q (w 0x9244354ef38ab6 0x179477889869deb 0x330c41e874b081a 0x2f54355483d831e) (w 0x1fbc0f282f10602 0x9dc57687ff0d02 0x2f9426187009de3 0x190413c827b005e)) (q (w 0x2dcc0f288b30532 0x1d5277bc5ad031e 0x1fa277cc18f16e6 0x2f3c5f08a0909f2) (w 0x2e444a280eb069e 0x3bee05d8b73001a 0xc4e75d8313004d 0x35bc77289031b9e)))) (q (q (q (w 0x9dc5a6800d0a12 0xe145118cde9dcb 0x1ec40b689310fa6 0x13e43574931979a) (w 0x2ec17883010fd2 0x217c588882d03ca 0x3bdc57d46af84ee 0x3bde0af8a238602)) (q (w 0x35fa77ec52d114d 0x94c1bc4d7f9cfa 0x35fe6bf833d1dff 0x2f941bc80d106f5) (w 0xb1a068c5030ece 0x217c780ce2d0006 0x31ea781c849101e 0x3c16240811508ea))) (q (q (w 0x3c0c4be8b910fdd 0x2db42648e229e0f 0x202a711c4070a7e 0x63c2d6853d1df6) (w 0x14f45bc4efb905a 0x9dc0f28b4d1df6 0x17945414efb8912 0x63c355894705e2)) (q (w 0x37b443d4a838d02 0x16e464781770c12 0x132429d84450006 0x3b3a647c5ad1506) (w 0x130c0548e2316da 0x273c05d8a09179e 0x16b4203853f0992 0x323c4a64ded831e))))) (q (q (q (q (w 0x1fd45a88886929b 0x2de4340883d199a 0x3bec4a684ff0a16 0xb1c431483d8912) (w 0x3c1c41e894d9dfa 0xa3c163871c907b 0x184466c832896a3 0x20341af89d11c52)) (q (w 0x206c5a8887b0cce 0xa3c77e8be9058e 0x792406c489107a 0x1a3413b882d1dca) (w 0x63c28485ad16d6 0x27466c88f04907b 0x2f3c06f8dbd029a 0x16b44e780bb1412))) (q (q (w 0x54c3f949cf831e 0x2f7404e82bd1262 0x14246f689cf09f2 0x27446c8887e813b) (w 0x54c3ea84f901a6 0x21ec3fa881b029a 0x14246f6883d013a 0x20f616487f0813b)) (q (w 0x2745c887f51722 0xaf443049319e0e 0x24c4783809d0592 0x218c4988804939f) (w 0x20344e78f07013a 0x20bc78088f4813b 0x2e443ff48059136 0x277a402c80511aa)))) (q (q (q (w 0x2012406c35301d6 0x3bcc46f409d813a 0x20ac3378e2d1dea 0x201641988dd10a2) (w 0x19bc14780331dc5 0x27444c880511d2 0xcc164886a8067 0x344a019c09d1132)) (q (w 0x3bc4357409d866a 0xd8472e8cbc8d5f 0x1fbc16e81590a16 0x1a0440783670912) (w 0x24c642f88470cce 0x273e3e484f91505 0x277e244850b16f2 0x37b40ac89cf1015))) (q (q (w 0x16b46658ef713be 0xcc14786af1262 0x20645ff86068d5f 0x5dc39888010f2a) (w 0xdec19a833704b2 0xca4178822d06ea 0x1fb4405880312d2 0x33346cd8800939f)) (q (w 0x273c264853f09fe 0x20e434087c902be 0x1fbc45a87f11016 0x30946f349cf916a) (w 0x39d41af8c3113bf 0x1a045f486670506 0x203c42f88471262 0x1d9443049318912))))))) (q (q (q (q (q (q (w 0x156c5c447659026 0x2a0e44488870ee6 0x1a04333828313bd 0x1f4c2668a8293bf) (w 0x9740bb8c3113be 0xdec65e8407066a 0x5642858c8106ea 0x20e42d6848910fa)) (q (w 0xd7c61889de90fb 0x21f43f987ed1cea 0x2bd435582f10eca 0x1d9634083670912) (w 0x385a1f2c15907c9 0x1fc43f6866717d2 0x132427183e50fe6 0x21e23b2c4890eca))) (q (q (w 0x24c43b288910576 0x1abe01986af139e 0x7f41bd83ff1cf9 0x57c3b3877304ba) (w 0x101420485688ecb 0x1d962d6855b0eca 0x8ec2168d410765 0x29341548d830b12)) (q (w 0xd0407689230d7e 0x26b21d9c50919e2 0x3b2c6b38a3709f2 0x3afc08a442d8fde) (w 0x20406984f91d0a 0x56465687f30f92 0x10b477b8ded029a 0x10b666785090d62)))) (q (q (q (w 0x156c3a58b891c3d 0x16e475786f690fb 0x24c60138c788def 0x2112216c3b30859) (w 0x30b24d6c8470576 0xb7c140818b1d3a 0x21bc2ad8643015a 0x1f2441c88610dee)) (q (w 0x2f3c51b8345009e 0x11ac33e89d51b06 0x13245d880d11ac6 0x1a344b7853f080e) (w 0x14245cf8b6b199e 0xecc21689ad0b5a 0x1f4415d87d285bf 0x1bdc41c87f08def))) (q (q (w 0x10b416f815902be 0xb7e01986af0766 0xb7445a86671109 0x20bc1b384890ffe) (w 0xc041ba8335085b 0x1abe019828f05be 0x1aac1968ef11109 0x20bc35787df09f2)) (q (w 0x1abe019868105be 0x1ffa37bc1590ffd 0x26b66338885116a 0x2fa441783290c22) (w 0x2a6c30789ac939f 0x21b45f489cf09c6 0x1bdc4178c430d5e 0x1dca357c03305be))))) (q (q (q (q (w 0xc04281837b04ba 0x273e51b87fe935b 0x2ec44d68d630cfa 0x1a3465e896f080e) (w 0x1bdc42988b111da 0xaec44246f78a12 0x23d437b886d0766 0xcc16f86af0def)) (q (w 0x3bc4569888285bf 0x92477a8c1d1dd2 0xd9c33782498912 0xcc16f88dd10a2) (w 0x2a1c3418c008d5f 0x16e430686ab1c62 0xde446f82f104a2 0x18361a082cb06ea))) (q (q (w 0x1834458c2bb1105 0x20ac353886b0652 0x2374419860d90a2 0xb7c35788e90066) (w 0x9442dc8e30935b 0xd04165837911be 0x2a0e1a28efe93bf 0x288c43589df1161)) (q (w 0x26b427c8ee90fba 0x23744198851115a 0xb7c35788e90066 0x22c60a887fc8d5f) (w 0x21ac41c89ad8fba 0x13e44d64a238d4e 0x20cc35789ad9446 0xcc16f885111ba)))) (q (q (q (w 0x1a9c5648ee88067 0x20cc42882c910d6 0x12ac40288e911ba 0x92442842df8066) (w 0x2372124c89911ba 0xc045aa460d8c1a 0x1a9c15d886a8d4f 0x3ba43ee89df1106)) (q (w 0x23a4428860d09f2 0xb7c44c88330492 0x26b401984ab0cde 0x237441982df1132) (w 0xce01984ab10a2 0x15f2124c4ab1e05 0x193c191831f0742 0xb7e63789a10c9a))) (q (q (w 0x54c3f743238bde 0x142419184c90a7e 0x212466b87cf0492 0x92625580330bde) (w 0x158434682df0f51 0x333400142df8bde 0x2de427f84ab0d02 0x14fc28587f10912)) (q (w 0x15f625582df0992 0x17bc4c38c890005 0x54c40540038956 0xb7c27c80030fd2) (w 0xe255894d0afa 0x206c5a382e710f5 0x12ac1638b51130e 0x17bc1478efd051e)))))) (q (q (q (q (q (w 0xb7c27184f50006 0x373c1a58e588007 0xae2163c277169a 0xae6637864f0742) (w 0x12143188457074d 0x5743d980d704ce 0x115e222881485bf 0xca424882df0a86)) (q (w 0xae4191881b10c6 0x19d434186b90bfe 0x17bc63789a10c9e 0xb7e25580030a12) (w 0xa445a68b9d11dd 0x2dac13b8dcf058e 0xc5c15e8da0858f 0x1fb2191c4f509c6))) (q (q (w 0xb1c19187cd02a6 0x13e4667850905e2 0x1f340ae87aa8647 0x38e400f80150036) (w 0x1ae42ff863104e2 0x17bc1918aaf0cea 0x1fd20aec4f90a12 0xca63ea832382a6)) (q (w 0x57627c84ab02ba 0xc7c40983171b65 0x5fc4ac8812863f 0x1ae42ff86311c72) (w 0x2abc32686510cea 0x13d427185ef063e 0x14ec222815d0652 0xb7c26484f90a7e)))) (q (q (q (w 0x92400185090956 0xa8424240038066 0x21e40aec3a115c6 0x31bc327854b0bde) (w 0x2c31842499342 0x1f42150c37b04a2 0x17fc150815f1a3a 0x19d432785ef0d72)) (q (w 0x14244d082f118de 0x193c0ae82b90492 0x9262f78c6f1342 0x151412884450f81) (w 0xbc425582df86f6 0xf942f78bd502be 0xc7e25582490992 0x1fa40af830105bd))) (q (q (w 0x13e42f7831f130e 0xb7e25582490992 0x32f418fc15f0f91 0x12ac1f282df0a12) (w 0xb7e12484f90992 0xdd412883350cf5 0x21e46d9860f06f6 0xa82242c2f10bde)) (q (w 0x285430883751662 0xbc42f78b4f0802 0x183c4218a148543 0x28e431844918c26) (w 0xa84248837b04a2 0x138c26485ef090a 0x92416f82f109ea 0x56418f42a18956))))) (q (q (q (q (w 0x1512242c4f9063f 0x82430984ab08ae 0x2d3c43c8959033e 0x261c32686511086) (w 0x12141508aaf1816 0x13d427184c90bde 0x32f2150c2df0492 0x13e4150831f0a12)) (q (w 0xcc00182490992 0xcc30b85868007 0x24543fe42498006 0x20ac173888305e2) (w 0x261c27c8ee90fba 0x226401985ef0a96 0x822150c0030492 0xae4019426784ce))) (q (q (w 0xae40ae886a8573 0xcc2f78c6f0c9e 0x10d43e0415d8006 0x1f7457d825114fe) (w 0x21442f7886b1162 0x1ff215cc7dd1132 0x28543098a7f06fe 0x13e477487dd0572)) (q (w 0x20ac01985ef02ba 0x23a4124889910a2 0x1ff20aec0030542 0x5745578675146e) (w 0x92444c82a111d2 0x121a001c0330006 0x50c4c9403381ae 0x9ec49e802f0986)))) (q (q (q (w 0x79414c8641149a 0x50e16388b3031e 0x14fa0aec0810149 0x373c75d42498646) (w 0xa8604083e084f7 0x1aaa15cc4691c65 0x2ec453642c79a7e 0xdd42a184071b8e)) (q (w 0x12ac1bd825904ba 0x3a3400142df8a12 0x1b4442f437f8a6e 0xeca22bc5370006) (w 0x96c3b944858956 0xc041bd83751b8e 0x2ec43b38485137a 0x1424281840712de))) (q (q (w 0x12ac42b884b08ae 0x1fba22bc37f02be 0x358c33e8485946e 0x101c65e896f1762) (w 0x12ac42b884b0d1a 0xc3688a6510be 0x1fba248c4890a6e 0x115c1bf849102b2)) (q (w 0x22cc05f8b8a86ff 0x64441244578bda 0x373c6c1870519ca 0x21ec1cc8469008a) (w 0xaec019895f0fd6 0x206c6c8845710c6 0x14fc264837f0b5a 0x1d5c3b3879107da))))))))) (q (q (q (q (q (q (q (q (w 0x150c5d8876b0ec2 0x101c5cc889f0a06 0x226c3468ba10a12 0x12ac29b80030dce) (w 0x1d2c31b8b648067 0x7ac0c582171bc6 0x240c09885ed0622 0x1d243c8879b0066)) (q (w 0x14fc2a18bb10ece 0x227c5cc8503080e 0x16b43468ba10a12 0xc373889b06fe) (w 0x1b9c19184ab0a6e 0x23e2019c5370006 0x26441cc880d1166 0x206c44d89d1090e))) (q (q (w 0x1f5406984f90a12 0x39943118ce08263 0x3a1468e87890c9e 0x37c09882f11b22) (w 0x11ac6c184950756 0x150c2228bb11ac6 0x227c5cc84070a7e 0x16b43468ba10a12)) (q (w 0x13e4255889b06fe 0xc37380330faa 0x2e443fa41318a6e 0x1d0c26d41eb91f2) (w 0x125406f89d08623 0x5340f5818f1412 0x1f5427c80d30262 0x2e84284881b0066)))) (q (q (q (w 0x226c1bf85ad0d1a 0x12ac29b80030dce 0x120415c89d08067 0x4bc09682988263) (w 0x79476a88b283d7 0x12ac74542b9831e 0x1fac1df8e648647 0x1d9447f8d910b72)) (q (w 0x111465e84cd0992 0x3bdc43c815f12de 0x210c48484ab001a 0x124c234895e88af) (w 0x3bdc43c84570846 0x32f4264896f001a 0x34222bc4ab02be 0x101c5b58b9f0646))) (q (q (w 0x115a068c4ab02be 0x34429b80030da2 0x3461bf8033001a 0x28940ed80491261) (w 0x1dca22bc18f0bda 0xc4465e853b02c2 0x3425580330d1a 0x3204405449181a2)) (q (w 0x188c6ce837a8afb 0x193c3e38e6504ba 0x34740a68163072a 0x11140988d911d0a) (w 0x210c27c80d30afa 0x124c1d586d10fd2 0x6f22c3c4ab08d6 0x30b43ce81d50e5e))))) (q (q (q (q (w 0x262c52986050316 0x2b40c88280837b 0x156c2c4864303aa 0xdb41b58143037a) (w 0x262c24a8493009e 0x17742584143868a 0x16b416f8dd306d2 0x12ac4b78cbd068a)) (q (w 0x6f46cb87f0837b 0x32dc51b898b0286 0x161c5cf867d13aa 0x11ac2498495009e) (w 0xcc29b80030922 0x34255837f0b5a 0x2dac484414381a2 0x101c0ac8e88837b))) (q (q (w 0x18dc2ad8a528503 0x102c2b482df8316 0x15c21b4c40f172e 0x1024202856905be) (w 0x50c14083690a76 0x6f41bf85ad0066 0x12ac29b80030da2 0x1f1c0b181308287)) (q (w 0x13e4069857d088e 0x4c2140c7e91086 0x26543f882bb102e 0x1e3c5f283b308ae) (w 0x132426d87810ee2 0xdfc2d6868d0a76 0x2e7c1f583e3037a 0xa041918159029a)))) (q (q (q (w 0x34429b80030da2 0xb7e01984ab0286 0x108c21389831b05 0x1b440a1828105be) (w 0x12ac01985370006 0x34c09840d181a2 0x50e2348d1c8263 0xc24486d116f1)) (q (w 0x14ea068c0d10a6e 0xdea140ccbd1c36 0x1bda16fc30504b2 0x14dc00184ab0da2) (w 0x11fa019c0d10066 0x1714068cd91064e 0xcc49380330742 0x2e84284853f0992))) (q (q (w 0x12ac29b80030d1a 0x1ae411f860486d3 0xdb631c892306d7 0x124c24a804f1b51) (w 0x34c0b289d086ff 0x115e069848687d7 0x218c3ea81eb0491 0x2dc0c380d701a6)) (q (w 0x142437383a114ea 0x14dc001868d1742 0x7ae25583690066 0x1fa41d084f908ad) (w 0xda637380028493 0x124628084cd1979 0x325449385c5064d 0xe8465e84c91b22)))))) (q (q (q (q (q (w 0x14dc3688002864f 0x2ec2ef89a4899b 0xe8453a80b7030e 0xcc1938509099a) (w 0x1b4412444cd83d6 0xc26683270a12 0x72193c0330a6e 0x1e945a280731aee)) (q (w 0x34c32983970346 0x3b5c2bb80d701aa 0xe1c2e28a75016e 0x57c01985ef0742) (w 0xce0f5832702c2 0x4b44f541eb85a6 0xc9e29d812f825e 0x12ac45a871d114d))) (q (q (w 0x12ac29e88a6899b 0x35ec5e8873889b7 0x8c410683370e02 0xdec1ba8e61005a) (w 0x14f613b89eb0522 0x193c3408d1d0fd1 0x14f417883010d56 0x74413b805109b6)) (q (w 0x13246e7800d0066 0x1fc229ec4ab0a7e 0x15a44364571859a 0x124c234863d12be) (w 0xf841ef83990756 0x251c2f280830ba2 0x161e16688788afb 0x7ac019853d0afa)))) (q (q (q (w 0x14fc2648543088a 0x65c37a453d8956 0x257c2b6878d10f2 0x3b4234863d17f2) (w 0xe641d584990926 0x20c2e883e107be 0x132429e86d111ea 0x150c29f8407088a)) (q (w 0x373c00680330d1a 0x3af42f1453d8956 0x38f4355822d05e2 0x200c0af87c909f2) (w 0x343fa87ed0ffe 0x22d440582770d02 0x14f46e781eb09b6 0x8b6255827700a2))) (q (q (w 0x2e8429ec8b51015 0xca2bec68d0da2 0x8b426685898ae2 0x8b60f584ab0afa) (w 0x8b440683b30fe9 0x221a116c1eb0956 0x2ebc0bb82dd0cce 0x133629b84890d02)) (q (w 0x202c3f9866705b9 0x13e471e42dd8fda 0x1fcc16e87c906c2 0xca1b0c6d10fda) (w 0x222443e45dd92f6 0x1b4421645df910a 0x177a216c53711ea 0x23da2efc00d0582))))) (q (q (q (q (w 0x15a22f6c90902ee 0x3a431e85e316da 0x108c24c849301c6 0x10b42ef85ed0eea) (w 0xcc34683390f26 0x101c2a1828f001a 0xcd457d82310922 0x8b42ee830106ea)) (q (w 0xb72074c4ab03d6 0xcd4074880b0da2 0x14dc244830106ea 0xa3c0f5822d0bba) (w 0x2f440cb8b8a81d3 0x156c5c4873716e6 0x1b4457a835e85bb 0x20bc44288f5085a))) (q (q (w 0x1e043ac82dc885b 0x2bfa16ecd610efe 0x11ac24983ab0106 0x34019868d05ba) (w 0x150c22284070a7e 0x1b4426642dd8956 0xb7416088171122 0x8b42ee8033085a)) (q (w 0x14fc264828f03d6 0x202a074c0e90956 0x3a40ac815f06c2 0x177429b8489051e) (w 0x7444de81eb045a 0x3522074c22d0066 0x124c4ad856d08d6 0x22741d583990ab6)))) (q (q (q (w 0x17440e083df07c2 0x3444d887b0106 0x7062a18445080e 0x224c1a389d50621) (w 0x2dac006834d0382 0x12ac203853f0646 0xdd411887748383 0xb76281830115f6)) (q (w 0x1da46e98c591725 0x1c5c38d87030e62 0x190c2c28a5286c3 0x3bc05480ad1d4a) (w 0x124c1a2804f06c2 0x19f44ea8cb7092a 0x2e7c16e831108d6 0x2dac00681c10fea))) (q (q (w 0x101c29f85430646 0x74434689bd0956 0x3a411681eb0066 0x3a60e8897c815b) (w 0x3be3f681310f91 0x5640af87c909f2 0x8b4056814d01d2 0x1252056c4ab0066)) (q (w 0x56407587d50286 0x171c1d086988263 0x150c0e0c4450287 0x2b4116c4ab0066) (w 0x1114193886285bb 0xcc166814303d6 0xb740af80ad0956 0x4c61698130864f))))))) (q (q (q (q (q (q (w 0x3bc26481c10a75 0x8b40a6813101df 0x2b42558033064e 0x5640af80ee8263) (w 0x4c416e814d01d2 0x2b601984ab015a 0xdea074c0e516fd 0x132417885451a4e)) (q (w 0x1a042a586d1155e 0xcdc39840ef8bde 0x7062e380ee8263 0xb7636881eb09b5) (w 0xb72193c4511a2d 0x1fd216ec0ad0a12 0x2b428582dd107a 0xbc46db8bbc85bb))) (q (q (w 0x122436889691a36 0x151426483618d02 0x2b413b84ab05ba 0x15a45b18afa885b) (w 0x13e42ad83990f92 0x17441b0880107c2 0x3434686d1199a 0x1a04280850709fe)) (q (w 0xcc056850b0106 0xb743ff842d088a 0x704056850b04ee 0x70625582dd0066) (w 0x3a1471e80950ff1 0x119404380a309f2 0x32b43e4808304de 0x21e0af814d0fda)))) (q (q (q (w 0x704019850b0da2 0x162204ac2dd015a 0x2de404a80ad0a16 0x1fca04ac0ad0912) (w 0x2b428580330582 0x3b5c00e4095812a 0x354227845b0f12 0x2dc0a183870742)) (q (w 0x169c01981eb1136 0x1b4426d40ad812a 0xeac6c141c18d62 0x20c3cd83df06da) (w 0x14fc20384450962 0x142419180510a86 0x21ec13b81c1114e 0x2b40f5889f10c6))) (q (q (w 0x2542d280330956 0xf441bd40ad800a 0xbc413b8dcf00a2 0x13242a589691a9a) (w 0x169c2c08005197a 0x169c3ff41eb8956 0x12ac0f5850b01de 0x2542d2803303a2)) (q (w 0x39040a140ef815a 0x3bc73d8b2909c6 0x160435880330d1a 0x1b4462180950b4e) (w 0x221c45a880081df 0x18ca0f5c0ad0956 0x13fc1bc82510016 0x18240bb8ccd066a))))) (q (q (q (q (w 0x2542d286d103d6 0x389a005c681015a 0x3bc00541eb88ea 0x39e41d98d4c8017) (w 0x2da077c5810956 0x2244124830119fe 0x2b4077822d0a12 0xecc43c40b7812a)) (q (w 0x2b425580b710c2 0xecc47f40b78016 0x202a077c4ab110e 0x169413b88b5143a) (w 0x389a116c4ab012a 0xedc6d087a108e6 0xf7c6c8839d077e 0x32f422284c907c2))) (q (q (w 0x224428480830a86 0x169401980ef045a 0x12ac05b800b012a 0xd0472640ef815a) (w 0x3bc430887910de 0x2b404a85a50956 0xca005c0b70016 0x226a005c00b059a)) (q (w 0x1fd204ac89d0b4e 0x7044538509101a 0xcc25582d310c6 0x7444be8033059a) (w 0x15f404340ad8066 0x56401984ab0766 0x2c05681590fe6 0x2c16080328017)))) (q (q (q (w 0x11d406684808017 0x1ab405d8e2a8067 0x120a043c64d1a0e 0x2c7444d40ad879e) (w 0x24cc73589c71092 0x1d5443540b7982e 0x237c428888311ba 0x2dc00140ef91c2)) (q (w 0x37820e0c00b182e 0x2c643f7422d86a6 0x1ffa124c8450f9e 0x1b9458e827715da) (w 0x21bc2e987f085bb 0x2182124c24905ba 0x1b944238885163a 0xb745d9824885bb))) (q (q (w 0x3be738800b01de 0x220c124c2cb1d21 0x2c46f800310a2 0x2c0018c171ce2) (w 0x8b60d9822c85bb 0x212443d8e570fea 0x259c27f8e6b1dda 0x70416e86e509d6)) (q (w 0x391462343239ce2 0x1fca1b0c3670dca 0xbc41b08e6915f2 0x1b940a680d71abe) (w 0xc8c07784eb132e 0x305a077c2dd0dca 0x214473988830492 0x92600588df0006)))))) (q (q (q (q (q (w 0x9242758ead18d5 0x1aea077c0ef0bde 0x19d437f83450c06 0x1f745218ce10f1a) (w 0xbc418082f305fe 0x38945c3840d0572 0x156c0c78c4d1986 0x92600588e10d1a)) (q (w 0x1f741808edf0531 0x15dc0c3808709f2 0x17bc1d085c514ea 0x2144435824911ba) (w 0x2c0018c171d22 0x2c46f8e730576 0x1a7c4b4408781de 0x2c743de424990be))) (q (q (w 0x2da16ec6e50f5e 0x2de043800b1ce2 0x17bc1d085c51681 0x3bc15d80b68647) (w 0x21c37284610646 0x13ac12440b78912 0x37e2124c8450dca 0x2114124814d1d9a)) (q (w 0x13ac37289970016 0xbc40878d5e8493 0x5bc16e825d06f6 0x265c124814d0dca) (w 0x3a7a124c4eb0dca 0xaec12442dd89d6 0x11841918e71016e 0x122407780870dca)))) (q (q (q (w 0x2e1c20682b8810f 0x2de0c78c4d0602 0x3be00582d31131 0x37441314323810e) (w 0x259c5808d91086e 0x39ac499881b05ba 0x2c60b84eb0912 0xc8e191808706c3)) (q (w 0x2c1b6cec70ff9 0xf4616088828767 0xd9c731800b0766 0xdb474843b38016) (w 0x2c1d983d10016 0xf461808d388767 0xece04383b30645 0x1cd438080e918a9))) (q (q (w 0x33a2216c3371b1e 0x7b2235c6e51bde 0x33a2258c6e51bde 0xcfc6f787ed03da) (w 0x7b637283670682 0x6c235c4b108d5 0x12246f78b010792 0xdd2258c6e5010e)) (q (w 0x15c2266c14d1d9a 0x7b425884cd1d8e 0x21c00586e51266 0xecc19184eb06ce) (w 0x310c3338c4883db 0x11ac40b88430d02 0x2c02258c6e51bde 0x98a266c96718ca))))) (q (q (q (q (w 0x259c58084cd0772 0x122449986e509d6 0x21c25886b1010e 0x7b41d9832306ce) (w 0x113c22d8016810f 0xf1409287d883db 0x2c1b488988647 0x3a3c00140ef81de)) (q (w 0x20419340038016 0x3bc1b6800286d3 0x113c69540038016 0x106c4598ee90732) (w 0xece2dc885111ba 0xe541ce8cc70039 0x115c6c8865308e6 0x1f7427c8d1d1d0a))) (q (q (w 0x20ac43583b30602 0xc441866b01de 0x220c15d80870016 0x398a001c00b0006) (w 0xc00580ef06ce 0xece00588e90da2 0xecc160836d1105 0xe005800301de)) (q (w 0x3004310861d118d 0x70c4df83df0a66 0x3ba46c88323077e 0x20cc2d28ee70106) (w 0xe043800b0006 0xa005c1c10492 0x11aa077c00b06c2 0xc04386b1157a)))) (q (q (q (w 0x2c0421b82628383 0x13ac372893312ce 0xd9c2e081c18382 0x21c244800b01de) (w 0x382c29a400b8006 0x13ac3728967198e 0x194c2398c6d073a 0x35c4af86490c9e)) (q (w 0x2c27580870912 0xe4c566400b8006 0x219c45e80c9021a 0x364467e86e5132e) (w 0x39ac0e040ef89d6 0x2c07785a50912 0x3aea001c0870006 0x25dc043400b8152))) (q (q (w 0x1b9c45140038006 0x2f840f240878dc2 0xc0414840ef9b0a 0x57c0b087a4821b) (w 0x217c1a088468383 0x19fc1a586bc8387 0x1cc417982908493 0x6ec3968729032e)) (q (w 0x2cac15580ed1be2 0x26020cbc27713fe 0x148c24f41bb81f6 0x1664515820884c7) (w 0x1934343868917ce 0x1b743048acb1b86 0x63c5b9432386b6 0x17042cf436191da)))))))) (q (q (q (q (q (q (q (w 0x351447b436d8776 0x30ea1d9c8d31112 0x16ac2c5441b8dae 0x17642eb89c108d7) (w 0x240423884a50756 0x234c33680fb058a 0x227a1d9c3b31112 0x11c424f44b198be)) (q (w 0x12c62588870899b 0x17642eb85ab0b19 0x15c6619839089b7 0x292440488bf1acd) (w 0x252c533457d914a 0xb5c431830909aa 0x1bac435458585a2 0xb443e888770b0a))) (q (q (w 0x16260d68d988b0b 0xb8a2e0c5e518bd 0x1bac3ee4117822e 0x171e37588e685c7) (w 0x23a41498d3d1295 0xb8c2e386eb0dae 0xb8e2c28277117e 0xb8c1a086d70b25)) (q (w 0xb8c375888285c7 0x359c52f42e3858a 0x202a2c9c8bf0fe6 0x174e26a894b1632) (w 0x174c3e48d670fd1 0xb5c2c986d70afa 0xb8c2c288bf058a 0x161607d82b68afb)))) (q (q (q (w 0x164e47389b511e5 0x315c212863d0925 0x17760db8ac08bb3 0x166c2cc80610391) (w 0x178e00188968bbf 0x1fda2f6c4df12cd 0x61432c460582b6 0x244c448460d8306)) (q (w 0x17b2309c8a71016 0xc41346178a3a 0x19ee1da849e8ca3 0x19ea33ec5211619) (w 0x2f7c34e467b8a42 0x8400b8da70722 0x16b44674689803a 0x34d234cc84f11ae))) (q (q (w 0x1994131469d8cda 0x8420087b484c7 0x185c5508017003a 0x1a7e3748171154e) (w 0x14c2353c6451649 0x1abe25084a5097a 0x1ba61d085cb0afd 0x1bde30a83c117b1)) (q (w 0x3fe07f80fd0721 0x1c5e232826b0149 0x1e9a38ec0810f5d 0xc3472f472d8102) (w 0x19d463484a28e5f 0x31e239bc6450c9e 0x132c1f6474384f6 0x95e12b87728e93))))) (q (q (q (q (w 0x11e414580fd0171 0x182435d87988eb3 0xcfc6b247618bfe 0x1e2417887f90ecb) (w 0xc046b347698f42 0x1dfe1818d668ee3 0x2ec32986b70531 0x13242f282ed192a)) (q (w 0x1ade1d086970d2a 0xeec0c081850b3d 0x36ca2cfc8270cd2 0x15c23c0c5290a4e) (w 0x19a40f783d91366 0xc43445718776 0x1e463758cf68f1f 0x752175c5c305d5))) (q (q (w 0x62e0c58b870422 0x1e6e0c281811571 0x25c23cec3410d75 0xd043b047a58b9a) (w 0x19dc00d8015003e 0xb143d047619062 0x1e9e00d8015003e 0x7c16c8dab0ef9)) (q (w 0x1e9c1a0801b002a 0xb4440f87891086 0x33d400f80150036 0x29ac3b0883e8f53) (w 0x16dc2cd8e471086 0x6040c2883b0cba 0x1e243d487a71062 0x7c00a801b1076)))) (q (q (q (w 0x1836238860c8ec3 0xc2440989950545 0x5fc0c182f10606 0x1ea620784d88f4f) (w 0x1e823dac6810c19 0x1f0619a83410b0a 0x1f023fbc3411271 0x6c00a8183003e)) (q (w 0x103c70647c18302 0x30fc19d83450d2a 0x2af456b86771296 0x167c3d38e930f06) (w 0x6c00a801f0b72 0xd1641a882102fe 0xb041288caf0f41 0x1fb2402c08303d2))) (q (q (w 0xd14418480d868e 0x7c1a28788902b 0xd16418801b002a 0xc2cfc5b90b3d) (w 0x20c42ff8345107e 0x1e6e1dd879a868b 0x1a546c685e712c9 0x1444749878306e6)) (q (w 0x5fc48e87a70a2a 0x203440a88351042 0xc41f86771062 0x209c00a801f0036) (w 0x1a6a3cdc8310f36 0x1642406c4870992 0xd143cd87990cc6 0x1e240c281811062)))))) (q (q (q (q (q (w 0xd1600d8015003e 0x63c3cdc5d1101d 0xa6431d86b70f06 0x2ec06b881f0526) (w 0x1ade00d8015003e 0x5e41c584cb1055 0x6cc624858f165a 0x257c3d086490c9e)) (q (w 0x6440c788130576 0x156c2b685d10efa 0x121c3c18399073a 0x1a5c20784c905da) (w 0x6c00a801f0d2a 0x1fb2176c5a5106a 0x1e2415d87a115da 0x205600a801f0036))) (q (q (w 0x22543c181e50f35 0xbb431d8815103e 0xd140bf87a70d6e 0x7c3c48003107e) (w 0x207a176c01b002a 0x1a5c31d881503ca 0x121c04184c90efa 0x1e0c3d384891c2a)) (q (w 0x16040c2817f124a 0xc41f83450f12 0x1e6e00a801f0036 0x1f3441584ed0281) (w 0x24a40a6815b02c2 0x944137837b0f56 0x794407808303d2 0x7e440a881f0662)))) (q (q (q (w 0x1e6c3d382050302 0x1e0c001883f0f12 0x7c0c2817f124a 0x1e82198c01b002a) (w 0x63c13b880f0582 0x1eae00d8015003e 0x5e438287491055 0x330c0c88bff04fe)) (q (w 0x193c3be87a11892 0x257c16682bb0c92 0x1a5c26487ab1026 0x15b42f383310c76) (w 0x1e6c1cc839d171e 0x1e9c3c18e7f0ab6 0x20840c2817f124a 0x20fc1a28581106a))) (q (q (w 0x5400f87890006 0xa62198c2ed0036 0x1e0c382c2930f56 0x1e9c06b8925103e) (w 0x5fc17683310176 0x1e24001883f030a 0xbb600d8015003e 0x1e84198c2bb1025)) (q (w 0x17443be82cb189a 0x225424387830732 0x1e9c4a586b70992 0xc41f817f0b4a) (w 0x1ade00a801f0036 0x330c3d082b90661 0x103c3c1877d0596 0x160473f86951296))))) (q (q (q (q (w 0xc41f87a70cee 0x201400a801f0036 0x6040bf89250f4e 0x6c001883f030a) (w 0x210c35b8015003e 0x6c1a2878905da 0xbb63b08015003e 0xcc61cc85671019)) (q (w 0x7a4128828d0ff1 0x1d5440780830ba2 0x1e9c41a818102fe 0x6c00f80150b4e) (w 0x5ec0178b20851b 0xeac62681e51052 0xcd4252877d06e6 0x19b42c280fb0582))) (q (q (w 0x6040c1828d0f42 0x1e9c23888351042 0x7c00a879f0b4e 0xa363d387050036) (w 0x2d0c42187710fd9 0x2b3c271882b0802 0x8c68884711362 0x7c00d879f1a3e)) (q (w 0x27ac3d04567802a 0x6c00a801f0cda 0x7c1da8a288b0b 0x20aa35bc01b002a) (w 0x40c1ba809f195a 0x318c2908433020a 0x127c20087c1094a 0x1ed434188430d6e)))) (q (q (q (w 0x159c05d85850c1a 0x347c04880230602 0x7e4146883f1a22 0x11c43c4834503fe) (w 0x6c00f80150f3e 0x5fc2d289248207 0x35b44174105830a 0x40e0c2817f0206)) (q (w 0x20ac27584ed0665 0x2d415182bb0ed2 0x7e4081881301ae 0x1e7c102817f0306) (w 0x40e00d8015003e 0xd0454c85ab0e65 0x1b4455741838366 0xbb408141ff8d02))) (q (q (w 0x41473f41038ec2 0x5fc6b641058b02 0xb4c4074205830a 0xbb63c18ef9051b) (w 0x51629d81450a89 0x7c082820505d9 0x416081801b002a 0x265a176c4e9153d)) (q (w 0x40a199c4e90de2 0x416082883b05ae 0x4160828dbd0205 0x4141a2c2c91025) (w 0x31442c541058206 0x13b424345678b1a 0x13a426e84008b0b 0x9dc1a982aa8c1b))))))) (q (q (w 0x13fc48f87f88d6f 0x19742de824c8e0b 0x1d861108a948eab 0x28d23b4c5211469) (w 0x5c44b5479b8a3a 0x1eae36985ec8f4f 0x120a3dacd8f06f1 0x22e41cb47c181aa)) (w 0x191c2518a3501ea 0x7cd8ca6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979533911),(2,1491011),(4,8781695141208258961583),(5,126113435359428612),(6,67),(7,1805979735667294212),(11,119860593524869),(12,1108007568822427798),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(19,468400752277233669),(20,8052374130474456311964522525278231),(25,14765432979),(32,7342691439533838475398),(40,36573585135079029607907335),(46,74357498236005667501695111),(49,609136323133350497794323972231),(53,9408979023550479835298),(55,127556637565063),(60,114362498031749),(67,141304223694912),(71,8117035822322813411369),(74,8486529200182671515712),(78,860240859504279581),(86,115462076792969),(90,14765711541),(91,257522661737749239885184868358),(104,8560320695475333660840),(108,292768063391268881),(110,896315842521899142),(116,14647106643980540108804),(119,2150185501824244315472405742198790),(127,7932987261437885997188),(128,963869838073323654),(129,1573027),(130,1335399),(131,9187550532977523703905),(134,292763116192956445),(139,36874525164759746403885085),(140,2150128559605231334346751075393563),(143,8080475631340185878675),(144,15369732311),(146,14765162643),(149,140204444541154),(151,418865005472260125),(152,118780872779649556926545964),(154,87970997764231),(158,66498963579883003948712076),(161,15369633961),(162,3579082729849251946527),(174,936845490254913676),(186,136904097587350),(187,140204712976574),(188,140202833838287),(189,544992186539229222),(190,544996034964398118),(193,532359556296967053707024195625),(197,3837386693621563334694),(203,144296673280162957671179105701973771796520),(204,10773348923201055662084),(205,125909249401001),(208,1044961022799421573),(209,810742502202318980),(210,1026915284316102788),(211,1026919682362613892),(212,1026919682631049348),(220,17614360195764928077432756408097587204),(221,127008023134391),(222,17046528094),(223,609136625549358421578226147490),(224,702640713217089569),(225,9371765736939972976680),(228,819750800968704134),(229,1035927981531660455),(230,572025878461669447),(231,69827377856572),(233,19647332235249081842548777),(238,554003234286264358),(240,4686035993059998187599),(241,21104030009139818081447655068085469228),(242,454896551270432809),(245,1802387),(246,14631444613),(247,15503909011),(249,544992186538844167),(250,307041168638452088749129302044),(254,436884902143926289),(255,140204712960188),(256,864795044384989340),(257,6612318099878378303703048291762182),(258,1876131),(259,563017030409134125),(260,102266259734690),(265,307041168638461097597651427356),(269,9445872507300859060397),(271,1153052362061512877),(276,8744747577974843482260),(278,4685936917164583100447),(281,79327204186965461012833467434564999974414723166814212),(284,30239925592079),(286,14765629588),(292,69825297080375),(294,609136625549358428175966994566),(299,2150158271677774314969489882882095),(304,32038895664264827462058000),(305,1148541614467727558),(307,837766849014022289),(317,232759326963664195722418372612),(320,55830030234717289286803185428972798017),(324,9408979012556504391863),(326,12953346088),(331,1148554809681100897),(336,127557309071505),(348,31435797894589808457883654),(355,1153060607593316540),(357,38387232159450402621153321),(366,16980385997),(367,292758717542432797),(368,441397847418920998),(369,9482761497892474323009),(370,77380587633858430155210914),(371,77380661434338376915804322),(373,75264081897717705106325636),(374,140752589529248),(382,68725651234845),(392,307041169708493860410606764060),(393,1382790499313735283148478972880297312118784006),(394,869298643609600157),(395,633901773380005391369460228258),(397,67703646360091815297081385),(398,1139514621251829917),(399,85768417058849),(401,77078097843478995083387042),(403,1044962121035686024),(404,864776896872185889),(406,9408978992213727133853),(408,5460799251301416796197),(409,123708817023136),(418,12953346100),(422,69825297080351),(428,1148524020670759074),(431,1148522920622260386),(432,1026879545892315177),(433,105565935550637),(434,38387195238940657437827113),(436,127558852665489),(437,110621398517228527652814911),(438,9076838540038265708710),(443,4685909894469522219088),(447,2150187986168168853756142850523212),(448,819750800968704151),(449,140754468610253),(451,1876115),(452,127558449922184),(453,262474421489161483201370275844),(455,15101173908),(456,887298196832829572),(457,896305396087570564),(458,950348591616016516),(459,124804368744580),(461,178125984538628),(466,9445872502352050094242),(467,125908712800453),(471,468430989786751023),(472,1468220762757849094),(473,7181353014),(481,122060220784775),(482,123155302629472),(484,1035945575865442438),(488,292768064196567069),(491,140754200355045),(498,3579082729849721724959),(499,12913288357932668919838),(500,436884901540003869),(501,990898031766511766),(502,15053020595190753755202),(504,923326993851793540),(506,1148544912331382946),(507,932334193106534532),(509,15503483006),(510,986377388634980484),(511,468430992672546863),(512,119860593524899),(515,436900846807654432),(520,1744450652739608897727085804568580),(523,74960485185585412266180756),(525,17114800374),(534,1182079706313987707294388824990926874981056516),(541,936862535101046920),(555,14765555869),(556,1153045214564942029),(561,1153045214430232721),(565,4464607518428148318249),(567,262470492332655769768214151186),(578,6198678032995133693992),(584,4464548965035184226333),(592,122060220711062),(595,123709488226454),(600,7084360440965059412075),(602,572007736318550042),(609,31435318328795581733175303),(610,17181958393),(614,135254830145734),(617,103913848496181),(620,262472305979671133941301526556),(621,544994385696464934),(624,9445746396066401747101),(637,1153060606586618013),(641,4685909893919765954589),(642,3579082731499056005151),(646,572024229798355023),(651,123157584019520),(653,981897982156013608),(662,139650929770548),(663,139653010940118),(665,1071984270166769830),(670,76771438561933075606413367),(677,140204712960220),(687,292763116192899092),(689,4501496501875354517541),(691,98531513050719486512644174),(695,1153045214430617760),(696,70126220901799928511389858),(702,1157563659410702401),(706,123708212748436),(707,139649319157812),(708,2150098843603716459575852614696964),(712,1108016365720846502),(713,1134981881210372192),(714,936835043887792261),(715,77380624464302782478155950),(718,1035953266741813289),(719,15503482966),(720,9150242661430939549736),(730,1062976521021759652),(735,1153052362330136752),(736,1067421839351357493),(739,1157563659410440288),(740,436884901674221599),(745,628911322467797254074937024541),(748,31435871735624144110870598),(750,4058752127208975163439),(751,609138438975003871658447847592),(752,3726535066004918345748),(753,1139528366354800704),(757,1639370194458083372),(758,1153060607929073883),(763,77380587629361430147793064),(765,626467786025566774630070681732),(766,1135037413527748780),(770,292763115588919313),(771,1648386740299874350),(774,123709890871459),(777,9371810780636921692192),(779,1153060607929049303),(780,1144045712428351662),(788,17614238560735380151424580822902341649),(808,139102583545977),(829,1108009217821393103),(830,1153045214430683343),(836,68010121102126211715580006),(839,1144037465621381325),(844,9150611998933997396054),(846,118211594469559),(847,139103322169537),(848,626472924587516475052981125288),(851,138003139313814),(855,76775866352537745550262422),(859,571987392802840598),(868,1153061708313116862),(869,887268507200053349),(884,129757741392036),(887,14765711517),(890,1751936540138848260),(891,9408884439714182652111),(892,1769950938648330244),(893,1787965337157812228),(894,631425590922509368908993396908),(895,1751958533056086060),(896,1823994134176776196),(897,3318039),(898,67403001496340026037870647),(899,7748447747163028619411),(900,144295842289544234200470197633010444263441),(902,3252501),(904,3318037),(905,140752589668497),(906,15101075613),(907,779210706197250184),(908,3252503),(910,98965240840208),(911,1148557009912447198),(912,3318043),(913,14315123785353289572356),(914,3252517),(917,3252519),(918,9194160144),(919,562979093835259945),(920,1769972931565568044),(921,38387232159441056772317225),(922,1783483730447679532),(923,1130521714037350462),(924,1819512527466643500),(925,1842030525603495980),(928,14499618272979467206722),(929,232759326963551605731734110212),(930,1108003719927685303),(931,1134987379641188476),(932,1010196854899879905402200621122),(933,544994935452770340),(936,311992928795602618697247981598),(938,75264155684695099590377606),(939,3252549),(940,968374535534575763),(941,3318085),(944,8117346605888185802900),(945,3318087),(946,436884902009823263),(947,14942340130748496445506),(948,9076811512392852299911),(949,14610298737421724516418),(950,3318097),(951,3318105),(952,4685909879623765975069),(953,32039854998555396720312336),(954,17614096561584327188230061121174118446),(955,3318111),(956,35737282273297),(957,80273342496875),(958,756685010740740136),(959,4686035998006323879967),(960,9408843898519966613556),(961,1026900988382969956),(962,9408974512256620175567),(963,144295676237479092629783422816950273032236),(964,864771401797632064),(965,1134987379439861884),(967,1139528365549494324),(968,16711999713),(969,4575283464424686755886),(971,1652857348336697348),(972,1143994578694602878),(973,9076811514592211124359),(974,572024230267854903),(975,963850593599782998),(976,819735405523927094),(977,1035908187637710950),(978,17114833145),(979,1148541614937571521),(980,269902968640626434001976442908),(981,1148557008301703387),(986,122105418783585388640698400),(987,4422080338314117699579800034803847),(992,14094467205),(997,1148557008301211796),(998,125909316911319),(1003,1148557009039925468),(1004,1008886589873487968),(1009,70126220825214540153864254),(1013,990891434696556676),(1019,572017630178107414),(1032,1108003719121903763),(1036,495452590638030889),(1038,17114521807),(1039,810728206269186100),(1041,3984965149811403989012),(1046,454893802491289620),(1051,262474118076966323544475885574),(1052,140754468380829),(1056,74357498236005667501957255),(1062,178128199131145),(1068,468396903785209861),(1075,15503990919),(1081,138550612820022),(1087,864791743903596608),(1093,140203236311206),(1097,571992890360979485),(1098,1031414484554457148),(1104,292763115857453076),(1109,391848905400557599),(1111,3984965149812410720297),(1113,3837377668281373466665),(1114,3579064714899979952159),(1115,15503909014),(1117,4612122915974922108945),(1119,1134992872366907445),(1120,1148557009711014095),(1121,1116972980930379896),(1125,2150098844208105591414070947512326),(1130,125351036977206),(1137,2251609936497483573855380341899308),(1143,21103644531929143198848045331077283846),(1153,69825297096763),(1155,3837197511650619736100),(1157,140752589652125),(1161,292766964819165215),(1162,292766964819157021),(1163,8265105215405815439414),(1164,3800466176732373336143),(1165,626473226892776309469433274421),(1166,69827377741886),(1167,572025878461472799),(1168,6383316631413488566420),(1169,69825297276990),(1170,127558718603428),(1171,15369732277),(1173,1148536116574019782),(1174,3837386676579804168214),(1175,572025878662799391),(1177,16980385952),(1178,15369633928),(1179,1153061708313116883),(1181,572008833413799958),(1182,423386749323337750),(1183,16846127252),(1184,1153060608667254932),(1185,34088551882774),(1186,391847256133115935),(1188,1148539965200285846),(1189,69827377725500),(1191,14094073989),(1192,14094344325),(1193,8053588008),(1194,1148557009912430812),(1195,1153060609405583580),(1197,495453140528439366),(1198,1148557007965921468),(1199,14765670581),(1200,106113677393950),(1201,463926290647785513),(1202,13540387581146570522690),(1203,140752589668572),(1204,140204712886460),(1206,8053489704),(1208,140204713124072),(1209,7932847631706153353351),(1210,139103590695108),(1212,1062975421309026473),(1214,4295409704),(1215,12952453160),(1216,127008023134358),(1218,15101214925),(1220,98967322140813),(1221,572024229194113079),(1222,1148557008301686972),(1223,8486529217774857560160),(1224,88521222651934),(1226,9999646748),(1227,140752589652128),(1228,30240126828564),(1229,92368976379944),(1230,100065557790772),(1231,136349442048052),(1233,4295393320),(1234,139647976980532),(1235,262470492037476332793191841836),(1236,968383332164452484),(1237,9445872513898734166197),(1239,810736454149341236),(1240,14765711508),(1242,15369773192),(1243,32039854985043497856811012),(1244,117653515960360),(1245,139102315061396),(1246,3624304680),(1247,127557107761288),(1249,562985691710398496),(1250,13758603411),(1251,810736450055700532),(1252,963858837386477632),(1253,88521222914112),(1254,88517128732700),(1255,8412287321841152483393),(1256,990880989202006164),(1257,1013396237888684168),(1258,69825498669118),(1259,454892702778236933),(1260,123153356161064),(1261,1148557008704381135),(1262,9224371956933029240979),(1264,83021986971678),(1265,1143997327339405366),(1266,4464548966684451979286),(1267,563017029805056029),(1268,563017030140600349),(1269,32989040254996),(1270,563017030140657693),(1271,9076816019291618558130),(1272,13758603412),(1273,571992890495352870),(1274,87970997764241),(1275,292766963879641105),(1276,3468384250457051414550),(1277,16710549556),(1278,15570935944),(1279,34088551882790),(1280,8523395679379461947524),(1281,68725651243059),(1282,274854729019115366590001463342),(1283,572008834085085206),(1285,1004372540053184550),(1286,571992890025443359),(1287,572010483352469535),(1288,9445881522749001547998),(1289,463901001746030614),(1290,1139514621721690274),(1291,563017030140698653),(1292,32989040255012),(1293,554002134774620196),(1295,9224480046622017282231),(1296,4685936917165052977193),(1298,3837377660034230853670),(1299,571992890495377446),(1302,77380550686333686760734924),(1303,100067437764742),(1304,1148555905367113890),(1305,562985691106377760),(1306,1108007568553951367),(1307,572024228724351007),(1309,103912238432348),(1310,144296838723723621971026709771024144056324),(1311,563017029805252677),(1312,130300517498972),(1314,4612172464368527114300),(1315,68723436593188),(1316,141303955308668),(1317,8707903660211597377704),(1318,69825297104947),(1319,391848905400434719),(1320,9445881522749001547966),(1321,38387896237737305700835372),(1322,30240126844950),(1323,141304224751742),(1324,292764215905927199),(1325,3247018808627060588566),(1326,563000534983155732),(1328,572025878662783005),(1329,1157563659410440256),(1331,1157562005512503348),(1332,9335174028461703037104),(1335,3579082729849721446429),(1336,135254830145686),(1337,1108009767241474203),(1339,7084252354570109820981),(1340,553994437119369286),(1341,6641399892414101381172),(1342,33551602663459632861003820),(1344,14430011540),(1345,571992889958408224),(1346,1117012568181407864),(1347,1153052362061488304),(1348,1121523316177813670),(1349,9076811512392852299974),(1350,1108009218089869510),(1351,31133308239327158300123167),(1352,118210789040275),(1353,9150553435095270719608),(1355,314470321470415540720478142508),(1358,572025877991710751),(1359,1153045214430601376),(1361,1153060609605869629),(1362,1153061707440578720),(1363,1153045214095073440),(1364,9076870067985174544455),(1365,896273507364388902),(1366,14610298723676822274079),(1368,9076843046387410083975),(1369,14094467253),(1370,9445881518900173889726),(1371,77380661366797577248817318),(1373,14430011573),(1375,1013430327111630998),(1377,1044962121102721159),(1378,1148541614467727510),(1379,117659959222405),(1381,1148544911525945506),(1382,127008694124680),(1383,139103322128532),(1384,127558718603469),(1386,115458654150789),(1387,69827377872958),(1388,15369773189),(1389,572025877991792671),(1390,9297978754048064987190),(1391,136904097587335),(1392,1135007169977704471),(1394,125355601207437),(1395,140754200363223),(1396,887309742778802308),(1397,1116993323036344440),(1398,391848905400533023),(1399,8560329705973257527462),(1400,8560329705973257527465),(1401,1148541615004549255),(1402,1153061709319733421),(1403,572004985123282975),(1404,571992890830749727),(1405,292763116058705949),(1406,92368977051688),(1407,114362498228360),(1408,15101116585),(1409,4685765757837211066397),(1410,17282012711237326575327518455906025508),(1411,9445881513402145570985),(1412,1144014365272825887),(1413,810733703222796349),(1415,1144032512986611838),(1416,9371972902526926135401),(1417,824251100920053800),(1418,562985691240456221),(1419,824257697989820468),(1420,292764215905869853),(1421,34088820334630),(1423,4612172464368527310884),(1425,9445881522749001416894),(1427,8117513257767505510534),(1429,47832917008403),(1430,47832447107091),(1431,77078171589914098054824056),(1433,122106193731488467680346156),(1434,108313439338637),(1435,120960373399709),(1436,139102315258013),(1437,3837386691973973729321),(1438,3837386693623241170985),(1439,572017632325591071),(1441,140202162667727),(1442,16980263117),(1444,69822679752751),(1445,1108007568553951255),(1446,391843407506776071),(1447,1144034165945630846),(1449,16912310332),(1451,8389484636),(1452,68725651243067),(1453,69827176046639),(1454,69825296998447),(1455,1148557009039663292),(1456,32947139744644019507281964),(1457,37480722203630075017445425),(1459,3984965149810598518789),(1460,15503966423),(1461,8523702366),(1463,14899929271),(1464,1148557009711120606),(1466,1148557008100319422),(1467,247725470584791078),(1468,139652338819167),(1469,129757943210210),(1470,68725651284027),(1472,127008492937366),(1473,468430992672219143),(1474,468430992873758767),(1475,486445391383175204),(1476,31435871780665638412476448),(1478,9445881511203122577584),(1479,486445941273698372),(1480,572005537026596895),(1482,1157525168114368566),(1483,468429892825489444),(1485,222658420056068),(1487,69825297129531),(1489,1153061707843354814),(1490,119687567144360528807575596),(1491,1153061707440578750),(1492,140203236540631),(1493,468430992873545735),(1494,103908211408928),(1497,16980385949),(1498,572025876515348512),(1499,8117535766419792642076),(1500,108312969494662),(1501,562985691508899871),(1503,1148555359436914878),(1504,572025878662856735),(1505,122604070346814),(1506,990910128676315293),(1507,1652879341253935148),(1508,118203875909655),(1509,9408947493956987895931),(1510,869294795519344656),(1511,4464548966684452077590),(1513,69826370846779),(1515,9298167939327006572692),(1516,9408911461862038323398),(1517,1153061709319471277),(1518,85771571437601),(1519,8043748802220791185540),(1520,262463237855265752723526688774),(1521,1148553160413692070),(1522,14905446628855839596585),(1525,981902380337037398),(1526,562985691509088288),(1527,9408947493957323702462),(1528,74961592138865116760277112),(1529,118211594346631),(1530,1148554258850832504),(1531,572025878461554743),(1533,9408947485158948569250),(1534,468430992873914404),(1535,463926292258414633),(1536,1008926177124515936),(1537,14094540948),(1538,1044962121573073032),(1539,127008023117960),(1540,136354073288824),(1542,38085258972469627871150124),(1543,563017029805154349),(1544,37782953690066077199343648),(1545,1108013067185807526),(1546,140204444549335),(1548,1157565308946088000),(1549,4612122919274195189789),(1551,15503843494),(1552,70126220933327874010955926),(1553,4611978782641884487709),(1555,84023517582450822507380754),(1556,14429888645),(1557,1044949476047986823),(1558,3837377666631099293704),(1559,1144037465621504209),(1560,15436906723),(1561,127557309087877),(1562,571992890495336480),(1563,115461875736723),(1564,1049456924033458338),(1565,17181909238),(1566,140203236565158),(1567,69827377872990),(1568,2576128490155799620174094440783916),(1569,140754603188429),(1570,17114800360),(1573,31435871794158843363450912),(1574,463926291520200745),(1575,292764215704543254),(1577,463906499438460975),(1578,463901001544548359),(1581,140202431144134),(1582,1148553160413692102),(1583,563017030878896181),(1584,1157564204535513140),(1586,1035950524204638342),(1589,1139548160517742812),(1591,1153060609606852828),(1592,7932856639454627004456),(1593,1067410293070250052),(1594,1108007568553951415),(1595,887301495367712808),(1597,950348591616041092),(1598,120960977502356),(1599,1044961022799421613),(1600,3579064714900986667039),(1601,454896551404675113),(1602,135254360244374),(1603,990886487297138836),(1605,140204712665245),(1606,1121527164602982497),(1608,1044962121573073092),(1609,14765711556),(1610,15369732306),(1611,1153060608667295932),(1612,1153051262079860905),(1613,122060220211335),(1614,563000535318634528),(1615,140752589668512),(1616,127008694296791),(1617,14765670533),(1618,1121520017173348560),(1619,71335183677961894102401192),(1620,9297839136966555172918),(1621,139104932921559),(1623,571992890830938160),(1624,562980193548083220),(1625,16979828869),(1626,14765236357),(1627,69826371084375),(1628,118209647952019),(1629,1153060609606910013),(1631,571992890495352854),(1632,9187519006129790566568),(1633,4464575992130506661895),(1634,563017029805056045),(1635,135255434215631),(1636,1148545463832297679),(1638,1153061709118496990),(1640,1044962122244219013),(1641,1040449725517054102),(1642,15369650324),(1645,563000534513369133),(1646,3247018815224130453511),(1647,1153060609606557853),(1648,1139548160517439645),(1649,571992890495377430),(1651,1153060609606820028),(1653,292764215905853460),(1654,1108003719927685270),(1655,8264961052936457691189),(1657,292768064196575261),(1658,2089209),(1659,17181909223),(1660,1153061707910340784),(1661,1153061706366836926),(1664,15369691343),(1665,136905708339425),(1666,2576128491667288936085707345477676),(1667,124809335308436),(1668,8412526037911579992116),(1669,138546787041332),(1670,17114800359),(1671,436884902144024605),(1672,16980304077),(1673,436884902144081949),(1674,4685936901221664596009),(1675,1044962121103302792),(1676,4686035998007800373303),(1678,16980263069),(1679,16980304029),(1680,1153060607593439420),(1681,135254359851143),(1682,16510541959),(1684,9445804952206936891567),(1686,1139537163991171100),(1687,1153045214430601409),(1688,14765744276),(1689,129757876101316),(1691,121504558719036),(1693,562985691710218269),(1697,15369691284),(1699,1013406682913554568),(1701,127556637491333),(1702,8486529194685113376822),(1703,16712122593),(1704,16711950551),(1705,77078245444448234050519202),(1706,572025879535558743),(1707,123709488013469),(1708,9335178538108174434461),(1709,138549807513654),(1710,995408230879887496),(1715,572010483352567839),(1716,1144037465621504206),(1717,628947897160025248592247275670),(1719,571987392802971689),(1720,9408852910117267865652),(1721,1121527164602867895),(1722,8412679160296561352741),(1724,10847144930335655264275),(1725,2028404386586195586886435954900998),(1726,722987208486467894123423760388),(1727,122105418783585388170838045),(1728,4612122919274195460125),(1730,454892702778335252),(1731,115462479855749),(1732,9371756706103030153236),(1733,119687567288493311217205314),(1735,14905446628856175190060),(1736,1802373),(1737,120960239321221),(1738,869275001425002550),(1743,572025878663061566),(1744,981897982156128310),(1745,1135026966690889852),(1746,81917307691044),(1747,1035947774888738918),(1749,463904850171043881),(1750,15101100201),(1751,4464575966839121977352),(1752,21104030036374498170841165133007650847),(1753,981897982156111924),(1754,262474118076930293647676858374),(1756,1044961022799356068),(1757,3800484172986658979881),(1759,563009333223759925),(1760,67623992074276),(1761,9445881521099197178046),(1762,69827377856604),(1763,14905541226988472623148),(1764,9371594577066536214561),(1765,633902378433319108630298624204),(1766,16616688747296235092697038377055305734),(1767,423386749323370515),(1769,14905446628856040955950),(1770,6198808639032118452264),(1771,1013431975908999325),(1772,563000534983155748),(1773,88512699531280),(1774,120956212289669),(1775,1008892638194090080),(1776,572008833883758630),(1777,468429893160902701),(1778,123705863176220),(1780,108864805871752),(1781,981897982155915292),(1784,454899300049502253),(1785,10847144917140509089798),(1786,486445391383273513),(1787,6641507992001781465140),(1789,490925348289396781),(1790,906210496653136089734894305340),(1791,572024227247915055),(1792,633902378470293655521213210786),(1793,144296839149681463164869650319338067173403),(1794,609136625549358421578226122914),(1795,77078171598925696362324088),(1796,1139534415548121233),(1799,15369609380),(1800,9408956494009484279928),(1801,9335065932723052249140),(1802,8560325195776425787526),(1804,1112516666678870180),(1806,20937491027505779936238007667455672342),(1808,9445881521098727366875),(1812,9445881522749001294014),(1814,9445881522747994546338),(1815,136902083084340),(1818,1071984270166843558),(1819,2398346975799675191327),(1821,1076487319165960318),(1823,9408979015856448528546),(1824,981899631423553588),(1825,9445795942808659026095),(1826,571992890830938144),(1828,139654687866944),(1829,1139540462795194525),(1830,574473998380409084658464571447),(1831,1044962120431427623),(1832,3579091737048439324689),(1833,2150098845719558045365482201071620),(1834,2576128490155799620174094575067180),(1837,1153045214430625949),(1842,127557309087879),(1843,123709689569413),(1845,16980385985),(1846,16980582631),(1847,544753163818933820264635596944),(1848,1035953269896061033),(1851,3468384250458058186783),(1852,9371981942711529709673),(1853,8486529193585601749044),(1856,1153060608063275196),(1857,1139532215585407016),(1858,16979828883),(1859,120959433744517),(1862,1157564203729944616),(1865,15504023716),(1866,67405252188283597323616392),(1867,1139547059999326328),(1868,1139548711078707320),(1869,14905446626656480772125),(1872,32989308690452),(1873,9150292207624044707960),(1875,9150125540348340396085),(1876,1116962534629826615),(1877,15235514516),(1880,17614035657403322253988199937570127876),(1881,122106193731489567527477280),(1882,1139532215585505332),(1883,7674732831760427630725),(1884,423388398658183190),(1885,126112335646474244),(1888,122406174444905658178387972),(1889,292768063861022749),(1890,450657327793896215046481420308),(1891,572004985794387999),(1892,8264843959344669630517),(1896,8264961069979492089943),(1897,16710631476),(1899,16980336836),(1900,7268503610982702424105),(1901,17614339905927684190041041413173665798),(1902,127557241979016),(1904,123158255108150),(1908,1139533865859792992),(1909,139649319157814),(1911,65894242622850078675615876),(1918,139646432968756)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2724521 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x156c1ff8b8506e1 0x156c1ff8c4a8fdb 0x201650181e48ff3 0xdea406c16113ed) (w 0x14fa40ac25d02aa 0x225447a481b96f2 0x20860c3885f031e 0x179c1c58b790925)) (q (w 0x242447f86e911ea 0x19e431c84ab0912 0x1a6c2f281870d2e 0x2ec05f80bd1042) (w 0xc3c6ec828f1b12 0x1d7c101438b89aa 0x337437d86f91b16 0x24242f382c11122))) (q (q (w 0x23d2101c5811192 0x20841c582030b6a 0x179405d80bf017a 0x362431d8639030e) (w 0xc3c34b8dd90d36 0x80e255828f09aa 0x21e21c5c0b511b5 0x165a249c90f05a2)) (q (w 0x8660fb8219044a 0x165e48883031bb1 0x8622dac0431d0d 0x68c0d383d70b86) (w 0xc0c50c46e9851e 0x1ba44538a490df3 0xb1444882d7030e 0x19c40f683e08dd3)))) (q (q (q (w 0x30ec06a848308e6 0x10c06a84830c92 0x7b648786e9006e 0x7b60f682d9121d) (w 0x19c6021803f0905 0x7b424946e988e2 0x16d42648dd883db 0x2fcc4484493830e)) (q (w 0x26941c389990f32 0xfc05d8471030e 0x13943f448219a86 0x17602e824c904b) (w 0x93627b84e5002d 0x19c62388671161d 0x20a633483c11515 0x23fa417c4711309))) (q (q (w 0x2aec1cc898117fa 0x23d42388187034e 0x7b441086711622 0x20ce1878dd88ce3) (w 0x1202338c6e90ce1 0x20d623886e989ba 0xef432580b90f31 0x12dc25d84a10946)) (q (w 0x23fc73c8bfc9077 0x23d423881871302 0x2c3c0f688210732 0x2c4683483d8086) (w 0x2d3c3cc836d096e 0x116c01b805303be 0x2da41ec83dd089e 0x39e433488b70776))))) (q (q (q (q (w 0xb4c37941df8b4a 0x1e6461b81a90432 0x3a6c3f442198cde 0x1324272875b1bb2) (w 0x6742da839b10f2 0x103411d8219004a 0x15b42b5858f12b6 0x2d3c2ad8ed71222)) (q (w 0xeec1de845b11fe 0xf841c483ab076a 0x24242e8808307ba 0x77c47a8471030e) (w 0x7b44108671107a 0x85c108837a833b 0x86623a8c3683bf 0x321a1b6c7970c0d))) (q (q (w 0x5a42a7438989da 0xa94309458f89da 0xc488830906ce 0x3bac0f6819d11b6) (w 0x1d6e03987988ce3 0x1e5e1c38ad9136a 0x9743e3816f02b9 0x1e5c572837b04a2)) (q (w 0x1dca0aec85f08c2 0x36042a285070812 0x1a5c12e86790d36 0x23a425584d506f6) (w 0x217c464890902ba 0x57600189110612 0x572410c2231669 0x7b40ce88db0ce2)))) (q (q (q (w 0x2c441c3875a82bb 0x19442f825d03b6 0x2043e380830ce3 0x161a01bc187006e) (w 0x3bac00189110df2 0x67446d8587830e 0x59c3b0483d83da 0x12ac47484ed0712)) (q (w 0x15d402e438981a6 0x5040d98ae511fe 0x293c02f86490ca6 0x202c3f5895f0536) (w 0x121c4f18ae905b6 0xd9c42184ed022a 0x278a02ec85f01a6 0x17447481150a7a))) (q (q (w 0x17e06988db00bb 0x1de418384cb0c51 0x2eec1f28c81080e 0x202c5bc87c7102a) (w 0x24240b3816311d2 0x4f214dc8db1192 0x202c1f284c918fa 0x4e01d80430026)) (q (w 0x4c47484ed0b69 0x217c1c4829b00be 0x1fa40698037107a 0xc488866f02ba) (w 0x4e0f6819d11b6 0x13b447481591015 0x19bc02e40378b6a 0xdc1c480d3029a)))))) (q (q (q (q (q (w 0x2043e3403b91b6 0x61c01b803b0ce2 0xde00981ed033a 0xdc3f481511015) (w 0x236c0f685870026 0x38741554013833a 0x4c16988a6806f 0x12ec1c381268077)) (q (w 0x7ec11089210282 0x26240d381a30fd2 0xc488828f0406 0xec00988a70a5a) (w 0x23a40ce88db03da 0x142c0d6875080bb 0x3aec6e78b2d1656 0x9dc148872f169a))) (q (q (w 0x21e444882031332 0x17401282c9057a 0x4c45381871212 0xc488803b10be) (w 0x236c0f688e90956 0x80c3f4405d833a 0xc48889a501a6 0x1740f6819d11b6)) (q (w 0x2de460d405d91d2 0x1740a681650fd2 0xc48888e90956 0x229c0f6819d11b6) (w 0x4c77e405d8026 0xa3c3cb81a68027 0x1fa4187849280bf 0x244402f85b509da)))) (q (q (q (w 0x17400988db0006 0x4e0f6819d0076 0xc2401dc15b06f5 0x17e48a880a80bb) (w 0x329209ec51d0031 0xe8c3e0415d88a6 0x2d3c25b87cc833b 0x194c23f8e0f1a02)) (q (w 0xe8400985c5124a 0x44431283e0834f 0x236c255890f0ce6 0x194c241857f034e) (w 0x171449283a10c8e 0x34c3f441a78026 0x11cc12e848307d2 0x119422d8b4f0f8e))) (q (q (w 0xb6442f83e1089e 0xb4443c85cd1c92 0x12020f6c4ab121e 0x886069820389ca) (w 0x11cc12e83e90fd2 0x113c2328b4f0f8e 0x21e472482d910be 0xa6e255890f05a2)) (q (w 0x1fa445f85d31221 0x32469884e509c6 0xedc1df8b4f0f32 0xa6c1ef8c4d11fe) (w 0x7b41cc83a3073a 0xb6442f81a711ea 0x224416888791c92 0x12ac48785cd058a))))) (q (q (q (q (w 0x1fa468e859683db 0x97423a84c907d2 0x44c3e3879913a2 0x44404080730216) (w 0x21e40c781ed00fa 0xb6472482d110be 0x23d442184ab121e 0x42c6a54113834e)) (q (w 0xeec2dc8981161e 0xe6462641ed88e2 0x7b44b188fe8537 0x69c47a811311b6) (w 0xfa605d8d848713 0x124e3f48d1d1221 0x6d415c80b70606 0x31345c3817b081a))) (q (q (w 0x23fc2528b110756 0x7b407d88a7121e 0x224433682bd058a 0x11c40e8818f0712) (w 0x69c47a811311b6 0x374c0178b9a816f 0x28644cc856d0ad6 0xc0c1808492836b)) (q (w 0x2d3c5ef8edc8713 0x26c424184e30746 0x124e23888431a22 0x2c3c5a7883b0901) (w 0xf7c4df83a3089e 0xdea296c47107ba 0x18b4128826f1b92 0x14b41d5858b0bfe)))) (q (q (q (w 0x1bcc1988a450bca 0x27ac05d84931222 0x9dc62981b50712 0x224448785a70ab6) (w 0xb6404188a711fe 0x242416981ed0582 0x44c46d84710a6e 0x217c2e881a711ea)) (q (w 0x56430940b7816e 0x192c151880b05e2 0x229c41d8b4f19da 0x11f416482bb161e) (w 0x30a455d838b073a 0x236c23880b710f2 0x17da05bc0130226 0x1612089c5c30dc2))) (q (q (w 0x173465541a781a6 0x7b61848e44836b 0x2e32198c15501b1 0x5c44cb438b8db6) (w 0x173431a449389d2 0x1fb4701452d88be 0x2c2c23582df0266 0x4dc3f8855b0fa2)) (q (w 0x53443680850176 0x265c2e2841f090e 0x211443184e9073a 0x1e3c64c849310ee) (w 0x2194244852d10ea 0x16942ff840310e2 0x18c4304886f0c6a 0x3d4252408588be))))))) (q (q (q (q (q (q (w 0x2f7c1da80168267 0x10cc2098db2826f 0x2654240441f896e 0x36ca235c4c909aa) (w 0x14b6229849389ba 0x14f67698bf713f5 0x38da067c0cf0229 0x25c443b89fb0612)) (q (w 0x5bc3d7825d0b9a 0x155c3e8814d138e 0xb6422f88451cb6 0x13a443c86d90a6e) (w 0x147c29287f11b66 0x14f443b457590f2 0x16162ba84ff09d6 0x265a231c16f08c5))) (q (q (w 0x271a2c3c5850dd6 0x13fc29b858717ee 0x30ea2bac9fb0aea 0x43c24085878c92) (w 0x21dc37185851266 0x3d440f45758aea 0xcfc06c88448b0b 0x1ebc76989fb02aa)) (q (w 0x15d416c87130fe2 0x161607c85848aeb 0x16522bac6eb0ae9 0x10ee03e84510876) (w 0x113c53482511869 0xbc435584e31b66 0x1f442ff815f1c8a 0x19245a28d1d1032)))) (q (q (q (w 0x173461d88790c8a 0x21ac76986e119ea 0x19bc4b688770aea 0x16563708c3a88a3) (w 0x21bc089845110d9 0x21da089c9fb10ee 0x25b2089c1131cda 0x44e337811303a2)) (q (w 0x2a9c7098a9f1b65 0x117c6d944518c2e 0x155c28e859788a6 0x13fc2aa45d38aa2) (w 0x12243c78877187e 0x265a2fbc62b0bfe 0x17dc2f28dc50992 0x1e3c43b817108c2))) (q (q (w 0x1bc42ba88750912 0x2a9c17684928bef 0x99430c44938ba6 0x19f46d945d38c56) (w 0x5c4249461389d6 0x17de2fb88690de2 0x18a632d8ab5020d 0x21d2338c27d0b11)) (q (w 0xb5c43a476199ea 0x174e2e986348ef3 0x69c27680d31cdd 0x271c2494315862a) (w 0x554506449390d6 0x1e5e1d081a68c6b 0xee3e88b0b0075 0x34ca25fc4bf0cb1))))) (q (q (q (q (w 0x1f061d385f18be2 0x2da41dd841f07b1 0x1d46fb84a08f9b 0xf641ee841f00fe) (w 0x1fe06a83fc80eb 0x204c22d8db3070e 0x48403a83bd1a02 0x21140a183a11a86)) (q (w 0x4843e6886f0b56 0x301a03ac5a50742 0x36442c241438106 0x26040a1841f0f9b) (w 0x1d473d8d0916d2 0x1e044a4407588e2 0x1fb61ea84868287 0x14b241dc66d18e9))) (q (q (w 0x19a4266452d8826 0x20fe36e8ccc907b 0x245243ec4131c81 0x32403f48959616) (w 0x204c1de83cb0906 0x161203fc87d08e2 0x11c403f84a1033a 0x1fe20f84ab10d2)) (q (w 0x1fc1e5c52d10d5 0x21ac0ab854480ff 0x111423284610f5e 0x132403f87f10a5b) (w 0x10c449b892a80ff 0x187c3394435886a 0x1fc43a865b0d86 0x2c2a25cc4b9083e)))) (q (q (q (w 0x187e264894b09ca 0x21d408984b910f2 0x12e603f877910c6 0x3902266c65f0999) (w 0x218225cc4130972 0x218243ec8791a32 0x22c603f8875058a 0x44c1e58d1914cd)) (q (w 0x1fc3bc886310ea 0x13321e5c8b10972 0x187c08948b18862 0x22c46d984b914ce) (w 0x218c1e588690826 0x107c03f88750ef2 0x107e22b87d08797 0x1ab225cc50f0fe1))) (q (q (w 0x21dc17886ab0c4a 0x28844d1891d15f2 0x21ac3f8815306a6 0x26541ce8db30a3a) (w 0x120423f887910c2 0x13fc21986650cda 0x128425286a710de 0x11c41e587cd1302)) (q (w 0x1f360418aff0c3f 0x17444378a211089 0x22e65c18c549163 0x1aaa45ec5851301) (w 0x1afa463c6ad0c36 0x185a464c50f068e 0x21d43c7886b18c2 0xf6a476c68d0226)))))) (q (q (q (q (q (w 0x1f463d48f980e6 0x21d4688878e9243 0x207a494c68d0226 0x24c66c889b10192) (w 0x2dc2347c3ef0d1d 0x24c43c749398cca 0x24c6346811310ea 0x1e3c1de83b51d6a)) (q (w 0x251e346811310ea 0x318447689290c25 0x44c43a878f10d6 0x3ad417246138d1a) (w 0x24e45ba824f1026 0x21e436886810f1e 0x23b6346811310ea 0x21e44768d110f01))) (q (q (w 0x1a3408988750f1e 0x28843e688448f03 0x2112476c86f0f9b 0x2fcc2e88861045a) (w 0x24c43f88e6510de 0x328c25c861f117a 0x251c3c784711d6a 0x1a3408988750f02)) (q (w 0x12e4309422d8c26 0x184e30789388973 0x8b430984b910f1 0x1a3408988750f1e) (w 0x19a44588c328973 0xd4c250849f0b0a 0x184c43c844f128e 0x44c43a878f045a)))) (q (q (q (w 0x12e63f884b90d1a 0x12e4430866d093d 0x1a3408988750f1e 0x19b43a2449f928e) (w 0x1a3408988750f1e 0x251c47644b9845a 0x12e4430835309fe 0x127c3f8852910f2)) (q (w 0x44c43a878f045a 0x15c4609449f8d1a 0x204c24f86690b72 0x1a3408988750f1e) (w 0x24e2116c22d089e 0x8b224fc60f0a52 0x44c43a878f08e2 0xdac35e422d8d1a))) (q (q (w 0x1eac2cb854c86d7 0x21d43c78e130a46 0x12e6368868d0226 0x1542309c4d514dd) (w 0x11ba30fc5550796 0x2fea055c4b30156 0xf1c669446f8cca 0x8b448f88768967)) (q (w 0xd4c3e6474590c2 0x199427f88790fe2 0x3e443784a50942 0x2fcc1de8861117a) (w 0x21da3c0c4710022 0x21da3e6c22d1786 0xf6a458c22d123a 0xe8c03f84dd026e))))) (q (q (q (q (w 0x4da03fc8131b22 0x161406484a1106a 0x2614409807f103e 0x11c4458850f10d6) (w 0x21aa03fc3530f9a 0x143c43183d30bee 0x161451081830942 0x1fc041807d108a)) (q (w 0xd4c3e68b6910de 0x60e06a8ad480ff 0x24721e9c0d51bb9 0x1f42c245f7868e) (w 0x12942ad8aaa8f9b 0xe1c0d9866510da 0x211440f886f10f2 0x20c03e898100fe))) (q (q (w 0x1f3423887f10f02 0xea03fc86100ea 0xaf427b886304ba 0x2dbc54884b7026e) (w 0x211406489b100fe 0x20c03e881f10ee 0x204c3c0871d045a 0x3241e78a8080ff)) (q (w 0x60c2528057103e 0x11c403f88750cbe 0xe8c54040578f9a 0x60e2c2807f81aa) (w 0x2922c2c8950fa1 0x1f420b6c16d04e2 0x1cc417e8b7d135e 0x132c34b8693042e)))) (q (q (q (w 0x181c3ca87410cf2 0x8f23a0c87110ca 0x1d0421385410992 0x1d062018115029a) (w 0x3540648781103d 0x8b443b87410f9b 0x15c4ad817b0476 0x21ac358814300ea)) (q (w 0xeac4a484ff158a 0x11c40c18665094a 0x1d41dd886e80eb 0x60c2388665094a) (w 0xe9c3e6848280eb 0x1994676807510da 0x60c23889490a4e 0x1d43a2887880eb))) (q (q (w 0x1d0627f87f102f7 0x21ac43186f10925 0x1d1606989d28927 0x21dc1788c6119cd) (w 0x1d143e88585122a 0x5ec287886b0926 0x1d0425186450fe2 0x60c02b847110c2)) (q (w 0x17da02bc07510f2 0x1e041c9417b89fe 0x17de15e88628927 0x17dc3f8817b10f1) (w 0x15c5b7822d10ee 0x324249405780ea 0x21e40a18c0301aa 0x60c32f84a51026)))))))) (q (q (q (q (q (q (q (w 0x14f402b887508e2 0x21d4089817509fe 0xe4a02bc18300ae 0x133456f81750162) (w 0x50e2748db280eb 0x240c4d3830706a9 0x19dc35e8c3f047e 0x131a0bac7670ea6)) (q (w 0x2e8a020c47f0082 0x77c4d3417b8dba 0x310a0c1cb8f0ff2 0x93c50844938da2) (w 0xb9634086c705ca 0x11c465180751361 0x14f636882e4899b 0x2420a1c4dd0285))) (q (q (w 0x1d0605080a302c6 0x1d4e1d180ff116d 0x176209ac0f90269 0x8fc5e345d98846) (w 0x32dc48e836b1206 0xe6a1b5c6770a22 0x1e5c3f3402b8056 0xe6e00188f311ce)) (q (w 0x217415d818f10ed 0x202457080eb1ab6 0x63c5768d0a8f03 0x126c1d58b0110ba) (w 0x248c31b856d0f02 0x153c27f8a37149a 0xc404834708c2 0x265c1cc86db1222)))) (q (q (q (w 0x1f9c0b384ed08ae 0xe6e1cd800311ce 0x126e147833f1a15 0x1e061a183390dfd) (w 0x1e5e33583bf1081 0x1c1a23dc47b13dd 0x93c15b42b38566 0x2633581c50012)) (q (w 0x93e21c8ad10041 0x15e420c8cc70041 0x93c2cd42b78af6 0x11d432c868b15de) (w 0x93e335855d0506 0x93c159829f056d 0x11d432c8a730d16 0x93e141855d0cd6))) (q (q (w 0x15740e28c7f0411 0x36e20e2c24f003e 0x2c40048209053e 0x1574127801f0506) (w 0x15e411382a28013 0x7140048e05033e 0x1574335801f049e 0x6841c940098506)) (q (w 0x166c2cc8181038e 0x67e004855d0cd6 0xe4c2bb861d07b1 0x67c3cb81a10742) (w 0x16cc004855d040a 0x67e1d385768013 0x8d421784af1409 0x2d4c1b986bd0d76))))) (q (q (q (q (w 0x19dc62f840f0d1a 0xfda0d0c3031296 0x146a0e2c0c901aa 0x1720e3c4dd09d2) (w 0x16e41ee422784ba 0x269a127c3930722 0xdd434d82310812 0xa0e64e8b7d06f6)) (q (w 0x12e025804914b5 0xa7e1f783f30a55 0x1a546fe840f12c9 0x1a5c25786771296) (w 0x2b5c48e842f0cee 0x4141fd88308567 0xfce1ac86b1056f 0x5fc2f785c50af1))) (q (q (w 0x9145184185830a 0xab21c5c38b199a 0x1a521fdc2ab1be6 0x84618383730422) (w 0x106648e823f187d 0x166626e84e91509 0x3ba2125c24b0391 0x147c3d5459b89d6)) (q (w 0x187627484588b67 0x1e6a383c6d117b5 0x11e4099479788ee 0x10d629484348267) (w 0xe9223cc6d51c59 0x1b4417343a58dce 0xc8e333832285cf 0xc5a3cdc5d714f9)))) (q (q (q (w 0x100434443178dce 0x15c60c085708d13 0x95a0c5c5a90315 0x5ac18a41f183e2) (w 0x7c60f8877484af 0xa0a0bacb6b02e9 0x91c04d428396ae 0x23ca04dc0a5013e)) (q (w 0x327a18ac8fd0b4e 0x1dd637886e782e2 0x17c2258c5d50961 0x1a1c710439f873e) (w 0xa2c08f45f18db6 0xfcc081835e823f 0x23cc2d6885c86bf 0x46e08d84b487e7))) (q (q (w 0xc340e782151431 0x24341cd88a4896b 0xe5434e87a08737 0x313447a469d8726) (w 0x19e425786968f57 0x1f365bb81d4895f 0x20d607a80f90fb1 0x492420c6e5192d)) (q (w 0x56c06c41258196 0x13cc0b48e0881b3 0x22560aa8af882d3 0x23fc400889d05e2) (w 0x1a0c2d98cdf0d56 0x1efc279856f1b4e 0xc47d86e302d2 0x11346d3456f91a2)))))) (q (q (q (q (q (w 0xe0c2b785470bda 0x234400188fb0dc6 0x19d451b88fe8707 0x227409c8d59131a) (w 0xe0c2ab880102d6 0xc47d84f30dc6 0x19242ca413991a2 0xc47d81390902)) (q (w 0x227209cc4f311a2 0x13ec1788325112a 0x1efc291880111fe 0x13cc22c813902d2) (w 0x5a433e8da682d3 0x1b9409c84f30c2e 0x5a621581cc8273 0x7362138425187d))) (q (q (w 0x44a192c00310b9 0x22ac452438385a2 0x223c16b84279012 0x354446c8383058a) (w 0x33e03e80ce8707 0x24b222cc4ed1969 0x1c5a279c5ab0366 0x314c21645478116)) (q (w 0x15be03e8746885b 0x17b636b86090c51 0x18a644780f31951 0x2662023c0470095) (w 0x2e32025ca1917c2 0xfc66a47178dba 0xefc6d1878b08e6 0x15bc1f083dd089e)))) (q (q (q (w 0xe7c1d08e93070e 0xfcc42e85ab11fa 0x3d43c543f38b4a 0x12ac45a456f81f2) (w 0x86441082a28e8f 0x29402c878b0202 0x1f1412884671a8e 0x245406c837905e2)) (q (w 0xb44486874711ce 0xb3442e81090216 0xcfc0a8856f11b2 0x29609486291012) (w 0x3643e2816f13e9 0x2294439885d067e 0x13744af40d98592 0x35c11e410188e6))) (q (q (w 0x29406c423d89d2 0xb2445280d7014b 0x23641cd8809059a 0x243416683f3016a) (w 0x36647382c90706 0xbc457c81791221 0x10c08a82a3029a 0x202406c83d3158e)) (q (w 0x195c15d82c9114a 0x35c4af80b5090e 0x239c080823d1b46 0x36676389108087) (w 0x18c4122c24504e5 0xd8c24183a90bfa 0x183c38986c9126e 0x229406c86db0a4a))))) (q (q (q (q (w 0x17f206cc4531012 0x91431886330ae6 0x1b2449b83630906 0x1b6c292860f0e26) (w 0x364052424588a6 0x40411e8da301ae 0x202416688730576 0x13b43f382c9114a)) (q (w 0xaba021c8e70086 0x1ccc1d584a101be 0x9140d98911014b 0x11c4414852111fa) (w 0x202419f804311b2 0xb34452885d07e6 0x35c15d88730592 0x8f46d18383121a))) (q (q (w 0xcc2021c8e70202 0x27d43e240d9868e 0x2364614856f03fa 0x2434404833f0e8e) (w 0x21cc16482d1114a 0x10c06b82cd10ba 0x39c0c88700848b 0xabc5fe8d7f01c2)) (q (w 0x7f43e281630fce 0x217424d888f0366 0xe6447982bb11fa 0x2aec6a188b7059a) (w 0x10c06b88c5120a 0x1d1c46c83f3029a 0x243416488a50086 0x91443982cd05a2)))) (q (q (q (w 0x10e12281091012 0x2e3a122c33f0661 0xc1c1bd439b8b4e 0x22d43f843a984b2) (w 0x1fb21e9c4ab137a 0x7ac40f43f38796 0xf920f5c07d00e6 0xec276886b0956)) (q (w 0x1fc415e886304ba 0x21a4116887710c2 0x20c422871d00ae 0xee0f584c90ec2) (w 0x21bc0d580ad1115 0x2b60328daf03b2 0x20645ff819106d9 0x7ae0d981d71986))) (q (q (w 0x7ac43785b90e2d 0x94412e825510c6 0x1ac402b886910ca 0x34241f9803b015a) (w 0x11d4064838710da 0x1c74422881f014e 0x194041807d00e6 0x378c0e7403b8ec2)) (q (w 0x142420c40ad8bd2 0x95602b886883d7 0x35c430f43f38956 0x211220cc6db05da) (w 0xe746d6849b93ee 0x1e3c6d988771616 0x21d4291851f0a4a 0x271c0b3814d0aea))))))) (q (q (q (q (q (q (w 0x15be435816f0f5e 0x1b242cb821f0715 0x1b6c40986090be2 0x15ce01d89b48717) (w 0x30aa2cbc6db12cd 0x16f4648461f877e 0x99e13582668c53 0x21ac162876110f9)) (q (w 0x19bc3bc88630aea 0x44e089805710d2 0x15d60af84d50a89 0x1fc2319c3411a25) (w 0x21dc43c871d95b6 0x15c43485f7045a 0x1d8615289bc8e67 0x11ac296477983a2))) (q (q (w 0x2b341ef865310d6 0x18243c7887717b2 0x44c43a803b0b72 0x1184640886a8a5b) (w 0x130436647bf888a 0x11d406486870172 0x2c5c40f8db30516 0x1efc1f083a3073a)) (q (w 0x1fc429683b7077e 0x182433585b90076 0x1b2201dc8690e66 0x21ac36d84190ade) (w 0x14b41f9803a8a5b 0x1ccc304811310ea 0x218c2dc83228077 0x15c39988130076)))) (q (q (q (w 0xe2e2dc838a8077 0x21413583310f5d 0xe2c2928db30bf2 0x21643485f10db6) (w 0x52c0a480e30239 0x132c39087730852 0x32046c084070e72 0x9741298bbb0a7e)) (q (w 0xfcc0ac850b06f2 0x1e3c43b808510d6 0x2194438805710d2 0x44c43a88450416) (w 0xd6c1af88630fe2 0x1ccc3bc803b066a 0x1e3c38e88768077 0x15c434811310ea))) (q (q (w 0xe645dd8182810b 0x265464a848710da 0x101c26484cb0bb2 0x21c41f28c811b02) (w 0x1e3c43b83f310ca 0x21a4285811310ea 0xf4a071c15900ae 0x21a43f880e30b56)) (q (w 0x21bc089887500ae 0xa0c2a240e38076 0x21aa08ec4d50612 0x174424d40e381c6) (w 0x1ebc0a18b0b0f0a 0x15cc2cb814d02ce 0x21dc36d84190e26 0x14dc2b784188287))))) (q (q (q (q (w 0x50c071808510f2 0x1e3c071808510f2 0x38e089887500ae 0x36441d183cb07b5) (w 0x21604288788293 0x89c3d7816f0832 0x204c49087450fa2 0x1e3c43b876108ea)) (q (w 0x44c43a80e308e2 0x11d440989208297 0x252c0a188788417 0x5242648b0b18ca) (w 0x3dc1058d9108b2 0x21dc01d814b162e 0x21d407184710f1e 0x132420f41438226))) (q (q (w 0xfcc28583e51b02 0x21b20a4c11310ea 0x132c1cc83a10306 0x2eec1f28149080e) (w 0x24643f881590a16 0xfcc3bc88450b56 0x1e3c43b814310d6 0x38c234847110d2)) (q (w 0x44c43a886510e2 0xee2fb803b10de 0x134429d84090d25 0x50e19e86fe81c7) (w 0x21bc0a4c1ab1115 0x126454789f90756 0xfcc43080eb0a16 0x1fc401d811310ea)))) (q (q (q (w 0x2114435805710d2 0x29ec430414b90f2 0x21dc435814b0076 0x22d4431414b845a) (w 0xec43087f105a6 0x21d4435814b07e6 0x57c08e414b8226 0x9b42dd8716823b)) (q (w 0x52e0a582548307 0x127c25c420b8832 0x1fc42c288770f1e 0x44c43a820b02ce) (w 0x8b60a5803b10c2 0x21d43c786e508a1 0x212089c14b0226 0x292042c863045a))) (q (q (w 0x2961a081b30b56 0x1574345819b037d 0x21a454e87f08337 0x21dc01d886100ae) (w 0x271c10588790226 0x52c29b808506ce 0x150c10788e28077 0x2d744ea834d080e)) (q (w 0x5641bc8af91192 0x6b43e64057868e 0x44e18b86a8810b 0x177a0a5c2c90075) (w 0x198c304855d0b5e 0x137428f87a6837f 0x8b6215858a8417 0x95626f84ef17d5)))))) (q (q (q (q (q (w 0x2faa135c40b147d 0x72141c51f0a4a 0x2e9218bc7970ed2 0x1c440608b2b067a) (w 0xb40cc87270e4a 0xf2e02887428717 0x12ca1e9c529165d 0x9fc33843e581f2)) (q (w 0x14240f0837e87e7 0x249401f82ea86ff 0x10262e683a119aa 0x12d448e80e31881) (w 0xebc120440b8cee 0xd4411c8603036e 0x6dc5a48240875f 0x8e61a882390c06))) (q (q (w 0x1a1c29389dd1351 0x1a4476c84868483 0x8dc0dc44198992 0x6e613b8943055a) (w 0x6633285270031 0x107e2dc83bb1865 0x10a61da85210885 0x155a228c30f039d)) (q (w 0x17f222cc555096e 0x17fc56b449b83ee 0x2a4409e81368967 0x259a07ec66d01fa) (w 0x19dc51d413d8a3a 0x85610a82988973 0x120401985b50729 0x137e01a83f68067)))) (q (q (q (w 0x2342188c4070621 0xc46644ef8006 0x15be00188ce8a5b 0x15ce3a5884d17f9) (w 0xd520f1c4d103c5 0xa421aac7310e9a 0x66c239865904ea 0x182c2bc819f030e)) (q (w 0x220c18181070c36 0x21ec37086eb111e 0x197416782d50076 0xf5c40b85b10aba) (w 0x1b5c6aa88908337 0x157444181070bfe 0x223c44083d70b62 0x66c66083d70dd6))) (q (q (w 0x36820cdc3d70dc2 0x374c759419f8842 0x186c5bd42cf9506 0x16c42ae810707ae) (w 0xb562398408820f 0x317a204c6e30c2d 0xe0c47345798c76 0x15742e08ca68b0b)) (q (w 0x162e004803b1132 0x19dc2c585f316f5 0x16142ae812b11d2 0x1e4415f85b11cda) (w 0x66c16181070336 0x208c05d8418820f 0x1cea095c18f163e 0x15e4149419b860e))))) (q (q (q (q (w 0x23c2648804857f 0x63c20c8b1e8af3 0x35cc31086288833 0x20ac2db8ae70ea6) (w 0x2b6c3fe458b9106 0x165462285c711d2 0x23342db865d1876 0xb5c44c458b8b16)) (q (w 0x16dc32e8d030b16 0x16be6c087d28b17 0x16c6227845b1b41 0x22dc2d8810b180d) (w 0x2edc01d410b9102 0x12dc3f9877f142e 0x21ec2c58b690216 0x3434448867705ae))) (q (q (w 0xe746d0410b9102 0x16d61f083df076e 0x110c0f380550495 0xe746d0860b183e) (w 0x16dc2d885b507b2 0x120c23a89208497 0x92c1e78111102e 0x4462d885b70b6a)) (q (w 0x882125c0d30901 0x2b744f6422188e6 0x444110c2210fa6 0x1a3414b88910cee) (w 0x4462c582d710f6 0xb5c43d868d0441 0x1b5c44886770b16 0x18ba110c65d1876)))) (q (q (q (w 0x28bc0e482978936 0x16d402a81e70937 0x14ac2d8860b183e 0x30ec36b829f0442) (w 0x14dc2db81070cba 0x42c244868d0b16 0x39b444741078222 0xf042994107820e)) (q (w 0xb14083410b8c16 0x15431083de820f 0x41c1528a890eaa 0xe2414840558aba) (w 0x217c01d8277031e 0xb5c16888a708ea 0x4c74988f505b2 0x3341514111820e))) (q (q (w 0x2dc2ba40cd850e 0x15240f3c44511d2 0x1fa45a78ed71222 0x93c6c8824d0826) (w 0xf841ee83bf076e 0x2092110c8a71086 0x24442278b4f03ce 0x295c14fc549114e)) (q (w 0x93c1df83df073a 0x33dc16b82210746 0x14ae2de88430222 0x79c239824b0fd1) (w 0x39b4488844f169e 0xefc1ef839d114e 0xb5c11083a3049e 0x16f4421811119ee))))))))) (q (q (q (q (q (q (q (q (w 0xe520f3c7910a56 0x11fc6c886531562 0xa7a110c65d0b7a 0xf5411084130b2a) (w 0x79c32e8cf71086 0x1e62110c2d70222 0x16f41ec83bf00fa 0x886110811103ce)) (q (w 0x79c11083a30eb5 0x140475c41118222 0x88618189ea83cf 0x65a125cd790181) (w 0xb43804197845e 0xa4c6f88d8f01da 0x27fc1568b2d0522 0xa7e13b82a5000a))) (q (q (w 0x289c06f81ab1841 0xfcc15743d599c6 0xfce15280050556 0x4441a087911131) (w 0x14ae16b8d0d020e 0xec0e9c27703a5 0xb64428852b05a2 0x14ae16b8899020e)) (q (w 0xc0c2a4c2d10075 0x14ae16b88990a56 0x14ae2958e6d0b09 0x14aa2bac30303a5) (w 0x2d34077452b8f22 0x9dc1528005010a 0x34c4f840ef831e 0x307c732849a8b17)))) (q (q (q (w 0x126e305844f076e 0x14ac2d8c92f0fe9 0x34340888e6d114a 0x80a2dac2d7020e) (w 0xd042ba420388e6 0x171e5588ac28b83 0xcd41a085ed0221 0x16dc2da852b020e)) (q (w 0x16de50d8c5e8223 0xdd40ac85750fdd 0xb4401d83030a56 0x41c16c85b50222) (w 0xe7c3508da28223 0x32341eb80550872 0x14ac16c865d0aba 0x23ca02ac5bd0222))) (q (q (w 0x1541cfc1111cda 0xb4416a405585a2 0xe7c2ae805505b2 0xb4636782e480ab) (w 0x368a16ac4f90fb5 0x34c10189f10936 0x16d4152810d0fce 0x41c13b85bd0ac2)) (q (w 0x154021803b031e 0x44416c8e6d10ba 0x41e7338c3280ab 0x2172086c0171ddd) (w 0x1f6a088c8491baa 0x2421cfc8970612 0x246051809f043a 0x43204fc3ab156d))))) (q (q (q (q (w 0xbcc6da410d803a 0x131c0598390843b 0x270a059c47f1946 0x37ec34a43d7867e) (w 0x4b4149449b861a 0xc2413b81ed1296 0x131e276812483db 0x50a295c3411385)) (q (w 0x8844cd4143866e 0xe8c70a455d8176 0x16d628e851a8aeb 0x1a0c27180410901) (w 0x16f674186aa8083 0x14a449584391421 0x1ac2de45df8cca 0x213c33284710bbe))) (q (q (w 0x203c36a86810006 0x23e2035c2d710b6 0x11fc57e8413077a 0x146c1ce847117ae) (w 0x217c09485370a4e 0x28d457e8a808b7b 0x31da2f6c4710cca 0x11c42518a3501ea)) (q (w 0x1ac2de85ed0cca 0x217c2388b4310be 0x35ec2f3876a8b7b 0x2f405f8cdd0df6) (w 0x27ac34d86390cf2 0x9dc1878cdb0d2e 0x17ce25586128bdb 0x216c035885d0fde)))) (q (q (q (w 0x108c53c406b85ae 0x108e18785ed0d2e 0x217c2de806b109d 0x52c5a5894280d7) (w 0x11dc34386c7066a 0x5022dec6650dba 0xd9c0b289a31b4a 0xc84046822b030e)) (q (w 0x203c23782690bf2 0x183c49b8b42811b 0x16f4046851b0dba 0x10d428d408d8f9e) (w 0x19d452041418826 0x146a115c6c30c62 0x8aa190c60f09ee 0x1324332885d0282))) (q (q (w 0x9a436e8c8b0642 0x234272880f08de 0x162c28d408d8f9e 0x1f3c04685290a4e) (w 0x5061268d90811b 0x23642f806b0119 0xec1d6849b134d 0x38c44582c910aa)) (q (w 0xeac0d58349069e 0x27944fc82ab0c72 0x3ac49e849503ce 0x12ac42b884b0a16) (w 0xb5c42d8c8b10ba 0x217c046884f0fde 0x211a035c06b0f9e 0x1ac4bf408d857a)))))) (q (q (q (q (q (w 0x155c29281c680d7 0x147c2a8422b8aaa 0x8ac22981c70a36 0x1b7c0b8824d85da) (w 0x1ae035885110be 0x213c1928a9d0fdd 0x216c15e884700d6 0x2f0c42e432185ae)) (q (w 0x1ac1a982dd0c3a 0x1bc43f782bd108e 0x10d42da8966886b 0x10d619086f1038e) (w 0x10a408c8093028d 0x17fc30185e70bd2 0x215442e8ad71b8a 0x34045b484eb10a6))) (q (q (w 0x1fbc1a988571096 0xaf4423806b08c2 0x13240a685210842 0x1f3c25380df0cfa) (w 0x1bc421a8aa702d6 0x30cc63840938642 0xc841da83c30942 0x39c208cc5a5089e)) (q (w 0x1cc3be81ef1a02 0xb5c42d8c3307be 0x46421b85a5089e 0x24c35881190a5e) (w 0x134c01d411980d6 0x26ac42386ab1362 0x19d474682bd109e 0x247435e885d064a)))) (q (q (q (w 0x1ac16b885b06ce 0x51c1a9808c828f 0x214428784c902d7 0x25f2190c06b0126) (w 0xec08a80df0d6e 0x1eb406982c90102 0x5340a981570f9e 0x143c1b383210a7e)) (q (w 0xb26035809310a2 0x15a40188405136d 0x54c2f285410ad6 0x3a3427c87cf0226) (w 0x51c42e86750c6e 0x212c48e86bd13aa 0x10841b3880f10ae 0x214408c850f089e))) (q (q (w 0x3212089c06b0126 0xd4c42380fb0cda 0x340442983210226 0xb24255884f076a) (w 0xb5c42d809310a2 0x1df2089c7ef00d6 0x46645b81ef01f2 0x24c428850f02d5)) (q (w 0x24bc423414780d6 0x3a0c42e8d691076 0x44c3588471028e 0x44e035809310a2) (w 0x44c42784ab0591 0x24c42882d710b6 0x247462081748127 0x24e04987ee8227))))) (q (q (q (q (w 0x34202bc50f00ad 0x20443be40d18742 0x51e2388c031b0e 0x51c23f80531ab9) (w 0x199428d8c85073a 0x51e62d84711686 0x1f3c42481111229 0x5d66ab803a82d7)) (q (w 0x1574164c0931091 0x217c36c84c48643 0x36e06d803a880b 0x1b1221ac52102b9) (w 0x106a237c6111a52 0x1dfc3f7441b8cbe 0x1fbc1a38bc08937 0x212442e841b10be))) (q (q (w 0x135452e441b85ae 0x134e67a885e898b 0x252a143c2870075 0x132c29f452f8606) (w 0x1576337896c8aa3 0xb5c424877f09a5 0x134e42e87ef0aba 0x4442aec5f51081)) (q (w 0x43c1c745b585e2 0x1b6c22f822b0b7b 0xd9c2da8af910be 0x16d600189048457) (w 0xdec62f820d1b81 0x22da0efc2ff03be 0x35c01d45f781f2 0xa8e151803a81af)))) (q (q (q (w 0xea063c0c70075 0xb3401d429d853a 0xaee15d803a859b 0xea197c28f065d) (w 0xc6401d4285850a 0xb6e14782da8633 0x6a20d1c28f0345 0xcac01d41a9851e)) (q (w 0x184e4af803a8657 0xea30bcab30075 0x285401d461b9576 0x188659c803a8c3b) (w 0xea314c7eb0075 0x254401d4659978a 0x19c661c803a8cbb 0xea33ec9270075))) (q (q (w 0x30a401d468b9972 0x2d605a803a8d27 0xea34dcb270075 0x37401d46a19072) (w 0x806147820081bb 0x292a2fdc28f0bf5 0xa3c17546a9851e 0x105e147841685d7)) (q (w 0x12c210cc2190075 0x2401d44b1851e 0x406080803a8013 0xea021c0430075) (w 0xcc01d40cd819a 0x8f611e803a8067 0x34201dcb370075 0x6fc46840d1851e))))))) (q (q (q (q (q (q (w 0xd241a78738851f 0x3c380871b01e2 0x135425585ec8d93 0x141c211853a8bdb) (w 0x135434b85db0bda 0xc3c15280050956 0xa1418c82a28847 0xc6625d8122850b)) (q (w 0x3a8a0cdc2f70335 0x14ac44e44bb996a 0x17b629185968a57 0x3f600f882f01f9) (w 0x1a72366c4711945 0x2fcc15286cd0206 0x3f607e82bd08e2 0x23fc378814d0a55))) (q (q (w 0x11842f689670a9e 0x3f465088870a3a 0x2a3434d804111fa 0x14744188471062e) (w 0x3e425043179942 0x191424080b3077a 0x328428e8831062e 0x1a7c47e40b388e2)) (q (w 0x17fc3fb8ad7113a 0x164400842906a6 0x221c24080b10f46 0xed447f80df1b26) (w 0x2074253844d1052 0x1a2207ec0fd08e2 0x2ce41780fd0166 0xef42538abf0039)))) (q (q (q (w 0x41423f839101f2 0x2cc2388d910192 0x2ce2388481105e 0x2cea07ec30f14b9) (w 0x19dc6d843178762 0x1bc41368c988a57 0x8407a84a684db 0x17b605984e909ba)) (q (w 0x11f41ed8c9b09bd 0x10a41a984b288fb 0xe8c3d180591002 0x221c418847d0906) (w 0x2cc27588fd11fe 0x129c40e84610bda 0x19b41da85211052 0xfda02cc4710cf6))) (q (q (w 0xed4238847d129e 0x148402c83c3020a 0x16623085ed0166 0x19dc34b830f0c35) (w 0xe4c1c88263169e 0x183400b8da31bd6 0x13b42f68059003a 0x132427584dd09d2)) (q (w 0x2cea02cc4710166 0x1b0a059c2a90c7e 0x98e33286870a4e 0x2ca214c0591101) (w 0x39c15640b38366 0x8940d1447d8362 0x38642bb8483007e 0x236201fc6470c92))))) (q (q (q (q (w 0xb56181830105aa 0x17aa253c3030af1 0xc0c34b8c5f081e 0x137e16b88968967) (w 0x1c8a2f5c2d911ad 0x33d446b45ed8286 0xb1446b460d91b6 0x6cc513860c8cf7)) (q (w 0x154468867b1102 0x15242f5884f11ae 0x137e46b84df11ae 0x19bc2d5828f0d31) (w 0x8fc4ff428f909e 0x32c43ed45eb8476 0x242306c0bb01a6 0x3c233dc3ef08aa))) (q (q (w 0x27cc157804f04fe 0x1c640d985ab0166 0x13e1a087350f36 0x1b22078c2bd112d) (w 0x27ac14888590312 0x1a4364427f84ee 0x23646d787b90e5e 0xe140ff825104e2)) (q (w 0x384467827f05e2 0x36ac52a847d12c6 0x22a446981b30b56 0x1aa2034c2770dba) (w 0xa4434a8d750bca 0xe1446c867505e2 0x2b2c30481771b86 0x1b74413806911a2)))) (q (q (q (w 0x16fa034c84f04ee 0x12c75d8b670bca 0x6fc4678d751b0a 0x234407081ad0c12) (w 0x36ac23e82ab0552 0xcd41be835d051e 0x9dc169884f00d2 0x1b7445488d30296)) (q (w 0x1a626f88810ff6 0x6fc0d68d750095 0x234c19a835d0552 0x220413b884f1152) (w 0x236433a89e8837f 0x11f40df81771b86 0x220442786dd04ee 0x27243fd814b0c12))) (q (q (w 0x225c03481650fb6 0x6240c686c8837f 0x11f41a780e10096 0x52c13b8dab14aa) (w 0x234c0df88d10366 0x5943ed87fb1152 0x2204427889700d2 0x1a4169889680d3)) (q (w 0x34c66a406981e2 0x217c297832481e3 0x1a520dfc84f1092 0xc3c44741ff8c76) (w 0x248449a427f8fa6 0x13f2147c387040a 0x1714068437d8826 0x104c227810c81a3)))))) (q (q (q (q (q (w 0xe1c239828f0b7f 0x131618784c48d13 0x432068c68901a1 0x25e41ee84150862) (w 0x11cc32983a10b96 0xa3c1c382051242 0x16fc33e40d181a2 0xe1c239828f01a2)) (q (w 0x1f6c26288d881a3 0x1314486428f919a 0xe4a218c8e50fca 0xf661f083d900e6) (w 0xe5c1ee808305d5 0xe1c10283931186 0x3440ce83a10c2e 0x24bc44c42eb8b8a))) (q (q (w 0x15f443d87f5114a 0x19cc312857f0026 0x33d416282d9007e 0x1184078861705ae) (w 0x113c209801d09c6 0x8141c3819d07b2 0xe842e280d1192a 0x10c605d8430807f)) (q (w 0x10c22bfc9eb1119 0xbac00e84e3007e 0x104c66a80f10c2e 0xf642278461192a) (w 0xe1c068819d0b8a 0xa3a01fc2050742 0xa3e5ee85450956 0xa3c2c980fd0fb9)))) (q (q (q (w 0x741ee84e3077a 0x2ec078856100e6 0x104c22284c919aa 0x113c2328461192a) (w 0xe1c0ce85c507b2 0x34430b803f040a 0x20c2fd403f8742 0xff41cb83dd09fa)) (q (w 0x104c230803f0726 0x32540ce85c507b2 0xe1c068861701e2 0x14b201fc3a1040a) (w 0x11cc08640d189d6 0x191c5f740f188ea 0x1a8c721861c81fb 0x1a043608e00821b))) (q (q (w 0xa3e2308dd6840b 0x35403680970121 0x203c0e2816f01a6 0x1552036c45507de) (w 0x1e415084370c4e 0x115433d80a31d6e 0x1ac0b5407982de 0x211c3f78091953a)) (q (w 0xc92051c3251626 0x20403c40918122 0x7ec1778d5280f3 0x2e44de8123037e) (w 0x28c23a828b057a 0x211c1fc880f07ee 0x213c00187ef0122 0x6fc5e586968147))))) (q (q (q (q (w 0x25f44de82bd0602 0x1dc08a82b50562 0x132404888470146 0x110404b854f0fde) (w 0xc3e78079087e 0x115402c884f064a 0x2122036c16f00da 0x19dc51b8a9d011a)) (q (w 0x163c29287ef10be 0x164427832500da 0x5e442f406d88aa 0x1e636d8ba680ef) (w 0x252c26b84cf1ca9 0x96c19a807910be 0x4440ad805d06ea 0x108442588571092))) (q (q (w 0xc9400180930f9e 0x1b43d68059109e 0x212433b848480bb 0x174276809300ee) (w 0x17602c884f064a 0x19dc04984851091 0x1b602c884f064a 0x146c1c780d30455)) (q (w 0x5342cb851f0fde 0x1b442f86db049a 0x1740e380931092 0xb2445a87ee80bb) (w 0x17442884ab137a 0x269c223825e80db 0x1e04118873d00ef 0xdd420385511776)))) (q (q (q (w 0x23664081df1466 0x142c255830302b2 0x212c42b87ef0592 0x1b402e8851064a) (w 0x179c03b854080db 0x1cf45b7819909fe 0x2ab43c088470e4a 0x344c1bd89150686)) (q (w 0x1b4427884b10ae 0x174428815f09aa 0x13146ec8cdb017e 0x17442884d50606) (w 0x1a5c31d86790fde 0x214426a8dbf05fa 0x1ac424830300ba 0x149c4f8851a80ef))) (q (q (w 0xcfc423883b0a52 0x34c3f7815906ea 0x213c238805d10a2 0xc0c03b87cf00da) (w 0x1ae42f806b1092 0x212203bc50f0699 0x214403580930936 0x24bc3f7406b80ba)) (q (w 0x1df2048c66510be 0x11c407c80f50cba 0x33b204bc06d109e 0xaec42380970122) (w 0x17442882030a36 0x213c23880d71806 0x313a048c06b00da 0x252442387ef01be)))))))) (q (q (q (q (q (q (w 0x12dc31d885f16de 0x4445eb86971296 0x2d434688490122 0x2144035846b01ae) (w 0x1b4427847100ba 0x10946c0406b8126 0x1a5c33c8545023a 0x2d8c2a0409189aa)) (q (w 0xe641cd8a0d13aa 0x1a4c08c861b10aa 0x1fbc3b883470a1e 0x57c42f803f10a6) (w 0x3a0c3e78421103a 0x214442584c909f2 0x2174036884f00ba 0x25e049884900d6))) (q (q (w 0x17442887710169 0x213c04b80931092 0x149c020405d80da 0x203c0a383bd026e) (w 0x11c4035885d168a 0x1f3a020c06d109e 0x1ac42e805d1a3e 0x10442f806d109e)) (q (w 0x6d442d40418fde 0x164428405d8082 0x10442d805d0836 0x216c375896680bb) (w 0x2b6c202406b8082 0x1fbc03584eb10ba 0x10442d82d71092 0x3a0a02ec05d109e)))) (q (q (q (w 0x1b3c38f82e50c1e 0x2144269880f0cb6 0x1ae020885b00ba 0x1b602082c510b5) (w 0x1b40e18cf30a91 0xb5c424815f00d6 0x10442d805d10a2 0x16543248d1c80d7)) (q (w 0x134c03587cf00db 0x10442d805d10a2 0x1ae32d82d080bb 0x24e499810f159d) (w 0x1f3c2a48d0f10a2 0x192433081c300da 0xb5c424859519ea 0x2472036c04110b6))) (q (q (w 0x17427f885f0386 0x10442d82d71092 0xe3a04bc06d10ba 0x149428f851b0642) (w 0x217402e8847012e 0x216c03684d310a2 0x10442d82c50082 0x1761068a188083)) (q (w 0x1b6289851907d9 0x1cc431b875f0acd 0x250a04bcbd30d76 0x336a026c9ff009a) (w 0x11bc18e40a38c76 0x2e622d85f509f6 0x1d7c3ca86070acd 0x18dc63986ac8223))))) (q (q (q (q (w 0xd9c03441198cea 0x48e1698040823b 0x51e54280551b4d 0x250c394833d0261) (w 0x9dc00380a907f6 0x4c61a48944800f 0x68201ac0351501 0x12d4599416b8682)) (q (w 0x13244f3419986a2 0x6fe16c80408343 0x165a0e1c66f09bd 0x71627584930506) (w 0x39ac44b83411759 0xe6c66384ee838f 0x1914341839917d6 0x3a0435582c70bca))) (q (q (w 0xb740a681c71082 0x1b9427588cf132e 0xfc44081c511b6 0x18ac21c8b00838b) (w 0x71e2e884530dca 0x17942b483991b59 0x71e01f88cf038e 0x2bc40d589f31101)) (q (w 0xedc305853311b6 0x15642ad84ef13b6 0x233c2e881c70c7e 0x235c7358897007e) (w 0x17d43eb41c38386 0x71e2d9825517d6 0x169c12281c30081 0x1c4c27788810f72)))) (q (q (q (w 0x230429289db0cce 0x233c37287fb038e 0xaea0e1c4df007e 0x1fec0a881c51606) (w 0x2ecc3ed81c311b6 0x1a446d41c389be 0x71e41a8d2280d3 0x1f243e9891f0fd1)) (q (w 0x8c608288308457 0x23c2126c59f049d 0x3e4461424f807e 0x2a743fe425581ea) (w 0x1c6038804084b7 0x2212158c4f11a5d 0x37c52a42b5807e 0x12240f7824c858f))) (q (q (w 0xe441c98de8849b 0x1bdc326883e8593 0x16ec20a8c010a52 0x20ac5658b070306) (w 0x60e30486dd04c6 0x193425483810b45 0x20fc49b835d06b6 0x182429483c102f6)) (q (w 0x30020bdc6dd0cc6 0x60c131817b07ea 0x5ee41586dd0c12 0x3ac19a89430295) (w 0x220c0bd88cd0ffa 0x33ec600417b86b6 0x20ac5658a870e2e 0x198c0bd86c50d0e)))))) (q (q (q (q (q (w 0x27e20bdc6dd0c12 0x16e40bd418381d6 0x65e0cb89fe82f7 0x2372131c18f0b6d) (w 0xfc4c742d1807e 0x331c4df8c0085bb 0x20ac32984bd1242 0x2ffc18b42eb8b72)) (q (w 0xd641c242ef8ab6 0x3a6435542fd8dba 0x10bc3cd43179d2e 0x2934190c79d063b) (w 0x13d45f543258c76 0xb40054349896e 0x250c1a6c04d0017 0xee276803a86a3))) (q (q (w 0xe6a1acc0030fb5 0x23a21adc5e704d6 0xc440435d80b2 0xb2604182c88703) (w 0x1a74241827707d1 0xe441ca80030f3e 0x52a1c3c0410f06 0x16b415e87a101de)) (q (w 0xb5c01180411186 0x1e0c2fe871504da 0x7e43bd8e6b0742 0xe7402c879f0722) (w 0x40a077c3910206 0x167c11841f985a6 0x7841b5426d8722 0x179c31e82b706fe)))) (q (q (q (w 0x22cc457856d042e 0x63c00184ab0f16 0xb5c02088c30b5a 0x41408181f9068a) (w 0x1f641c883990ef6 0xe84136878301de 0x7862dc823081df 0x19440858ed70801)) (q (w 0x3bc11882d71186 0x324c328410b8302 0xb5c08588c309ea 0x40c3c580ef03c2) (w 0x42c16483868217 0x52c16b88c30f16 0x1e2c077839712ea 0x9dc05d855e83c3))) (q (q (w 0x347c34e8a810046 0x1e243c5810b01de 0x289c3cc41f983c2 0x16543d0865b0366) (w 0x51c16c82c50082 0x7e43cf8003150a 0x42c1f883fd07ee 0x185c0f087890f16)) (q (w 0x42e085839501de 0xa0a0a3c5d10081 0x6141d241e18a46 0x7e62ed84b0830b) (w 0xca10bc3ef0f81 0x17545b0403382fe 0x8c630185dc82ff 0xafa055c38d0155))))) (q (q (q (w 0x19dc6ff426d8606 0x436352810c8507 0x1b2215bc18d1d61 0x1c1408542bf801a) (w 0x4ae09585788593 0x102169c5cf0081 0xb0c02042d98b76 0x9be13780408587)) (q (w 0x102041c0830081 0xb04020407b80f6 0xb3616680408583 0x72a020c1e90081) (w 0x7440e441cb83a2 0x6960e881a48393 0x9ca0d1c1d10345 0x74416d41e983a2))) (q (q (w 0x44e5b5811283a3 0x1412027c27d009d 0x8940d142738996 0xf720d1c5770af6) (w 0xfc44d42db8106 0x20c0a383dc868b 0xdfe3318c5c86d7 0x1e221c3c03f0f05)) (q (w 0xc0c3d0838d857a 0xdac2d3857912c6 0x1e8c01f87830c2e 0x42c1cb80ef06fe) (w 0x1c8c393072a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16979533911),(2,1491011),(3,2150187977402165231815292388286483),(4,127008962437172),(5,166648580919173126),(6,67),(7,1805979735667294212),(9,17047003262),(11,119860593524869),(12,140202431144086),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(19,468400752277233669),(20,8052374130474456311964522525278231),(21,178125984538633),(25,990882637664010292),(26,118210654445701),(27,2555846072693502838372161886076950),(29,123709152272436),(31,229),(32,8560081975006121230376),(33,16912449588),(35,396364599655473159),(37,262463237633904823839481896966),(38,34088551882759),(39,11602018592501537944263003390941408914696606916638),(40,36573585135079029607907335),(42,2040039),(43,38387305919405649518141471),(44,1843415),(46,270246217769164845),(47,9371513478735655788573),(49,609136323133350497794323972231),(52,117656200593472),(53,9408979025201693687970),(54,123315119551120690450546719),(55,127556637565063),(56,9195020328),(58,9187478466033005797508),(59,69825498406943),(60,140202833731774),(61,9195003944),(63,1761413),(65,1122344),(66,3837170492802037260324),(67,141304223694912),(70,11419163613188379750834852371817402961977720176671),(71,8117035822322813411369),(72,309514329519394953768709914653),(73,16980386002),(74,8486529200182671515712),(75,21103725760616665366321801553984733228),(77,62871743399174749788635270),(78,860240859504279581),(79,77380661366797576711749703),(81,563017579560869933),(82,549710361891531115279700910121),(85,32040039488516880866050069),(86,4686036001857030864941),(89,3837386676580274069545),(90,14765711412),(91,139646433239129),(92,633902378470293669815803723933),(99,10000425012),(102,103365100068916),(103,87971467542661),(104,1139532216121892960),(107,1220660),(108,571992889555673105),(109,10537312308),(110,896305396288897076),(113,4612235510914550005837),(116,14647106643980540108804),(119,108311694327940),(120,14161658060),(126,1148548762098712766),(127,7932987261437885997188),(128,15101288500),(129,1573027),(130,1335399),(131,1044958823239434373),(133,80273342496892),(134,626467785730337810705343070260),(136,970583075800442688314964295726),(137,21104029967045927035778136684175392798),(139,36874525164759746403885085),(140,76472675504762084393787460),(141,5719953972808401096545890828779538),(142,140202095419478),(143,8080498149338322731155),(144,15369732311),(145,1581096),(146,14765236371),(149,4612172464368526991401),(151,418865005472260125),(152,391845606865674271),(153,135254360244371),(154,118208238616711),(155,981902929958592674),(156,1139537164662710374),(158,1153045214430716119),(160,13825712261),(161,14352044306644888641580),(162,3579082729849251946527),(163,1908776),(164,140203236311079),(165,1581108),(174,1121520017173348559),(180,69827377619015),(181,38388006918186353922859061),(182,936854835097075848),(186,123709487816756),(187,140204712976574),(188,140202833838287),(189,1148544913606451296),(190,544996034964398118),(191,4021840609816753848364),(193,3468384250457051414559),(194,139103590424764),(197,463926289976598566),(203,144296673280162957671179105701973771821096),(204,122106193817080500637327413),(205,15089999660526313381934),(206,1720453),(207,981896881167261750),(208,995364245313331229),(209,70126147164355527891656745),(210,1026915284114505769),(211,15101100189),(212,1026915284114505781),(218,16980582615),(220,17614360195764928077464281604348329988),(221,127008023134391),(222,17046528094),(223,2039848),(224,702640713217089569),(225,1139534415144861761),(226,9335065928873150455894),(227,9076807008788191150176),(228,819750800901324841),(229,1035927981531652137),(230,69827377635407),(231,69827377856572),(232,1116998272918396969),(233,2398355985748178935849),(238,554003234286264358),(239,562985691106353184),(240,1148541615004549206),(241,2576175538225075449395465035399212),(242,454896551270432809),(243,436899197540294678),(244,7084346957107567919145),(245,572025878663061551),(246,4686035980413466746909),(247,15503909011),(248,2150158271677774314969489882955825),(249,544992186538844167),(250,307041168638452088749129302044),(252,105561505751093),(254,436884902143926289),(255,68726724984883),(256,864795044049289269),(257,14698127508),(258,77078356057357582922604706),(259,563017030409134125),(260,102266259734690),(261,140202833830081),(264,563017027993190445),(265,307041168638461097597651427356),(266,490925348289355796),(267,127008962724045),(268,13154541620),(269,9445872507300859060397),(270,17614339910880350967769306588158156806),(271,1153052362061512877),(272,562985691240636436),(275,562985690300915729),(276,8744747577974843482260),(277,9371765730346929995804),(278,4058752127208774164559),(280,4685941425715099918383),(281,79327204186965461012833467434564999974414723166814212),(284,572013781216280623),(286,15101173812),(288,631415919036265032420110344324),(290,292764215100563473),(292,69825297080375),(293,5963711797206095015914077228802052),(294,1040449720550473860),(295,16643981412),(298,1117010915222388856),(299,68009198580256246999523472),(301,8264713370900475076663),(304,32038895664264827462058000),(305,37782916828106973918961705),(307,102266460979345),(309,68727664648261),(310,563009331411722260),(311,11879456808),(313,4612122917624927748127),(317,232759326963664195722418372612),(319,9297978754047796494389),(320,55830030234717289286803185428972798017),(321,572025876515356719),(322,842263300809064500),(323,12013690932),(324,9408979012556504391863),(326,12953346088),(327,123709957603485),(331,623993719446414914264226988207),(333,887265758219247657),(334,12684795956),(335,262473816915472123455556984870),(336,127557309071505),(337,846774597487591476),(344,1153045213423870109),(345,314474552821518694062750154812),(346,12214632502),(347,2150150837085366486082543937691666),(348,31435797894589808457883654),(349,1499188),(351,2150148362716445149295238034014212),(352,1499176),(353,16711606312),(355,83016819318822),(356,8227905456096194584631),(357,38387232159450402621153321),(358,426024),(359,122106193731489567057715232),(360,15033204832),(361,16712015912),(362,8154424698183241670709),(364,15638257704),(365,127556637982760),(366,1035951067718557792),(367,292758717542432797),(368,441397847418920998),(369,9482761497892474323009),(370,77380661434359819607441570),(371,9408979002109734609058),(373,609136323059635603835756626016),(374,140752589529248),(375,807168341485862109621994725382),(382,77076142290418560287391904),(392,168797668231356120405593579677318780289052),(393,1382790499313735283148478972880297312118784006),(394,9298194966416557285481),(395,9445872512798282973304),(396,121508518396059),(397,67703646360091815297081385),(398,4095636603756207259692),(399,85768417058849),(400,2576168107864461350941290377101356),(401,9408884439711967797410),(402,2576118579079108587659262788223020),(403,1044962121035686024),(404,864776896872185889),(405,139100905775156),(406,9408978992213727133853),(407,7084401006900166230069),(408,292768063391260689),(409,123708817023136),(418,12885721152),(420,9335056925524334592086),(422,18740379584585983353610261),(424,2287643992259031171093),(426,262462633466165444101101944862),(428,1139528363938881564),(429,4612235524109293625421),(430,139652406165600),(431,140200551833772),(432,1026879545892315177),(433,105565935550637),(434,38387195238940657437827113),(436,127558852665489),(437,13289160744),(438,311994440469399473598249353220),(443,4685909894469522219088),(446,9298167940976811319452),(447,140203236540614),(448,1139528365683712054),(449,138555177050236),(451,80273342496868),(452,9371891814639795150901),(453,17614299400531714392582772314750550037),(454,824239005151297600),(455,15101173908),(456,9408569141004847841401),(457,896305396087570564),(458,950348591616016516),(459,124804368744580),(461,544994935452770372),(463,7896071240446439505981),(467,125908712800453),(468,562985690569449504),(471,4685941425712012869679),(472,1468220762757849094),(473,7181353014),(481,122060220784775),(482,123155302629472),(484,1035945575865442438),(485,164712784385947514907569459099774102970372),(488,292768064196567069),(489,9408956492909435781240),(490,4706091023448653364388929567383605),(491,4611978782643293782047),(492,8560226106686737367172),(498,127008023134343),(499,12913288357932668919838),(501,990898031766511766),(502,15053020595190753755202),(505,32038821863774984626946052),(506,1148544912331382946),(511,468430992672546863),(512,119860593524899),(515,436900846807654432),(516,1139547610023682263),(517,172884213733446485517684422509100114829365),(520,1744450652739608897727085804568580),(523,74960485185574416478797877),(524,366468034545300668343791296553),(527,127008023117957),(529,309521583406448604964677025821),(531,9298023772453628993589),(532,123707272642614),(534,144296839149656702550584573363150118862852),(538,1121520017039089871),(541,932352885542494341),(552,572025879400980509),(555,14765555869),(556,1153045214363517088),(561,140752589652113),(572,1148557008704118946),(573,9076816019291618295955),(574,247725470047789063),(584,4464548965035184226333),(585,17114833101),(591,140204712845519),(592,122060220711062),(595,4612154448318334148649),(599,68725852823612),(601,110016861820443816769265708),(602,572025875844210733),(604,103912372674652),(605,9150575938799622209656),(607,9076816020391130185906),(609,31435318328795581733175303),(611,15100780691),(614,1121518367771648162),(620,262472305979671133941301526556),(621,544994385696464934),(623,14362280022),(624,9445746396066401747101),(631,1139537163924217958),(633,4464575975085928947734),(641,4685909893919765954589),(646,572024229798355023),(651,123157584019520),(661,2576175535806227546357594954498079),(662,1139533865389334624),(663,572025878327337013),(670,9408979023552426246306),(675,779210707002597512),(676,2039860),(677,140204712960220),(686,139103322087612),(687,292763116192899092),(689,4501496501875354517541),(695,1139536064412590180),(696,8560329699926749085863),(697,97927455969281793736343561),(698,8560325195772399239301),(700,4612154448317998604329),(702,1157563659410702401),(703,9150404781666843664404),(706,138555176222816),(707,17181909203),(708,2150098843603716459575852614696964),(709,1679517),(712,1108016365720846502),(715,140202833854684),(716,1117016417478754424),(717,139103053660256),(718,1035953266741813289),(720,9150242661430939549736),(727,450657327018966309875290218550),(728,7084121750183130693687),(730,68177841971287),(734,15101173921),(736,4686035980413466746921),(739,9076843046387410665607),(740,436884901674221599),(745,633902075611568394063201288385),(748,3837386686477556654159),(751,9445881522746920943823),(752,3726535066004918345748),(753,1139528366354800704),(757,61026586763311),(758,2150183025642303247206571399487492),(760,140203236532443),(761,4612231007314452406301),(763,15503908999),(766,1135037413527748780),(770,292763115588919313),(771,1648386740299874350),(774,7895877568617414844469),(777,14765670452),(779,14094467124),(780,1144045712428351662),(781,14430011444),(783,1044962121102794887),(784,139102315061300),(788,990880987457028148),(793,4685909879624235933725),(794,571992890025435153),(812,990910128676118580),(814,14093951028),(824,1049456924033302580),(837,118207835955252),(839,139653010940109),(841,14429495348),(845,8117513257766230212660),(847,139103322169537),(848,140754468184116),(851,138003139313814),(855,76775866352537745550262422),(859,571987392802840598),(869,887268507200053349),(883,140752589668545),(884,123709756686484),(887,14765711517),(890,1751936540138848260),(892,562985691240636452),(893,1787965337157812228),(894,631425590922509368908993396908),(895,1751958533056086060),(896,1823994134176776196),(897,3318039),(899,140204712624301),(900,144295842289544234200470197633010444263441),(902,3252501),(904,3318037),(905,140752589668497),(906,15101075613),(912,3318043),(914,3252517),(917,3252519),(918,9194160144),(919,562979093835259945),(920,1769972931565568044),(922,1783483730447679532),(923,1130521714037350462),(924,1819512527466643500),(925,1842030525603495980),(928,515044718053547153251739172996),(931,4464548962834684764191),(932,1010196854899879905402200621122),(936,311992928795602618697247981598),(937,1040449724644516002),(939,3252549),(940,968374535534575763),(945,3318087),(946,436884902009823263),(947,14942340130748496445506),(949,14610298737421724516418),(950,3318097),(951,3318105),(952,4685909879623765975069),(953,32039854998555396720312336),(954,15101313217),(955,3318111),(959,4686035998006323879967),(961,1026900988382969956),(962,9408974512256620175567),(963,144295676237479092629783422816950273032236),(964,864771401797632064),(969,4575283464424686755886),(972,1143994578694602878),(973,4095636594410358423596),(974,572024230267854903),(975,963850593599782998),(976,819735405523927094),(977,1035908187637710950),(978,17114833145),(980,269902968640626434001976442908),(981,76775201828336746610729001),(986,122105418783585388640698400),(987,4422080338314117699579800034803847),(997,1148557008301211796),(1004,1008886589873487968),(1009,70126220825214540153864254),(1019,572017630178107414),(1020,3837386693622905561120),(1026,4612140932571314167849),(1030,436884902009708561),(1034,292766963879632913),(1036,495452590638030889),(1037,9371909813097198190624),(1038,17114521807),(1046,454893802491289620),(1049,563000534513254429),(1050,1008924524165496928),(1051,262474118076966323544475885574),(1054,127008492937414),(1068,468396903785209861),(1075,15503990919),(1087,864791743903596608),(1093,140203236311206),(1097,571992890360979485),(1104,292763115857453076),(1109,391848905400557599),(1114,3579064714899979952159),(1116,3837386691972967055367),(1117,4612122915974922108945),(1119,1134992872366907445),(1121,1116972980930379896),(1123,1139548160719028412),(1124,572017632325672991),(1125,2150098844208105591414070947512326),(1130,125351036977206),(1143,21103644531929143198848045331077283846),(1155,3837197511650619736100),(1157,140752589652125),(1161,292766964819165215),(1162,292766964819157021),(1163,8265105215405815439414),(1165,626473226892776309469433274421),(1166,69827377741886),(1167,572025878461472799),(1168,116009349562505),(1175,572025878662799391),(1177,16980385952),(1179,1153061708313116883),(1181,572008833413799958),(1183,16846127252),(1184,1153060608667254932),(1185,34088551882774),(1186,391847256133115935),(1189,69827377725500),(1193,8053588008),(1194,1148557009912430812),(1195,1153060609405583580),(1198,1148557007965921468),(1200,106113677393950),(1201,463926290647785513),(1204,140204712886460),(1208,140204713124072),(1209,7932847631706153353351),(1214,4295409704),(1216,127008023134358),(1218,15101214925),(1221,572024229194113079),(1223,8486529217774857560160),(1224,88521222651934),(1227,140752589652128),(1228,30240126828564),(1230,100065557790772),(1231,136349442048052),(1234,139647976980532),(1235,262470492037476332793191841836),(1236,968383332164452484),(1240,14765711508),(1244,117653515960360),(1245,139102315061396),(1247,127557107761288),(1249,562985691710398496),(1250,13758603411),(1253,88521222914112),(1254,88517128732700),(1255,8412287321841152483393),(1256,990880989202006164),(1258,69825498669118),(1259,454892702778236933),(1260,123153356161064),(1264,83021986971678),(1266,4464548966684451979286),(1268,563017030140600349),(1269,32989040254996),(1272,13758603412),(1273,571992890495352870),(1274,87970997764241),(1276,3468384250457051414550),(1278,15570935944),(1279,34088551882790),(1280,8523395679379461947524),(1283,572008834085085206),(1285,1004372540053184550),(1286,571992890025443359),(1287,572010483352469535),(1289,463901001746030614),(1292,32989040255012),(1295,9224480046622017282231),(1296,4685936917165052977193),(1298,3837377660034230853670),(1299,571992890495377446),(1302,77380550686333686760734924),(1305,562985691106377760),(1306,1108007568553951367),(1310,144296838723723621971026709771024144056324),(1314,4612172464368527114300),(1315,68723436593188),(1316,141303955308668),(1319,391848905400434719),(1320,9445881522749001547966),(1321,38387896237737305700835372),(1322,30240126844950),(1324,292764215905927199),(1326,563000534983155732),(1328,572025878662783005),(1329,1157563659410440256),(1336,135254830145686),(1339,7084252354570109820981),(1344,14430011540),(1345,571992889958408224),(1346,1117012568181407864),(1353,9150553435095270719608),(1355,314470321470415540720478142508),(1358,572025877991710751),(1361,1153060609605869629),(1362,1153061707440578720),(1363,1153045214095073440),(1364,9076870067985174544455),(1379,117659959222405),(1381,1148544911525945506),(1382,127008694124680),(1383,139103322128532),(1387,69827377872958),(1389,572025877991792671),(1390,9297978754048064987190),(1395,140754200363223),(1396,887309742778802308),(1397,1116993323036344440),(1398,391848905400533023),(1401,1148541615004549255),(1402,1153061709319733421),(1403,572004985123282975),(1404,571992890830749727),(1405,292763116058705949),(1409,4685765757837211066397),(1410,17282012711237326575327518455906025508),(1412,1144014365272825887),(1418,562985691240456221),(1420,292764215905869853),(1421,34088820334630),(1425,9445881522749001416894),(1429,47832917008403),(1430,47832447107091),(1437,3837386691973973729321),(1438,3837386693623241170985),(1439,572017632325591071),(1441,140202162667727),(1444,69822679752751),(1446,391843407506776071),(1449,16912310332),(1452,68725651243067),(1453,69827176046639),(1455,1148557009039663292),(1460,15503966423),(1461,8523702366),(1463,14899929271),(1468,139652338819167),(1470,68725651284027),(1472,127008492937366),(1475,486445391383175204),(1476,31435871780665638412476448),(1480,572005537026596895),(1482,1157525168114368566),(1483,468429892825489444),(1487,69825297129531),(1492,140203236540631),(1493,468430992873545735),(1497,16980385949),(1498,572025876515348512),(1500,108312969494662),(1501,562985691508899871),(1503,1148555359436914878),(1504,572025878662856735),(1508,118203875909655),(1510,869294795519344656),(1511,4464548966684452077590),(1515,9298167939327006572692),(1518,85771571437601),(1520,262463237855265752723526688774),(1521,1148553160413692070),(1522,14905446628855839596585),(1525,981902380337037398),(1526,562985691509088288),(1528,74961592138865116760277112),(1529,118211594346631),(1530,1148554258850832504),(1531,572025878461554743),(1534,468430992873914404),(1535,463926292258414633),(1536,1008926177124515936),(1537,14094540948),(1538,1044962121573073032),(1540,136354073288824),(1542,38085258972469627871150124),(1543,563017029805154349),(1544,37782953690066077199343648),(1546,140204444549335),(1548,1157565308946088000),(1551,15503843494),(1553,4611978782641884487709),(1555,84023517582450822507380754),(1558,3837377666631099293704),(1559,1144037465621504209),(1560,15436906723),(1561,127557309087877),(1565,17181909238),(1566,140203236565158),(1567,69827377872990),(1574,463926291520200745),(1577,463906499438460975),(1581,140202431144134),(1583,563017030878896181),(1586,1035950524204638342),(1589,1139548160517742812),(1591,1153060609606852828),(1600,3579064714900986667039),(1601,454896551404675113),(1602,135254360244374),(1609,14765711556),(1615,140752589668512),(1616,127008694296791),(1617,14765670533),(1620,9297839136966555172918),(1621,139104932921559),(1623,571992890830938160),(1624,562980193548083220),(1625,16979828869),(1626,14765236357),(1629,1153060609606910013),(1631,571992890495352854),(1633,4464575992130506661895),(1634,563017029805056045),(1635,135255434215631),(1636,1148545463832297679),(1640,1044962122244219013),(1645,563000534513369133),(1648,1139548160517439645),(1649,571992890495377430),(1653,292764215905853460),(1654,1108003719927685270),(1655,8264961052936457691189),(1657,292768064196575261),(1658,2089209),(1660,1153061707910340784),(1666,2576128491667288936085707345477676),(1672,16980304077),(1673,436884902144081949),(1674,4685936901221664596009),(1675,1044962121103302792),(1676,4686035998007800373303),(1678,16980263069),(1679,16980304029),(1680,1153060607593439420),(1682,16510541959),(1686,1139537163991171100),(1691,121504558719036),(1693,562985691710218269),(1702,8486529194685113376822),(1703,16712122593),(1706,572025879535558743),(1715,572010483352567839),(1716,1144037465621504206),(1717,628947897160025248592247275670),(1719,571987392802971689),(1726,722987208486467894123423760388),(1727,122105418783585388170838045),(1730,454892702778335252),(1733,119687567288493311217205314),(1735,14905446628856175190060),(1736,1802373),(1738,869275001425002550),(1743,572025878663061566),(1749,463904850171043881),(1751,4464575966839121977352),(1754,262474118076930293647676858374),(1757,3800484172986658979881),(1759,563009333223759925),(1762,69827377856604),(1763,14905541226988472623148),(1765,633902378433319108630298624204),(1766,16616688747296235092697038377055305734),(1767,423386749323370515),(1769,14905446628856040955950),(1772,563000534983155748),(1773,88512699531280),(1775,1008892638194090080),(1776,572008833883758630),(1778,123705863176220),(1784,454899300049502253),(1786,486445391383273513),(1795,77078171598925696362324088),(1800,9408956494009484279928),(1812,9445881522749001294014),(1815,136902083084340),(1818,1071984270166843558),(1821,1076487319165960318),(1823,9408979015856448528546),(1828,139654687866944),(1829,1139540462795194525),(1830,574473998380409084658464571447),(1831,1044962120431427623),(1832,3579091737048439324689),(1833,2150098845719558045365482201071620),(1842,127557309087879),(1845,16980385985),(1851,3468384250458058186783),(1852,9371981942711529709673),(1858,16979828883),(1866,67405252188283597323616392),(1867,1139547059999326328),(1872,32989308690452),(1875,9150125540348340396085),(1876,1116962534629826615),(1877,15235514516),(1888,122406174444905658178387972),(1889,292768063861022749),(1890,450657327793896215046481420308),(1892,8264843959344669630517),(1896,8264961069979492089943),(1901,17614339905927684190041041413173665798),(1904,123158255108150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2724521 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6de2f581b70b19 0x115a082c1050721 0xc0c1c643a181de 0x8c1d084c90d2e) (w 0x4143cc867714c2 0xa3408141058216 0xa341c9836a851b 0x331c6b4428d81de)) (q (w 0x121c5b48ba90cd2 0x36144b180bb0f46 0x3bc01f80590f06 0x365413b828d072e) (w 0x16b41c3436b8f3e 0xfc2bc8782870f 0xdac1c6c7890606 0xdae14683870216))) (q (q (w 0x42a1c9c5790215 0xe361468387071a 0x8c4cb84c91065 0x42c0d381710de2) (w 0x1e0c0c7838d01de 0x1e821c6c28d007e 0xfc3c18963020a 0x416146838d0fb2)) (q (w 0x6060c08c1f0801 0xf643cc844506ed 0x13942dc81810722 0x3bc22b89f10992) (w 0x4143d180d30956 0x1f641c9830f0046 0xdac1c3810b071a 0x8e146803f0f06)))) (q (q (q (w 0x35c08183950905 0x8e07780230296 0x40e16485230f31 0x68c1818c830f05) (w 0x42c16285490f42 0xb5c3c4839701de 0x173414680231186 0x42a011c0231186)) (q (w 0x1bb43c483031296 0x42c60a8ae70f32 0x17340778c930992 0xae432084c281df) (w 0x16a42bc41058522 0x6062308c048217 0x68e02a82d71139 0xf7a146c0110ae9))) (q (q (w 0x12ea164c083028e 0x11c427c89bb17e6 0xdde064802286d7 0x37c07d86b71105) (w 0x1ac420f844f0d5e 0x28021c3c3bb0cd2 0xe1c41a898105d6 0x20ac33483bb03de)) (q (w 0xe1e41a8c8485d7 0x224c1c6c1231131 0x239c5108d1f0fba 0x13fc17588df123e) (w 0xe1c336888306a6 0xe4662d8c00870f 0x86634982190fb1 0x30c414584bf026d))))) (q (q (q (q (w 0x1d4c25187d9190a 0x20ac1d1839d01fe 0x3fe2388bf30cda 0xa2e4f882031801) (w 0x1394120439381b6 0x90640e814118b6 0x20ac120881d1801 0xe5e0bd8898872b)) (q (w 0xbc418189cb027d 0xa2e069828a827f 0x23341c682c119dd 0xe962d684a68743) (w 0x258c7704397872e 0xe5c46f83a51132 0x239c01f88dd0742 0x34c4f883950a5a))) (q (q (w 0xb841ff8c0c872f 0x62c247848b055e 0x156c0d98b3b1032 0xe8652787fc85c3) (w 0xedc44583d98356 0x23842d682e111be 0x233401f88dd0d62 0x34c4f883950842)) (q (w 0xe5c0a588990516 0xe5615d88828517 0xa2e1cb82cd0516 0x3ec46f84f31105) (w 0x641d583bb01be 0x33d4472401998b6 0x2262145c28b072f 0xb5c4b8867305c6)))) (q (q (q (w 0x25742ef859a85c7 0xc0447388991832 0xf7623882f1061e 0x3b82171c65b05c5) (w 0xfa61d288991906 0xa2c3ee83dd05a2 0x71c1e243f191ce 0x20742cd84811946)) (q (w 0x71e332847107e2 0xfc18783e911b9 0x1f740e3852d11ce 0x316a0e3c3970516) (w 0xe5e2388bd70ce2 0xaec4418bff05c1 0xfc46e85b911be 0x71c35888e1119a))) (q (q (w 0x20742cd42e18b4a 0x2d44158397078b 0xa2c0e380d705c2 0x11c400c8bd685c3) (w 0x239406b80b5078a 0x2cec44140198a92 0x16b446f82bb0ab6 0x2efa1cbc54911ca)) (q (w 0x1a1c25b8373066a 0x3004078869b04a2 0x1824193861f0c5e 0xeac52285e5072e) (w 0xf841ef8399073a 0x89c3dd808108ca 0xfc18488dd0b5a 0xb8400c852d11ce)))))) (q (q (q (q (q (w 0x52c44c854911ca 0xa2c3ee882b038e 0x71e16982e28033 0xc2448a82c11105) (w 0x89e3ee852d11ce 0xb041ee89151105 0x89e3ee8227059a 0x6411381c711c9)) (q (w 0x48a0e3c28b0ffa 0x660e388990032 0xe7423f837d07b5 0x11c462d8c011a22) (w 0x30c423d41c7903a 0x166c1438bd70776 0x1a6c4d480dd007e 0x20ac32e81c7077a))) (q (q (w 0x37640e84710cca 0x20741ce83cf0721 0xef40298c84838f 0x3740e3821900a7) (w 0x3fc10c40dd8cca 0x23a417587fc81ff 0x71e44c814b0032 0x1ff410cc3531b55)) (q (w 0x52c6d58122844f 0x237c44c85171106 0xd4c3fe41c7838e 0x23a428b8883038e) (w 0x96c47441c78032 0x233429688e70032 0x226416b88e5038e 0xb020e3c8991dc2)))) (q (q (q (w 0x71c00188e7074a 0x16b4160425b91ba 0xcc43dd428b91ba 0x1f744e68163068e) (w 0x178406987dc85c3 0x23a2171c1c70176 0xb860e3801905c2 0x534167876f0959)) (q (w 0x238416082e3022a 0x237412d88cd01f6 0x96e00c88e9038e 0x166c68e8ec9011d) (w 0xb3e0e383a511ce 0x14b43fe8adb11cd 0xfc12d82ba85c7 0x53467989cc84b7))) (q (q (w 0xcc62af87dc864f 0x263c3fe82eb0599 0x237400c88e90b5a 0x393c15742eb807e) (w 0x30021bec3410fee 0x260425084770866 0x26fc1ef837d01be 0xeec0e3801911d2)) (q (w 0xdf612d88830b72 0xcc605d8ddf0661 0xc9c1ba80e11ca5 0x37c1988115029a) (w 0x9dc671804d075e 0x220c1a088e1115a 0x6447481c704b6 0x6cc50580a48723))))) (q (q (q (q (w 0x237c1c882cd072f 0xd04008802506fa 0x71c12d888305d6 0x1ab21bec01911d2) (w 0x6940fd82250632 0xc2417888e70546 0x53417083750252 0x1a2c0638287022a)) (q (w 0xd041be88350e6e 0x71c01f825b1106 0x1aba063c01911d2 0x27cc32981ab00c6) (w 0xc9433483e5078e 0xbd43b182ef11be 0xdd46bf8a8305be 0xd04470814d05c2))) (q (q (w 0x96c44182eb0912 0x23a40e3803f11ba 0x1141be88350032 0x18c06b811480c7) (w 0xdf441a80c70fb2 0x96c337836703a2 0xe1c2504063838e 0x23a41be88350ffa)) (q (w 0x1f72063c3bd0032 0x224c112c8e71a3e 0x4540a683271386 0xd0413b80c70662) (w 0x23a40e3825b1106 0xb341be88350032 0x9ac2b4406380c6 0x9f411d8d050bce)))) (q (q (q (w 0x32fc15782110c7e 0xd0448e8ad7091a 0x159462f40c78cee 0x16b416683031432) (w 0x14b44738677018e 0xfc46e8063119a 0x2384456825b1106 0x18e0e3801911d2)) (q (w 0xb14472425b93b2 0x1524472426b80c6 0x220c1a08dab00c6 0x237c0e3825b04d6) (w 0x23a403188e500aa 0xfc07f40638032 0x6a207fc47117e6 0x18402080a10446))) (q (q (w 0x1194037826f00b6 0xe401a40118022 0x1d40588d6a806b 0x197c2388a811926) (w 0x197c1e78c848073 0x14c3ec8039106a 0x64415865f006a 0x36bc46f403580c6)) (q (w 0x1eec3ec825d03de 0x71c041808100fa 0xd4472806300ca 0xa2c67682ce8073) (w 0xfc07d808311ba 0x3fc336847100c6 0xd447280391106 0xd40398062806b))))))) (q (q (q (q (q (q (w 0x9746dd8548806b 0x71c03180810f76 0xc472805511be 0xe61688035119a) (w 0x239401c82c51105 0xe601a88cd0006 0xb1447283a50575 0xe447382d1038e)) (q (w 0x16e2d680c680a7 0x1860d985a903b1 0x18412e80810f75 0x16c472805511be) (w 0xe447380531106 0x23a447088ad05a2 0x18c03281c70032 0x18c0418035119a))) (q (q (w 0xd64b182d08033 0x9dc16b89f31131 0xb1444181b30a92 0xe602a88df037e) (w 0xe601c8cf511d1 0x122401c82e311c9 0xd444140538a2e 0x16e0c78104806b)) (q (w 0x14e00c80531da1 0x1ff452781ad0599 0x3732030c2bb1106 0xdcc5958c53032e) (w 0xcf413b81d3009a 0x1be2d68a2480c7 0x94c1b9823705a2 0xc0c03188830582)))) (q (q (q (w 0x2384456889900c2 0x2394244852d11ce 0x5ec47440618072 0x1d6030806380a6) (w 0xe4472817d11b9 0x8fc11b803f11be 0x18402988e902f6 0x6bc4ff8ee08143)) (q (w 0x1840a5807511be 0x67401140758142 0x1d409180608143 0xc4017899880c3) (w 0x27ac17d82b68063 0xbec75040759332 0x125c21584948163 0x52c15e8034818f))) (q (q (w 0xd6091806311be 0x1be40c380830081 0x239c1608883059a 0xe447284890a5a) (w 0x18e0a380351132 0x18c01a83d91131 0x1e1a031c2c11106 0x11b425783e7018e)) (q (w 0x14c00c88ad1b9e 0x239429688e700c2 0x363c3bb84890072 0x30401a889911c2) (w 0xa7c6c782a70e22 0xb418188e1032a 0x122429688e70df2 0xd444c803911ca))))) (q (q (q (q (w 0x9dc149837305a2 0x28cc441815502b6 0x1eec16682c10606 0x2264031825104de) (w 0x239429688e7006a 0x2262031c4890072 0x239c01a80c7874a 0x122401c88e50a5a)) (q (w 0x220a07fc06305a2 0x30f400481ab0742 0x16b42d588dd11be 0x2264031805311d2) (w 0x2601c88e5006a 0x3e061800f0e1d 0x2ffc596885906d9 0x330c1ca81b31032))) (q (q (w 0x18c0308053115a 0x3fc004803911ca 0x363a082c03f11ba 0x3b402382af185a) (w 0x30c38587110dea 0x3f45544047965a 0x2cac27f8497066a 0x3c6e7846d01ca)) (q (w 0x198c02381ab0362 0x15b42ac8590801f 0x64442c802f0356 0xbc0078394805f) (w 0x41446f86630c12 0x3fc004803f11ba 0x14c47488e1115a 0x6401a889900c6)))) (q (q (q (w 0x15b41cc8616801f 0x81c19b85890322 0x18f423682ad0556 0x22b4320863908d2) (w 0x239c01a889911c2 0xe447284890a5a 0x23a4326837e805f 0x524157404780a6)) (q (w 0x13fc0238bbf066a 0xbc24b84950756 0x64031805311d2 0x2c6a004c3950012) (w 0xbe12c8be51b1e 0x237c00480eb0ff9 0x2264031831b072a 0x261688395006a))) (q (q (w 0x2c40c7840f02fd 0xa64450826d14ba 0x18c00780090606 0x239c01a889900c2) (w 0x122401c88e50a5a 0x17a40ca856a8013 0x75c0338260801f 0x12c05e8589144a)) (q (w 0x3614042830b05f2 0x9dc4eb8c83031e 0xe65098122806b 0xafc0c688591331) (w 0x6cc6d5872f008f 0x48c07080e704ee 0x5ec46f88e10ffa 0x5ec46f80390912)))))) (q (q (q (q (q (w 0xe64738ee10296 0x199429384e705c9 0x18e285818280c3 0x2cea033c03f11e5) (w 0x156c33284a50756 0x30e23881b3058e 0x23d2072c03f0629 0x7a431840fd807e)) (q (w 0x7a207fc6190436 0x740114105848e 0x82c00bc0170042 0x154a00ec17105da) (w 0x18c2010c4dd0a3e 0x20220a4c45f0bf2 0x244447e888f0432 0x1384158801682ab))) (q (q (w 0x720adc171154e 0x147c00b417b8a4a 0xbb464f852502fb 0x155c20e8016831b) (w 0x14d20cbcaa708b2 0x155422c8a2d087a 0x1ec01141a98666 0x24466407180e2)) (q (w 0x6c60fc890480f7 0x5a0e3c5f5002d 0x1b4424f80610172 0x6e2030c6650d02) (w 0x5fc13640b981be 0x3b046c741d98162 0xc04689855f13ae 0x77c29c8cda83d3)))) (q (q (q (w 0x7e62f38dbe83bf 0x9dc1c581df0795 0x77e11086f9005a 0x872105c15f0921) (w 0x8bc1ba804d041e 0x29640ac833f0b92 0x87622f80168437 0x3041a881430e15)) (q (w 0x1e0ca8007005a 0x12a060c15115f5 0x11a0a1c277010a 0x36ac50981b301c2) (w 0xa2023c27708fa 0x52c43d4029854e 0x88e13b872e82a3 0x226a117c2fb16b1))) (q (q (w 0xbc3da423f8296 0x1d9c2838e50805f 0x363c39a802903ce 0x7f445d82f7067a) (w 0x5841d4825d101a 0x8841a886f88053 0x96e2718016848f 0x8a048c3090121)) (q (w 0x5600f80150036 0x4da00dc15f0121 0x50412089a9138a 0x245200fc015103a) (w 0x229440487e7117e 0x3d40504091911e 0x11c43328a71146a 0x1f7c1d287d48143))))) (q (q (q (q (w 0x237401c80c681eb 0x31e06a80228073 0x11c406ac0d71805 0x229468f87d4826f) (w 0x8920a9c15902a6 0x27f2112c3030602 0x5c135c1470106 0x284294852704db)) (q (w 0xce43c9856a84df 0x156c1ba837b0686 0x63c04881bb11fa 0x202447988bf0b5a) (w 0x162c688803f114a 0x149c00b840308e2 0x29da048c0a10a52 0x5fc6df427d8606))) (q (q (w 0xdec1a1833904b2 0x13541d287ff06ea 0x9f401f840301ea 0x14a429380170b16) (w 0x20ca07ac0910142 0xd143ea818f09aa 0x149c00b858b01ea 0x9bc04880a10a52)) (q (w 0x23f4061888e8123 0xfc47983f5057a 0x5c048849304de 0x5405085290a4e) (w 0x3d611180468187 0x2d4c3ff88eb110a 0x258c3f0427d8af2 0x9f4187827f0fbe)))) (q (q (q (w 0xfc2c583f5057a 0x124c13784890186 0x14a429380170122 0x1672061c0150142) (w 0x5c061803f07ea 0x9bc05085290a4e 0xca2048c0150122 0x2241bb40c3863e)) (q (w 0xef424e809b022a 0x2f74040845d07b6 0x149c00b839d0b16 0x2440a680a10a52) (w 0x149c00b847101aa 0xe2044c0a10a52 0x5c68888e7007e 0x148c04485290a4e))) (q (q (w 0x85c46e40398142 0x148c01c85ad05ba 0x2842948527002e 0x37201cc26f0112) (w 0x14a404480390726 0x35f201cc0a10a46 0xeca044c6fb0152 0x2462ed85d70f3a)) (q (w 0x26e14982130529 0x199429e849307a5 0x8d43cd40a1802a 0x392c312831681ab) (w 0xf7c1788c09089e 0x16844d4888d13d6 0x51c1b581250176 0x132400a89b11966)))))))) (q (q (q (q (q (q (q (w 0x1b84169867281bb 0x201a06ec0dd0cbe 0x84e48781258ee2 0x8a10bc7e50142) (w 0x8d623880c907ca 0x37606e84c9042d 0x25540358527038d 0x372035c015093e)) (q (w 0x27c454240dd836a 0x2fd45a182410976 0x243c0e3c01508e2 0x243426a87e50992) (w 0x1dfc403421781ba 0x85e06e890d042e 0x27c454980bb0afd 0x7c1208a85190a))) (q (q (w 0x359c48786651686 0x224200fc01508e2 0x305405d82c30442 0x85c26482d31362) (w 0x13fc4c587f284df 0x5433b84cd0586 0x85c264826f0efe 0x321406f8a0684df)) (q (w 0x33ac3f380cb1352 0x13fc05d8a49111e 0x26c46518ae70586 0xb4c32f8471099a) (w 0x85c13784c9002a 0x7c40340dd81ba 0x7e18187e5196a 0x22440658bf30045)))) (q (q (q (w 0xc0c3bf89eb0fd2 0x1ffa065c0bb08e2 0x33d40658801189a 0x26c465181210732) (w 0x7c02a84711926 0x7e26480dd09aa 0x2232065c0d30fbd 0x540304121905a)) (q (w 0xe64626824e80c3 0x328c23f823511f6 0x37426484710902 0x8d60b189f4842f) (w 0x15400f81b511f9 0x90c0e5426f842e 0x9bc14d8c9284fb 0x19a06ec4c901ba))) (q (q (w 0x37400f8217036a 0x3762be8ae6803f 0x4f209cc13911bd 0x85e10e813d8dd6) (w 0x52210ec4c90ddd 0x1a14104861904ce 0x1574635820101fe 0x10d400b85f508be)) (q (w 0x1024371806b00aa 0x57410b406b802a 0x3fe36c85230a9a 0x23742e18cab01b9) (w 0xe6402a88df189a 0x1aa06ecc93037e 0xb143f9406b86ce 0x5341ba8341068e))))) (q (q (q (q (w 0x4f400b845f0aae 0x1ac45f84350dd6 0xe9c3d5406b81ba 0x324c290851d0732) (w 0x15403588ff099a 0x6fc00a80dd01fe 0x1ae00f84c9043a 0x1ac00f805911c9)) (q (w 0x1ae21f8e94803f 0x11fc1d3825519d9 0x255c32786831946 0x21c26485ef18de) (w 0x2ec15e8120810f 0x228c26484710902 0x130454240dd803e 0x23c207fcced0946))) (q (q (w 0x2434091808701ba 0x1f9200fc01f1146 0x239400f84d50dde 0x56a00fc0590992) (w 0x349407740878de2 0x11c44d88ca30192 0x7e00f865f0992 0x5a06ec2c510f5)) (q (w 0x1cd2077c4f709ca 0x5a090c2fb061a 0x71c40e824109ee 0x5045f8413d802a) (w 0x52623883ef0d1e 0x28624f8e970141 0x50425d87590045 0x29c467680ff1ad2)))) (q (q (q (w 0x11c45f981490cda 0x52600a820881ff 0x2ba20adc0150f95 0x54565415d802a) (w 0x80600a8478838f 0xb9a104c0150659 0x541f54217802a 0x90600a89d0843b)) (q (w 0x95a12ac0150645 0x544904257802a 0xa2e00a853c84df 0x18a2133c01504cd) (w 0x541024299802a 0x43600a810c840b 0xbf214dc0151351 0x5471f429f802a))) (q (q (w 0x2f405f8410802b 0x245440340bf84ee 0x36aa158c7e50602 0x23ec487888d1d52) (w 0x320c12742bf92a6 0x228c15e82be849f 0x179c23e82b8857f 0x24346fa85a9061e)) (q (w 0xfc05088f1100e 0xaf444682770fca 0x23ec4518953057e 0x23c4402890c8573) (w 0x84e10987e4857f 0xae415882c11119 0xfc05082be8563 0xac43f28301003e)))))) (q (q (q (q (q (w 0x84e47282b90426 0x17dc238819d1185 0x331a109c21303de 0x3ec0dd86af0ca6) (w 0x15c20ddc3bb0cd2 0x222c62d86531812 0x16410942b186fe 0xae668f890c8427)) (q (w 0x24bc40342bf8426 0x239448782bf0587 0x4f445182bd111a 0xed416442bf8426) (w 0x38437d42c7889e 0x1dfc15c40e781ce 0x23944878213100e 0x1844e1890c8593))) (q (q (w 0x201c0ac82c9067e 0x239410982c1111a 0x223407d80fe80c3 0x184109890f1a2a) (w 0x2962030c2bf11f6 0x4f403040ff8366 0xae2030c0590426 0x243c0dd888d125e)) (q (w 0x239403088070426 0x16e41dd82b0827b 0x219c08388c28377 0x16e40dd813d1942) (w 0x18603081ef0776 0x18ca083c4e9002d 0x10344d3413d8602 0xac602c88988427)))) (q (q (q (w 0x227215cc77f0fe5 0x23f210cc0550432 0x1dc43f042bf8b82 0x8643fa42c99002) (w 0x21ec16b88a7037e 0x244210cc2c505ae 0x202a167c8fd1a2a 0xb3c2e088ff01fe)) (q (w 0x6fc10c81b500aa 0x2244297888e81ff 0x6d4162821901fe 0x7c03085cd182a) (w 0xfc0c681a8803f 0x25a2030c6f108c2 0x1ea434a40ff8412 0x165a0d4c6771296))) (q (q (w 0x2b6c40341b589da 0x86615e888c8413 0x93e4518953049e 0x243c167caf7100d) (w 0x228c10c801f11ae 0x17946fa88fa85a3 0x254c1688b5f0402 0x228c486818511e2)) (q (w 0xb0c0c2c24f05e2 0x8064518219121e 0x18b467c80ef0451 0x16e430481c70dfa) (w 0x34c478896311f6 0xaf44468123007e 0x1f9410081650dba 0x93c0c2868d061e))))) (q (q (q (q (w 0xee473241859146 0x71e0a3826b01e2 0x3992063c0c9018d 0x4940c240c98c46) (w 0x30240644125921e 0x3c4461891b0772 0x32cc6908203127e 0xbc427c8d1d1d0a)) (q (w 0x201c3bf8d67121a 0x4943f2858b01a6 0x3a5a064c185121e 0x1a0414586c30c1e) (w 0x287c0a441258da2 0x18442a58af51862 0x38a45288e9701e2 0x1b44340866702ee))) (q (q (w 0x244c40342018926 0x86627c896905e2 0x243207fc4f901fd 0x2c641eb87e50432) (w 0x61444680c9100e 0x8640ac88068433 0x8a61608219830a 0x81438382171d2d)) (q (w 0x199c092820106be 0xc0426a8dd8824b 0x8a40c781850fca 0x494486803f11e2) (w 0x8a100c0c90432 0xedc1df8a85023e 0x47c755837e823f 0x16a46c888fb15d6)))) (q (q (q (w 0x23c440285790992 0x24341818229007e 0x6140648219024a 0x326100858b01a6) (w 0x228a08fc6df0319 0x185471a41258246 0x22347538124830b 0x496160801f11ae)) (q (w 0x80600f82cf11ad 0x1b6c1768e110e25 0x2c0c451420582de 0x243c06488e51cd6) (w 0x1f0c3f28807029e 0xaf4100888c842f 0x85c4868adb1146 0x7c46b890f100e))) (q (q (w 0x2b6c38a88a28403 0x8045d9890d100e 0x235c48780c911ca 0xb3c4464201803e) (w 0x85e00f88d7121e 0x85c15e82091145 0x5bc499890d11ae 0x7c06488e50402)) (q (w 0x5c408f4201921e 0x1e419a8370842f 0x118436d854d0b32 0x228c12e8301029e) (w 0x1f94403812502e2 0x49606488e50402 0x80409285bd1c21 0x1b6c0c680c911ca))))))) (q (q (q (q (q (q (w 0x49606488e50402 0x80409282050f85 0x327a092c0c911ca 0x4940b3890b1c0e) (w 0x32447282010db6 0xa445f082948193 0x53e16b88a4824b 0x14fa100c03f11d5)) (q (w 0xb5c3fa42058622 0x8a601f88ce8433 0x1fca127c6e114c5 0x353c46e428b95b6) (w 0x87c1af4295807e 0x223a10fc0790c1e 0x2242161c8091722 0x13e469042cf858a))) (q (q (w 0x23f417889bb0dc2 0xb243bf8d6701a6 0xb2606480551002 0xbc427c8d211a39) (w 0x1fcc3b88d670fa6 0xb4606486e1058a 0x24420dfc1bf0191 0x2a8c64142c38586)) (q (w 0x17343398df50c8a 0x93c0a7834505a7 0x53e06482d70346 0x32402a82c911fd) (w 0x137c1b280fc849f 0x1b8416981bf003e 0x6fc064814f049e 0x7c26f82a50586)))) (q (q (q (w 0xb1416888908587 0x32416182d701ba 0xb24162888e8593 0xd12161c0c90586) (w 0x32416b81a312c6 0x15415f88fe8347 0x320c07e42bf8192 0x68c18182bf1a2a)) (q (w 0xb5c06e42c98d1a 0x154162888681bb 0x42c16282b485a7 0x374085c30305a6) (w 0x6fc06482c30592 0x2002161c0c919ea 0x137c06480551156 0x179414a8df5003e))) (q (q (w 0x43c56789410c92 0x1614275814f1266 0x32400f807b0dd6 0x2e4410c4055837e) (w 0x7c06484df1c92 0x9dc4f980fc821f 0x6fc34682bf0366 0x43c181814f9906)) (q (w 0x33d416181bf00aa 0x33d416740558192 0x1924049858515b6 0x37416287f31876) (w 0x1ec37584df00aa 0x156064801f0586 0x6fc06481a301b9 0x6fc6d5824e81bb))))) (q (q (q (q (w 0x15405b80dd0682 0xb14168888e821f 0x37402a80b7021e 0xb2408540558192) (w 0x3740df80c900aa 0x16142c3809280ab 0x7c02a807b0dd6 0x53c0df40558192)) (q (w 0x24e06e80550606 0x154049828b1121 0x7c26f80c9058a 0x7e0648cf501ba) (w 0x36aa02ac04d1b69 0x23f2049c2770136 0xd643f3409b89de 0x236473588968193))) (q (q (w 0x42e001891081bb 0x2b5a087c1ff0525 0x53e1aa891d063a 0x68e44080391121) (w 0x6fe47f803911a1 0x7fe488803911b1 0x86618685e9039d 0x93e2eb8d5511c1)) (q (w 0xafe3fd80391015 0xb0e4538039112d 0xb26466803911d1 0x2292167c381111d) (w 0x85408742d18bc6 0x174657410f861a 0xd34155405d85fe 0x85613b834b148e)))) (q (q (q (w 0x7b4110834d1431 0x7b6181834119c6 0x1bc11d823715ad 0x1be33b801f16b6) (w 0x1f8212dc4f504b5 0xa4209cc8fd0272 0x37446642d38ac6 0xd0402a8a2681bb)) (q (w 0x23d401c88ce80ab 0x225c15e888085c3 0x6602c801885c7 0xf540d584ff0fc5) (w 0x52172c341144e 0x16d446940158b72 0x1afc31b822c85cf 0xd04048879d012e))) (q (q (w 0x8b601c835c812f 0x11842a6849303c1 0xc06888db0da6 0x34600f822d0a5a) (w 0x180c0d781dd0d71 0x1fa401c87da835f 0xbae268874883c3 0xbbe28385d90a85)) (q (w 0x5f2051c0a31989 0x13b440581b502f2 0x5f63e48179871e 0x165c3c284dd020d) (w 0x1f6a083c147007e 0x275410941b58e2a 0xd542868c4d170e 0x1bc10c8a47029e)))))) (q (q (q (q (q (w 0x762037c677031e 0x103c02d410f821e 0x7c2d68263100a 0x2e5c02d414f8606) (w 0x7c2d6818f100a 0x84e073873483b3 0x18204bc05d012d 0x70c06e406192c2)) (q (w 0xf7a0e1c07b11b2 0x9b2131c3b7089a 0x22040b588db0be2 0x48c13188970582) (w 0x234416c800d0106 0x6020b5c07b0386 0x157a0c0c2d90106 0x9dc0068893017e))) (q (q (w 0x21ea05fc341009a 0x5aa131c88f0d3e 0x2fc09c41818302 0x6fc160888703da) (w 0x48c44e4139803e 0x4e60c0813904db 0xb2416c83bb05c9 0x7c46f82c11106)) (q (w 0x4e60b58139071a 0xedc00b80f10dd1 0x219c566826b018e 0x5ae09c80090106) (w 0x2ec06988bf13d5 0x34c65887d48303 0x2bcc1e442e58176 0x1b6c08383df043e)))) (q (q (q (w 0x20c230814704d6 0x13bc4008adb11fe 0x12240b5809b0012 0x200210fc01f0272) (w 0x122400f809b153a 0x2bcc632409b910e 0xf7c04d88ff020e 0x13bc230814704d6)) (q (w 0x24244801f02d6 0x9b410f80830272 0xb04440409b82d6 0xb6c1d1824c8273) (w 0xb6404183bb0bee 0x23210fc13902d7 0xc0c3f981590a16 0x12ac244800d059e))) (q (q (w 0xc2c0809b0362 0xb0400f8367043e 0x22d421181de811b 0x884003801f0956) (w 0x7c04d86f90846 0x86e10d809a800f 0x2e148800b0525 0x1afc27f8b8116f1)) (q (w 0x2c17980550476 0x1744f9804d0122 0x26c4a180df027a 0xd0435882770b02) (w 0x5dc46d4055811a 0x160404d8301013a 0x3324078409d82d6 0x7842c58d1d0ca6))))) (q (q (q (q (w 0x236c16c801f013a 0x1d9415f409d82d6 0x27446c81778606 0x7c04685810136) (w 0x1c404409d82d6 0x12ac00188b50362 0xd9c2c0809b013a 0x15404ec08d003e)) (q (w 0x1542558e4c80ab 0x23416c809d0682 0x1562c0809b003e 0x23602a816b00d1) (w 0x276386872b0495 0x3b613b80ed0015 0xa44016805104f5 0x7c25582770526))) (q (q (w 0xd5c268822e843f 0x8dc10f850b1b16 0x1d3c076894314aa 0xa4c5a9802d013a) (w 0x108c13b800d0522 0x295204ec09b003e 0x14407589451db6 0x7c04d82770a16)) (q (w 0x8be06f841681db 0xb9407680371322 0xa94337889f0faa 0xc3404d842304ee) (w 0x7c001809d05f6 0x48c452409d8246 0x7c0468003013a 0x1544be80550b02)))) (q (q (q (w 0x264411789f8811b 0x7ac25a87d51b6a 0x19bc45282e50846 0x1445c882a50006) (w 0x12ac1248b6b04ee 0x48c00f809b0a12 0x25f42c0808d00aa 0x5ac44b405180aa)) (q (w 0x146091805100aa 0x1cec3b382eb03f1 0xcdc6c785070a02 0x37c41818247043e) (w 0x9dc0068c5303be 0x39da02ac01f0846 0x23dc003408d8a16 0x1e02888fd113a))) (q (q (w 0xeb41f6863901c5 0x23439d8bcf03ce 0x1fd4098850b01d6 0xd142ad81b7001e) (w 0x12ac01f800d012a 0x23600f80030362 0x6c404688ab00a9 0xc00380510956)) (q (w 0x1b6c0c64055803e 0x2f40dc408d9bca 0x3ac0468cb113ae 0x156c00787f50262) (w 0x227c4538095068a 0xfc13b801f001a 0x28c5be80b8801f 0x19bc0a6812f082e))))))))) (q (q (q (q (q (q (q (q (w 0x27ac05e82a5001a 0x10b2046c303003e 0x2341bd89c3041a 0x6c4016817d017a) (w 0x6044f588ab1432 0x3c1818277001a 0x14400f8003000e 0xc213805500f6)) (q (w 0x105a007c123003e 0xdcc0a6833f13c2 0x6ac020825106f6 0xb40a38a3d051a) (w 0xc0c1108a19030e 0xa94006866f0c1a 0x156c45c88d30106 0x169c13b88971be2))) (q (q (w 0x3c0df803f05c2 0x7a2020c01f00a2 0x15613b8df1001a 0x190c1ba82f10231) (w 0x11a41cc8159067e 0x13e468e84570ff6 0x236406880550192 0x22e446988970082)) (q (w 0xfc17085a70ab6 0x14400781bf04ee 0xd9c0344041803e 0x7c2007c00f0082) (w 0x25f2020ca3305de 0x101c0204055801e 0x56464082731776 0x3425587f30a16)))) (q (q (q (w 0xf7a020c01f1112 0x41c2308af318ca 0x51c135804100f6 0x1444438d4d1122) (w 0xfc00f8003001e 0x10616080550106 0x10402ac2c1059d 0xa22020c01f001e)) (q (w 0x152c57a832f1862 0x38a41a488c701e2 0x344c19a8b2314a2 0x1b4407f87db0602) (w 0x1a0444b86670926 0x3c02081388107 0x144409784d8801f 0xdd42ea840f0a2a))) (q (q (w 0x340e7894b123a 0x46a020c3410606 0x14340f181130e42 0x373c10f82490332) (w 0x340038a9d096a 0x7c35e8d550956 0x252a003c5090cee 0xc0c5cf821903c6)) (q (w 0x1c443887b056a 0x27a40d88d5501c6 0x14400684ab0a12 0x1e00f86770006) (w 0x2a7400380410fe9 0xa2c43d4007801e 0x1e091800f000e 0x1c1678af71011))))) (q (q (q (q (w 0xb0400f8003001e 0xb4c21780aa800f 0x27ac48e8ad70bce 0xd0401f88cf039e) (w 0xc0c33b88d304ee 0x106003800f0272 0x104046c123112d 0x113c0e34041800e)) (q (w 0x3474101802317d6 0x34c65989f11d0a 0x236400780bf0192 0x23400f80070082) (w 0x7c0208055000e 0x68c0bb82c2800f 0x3e00f80070912 0x6e42f68bab0e01))) (q (q (w 0xdec19b820d0e72 0x7840af8d13017a 0x3400781ff1a3e 0x23fc13b8c531212) (w 0xe2450c89eb005a 0x14401c84710586 0x7c00384890346 0x3e00f8007045a)) (q (w 0x1bea016c87b0b62 0x384025876b0326 0x101c0268601152e 0x2cfc03b893b0a06) (w 0x1fd406183530a1e 0xb44528d1f0faa 0x227c43d82770472 0x144003800d113a)))) (q (q (q (w 0x7b43f9402d801e 0xb4048800d00ae 0x1060038489001e 0x81476280110381) (w 0x1804359819d028e 0x15842ad8643012e 0x2a405780710112 0x1c9461380a70002)) (q (w 0x8e46e987350e06 0xbcc4048d1f0fc2 0x338c02689d50016 0x9dc1a080bf00ba) (w 0x244006805708e2 0x12240078051005a 0x15c3f98041000e 0x1224006802d0122))) (q (q (w 0x220a000c00f000e 0x16411240118852 0x2fc671804d0016 0x1c24482770682) (w 0x122400082b10022 0x21ea000c00f000e 0x84c49d40118b62 0x6543fa850f00ee)) (q (w 0x347c3ea89d70096 0x156c45c8011114a 0x21ec1a282770472 0x1c006889d113e) (w 0xae2008c00f00a2 0xb6007801103da 0xb44048d1f0f91 0x3c0088489017e)))))) (q (q (q (q (q (w 0x17bc3ef4041800e 0xe6c0338d1f0d5a 0x11242a084c9081e 0x1cc4018873f04be) (w 0x38411c8233152e 0x86c2e4850f167e 0xbc4179804102a6 0x275406f800b0e6e)) (q (w 0x2fc02e8ce3009a 0x24400682770682 0x1c244800f0022 0x1fca005c02d003e) (w 0x223c68f87d30ee2 0x1c008802d0016 0x1c0008019001e 0xfc68e87de8003))) (q (q (w 0x14400f847101ca 0x2e00f85a7000e 0x1440058d2d11f9 0x2e000813d000e) (w 0x16400f805105b9 0x4005800f800e 0x4601f8d4c8017 0x2c028801f0002)) (q (w 0x22742d383448017 0x2c00f80510033 0x160c56b400b8002 0x289c3bf88010682) (w 0x3c005800100a2 0x7c02880110002 0x14400f80190002 0xfc73c400b8002)))) (q (q (q (w 0xe402880010016 0xb04091801f000e 0x7c33781d08003 0x30bc1ed40078002) (w 0xeec5b483a31b22 0x36443ac829a8017 0x2dbc2988d690982 0x7c01c8bf3018e)) (q (w 0x3ec2388ced190a 0x3e02c80070cda 0x45a008c6050001 0x384477867f05f2) (w 0xd4c23e82ab0286 0x66000800d04ee 0xb603e81ef0045 0x1060168cd10499))) (q (q (w 0x12e2d585ad0401 0xb2446f82271105 0x4d2028c001003e 0x156007816501a6) (w 0x23543ff80190fbd 0x45408399189a 0x24a02bc00f06ce 0x176000892f0032)) (q (w 0x17940aa8b951975 0x63c5c38a611196 0x400688850fa6 0x3c1b3801f0072) (w 0x258c02e87fe80e3 0xd9c02b80bb00e2 0x1142448051001e 0x6bc01f81bd0d4e))))) (q (q (q (q (w 0x128427f80390002 0x15400f83bd01f2 0xb844b181a2808b 0x7c0008489008a) (w 0x1543f04045807e 0x200447f88870032 0x128427f81bd008a 0x7c01c83bd01f2)) (q (w 0x258c1a987fe808b 0x2a0202ac0011b56 0x22146268399018e 0x156000803f00aa) (w 0x6cc0c489071431 0x242415f81a3008e 0x401c848900aa 0x1940ed4047803e))) (q (q (w 0x3140fa8115041e 0x33c47780231432 0x13406f80e102ca 0xd4c6b7893b0fc2) (w 0x143c03b892f0032 0x200447f888711ee 0x340288045008e 0xe400783670912)) (q (w 0x8a022c01f0002 0x7bc2fb802d0016 0x7c01c80450017 0x265c0d0822a805b) (w 0x21c3ba86f109fe 0xb40b8801f0072 0x554022c677001e 0x1a7c000801f0072)))) (q (q (q (w 0x68a023c00f005a 0x242415f88ff01ea 0xe42448155008e 0xb434f801f0002) (w 0x107c0814047801e 0x7bc007877510ce 0xb4023804d88c2 0x144022826280a3)) (q (w 0x116016800f06ce 0x11c022804d0345 0xb600f8489005a 0xb601682bd001d) (w 0x2c00f80010096 0x102005c01f0072 0x14840cb85d310ce 0x5c43ba86f108c2))) (q (q (w 0xe401685a50016 0x1f22005c00f003e 0xc404400f806a 0xb6005801f0ff6) (w 0x10600582d1003d 0x37c0b180d30481 0x250c3dc82d50192 0x9140e98aed07a2)) (q (w 0x7c0058001067e 0xb3c020802d04ee 0x872020c01f0016 0x250c06484f901be) (w 0x2bdc1a9801911b2 0x6600f800b05ce 0x28644cc81250625 0x142c1a78dcf056e))))))) (q (q (q (q (q (q (w 0x344a284ab0262 0x7c00582e70002 0x11f400c806904ee 0xd9c13b80010016) (w 0x11601f856e8033 0xb3c02080190059 0xb200cc00b003e 0x2c1b380dd15ee)) (q (w 0x11c10b810a808f 0xd9c00c807b01ba 0x7c00582cf0082 0x1fec68c87f48033) (w 0x24bc0344041925e 0x85405840478016 0x2c02387fa8097 0x5a4205404786ce))) (q (q (w 0x216415381e713ca 0x373c39a80750df6 0x367c284824f0096 0x88c0068d6f14c2) (w 0x9dc5a684ab0a6e 0x3942025c01f0002 0x38c13089a702ae 0x162431c8075004e)) (q (w 0x29540f384951b9e 0x3ac098850b069e 0x4111800d128a 0x1ffa013c01f0956) (w 0x198c5f1404d807e 0x15b42ac880b1002 0x3a44ff80310356 0x21409080370ea2)))) (q (q (q (w 0x1340c789631906 0x41118277001a 0xd9c02380270096 0x9c01f8360804f) (w 0xd40da40278002 0x4006803f119e 0x234c013807b06ce 0x1c5400740318016)) (q (w 0xd9c000800d009a 0x2bdc005802700f6 0xc457b88030062 0x1b9c0bd80fc801f) (w 0x47c3f440378de2 0x9c4134826504ae 0x320c01a82f1070a 0x251419a80370de2))) (q (q (w 0x5c41b38001001a 0x3c018802700f6 0xc60058019000e 0x202c00ecaa50039) (w 0x242201ac1710de2 0x5c401a8031023e 0x1c007802700f6 0x112a007c00b0032)) (q (w 0x206c3b681cd02ae 0x291c3488739028a 0x76410c812b00de 0x142407182b5031e) (w 0x1ec48b81eb1b3e 0xd9c00f8001001a 0x3c4408889000e 0x6433b86b10016))))) (q (q (q (q (w 0x1c5413f8578804f 0x1a340008027056a 0x9e00780070032 0x5b2018c00f0569) (w 0x2f34040829f0116 0x14fc22281570f62 0x5943f9850b0a76 0x4ac178827f0d22)) (q (w 0x64346800103b2 0x9c4488881000e 0x3c00f891700f6 0x7200cc0310016) (w 0x224436e801902e2 0x1e0078007004e 0x352007c00b0385 0xbfc1cc8421189a))) (q (q (w 0x3c403b88c9141e 0x162c016808f08ae 0x6600084f91a3a 0x1f6c00ec8930059) (w 0x1c15282e30032 0xfc2b7800b11b2 0x2c03d88d9003e 0x47400a80828033)) (q (w 0x1c00c88db0016 0x56005807b11b2 0x3e00a8537001d 0x561d1843b0281) (w 0x200cc2bd000d 0x3c114801f074a 0x2c00382bd112e 0xc2b08066801f)))) (q (q (q (w 0x15ca013c01f001e 0x12439a88370eae 0x76c17f82f3046e 0x97440681fd144a) (w 0xd9c0d88007054a 0xc6000818f003e 0x45407980151951 0x58c06982a50102)) (q (w 0x23cc01887c5006b 0xc003807b004e 0x7c00580c9001e 0x1b6c31a810a804f) (w 0x7c0078997005a 0x412e84ed02ce 0x7c00780030f8a 0xc0038027006a))) (q (q (w 0x7c00580c9001e 0xfc0a787bc804f 0x3c181880d0956 0x1ec013801f0002) (w 0x543c1402d8016 0x20408a80f301ee 0x3c0038001029e 0x12ac01f816301a6)) (q (w 0x3c005807b004e 0x2016c02d003e 0x1f7a018c00f029e 0x12ac018802d007e) (w 0x7c007800b00f6 0x8400b402d804e 0x8636d8aa505da 0xc0c3de88150099)))))) (q (q (q (q (q (w 0x400f83a5007e 0x19dc4e74031804e 0x119c01088f5006b 0xfc3ef81670062) (w 0x7c007802d074a 0x2292013c0270002 0x304420c402d857a 0xd143d981d902ae)) (q (w 0x142c00f84ab0002 0xb406982bd001e 0x1c00f800f0006 0xc415e87f48063) (w 0x21fa018c027000e 0x34c0408115002a 0xc400382bd02c6 0x56005807b004e))) (q (q (w 0x9c00a80190fa9 0x842608534802b 0x1184147866b198e 0x15b409f889d0ab2) (w 0xd140c78579189a 0x379429b80010016 0x69c1cc84ed01a6 0x5400382bd114a)) (q (w 0x7c0078003004e 0x5415e87d4802b 0x2c1200ac007004e 0x7941f1863f04f2) (w 0x19c129818f00b6 0xc040af801b15f6 0xc000800d0416 0x7c00784ab002a)))) (q (q (q (w 0xc01680068033 0x9e00c801f001e 0xc3c0ec82bd0689 0x540008007004e) (w 0x6400f800f0956 0x42a00cc00b00f6 0x1f140b78021003a 0xc452801108c2)) (q (w 0x7c15e8015001e 0x5fa008c019000e 0x43c09682df176a 0x11444a5828309ae) (w 0x5a00ec30f0002 0x1b1c05d851f071e 0x12cc31d86750abe 0x96437f80790f1a))) (q (q (w 0x30419c83350686 0x6c436d804d1a76 0x7407e86670006 0x642bc82bd068a) (w 0x3c00a8011061e 0x1e003801f0002 0x3e0b784670041 0x1c2d6800b0089)) (q (w 0x8a2008c001003e 0x7c00385ad0016 0x2e4402640158002 0x1c2d680150956) (w 0x13200cc001003e 0xad415e834515b6 0x4403380150032 0x1c000801f0b5a))))) (q (q (q (q (w 0x6ac36e809e8033 0x60c1a28499066a 0x2bb407589450a16 0x3f430480150956) (w 0xfc2ce85ad0032 0x9dc00f8001000e 0x7c2d682b5009a 0x45200ec0070002)) (q (w 0xa840b183a302ba 0x32c3de808108ca 0xc0c00d880d0fbe 0x3f400e8255068a) (w 0x12ac01f859d0032 0x4403385a5001a 0x400f80070b5a 0x1b6c6e54019802a))) (q (q (w 0x2a740308344803b 0xe3c00e80fd0b82 0x16744338461018e 0x4403385a5007e) (w 0x400f80070b5a 0x2c00c807b002a 0x7456d80fc8043 0x1184063804d071e)) (q (w 0xd1401f859d10ce 0x1ec01082b5057a 0x4403380150032 0x1c2d685a50016) (w 0x292000c001003e 0x4cc011400789fe 0x2e33483e50782 0x46000832b19c1)))) (q (q (q (w 0xcac31086570545 0x4200ac00101b6 0x406d84f9127e 0x9d40c382a28023) (w 0x1e6c0d689f303aa 0x84417882f701aa 0x2b5c2eb82cb0566 0xd0433b82a5000a)) (q (w 0xc845fb40198002 0x7633b8a83176a 0x68c3098add1a6d 0x7e000868d02a2) (w 0xea010c0010575 0x1c48e40278002 0xd041cb40078682 0x77435a82a8805b))) (q (q (w 0x52c44b40318c76 0x415140378002 0x11600080da8077 0xa1a023c0010539) (w 0x430940498002 0x136000899c8097 0x26e2028c001133d 0x430b40558002)) (q (w 0x16e000861a80af 0x1a2a02ec0010cb1 0x405a40618002 0x19e00086a080cb) (w 0x52a034c0011c5d 0x44d2406f8002 0x1d6000817480e3 0x10a03bc00101ad)))))))) (q (q (q (q (q (q (w 0x406640438002 0xce000803280f7 0x40203ec0010479 0x414c40838002) (w 0x21e0008548810b 0x432044c0010509 0x4166408b8002 0x23e000823e811b)) (q (w 0x4da048c00102a1 0xc1c18e40018002 0xacc48e8ad705ee 0x25e07383f28127) (w 0x1af41578bc90165 0x2392018c1b30062 0x3b0a004c0090592 0xb0c451409b867e))) (q (q (w 0x23441cd88ce813b 0x18941cc85c709be 0x194c23885e50c46 0x4424380330c92) (w 0x11403380151376 0x1eda008c03f09f2 0x5cc0e5827d03ee 0xce09a807312e6)) (q (w 0x7ec17481a500f5 0xfc03280610632 0xf0c21f803280c3 0x113c030802301f2) (w 0x6000807700fe 0xce03284e304b6 0x1ce3588b091781 0x1cc3f98007100d)))) (q (q (q (w 0x2541a98030800f 0xfc04888a30fea 0x24bc4004007800e 0x4ea003c007110e) (w 0x42404481270972 0x33b40998bb9007a 0x19a41f2800b0782 0x80c0778043000e)) (q (w 0x16c03b847109f2 0xc603284c9011a 0x11c4000807f0015 0x19412d84e3011a) (w 0x1c25b8b688003 0xc4000804317ae 0x11c403b8065011a 0x1e66380168003))) (q (q (w 0x307c012825b0109 0x234407385b90c3e 0x6cc2328a070e6a 0xc1417a82530356) (w 0x2be45068de10f72 0x234c0ac8341048a 0x10c00880c900aa 0x1fec5bc8341123a)) (q (w 0x4440889709be 0x20f2000c0050d62 0x14ac07788df0782 0x303c27f85e70fba) (w 0x24746e28b1516fa 0x19426483410cee 0x2a008c03f11ba 0xb404b88df004a))))) (q (q (q (q (w 0x1cd4163834111c2 0x26c18282f51692 0x347c2cd87dd122a 0x11c403280110086) (w 0x233444c87fd11c2 0x14000888311ca 0x6043806f0042 0xa02002c0030085)) (q (w 0x38c6e381e30eda 0xcec2eb8601015a 0x169c2ad891d187e 0x2e25586770a12) (w 0x692008c02110f5 0x22c0e4803b03ee 0xedc22780259cca 0x12040ce825b183e))) (q (q (w 0xb601f86490c96 0x194c239839d000d 0x92003c04b090e 0x331c22786551866) (w 0x1c12d8c1f076e 0x1e2dc803f005a 0xc028836511f6 0x2232012c2a50002)) (q (w 0x228c012802d8042 0x404680430006 0x228c00188a4804b 0xb668c802c8063) (w 0x294a01ec0010956 0x81c101858b033e 0x19dc28488850016 0xfc0228d19001a)))) (q (q (q (w 0x142468c80210b5e 0x401e802d0002 0x424480408017 0x940058011004a) (w 0xb3c446400b810e 0x2e037800a8023 0xfc478856f11e5 0x2c0298000804b)) (q (w 0x233c005c0590003 0x11c567402d807e 0xa5432286490d56 0xb4244802509d6) (w 0x429b88f30dca 0xd4047403d807e 0xb601e802d007e 0x6a201ac0590389))) (q (q (w 0x34ec289806d0336 0x175c48e80010a6e 0x1643ed403d95ae 0x27cc01e804e8083) (w 0x340d9823106b6 0x247456b842f0bae 0x19dc2d682070682 0x9d401d403d805a)) (q (w 0x1044f98187008a 0xbc418481ad03aa 0x74159809306de 0x2b5c2eb8207007a) (w 0x10c33b808d0b5a 0x41528341006a 0x70a00ec02d001a 0x7a01ac53700b2)))))) (w 0x220403a888108e2 0x400e80350042 0x3b 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1835135),(1,16979533911),(2,8322490455),(3,1139537711532769321),(4,136354475262048),(5,1761407),(6,67),(7,17114603665),(8,1117010367546884150),(9,17047003262),(10,16979886237),(11,14631420108),(12,3002111095893194886914563761430569),(13,4612122915974184181789),(14,69827109240897),(16,183),(17,9798992004),(18,136353804157028),(19,15101214877),(20,170158797841024167613976429287257915334673),(21,178125984538633),(22,1040484),(23,1000287590675131501545376759840),(24,1116998269026361408),(25,626467181378139984783597600809),(27,14362001472),(28,17114521721),(31,229),(33,2064508),(34,1286293),(35,1548437),(36,1466515),(38,12215033910),(43,1720516),(44,1843415),(46,120960709066909),(47,9371513478735655788573),(48,968359691657707561),(49,3579064714899308724255),(51,17181941917),(52,16711680064),(53,8228180198765087563912),(55,193),(56,17046872190),(59,149),(60,140202833731774),(62,1843405),(63,1761413),(65,1843419),(67,249),(68,102815344337044),(70,40),(72,12214337590),(78,1116998269160570944),(80,1148557009845149816),(91,139646433239129),(99,1220742),(108,571992889555673105),(119,14832746653),(130,7084346956006177234985),(133,1143983582907146327),(136,970583075800442688314964295726),(164,12483674284),(173,140204712927380),(188,1013396237754286110),(194,1148545463832141990),(197,463926289976598566),(209,819724409534857270),(210,1026915284114505769),(221,1148554259925229688),(223,1035897191648772182),(228,819750800901324841),(240,702630819223224348),(249,544992186538844167),(254,436884902143926289),(257,14698127508),(260,9150157086440144166977),(282,86321730322577),(290,292764215100563473),(307,12483698833),(311,14161166473),(313,4612122917624927748127),(325,6715186868708268580918),(327,123709957603485),(331,623993719446414914264226988207),(351,69277353426974),(359,963870384137904182),(368,1026889992394014806),(429,4612235524109293625421),(433,105565935550637),(436,127558852665489),(449,138555177050236),(463,7896071240446439505981),(468,562985690569449504),(472,1468220762757849094),(515,436900846807654432),(561,140752589652113),(573,9076816019291618295955),(611,15100780691),(621,544994385696464934),(623,14362280022),(675,779210707002597512),(709,1679517),(761,4612231007314452406301),(763,15503908999),(766,1135037413527748780),(771,1648386740299874350),(869,887268507200053349),(887,14765711517),(896,1823994134176776196),(900,144295842289544234200470197633010444263441),(918,9194160144),(920,1769972931565568044),(924,1819512527466643500),(925,1842030525603495980),(928,515044718053547153251739172996),(931,4464548962834684764191),(945,3318087),(953,32039854998555396720312336),(962,9408974512256620175567),(974,572024230267854903),(978,17114833145),(1020,3837386693622905561120),(1030,436884902009708561),(1036,495452590638030889),(1038,17114521807),(1117,4612122915974922108945),(1162,292766964819157021),(1163,8265105215405815439414),(1179,1153061708313116883),(1218,15101214925),(1302,77380550686333686760734924),(1319,391848905400434719),(1358,572025877991710751),(1379,117659959222405),(1383,139103322128532),(1389,572025877991792671),(1430,47832447107091),(1438,3837386693623241170985),(1470,68725651284027),(1476,31435871780665638412476448),(1515,9298167939327006572692),(1526,562985691509088288),(1530,1148554258850832504),(1531,572025878461554743),(1534,468430992873914404),(1535,463926292258414633),(1540,136354073288824),(1551,15503843494),(1553,4611978782641884487709),(1560,15436906723),(1565,17181909238),(1600,3579064714900986667039),(1633,4464575992130506661895),(1658,2089209),(1675,1044962121103302792),(1773,88512699531280),(1821,1076487319165960318),(1842,127557309087879)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2724521 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x7600e800b09bd 0x2e00e800b006d 0xb3a00ec0691145 0x7e24487f315b6) (w 0x2a01ac2090015 0x145400c4005800a 0x2c01685ad17ee 0x840058077003e)) (q (w 0x1fd200cc08d000a 0xac5fe401f80de 0x1d74380819103ae 0x7a015c73b0e72) (w 0x140058091153a 0x1f0a002c0210032 0x13ac231880701b2 0x1bc45180010dca))) (q (q (w 0x6401a80428033 0x1403788a3011a 0x13ac02386aa800b 0x1e741454019959e) (w 0xe0c51686770bfe 0x191432489850032 0x2c23085cd1876 0xfc00080050dd6)) (q (w 0x19bc16b801c8003 0x1416280050002 0x1603788a28003 0x426f80a1121d) (w 0x6604c87408017 0xafa00ec0010221 0x7e0f0839f122a 0x11ea016c0ef0ddd)))) (q (q (q (w 0x8c2408bd70092 0x1cc400e4035818e 0x2df43fc8b89003b 0x1b2c02e40378ab6) (w 0x18c201dc4c90d22 0x12ac00d403d8bfa 0xb640e802c8083 0x18401185f70065)) (q (w 0xc00a88db00fe 0x21c487802100de 0xda00ac001011a 0x20340b088db0076) (w 0x1fa42d689090052 0x2dc0d9818b0036 0xfc046800111ea 0x99c2a3803c8047))) (q (q (w 0x8c3e381630102 0x1fa42c588190bfe 0x21c47a890f0036 0xfc03788a7016e) (w 0x28b2011c08d0002 0x8c47f85b91c76 0x2241018017089e 0x1bcc00d87e90b16)) (q (w 0x229c44880150086 0x1bc01080b7010e 0x34474801300e2 0x9200ac001007e) (w 0xfc04388f10072 0x8e36880668037 0x2e24480390015 0x1d8c15781f30761))))) (q (q (q (q (w 0xbc19f8b3d17fe 0x7840af818b0ff6 0x16a404e88d711a6 0x96000808d0366) (w 0xc0188a4f100d 0x2403781b3004a 0x404680430016 0x1e03b8006804b)) (q (w 0x23ea017c08d11a2 0x940178003000e 0x6c02180230016 0x10a001c08d002a) (w 0xc00840078f4a 0x10c00a80070016 0xb843a387fe8007 0x401f889b11e2))) (q (q (w 0xcf419b801c800f 0x37c11a87b88017 0x62c00582af03fa 0x16b4469855b0366) (w 0x90c14b400b811a 0x461db8e650392 0x2c0df85b9183e 0x5c210844f0c1e)) (q (w 0x27446b82030b16 0xfc01680450d1a 0x452005c001011a 0x4a46ed80450e5a) (w 0x18ec1ad802a8037 0xabc156833d066e 0x1fd4014801b01be 0x12ac031818b09b6)))) (q (q (q (w 0x16a466181b3165a 0x181c40c401b811a 0xcf41d487310f2a 0x974480837917da) (w 0x760b08001011a 0x2240a482670031 0x151c08a8ac7034a 0x743e181630102)) (q (w 0x162c60480170842 0x3400d80050406 0x1c005802d008a 0xa200cc03f011a) (w 0x23425587471006 0x6ac03187f48037 0x5c00d889d183e 0x12ac02282030b16))) (q (q (w 0x1cb42dc8d168037 0x5c22787471002 0x762c580450406 0x22743d985b906d1) (w 0x80c2c58017003a 0x2342d6801b008a 0x5c00881848037 0x162c30485b91812)) (q (w 0x6400d88fb0406 0x1c346800d0016 0x1e046803f008a 0x2e0008039003d) (w 0x2fd403f8c310069 0x235c0dd84710cca 0x27400a868d0016 0x1f22005c001007e)))))) (q (q (q (q (w 0x1fd2008c7470082 0x3400887d50be6 0x201c0af8c228023 0x2400880050fca) (w 0xc00380010016 0x1bc0008009002a 0x32041398708800b 0x203417b81611176)) (q (w 0x5841d487f3011a 0x23400081a31112 0x9cc2038772800f 0x1fcc0ac850b1902) (w 0x162c00b8421000e 0x13402087d30406 0x2440d18039122e 0x24002888d1112))) (q (q (w 0x400a8003001a 0xe010801519ea 0xa3c3e3826700d5 0x59c044824504de) (w 0x229c0bc84c7004e 0x20c03e801700de 0x23400080211122 0x1fa4184805e800b)) (q (w 0x2244487810b000a 0x8404388a711b6 0x4c038806f00b2 0x110a000c0010006) (w 0x17f41e68631020a 0x1e1449b836300ae 0x1b6c00780790c1e 0x5c292846100de)))) (w 0xfc046808300fa 0xc010807702b6 0x2 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h56 h58 h59 h64 h76 h79 h92 h100 h106 h108 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2724521 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3974 u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1066 85),(R u101 (R Z1904 u69 69) 101),Z2823⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z4055,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1256,(R (R (R u106 Z2166 106) u108 108) u122 122),(R u121 Z3132 121)⟩,⟨⟨(R Z564 u79 79),Z4156,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1512,Z2383,Z3325⟩,⟨(R u85 (R u65 Z868 65) 85),(R u92 Z1650 92),Z2594,Z3746⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3991,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1107 85),Z1958,(R u120 Z2893 120)⟩,⟨⟨Z402,Z4074,Z402,Z402⟩,Z1331,(R Z2218 u108 108),Z3198⟩,⟨(R (R Z666 u69 69) u79 79),Z1540,Z2413,Z3447⟩,⟨Z929,(R u106 (R u100 Z1752 100) 106),Z2645,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4015,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1154 u151 151),(R u101 Z2000 101),(R u57 Z2928 57)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4097,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R u92 (R u76 Z1428 76) 92),(R u101 Z2317 101),Z3247⟩,⟨Z723,Z1560,(R (R Z2459 u64 64) u176 176),Z3557⟩,⟨Z971,Z1808,(R u100 Z2683 100),Z3913⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4034,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1206 u56 56),(R u120 (R u100 Z2054 100) 120),(R u121 Z3029 121)⟩,⟨⟨Z524,Z4135,Z524,Z524⟩,(R u21 Z1462 21),Z2359,(R u120 Z3301 120)⟩,⟨Z797,Z1597,Z2541,Z3645⟩,⟨(R u92 Z1020 92),(R (R u100 Z1870 100) u108 108),(R u101 (R u85 Z2745 85) 101),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3979 u79 79),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1908 37),(R u120 Z2837 120)⟩,⟨⟨Z286,Z4059,Z286,Z286⟩,(R u121 Z1274 121),Z2170,(R u121 Z3144 121)⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4160,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,Z1516,Z2388,Z3351⟩,⟨Z894,(R u37 (R u1 Z1666 1) 37),Z2613,Z3755⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3999,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1112 85),(R u37 Z1962 37),(R u120 Z2904 120)⟩,⟨⟨(R u1 Z408 1),Z4083,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2222,(R Z3206 u122 122)⟩,⟨Z671,Z1544,Z2425,Z3500⟩,⟨Z934,(R u106 Z1758 106),Z2651,Z3898⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4019,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1166 85),Z2026,(R u121 Z2937 121)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4101,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,(R u92 (R u76 Z1432 76) 92),Z2329,Z3261⟩,⟨(R Z748 u143 143),Z1565,Z2475,Z3603⟩,⟨Z983,Z1817,(R u100 Z2687 100),(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z153,Z4040,Z153,Z153⟩,(R u120 Z1223 120),Z2064,(R u121 Z3039 121)⟩,⟨⟨Z530,Z4140,Z530,Z530⟩,(R u85 Z1481 85),(R u106 Z2366 106),Z3306⟩,⟨Z818,Z1608,(R (R Z2562 u58 58) u178 178),Z3663⟩,⟨Z1038,(R u37 Z1878 37),Z2771,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3983,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),(R u101 Z1932 101),(R u120 Z2841 120)⟩,⟨⟨(R Z298 u69 69),Z4064,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2188,Z3178⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4167,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,Z1522,Z2394,Z3418⟩,⟨Z899,(R u101 (R u65 Z1692 65) 101),Z2627,Z3816⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4004,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1131 21),(R u101 Z1985 101),(R u120 Z2909 120)⟩,⟨⟨(R u65 Z434 65),Z4087,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 Z1373 92),(R u37 Z2281 37),Z3211⟩,⟨Z690,Z1548,(R Z2432 u79 79),Z3517⟩,⟨Z944,(R Z1787 u36 36),Z2675,Z3902⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4025,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1182,(R u100 Z2044 100),(R u121 Z2941 121)⟩,⟨⟨(R u76 Z497 76),Z4126,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u92 (R u76 Z1436 76) 92),Z2343,(R u120 Z3292 120)⟩,⟨Z780,Z1571,(R Z2484 u108 108),Z3610⟩,⟨Z989,(R u100 Z1851 100),(R u120 (R u100 Z2692 100) 120),Z3944⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4044,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u120 Z1228 120),(R u121 (R u106 Z2093 106) 121),(R u92 Z3096 92)⟩,⟨⟨(R Z534 u12 12),Z4145,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1500,Z2370,(R u120 Z3310 120)⟩,⟨(R u76 Z822 76),(R (R Z1627 u28 28) u160 160),(R (R Z2567 u58 58) u178 178),Z3670⟩,⟨(R u21 Z1052 21),(R u101 Z1890 101),(R u120 Z2791 120),(R Z3964 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3987,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1103 85),(R u101 Z1937 101),Z2858⟩,⟨⟨Z336,Z4070,Z336,Z336⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2195 u59 59) u171 171),(R (R Z3183 u58 58) u190 190)⟩,⟨Z622,Z1532,Z2402,Z3425⟩,⟨Z906,Z1712,Z2641,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4011,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1141 21),(R u101 Z1996 101),(R u57 Z2924 57)⟩,⟨⟨Z455,Z4091,Z455,Z455⟩,(R u92 Z1421 92),(R u101 Z2310 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z709,Z1556,Z2439,Z3524⟩,⟨Z956,(R u100 Z1798 100),(R u120 (R u100 Z2679 100) 120),Z3908⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4029,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1193,(R u100 Z2048 100),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u106 Z503 106),Z4131,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u92 (R u76 Z1440 76) 92),(R Z2351 u42 42),Z3296⟩,⟨Z787,Z1583,Z2488,Z3637⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R u100 Z1865 100) u108 108),(R u37 (R u21 Z2719 21) 37),Z3948⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4049,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u57 Z1242 57),(R u121 Z2106 121),(R u57 Z3111 57)⟩,⟨⟨(R u76 Z547 76),Z4149,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1506,(R u106 Z2374 106),Z3319⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2589 u122 122),Z3694⟩,⟨(R u85 Z1061 85),(R u101 Z1895 101),(R u120 Z2795 120),(R Z3968 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3975 u79 79),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1068 85),Z1905,Z2824⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z4056,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u121 Z1265 121),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u121 Z3137 121)⟩,⟨⟨(R u76 Z592 76),Z4157,(R u76 Z592 76),(R u76 Z592 76)⟩,Z1513,Z2385,Z3326⟩,⟨(R u85 (R u65 Z873 65) 85),(R u92 Z1651 92),Z2601,Z3747⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3992,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1108 85),(R u37 Z1959 37),(R u120 Z2896 120)⟩,⟨⟨Z404,Z4076,Z404,Z404⟩,(R Z1339 u122 122),(R Z2219 u108 108),Z3200⟩,⟨(R (R Z668 u69 69) u79 79),Z1541,Z2414,Z3488⟩,⟨Z930,(R u106 (R u100 Z1753 100) 106),Z2646,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4016,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1156 85),Z2009,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4098,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,(R u92 Z1429 92),(R u101 Z2320 101),Z3258⟩,⟨Z730,Z1561,(R (R Z2460 u64 64) u176 176),Z3560⟩,⟨Z972,Z1809,(R u120 Z2684 120),Z3915⟩⟩,⟨⟨⟨Z139,Z4035,Z139,Z139⟩,(R u120 Z1215 120),(R u100 Z2055 100),(R u121 Z3036 121)⟩,⟨⟨Z525,Z4136,Z525,Z525⟩,(R Z1470 u157 157),(R u106 Z2361 106),Z3302⟩,⟨(R u76 Z814 76),(R Z1600 u79 79),Z2548,Z3649⟩,⟨Z1021,(R u37 Z1873 37),(R u101 (R u85 Z2746 85) 101),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3980 u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1076,(R u37 Z1910 37),(R u120 Z2838 120)⟩,⟨⟨Z287,Z4060,Z287,Z287⟩,(R u121 Z1277 121),Z2172,(R u121 Z3150 121)⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4161,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,Z1517,Z2389,Z3412⟩,⟨Z896,(R u37 (R u1 Z1672 1) 37),(R (R Z2615 u59 59) u179 179),Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4000,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1128,(R u37 Z1969 37),(R u120 Z2906 120)⟩,⟨⟨(R u1 Z415 1),Z4084,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2229,(R Z3207 u122 122)⟩,⟨Z683,Z1545,Z2429,Z3501⟩,⟨Z936,Z1765,Z2656,Z3899⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4020,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1167 85),(R (R Z2034 u36 36) u56 56),(R u121 Z2938 121)⟩,⟨⟨(R u106 Z492 106),Z4102,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u92 Z1433 92),Z2332,Z3262⟩,⟨(R Z749 u143 143),Z1566,Z2476,Z3606⟩,⟨Z984,(R u100 Z1845 100),(R u100 Z2689 100),Z3941⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4041,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u120 Z1224 120),(R u57 Z2076 57),(R u121 Z3040 121)⟩,⟨⟨Z531,Z4141,Z531,Z531⟩,(R u85 Z1487 85),(R u106 Z2367 106),(R u120 Z3307 120)⟩,⟨Z819,Z1609,(R (R Z2563 u58 58) u178 178),Z3665⟩,⟨(R u21 Z1044 21),(R u37 Z1879 37),(R Z2776 u56 56),(R Z3961 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3984,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1081 21),(R u101 Z1933 101),(R u120 Z2842 120)⟩,⟨⟨Z300,Z4065,Z300,Z300⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2191 u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u92 (R u76 Z608 76) 92),Z1524,Z2398,Z3420⟩,⟨Z900,(R u101 (R u65 Z1698 65) 101),Z2630,Z3817⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4006,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1132 21),(R u101 Z1986 101),(R u120 Z2910 120)⟩,⟨⟨(R u65 Z437 65),Z4088,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 Z1375 92),(R u37 Z2287 37),Z3225⟩,⟨(R Z692 u142 142),Z1550,(R Z2433 u79 79),Z3519⟩,⟨Z945,(R Z1788 u36 36),(R u100 Z2676 100),Z3903⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4026,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1187,(R u120 Z2045 120),(R u121 Z2942 121)⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4127,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,(R u92 (R u76 Z1437 76) 92),Z2344,Z3293⟩,⟨Z781,Z1572,Z2485,Z3611⟩,⟨Z990,(R u100 Z1854 100),Z2700,Z3945⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4045,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1229,(R u121 (R u106 Z2096 106) 121),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨(R u76 Z541 76),Z4146,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1501,Z2371,Z3313⟩,⟨(R Z827 u79 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2579,Z3689⟩,⟨(R u21 Z1053 21),(R u101 Z1891 101),(R u120 Z2792 120),(R Z3965 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3988,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1104 85),(R u101 Z1938 101),(R u120 Z2887 120)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4071,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u92 Z1325 92),(R (R Z2196 u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z639 u5 5),Z1533,Z2406,Z3427⟩,⟨Z922,(R (R Z1734 u36 36) u42 42),Z2642,Z3824⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4012,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1142 21),(R u101 Z1997 101),(R u57 Z2925 57)⟩,⟨⟨Z459,Z4092,Z459,Z459⟩,(R u92 (R u76 Z1423 76) 92),(R u101 Z2311 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z718,Z1557,(R (R Z2456 u64 64) u176 176),Z3525⟩,⟨Z959,(R u100 Z1799 100),(R u120 Z2680 120),Z3909⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4031,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1196,(R u120 (R u100 Z2049 100) 120),(R u121 Z3026 121)⟩,⟨⟨(R u106 Z504 106),Z4132,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u92 Z1442 92),(R Z2354 u42 42),(R u120 Z3298 120)⟩,⟨Z791,Z1586,(R u57 Z2490 57),Z3639⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R u100 Z1866 100) u108 108),(R u37 (R u21 Z2720 21) 37),Z3951⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4050,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u57 Z1245 57),(R u121 Z2109 121),(R u57 Z3112 57)⟩,⟨⟨(R u76 Z548 76),Z4151,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1507,Z2375,Z3321⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2591 u122 122),Z3703⟩,⟨(R u85 Z1062 85),(R u101 Z1896 101),Z2797,(R Z3971 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3976 u79 79),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1069 85),(R u37 Z1906 37),(R Z2829 u56 56)⟩,⟨⟨Z247,Z4057,Z247,Z247⟩,(R u121 Z1268 121),(R (R u106 Z2168 106) u122 122),(R u121 Z3138 121)⟩,⟨⟨(R u76 Z593 76),Z4158,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1514,Z2386,Z3327⟩,⟨(R u85 (R u65 Z875 65) 85),Z1656,Z2606,Z3749⟩⟩,⟨⟨⟨Z35,Z3997,Z35,Z35⟩,(R u85 Z1109 85),(R u37 Z1960 37),(R u120 Z2899 120)⟩,⟨⟨Z405,Z4077,Z405,Z405⟩,Z1341,(R Z2220 u108 108),Z3204⟩,⟨(R Z669 u69 69),Z1542,Z2416,Z3491⟩,⟨Z932,(R u100 Z1754 100),Z2647,Z3896⟩⟩,⟨⟨⟨Z88,Z4017,Z88,Z88⟩,(R u85 Z1157 85),Z2011,(R u121 Z2935 121)⟩,⟨⟨(R u76 Z486 76),Z4099,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u92 (R u76 Z1430 76) 92),(R u101 Z2322 101),Z3259⟩,⟨Z734,Z1562,(R (R Z2461 u64 64) u176 176),Z3601⟩,⟨Z980,Z1810,(R u120 (R u100 Z2685 100) 120),Z3916⟩⟩,⟨⟨⟨Z141,Z4036,Z141,Z141⟩,(R u120 Z1217 120),(R u120 (R u100 Z2056 100) 120),(R u121 Z3037 121)⟩,⟨⟨Z528,Z4138,Z528,Z528⟩,(R u85 Z1475 85),(R u106 Z2362 106),(R u120 Z3304 120)⟩,⟨(R u76 Z815 76),(R Z1603 u79 79),Z2554,Z3651⟩,⟨Z1022,(R u37 Z1874 37),Z2753,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3981,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1077 21),(R u37 Z1911 37),(R u120 Z2839 120)⟩,⟨⟨Z293,Z4062,Z293,Z293⟩,Z1282,Z2177,Z3158⟩,⟨⟨(R u76 Z602 76),Z4165,(R u76 Z602 76),(R u76 Z602 76)⟩,Z1518,Z2390,Z3415⟩,⟨Z897,(R u37 (R u1 Z1677 1) 37),(R (R Z2616 u59 59) u179 179),Z3810⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4001,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1129,(R u37 Z1970 37),(R u120 Z2907 120)⟩,⟨⟨(R u1 Z420 1),Z4085,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2245 u12 12) u36 36) u42 42),(R Z3209 u122 122)⟩,⟨Z684,Z1546,(R Z2430 u79 79),Z3505⟩,⟨Z941,Z1782,Z2662,Z3900⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4021,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1168 85),(R u100 Z2042 100),(R u121 Z2939 121)⟩,⟨⟨(R u106 Z495 106),Z4124,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u92 (R u76 Z1434 76) 92),Z2333,Z3263⟩,⟨Z777,Z1569,(R Z2482 u108 108),Z3608⟩,⟨Z985,(R u100 Z1847 100),(R u120 (R u100 Z2690 100) 120),Z3942⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4042,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u120 Z1226 120),(R u57 Z2080 57),(R u121 Z3041 121)⟩,⟨⟨Z532,Z4142,Z532,Z532⟩,(R u85 Z1490 85),(R u106 Z2368 106),(R u120 Z3308 120)⟩,⟨(R u76 Z820 76),Z1614,(R (R Z2565 u58 58) u178 178),Z3666⟩,⟨(R u21 Z1045 21),(R u37 (R Z1888 u5 5) 37),(R Z2777 u56 56),(R Z3962 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3985,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1083 21),(R u101 Z1934 101),Z2849⟩,⟨⟨Z332,Z4066,Z332,Z332⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2193 u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R u76 Z613 76) u108 108),Z1529,Z2399,Z3422⟩,⟨Z901,(R u101 (R u65 Z1703 65) 101),Z2636,Z3820⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4007,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1133 21),(R u101 Z1987 101),(R u120 Z2911 120)⟩,⟨⟨(R u65 Z443 65),Z4089,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 Z1377 92),(R Z2299 u173 173),Z3226⟩,⟨Z701,Z1553,(R Z2434 u79 79),Z3521⟩,⟨Z946,(R u100 Z1796 100),Z2677,Z3904⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4027,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1188,Z2046,(R u121 Z2943 121)⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4128,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,(R u92 Z1438 92),Z2345,Z3294⟩,⟨Z785,Z1574,(R Z2486 u108 108),Z3613⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z1857 100),(R u37 (R u21 Z2710 21) 37),Z3946⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4047,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1235,(R u121 (R u106 Z2100 106) 121),Z3105⟩,⟨⟨(R u76 Z542 76),Z4147,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1503,(R u106 Z2372 106),Z3317⟩,⟨Z830,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2583,Z3690⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1892 101),(R u120 Z2793 120),(R Z3966 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3989,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1105 85),(R u101 Z1939 101),(R u120 Z2888 120)⟩,⟨⟨Z353,Z4072,Z353,Z353⟩,(R u92 Z1326 92),Z2214,Z3187⟩,⟨(R Z643 u5 5),Z1536,Z2409,Z3428⟩,⟨Z923,(R u106 (R u100 Z1749 100) 106),Z2643,Z3825⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4013,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1143 21),(R u101 Z1998 101),(R u57 Z2926 57)⟩,⟨⟨Z465,Z4093,Z465,Z465⟩,(R u92 (R u76 Z1426 76) 92),(R u101 Z2313 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z719,Z1558,(R Z2457 u176 176),Z3545⟩,⟨Z962,(R u100 Z1800 100),(R u100 Z2681 100),Z3910⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4032,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1199,(R u100 Z2050 100),(R u121 Z3027 121)⟩,⟨⟨(R u106 Z505 106),Z4133,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u21 Z1449 21),(R u106 Z2356 106),(R u120 Z3299 120)⟩,⟨Z792,Z1588,(R u121 Z2516 121),Z3641⟩,⟨Z1016,(R (R u100 Z1868 100) u108 108),(R u101 (R u85 Z2736 85) 101),Z3952⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4051,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u57 Z1248 57),(R u106 Z2161 106),(R u57 Z3117 57)⟩,⟨⟨Z554,Z4152,Z554,Z554⟩,Z1510,Z2379,Z3322⟩,⟨(R u21 (R u1 Z849 1) 21),(R u92 Z1637 92),(R Z2592 u122 122),Z3730⟩,⟨(R u85 Z1064 85),(R u101 Z1898 101),Z2804,(R Z3972 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3978 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1073 85),(R u37 Z1907 37),(R Z2830 u56 56)⟩,⟨⟨Z284,Z4058,Z284,Z284⟩,(R u121 Z1271 121),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u121 Z3143 121)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4159,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,Z1515,Z2387,Z3328⟩,⟨Z883,Z1659,Z2610,Z3752⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3998,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1111 85),(R u37 Z1961 37),(R u120 Z2903 120)⟩,⟨⟨Z406,Z4078,Z406,Z406⟩,Z1358,(R Z2221 u108 108),(R Z3205 u122 122)⟩,⟨(R (R Z670 u69 69) u79 79),Z1543,Z2420,Z3495⟩,⟨Z933,(R u106 Z1755 106),Z2649,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4018,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1158 85),Z2020,(R u121 Z2936 121)⟩,⟨⟨(R u76 Z488 76),Z4100,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u92 Z1431 92),Z2325,Z3260⟩,⟨(R Z745 u143 143),Z1563,Z2470,Z3602⟩,⟨Z982,Z1811,(R u120 Z2686 120),Z3917⟩⟩,⟨⟨⟨Z147,Z4037,Z147,Z147⟩,(R u120 Z1218 120),(R u120 Z2057 120),(R u121 Z3038 121)⟩,⟨⟨Z529,Z4139,Z529,Z529⟩,(R u85 Z1478 85),Z2365,(R u120 Z3305 120)⟩,⟨(R u76 Z816 76),Z1606,Z2560,Z3661⟩,⟨(R u92 Z1023 92),(R u37 Z1875 37),Z2770,Z3959⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3982,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1078 21),(R u37 Z1913 37),(R u120 Z2840 120)⟩,⟨⟨(R Z296 u69 69),Z4063,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1288,Z2179,Z3166⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4166,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,Z1519,Z2392,Z3417⟩,⟨Z898,(R u37 (R u1 Z1678 1) 37),(R (R Z2618 u59 59) u179 179),Z3814⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4002,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1130 21),(R u37 Z1972 37),(R u120 Z2908 120)⟩,⟨⟨(R u1 Z421 1),Z4086,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2278 37),(R Z3210 u122 122)⟩,⟨Z687,Z1547,(R Z2431 u79 79),Z3506⟩,⟨Z943,Z1785,(R u120 Z2674 120),Z3901⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4024,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1170 85),(R u120 (R u100 Z2043 100) 120),(R u121 Z2940 121)⟩,⟨⟨(R u76 Z496 76),Z4125,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u92 Z1435 92),Z2339,Z3291⟩,⟨Z779,Z1570,(R Z2483 u108 108),Z3609⟩,⟨Z988,(R u100 Z1848 100),(R u120 Z2691 120),Z3943⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4043,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u120 Z1227 120),(R Z2086 u42 42),Z3052⟩,⟨⟨(R Z533 u12 12),Z4143,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u85 Z1493 85),Z2369,Z3309⟩,⟨(R u76 Z821 76),Z1620,(R (R Z2566 u58 58) u178 178),Z3668⟩,⟨(R u21 Z1049 21),(R u101 Z1889 101),(R u120 Z2790 120),(R Z3963 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3986,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1085 21),(R u101 Z1936 101),Z2850⟩,⟨⟨Z333,Z4069,Z333,Z333⟩,(R (R Z1313 u58 58) u154 154),(R (R Z2194 u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z621,Z1530,Z2401,Z3424⟩,⟨Z903,(R u101 (R u65 Z1704 65) 101),Z2639,Z3821⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4008,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1140 21),(R u101 Z1995 101),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z450 65),Z4090,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1393,(R u101 Z2304 101),Z3231⟩,⟨Z708,Z1554,Z2435,Z3522⟩,⟨Z954,(R u100 Z1797 100),(R u120 Z2678 120),Z3905⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4028,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1190,(R u120 Z2047 120),(R u121 Z2944 121)⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z4130,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,(R u92 (R u76 Z1439 76) 92),Z2349,(R u120 Z3295 120)⟩,⟨Z786,Z1577,(R Z2487 u108 108),Z3635⟩,⟨(R (R Z1013 u28 28) u148 148),(R u100 Z1860 100),(R u37 (R u21 Z2716 21) 37),Z3947⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4048,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u57 Z1239 57),(R u121 Z2102 121),(R u57 Z3106 57)⟩,⟨⟨(R u76 Z546 76),Z4148,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1504,(R u106 Z2373 106),Z3318⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1630 u64 64) u160 160),(R Z2588 u122 122),Z3692⟩,⟨(R u85 Z1060 85),(R u101 Z1894 101),(R u120 Z2794 120),(R Z3967 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3990,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1106 85),Z1957,(R u120 Z2891 120)⟩,⟨⟨Z401,Z4073,Z401,Z401⟩,(R u92 Z1328 92),(R Z2217 u108 108),Z3193⟩,⟨Z651,Z1539,Z2411,Z3445⟩,⟨Z927,(R u100 Z1750 100),Z2644,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4014,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1144 21),(R u101 Z1999 101),(R u57 Z2927 57)⟩,⟨⟨Z476,Z4094,Z476,Z476⟩,(R u92 Z1427 92),(R u101 Z2316 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z720,Z1559,(R (R Z2458 u64 64) u176 176),Z3546⟩,⟨Z969,(R u100 Z1801 100),Z2682,Z3911⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4033,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1205 u56 56),(R u120 Z2051 120),(R u121 Z3028 121)⟩,⟨⟨Z512,Z4134,Z512,Z512⟩,(R u21 Z1458 21),Z2358,Z3300⟩,⟨Z793,Z1592,Z2537,Z3644⟩,⟨Z1018,(R (R u100 Z1869 100) u108 108),(R u101 (R u85 Z2742 85) 101),Z3953⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4052,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u57 Z1251 57),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u57 Z3118 57)⟩,⟨⟨Z558,Z4153,Z558,Z558⟩,Z1511,Z2382,Z3323⟩,⟨(R u85 (R u65 Z862 65) 85),(R u92 Z1643 92),(R Z2593 u122 122),Z3742⟩,⟨(R u85 Z1065 85),(R u101 Z1901 101),Z2806,(R Z3973 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
