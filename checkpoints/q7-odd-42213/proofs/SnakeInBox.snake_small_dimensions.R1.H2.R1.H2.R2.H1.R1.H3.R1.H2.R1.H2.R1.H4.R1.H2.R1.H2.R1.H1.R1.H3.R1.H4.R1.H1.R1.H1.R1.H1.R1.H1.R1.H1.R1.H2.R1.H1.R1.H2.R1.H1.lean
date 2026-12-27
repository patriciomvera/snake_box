import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2755836 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1148555360443678910) (lf 57349) (lf 57349)) (node (lf 14966841495) (lf 17046986878) (lf 14966841495) (lf 14966841495)) (lf 35738221977645) (lf 136904298930329)) (node (node (lf 110511187370119) (lf 3195179) (lf 110511187370119) (lf 110511187370119)) (node (lf 1368103) (lf 15436677222) (lf 1368103) (lf 1368103)) (lf 35738356260897) (lf 53332690001999)) (node (node (lf 46731190509587) (lf 3408215) (lf 46731190509587) (lf 46731190509587)) (lf 4228243495) (lf 745549) (lf 1612349146651181126)) (node (node (lf 18143619768329) (lf 85771570872336) (lf 18143619768329) (lf 18143619768329)) (lf 846776247694688404) (lf 123709085524113) (lf 1666398938913718322))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 53330676293649) (lf 13087703092) (lf 53330676293649) (lf 53330676293649)) (lf 139100906021045) (lf 14967087323)) (node (node (lf 86321394720901) (lf 3506485) (lf 86321394720901) (lf 86321394720901)) (node (lf 8486285992611741450374) (lf 15772336214) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 869299194305118368) (lf 17114603743)) (node (node (lf 99516071190675) (lf 3490145) (lf 99516071190675) (lf 99516071190675)) (lf 26941189333009) (lf 7315497029) (lf 2040009)) (node (node (lf 7969822186296669536392) (lf 98966247473176) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9076626847213796245654) (lf 8043744303020015894674) (lf 17114783927))) (node (node (node (lf 13221798021) (lf 3522833) (lf 13221798021) (lf 13221798021)) (node (lf 123705863938193) (lf 138550679928886) (lf 123705863938193) (lf 123705863938193)) (lf 9298010295745849426076) (lf 68725987057741)) (node (node (lf 13892706439) (lf 3408193) (lf 13892706439) (lf 13892706439)) (node (lf 876591) (lf 138553901154406) (lf 876591) (lf 876591)) (lf 11953940561512599404548) (lf 1585320401323032608)) (node (node (lf 7822122132367603810436) (lf 3178861) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879686289) (lf 7449747535) (lf 13429788191944845393964)) (node (node (lf 1286173) (lf 98966515908636) (lf 1286173) (lf 1286173)) (lf 101716973658265) (lf 1761367) (lf 16980599003))) (node (node (node (lf 13356032135) (lf 3277083) (lf 13356032135) (lf 13356032135)) (node (lf 55528357437477) (lf 1638595) (lf 55528357437477) (lf 55528357437477)) (lf 106115691372719) (lf 123709890928845)) (node (node (lf 7674638256168252833928) (lf 3244363) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094009357) (lf 118211393167559) (lf 59930162520133)) (node (node (lf 10268893319) (lf 3187075) (lf 10268893319) (lf 10268893319)) (lf 12282388627) (lf 53331750395921) (lf 17114718383)) (node (node (lf 8117414157133615939732) (lf 12080930868) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228341787) (lf 119311441764553) (lf 139104127525053)))) (node (node (node (node (lf 9518817198302440767492) (lf 9408965512754617893054) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 999903581619568782) (lf 13087604776) (lf 999903581619568782) (lf 999903581619568782)) (lf 68723839311917) (lf 9150593986187843240088)) (node (node (lf 92919001325701) (lf 3326251) (lf 92919001325701) (lf 92919001325701)) (node (lf 30239321546759) (lf 16913072252) (lf 30239321546759) (lf 30239321546759)) (lf 1441187619047702576) (lf 69825364418639)) (node (node (lf 46731190542357) (lf 3539287) (lf 46731190542357) (lf 46731190542357)) (lf 11879702695) (lf 1679555) (lf 16040911047)) (node (node (lf 1261021641035644936) (lf 13087408144) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 30239992635415) (lf 5839167571) (lf 2056419))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 12953329821) (lf 12080472116) (lf 12953329821) (lf 12953329821)) (lf 139101174472885) (lf 14967070875)) (node (node (lf 112711552868493) (lf 3424567) (lf 112711552868493) (lf 112711552868493)) (node (lf 22542605918217) (lf 15033262176) (lf 22542605918217) (lf 22542605918217)) (lf 565315) (lf 140202699579599)) (node (node (lf 117110136283283) (lf 3375461) (lf 117110136283283) (lf 117110136283283)) (lf 35737416605713) (lf 14027432133) (lf 893035)) (node (node (lf 1270046982634954770) (lf 13423018008) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 101717107974313) (lf 1531274456545771540) (lf 16712130745))) (node (node (node (lf 1543626759) (lf 3277077) (lf 1543626759) (lf 1543626759)) (node (lf 123708011454617) (lf 13423345728) (lf 123708011454617) (lf 123708011454617)) (lf 69823350956091) (lf 51132995575837)) (node (node (lf 26939175837705) (lf 3522881) (lf 26939175837705) (lf 26939175837705)) (node (lf 1532077) (lf 16912449643) (lf 1532077) (lf 1532077)) (lf 125908377215173) (lf 123710025179297)) (node (node (lf 47830433718291) (lf 3244399) (lf 47830433718291) (lf 47830433718291)) (lf 7084346957107568115856) (lf 7449731087) (lf 16980484269)) (node (node (lf 85837127537679366701088780) (lf 13087506460) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 136902151184537) (lf 1540278906820018198) (lf 9372081034554964132026))) (node (node (node (lf 22541129293831) (lf 3522845) (lf 22541129293831) (lf 22541129293831)) (node (lf 55528894341157) (lf 15033172035) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117039) (lf 123709890863261)) (node (node (lf 5570224147) (lf 3178833) (lf 5570224147) (lf 5570224147)) (lf 12685025453) (lf 127007083520135) (lf 1603340847750594596)) (node (node (lf 118207768879239) (lf 3416479) (lf 118207768879239) (lf 118207768879239)) (lf 33538661834789) (lf 14027448521) (lf 1958125)) (node (node (lf 10805764239) (lf 1638435) (lf 10805764239) (lf 10805764239)) (lf 12685107379) (lf 136904298930391) (lf 1139548160517701820)))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 1597573) (lf 1597573)) (node (lf 35736342732825) (lf 123156577386536) (lf 35736342732825) (lf 35736342732825)) (lf 68723570810909) (lf 6376104027)) (node (node (lf 110512261177481) (lf 3309873) (lf 110512261177481) (lf 110512261177481)) (node (lf 56628540137479) (lf 125358553464916) (lf 56628540137479) (lf 56628540137479)) (lf 1441187618913386528) (lf 123710025195735)) (node (node (lf 29139004465157) (lf 3342685) (lf 29139004465157) (lf 29139004465157)) (lf 11745419407) (lf 1794243) (lf 2040039)) (node (node (lf 119307817394327) (lf 126453501706256) (lf 119307817394327) (lf 119307817394327)) (lf 1396146124410372118) (lf 5839151123) (lf 1728691))) (node (node (node (lf 10000343173) (lf 3244301) (lf 10000343173) (lf 10000343173)) (node (lf 15100813465) (lf 13087719478) (lf 15100813465) (lf 15100813465)) (lf 103915996946589) (lf 68725987057755)) (node (node (lf 1216014781417381894) (lf 3391803) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 1333091880732508196) (lf 126459138850916) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 1614019) (lf 9371954918371161194702)) (node (node (lf 99516071190661) (lf 3506533) (lf 99516071190661) (lf 99516071190661)) (lf 106114751783081) (lf 15906480325) (lf 1941739)) (node (node (lf 10537361555) (lf 125354526933016) (lf 10537361555) (lf 10537361555)) (lf 106115288719513) (lf 119311307530389) (lf 2056315))) (node (node (node (lf 10134560903) (lf 3293463) (lf 10134560903) (lf 10134560903)) (node (lf 417827) (lf 125357211287616) (lf 417827) (lf 417827)) (lf 69823216705591) (lf 105181121531399715726917660)) (node (node (lf 82208726765350394861289480) (lf 3260741) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1053944579064430754) (lf 17047683198) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 125908377182341) (lf 1013431976714764448)) (node (node (lf 47832446984211) (lf 3482023) (lf 47832446984211) (lf 47832446984211)) (lf 3557187603) (lf 14966972615) (lf 1957999)) (node (node (lf 121506572230805) (lf 123155772080156) (lf 121506572230805) (lf 121506572230805)) (lf 9150418326558640242840) (lf 122609976533143) (lf 68726792364093))) (node (node (node (lf 22541666164741) (lf 3309863) (lf 22541666164741) (lf 22541666164741)) (node (lf 99517145063557) (lf 2031683) (lf 99517145063557) (lf 99517145063557)) (lf 17114325179) (lf 139103053717661)) (node (node (lf 12013707411) (lf 3342673) (lf 12013707411) (lf 12013707411)) (lf 15906218149) (lf 7896134315035445444742) (lf 15906676933)) (node (node (lf 118209782145171) (lf 3539325) (lf 118209782145171) (lf 118209782145171)) (lf 1387141674136125476) (lf 14027448465) (lf 1941681)) (node (node (lf 14966595727) (lf 15033720928) (lf 14966595727) (lf 14966595727)) (lf 9224227824150620029082) (lf 123709622493385) (lf 69826438225983)))) (node (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 53330676293661) (lf 16644374568) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187765) (lf 6376087635)) (node (node (lf 1155085) (lf 3375413) (lf 1155085) (lf 1155085)) (node (lf 127005875314855) (lf 16644735060) (lf 127005875314855) (lf 127005875314855)) (lf 106115557171377) (lf 140202833862871)) (node (node (lf 83417800140907063963435012) (lf 3342687) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040452239) (lf 6241787981) (lf 2040037)) (node (node (lf 119309428007049) (lf 138548129792016) (lf 119309428007049) (lf 119309428007049)) (lf 101717107859607) (lf 14295916691) (lf 16712130775))) (node (node (node (lf 11074117765) (lf 3326223) (lf 11074117765) (lf 11074117765)) (node (lf 88521223381137) (lf 125356540198966) (lf 88521223381137) (lf 88521223381137)) (lf 7084401006900703232156) (lf 68725718605853)) (node (node (lf 11745239183) (lf 3211583) (lf 11745239183) (lf 11745239183)) (node (lf 12416524453) (lf 138553766936676) (lf 12416524453) (lf 12416524453)) (lf 1613893) (lf 1585320401457348688)) (node (node (lf 117108525670533) (lf 3424615) (lf 117108525670533) (lf 117108525670533)) (lf 106114751766697) (lf 8707854109071898083468) (lf 1941613)) (node (node (lf 12550627475) (lf 138548666662936) (lf 12550627475) (lf 12550627475)) (lf 136901614297241) (lf 990910679573217428) (lf 8523833435))) (node (node (node (lf 11208351879) (lf 3473689) (lf 11208351879) (lf 11208351879)) (node (lf 1466531) (lf 16644571200) (lf 1466531) (lf 1466531)) (lf 11732696719070832541742) (lf 123709890977949)) (node (node (lf 7674566190327676371080) (lf 3293511) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288702989) (lf 56630687948871) (lf 6913040483)) (node (node (lf 10256777044238822162438) (lf 3506547) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 12282405043) (lf 14966972559) (lf 13503584176538449985582)) (node (node (lf 103914386137229) (lf 16644276252) (lf 103914386137229) (lf 103914386137229)) (lf 4228358203) (lf 9076770979996205891734) (lf 14020088513050138345532))) (node (node (node (lf 84122371432583) (lf 3457321) (lf 84122371432583) (lf 84122371432583)) (node (lf 6641602578041397330052) (lf 14228717652) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17114325167) (lf 9298154428528259072156)) (node (node (lf 15944596496403) (lf 3473749) (lf 15944596496403) (lf 15944596496403)) (lf 1433647) (lf 14564270277) (lf 1062975421309026468)) (node (node (lf 118209782145159) (lf 3441023) (lf 118209782145159) (lf 118209782145159)) (lf 103916265447573) (lf 15101206733) (lf 1007667)) (node (node (lf 14966546583) (lf 1925283) (lf 14966546583) (lf 14966546583)) (lf 68723839311931) (lf 119311307448473) (lf 1720444884026638398))))) (node (node (node (node (node (lf 155653) (lf 1148555360443547838) (lf 155653) (lf 155653)) (node (lf 855771900466610318) (lf 98967321215016) (lf 855771900466610318) (lf 855771900466610318)) (lf 35738221977629) (lf 136903761928345)) (node (node (lf 84122371432581) (lf 3244331) (lf 84122371432581) (lf 84122371432581)) (node (lf 30239724216359) (lf 1638507) (lf 30239724216359) (lf 30239724216359)) (lf 35738356162593) (lf 69825498701911)) (node (node (lf 46732801122323) (lf 3424599) (lf 46732801122323) (lf 46732801122323)) (lf 7449468967) (lf 745551) (lf 1612349146651181094)) (node (node (lf 10330320810210796666888) (lf 10939924496) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 846777897163456660) (lf 14027399313) (lf 2056439))) (node (node (node (lf 2483101701) (lf 3457285) (lf 2483101701) (lf 2483101701)) (node (lf 10625612834976674545680) (lf 13423247412) (lf 10625612834976674545680) (lf 10625612834976674545680)) (lf 139100906021021) (lf 16846135515)) (node (node (lf 95117487743109) (lf 3522869) (lf 95117487743109) (lf 95117487743109)) (node (lf 8486322021408760414342) (lf 16644751446) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 869299194305052832) (lf 140202699612375)) (node (node (lf 117108257235091) (lf 3514795) (lf 117108257235091) (lf 117108257235091)) (lf 35737416622097) (lf 5167947789) (lf 2039977)) (node (node (lf 7969822190145161576584) (lf 100065759117336) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9076653869361651826838) (lf 1744981) (lf 16577781975))) (node (node (node (lf 1105927) (lf 3358995) (lf 1105927) (lf 1105927)) (node (lf 123708011454621) (lf 139650191573046) (lf 123708011454621) (lf 123708011454621)) (lf 9298023808193998979228) (lf 53332555702301)) (node (node (lf 13892968591) (lf 3440961) (lf 13892968591) (lf 13892968591)) (node (lf 876603) (lf 139653412798566) (lf 876603) (lf 876603)) (lf 117111747322053) (lf 123710025212121)) (node (node (lf 7822230220957683957892) (lf 3309933) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12953460905) (lf 6375989319) (lf 16980484325)) (node (node (lf 51131384569883) (lf 100066027552796) (lf 51131384569883) (lf 51131384569883)) (lf 136901614280857) (lf 52232641372183) (lf 16980598971))) (node (node (node (lf 7305658333200028598407) (lf 3293467) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 29139809902597) (lf 14227767363) (lf 29139809902597) (lf 29139809902597)) (lf 12953575607) (lf 139103322218709)) (node (node (lf 1204243) (lf 3260747) (lf 1204243) (lf 1204243)) (lf 7315365933) (lf 113812943986823) (lf 55531981545509)) (node (node (lf 12282175639) (lf 3219847) (lf 12282175639) (lf 12282175639)) (lf 12550824083) (lf 1513262256791076940) (lf 16040714415)) (node (node (lf 8117414157133615939724) (lf 12215148598) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 8254906427) (lf 136903762043093) (lf 139105000063196)))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 1106053) (lf 1106053)) (node (lf 999903581619536014) (lf 13423149096) (lf 999903581619536014) (lf 999903581619536014)) (lf 68723839311901) (lf 9150562459341049888920)) (node (node (lf 110511187370117) (lf 3359023) (lf 110511187370117) (lf 110511187370117)) (node (lf 56628540153895) (lf 17047289982) (lf 56628540153895) (lf 56628540153895)) (lf 1441187619047702560) (lf 12913153249393756520526)) (node (node (lf 29138736029701) (lf 3359067) (lf 29138736029701) (lf 29138736029701)) (lf 12819243183) (lf 1794253) (lf 1892581)) (node (node (lf 1261025489527685128) (lf 13422952464) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 34638307581975) (lf 6107603027) (lf 2056403))) (node (node (node (lf 4630814725) (lf 3178761) (lf 4630814725) (lf 4630814725)) (node (lf 15100813469) (lf 16644472884) (lf 15100813469) (lf 15100813469)) (lf 106115557073053) (lf 9224371956933029675162)) (node (node (lf 112710479093893) (lf 3473719) (lf 112710479093893) (lf 112710479093893)) (node (lf 26940786663433) (lf 16644833376) (lf 26940786663433) (lf 26940786663433)) (lf 581699) (lf 14967038159)) (node (node (lf 86321931657349) (lf 3391845) (lf 86321931657349) (lf 86321931657349)) (lf 35737416572945) (lf 14832771277) (lf 909419)) (node (node (lf 1270064574820999186) (lf 116558433779736) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 101717107974297) (lf 1531270608053633044) (lf 136905775325369))) (node (node (node (lf 2617434119) (lf 3211543) (lf 2617434119) (lf 2617434119)) (node (lf 123708011454609) (lf 116561118134336) (lf 123708011454609) (lf 123708011454609)) (lf 35738356211759) (lf 68725718556701)) (node (node (lf 44533509398541) (lf 3547567) (lf 44533509398541) (lf 44533509398541)) (node (lf 1433763) (lf 17046683755) (lf 1433763) (lf 1433763)) (lf 117111478853765) (lf 123709890961569)) (node (node (lf 30238247673863) (lf 3285391) (lf 30238247673863) (lf 30238247673863)) (lf 1466419) (lf 14027448519) (lf 15906480301)) (node (node (lf 85837127663781805736280084) (lf 13423050780) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614182553) (lf 1540282755446259734) (lf 2072701))) (node (node (node (lf 22541666164743) (lf 3293473) (lf 22541666164743) (lf 22541666164743)) (node (lf 55528894275589) (lf 15033983072) (lf 55528894275589) (lf 55528894275589)) (lf 17114341567) (lf 139103322218653)) (node (node (lf 82814444134824463330082835) (lf 3211601) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 15906250925) (lf 127008023109831) (lf 1603336999258325028)) (node (node (lf 118209782161559) (lf 3441021) (lf 118209782161559) (lf 118209782161559)) (lf 33538661834773) (lf 114912858284177) (lf 16040960177)) (node (node (lf 12819112087) (lf 1638563) (lf 12819112087) (lf 12819112087)) (lf 12685107355) (lf 123709622509721) (lf 139104060407996)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 53328528777241) (lf 125355600674856) (lf 53328528777241) (lf 53328528777241)) (lf 68723570745373) (lf 6241869907)) (node (node (lf 110512261243017) (lf 3227955) (lf 110512261243017) (lf 110512261243017)) (node (lf 88859811084653856798556166) (lf 126458065109076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691421873) (lf 140202833862875)) (node (node (lf 46731190509573) (lf 3211615) (lf 46731190509573) (lf 46731190509573)) (lf 16040452263) (lf 1053962173398220994) (lf 1892553)) (node (node (lf 101715631349909) (lf 9664552976) (lf 101715631349909) (lf 101715631349909)) (lf 1396149973036613654) (lf 6107586579) (lf 1126035161941164210))) (node (node (node (lf 11074084997) (lf 3293453) (lf 11074084997) (lf 11074084997)) (node (lf 12953329809) (lf 13423263798) (lf 12953329809) (lf 12953329809)) (lf 139100905971885) (lf 53332555816989)) (node (node (lf 1216014783430647814) (lf 3522875) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1333088032240467976) (lf 15301697636) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 1630403) (lf 1843297)) (node (node (lf 117108257235077) (lf 3539301) (lf 117108257235077) (lf 117108257235077)) (lf 106114751783057) (lf 13758931085) (lf 1958123)) (node (node (lf 12550643867) (lf 126454038577176) (lf 12550643867) (lf 12550643867)) (lf 136902151184567) (lf 121510599237781) (lf 8523849851))) (node (node (node (lf 11208302727) (lf 3375385) (lf 11208302727) (lf 11208302727)) (node (lf 811043) (lf 126456722931776) (lf 811043) (lf 811043)) (lf 69823216672815) (lf 105181121517887267174711324)) (node (node (lf 82209907429036952849072136) (lf 3293509) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1417261) (lf 139654889193596) (lf 1417261) (lf 1417261)) (lf 8412634141899923931268) (lf 1013431976714698912)) (node (node (lf 47832446984199) (lf 3359091) (lf 47832446984199) (lf 47832446984199)) (lf 3959873587) (lf 16040714439) (lf 69826438291535)) (node (node (lf 103914386186381) (lf 125354795368476) (lf 103914386186381) (lf 103914386186381)) (lf 9150449853405433495704) (lf 9076798002144061571270) (lf 1711436586065690716))) (node (node (node (lf 22541666230281) (lf 3375401) (lf 22541666230281) (lf 22541666230281)) (node (lf 99517413499013) (lf 2031811) (lf 99517413499013) (lf 99517413499013)) (lf 12819292335) (lf 139103053652125)) (node (node (lf 14161191059) (lf 3375445) (lf 14161191059) (lf 14161191059)) (lf 12684992653) (lf 8486430125394151096454) (lf 15906676901)) (node (node (lf 12282159239) (lf 3359103) (lf 12282159239) (lf 12282159239)) (lf 1387141674136125460) (lf 123709085556937) (lf 130857723101360)) (node (node (lf 14966841505) (lf 15302156388) (lf 14966841505) (lf 14966841505)) (lf 1548349) (lf 136904298930389) (lf 1720444884832075870)))) (node (node (node (node (lf 873787397950718084) (lf 3326211) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 35736342700049) (lf 139649252048936) (lf 35736342700049) (lf 35736342700049)) (lf 106115557187741) (lf 8255168603)) (node (node (lf 24740957921293) (lf 3391797) (lf 24740957921293) (lf 24740957921293)) (node (lf 100617059360903) (lf 138552693194836) (lf 100617059360903) (lf 100617059360903)) (lf 106115557171361) (lf 15101321431)) (node (node (lf 83418980732527781374738436) (lf 3375457) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8781505959783715618958) (lf 7315529805) (lf 1876169)) (node (node (lf 6789122479188201341064) (lf 85772107743256) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 7010591510958326464662) (lf 14698602707) (lf 16712130743))) (node (node (node (lf 13221601413) (lf 3440913) (lf 13221601413) (lf 13221601413)) (node (lf 106113677893785) (lf 126456051843126) (lf 106113677893785) (lf 106113677893785)) (lf 9298023808194401697964) (lf 53332555767885)) (node (node (lf 13892722831) (lf 3277119) (lf 13892722831) (lf 13892722831)) (node (lf 6789194545579406164104) (lf 139653278580836) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042086981) (lf 12986944728738600452128)) (node (node (lf 117110136348821) (lf 3457383) (lf 117110136348821) (lf 117110136348821)) (lf 97318390276241) (lf 1695823) (lf 68726792429645)) (node (node (lf 14698111123) (lf 139648178307096) (lf 14698111123) (lf 14698111123)) (lf 106115288703145) (lf 972894631594852500) (lf 8523833403))) (node (node (node (lf 13355835527) (lf 3490073) (lf 13355835527) (lf 13355835527)) (node (lf 1859747) (lf 138551351017536) (lf 1859747) (lf 1859747)) (lf 106115691405495) (lf 139103053766869)) (node (node (lf 7674638247921714299016) (lf 3342663) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7315267629) (lf 56630687883271) (lf 106993846205060452603936802)) (node (node (lf 10268893331) (lf 3539315) (lf 10268893331) (lf 10268893331)) (lf 12550840499) (lf 8781650092566125265038) (lf 17114718439)) (node (node (lf 121506572181645) (lf 138548935098396) (lf 121506572181645) (lf 121506572181645)) (lf 4094124083) (lf 9076798002144061472918) (lf 1711436585126035516))) (node (node (node (lf 92918464454791) (lf 3506473) (lf 92918464454791) (lf 92918464454791)) (node (lf 8412490009117514285188) (lf 14362935382) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9371810785588751548590) (lf 1826911)) (node (node (lf 29138736029715) (lf 3490133) (lf 29138736029715) (lf 29138736029715)) (lf 3288719399) (lf 119310502109321) (lf 1892455)) (node (node (lf 1253401) (lf 3506559) (lf 1253401) (lf 1253401)) (lf 846777897163571364) (lf 123709085556881) (lf 811091)) (node (node (lf 12819062927) (lf 2031651) (lf 12819062927) (lf 12819062927)) (lf 33539064504349) (lf 136903762026649) (lf 14093884496544365527102))))) (node (node (node (node (node (lf 548869) (lf 1148555359906676926) (lf 548869) (lf 548869)) (node (lf 999887088542466190) (lf 100066832859176) (lf 999887088542466190) (lf 999887088542466190)) (lf 68723839311925) (lf 9150593986187843240136)) (node (node (lf 92918464454789) (lf 3260715) (lf 92918464454789) (lf 92918464454789)) (node (lf 25841275035655) (lf 1925320) (lf 25841275035655) (lf 25841275035655)) (lf 35738221944865) (lf 69825498701903)) (node (node (lf 15944596496389) (lf 3473751) (lf 15944596496389) (lf 15944596496389)) (lf 7449600047) (lf 12175328519692063703106) (lf 1612345298024710182)) (node (node (lf 10330320810210796666888) (lf 100065222246416) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1499191) (lf 15101206673) (lf 2023635))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 10805813401) (lf 116560312827956) (lf 10805813401) (lf 10805813401)) (lf 106115557138605) (lf 14832853147)) (node (node (lf 95118293082253) (lf 3359031) (lf 95118293082253) (lf 95118293082253)) (node (lf 1384489) (lf 125359358771296) (lf 1384489) (lf 1384489)) (lf 869299194036617376) (lf 14967070935)) (node (node (lf 99516339626131) (lf 3539297) (lf 99516339626131) (lf 99516339626131)) (lf 35737416605737) (lf 7315628109) (lf 1646761)) (node (node (lf 7969822190145161560200) (lf 105563317338136) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9076653868811560468630) (lf 51132995510293) (lf 16577781943))) (node (node (node (lf 1543577607) (lf 3391763) (lf 1543577607) (lf 1543577607)) (node (lf 106113677861009) (lf 12885450816) (lf 106113677861009) (lf 106113677861009)) (lf 1564735) (lf 68725987057693)) (node (node (lf 927837190414786694) (lf 3473729) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 10994736881380318609442) (lf 2031723) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 125907840344261) (lf 123710025212113)) (node (node (lf 1237015) (lf 3342701) (lf 1237015) (lf 1237015)) (lf 11879653521) (lf 7449731143) (lf 15906676941)) (node (node (lf 33537319477269) (lf 105563585773596) (lf 33537319477269) (lf 33537319477269)) (lf 106115288604825) (lf 1540282755446358086) (lf 17114816731))) (node (node (node (lf 1122313) (lf 3440925) (lf 1122313) (lf 1122313)) (node (lf 55528894308389) (lf 14228676692) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117047) (lf 123709890928797)) (node (node (lf 1543675923) (lf 3293515) (lf 1543675923) (lf 1543675923)) (lf 7315234829) (lf 127008023060679) (lf 59930162274341)) (node (node (lf 14429659287) (lf 3375485) (lf 14429659287) (lf 14429659287)) (lf 6863008549520194945170) (lf 1513254010252525584) (lf 140203773452463)) (node (node (lf 8117414157133615890572) (lf 12886237248) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 94905178124558541550665754) (lf 119311441764505) (lf 139105000063164)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 1318945) (lf 116559507521576) (lf 1318945) (lf 1318945)) (lf 33538661785629) (lf 9150593986187843141784)) (node (node (lf 92919001391241) (lf 3178801) (lf 92919001391241) (lf 92919001391241)) (node (lf 56627600613383) (lf 117661971955796) (lf 56627600613383) (lf 56627600613383)) (lf 11806208975238779502624) (lf 12913288357932669026382)) (node (node (lf 46730922074117) (lf 3178845) (lf 46730922074117) (lf 46730922074117)) (lf 16040468655) (lf 1695939) (lf 16711999717)) (node (node (lf 1261025489527668744) (lf 123154966773776) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1396149973036711974) (lf 5704933395) (lf 2056371))) (node (node (node (lf 78582687194285503361908741) (lf 3326217) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 10805780625) (lf 139650057355316) (lf 10805780625) (lf 10805780625)) (lf 139101174472877) (lf 1810525)) (node (node (lf 112711552966797) (lf 3506487) (lf 112711552966797) (lf 112711552966797)) (node (lf 26940786647049) (lf 138553498501216) (lf 26940786647049) (lf 26940786647049)) (lf 680003) (lf 17114587351)) (node (node (lf 99516339658901) (lf 3424613) (lf 99516339658901) (lf 99516339658901)) (lf 11215841098488869093392) (lf 15906513101) (lf 876643)) (node (node (lf 1270064576834273307) (lf 117657945423896) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 136901614297269) (lf 12544200348022960848916) (lf 16711884985))) (node (node (node (lf 4764917767) (lf 3227927) (lf 4764917767) (lf 4764917767)) (node (lf 303139) (lf 117660629778496) (lf 303139) (lf 303139)) (lf 69823350956087) (lf 68725718491165)) (node (node (lf 44532435656713) (lf 3178821) (lf 44532435656713) (lf 44532435656713)) (node (lf 1532079) (lf 17047576702) (lf 1532079) (lf 1532079)) (lf 125908377247941) (lf 1013431976714764496)) (node (node (lf 47830433718279) (lf 3309935) (lf 47830433718279) (lf 47830433718279)) (lf 3691421747) (lf 14966989007) (lf 139104127590605)) (node (node (lf 85837127663781805736280076) (lf 116558702215196) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 7084382990303170461848) (lf 122610110882003) (lf 68727732019293))) (node (node (node (lf 13745036271621) (lf 3178789) (lf 13745036271621) (lf 13745036271621)) (node (lf 88255274378863047984037892) (lf 15301640259) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12819325111) (lf 139103053717709)) (node (node (lf 10134659219) (lf 3244369) (lf 10134659219) (lf 10134659219)) (lf 12684992677) (lf 118211393151111) (lf 13134568224772871192612)) (node (node (lf 12282159251) (lf 3473789) (lf 12282159251) (lf 12282159251)) (lf 33538661720085) (lf 15101206735) (lf 1958065)) (node (node (lf 14966595735) (lf 14228414548) (lf 14966595735) (lf 14966595735)) (lf 12819325083) (lf 119311441666201) (lf 2089087)))) (node (node (node (node (lf 1597575) (lf 3260675) (lf 1597575) (lf 1597575)) (node (lf 35736342732817) (lf 126455112319016) (lf 35736342732817) (lf 35736342732817)) (lf 95507501207548606221221916) (lf 8255152219)) (node (node (lf 7379454313395251101828) (lf 3277107) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100617059377319) (lf 14227955796) (lf 100617059377319) (lf 100617059377319)) (lf 106115691421857) (lf 15101321435)) (node (node (lf 46732801187861) (lf 3293535) (lf 46732801187861) (lf 46732801187861)) (lf 12819226767) (lf 1679437) (lf 1892521)) (node (node (lf 119307817394325) (lf 15771762704) (lf 119307817394325) (lf 119307817394325)) (lf 11437260579116744491030) (lf 14430150867) (lf 17114800375))) (node (node (node (lf 13221568645) (lf 3326221) (lf 13221568645) (lf 13221568645)) (node (lf 15100813457) (lf 116560447045686) (lf 15100813457) (lf 15100813457)) (lf 139100905971869) (lf 68725718605909)) (node (node (lf 9731956871) (lf 3178813) (lf 9731956871) (lf 9731956871)) (node (lf 1333091880732508168) (lf 15772450916) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 1728707) (lf 53332690051153)) (node (node (lf 117110136316053) (lf 3359079) (lf 117110136316053) (lf 117110136316053)) (lf 12953460911) (lf 15906611405) (lf 1925347)) (node (node (lf 14698127515) (lf 10201423896) (lf 14698127515) (lf 14698127515)) (lf 101717107875993) (lf 121510330671253) (lf 8389615707))) (node (node (node (lf 13355786375) (lf 3408153) (lf 13355786375) (lf 13355786375)) (node (lf 1351843) (lf 12885778496) (lf 1351843) (lf 1351843)) (lf 11732417495893935570990) (lf 123709890978005)) (node (node (lf 82209907429036952849055752) (lf 3342661) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3288703013) (lf 8412670172895966150788) (lf 1013431976446263456)) (node (node (lf 10256632912558071889926) (lf 3391859) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 3691405331) (lf 13893165199) (lf 69826438291503)) (node (node (lf 121506572230797) (lf 126454307012636) (lf 121506572230797) (lf 121506572230797)) (lf 9150449853405299277976) (lf 8191327264458147414166) (lf 1711436586065690684))) (node (node (node (lf 9739988966106397196292) (lf 3408169) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229502117) (lf 17046683715) (lf 125906229502117) (lf 125906229502117)) (lf 140200551833775) (lf 8265136760400524181660)) (node (node (lf 7748434236364146507923) (lf 3391829) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906349229) (lf 8486466157489704943750) (lf 15369543845)) (node (node (lf 14429642887) (lf 3383707) (lf 14429642887) (lf 14429642887)) (lf 1387137825643986964) (lf 14027432137) (lf 1007715)) (node (node (lf 10403111055) (lf 15436374118) (lf 10403111055) (lf 10403111055)) (lf 35738222026805) (lf 123709622493337) (lf 1720444884832075838)))) (node (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 53328528744465) (lf 100067638165556) (lf 53328528744465) (lf 53328528744465)) (lf 139101174472891) (lf 6376087579)) (node (node (lf 9887797121270329483268) (lf 3424565) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 127005875364007) (lf 139652204838996) (lf 127005875364007) (lf 127005875364007)) (lf 7121298999747529801888) (lf 140202833862863)) (node (node (lf 83418980840616371454885892) (lf 3408225) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1450033) (lf 5436448781) (lf 1876137)) (node (node (lf 7969714099905612644488) (lf 10939990040) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9076653869361651925158) (lf 14430134419) (lf 17114783975))) (node (node (node (lf 11074183301) (lf 3457297) (lf 11074183301) (lf 11074183301)) (node (lf 123705863938201) (lf 12214689846) (lf 123705863938201) (lf 123705863938201)) (lf 9298023808194401697948) (lf 68725987057749)) (node (node (lf 113811198713999) (lf 3350935) (lf 113811198713999) (lf 113811198713999)) (node (lf 385069) (lf 15435915366) (lf 385069) (lf 385069)) (lf 55531042021381) (lf 1585320401457348640)) (node (node (lf 117110136283269) (lf 3506535) (lf 117110136283269) (lf 117110136283269)) (lf 106114751766673) (lf 5436465223) (lf 68726792429613)) (node (node (lf 14698373275) (lf 10940022812) (lf 14698373275) (lf 14698373275)) (lf 106115288703129) (lf 990909030104334484) (lf 8255135803))) (node (node (node (lf 11208417415) (lf 3522841) (lf 11208417415) (lf 11208417415)) (node (lf 1351717) (lf 139650862661696) (lf 1351717) (lf 1351717)) (lf 12953575611) (lf 121510733455517)) (node (node (lf 7674638256168252850316) (lf 3162443) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094009381) (lf 12027664488512300269574) (lf 8634112179769926238370)) (node (node (lf 100615582834835) (lf 3252619) (lf 100615582834835) (lf 100615582834835)) (lf 12148170899) (lf 1712209) (lf 16040911055)) (node (node (lf 6936696433977169445004) (lf 139648446742556) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 8254890043) (lf 9076798001593970114710) (lf 139105067180221))) (node (node (node (lf 110510650499207) (lf 3522857) (lf 110510650499207) (lf 110510650499207)) (node (lf 8412526037914533249156) (lf 15034024032) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1581121) (lf 53332690034775)) (node (node (lf 46730922074131) (lf 3539285) (lf 46730922074131) (lf 46730922074131)) (lf 4228259887) (lf 13490495625) (lf 61029808365639)) (node (node (lf 18143619768341) (lf 3539327) (lf 18143619768341) (lf 18143619768341)) (lf 846777897163571348) (lf 14027432081) (lf 811059)) (node (node (lf 14966546575) (lf 2031779) (lf 14966546575) (lf 14966546575)) (lf 68723570860085) (lf 136904298930377) (lf 140204578693311))))) (node (node (node (node (node (lf 155655) (lf 1148553160883421374) (lf 155655) (lf 155655)) (node (lf 999903581619568790) (lf 105564391079976) (lf 999903581619568790) (lf 999903581619568790)) (lf 35738221912093) (lf 8265118743802991411352)) (node (node (lf 110510650499205) (lf 3309867) (lf 110510650499205) (lf 110510650499205)) (node (lf 56628003282983) (lf 2031816) (lf 56628003282983) (lf 56628003282983)) (lf 11806208975238779502624) (lf 69825364451415)) (node (node (lf 29139004497941) (lf 3490135) (lf 29139004497941) (lf 29139004497941)) (lf 91277957943850287122137102) (lf 1695949) (lf 1612349146650951718)) (node (node (lf 1261025489527685140) (lf 9664225296) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 34638307680295) (lf 1728595) (lf 2023603))) (node (node (node (lf 2483200005) (lf 3547567) (lf 2483200005) (lf 2483200005)) (node (lf 10805813393) (lf 123157382692916) (lf 10805813393) (lf 10805813393)) (lf 106115557138589) (lf 16846151899)) (node (node (lf 112710479126669) (lf 3408183) (lf 112710479126669) (lf 112710479126669)) (node (lf 26940786663461) (lf 126458870415456) (lf 26940786663461) (lf 26940786663461)) (lf 869298094524989600) (lf 17114587355)) (node (node (lf 117108525670547) (lf 3342691) (lf 117108525670547) (lf 117108525670547)) (lf 26941055115281) (lf 7315496973) (lf 1117019166727536808)) (node (node (lf 1269787) (lf 13087473688) (lf 1269787) (lf 1269787)) (lf 106115288719541) (lf 1531274456545771588) (lf 16577650871))) (node (node (node (lf 4764803079) (lf 3178773) (lf 4764803079) (lf 4764803079)) (node (lf 123705863905425) (lf 13087801408) (lf 123705863905425) (lf 123705863905425)) (lf 35738356244535) (lf 68725718556749)) (node (node (lf 1187857) (lf 3506497) (lf 1187857) (lf 1187857)) (node (lf 1433773) (lf 2031851) (lf 1433773) (lf 1433773)) (lf 112713432342661) (lf 123710025212065)) (node (node (lf 30238247673875) (lf 3211631) (lf 30238247673875) (lf 30238247673875)) (lf 12953460881) (lf 7449862223) (lf 16980484301)) (node (node (lf 51131384569869) (lf 10469531676) (lf 51131384569869) (lf 51131384569869)) (lf 136902151184553) (lf 1540282755446358038) (lf 17114816699))) (node (node (node (lf 13745036271623) (lf 3490077) (lf 13745036271623) (lf 13745036271623)) (node (lf 55528088969221) (lf 14362894422) (lf 55528088969221) (lf 55528088969221)) (lf 12953575599) (lf 139103322218701)) (node (node (lf 1812127763) (lf 3342667) (lf 1812127763) (lf 1812127763)) (lf 11879686309) (lf 118210990497927) (lf 1603340847750594628)) (node (node (lf 100615582834823) (lf 3391869) (lf 100615582834823) (lf 100615582834823)) (lf 1482805) (lf 123709085573321) (lf 9372022478413690945710)) (node (node (lf 12819112091) (lf 1597603) (lf 12819112091) (lf 12819112091)) (lf 12819341499) (lf 123709622509769) (lf 139104999932092)))) (node (node (node (node (lf 1335429) (lf 3195139) (lf 1335429) (lf 1335429)) (node (lf 18143888220177) (lf 117659019165736) (lf 18143888220177) (lf 18143888220177)) (lf 68723570810925) (lf 1794139)) (node (node (lf 110511187435657) (lf 3211569) (lf 110511187435657) (lf 110511187435657)) (node (lf 56628540203047) (lf 123159530176596) (lf 56628540203047) (lf 56628540203047)) (lf 1441187619047604256) (lf 12913288357382577635406)) (node (node (lf 46732801155093) (lf 3277149) (lf 46732801155093) (lf 46732801155093)) (lf 12819226791) (lf 1794255) (lf 15504023753)) (node (node (lf 84122774184073) (lf 125353990062096) (lf 84122774184073) (lf 84122774184073)) (lf 1396149973036711958) (lf 6107619411) (lf 1859763))) (node (node (node (lf 9463472261) (lf 3178765) (lf 9463472261) (lf 9463472261)) (node (lf 12953329817) (lf 105565330604086) (lf 12953329817) (lf 12953329817)) (lf 139101174472861) (lf 53332555817045)) (node (node (lf 918828892453707908) (lf 3522871) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 10920688686960707141640) (lf 139653010145376) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 811075) (lf 17114587343)) (node (node (lf 117108525703317) (lf 3457381) (lf 117108525703317) (lf 117108525703317)) (lf 11215908654132681342992) (lf 14832738501) (lf 1007723)) (node (node (lf 1270064576834265106) (lf 123155503644696) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 106115288719529) (lf 1531274456545656852) (lf 136905708208312))) (node (node (node (lf 4765048839) (lf 3277079) (lf 4765048839) (lf 4765048839)) (node (lf 319523) (lf 123158187999296) (lf 319523) (lf 319523)) (lf 69823350956079) (lf 105180088500219139439820828)) (node (node (lf 44533509398537) (lf 3227973) (lf 44533509398537) (lf 44533509398537)) (node (lf 1532067) (lf 16913465468) (lf 1532067) (lf 1532067)) (lf 117111747289221) (lf 8302034753247350751392)) (node (node (lf 47832447000599) (lf 3342703) (lf 47832447000599) (lf 47832447000599)) (lf 3959857203) (lf 14027448463) (lf 139104127590573)) (node (node (lf 85837127663781805736230924) (lf 117658213859356) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9150449853405433594024) (lf 122610110881943) (lf 68727732019261))) (node (node (node (lf 22541129293829) (lf 3227941) (lf 22541129293829) (lf 22541129293829)) (node (lf 99517413531813) (lf 15302418532) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866551) (lf 121510330736797)) (node (node (lf 10403094675) (lf 3293521) (lf 10403094675) (lf 10403094675)) (lf 11611185293) (lf 127008023044231) (lf 1603340847750348836)) (node (node (lf 14429642899) (lf 3506557) (lf 14429642899) (lf 14429642899)) (lf 11363464594523139899412) (lf 123709085573265) (lf 1941713)) (node (node (lf 12819112079) (lf 14362632278) (lf 12819112079) (lf 12819112079)) (lf 16845889723) (lf 136903762043033) (lf 69827243532351)))) (node (node (node (node (lf 1335443) (lf 3293443) (lf 1335443) (lf 1335443)) (node (lf 53328528777233) (lf 11275165736) (lf 53328528777233) (lf 53328528777233)) (lf 95509714816837451367415836) (lf 6241869851)) (node (node (lf 7379454317793297612932) (lf 3309875) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 100616656707719) (lf 15772319828) (lf 100616656707719) (lf 100616656707719)) (lf 106115691389105) (lf 123710025162959)) (node (node (lf 46732801122309) (lf 3318163) (lf 46732801122309) (lf 46732801122309)) (lf 16040583343) (lf 5436448837) (lf 16711999689)) (node (node (lf 101715094446217) (lf 16644177936) (lf 101715094446217) (lf 101715094446217)) (lf 105015777091735) (lf 14698586323) (lf 16712130791))) (node (node (node (lf 10000375941) (lf 3211535) (lf 10000375941) (lf 10000375941)) (node (lf 15101075617) (lf 123157516910646) (lf 15101075617) (lf 15101075617)) (lf 139100905906333) (lf 51133398294557)) (node (node (lf 113809185431687) (lf 3277117) (lf 113809185431687) (lf 113809185431687)) (node (lf 1333091880732491784) (lf 16644866148) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 1859779) (lf 53332690051105)) (node (node (lf 99516339626117) (lf 3408231) (lf 99516339626117) (lf 99516339626117)) (lf 11879702673) (lf 14832738445) (lf 2056427)) (node (node (lf 120407060603027) (lf 16644243480) (lf 120407060603027) (lf 120407060603027)) (lf 136901614297257) (lf 990910679573217476) (lf 8389615675))) (node (node (node (lf 10134610055) (lf 3424537) (lf 10134610055) (lf 10134610055)) (node (lf 1368227) (lf 15772155968) (lf 1368227) (lf 1368227)) (lf 11732696719620923932718) (lf 139103322218715)) (node (node (lf 6493974569610265067656) (lf 3227975) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094042157) (lf 1630279) (lf 1013430876934635680)) (node (node (lf 10256777027746147745798) (lf 3424627) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 92484965266054652776169490) (lf 16040845519) (lf 13503516619794991923246)) (node (node (lf 121506840682645) (lf 10469859356) (lf 121506840682645) (lf 121506840682645)) (lf 1531963) (lf 9076798002144061571222) (lf 1711436586065559612))) (node (node (node (lf 9740061023700435124228) (lf 3424553) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 125906229436549) (lf 17047249022) (lf 125906229436549) (lf 125906229436549)) (lf 17114325175) (lf 9298167940976811278492)) (node (node (lf 1220629) (lf 3424597) (lf 1220629) (lf 1220629)) (lf 8707709976289488437388) (lf 14564270279) (lf 130307497435301)) (node (node (lf 14429905047) (lf 3408255) (lf 14429905047) (lf 14429905047)) (lf 1387141674136010772) (lf 114912724066449) (lf 1007699)) (node (node (lf 12819062935) (lf 1335403) (lf 12819062935) (lf 12819062935)) (lf 35738222026781) (lf 136903762026697) (lf 1720444884831944766)))) (node (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 53330676293657) (lf 105565196386356) (lf 53330676293657) (lf 53330676293657)) (lf 103916399665309) (lf 104576584825608357357961242)) (node (node (lf 9887797121271134789636) (lf 3473717) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 127005875298439) (lf 123159664394326) (lf 127005875298439) (lf 127005875298439)) (lf 869299194305118384) (lf 15101321423)) (node (node (lf 86321931657363) (lf 3440993) (lf 86321931657363) (lf 86321931657363)) (lf 35737416622121) (lf 6241755205) (lf 16711983305)) (node (node (lf 7969822190145161576596) (lf 92369177608216) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9076653869361651925142) (lf 14698569875) (lf 17114783959))) (node (node (node (lf 13221666949) (lf 3490065) (lf 13221666949) (lf 13221666949)) (node (lf 106113677893777) (lf 16644489270) (lf 106113677893777) (lf 106113677893777)) (lf 9298023808194401632412) (lf 53332555767837)) (node (node (lf 11745222791) (lf 3375425) (lf 11745222791) (lf 11745222791)) (node (lf 483373) (lf 16644882534) (lf 483373) (lf 483373)) (lf 11953868503918561476612) (lf 1585320401457250336)) (node (node (lf 6641530511650192507012) (lf 3539303) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953460909) (lf 6376005711) (lf 13429720636300764741676)) (node (node (lf 981886983818403986) (lf 92369446043676) (lf 981886983818403986) (lf 981886983818403986)) (lf 136902151184565) (lf 990910679573102740) (lf 17114833147))) (node (node (node (lf 13355901063) (lf 3195163) (lf 13355901063) (lf 13355901063)) (node (lf 29140078370853) (lf 1638467) (lf 29140078370853) (lf 29140078370853)) (lf 140200686117051) (lf 139103053766813)) (node (node (lf 7674638256168252850312) (lf 3195211) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7315234853) (lf 12027736546106338197510) (lf 1876069)) (node (node (lf 118207768879251) (lf 3449251) (lf 118207768879251) (lf 118207768879251)) (lf 12550856883) (lf 53331750412305) (lf 17114718415)) (node (node (lf 8117288054694580748428) (lf 11275624488) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4228341811) (lf 123709622509781) (lf 139105067049149))) (node (node (node (lf 92919001325703) (lf 3162411) (lf 92919001325703) (lf 92919001325703)) (node (lf 8412526040113556504708) (lf 15302459492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356260913) (lf 69825498701915)) (node (node (lf 29139004465171) (lf 3359063) (lf 29139004465171) (lf 29139004465171)) (lf 7449485359) (lf 7969930299079227113608) (lf 61029808136231)) (node (node (lf 13745439023113) (lf 83572547584016) (lf 13745439023113) (lf 13745439023113)) (lf 828761849185206420) (lf 15101206729) (lf 679987)) (node (node (lf 12819030159) (lf 16912769148) (lf 12819030159) (lf 12819030159)) (lf 68723570860061) (lf 123709622395033) (lf 1148555360443678942))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2b5626c86810b89 0xe6e1cd87870745 0xe8e42b895f123d 0x4dc13984310705) (w 0x2b5e1ac839e84e7 0x2b6609b82710705 0x171a56dc7b30fed 0x11a41684add8b12)) (q (w 0x1ddc3fb445f88be 0x2b864b4892a95bf 0x214c41488ff0b95 0x43c1b94ae38316) (w 0xdf2573c34d15cb 0x174a574c427077a 0x23fa575c79f0d52 0x25d44524aed92ea))) (q (q (w 0xe3c578c85315df 0x2bce087834d030e 0x247457ac96912cd 0x2be635e87d315ef) (w 0x2257dc73b0c82 0xe3257ec06b00e2 0x9b416284530506 0x2034409886d1106)) (q (w 0x21b6004880b1022 0x36a57fc14f030d 0x2de28980af016e 0x2c063c2878b0ffd) (w 0x16e43a1803f09a5 0x165c3e087e30b6e 0x2c1657688529607 0x1de41c74b078b8e)))) (q (q (q (w 0x25e44568b098fee 0x240c4838821104a 0x265c1958a189617 0x171a586c07900fe) (w 0x1e2c2dc4b0f8efe 0xe3a589c7e31623 0x1efc3f14b15869a 0xd8c1b0847a962f)) (q (w 0x2c662c485a888f7 0x59458dc79f0bad 0x2c7e4ba8972963b 0x1e142ed4b2192ca) (w 0x1a5c27085d58baa 0x2c9626585ba9647 0x41c1b94b27827a 0x29641e58a069653))) (q (q (w 0x2cb63c187e29657 0xb42597c2310345 0x68a22ec45d08ce 0x1ec43fd4b31845e) (w 0x2cd636c87009667 0x2cde2fd860314f1 0x2cdc54385f91531 0x26a42fb89aa9673)) (q (w 0x29f259dcb39136e 0x2a1a59ec6030c02 0x2cf659e8aab0bfe 0x26dc4d485fd135d) (w 0x1efc3f34b3f967a 0x2d0e09a85b89683 0x23fc5a2c97511e5 0x2aac11b8a58968f))))) (q (q (q (q (w 0x1e543f28ad29693 0x21925a5c7af0f06 0x73c5a6c89d12be 0x25a4460436f86de) (w 0x2d461e48b2a969f 0x1e545a9c7211515 0x1d8418d4b558f5e 0x2d664b188de96af)) (q (w 0x40598505106e 0xf1450c4001800a 0x1b32002cb2b16a2 0x11ac10140b38afe) (w 0x2cae2148b40906f 0x25cc5a8c9751235 0x1e025aec6bf16b7 0x28624a9c82912a6))) (q (q (w 0x6721e0c3c10786 0x257c44e4b5f8462 0x1ab4235880296c3 0x24ec4a8890496c7) (w 0x2d9e577889896cb 0x2da63d08477073d 0x24745b5c96911e9 0x26c438f89b696db)) (q (w 0x2d4447f4b6f9352 0x24825b8c5c516a3 0x2dce46389219246 0xe7a5bacb4f1135) (w 0x13942ec4b778f4e 0x26941e389b696f3 0x23da5bdc005133e 0x16b44328b7d92be)))) (q (q (q (w 0x1a6c2eb4b7f839e 0x2e0e3bb87f29703 0x16da41bc22f106d 0xf2c5154b858986) (w 0x1f921e0c3c11406 0x139c2ed43cb8f7e 0x17522edc79f0d5a 0x11343fb4a0389ce)) (q (w 0x2e264ba88be970f 0x55242fc96310bd 0x2bbc45f484b9096 0x2e3611282029717) (w 0x2e3e4618b6106ed 0x185c35d4b91890e 0x4d44e646178c3a 0x1e1c1be4b939382))) (q (q (w 0xce619c82d0972b 0x2e5e51186031455 0x129a5ccc4c30b7d 0x8941024b9b8686) (w 0x2e7e452838c973b 0xdd25d0c57f0dad 0x4d454c4ba3869a 0x1d0c3f54ba59456)) (q (w 0x206640c8850974f 0x219a428c78d0fc9 0x245c4724867904a 0x2ea61628505110e) (w 0x29ec5d5c7990f5d 0x1e6c3d74bad950e 0x2ec61ae837c975f 0x139c00d4bb38252)))))) (q (q (q (q (q (w 0x2ede21487e6976b 0x2ee6117846b0949 0x2eee31683f30fcd 0x2226162881d1111) (w 0x1baa5decadf0b89 0x10d43f34bbf8efa 0x2f0e3e182d09783 0x213258ec6ad1639)) (q (w 0x4bc512484d92ba 0x16e2512cb93025a 0xb9c1684b938ce2 0x2f1e4b4889a978b) (w 0x29ce4fe8a730035 0x19cc5e4c7470fd5 0x23ec49188a09797 0x16ac5e7c375179b))) (q (q (w 0x2a8a5e9c34d17a3 0x29ea5eac5ed0c06 0x2f565ea8a870bde 0x2f5e497895111f1) (w 0xdf25ecc6eb0b56 0x11bc1684bdb886a 0x2e265c4897288df 0x23ea5eecb750921)) (q (w 0x92450f4bdf9246 0x12cc5da4a1f944e 0x2f863c885d8976b 0x6725f1c7390fd5) (w 0x1a6c2ea4be5847a 0x2fa64ba893497cf 0xe825f5c7b90fed 0x18aa5f6c7850f22)))) (q (q (q (w 0x3bc1014bef8f82 0x2fce33386cc97e3 0xb125fac77f0b55 0x1e543d74887910e) (w 0x8c435086d497ef 0x2fee3358bc097f3 0x6de2cf81b70c55 0x73a5fecadf0b8d)) (q (w 0x1e9c1d04bff8c8a 0x95c12c89e31803 0x2f6e1ac8bda9807 0x301611d842f094d) (w 0xe42603cb8b0915 0x25aa604c829114a 0x1ab45454c0b96c2 0x303e4af896a981b))) (q (q (w 0xddc608cc0b0fad 0x305632287d69827 0x2e62311c6230f25 0x23c0ce4c178cde) (w 0xe3457789649833 0x306e3d9844d0fae 0x30764d083ad1345 0x30741dc83c31439)) (q (w 0x26ac1dc8a34983b 0x3086226838c983f 0x301e2268c070719 0x122c611cb4f12cd) (w 0x309e4b48874984b 0x692614c2b11136 0x257c4614c2b8256 0x18a43584c2d90ee))))) (q (q (q (q (w 0x1f5c4138970985f 0x30ce60883709863 0x30d62018219180d 0x251a61bc77f06e5) (w 0x30e63ab850516b2 0x20944bc89071779 0xe3445488ad1042 0x240a5dec44d0d06)) (q (w 0x17144bc8c3b92be 0x1de43bf8b87187b 0x1ffa5dec683177a 0x257c4544c3f8f7e) (w 0x1fdc1c688a992f2 0x310e4ae88109883 0xb42622c0091106 0x257c43b4c478866))) (q (q (w 0x311e2108c4690ef 0x14140048c4311c1 0x312601582b29887 0x312e40f89670fad) (w 0x1b04626caf70fad 0x31461a68370989f 0x1ba2629c95d11c1 0xd641bf4c558eea)) (q (w 0x316634185c498af 0x316e0da865f0c55 0xb4262ec34d0719 0x1baa211c423086e) (w 0x2d6c3fb4c5f84ca 0x206e40e881a98c3 0x1b9a40ec35d01e9 0x24ac631c5a70ef6)))) (q (q (q (w 0xb42495c81f11ea 0xdfc1be846d05da 0x2592632c35915ae 0x248c4834c6795da) (w 0x2ec2635c8ad18d3 0x9941584bb1824a 0x31be1af82d098db 0x1af43eb848115b5)) (q (w 0x208448d896512f2 0x171447f89031052 0x120631e87b30b12 0x240e31f81150b51) (w 0x1b02638c7b30fad 0x31ce3e98af795ee 0x171263ac45b0941 0x122a47fc82911fe))) (q (q (w 0x1af263bc6bd16e6 0x22b41c94b7196e2 0x31ee61287d698f3 0xdcc63ecb750915) (w 0x313662686bc98ff 0xb42640cb510d79 0x308c3ea47c78f8e 0x321620284911907)) (q (w 0x271a643cc6b0721 0x21724e3c987044e 0x32260c6885d904e 0x1172645c6a50bad) (w 0x8a425384a50856 0x323e08489c0991b 0x16a2648cb7d12d5 0x23ec649c7d70eee))))))) (q (q (q (q (q (q (w 0x2284410882512d6 0x20440044825913a 0x20a45cf489d9026 0x208447b85a8973f) (w 0x1f5c1b9896b0efe 0x21540c64821904a 0x16a45a38c5891ef 0x309c47a4c958b12)) (q (w 0xc3c184849e984f 0x32663bf85a8992f 0x326e18783090945 0x81a64ec463073d) (w 0x1cc0c54c9f8366 0x328e0a283929943 0x329608784051041 0x1f4a653c889129d))) (q (q (w 0x31bc1cf4ca98a42 0xdea637c257053a 0x209c43e4cab86b2 0x22be41388ae90fb) (w 0x43c5d14cad871a 0x32be0d982d09747 0x29fa413c8271145 0x311416248a3897a)) (q (w 0x32c613a8caa988b 0xdca62bc3ad18ad 0x32ce3bc8825904a 0x32966528405021e) (w 0xe32441c8830589 0x32442d44cb58efa 0x1b9a65cc7d3196f 0x23842824cbb8eea)))) (q (q (q (w 0x32f620c82d091c3 0x32fe218841f05a1 0x169c660c7770fad 0x330e40f88f512ce) (w 0x1f1435381b50c55 0x226c4b48854998b 0x332611380e0998f 0x21d2665c1091395)) (q (w 0xf41be4ccd95c2 0x3346176837c999f 0xdd2669cb671841 0x43c6474cd5821e) (w 0x335e3bc8b86991f 0x20a445289731842 0x20a610f86bf1236 0x123a66cc3ad1955))) (q (q (w 0x204457e4cdb9186 0xeb456b48119026 0x2bf63bc87f69027 0x2bc40c54cdd9842) (w 0x33865b5885499bf 0x202c0044ce38b56 0x6c4103480b901a 0x207c47a85a8901b)) (q (w 0x21e64a8887899cb 0x2c142e44ce790b2 0x33a62c4814f15fe 0x1af2675c63f0d79) (w 0x321c2e44ced8426 0x1206341848099df 0x1f1a678c4771011 0x33840c347c78e6e))))) (q (q (q (q (w 0x16a267ac5a919e7 0x52c0c54cf799c2 0x215e4af885699f3 0x320462c4cfb9186) (w 0x9741574cfd8d06 0x34063df880099ff 0x23d2681c58918b1 0x11141c94b4f969e)) (q (w 0x10bc1148c9a9a0b 0x1d5c2248ca69937 0x329e3f987f7060a 0x144a683c34d0721) (w 0x16ec2dc852f0cb6 0x12cc27885e30b2a 0x34263bf85c889e3 0x342e2488cfb0315))) (q (q (w 0x31ea618cc311191 0x632686c7b3089a 0x9941594d0f8216 0x344e0d881e09a23) (w 0x1f5a68ac0a501b9 0x34661b98d178ef2 0x207e40f889b12ce 0x226e2e58b510d7d)) (q (w 0x16fa4b3c34101b9 0x1a0c50d4d1b89a2 0x6c407a4a0f941e 0x249268fc1271a3b) (w 0x228468c4c899912 0x24c43774d2192de 0x20c06c4d239246 0x349e4ba88729a4b)))) (q (q (q (w 0x6d40f048a5914a 0x104408a88249a53 0x34ae07b85a8904b 0x175a63ecc7d06e1) (w 0x2d644894d2d8b2a 0x34be3478b598a0a 0x10ea698c0a11a49 0xc44062443b87d6)) (q (w 0x34d619584909a67 0x172269bc4111389 0x32f21cac39518d6 0xbb421f4c6b884a) (w 0x10f41648442997b 0x110e5a7848e887b 0xe4a5a7cb6706e5 0x1b3a69cc48f1716))) (q (q (w 0x12e42df4d3b8d36 0x34fe43e82b09a7b 0x350620582110921 0xe7a412c64b1049) (w 0x1ba26a1c3b902c6 0x351e1ba8d458efa 0x1294250833318d5 0x352e08489c29a93)) (q (w 0x3536084864b1631 0x1e1c3f286f306f5 0x2eaa379c7af0f06 0xb9c1bd4d4f8bd2) (w 0x354617587e50f1a 0x37a6a9c3350949 0x192c2d44d558172 0x35664af89789aaf)))))) (q (q (q (q (q (w 0x24b26adc5f30f5d 0x35763ea8c0f981e 0x33626afc6970ba5 0x174a667c359199e) (w 0x17626b0c59b0d22 0x358e3d381710b3a 0x1746b2c17114e5 0x2b745a385a89acf)) (q (w 0x35a6039898a968f 0x106e20d842b05a1 0xb426b5c6a11005 0xcfc2534d6d867e) (w 0x61667b81849adf 0x32de3258cb70fad 0xdea67bcb650b91 0x35c6164835b04f6))) (q (q (w 0x28ca6b9c969126d 0x1841d04d758e42 0x1d545d44d7780be 0x1dec3824d798ea6) (w 0xe7c18782a09af7 0xdfa6bec79117da 0x35fe09881a50066 0x1df4491893d0e09)) (q (w 0x118420d4907920e 0x31d249ec4a5094e 0xcfc19a82d10836 0xcd46354c75927a) (w 0x172448383949b03 0x241e2128d6e872b 0x199c6b7c5730dad 0x361664887d89b07)))) (q (q (q (w 0x1ba2496c95f1259 0x1cf413087d9181e 0x36263908a849b0f 0x1f926c5cbd70dcd) (w 0x356449c4d8d8e72 0x25ce5a289729ab3 0x11725a2c7191471 0x363e25084a7067e)) (q (w 0x23d249dc9511275 0x16a436c87051ae6 0x35ce2b686d491eb 0x300a6c8c69b0da9) (w 0x1a5c36a4d9382d6 0x19a436b4d958ada 0x1a4432c86d09b2f 0x24d669389349b33))) (q (q (w 0x30aa693c72114f1 0x348c47d4d9b8116 0x24be4a8892e91f7 0x348e0d18031033d) (w 0xdfc1be83e71979 0x367618484a4997b 0x367e2128c6b08ba 0x1284253833d08b9)) (q (w 0xccc05c831a9b43 0x10946358d9f08ba 0x1e341be4d9f9b42 0x16ac31680f70fce) (w 0x36343774da38b4e 0xe0c1be825d0f1a 0x116c2308d6c9b4b 0xe726b6c4a1094e))))) (q (q (q (q (w 0x35ec2e44da7853a 0x36a626b87049af7 0xfc26d5c45b05a1 0x12e427f4dad8366) (w 0x1e84232839c9b5f 0x36ce2ef8d2c9b63 0x36d601880330705 0x1f926dbc1b303c1)) (q (w 0xc2c5e24db98e86 0xdf41c1835b178b 0x4d42dd4dbb894e 0x36fe64887d29b7b) (w 0x1ffa6e0c45f1aa5 0x14b436b4dc38eb6 0x206e40d80089b8b 0x17526e3c28b157d))) (q (q (w 0x1a642ea4dc98d22 0x11846ce839c9b97 0x12942308c6a9b9b 0x2e41054dcf894e) (w 0x374e05a80de9ba3 0x1f5a237c47508dd 0xb3421f4dd58c96 0x9de13b837e9baf)) (q (w 0x20046ecc3130739 0x376e3d087bf08ea 0xd6456b830f0741 0x377e36c87029bbb) (w 0xdfa6f0c7a515ad 0x1a6458d4cd199a2 0x232646588c89637 0x3826f1c3090735)))) (q (q (q (w 0xe40f24de58b0a 0x31966ee8c649bcf 0x37a623287a115ad 0x311a6f5c0bb0ab5) (w 0x20026f6c3591bb6 0x132413d4def8f8e 0x35a6f8c37f0b76 0x12926f9c05300b2)) (q (w 0x5026fac23708ba 0xe726fbc0130016 0x257c49c4df980ba 0x364e1c28d929273) (w 0x354a6fdc6630b71 0x10b420e82d108c2 0x37f633d86d09aa7 0x37fe216841d05a1))) (q (q (w 0x1102700c1151aad 0x3402220c2c7059a 0x1292186cdff061a 0x2d1a6f1c4611bc6) (w 0xd42dd4b478b12 0x1e1409981a51c07 0x37f63168dfc9c0b 0x270a703c7b30fe9)) (q (w 0x1f1a704ca410816 0x382e40388030ec2 0x3836544840b1395 0x13042828c53119d) (w 0xd640b18b6898a7 0x373c6c08d6c9c1f 0x373e3c486f89b03 0x11c44014e118fc6)))))))) (q (q (q (q (q (q (q (w 0x1f92709c7c705a2 0xdf46dd878d0e62 0x201a398c4290942 0x9ea402c8050f06) (w 0x34ca403c03905de 0x9544034d3380b2 0xa8e12b82a2900f 0x1f221b2c25906c9)) (q (w 0x1ccc3b347378e6e 0x13d625984f48e67 0x1b72279c4b309e5 0x12d42d046dd896e) (w 0x135625884d48b43 0x2c8a269c4b109a5 0x95c15047678bce 0x9ee12a827a8543))) (q (q (w 0x9f213cc25504f1 0x95413f427d84aa 0x1f263cd881284ff 0x383a409c3a71bd1) (w 0x9545e24b238756 0x2ba60968ae8978b 0x1cfa3a0c7290e81 0x93c149473f8e52)) (q (w 0xd5e12883568527 0x1372260c4a90981 0x12ac26f44dd8956 0x1d66395875889bf) (w 0x1d5a25fc4a9097d 0x1cb436d47578e56 0x9b6126826c8db7 0x333a2edc1750bb5)))) (q (q (q (w 0x1e6c6a14ccf875a 0x34c611c8d309a87 0x31ba6a8c4331aa1 0xb3c6b84c6f8f4a) (w 0x35c61198da0859f 0x2c0a6bec7851af9 0x1cac6bc4b038a22 0x367e1198d9e9af3)) (q (w 0x21b205bc015016d 0x205c004486d849a 0x203e4078008902f 0xb2004c8150011) (w 0x210c075402d9046 0x3ae42280ea902b 0xb12411c87f0589 0x221416248439102))) (q (q (w 0xc1e4458306858b 0xd5a422c89306ad 0x225c1ab487f912a 0x220645883e486af) (w 0x14121f2c8b307c9 0x237c282488591ba 0x224e47185049117 0x141244ac8e50a09)) (q (w 0x242c30f450591ce 0x1b6e49386da8c3f 0x1e0244bc9550f01 0x256c3c048b192ae) (w 0x1e064ac87809167 0xc1a40ac9751029 0x25d430f430792ea 0x3ae4b480ea8c3f))))) (q (q (q (q (w 0x225a440c9691101 0x254441e489792d2 0xb64a8802c907b 0x20fa458c95f1161) (w 0x248c42d483f9246 0x21a6465886890b7 0xf92420c8cb1081 0x258441143e59196)) (q (w 0x22164b088849047 0x210a407c963101d 0x258c445484392c6 0x21be4ae886e9117) (w 0x235a465c95d119d 0x257442248cf92ba 0x23464a588d0908b 0xb12004c94b0011))) (q (q (w 0x252c44942c59296 0x20ce48b88329127 0x21aa431c91710c5 0x245c469486b922e) (w 0x235e48b88d891a7 0x245246cc91711dd 0x245c40b48dd922e 0x225648b8894902f)) (q (w 0x20b241cc8bd1071 0x22f441a482d917a 0x1436286801a906b 0x6a25ac4b50035) (w 0x12cc00d44b18962 0x12de25b801a8967 0x6a284c5090035 0x282400d45118a22)))) (q (q (q (w 0x237e537801a917b 0x6a471ca610035 0x291c00d48e594ca 0x23be53b801a91cf) (w 0x6a485ca670035 0x269c00d49159462 0x248e535801a922f 0x6a493ca210035)) (q (w 0x272400d494b9312 0x6600c85128037 0x144a4a8c9e70a25 0x5428940118022) (w 0x144e4fc8950802b 0x12da36ec25b0db9 0x94c36d44b784b6 0x1b6e4ef88bc84a7))) (q (q (w 0x238a45ec9f311bd 0x27b447248df93d6 0x23964f288e691c7 0x242a473ca0111dd) (w 0x278c48a48ef93de 0x24564ce89169217 0x249a48bc9f11245 0x260c4a5492393c2)) (q (w 0x6e4de801a924f 0x2c0a4a5cc6f0735 0x124c186450b8a16 0x2de00580b6861b) (w 0x1bba249c2651a8d 0x2efc1b8495184ca 0x10144ed495584ca 0xd3c62249578806)))))) (q (q (q (q (q (w 0xdcc131895986a2 0xcc13d495b86ee 0x25524aec37f19a2 0x29ca4aacbc715c2) (w 0x2b1c00880150032 0x2586457838e92bf 0xbd43f3496392fa 0x25d625c85ba92d3)) (q (w 0x1ca416d85211751 0xdfa4c4c6e90dd6 0x27024d3c35904e2 0x1b324e0c4050816) (w 0x279e34e89c98ada 0x1ba24fccb0b15b9 0x1292504c89f125e 0x37fc1868a2188d2))) (q (q (w 0x28c65ee8370861b 0x1284199833d1b55 0x11842524a47894e 0x299625c85bc94c3) (w 0xe82186c30d0941 0x299e3d381791be6 0xd6c535c03d06f5 0xc2c16882cf859e)) (q (w 0x1cc425384a11aa2 0x29de46684be94df 0x2c0e2c6858b1885 0x2efe0c68ce10b5d) (w 0x2ea2637c63f0212 0x162c130830107b2 0xadc15a8491091e 0x2dac43c88c30b52)))) (q (q (q (w 0x63442a885910ae 0x36860358b029a8f 0x2f1c5b58bf506e5 0x1f9c1758bc297eb) (w 0x32cc4104dab8fd6 0x1e642f187ae9043 0xa1c1468c449967 0x37a63df88029b77)) (q (w 0x9ea537c42914dd 0xdec1be803d05e2 0x383e3f587e70f1a 0xb3e1ad82cf06f9) (w 0xcf619e833305a1 0x127270ac1471139 0xd4c4c44e17888a 0x19fc5f54e198efa))) (q (q (w 0x386e155839297d7 0x377a70ec1050319 0xd6c6d64e1f8516 0xcf4711c7c31c43) (w 0xe2c15a4e258946 0xd4c6224e278316 0x38a6159838d04ce 0x936127824d0561)) (q (w 0x6c41ae87c107e1 0x2e4539895f05a2 0x29c05280b50176 0x27f407080df0142) (w 0x166c62d4e2b958e 0x257a62dc7c10d4a 0x38ac543856b0aee 0x5bc07a4e2b80ca))))) (q (q (q (q (w 0x6c41ae8e2d8b3a 0x21747134e2f824a 0x244274e2790fa 0x3f40258e3182b2) (w 0x6340c582b5021a 0x38ce43e824d10ba 0x6342d480711b41 0x16a26d0c63f0212)) (q (w 0x52c40d4e358d6e 0x62c08680fd1c6f 0x3f40c34e39831a 0x1ac40d4e3b828e) (w 0x38ec71c8e3d80e2 0x38fe5ad86bc9c73 0x3906317867f17d6 0x206c1a98147071d))) (q (q (w 0x98414482831112 0x390e15b82b504ce 0x51c722c355071d 0x391c71e8e429c8f) (w 0xe9c0bb8c9c9c7b 0x28fc721c7a706b2 0x392e33f86bc9c93 0x1ab46f44e4d8c5e)) (q (w 0x1e7c6f44e4f8f3e 0x394e3168be29ca3 0x2dac58f8adf0b51 0x2b7e35e891d1236) (w 0x155c72ac6a312bd 0x395e3cf8d011ca2 0xe0272cc77f071d 0x1f9a72dc0f704ba)))) (q (q (q (w 0xb1445b4e5d8f86 0x396c15b4417882e 0x22de43b8857031a 0x397e356846b1ca1) (w 0x392a424c0091091 0xb9c13d4e4b8c66 0x51c07c81869cc3 0x389c40888829cc7)) (q (w 0x101c24784470896 0x21f412688c90922 0x1c12408c85d1cc6 0x21f471e4e658516) (w 0x5145844e67915e 0x2c262e985d90cf6 0x16e2734c52f12bd 0x39b63388e6b8276))) (q (q (w 0xf2c72b85350fcd 0x13845754e578f7e 0x39c63368b849cdf 0x257a739c13d0b71) (w 0x175c73ac6ab0d4a 0x178473887a702ee 0x3e440b4e778b2a 0x12cc32d8e729cf3)) (q (w 0x139c270816f12be 0x39d44fe85d30bae 0x2392739c5951ce2 0x239600880150032) (w 0x386273dc7790719 0xa241c84e19854e 0x4400a88e69cfb 0x21c07048e7959a))))))) (q (q (q (q (q (q (w 0x1f46e94e7f8142 0x3a0623584a29ba7 0x3a0e05a80a501ad 0x28ca742c3a7073d) (w 0x52c70a4e439c86 0x3a1e0ba8a029c2b 0x132c0948e8994e6 0x16542f085b70b72)) (q (w 0x62c0828e369d17 0x39ca71bc18d1cc6 0x18f43604e738bc2 0x1cbc3ea8ac89d1b) (w 0x22d420a4e8f8e52 0x115c16288ba882b 0xec26948b587b2 0x4ec0f285bd0a66))) (q (q (w 0x3a4e39787d29d23 0x4ec74ac5e10b71 0x1f5c3da8d2e9d2f 0x3a6e35585d49d33) (w 0xffc74ec7b70fad 0x3a7e3cf880887ff 0x3a8673f8dd314e5 0x1b6409489750dcd)) (q (w 0x13942738abf14e6 0x257a4bac595164e 0x16e4737865d0cde 0x3a8e09d85950bc2) (w 0x3a960b7817514e5 0x1fd26b2c1791ac9 0x169a753c2fd05fe 0x1fe2754c4ad0952)))) (q (q (q (w 0x1dca755c2fd05fe 0xd641e94ead8ea2 0xaca757c3830702 0x2174035818b0096) (w 0x25043a04eb190fa 0xb6c759c729110a 0x3ade12e82b29d6b 0xbf417d8e7b1d4d)) (q (w 0xcbc411888c9cf7 0x223601486ee865f 0x3ae62b2888511d1 0x174a75dc4510719) (w 0x1d02272c7a309ca 0xd4c75d4ebd85b6 0x12fc40d88d49d77 0xdf275fc4a90052))) (q (q (w 0x175a760c359074e 0x37a2761c5950bc2 0x1cb43744ec588ee 0xf7c42288829d8f) (w 0x127c2128e0a908b 0xe4a764c3a708ca 0xaca765c2fd05f6 0xbf41c64ecd84ce)) (q (w 0x3a4e3948e929d9f 0x24aa768c2d70fb5 0x3a72769c73b0976 0x8cc7404e9d87f2) (w 0x145c65d87d29dab 0x212408e4cbb8e76 0x21260268704823b 0x3b5e17f82fb1bbd))))) (q (q (q (q (w 0x3b66038810d0319 0x16a42d784bb1605 0x151c3804edb9d52 0x206a76fc5431dbb) (w 0x99c0c6818b01ca 0x10a476042ad855a 0x212602588489dc3 0x1b9a771c4450719)) (q (w 0x99c4464ee58db2 0xe9c2148caa911b 0x140c28085649dcf 0x147c29286ee9dd3) (w 0x3f407c86529dd7 0x2384449889d121e 0x1e9c0bb83a49ddb 0x3a562ca8e949ddf))) (q (q (w 0x3bc61c0878d0fcd 0x251275ac5251d69 0x3bce3948ebd1112 0x3bd6397872b0fe5) (w 0x3bde22487bb0fed 0x201277cc5250dcd 0x1ce43f14efb8eb6 0x1afc2a087f29dfb)) (q (w 0x1ca47634eff8d0a 0x3c06224848a9d8f 0x3a1274bc5951d2d 0x39408e4e8586b2) (w 0x3c0e02084b0823b 0x632782c74904f5 0x1ac7588e5b9cb6 0x1ac67c4eb190ba)))) (q (q (q (w 0x3c1e01382b299f3 0x3a607e80e90b51 0x4400c80151179 0x3b4616d8ed0917b) (w 0x3c261338071056d 0x2de62ca85e116f1 0x61a785c2a90721 0x21e415a4f0d90b6)) (q (w 0x339c15b4f0f90b2 0x3bfa789c18d1e23 0x11143fb4f158eea 0x3c0e12a8f029e2f) (w 0x1bba472ca5711c9 0x22744764a5784ba 0x1cc76d856501fa 0x24aa78ccea900d6))) (q (q (w 0x1f4a495c5170a36 0x23842d3861b0dca 0x3a4025889d1606 0x3c640c582b7056a) (w 0x14fc7548ed91d26 0x220c42681588c37 0x123c74e8e270602 0x12c749824d1192)) (q (w 0x634072887d056a 0x23c20acc85d0316 0x147404e8565106a 0x21363c38380849b) (w 0x3aa62dd852f0ced 0xf2a78dc75f187d 0x3c7e2198f1d8e92 0x372790c2cf05a1)))))) (q (q (q (q (q (w 0x1aac2b8820503aa 0x3c8e0ba80b5002a 0x3c9605d857101b9 0x3c8c46f80a10022) (w 0x11747114f23950a 0x26044ca898305a2 0x260e19f8347066a 0x15c43ae84eb0ab5)) (q (w 0x12ca3aec6ab0176 0xcfc25149958032 0x388e23582291c16 0x3c9e44a89430e7d) (w 0x62a794c94f0ead 0x19ec0a286bd0746 0x16542f085d30bb2 0x3cb63b08c469e57))) (q (q (w 0x221a780c3f91e01 0x382a797c31f064a 0x1e842328ec9067e 0x4400a88ee9d93) (w 0x127a477caa10032 0x265a550c3a708c6 0x2c7c3fb4f31844e 0x17845434f33917e)) (q (w 0x27642ca813b0b72 0x18b431e86451532 0x3a8279bcaa31e6b 0x3cee7178f39844e) (w 0xcac4cb831d0b06 0x122a79fca871e7b 0x27642058f4188b2 0x3a7416288bb1e7e)))) (q (q (q (w 0x249448e88c915ea 0xc7c56289fb0d82 0x3cfc5514f43864a 0x3b0c6d08a989e8b) (w 0x25ac0bb885d16fa 0x34bc3da87d712e2 0x1e9c5388ac513f6 0x3686205867b1546)) (q (w 0xf8434788dd1e5d 0x2324434848b039a 0x1cec28e87db12e2 0x736205853f0a02) (w 0x27640e68da1150d 0x27ec7a1853f1e8a 0x28fc55b8aa3158a 0xd0419b8cae91bb))) (q (q (w 0x160c1138ea1040e 0x38bc0bb8073132e 0x2a8c56389fd02b2 0x1114204891d15ea) (w 0x124420589d9091e 0x19ec6d0c9251192 0x210a7a1c6c1150e 0x2df4475896b1d3a)) (q (w 0x1c40398f190aca 0x116645d84589e33 0x3a7446282c5091e 0x38cc15a897110f2) (w 0xd046574f459e32 0x27f41138ea1040e 0x38c40c54caf958e 0x21ec08680fd10b6))))) (q (q (q (q (w 0x10c03982b51a8e 0xa9465782a1132e 0x5dc5388ac513f6 0x3d1e1408a3f1546) (w 0xbe47a284091b0d 0x1c4c55f86d91e8e 0x5dc23b83a50502 0x27ec69787b51c5e)) (q (w 0xd643d38a71158a 0x3d0c29f855d0cf6 0x2b447518a99147e 0x210a6c3caa3150e) (w 0x5dc4898caf05f2 0x2b144fd868f1c5e 0x14fc2ae867b1546 0x123c1fc8409088a))) (q (q (w 0x3b4c4cb88c10922 0x2a646c385010ac2 0x2b447a18aa31d46 0x35926c3ca87147e) (w 0x16542f08ec3164e 0x21dc65d861b1532 0x2dac5708af510ae 0x102c24888c11186)) (q (w 0x27ec5438d8713b2 0x3d0c33d8aa30f4e 0x237655b88dd147e 0x22ec49288c91e81) (w 0x2bd474e831f058a 0x27ec56286bd123a 0x3cfc4ec48bb864a 0x237455188bb0816)))) (q (q (q (w 0x2a8c3568da09177 0x237445d8a870d7a 0x2ea245dca3f15a2 0x24744648ed31e02) (w 0x24b463148dd924a 0x145c3e9896b16fa 0x23743608eb90e76 0x27ec5438ec31532)) (q (w 0x23763d98a71158a 0x318e74e8c231e01 0xcac18f832511b9 0x361e33f86850cf6) (w 0x123c7a0cc2d0569 0x2ea422782851e87 0x434638889d0812 0x38cc6a3897101fa))) (q (q (w 0x318c4708eb900e6 0x102422788dc850b 0x3b4c4608491091e 0x1b0454c82850ac2) (w 0x27ec5438da11d86 0x1a1433d8a71158a 0x1e9c0bb8d870cfe 0x2b6a142caa3147e)) (q (w 0x4dc0ee48dd88fe 0x36405a81fd14e6 0x160c1138e75014e 0x1cc54389971b42) (w 0x23740ac8e2f00ca 0x102457a8b1f13b2 0x247448d83f30816 0xa1435e8c4d124a))))))))) (q (q (q (q (q (q (q (q (w 0x28fc79b88bb0f66 0x56652c8ab71546 0x2a644ec8ea3150d 0x72a0fec63d0c8a) (w 0x218c40b81af020a 0x3a743eb8f2f0f6a 0x21a457a8cf91cc6 0x102c492891d10ba)) (q (w 0x111c1a983e4850b 0x23ac3eb884312e2 0x34bc2b287b50c3a 0xa14360853f039a) (w 0x2a1c79e89d90816 0x2a8c5388ac513f6 0x736192831f0656 0xa1679f828513b1))) (q (q (w 0xe2c4418ecd1139 0x33e40c58447028e 0x232442e887d0916 0x7321f2c7d712e2) (w 0x29640ac8ad103fa 0x205a0e6cab71546 0x3a8c4438a991c76 0x276474e844b0812)) (q (w 0x123c2488cf91e12 0x217443e881115ea 0x27ec492891d1192 0x3a6230eca71158a) (w 0x23045708af51976 0x1a3a408c53f0922 0x3b4c42a8e391232 0x1a3e360853f1a5e)))) (q (q (q (w 0x227412e8f1119f1 0x3dc07e810d0706 0x22ee4418f191a8e 0x2bd442b88770c35) (w 0x123c46088c316d6 0x1a3c28088bb0896 0x10244ec8ea31532 0x20441f983f90816)) (q (w 0x2a1c30e86c10a7e 0x7f45388ac513f6 0x3d0a280caa315a2 0x140230dc2830896) (w 0xf4c52c8ab7039a 0x5ec1528159070a 0x2b144fd8284839b 0xa160fe86bd14e2))) (q (q (w 0x1af4142861d150d 0x2adc56881cd03fa 0x7360ac8a591546 0x99c038888d0059) (w 0x1b0444e85170a3a 0x24b44908e4719f2 0x25b44b788af10ba 0x1cec3e9897112d6)) (q (w 0xc7c19288831752 0x7f639d8504805b 0x2bd443b87d31c7a 0x22fc46088c315de) (w 0x1a1433f802d091e 0xb6631844d0f66 0x3cd40168e3f170d 0x27ec0ac81cd0f66))))) (q (q (q (q (w 0x2a8c55b8a71158a 0x3a5c4ec415994b2 0x18b431e86451532 0x1e9c6b285d6839b) (w 0x4a46688df0850b 0x3a24280cb2706ba 0x27f433d828507a6 0x176230ec595164e)) (q (w 0x1a3e3d384e702f2 0x16ec31484e11cd1 0x4a407a8d630b72 0xa143478a7302e2) (w 0x18a62ca8b2706b2 0x257c2ba84c309fd 0x174c2ec86a300a2 0x139c2ca879f1cde))) (q (q (w 0x113c20388869023 0x223624784910892 0x11bc6808f2d1cad 0x2b3c56389fd1e3e) (w 0x3ccc24548bb8f4e 0x2ea248cc3f711bb 0x311c7904c639dee 0x1dcc29587e29a5f)) (q (w 0x1aa4185895f0e8e 0x1d8461f88010d46 0x1e7c3df8f1f1a5e 0x34be5678ac713fa) (w 0x361e42b88c30915 0x14145d48e3707ee 0x22ec1e98d2e9b43 0x32bc23682d09177)))) (q (q (q (w 0x89c7508341066e 0x32be56389fd0b06 0x113c1708001013d 0x123c24880d501a6) (w 0x33fa000c8c31076 0x3dc77683810096 0x21dc0c5818d1db2 0xcac000809f90ae)) (q (w 0x38bc657899700e6 0x22144ec882f086a 0x27ec35a863b0c7e 0x19ec1ac8a71158a) (w 0x2a640bb867f0d0a 0x32ba000cacf1cee 0x72235ac1771c5e 0x38c475c80e70a3a))) (q (q (w 0x21a448e81870d82 0x3b6c47e8b6b10ba 0x265c35a89d90212 0x27ec038806b00e6) (w 0x28fc5518a71158a 0x265c19580d28393 0x38c44ec80490d6a 0x63476c80e90212)) (q (w 0x21744208b6b0316 0x27ec3608925123a 0x210651f8aa314e2 0x1ad425d8c6f13b1) (w 0x29c456289971d72 0x216c024818a995f 0xadc170887b01a2 0x1124227825d082e)))))) (q (q (q (q (q (w 0x123c2488381113a 0x20ec07b80fd021a 0xd9c45b8d471186 0x27ec4ec84350656) (w 0x2a641ac8a71158a 0x63241dcacf1cee 0x4244468cff99f6 0x158447088951076)) (q (w 0x7244208caf0656 0x19fc73b8a990002 0x2b144fd867b0d0a 0x28fc5678aa314e2) (w 0x7262f086288003 0x2764314c31d1e75 0xcdc5e187e89077 0x39d471587471083))) (q (q (w 0x1ad462d822705a6 0x1114224844f082e 0x232441d848f0922 0x27ec4fe8367124a) (w 0x265c2c18ac7158a 0x2b3c4ec843500e6 0x223658f87f89077 0x18a60398629132d)) (q (w 0x2f0e2478b890ff1 0x38ac3a383411081 0x1ad462d82271cea 0x265c56389fd088a) (w 0x2f0a420c43500e6 0x20ec35f85410c52 0x210403989970b06 0x72454c863f13b2)))) (q (q (q (w 0x318a314cacf0c5a 0x2c7c247831f064a 0x1afc492891b1192 0x276442086291d72) (w 0x18b4317863b0c7e 0x2b3c5388ac513f6 0x18a603981c91532 0x16a40c3858d1c61)) (q (w 0x24745b5892510ba 0x197c4af483b8d7a 0xc746644caf8ce6 0x39d435a4cc9932e) (w 0x332424788410ce6 0x276421a8381100e 0x232441d80f70212 0x160c31486bd124a))) (q (q (w 0x1c40358073132e 0x2b3c53889fb00ca 0x22ec568800106b2 0x29640ac817b054a) (w 0x2a1c51f81c91532 0x2762314cab71546 0x98415746b59e7a 0x5141d284170502)) (q (w 0x62c2228449089e 0x217443e848f0922 0x1f0c3f4483b9192 0x3cec19b8daa9083) (w 0x1afc2ae855f132e 0x10d435a883b124a 0xd9c316863f13b2 0x2b1c56289fb13fa))))) (q (q (q (q (w 0x2a641ac87a7159e 0x1ad441d4cc98392 0x249442e818d0212 0xd9c6648d2f8d7a) (w 0xd643d38ac513f6 0x318a664c1c91532 0xc7c1928eb916ba 0x1240684b5d8656)) (q (w 0x3b642488eed05c2 0x216c462818b031a 0xabc43d8879107e 0xe94444828104c2) (w 0x14142228449089e 0x27c461848f02ee 0x20ec49286bf1d72 0x18fc4ec843516ba))) (q (q (w 0x27ec1b3862f0c76 0x1e9c5678a71158a 0x18a46648d2f06b2 0xd6400081c91532) (w 0x27ec1b38a3f0f4e 0x22ec5688ab7158a 0x5ec1528aa302b2 0x1872000ca8714b2)) (q (w 0x3cf424740498bc2 0x276471c88571186 0x27ec31d863f0a0a 0x3cba04fca71158a) (w 0x391c1fb80d1902e 0x23f446488af0916 0x424038806b1db6 0x31bc25d8da08393)))) (q (q (q (w 0x160c79d89d90392 0xcac18f8325132e 0x29c456289fb063a 0x24ac28242e1813e) (w 0x215c4908e390d82 0x123c46088c3118e 0x12454c809f05c2 0xa940bd86850cfe)) (q (w 0x11345388ac513f6 0x39d4745404994b2 0x371c610409f8c5a 0x2e1c58487790f46) (w 0x249448d88af163e 0x29cc273809f0d7a 0x17842808b271ce2 0x11344fe82a50b2a))) (q (q (w 0x2a6431f86b4813f 0x1412170cacf013e 0x248471c86bf0a82 0x2f0c46188c710ae) (w 0x27ec31d82e1091e 0x2a647208a71158a 0xb862268acf013e 0xc7c19287bb082d)) (q (w 0x2c7c247848b170e 0x249448d81091192 0x2a6417086bd15be 0x11341e98049013e) (w 0xd9c5438001070a 0x2b3c55b8ac513f6 0x2a8c0ac88bb15a2 0x652c817b054a))))))) (q (q (q (q (q (q (w 0x12670f8d590ff1 0x27e7528e750ba9 0x2bbc58f8cd7071d 0xb8622f8e0a82b3) (w 0x2012280c9350569 0x1dd43ec461d88d6 0xb6c16a82d70dd2 0x37ba314caf515c2)) (q (w 0x1ad619f833508be 0xa2c3758ccd0565 0x114c444483b8db2 0x1f4c71e873d08a2) (w 0x216457a8aef10f2 0x20fe3d9885510a6 0x22ee213813b1d81 0x38625aec9350565))) (q (q (w 0x1d5a664c38f1d96 0x1ce47564cd7929a 0x3b544cb4d2f9c3e 0xb8419f842500e6) (w 0x351e4fe8ac70cf6 0x217443e8e5b0565 0x1e346acce1f127e 0x11ac40288030ea2)) (q (w 0x2b1c3cf82e1084a 0x1c4c55f828b13fa 0x2a8c724867b15a2 0x337e66f83929b43) (w 0x2b443cf8d471b41 0x1cec6df4d479546 0x206c54c85051db6 0x5140a3817f1d86)))) (q (q (q (w 0x36865388ac513f6 0x398c3e9881b03f9 0x249448e885d15ea 0x1bbc3be8f0a83fb) (w 0x25ac457892d0dce 0x146c28b87d312e2 0x36840fe86c11d72 0x2b144fd87b3039a)) (q (w 0x1cc035807114e2 0x1f943e0895e8ddf 0x128c22e87490152 0xd1c56389fd159e) (w 0x303c3734da18466 0x1b64373c5170fa6 0x1b0455f8eb90a36 0x27ec37781fd0f46))) (q (q (w 0x1ac0388a71158a 0x36840e687b300e6 0x276405c80bb18d6 0x8cc79d80e101be) (w 0x1cc4cb83470b06 0x2adc56389fd00ca 0x33e408281fc8ddf 0x7f6492885d031a)) (q (w 0x24b42f089751e55 0x1f4c637896b1532 0x1b0475c851b0a2e 0x160c79d89d903fa) (w 0x29c456289fb018e 0x38e454c40c7839a 0x51439d8ec30a0a 0x217457a818b0fa6))))) (q (q (q (q (w 0x2b144fd8925123a 0x4345df41fd94e2 0x3b0c44e8a99097a 0x27ec0a281470296) (w 0xd4c1c7497594e2 0x18a4765888708a2 0x2154429883f15de 0x141444a89750316)) (q (w 0x29c456289fb11c2 0x265c1a380c69b7f 0x7f43608dbf0ac2 0x1b9a063c1cd0f66) (w 0x2d7438241fd8e76 0x52c40d84dd04ce 0x1b9e14586d9028e 0x3b2c1c98451110d))) (q (q (w 0x214c41f8aef0c52 0x233c373818b10aa 0xa2c4708505112a 0x1cec0fe8c728c53) (w 0x1e8c55f86d90c52 0x27ec3d981cd018e 0x31e5518a71158a 0x30c27085690ab5)) (q (w 0x1f04168895f0ec6 0x1f9c3a387490f86 0x7f656389fd0fd6 0x257c2c384e10bb9) (w 0x145425d8c5b0b4e 0x514084850513b2 0x2dac0c5818d1c72 0x27ec492891d10ba)))) (q (q (q (w 0x38f2314ca71158a 0x2bbc43c83931992 0x2154429885915c2 0x238428289751c72) (w 0x20fe5388ac513f6 0x169c39c825d11f5 0x1e442c387e50702 0x39642d348fb8f16)) (q (w 0x21544298b6b15de 0x23ec2ee81450316 0x276462d895f09c2 0x12ec5df8c6f01ee) (w 0x39cc54c883f0a2a 0xc9c1308f10907f 0x3ae42828ba91c72 0x260c79d89d891f7))) (q (q (w 0x12ec2b08c6f132e 0x114c360855d11f6 0x2a64314883f08a2 0x29c456289fb1ce6) (w 0x18b4724867f0d0a 0x18a633d842903fa 0x2fa41c987f11c3d 0xa2c0c5885315de)) (q (w 0x141446786e6907f 0x1fc471446e791c2 0xacc70f8e7b05aa 0x21f45f48b1f116e) (w 0x249448d891f115e 0x52c0a3828b0d82 0x8cc25148b7907e 0x15844cb88fb868e)))))) (q (q (q (q (q (w 0x117441f86e7116e 0x1e8c3f28abf0e92 0x18b431487830f0e 0x31c567842903fa) (w 0x2b1c56289fb13fa 0x19fc342867b14e2 0x31e6a38aa31c92 0x734567842903f9)) (q (w 0x1bbc06341fd8c5a 0x39246a386850cfe 0x45518ab70cf6 0xc44ae40c7950e) (w 0x257c263857509fe 0x1aa42e785d11ace 0x3b244098db10d46 0x17464fe8359074e))) (q (q (w 0x1b6470f85450e09 0x1cc6ac46298516 0x200c4cb87510f1a 0xa2c2358ed5100a) (w 0xb8455f8425067e 0x1e7c56389fd0e26 0x2b442e88a3f0d5a 0x45518ab7054a)) (q (w 0x165427245d1950e 0x34bc3e944e58bc2 0x247448d8af517d2 0x1bbe3d981cd0d7a) (w 0x4a43e080b714e5 0x1fac2dc87e70e92 0xe0205bce6d158e 0x1e1c2da87e51e0a)))) (q (q (q (w 0x13842e984ff0f06 0x39c405b865b12be 0x2afc3778acf0852 0x16542f08b2709ca) (w 0x1947248ab7054a 0x1cc4cb8583068e 0x11442298886816f 0x1f4c3fb88170e7a)) (q (w 0x260e3898abe92eb 0x2f406f46ef8dde 0x1f0411f82d112be 0x27643a487470f86) (w 0x18b431f87eb0fce 0x2f61a38ac713fa 0x18a438288db09b9 0x246c42e8be91c72))) (q (q (w 0x2d7614586d9124a 0x137449589370e09 0x3ba446d86d91d72 0x368407044dd91e2) (w 0x10a41a3853b0466 0x2dac76d48f1959e 0x206c71c80fd10aa 0x1aec47884dd89ba)) (q (w 0x2afc14580bd16ba 0x1bbc56784290e26 0x27ec05b80bd9532 0x392455b8a71158a) (w 0x1942e88aa3018e 0x41a3806b00e2 0x2a1c03989970b06 0x51426b85d4816f))))) (q (q (q (q (w 0x2fa40c5870511e3 0x24ae492891b10ba 0x257a639c1cd0d79 0x1e0c3e085d309c2) (w 0x257c270809e9993 0x39c466487e70cb6 0x24ac6398acf0852 0x139455f86d90516)) (q (w 0x24ae2ca85e1164e 0x33e471d8ed912e9 0x246c42e8af5163e 0x7346398925123a) (w 0x29c456289fb0f66 0x2d7442e8cf8839b 0x7f435e8975924a 0x24ac54c8713157e))) (q (q (w 0x2dc5518a7113f6 0x45518ab71c92 0x39d205bc0c7150e 0x17843778acf1ce2) (w 0x160c1a38aa30b2a 0x29c456289fb017a 0x31c05b8e49156e 0x1c403285d11546)) (q (w 0x160c000834700d6 0x2f65438073132e 0x7f62b4857512bd 0x2b3c07b8c8918e5) (w 0x17842618e710b76 0x3ac45ae46ef8b2a 0x1e3431686bd124a 0x10a43a387e50fd6)))) (q (q (q (w 0x1bbc54c81cd159e 0x2f43898abf1cea 0x392455b8a7113f6 0x454380c7016e) (w 0x257a000c5d11546 0x160c75040b79796 0x265c7178347150e 0x87c10e89d914b2)) (q (w 0x2a8c000820d0426 0x2f61d68cb28003 0x50411380a514cd 0xb44009800b0682) (w 0x31941d0846d0542 0x2f40bb87c91bba 0x1e64152817b0e22 0xd6454289eb1ad2))) (q (q (w 0x14bc26940bd875a 0x4a4063c5b90b76 0x89c06c41cd801a 0x143c05d85710cee) (w 0x1bbe6128c708ba3 0x1f2c2e8871109e5 0x1f0c3f245d18d66 0x1dc41688c471257)) (q (w 0x15c406d8341066e 0x174454484f10176 0x16e42dd852f0076 0x17c0e688df027a) (w 0x16542f185d70ba6 0x13c654289eb0f32 0x13722e8ce3f15b5 0x14fc35e44dd8516)))))))) (q (q (q (q (q (q (q (w 0x2d7436084dd14cf 0x1c431e87111502 0x2a0c4f4807300d6 0xc5c7094c2594be) (w 0x31ce78f8e51187e 0x38e4578caf11c8d 0x32264708505113a 0x316c008801511bd)) (q (w 0x3b6a664ca851c5e 0x1c408481c90886 0x137436041c980d6 0x33243ae8a8116ba) (w 0x145431d81c91396 0x1c4342867f1912 0x27a46b4807300d6 0x7262268a5f1506))) (q (q (w 0x14ec3f587471991 0x18ec4e58c89086a 0x1ac038862d0c7e 0x110e52f8a8313d2) (w 0x23244578e1b091d 0x2b7c35e817f124a 0x724221ce410886 0x2a246398a8b089a)) (q (w 0x1e642788a79184a 0x29fc6b480650002 0x7265198a8513d6 0x3c042478e4701a1) (w 0x2b6c4be88c9115e 0x190c75c40d1889a 0x36a458444f18c66 0x246c4578be9163e)))) (q (q (q (w 0x1d4c27886bd124a 0x1b6414580491052 0x39b44e587111502 0x1cc3cc85950bc6) (w 0x297c0688a89089a 0x1c403589e91506 0x1242218a788093 0x2a2c22680d11512)) (q (w 0x28cc0e4867b0d5a 0x1ac0388001017a 0x2a0c4f48a4914fe 0x3adc655404994be) (w 0x21e4461848b07e6 0xa040c6885910ae 0x31941d0844501ee 0x27ac3cc81770f92))) (q (q (w 0x28cc1d68359150a 0x333c13d40bd9492 0x123a0e4c3ad1956 0x1d243f2444399fe) (w 0x3132278c2d1188e 0x4426948298f66 0x12405e80009613 0xe4c1458a80817b)) (q (w 0x13cc3af8805088a 0x2bbc0ba85d30e22 0x175c0a2818b10a6 0x30962ca87990bc6) (w 0x3bfc37584a91311 0x1df41a98283054e 0x2fac24782510ef2 0x2a2c226838f0726))))) (q (q (q (q (w 0x2c7c577885515c2 0x215c48f88c310a6 0x178c2eb81450316 0x309453f85950f32) (w 0x247e457893e84a3 0x11e47054c25871a 0x19142058c7a9913 0x320e641848a98f7)) (q (w 0x34be342867f1129 0x399c67c82ad0565 0x186a156c85d10fa 0x19fc470461b863e) (w 0x25f43fa4d478d0a 0x14144a682ad0eae 0xab633f86851a5e 0x2b8437582611c51))) (q (q (w 0x25dc3be88af10fa 0x1d5e3fb8c4112fa 0x385444e8af10315 0x35663888a9295e3) (w 0x2924000825114f1 0x389a128c0bd0092 0x377c1f2893f08fe 0x1d443d882d30c7a)) (q (w 0x20144018e0b1512 0x27a4222844b1ca2 0xa2c52f89eb1506 0x99c25e883a87cb) (w 0x14fc7a1832b09ba 0x2a2431e86bd0d82 0x337c0a58b5d18e6 0x1c44540828b07ca)))) (q (q (q (w 0x27ac54189e90f32 0x31021f2ca5f150a 0x220c6b3c7bb06a6 0x12f425d8af11a8e) (w 0xb2578ccdf0296 0x1eec156402d8c7a 0x1a1466f8ba90dce 0x2a0426e88b6855b)) (q (w 0x1f9c3ae810d0f1a 0x18ec7918cc9177e 0x316c21a82ad0a2a 0x3904342802d1512) (w 0x38bc18e8cdf0296 0x2bc463789cb044e 0x2a0c52f861b064a 0x3d0c195898b13d2))) (q (q (w 0x105c603402d889a 0x1d5c3bc87b30f76 0xc945788c6f005a 0x27a41b3861b1e86) (w 0x52c0a38a5f1506 0xf94545844d19be 0x2b7c08680d0805b 0x10d45e58cc881a3)) (q (w 0x18fc0848ade855b 0x13763888a8087cb 0x16aa016c02d0516 0x2e7c439461b96d6) (w 0xad461684868eaf 0x2bc666686ea916f 0x239e566801911cd 0x29fa446c88d1235)))))) (q (q (q (q (q (w 0x23ca016c001005a 0x1c445294acd92a6 0x9440168a48977f 0x3032016c0bd0092) (w 0x2c7c66e4251889a 0x178c2dc4c2d95de 0x18b453c8c6f8b2a 0x246c0c686bd01ee)) (q (w 0x9446068c2d10a6 0x2128c0010cf6 0x2924128828b09ba 0x94601680bd0092) (w 0xaca5b9cb730d79 0x1aac1564cc990f2 0x18f4156ca891396 0x246c0c686bd0212))) (q (q (w 0x19ec2268c2d10a6 0xab431e80d0985b 0x11341f28a8314be 0x30b4144824f0cf6) (w 0x10d45e540d1981a 0x9440688a48849f 0xb602480bd005a 0x1b6414585010e09)) (q (w 0x2f6673818a8093 0x7ac06c40d1856a 0xc5c635425183fe 0x8cc6b88d9f1a92) (w 0x2a144f58d69055b 0x18f435e4c2d877e 0xcfc235849e999b 0x2a144f582e1084a)))) (q (q (q (w 0x339e2b086c099bb 0x52c3738b5d0c76 0x19fe342867f107e 0x2a244e5822914dd) (w 0x2a144f5863d0c7e 0x25d433f86bc8dcf 0x2a2c156898b0dce 0x2a046168e4319ba)) (q (w 0x27ac5428a5f1a4e 0xa9453f89e91506 0xb41df87111966 0x1af233fc0010f32) (w 0xcd4168483f8c8a 0x9541bd4b5d867e 0x3c7c22f4c2d84b2 0x35263c6837e99bb))) (q (q (w 0x5026cfcc0d0cfd 0x1d2400987eb03ae 0x189c39b8ccf1d82 0x116c63582d10542) (w 0x37741d08d810f26 0x28cc36e83590f92 0x300c1df8711150a 0x173465982a502f6)) (q (w 0xefc3cc87af0b9e 0x1b9c35e41d78fda 0x297c6938a8112ea 0xefc1528a7f13d2) (w 0x75c33d80010e22 0xefc659867f1b3e 0x1afa016c001005a 0x29020ebc18d0746))))) (q (q (q (q (w 0x4f400d43a38c7a 0x87c52445cd8276 0x2a14156898a8b9f 0x173c1df82ad93d6) (w 0xb6000802d043a 0x173e27084e71329 0xe3a33fc33701b9 0x2c9a373c8bf15de)) (q (w 0x308c24849758b2a 0x138435585d2932b 0x173609485cc950b 0x336a0acc44d02b1) (w 0x1cd436e4c0390ae 0x1cd65b685a88dbb 0x29ac1be4cdb8d7a 0x36361f98d8c94d7))) (q (q (w 0xb600087210059 0x367e27381790ba9 0x1fca6d0c59d0969 0x1fca5adc6bd16b6) (w 0xefc3d74da98f66 0x371e05381e49b7f 0x2c5a6f7c7611001 0x3726f8c7470cda)) (q (w 0x200270cc3370172 0x29ea70dc76108f2 0x11cc6d3402d805a 0x4ec65f837c9b4f) (w 0xb439080009c4f 0xb63908a7a8003 0xdea714c7210c0d 0x1e1c3f28a6b1e0a)))) (q (q (q (w 0x2ec4af4e2b8f06 0x38de76b848e9c67 0x1afa71cc53109a5 0x1d643804e3b9dbe) (w 0x130446989429c7b 0x299c3604e3f8e7e 0x112c147838c94cf 0x38541488390851f)) (q (w 0x390e4438883102e 0x39462a0853d0e01 0xbc06e4e3b9c76 0xca42484e5781be) (w 0x396e36c89d49cb3 0x16ba731c6a30ba5 0x1f52733c4bd021a 0x154c2794e69880a))) (q (q (w 0x1cda384c7090aa7 0x17bc3d743ef87de 0xbc05747378f32 0x2e4017c0dd01be) (w 0x33ae10c8cea815f 0x39ce34f85670da9 0x1f9a73dc7a11a01 0x18045d74e898d8e)) (q (w 0x3a6633185be9d17 0xc32750c7430fc5 0x35b2186c4650f42 0x1dbc3f14d539aa6) (w 0x3ab602982a09d47 0x1b42758c6010f5d 0x2f7c2d64eb78c5a 0x5ac0cf4ec19262))))))) (q (q (q (q (q (q (w 0x1e743ad86b49d97 0x3b7e38487fe9d9b 0x1f92774c60117ed 0x682776c4a70ee2) (w 0x171a77bc3a100a6 0x2d442e34f058eee 0x5ac2eb4b518d7a 0x127c3b583ca9e23)) (q (w 0x3c6668087611bfe 0x3c863d98c4b12ed 0x3c8e322841115b6 0x1762795c7490fd5) (w 0x12d2796c16b17da 0x15442794f338102 0x3cde2ec8f358bae 0x68a79dc7990b3a))) (q (q (w 0x1e41168f3d82c2 0x241c22f84a09e7f 0x3d163168b509e87 0x3d1e02086f504f5) (w 0x3d260cf80510349 0x3d2e626877716a1 0x233640588cd0981 0x9ea57bcaf70fb5)) (q (w 0x3827a6c37f19a2 0xcfc5dc4f4f814a 0x1ffe3b487fe9ea3 0x66a7a9c78d1005) (w 0x35a7aac12b0106 0x37627abc0b90612 0x16542ec4dd9862e 0x1e6c6fc87c89eb3)))) (q (q (q (w 0x337478c4df986b2 0x3d6e02e82a099bb 0x2d027aec2810735 0x1af27afc42f0ce2) (w 0x1dc424f4c6198c2 0x172c5b287009ec3 0x3d965b287049ec7 0x37a27b3c5950b6d)) (q (w 0xfcc0e74f698f2a 0x200c6ec87c69ed7 0x3d1a7b6c46f100a 0xc241504f4799a2) (w 0x3dc633187ea9edf 0x2b727b9cd8b0b55 0x10c46584f758cf6 0x3dde09b82769963))) (q (q (w 0x7e60f681f903bd 0x19f47bcc58f16a1 0x3b442484f7b8c62 0x15fc36a4ed18812) (w 0x16a27bfc5e71efb 0x172230cc6110c32 0xeec5cd4f81829e 0x3e161a683729f07)) (q (w 0xdcc786cf0d1141 0x16dc01f85b89f0f 0x22ac49d87049f13 0x3e3610986c09f17) (w 0x16ba7c7c21f030d 0x2c2a7c8c1090c7e 0x33aa7c9c683089a 0x2f341b94ceb8d06))))) (q (q (q (q (w 0x3e5e3b088049f2b 0xc6640283190415 0x1b325a1c5f51685 0x16fa7ccc57f0bce) (w 0x1b4a7cdc1390996 0x192c3774f9d8b0a 0x1e746e14f9f8816 0x16542f28b1c9b87)) (q (w 0x1d7c34e88049f43 0x3e9608a83729f47 0x1faa7d3c7a30bb1 0x8bc0cf4fa9885e) (w 0x3eb621787e69f57 0x201237bc6f70b79 0x1abc4024faf8d42 0x10b43f24fb18ebe))) (q (q (w 0x2fea7d9c74f0f7e 0x25844844fb58f7e 0x12bc2548c5e92c3 0x34fe69f89329f6f) (w 0x386a7dcc72114bd 0x11e46b54fbb8f7e 0x1b527dec7950f7e 0x209c4994fbf8ade)) (q (w 0x3f0e11784a09f83 0x15462eb85510bb1 0x3f163cc85e30bad 0xdf260cc22d1831) (w 0x4246744fc78786 0x254c44c83729f93 0x2e062f48b809f97 0x1cda7e6c3bf06f9)))) (q (q (q (w 0x225c4534fcf8792 0x3f4e2f98dfa9fa3 0x3f562dc852f0b75 0x3eda754cea90b71) (w 0x1aa47e24fb795c2 0x3f66373848a9faf 0x3f6e1e4823b033d 0x2e1a7eec32b091d)) (q (w 0xf243d74b878f66 0x3f861a688969fbf 0xdd27f1c2430da5 0x8d436a4fe5904e) (w 0x3fa60ba8b1a9fcf 0x3fae2e9805f0bad 0x13b60ba84ed0ba9 0x1e642ca85e31fd5))) (q (q (w 0x3fbe0ba85dc9fdb 0x1b5a7f8c05d0bb1 0x8ac3684ff38af2 0x2ce31680b29feb) (w 0x3fde49f88af1841 0x2e1a5dec28b1779 0x17847384ff98d06 0x4bc5c94ffb8b2a)) (q (w 0x3ffe2ca85e51ffb 0x128a800c41106e5 0x1e2c7f5476b8ed6 0x37143f550038f06) (w 0x4016108848a9b8b 0x1b3a803c69b1d0d 0xd3480050098af2 0x6741de8142a003)))))) (q (q (q (q (q (w 0x15cc367500b8346 0x403e34c8f7ea01b 0x1b327c1c4291f05 0x16642dc50118d32) (w 0x24ae3a1892aa027 0x1b3a80ac30b0ee5 0x1a445f750178d3e 0x40667ca85aa97df)) (q (w 0x16dc80dc78b0fc5 0x1b52296c5290a5a 0x8ac367501d8492 0x11341c7501f8cd2) (w 0x3f9e3508fe6a043 0x31ba811c59b1fd5 0x29c0705025825e 0x2e9a814c57d204f))) (q (q (w 0x10d46dc502b886a 0x3ee4538502d8f7e 0x40c61528726a05f 0x174a819c2190915) (w 0x13247b3503589e6 0x322e2cd8c8a8993 0x175a7b3c4450749 0x2040d150378b36)) (q (w 0x59c77b503982ce 0x40ee11e819e9def 0x3a8281ec7a70749 0x1e84678503f8f7e) (w 0x11dc7a98b6899e3 0x41062fd87ae9ea7 0xdfa821c6630b6d 0x8c40cf5045826a)))) (q (q (q (w 0x14c02a8f2ca08f 0x1e9c6964f2d8f4e 0x3b163d08ec49a5b 0x41063cd83b92081) (w 0x3c6a824c23d0335 0x11dc1d24f1b8d3a 0x1014245504b8f42 0x413e04384fea09b)) (q (w 0xe42828c10f15fd 0x644715053961e 0x2a5e54b80150022 0x32fc710c4711c41) (w 0xd0419b82d10f8e 0x175c2778da0a0ab 0x77a6d0c7a30baa 0x311282bc669014e))) (q (q (w 0xa3c1c8844701ca 0x1adc620428f871a 0x11343d98c071836 0xce61988338a0b3) (w 0x416e29286110a09 0x2ea25bcc7a316f1 0x37aa82ec45108a6 0x4ec1bf4deb8ad6)) (q (w 0x2d6a82fc359075a 0x2102830c63d0f66 0x206a420c2d10846 0x330a831c103022e) (w 0x4a440e50658c7a 0x166c5f750678b32 0xfb40df4bef8cae 0x159c2b98014a0d3))))) (q (q (q (q (w 0x39ee2378e7aa0d7 0x2bbc0a78b0f071d 0xf9c168506d95da 0x1f9c3f182f520df) (w 0xec40b1839aa0e3 0xc415d50739a66 0x25641b95075807a 0x1e7c2cd8e6292b3)) (q (w 0x41a683482049cc7 0x1e142fd81230b75 0x1ecc2088c14a0ef 0x67c0478604982b) (w 0x19845c250798336 0x54c73e826ca0f7 0x221c441881710de 0xdc416f87da84db))) (q (q (w 0x21be57a8bc7081e 0x27a283ec53d09bd 0x102c62649e98e42 0x361c0c3507f8c8a) (w 0x33de67b87049b0f 0x110e039832b0885 0x27ea840c3ad1d15 0x17844ba49e993d2)) (q (w 0xa54239839a92eb 0x369e3d28da693f7 0x37a841c7390dd1 0x171a842c585048e) (w 0x1cc0c64b839706 0x422679681a2a10f 0xdfa845c7470795 0x321c2e3508d8f22)))) (q (q (q (w 0x423e2228e4e990f 0x42463ad879d1a01 0x1fd2849c3c30e6d 0x2fda84ac44d1152) (w 0x1a0c3f950978bd2 0x18f458c50998f66 0x426e107818c9633 0x3d0c4838dc118d5)) (q (w 0x3d0e2ff8ba09b83 0x3a2a84ec3f317c5 0x19ac3f34e8b8772 0x42863c585bca13f) (w 0x3f0a69ec0f71a79 0x1d846ff50a3878a 0x429e049819ca14b 0x1b5a854c54d0dad))) (q (q (w 0x3162855c57f0be2 0x3bfe77f853d0eee 0x16a2856c35f1b59 0x25c43eb50af979a) (w 0x18f441050b18f66 0xf1404481a4a167 0x42de03282b2a16b 0x371285cc5851b21)) (q (w 0x161436a4dc58cce 0x10bc5e550bb848e 0x42fe1f984a6a17b 0x430612085811cfd) (w 0x37e2129c4af04a5 0x16547e244af875a 0x3f162f390069bf3 0x269a264c5e10991)))))))))) (q (q (q (q (w 0xd1c76a49a78752 0x3f5e2ca8fd69dab 0x2e02296c52b0a59 0x90482b4b818f32) (w 0x415e394905aa00f 0x3b4a285c65b0a15 0x4c79d4ed38c8e 0x36061d38d809e77)) (q (w 0x204263dc21918f5 0x86c22148118bc2 0x3db63d08f6c8887 0x38921f2c21307c9) (w 0x16640e64e258452 0x32ee28c8cba839b 0x3892639c79f18e5 0x2444cb4e25885e))) (q (q (w 0x9bc773505b9432 0x18bc31d8504a187 0x317e36c8c5ea18b 0x39e64f481051cf1) (w 0x1bda815c66b2055 0x1f9c3f58ef10f16 0x1bde09d84350ce2 0xdf402082b904f5)) (q (w 0x1e2c3c682f10b7a 0x10d45e08ef10fd6 0x26a215cc6710276 0x212462250c79ad2) (w 0xdc417e83d901ca 0x31741c882b106ea 0xd34457887d104e 0xdc2622c9e90516)))) (q (q (q (w 0x209c62282b105ae 0xb5e145834d10fa 0x3b5c18287570561 0x205a3abce1f0516) (w 0xe44014884901ca 0x2b8457783750dd6 0xd3443a8873178e 0xa2c13286d9205e)) (q (w 0x841ba4c4593d2 0x40bc1a6882705ae 0x1ed42c688b285af 0x148475e8817097e) (w 0x1bac3748989004a 0xac402382d71266 0x234c4a08c450566 0x18a481788871046))) (w 0x1d5c36c828b0e0a 0x387c3958265069a 0x75793d2 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(2,101715093749800),(4,14794586003383372529668),(8,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(22,16711860310),(23,515044718053547161499015979150),(36,31133566412661804285370376),(79,9150557956290641444996),(87,515044718053560678895236382865),(89,1013431976446206045),(91,9335169513865214394525),(94,1337586683192983560),(99,68916741670855888258367620),(104,14508622639543973983731720),(116,12544200348019135275027),(117,126033542186047456325828627),(142,1703885830509216145508482672541700),(172,15237582613718174720022),(194,227806659927586938473215590408),(219,9224371956933029240979),(228,75264044833085625088704680),(230,8412688192242479177875),(235,29319919473846178935898120),(252,8228238735114278961292),(254,136354073288905),(294,2988723844902211919876),(295,139101979713693),(296,7674705805214861066376),(297,224307217989731),(310,231979223440663917566649080893901694027242964015792132),(313,828761848849604741),(315,8449437547608159715461),(316,810742502202318980),(317,1026915284316102788),(318,1026919682362613892),(319,1026919682631049348),(322,74961592143371466979074180),(327,28317776302989068784107580284684427742769634656260),(329,10847144907794660253702),(336,1035923583082487942),(337,1035927981128999046),(342,900826040695693328),(348,1139536064345972893),(354,14794766160564486242338),(359,8412562077158187901096),(363,71951726636971100703095590799884451849),(368,77078097852481246535712930),(387,124825649438156246720233486),(390,631425893227580087885358186656),(396,9408839381174497575062),(407,262462633281657466569179283472),(412,8633945523490613698722),(414,8633945523490613641361),(427,14905230450026009223186),(434,837769598330101906),(439,1866130252360779871084523250941964),(458,255041945254946268964603609110),(461,855785096552431766),(465,9297978721614351212598),(480,101715093651496),(485,140204713017532),(498,38386973864499874327928857),(503,1144052860663316671),(511,1711436584052023325),(522,117268165960611931365933084),(523,2515281252579394438835855339831324),(525,8633945525139679756445),(529,9335106447525364908189),(541,9298023808193998979227),(542,1135012671898681500),(544,1135011022027219100),(545,2398355975300804935697),(556,14757962747159199006766),(558,1053948428495978658),(559,9408893426020367302818),(567,9408893424920318804130),(573,9371810785588281720979),(576,38388006895679902000398401),(585,107605761626495690282967060),(599,1121500773102297223),(600,887298196832829572),(601,896305396087570564),(602,950348591616016516),(603,124804368744580),(607,1459212463857246212),(608,1459221259950268420),(612,1031445275377049801),(617,1026932878649892996),(618,1026937276964839556),(622,16711745638),(623,1468229558850871302),(626,1040453574143418569),(630,999917878962151559),(632,76473782516606729610182818),(633,1035941177416278150),(634,1035945575865442438),(640,1616818657256849416),(642,15053020595190753755202),(644,923326993851793540),(645,1139531116745236680),(646,932334193106534532),(648,986377388634980484),(649,119860593524899),(662,1139529467276435661),(680,9076770979996205965462),(681,1076486768202145926),(720,981902380739747986),(742,959366236432547868),(743,579421832775745762476176982148),(744,38388006895683750760792096),(746,999917878962077846),(749,1148536666665328775),(779,12986944727088527310875),(780,1531276106215890964),(781,1878047779361161236),(782,140203706269889),(783,124826092304153396034289690),(785,9076816019291618558130),(788,13208332683068297371689),(831,7674633752568625479820),(839,7969961829224622252167),(858,77078097870502242115002530),(877,756685010740740136),(878,15436906723),(883,1445689568937787414),(887,38388006873149807692054560),(889,76473745600617077198487733),(891,1139536614101786781),(900,131405062922374),(920,76471679362599595298521236),(921,1144045712428351662),(922,1589821251701587988),(923,136903627571353),(927,1639370194458083372),(928,1639378441399271468),(939,886396201694690895436865437737),(940,1648386740299874350),(942,127008023109777),(947,1013428127551529110),(949,8818611126460476784800),(960,1927607717301207090),(995,1148555905367113890),(996,1121500773102297238),(1023,1148555360443670750),(1026,140203706269886),(1027,125355601207437),(1029,14351864145614343290884),(1030,8191210140627708854419),(1031,14499438098204019703812),(1032,9408956488511255027847),(1033,1148524020133961878),(1034,124824616366432827151122451),(1035,14942159955973048942596),(1036,3318039),(1037,15089733908562725355524),(1038,7748447747163028619411),(1039,15385147558008749203476),(1040,4612100396326377136148),(1041,14352044302795457003554),(1042,562996686222671901),(1043,3547445),(1044,38388006895683750760775712),(1046,3350793),(1049,3318029),(1050,3350797),(1051,9408708756992618053774),(1052,3350799),(1053,31133566403654604560826376),(1054,3481873),(1055,12987070831177568092189),(1056,626468995135826796303411855517),(1057,14499618255385133416482),(1058,2150091414754444278743078294274066),(1060,1612345298024325127),(1061,14462490561363849658374),(1062,1112492474201571476),(1064,139104060145843),(1067,3449113),(1069,3514649),(1070,3547417),(1071,3219739),(1073,3318043),(1075,3514653),(1076,3547421),(1077,3318049),(1078,28318010464902690997973752619012672195767316824068),(1079,15385147558008279416877),(1083,3449129),(1084,3481897),(1086,3547433),(1087,14757656497436332810258),(1088,126035017979635242799349786),(1089,14610298719827390726178),(1090,14352044320389790793794),(1091,14905446625006743552034),(1092,15089914065743839068194),(1093,14499618272979467206722),(1094,1589840494832894014),(1097,14794766178158820032578),(1098,14942340130748496445506),(1099,1878068121400131634),(1101,29319919505397767626555414),(1102,14647012050793696116740),(1105,1026930671908069381),(1106,2548009),(1108,3137847),(1111,3547447),(1112,1896082519909613618),(1113,1945622115810689074),(1114,311992928795602618697247981602),(1115,160950945671128946658892840968),(1117,959372835784401053),(1118,8634103167071704154212),(1124,3547457),(1125,3252549),(1126,247610979993596671374374518788),(1127,3252551),(1128,3285317),(1129,3318085),(1131,3318087),(1132,3318097),(1134,38387896201692564689485856),(1135,109960961769604),(1136,14610298737421724516418),(1137,954843394345042004),(1138,981897982156210240),(1139,1144034165945630846),(1143,981902380337037398),(1144,999917878961037335),(1146,255046176864317366631439581204),(1147,1873515038850056200),(1149,106115624304785),(1151,1860038328989663302),(1153,12544222866021097578525),(1155,869295895300382880),(1157,819735405523927094),(1162,684627416702812184),(1163,1008886589873487968),(1164,314473645684265489936201023517),(1167,2941239),(1168,3514721),(1169,810728206269186100),(1171,657604719426961424),(1173,139103590383803),(1174,3449189),(1175,3481957),(1178,2941225),(1180,3449191),(1181,3481959),(1182,579414275845580449135289696413),(1189,70730683699002957085638806),(1192,13134568224770857803817),(1193,1860053722890649650),(1194,15385039458423552778281),(1195,1134992872366907445),(1196,419245489656327939787882393938688118669316),(1197,419245489656327939787882393942537349005318),(1198,68915560935102388437680265),(1199,136354073264332),(1200,1544768760739938326),(1201,1724912745834758166),(1203,7674624745369370738828),(1204,1139548160584810669),(1209,3137877),(1210,968391031363379333),(1217,16644644966),(1226,1715907196182986784),(1235,824258248953725061),(1248,810733703222796349),(1251,88515182559248),(1252,1013431976714764495),(1267,1148541614803321039),(1268,35),(1276,38386863152510234679238678),(1277,828762948495548566),(1281,8191327264457543041159),(1284,1391671665264181284),(1287,9371909852130196578344),(1295,6641553030194527731764),(1296,9408708773486836179104),(1298,689132662241525788),(1304,19647258416744840498020384),(1315,579414275993158909172884177041),(1323,1603372184301772868),(1328,7121271975400449630368),(1330,990909030103941189),(1331,1585320401323024416),(1333,846777897163571333),(1335,5132029054578151165235470724776096),(1337,136349240836228),(1339,1747442840008957956),(1346,9076770979996205965513),(1355,981901280825409620),(1360,869298094457921712),(1382,1535794549719973938),(1386,12618036870511105556559),(1387,9076653869361651949718),(1388,6936804533563372576901),(1389,1720444885033271358),(1390,1540282755446382614),(1391,314466089898014508338383159316),(1392,3416421),(1393,28412966809682178847457288),(1394,11363577188362316300313),(1395,11363577188362450542617),(1396,869294245831483545),(1397,9408812373322977894598),(1398,3383639),(1399,3383607),(1400,1337624621243465764),(1401,25691961310803128658108438),(1402,3416445),(1403,37782916796576829731733536),(1404,37783433354953239219109920),(1405,37783433323428041827393568),(1406,1720444882952634419),(1407,10330568524683647590420),(1408,140203706269907),(1409,2150145892881844370974053398265860),(1410,2810137),(1411,1265563178176757782),(1412,70730573144651400432124101),(1413,12655038443398636167190),(1414,9150274186628532019249),(1415,1540282755446104086),(1416,1130524467246309524),(1417,9335115471769868869780),(1418,1396149973036736534),(1419,140204713017564),(1420,12544348973408069525524),(1421,9408852906269715611798),(1422,1148536666665402521),(1423,3383679),(1424,3137917),(1425,140200014946457),(1426,7969952822025367224453),(1427,7969952822025367494789),(1428,11363464594523139842073),(1429,1148557007965921461),(1430,139104798736604),(1431,8302007711854148894856),(1432,7969862735735947444360),(1433,14094442945646938538046),(1434,1612349146651205702),(1435,136903761535060),(1436,14563876948),(1437,14563311640),(1438,14563876960),(1439,14563409944),(1440,140204712886460),(1441,8302025742199402438809),(1442,136901412290614),(1443,3468402264857574031380),(1444,136350247157824),(1445,75264340107094342987923580),(1446,2531613),(1447,1400652473018236948),(1448,29319919527919614859411478),(1449,17047691390),(1450,136903694680190),(1451,9408695258289840373902),(1452,12950091770787864870978),(1453,38387896273767753061204000),(1454,1053948428160475298),(1455,8302007694811517321352),(1456,3449141),(1457,1148555360443490497),(1458,2941271),(1459,2548021),(1460,1148519072331612310),(1461,3416405),(1462,2892117),(1463,10201366552),(1464,29319919527919614859722784),(1465,1445708813008863264),(1466,2629941),(1467,7932955736791659724950),(1468,1040449725718405270),(1469,101709120864280),(1470,3449173),(1471,1866192158128120523177374324523020),(1472,1121520016703504534),(1473,115465033918161135642271766),(1474,8117540287063797637321),(1475,14093884498192558989367),(1476,3137857),(1477,2629943),(1478,7010469897823791005838),(1479,1445688469291827220),(1480,160950945671151468505186172948),(1481,9335025395928627650708),(1482,1112492474403037332),(1483,119309092462644),(1484,8117540287063462060180),(1485,869298094524932256),(1486,8191061518541202309262),(1487,1860020734655873062),(1488,1013430876934578336),(1489,11363577185613537116185),(1490,1116976830227316788),(1491,139103590645948),(1492,2150158270771006118241827568320546),(1493,136903694934200),(1494,118760679080022),(1495,136903694680247),(1496,846777897163399315),(1497,959370087072440467),(1498,7933005284632488460420),(1499,1139548159443738805),(1500,1148524020201029785),(1501,139104998891581),(1502,314467903397401868480129982505),(1503,136902083395648),(1504,1139548159443640477),(1505,38387453479834795660148768),(1506,1053947328648847525),(1507,3416373),(1508,139102986543292),(1509,139101979771037),(1510,2793781),(1511,1535756613347213332),(1512,25692699239112873404039188),(1513,25692699239113973116993556),(1514,14563876950),(1515,2924885),(1516,30528992889958886600376340),(1517,9334881264245931221140),(1518,1391648023012311072),(1519,3514709),(1520,9076770979995400429718),(1521,139102986403949),(1522,68010047053911997807755400),(1523,1013428677844189334),(1524,3383655),(1525,1720444883154198590),(1526,950360688727212182),(1527,1139534415481462938),(1528,7010483406423381401742),(1529,9335065933273479381197),(1530,15384967400829514850324),(1531,140204444418232),(1532,1148541614534819993),(1533,1139548159779184797),(1534,115465033918152339079282710),(1535,703187724824897537175839735820),(1536,7932928714643804045462),(1537,1265547233580154912),(1538,9334921797191997825177),(1539,38385793119740276106379296),(1540,1860016886029533206),(1541,3121461),(1542,122609976541310),(1543,3121509),(1544,1391681012522254396),(1545,37783433282875301464145940),(1546,14020097521897922011165),(1547,7969952819276588228756),(1548,7969898747490334834833),(1549,314474552304843223513463930918),(1550,1121498015665127448),(1551,9187433413538822406168),(1552,11437553318590417354790),(1553,3121473),(1554,1616826354777866278),(1555,2793769),(1556,1391638675888324644),(1557,65288783381671362859958405),(1558,103366442524835),(1559,9371954918370892693659),(1560,1445724208050700348),(1561,37783433282875301464260644),(1562,314466088827936701284025155613),(1563,1387154318989631508),(1564,274854729019115366590001463342),(1565,3449175),(1566,1724930340168548422),(1567,1148557009711120606),(1568,38387896201690914952200230),(1569,2150158270771006118228631549427716),(1571,9335106447525834768546),(1572,10920783262552881692677),(1573,1878069772278267964),(1574,37783433305411993916112928),(1575,37783433305410893599178784),(1576,1387141674270367780),(1577,262473514794756239832709087236),(1578,1603349094557589540),(1579,1121496924677243028),(1580,12618144956902162448454),(1581,139102919516317),(1582,1396149973036736550),(1583,13134545706772720951337),(1584,38387896215219308503482400),(1585,4259615213975922570278424086425014243451830306),(1586,609137228278080628430688403604),(1587,3121495),(1588,3514711),(1589,8633945525140149616802),(1590,10920927384338698674214),(1591,1121517267924459668),(1592,1711437685778513980),(1593,77078356106898279945904290),(1594,70729281719431206230294685),(1595,29319919527907518889558048),(1596,1927574729066332182),(1597,4612235510912603635741),(1598,19647332235247982129479712),(1599,19647332235247982129446932),(1600,1544788004811014176),(1601,37783433354935644885319712),(1602,37783433354935644281241632),(1603,28412966863738020437475350),(1604,9408947485157740609698),(1605,1108005919353659542),(1606,8633945522391034904733),(1607,810733700538114069),(1608,3121493),(1609,114860497212360430753120276),(1610,38386973855493776128655380),(1611,869298094524981415),(1612,1531274456545517588),(1613,1139516820342235293),(1614,9076667380160534036630),(1615,8191210155471317213334),(1616,10330361346455935041553),(1617,1396198901773951014),(1618,4612100396326712680473),(1619,63473212966838806576712375464853078050),(1620,14020088513049064480837),(1621,846777897297813668),(1622,1950092727203282982),(1623,1139547059999326365),(1624,8449437548707872874653),(1625,136903627808952),(1626,1396170314471628838),(1627,37783433251362199170162708),(1628,37783433354950489835978772),(1629,14021128846212858519629),(1630,623979815286658158755778363540),(1631,8633927506343123763357),(1632,1711436584052219964),(1633,15385147558010427047996),(1634,1148538865957093533),(1635,2531609),(1636,1914052384171261960),(1637,900805693085523989),(1638,12987070831177568526368),(1639,1121499673590669445),(1640,828761849185280148),(1641,11400659830442998251558),(1642,11363577184513824161817),(1643,1819515279198765102),(1644,1121499673590669476),(1645,29319919527918515347783700),(1646,631425893670486598186979205282),(1647,18740379517029239962648584),(1648,2793753),(1649,1265558230038773780),(1650,1878051627853299732),(1651,12986944727638081798161),(1652,26297272838392927807021076),(1653,106390158035979087915786269),(1654,12986944728738600034329),(1655,26297162157928486757777430),(1656,1148555359906676919),(1657,1535745066797285396),(1658,27808430166941764950343700),(1659,31133455808773400576704534),(1660,10330424401798990340103),(1661,2629913),(1662,38386973855493775927328800),(1663,1445673074249859080),(1664,1148557009711120574),(1665,12618144956902162473030),(1666,1396220891536605206),(1667,1396146124611698710),(1668,1540278906014556182),(1669,19647258394216945212899336),(1670,38388006873149807557795872),(1671,10330415389651463372805),(1672,10920927384338228887560),(1673,8117414157133615890579),(1674,62870636653085369849487502),(1675,1711436584052031539),(1676,114859316620739711664037908),(1677,8449599696438547349637),(1678,7748434238013413949587),(1679,7859258829189088985235),(1680,15790975927630359339028),(1681,7969822190145161576581),(1682,62870046267194771252543621),(1683,16711843924),(1684,8117553784115428565140),(1685,1531305793096949842),(1686,8191327264458348617878),(1687,122408425186410819356295234),(1688,7674552683927042113669),(1689,113260906021007),(1690,11806208974137992675345),(1691,7084252354570109820981),(1692,19647332212727234408218646),(1693,8302025743849005645984),(1694,990910679572062229),(1695,1607811458002108452),(1696,11806479192864883712025),(1697,1121500773102272665),(1698,1603340847750209572),(1699,119688342092277903713206338),(1700,1130504673687797908),(1701,6715317451105014849557),(1702,12544348967910376710169),(1703,136904298913976),(1704,1139511872942645421),(1705,76473192036147686804832416),(1706,7674638264415596716168),(1707,12544348966810663755796),(1708,136903425572948),(1709,1121531562246709432),(1710,1607853794636169276),(1711,74357239914028594649227462),(1712,9076811514592278274246),(1713,972895730301067411),(1714,1117010917370028164),(1715,4685896367176019271718),(1716,900799093062967305),(1717,1148555360443572414),(1718,70729281737446155904893088),(1719,8302025743848334500000),(1720,8633945524590595031185),(1721,1013431976446255264),(1722,16711598134),(1723,9076694401758298259591),(1724,2576140873485644109582156943425570),(1725,108211478892374323542409238),(1726,569516195697485668369336287366),(1727,65288783476258500376731781),(1728,8633945521841614635168),(1729,9335065929974206242976),(1730,12581242475300793319484),(1731,19647332235236435579551764),(1732,2040043),(1733,1535786853340037188),(1734,139104999022653),(1735,8633945524590595031200),(1736,1013428677844271264),(1737,968375087236669593),(1738,1013428677844263072),(1739,8302007725051778171037),(1740,8302021240249377882269),(1741,65289410679057909577621637),(1742,7121298997547902492832),(1743,8191327264457543311495),(1744,69823657410009289765077124),(1745,841875698208953745784439455812),(1746,881489779466085914585439445060),(1747,1040432681274720431),(1748,1720444885033402462),(1749,76473192157747075364536482),(1750,9224227824150620029085),(1751,7969930299079226622021),(1752,9408708773487305965734),(1753,9076811516241478590614),(1754,846777897163235461),(1755,8117414171977224265876),(1756,139105000005820),(1757,17614360195764927671581866039235985412),(1758,7969952822025031950489),(1759,1121531561642565813),(1760,77077654945955001257967776),(1761,140204511650014),(1762,9335065929974206136480),(1763,66498484090639526938181777),(1764,8302021240249378193558),(1765,9408852906269715513494),(1766,74356059178275094828277920),(1767,1130533264211607716),(1768,8191210148874247389329),(1769,7674750854956036792455),(1770,14020088513048594579485),(1771,9298023808193663434908),(1772,9076874545743393079471),(1773,9408978989464948195503),(1774,9076626847213997645974),(1775,1612349146651205670),(1776,8523251547150365401238),(1777,7121271975400382398614),(1778,8301827554674377588872),(1779,66497856797758229383905413),(1780,1148557009710989502),(1781,8781650092015966797969),(1782,631425893227562073486848860322),(1783,1148555360443285679),(1784,140204712829133),(1785,6494006103054195196039),(1786,70730462351584870983368866),(1787,954848893111279751),(1788,1121518367436087446),(1789,9335065929974743187604),(1790,1013428674152357981),(1791,9335106449725394895010),(1792,12544348966810663952413),(1793,7969952822021810364549),(1794,74659139314011080502747269),(1795,1720444885033402430),(1796,9297978754048064987190),(1797,9408947485158747242658),(1798,1135017067729657917),(1799,76472970796818191319736488),(1800,9335115476717939490980),(1801,77078097852481245260644514),(1802,119988322814686348131360772),(1803,7121289990348714803263),(1804,936844940499099788),(1805,140204511772847),(1806,10330320812410021150725),(1807,13208364209366676987945),(1808,9408965480865357799581),(1809,77078097798422107753037981),(1810,626468389160148870803439722641),(1811,579420320474669516182225436829),(1812,9187487474335262343320),(1813,76473671809121789301661864),(1814,968371786755506323),(1815,118209647976595),(1816,212945636025510543657585917956),(1817,1117012568046706831),(1818,102762273763482478850613268),(1819,886461785994385625646570528800),(1820,1067478469435760772),(1821,108211847827261846859669536),(1822,906280312266797301755026128942),(1823,4021840609817492029444),(1824,4685909893919564873760),(1825,28317776302989068642130713059196548773031746617348),(1826,1396149973036482579),(1827,1396149973036507155),(1828,1117010918041362486),(1829,12987079838376621506589),(1830,12987079838376621940768),(1831,140204712845502),(1832,1612345298024800335),(1833,139100838273117),(1834,9408956492909435797708),(1835,7674638256168252850309),(1836,11806208974138261110801),(1837,1035913682980986908),(1838,139102986404027),(1839,140204712845505),(1840,1026918033095172228),(1841,1148538315999994054),(1842,13208332681418425950249),(1843,12544240884268098854917),(1844,14020088513050138124341),(1845,8117540287063797440669),(1846,9335025395928627847325),(1847,9408812373322977894601),(1848,9335025395928628043977),(1849,1013428677307343008),(1850,136354408882380),(1851,9335169512216416821431),(1852,14942159953224739758086),(1853,77078356124919273377595554),(1854,11437229051169969717255),(1855,62871559003799854209179781),(1856,1148524020469465248),(1857,53199119357155448965890183),(1858,9076667383459068944534),(1859,999917878962102407),(1860,9335178524913900683425),(1861,136904298651801),(1862,12987070831176964505632),(1863,208924121587772),(1864,4624934147632914851794182187778205),(1865,208915598762076),(1866,990910129817329812),(1867,8117535783463566090397),(1868,9335065929974743072916),(1869,972895730905170070),(1870,1711436584052072507),(1871,9408965508355497582782),(1872,139105000005852),(1873,139104999932113),(1874,136353871487108),(1875,1720444884831576111),(1876,623989487689483388551901184148),(1877,1720444882952527919),(1878,1035923583082487945),(1879,614076294861681134167680811156),(1880,1121531562246471833),(1881,37480722203628425615786028),(1882,37480722217145821701881905),(1883,1013431976445870173),(1884,32039854998555396720312336),(1885,1396185707433091110),(1886,1639378441399271473),(1887,25390246427773483916345350),(1888,13171389646529085603860),(1889,9076798001594171465878),(1890,140204712902839),(1891,195720251220004),(1892,9408839382824302059682),(1893,65289927187904618030112916),(1894,9408893446911222489250),(1895,11437229051170506792998),(1896,114859759342597481028755488),(1897,1878069770868924493),(1898,140200686092433),(1900,10330559509787811454981),(1901,56494340006368608041272482465790869508),(1902,13208332681420103868486),(1903,77078245480477032210555014),(1904,1139516820879220884),(1905,1396220891536703526),(1906,1603340847884836932),(1907,1139516820879220900),(1908,1148554809278136473),(1909,1603336998922854436),(1910,9335178507319365796000),(1911,968378385771675814),(1912,9335043396581295685780),(1913,307042075775525141743355133986),(1914,210015244607582),(1915,609131788111892360949530787975),(1916,13134536697925876686916),(1917,140203236507838),(1918,139104999932013),(1919,7748752081750438496603893685411872),(1920,11806488233050628382752),(1921,108312969494662),(1922,1540298698834763798),(1923,10920657160112907026437),(1924,10920927381589449711621),(1925,93693780387184392930508809),(1926,1391629878721429524),(1927,1265537886321950728),(1928,74357129233564152391721113),(1929,14508622630536774728974344),(1930,115465402853036562720612384),(1931,1720480069539807326),(1932,631425893670486598187381883042),(1933,1148557009711014095),(1934,140204712624301),(1935,140204712566957),(1936,1724948484660625468),(1937,38388006895683748747452445),(1938,932341890627543180),(1939,269902968788186869195566759980),(1940,1837529677708247086),(1941,139102986404013),(1942,65289927187904617560219783),(1943,122105418783587037975224354),(1944,136350247657488),(1945,63778253305456582278062212),(1946,4990042280206309504225034221305990),(1947,609136020532996765652469596294),(1948,74961075566961964667256977),(1949,75264118746180302954217619),(1950,7969822190145161461895),(1951,972878684850626695),(1952,1445681871416770568),(1953,1013430875927609497),(1954,66796730625444760787353622),(1955,59546385833089012333846676),(1956,7969822190145161560199),(1957,309514329740872988338164072470),(1958,68915560935102388437680260),(1959,62870636653085369849487496),(1960,1148524020201005209),(1961,9408947485158344679574),(1962,55616491367525793297211525),(1963,6457112614906776092808),(1964,9076770979996407218326),(1965,1035923583082487959),(1966,855785096552300583),(1967,1148557007496159389),(1968,1067459227311112376),(1969,33249260510085932839911446),(1970,1544791303614152742),(1971,9076622340864584368191),(1972,1148557009912316094),(1973,85840706476247293465100300),(1974,631420150387174527681011482786),(1975,1035925232349929606),(1976,1139540463198052540),(1977,32644723813297375276466196),(1978,1540353673946374166),(1979,8449437547608159789189),(1980,29319919527921814218211350),(1981,4612122917624860639254),(1982,1013431976446206112),(1983,1013431976379097248),(1984,12617964804669589348377),(1985,1139516820744904864),(1986,1387141674270367764),(1987,18135842874288826065534996),(1988,990910679573217413),(1989,1400676115538296870),(1990,12986944727638283100185),(1991,10330613566177009647636),(1992,12544222866020157857817),(1993,103670074941846170930438166),(1994,1535760461839351828),(1995,140202632265903),(1996,1013431976714756297),(1997,8117540287063193264261),(1998,1013431976714305681),(1999,38388006841624610300231709),(2000,140202162692249),(2001,140202833731774),(2002,11363577188362316300317),(2003,8523368657784919343254),(2004,1139540462862344349),(2005,7969862735735947444372),(2006,1139548159443738781),(2007,140203706294462),(2008,17114456254),(2009,1148557008569901229),(2010,1148557008301367453),(2011,1878056574447427625),(2012,2039875),(2013,140204713099439),(2014,1148557009912340655),(2015,8302034751047723122833),(2016,2924853),(2017,869299194305118361),(2018,123709488177287),(2019,9187325324955051303060),(2020,26297272838392927807053849),(2021,36875853429412795251048468),(2022,9187347846801680384148),(2023,136903627645081),(2024,1400686560898859058),(2025,9335174021313602404500),(2026,972894631594926228),(2027,9408960992110882447510),(2028,19647332235249081641074710),(2029,75263602133731558665928852),(2030,11806208975237504303121),(2031,1121531561642565785),(2032,15385134050509878386741),(2033,8302034753246813757597),(2034,1950087779065298964),(2035,1148541614534819985),(2036,9408852906269715611783),(2037,9076798002144061571207),(2038,1121518367436087431),(2039,9076798001593970114695),(2040,74356907868128918665224327),(2041,1013430876934611104),(2042,1013431976714764445),(2043,13245334237813953413158),(2044,115457101809195093984813111),(2045,1139528917520589001),(2046,9335025395928627650713),(2047,1139528917520195737),(2048,11363757329598631878676),(2049,1130525566757953671),(2050,11806208975238779346969),(2051,8301958157414907936913),(2052,8302034753247350726816),(2053,35893456234921920675547322936431018116),(2054,68010268698602297154412704),(2055,1148541614467653792),(2056,9408852908468806017232),(2057,990910679572709523),(2058,1071986467646464175),(2059,8302025743848535875744),(2060,25692699239116721896177684),(2061,139104060408019),(2062,8302034751047790502041),(2063,8302034751047790600349),(2064,11437553318590417354774),(2065,9076798003793396162695),(2066,9187469458837173674137),(2067,62871706577752443885592712),(2068,7563957791726800871560),(2069,1139536614907093149),(2070,1148557008569802909),(2071,67),(2072,1117019166727536681),(2073,11806353092076257116189),(2074,4990042282019735149658621567631494),(2075,9076798003793396162710),(2076,65289410679070554162667655),(2077,68010047175511386971357332),(2078,7932955736241568268438),(2079,140204712960220),(2080,136903493345433),(2081,9335065929974743187652),(2082,7859141737249454194841),(2083,8302007711854148894868),(2084,68008866462291280396451976),(2085,1148518522240155798),(2086,11806479192865823432736),(2087,65289669010057028514750597),(2088,84628017489329076144701465),(2089,103374594981762691779313686),(2090,77077654891907956163715217),(2091,15053034108739421585474),(2092,314474552489310664250559447078),(2093,1117003217700716560),(2094,21103644591356310488466181658901839906),(2095,9187437916045448609949),(2096,38388006954232195318456352),(2097,123615801299355078483943430),(2098,15385147560759206117436),(2099,959366236768223379),(2100,549711270947254737214635131022),(2101,8634089656273023344775),(2102,15237433991081979469849),(2103,8633936517940425097378),(2104,76473782516625421978943650),(2105,62266801009150399167463567),(2106,6789194545579406041221),(2107,9187591054926460166291),(2108,41210611658986026705897795244264685713),(2109,8302007727800893153481),(2110,1468229559052197894),(2111,37783433305411992103944221),(2112,1121520014555783321),(2113,1603411766250586148),(2114,8301827550826086908040),(2115,10330361346455935025169),(2116,534855083523314630902685024391),(2117,140204712763580),(2118,950360688592978068),(2119,140204712845375),(2120,140204712976574),(2121,136903627546777),(2122,11474446838077608960055),(2123,1148554809278390456),(2124,14093884498193632993367),(2125,10330307299411780313096),(2126,139102985756733),(2127,1139548159779242141),(2128,1130524467044843668),(2129,869299194304995481),(2130,77078356129422873676193954),(2131,65289410611503914898604180),(2132,8302039256846978113696),(2133,1013430876733251744),(2134,9224227824150620070045),(2135,1391662868097286164),(2136,1945624866401779772),(2137,4612122914324513988628),(2138,65289115463598735545761925),(2139,1333140808999944228),(2140,1013428677843878033),(2141,1013431976445812881),(2142,139101979811997),(2143,869295894964731965),(2144,8301940153461960220805),(2145,9334921796642577686697),(2146,123314344747336099095494722),(2147,900803498021822473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755836,get4 s2755836 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755836 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x164e3de85931165 0x1edc25f8b031165 0x14844708eb31196 0x162c53b48cb93d2) (w 0x1ef42c988b31016 0x148416d87571196 0xb5c49986eb0dd2 0x387c3958629205e)) (q (w 0x1c1415980470562 0xb5e4f486d90516 0x254a2c5c9490eb1 0x9ac1ba459384a6) (w 0xa3403582b28c53 0x1ef64f488cc851b 0x16a4465cbcd06ed 0x1f8c3f2862d07e6))) (q (q (w 0x25261458390919b 0x7924c4c14f168d 0x692622c8070456 0x3b5e3c3895d0462) (w 0x43263e0865f1781 0x292246cc8d91285 0x14c43f550cb8e42 0x433e1d68baea19b)) (q (w 0x1e1c6de8f472089 0xf0c09a87af0f0a 0x2bb48294f478bf6 0x5242e4505395de) (w 0x3f0437550d18b22 0x15fc30550d386ea 0x2b7286ac6d10da6 0x435e0c38b05960a)))) (q (q (q (w 0x1dfc3eb8c911aad 0xf6c1c650d98ef2 0x32d438150db87b2 0x10437a84d2996b) (w 0x22f655a88bc8deb 0x43763a484330fd5 0x437e32b86671179 0x1d8417a90711c15)) (q (w 0x1d1c45e8693187e 0x3c6c86f8b410fc6 0x22f63df89f3156a 0x2ad62bf85f10d99) (w 0x42ee34c85eb2175 0x6340c580e51d7d 0x5242e350df93d2 0x4c0058142a1c3))) (q (q (w 0x52426c8c42a1c7 0x310e4f48add0b8a 0x1a3644589130d19 0x244e0a883550721) (w 0x2dac3238ca90b4d 0x211c08c4ca995ea 0x67a08cc9e91016 0x4162872c15f0242)) (q (w 0x1b4282cc34d080a 0x54c08c50a9a152 0x1b4a873c14f02a2 0x410a874c5790cd2) (w 0x11ac6b550eb8bbe 0x43be5708492a1db 0x122272cc21b1cb1 0x1b9e226834d0dce))))) (q (q (q (q (w 0x78418a82f320dd 0xc561038b9d03be 0xe3c1c6804b02ad 0x14402a85d482af) (w 0x413e265904e973b 0x41be3dc86870fe5 0x2ea2878c8db09bd 0x43ce4f486870d12)) (q (w 0x42572c34f15c9 0x1af287ac57b0ade 0x329a28cc6bf0a32 0x27a46bc4ca793d2) (w 0x256e4f4895a9af3 0x202a6ddc9e91b75 0x27a4004480b93d2 0x203e4f4880e8013))) (q (q (w 0x206a581c9e91605 0x27a444e481b93d2 0x205e4f48816913b 0x2222443c9e9110d) (w 0x27a4441488993d2 0x208e4f488229107 0xb12421c9e91085 0x27a476d42c593d2)) (q (w 0x38c64f48e309db7 0x2ea2631c9e918c5 0x27a44224ba993d2 0x3cbe4f48f2e908b) (w 0x105a197c9e9065d 0x27a408e441793d2 0x3afe4f48ebe823b 0x22d2779c9e91de5)))) (q (q (q (w 0x27a470a48b593d2 0x390e4f48e429c2b 0x4172147c9e9051d 0x27a44ac505d93d2) (w 0x418e4f4906292b3 0x2a8a136c9e904d9 0x26b24f4c9b70bca 0x27a64f485e30bf6)) (q (w 0x43de54685ef1355 0x43e608f812b14e5 0xa4e40b88710525 0x221a438c893121d) (w 0xca45d450fb902e 0x27a487b50fd9d72 0x1ba42908740a1ef 0x43fe13286d918be))) (q (q (w 0x30fa415c80b1055 0x18bc66d51018f2a 0x1e5c56151038cfa 0x53c86b51058f2a) (w 0x1412884c109220f 0x13429e910b9036 0x1ae401484bb01ca 0x16a42d385c515ba)) (q (w 0x25ec5b58c3b1242 0x1a0c2c4897712f2 0x12442238f2ea21b 0x86441f510f8916) (w 0xe443be8702907f 0x444e457911197d2 0x16743d381710bad 0x433629790cca22b)))))) (q (q (q (q (q (w 0x340288bc26506e9 0x1e343f150a5a14a 0x9242f586d6a233 0x44761d58ddca237) (w 0x1e140b583b1073d 0x5ac696511f8f22 0x2214486864e9a5b 0x368427985d48c9f)) (q (w 0xbd417584a2921b 0x212e407884a85d7 0x448616382cd0871 0x32aa162c2c508b1) (w 0x39408c44598752 0x1a0433e88e0a247 0x192c08a8d18a24b 0x3e9268ccaf5178e))) (q (q (w 0x17e42df4fa58806 0xe3a893c4cb0266 0x137a894c34d029e 0x3fba895c8e1119e) (w 0x1e1c5354fef89de 0x44be1458c5ca25b 0x40d2898c85d0311 0x44ce3cc8fed0b2a)) (q (w 0xdc422882e30ead 0x2bbc5e3834d225e 0x2b84374887317d2 0x44d636c826510ea) (w 0x44de1ce8f5b073d 0xe7269fcd3f0dd1 0x3d6e1ac8e851eb6 0xac2563cd89158d)))) (q (q (q (w 0x92c36b4d89a26a 0x44ee0a785caa273 0x3ca2878c81b21e1 0x48c0cf4f299112) (w 0x3b2e1d88ecaa27b 0x44fe2d3802921cd 0xfe01f80ef0965 0x3be3418f930b95)) (q (w 0x3e22875c59521d5 0x175a8a0c6630b2a 0xc145d4514397da 0xfd42008888a28b) (w 0x78c01b81e0a28f 0x45265ba8488806f 0x2b3632590d91599 0x362614582651b11))) (q (q (w 0x452e1a783511b75 0x220a8a6c63d1949 0x20ac03a514f8eaa 0x136c0a98d7a9057) (w 0x454610f848e9af7 0x35ae3d084771ad5 0xe6a8a9c6631d41 0x5942ea515582d6)) (q (w 0x45663c3837aa2af 0x3fc28adc1031095 0x1842794ff180c2 0x457e1b68490a2bb) (w 0x24d663689351bbd 0x3e4c58789630ff1 0x31b6341814f089a 0x31028b0c4bd1885))))) (q (q (q (q (w 0x3e4c0778b0f0dfe 0x53c2268c6d0d06 0x31b63188d7881df 0x169a8b1c25d06ed) (w 0x4bc0cf51658b12 0x2dce5b98490a2cf 0x258e5858b0f12c5 0x2c2e226814f170e)) (q (w 0xdc28b4c3f30911 0x44d4688516b84ca 0x45b65c484889a23 0x9e28b7c05b09e5) (w 0x1a0c89d5171807a 0x45ce1a78370a277 0x45d634287530fe5 0x199434d85df0d9d))) (q (q (w 0x45e64118940a2ef 0x3cba8bdc6ff0565 0x3cbc248517d902e 0x98419282b6a2ff) (w 0xd840b68d1ea303 0x12f43754d1f8b32 0x1a24282518384ce 0x34ee2f38d3aa30b)) (q (w 0x205a8c3c6470fa5 0x1b3a8c4c18d00e2 0xa2444e518b8b02 0x53440d518d9106) (w 0xea456b518f8292 0x464e10f904ca323 0x182a676c64519d9 0x182e36986d10b02)))) (q (q (q (w 0x46562278449110d 0x256a654c5891951 0x346a8cbc37704be 0x1dd43814d1b8272) (w 0x339e3208ce6a333 0x31728cdc1531139 0x35ea153c489054e 0xc143814d7b8522)) (q (w 0x4cc0d0519d8602 0x55c004884ea33f 0x213e0978c1882af 0x34728d0c55f1751) (w 0x1c7413f51a386c2 0x1c7611d916684ff 0x240a7eec2211fb9 0x8128b3cfa50efe))) (q (q (w 0x17b485351a580b6 0x209c5b59166a14f 0x469e08b889ca2cf 0x46a6035814d0311) (w 0x17228d5c6a11d89 0x46b68c7881b09b6 0x82c02c83110541 0x46be115904b08ee)) (q (w 0x27545608fb51585 0x3be42d351b1954e 0x412c4ee4ef98976 0x21fc4a951b39386) (w 0x254a161c72f0586 0x136476e46158c2a 0x1a848d74edd9886 0x17142a28da8a35f))))))) (q (q (q (q (q (q (w 0x86c03b51b58d12 0xb0c76e88e080ef 0x2bb42c48009113a 0x243c32842c397d2) (w 0x1a847ce4edd9126 0x1a8423b8804a36f 0x1cf43ea51b98eb6 0x3b9c01e8140a377)) (q (w 0x463c862403d9dc2 0x46fe02782b2a37b 0x383a22bc8b908ad 0x19ac86a51c18852) (w 0x1ec43f951c38486 0x220a8e3c7e9238b 0x11343fa51c9864a 0x473601287bca397))) (q (q (w 0x6242a1802518a5 0x147c56e86190b92 0x18662c485a90b56 0xdda8e7c6a121a9) (w 0x1d028e8c2650806 0x1d028e9c37705c6 0x205c1ab51d5928a 0x388c2158e0a86af)) (q (w 0x100413483768857 0x1de02380769c47 0x465246bc8d719ad 0x10248dd4cd7a302) (w 0x1d9423c8d00a377 0x8ac8e747658f3a 0x473e5918a328f3b 0x2f6e09683ab17b5)))) (q (q (q (w 0x47341458c490f79 0xf761ee89529893 0x47361d88465073d 0x1e0c3d88f17073d) (w 0x118412b82d09e2f 0x2b1c1cf83a108b6 0x3bc439c8a56a3af 0x847834a578fd6)) (q (w 0x1cbc39689529e0f 0x476e1908882a3b3 0x477612f840106ed 0x456e817811722b5) (w 0x1fdc2a287b90a09 0x40bc42551df8ff2 0x124a8f1c04d23c3 0x12828e9c26523a6))) (q (q (w 0x97c43651e588c6 0x18a8f3c265069a 0xf643fb51e9816a 0x14f435f51eb8f76) (w 0x2a948d58abaa3db 0x1e848e651ef9472 0x243c46884c0a39b 0x3d0a468c51f0ca2)) (q (w 0x1e841d2490f847a 0x270c2178a2ea3e3 0x47d61d8819ea3e7 0x340473d846513c9) (w 0x23828fbcac70f42 0x476a8fcc6470c6a 0x19ac4e551db864e 0x20ac15951fb94fa))))) (q (q (q (q (w 0x227444191db05f6 0xff48b942fba05e 0x36ec17d82b0a2e7 0x3948f042fba05e) (w 0x16ac28f87bca3c3 0x10bc25051fd8b52 0xe341f18952a3ff 0x4806130888287c7)) (q (w 0x4242901c94523a5 0x164150520588d6 0xfcc8b18e10a40f 0x3df28b1c743174e) (w 0x19ac4874f7d8bfe 0x46fe02391be921f 0x172402580450565 0x11946f451bfa37e))) (q (q (w 0xda44a952098f42 0x96412b839ca417 0x97c2068376a41b 0xa2c3f78592a41f) (w 0x19422c9c391071e 0x1c1a328ceeb0c22 0x1fbc4a94eeb8516 0x1fbc0a88e448fdf)) (q (w 0xa2c26f47ef86aa 0x117e563845e9c8b 0x1172168cac705a1 0x2b1c4a5445d958e) (w 0x31965638c649297 0x108a646cac71919 0x2b1c65f4423958e 0x31ae5638c6a997f)))) (q (q (q (w 0x24f220dcac70835 0x2b1c6c7493d958e 0x36065638d809b1f 0x11ba5e2cac71789) (w 0x2b1c6b6446f958e 0x35c65638d709adb 0x37fa6facac71be9 0x2b1c6234dff958e)) (q (w 0x384e5638e12988f 0x426f6cac71bd9 0x2b1c5374011958e 0x291e5638a4694df) (w 0x36aa712cac71c49 0x2b1c19e4dab958e 0x565638014867b 0x31ca00ccac70031))) (q (q (w 0x2b1c35a4c73958e 0x13c656384f08d6b 0x2c22170cac705c1 0x2b1c7134b09958e) (w 0x33765638cdc9c4f 0x2d7278ccac71e31 0x2b1c6e04b5d958e 0x3b365638ecc9b83)) (q (w 0xc326a9cac71aa5 0x2b1c63a430d958e 0x173e56385ce98eb 0x41c27b6cac71ed9) (w 0x2b1c73d5071958e 0xce656383389cf7 0x41aa82acac720a9 0x2b1c420506b958e)))))) (q (q (q (q (q (w 0x43d656390f49083 0x429218acac70629 0xd4c4a94ac7958e 0xaac75d91daa14b) (w 0x20ae817889d1056 0xf721f1c35307c5 0xef44d143dd86a6 0xb8c82e4ebb874e)) (q (w 0x42963db90a4a0bb 0x48461178237135d 0x484e11d824913a1 0x221a90ac1730735) (w 0x208c20a52178896 0x48666168a6e882b 0x486e00880191215 0x8d47ce506ba0d6))) (q (q (w 0x287c08a9212a43b 0x1e840b18f52943f 0x4400c86da9ea7 0x128422d83388db7) (w 0xce45305213894e 0xce6909841d1bfe 0x3e5a530ce1b1c25 0x4886623921f88f2)) (q (w 0xb42911c6d90dd1 0x41a4105522588f2 0x1f6a834c1610182 0x11c2e45227880a) (w 0x48ae3bc8370a453 0x48b61fa8401110d 0x311a915d22b0fad 0x86c4c0522f8ec2)))) (q (q (q (w 0x96412a837ea463 0xc6623c8318a467 0x268291ac4791009 0x2686647899b022a) (w 0x48de112823113a1 0x48e6112822d1301 0x2d02910d2211681 0x19c0c5523b8846)) (q (w 0x462e2ff918aa47b 0x48fe239846d05a1 0x2d1a920c78d17f5 0x197c4725243828a) (w 0x352e6a589a291cb 0x245218ac1b10629 0x49164cd8125026e 0x47f2923c6a12441))) (q (q (w 0x9a41b852498056 0xc6491d524b8802 0x1b6a91dc6a10cd6 0x5490d46db802a) (w 0x116e22d82d0a437 0x1412926c4bd2215 0x393428c918f0a7a 0x1a0c0be810d0d7e)) (q (w 0x49041be417d8956 0x493e11b8a36a483 0x27fe12a8ee713fd 0xce2928c2972429) (w 0x56c18a5253846e 0x116e230845a862b 0x40e213fc27f0575 0x5cc48b42bb8bfe))))) (q (q (q (q (w 0x5c18a446182da 0x2dac36c8ef8862b 0x10d4920525595c2 0x495e1178d52a483) (w 0x1b4a92cc2df06e1 0x327c168525b8ada 0x3a9c244525da47e 0x497e1158c749d4f)) (q (w 0x354a930cdff0941 0x2d7425152638476 0x24f4198841aa4cb 0x10446c2493da426) (w 0x411a6c2ce010c96 0x315c4fe504782c6 0x3192909c25513c2 0x5b4539526782c6))) (q (q (w 0x1c84511526982e6 0x26da936ca2b24d7 0x67a937c9d90212 0x26ea938c23d0c02) (w 0x6a939c9dd0212 0x5f42e2527582da 0x1624634892115ba 0x15cc26384fe82fb)) (q (w 0xb8e17184148ae7 0x1cd220ac51f1db9 0x1cd62c48ceb0c7e 0x32de3d9840b196d) (w 0x49de1be8c471979 0xea61db83a91455 0xede0ad816114e5 0x257a93cc725150d)))) (q (q (q (w 0x15ec4af527b8cb2 0x1f1c710457b8ade 0x338457f4e2185a2 0x3e02670c5890b56) (w 0x33cc6ab4f659eca 0x355e2c286d699e7 0x2de3e0869f016d 0x435293ec69f12bd)) (q (w 0x2b3c21a8bfb016e 0x1a7c92d40b78456 0x4a063b18772a4ff 0x2764937821119e9) (w 0x19ac05b5283936e 0x257a941d283250b 0x3be48ef52878d4e 0x1dd440d8b6b15c2))) (q (q (w 0x33f43fb8113123a 0x33ac7208683221a 0x18fc2c4844d0e6a 0x3e4c56e4ceb8432) (w 0x2f044ec4ef98d06 0x1862886c62d0c7e 0x22b45b5885b18d2 0x1ec7415289914e)) (q (w 0x4a2e0ad890a9d07 0x206a93cc72324f1 0x35ee56a85051af6 0x4a360968cbf0705) (w 0x2f5e6d28bd71b45 0x61c0c480771f01 0x1de0a7885b18d2 0x2f5a6d1d1311211)))))))) (q (q (q (q (q (q (q (w 0x8446704bd7886a 0x49044e54ce18212 0x1a326d2c0f70212 0x33a467a84d90c6e) (w 0x53c2c48211220e 0x33ac0a98b508d1b 0x162431f81010432 0x22b47234ce98d06)) (q (w 0x3a0a675c81b00ee 0x2fa46bd4e478676 0x136444d4d7b95da 0x44c631e8cf49d07) (w 0x3dce25d85251ee5 0x169a920c73d21e5 0x17c8d24d8b9b16 0x33ac0278c78a34b))) (q (q (w 0x20b41088fc900ee 0x12f42d285051dba 0x1de0a785890976 0x16aa63cc96f0fa5) (w 0x300c0c54ceb804a 0x3b761208f9c9807 0x3e7661f831720e1 0x4a3e3ca87bf1ed2)) (q (w 0x384a948c66b1fe9 0x108c78e4c899912 0x4a567dd8422a527 0x29ca49ec2431279) (w 0x1a2403b52978242 0x8448848ce10c6e 0x168c31680b713b2 0x26dc555902f0b82)))) (q (q (q (w 0x17042d19283089a 0x53c5678aab0b12 0x19a493d4077936e 0x1a4c34e895e816f) (w 0x49ee6238db8a213 0x4a1a5ebc12d17ad 0x83c67a52838d5e 0x2abc3038bf6a50f)) (q (w 0x4a6e3a4845ca533 0x1f94250874f08b9 0x4a7e1358bd2a53b 0x172434480472255) (w 0x2154480818915ba 0x113c75340478b12 0x388c13589591d4f 0x25dc47e882706ee))) (q (q (w 0x4a862d58bf51182 0x11c56e91ad2309 0x482c47951858b12 0x3d8a905c5ab17b2) (w 0x29ca7b1c68909b2 0x2f7c30c52a38362 0x22644508aed10b6 0x4a960a78ae70c33)) (q (w 0x1592945c1612515 0x319c56e52a78442 0x12ca633c68318e2 0x45439a4d779aee) (w 0x240c5e68fa4a553 0x18d45d452ab869a 0x45e439f52ad8c8e 0x4abe2388c9ea2f3))))) (q (q (q (q (w 0x3fe2958c56d12bd 0x257a590cc711642 0x42a434a92b38af2 0xe9295ac6d70da2) (w 0x2db435c52b788e6 0xfcc5734b6d8b52 0x24f61d7893ca573 0x2e8267fccff0915)) (q (w 0x53c67a4ba18bfa 0x4af63168ce4a577 0x3fd295fcbc71f49 0x6d40ef4ff58d42) (w 0x4a9608792a4a583 0x4b0e11d841b094d 0x442e26d84d92215 0x16aa95fd2bf114d))) (q (q (w 0x2dac1ba91fd0056 0x2ec06f52c5978e 0x4b2631b85a8a58f 0x4a7a926c4bb2499) (w 0x258456e529f897a 0x1de490592a092c3 0x482e1a8924d0efa 0x215448092290311)) (q (w 0x205c8ca5229829a 0x12f48de524d80da 0x46f62c485ab0b52 0x16a2950c3231785) (w 0x199c4af4eb79d6e 0x195c4af52cb8cae 0x2cfc6c186d11ce6 0x33ba966c231150e)))) (q (q (q (w 0x4082967c29109b6 0x2cfc6c15021869a 0x257a968caab150e 0x2aaa969ce730d2a) (w 0x1d2416851aba356 0x4b5e8488abea5ab 0x26da90bc447242d 0x4b4a966caab259a)) (q (w 0x2a1c59f92cd25a2 0x4b3655589b70462 0x121a3a7c74f0795 0x49241bb52d1a32a) (w 0x49265e38b6b17ea 0x19ec3418ec515a1 0x494e1d79252a5a7 0x4b6631f821319e9))) (q (q (w 0x33d442a84150c35 0x33944534415830e 0x339649d87008c37 0x61a129c81b04a5) (w 0x89c06b52db90a6 0x239633988e4a5bb 0x471296fc45d0941 0xfcc16e87e71af2)) (q (w 0x209c4bd8ae71746 0x18bc31d890918d2 0x2d1c2e384510c5a 0x43c2c4868312c2) (w 0x209c95c42dd869a 0x171c31689090fce 0x47160878589168e 0x2bcc89486b70c35)))))) (q (q (q (q (q (w 0x471433d8803088a 0x43c2c487bf0f2a 0x2bb43f791848c37 0x2f1c25d84bd15de) (w 0x162457390191132 0x1fbe343834d021e 0xb5a579c7211415 0x226425e918597d2)) (q (w 0x1b6489a837521a6 0x16a295cc34d04ca 0x22846248bdf0c76 0xd342c483732032) (w 0x406613191e69893 0xfcc24f831d0562 0x44bc22284511892 0x54c96288a710ea))) (q (q (w 0xa2c1a6858902a2 0x247c4154c49a572 0x362489a82b305ae 0x479e145834d04ca) (w 0x26844e586031f55 0x229489749a181ee 0x12840328445056a 0x301411d819b063a)) (q (w 0x479c4d0842f16de 0x312407b8115022e 0x321c0a2815102a6 0x16243418af30516) (w 0x22961a68367205e 0x114416a826310d9 0x19489782b50566 0x4b140d188a710ea)))) (q (q (q (w 0x5140a88153045e 0x4ae4145834d0b12 0xc28f8c5290db 0x2dac96285a90b56) (w 0x321c45384d90d0e 0x21b4967839119de 0x40bc2c492b916de 0x21b61458b3f069a)) (q (w 0x37d24d0c153259d 0x129c4e889bd085a 0x21e415a831d180a 0x51403283911156) (w 0x2dbc50f819f034a 0x45c08189a123ce 0xa2c43680f7022a 0x16244528b3f15e6))) (q (q (w 0x21b61a683670e46 0x427a452c30b1b55 0x1c444d94a1f885e 0x22bc1ee9018a13f) (w 0x274a1eec8fd11e6 0x16a2967c9d50e1a 0x1c845404bcf979e 0x4b8659f87af0f2e)) (q (w 0x4b8e50a87171415 0x2284972cbdf1205 0x10bc1b992cf25cf 0x94c1ee52cf87e6) (w 0x209c1b9837504c6 0xada129c34d11fa 0x9401584a7063a 0x94c8fe85ab045e))))) (q (q (q (q (w 0xd349628875259e 0x272c38b89d484a7 0x1f9c2228b3287bb 0x15141ee842f0942) (w 0x18b4317863b2256 0x316448185a9045e 0x22845768b1f17be 0x94c13283751132)) (q (w 0x544341834d0b12 0x47fc1ee425382a6 0x258431f8445045e 0x1a0c1a68253168e) (w 0x180c4f58d8e84a7 0x11144b081451fb6 0xf74217823b0942 0x427c12980f7022a))) (q (q (w 0x21b4970868325c6 0x94e1a6902f0e46 0x16943f5873912a1 0xf2484f43dd8c5a) (w 0xe40ee486d84a6 0x40c8f38b6e92c3 0x16241a689a1022e 0x20ac5ef8cea9667)) (q (w 0xdd415882b31142 0x21d489784512032 0xd3481792c5114e 0x3ada415d2b90516) (w 0x2dac59f89af2422 0x321c453867b0d06 0x2ccc41581511226 0xa2c2c4834d1342)))) (q (q (q (w 0x94c5bd83c910da 0x479c38f8a5084a7 0x281c4d081171492 0x2efc0818589069a) (w 0x20aa436c72304a6 0x26843418c8702a2 0x2cce1458589069a 0x16a42d581c311a1)) (q (w 0x2f1c5b580eb06e6 0x244c64388a70d0e 0xd342c4800302a2 0x21b495c8b331056) (w 0x281c5df89a10516 0x1f2c2c4834d04a6 0x1acc71440eb8e46 0x1e6c1d987af0b46))) (q (q (w 0xecc3d78b3f0b82 0x495a0e1c9a30f36 0x1e6c7ef860313d6 0x3ac0e183c91aea) (w 0x94e3cd8d748387 0x1e6c3d786031491 0x70c4d28a2f0772 0x21f48c240eb81d6)) (q (w 0x99437489331252 0x26a20e1c34d0db2 0x1db435a482b8e42 0x2a2c4e58c050d6b) (w 0xf247ef860313d6 0x30143b88b4a90db 0x2a2c4ee8603085e 0xf243e5886d0f2a))))))) (q (q (q (q (q (q (w 0x1ffa468c11510db 0x422c5a086750c42 0x3c623ffc7bf0796 0x2a2c3ff842d08be) (w 0x3f7c758860313d6 0x21b40e083c90b46 0x12f439c81c28fff 0x1b641328bd9119a)) (q (w 0x290c38f8abb10db 0x1e6c8828a1b1516 0x16243ff87830f2a 0x3ac391882b11a2) (w 0xf8e57783e28fff 0x1e543af86af187d 0x4544e288e511a3 0x20042ab8de891cb))) (q (q (w 0x23943f34b338f7e 0x4544e292950f7e 0x2942472c79513ca 0xee438f8a2f10da) (w 0x180c38b8bf714a6 0x29744728a490f7e 0x3ac3ff89a5140e 0x1cc2075c7230b12)) (q (w 0x180c5cb89eb045e 0x49aa398c3c91fbe 0x36e471547ff8852 0x27ac38c8a6e90db) (w 0x1cc43018b97032a 0x49aa398c3c91fbe 0x1e0c1e48db91c56 0x1c8c41587ff0e62)))) (q (q (q (w 0x1b2c70740eb81d6 0x1c64365c42914de 0x3ae07590ca8e63 0x284a3ffc21d1941) (w 0x2e8c2d582a90dc6 0x21744138b6b0312 0x24244808c690f02 0x471456e8c870f62)) (q (w 0x43c2c4814f069a 0x10bc19e84a28dc7 0x11144ea899113ea 0x83410e82dd0f86) (w 0x40bc8e289f925b2 0x1a0c2c4814f220e 0x2b848e942dd821e 0x87484348e5978e))) (q (q (w 0xb7616e8d7493cb 0x1eba503c0eb0e22 0x2dbe1d98b4b9c52 0x5ec2e085a3140e) (w 0x2d2a503c6b301d6 0x17042d1926b077e 0xe825a5c6b302f6 0x2d2a5cbc2a101da)) (q (w 0x2f62503c0eb140e 0x12ec2d54bbf8efa 0x22845e38bdf008e 0x9945d140479746) (w 0x32864539289178e 0x33ae087814f2252 0x43c2c48265008d 0xaa40c44047829e))))) (q (q (q (q (w 0x321c4848ba310ba 0x53c1a68add0c32 0x2b72714c10f0b12 0x164c4294da39b46) (w 0x97c15488890312 0x114422983911746 0xd3467592890c32 0x38a40878589029e)) (q (w 0x28dc55392b90b27 0x11a714d02f021e 0x41aa023c10f2572 0x1b4436a8e730cae) (w 0x2a02758d24f1b06 0x28ca75bca332572 0x1c8475b8fdb8b26 0x3ade8178711021e))) (q (q (w 0x1b44835c6570db5 0xfcc11b8e731b8a 0x284c33d86d90fde 0x53c2fe871f0dc6) (w 0x28545088a051416 0x3716388902f1d6e 0x209c52383f306ed 0x1cc484820d131a)) (q (w 0x43c6d18add21ae 0x107419e4eb793e2 0x118c1198a47094a 0x27ac11b8d52948f) (w 0x474e9069260a30b 0x168c39091850c0d 0xecc3d7817b0b82 0x378c8e94dc59b8a)))) (q (q (q (w 0x36fa8c2c463046e 0x1eba6dfca270c0e 0x1cc43d751d38d96 0x288c1df8429185a) (w 0x17042d187211b7e 0x1c8c5038dc502f6 0xb74075473181d6 0xb76398879b0f2e)) (q (w 0x21b61df842910d9 0x1cc4391878324d6 0x11a16ec2dd140f 0x11e2c986e30d0e) (w 0x2f7c1bb8bbb0b51 0x1ba44998931104e 0x99436c88cd0e72 0x16240238a3b1472))) (q (q (w 0x39ca023c10f205e 0x1a5490d4bbba49e 0x2eee6c18bbb1d62 0x2eea6dfd02f1fb5) (w 0x164c6df924f0bfa 0x1e0c71480470dbe 0x1cc43cd902f0f2e 0x11e39180eb05ba)) (q (w 0x360c739906b0fcd 0x1fbc50583f30bfa 0x164e0a791c50db2 0x195c3d58e730db5) (w 0x1f9c94e8a0b0cce 0x164c50992a507e6 0x28445028a15046e 0x3ac391804713be)))))) (q (q (q (q (q (w 0x1e6c81787970f06 0x38aa023c2dd0e62 0x281a16ec3bf0852 0x38d48284047808e) (w 0x2e8c450885b17be 0x1b8c30d8abb04ca 0x164e0878589029e 0x23e4413892f0925)) (q (w 0x47cc5a046db91fa 0x1b6c48185a90c5a 0x1efc13288cd0e72 0x44da398ca431472) (w 0x1ba23d5c39d192e 0x1b6c49789031cb6 0x23341bb8739113e 0x2dbc39847ef84ca))) (q (q (w 0x16242e085a30b26 0x43c359804702f6 0x22d2398c72301d6 0x2e8c503c28304be) (w 0x18641c8838f254a 0x53c1a6902f2512 0x188490d4a15821e 0x2eee3df87e72116)) (q (w 0x209c6dfd20f12b5 0xbe46e2c14d11fa 0x47cc6ff92d91206 0x37a45998bbb07e6) (w 0x290c4f18fb308be 0x28540878589205e 0x1c7c3034bbb8dbe 0x1cc45dd83b30f5e)))) (q (q (q (w 0x11c0bd85c10b46 0x186a398c0eb0d66 0x119478c461b829e 0x186c5028bbb8766) (w 0x1c8c3988a1b13be 0x3ac5a5804701d6 0x164c36f8a148e63 0x164c4368a2c8b27)) (q (w 0x1e543cd8a1b1486 0x3ac39187310f06 0x25245614593808e 0x2a2c44c871715de) (w 0x37a455d82651746 0xd340a786e30cf6 0x2e8c50383908dc7 0x1b7c95286192512))) (q (q (w 0x40bc67584450dc6 0x43c023814f069a 0x1eba371c72301d6 0xecc54587178bfa) (w 0x47ba398caaf1486 0x1ce431685a90db6 0x43c2c483cb1682 0xecc8768a368db7)) (q (w 0x17f4519486d8f7e 0x99475b4949946e 0x1b241cd8aa5028a 0x48346ff830d0626) (w 0x482423291f70cf6 0x10b443687af1292 0x2a2a364c7310db6 0x43b494c46db8e3e))))) (q (q (q (q (w 0x1b6c3df886d0e3e 0x17042d186e30d92 0x164c02380eb02f6 0x28b41df91d28d93) (w 0x289a371ca01155e 0x337238fc7bf21da 0x1c7c1df8429185a 0x11c39187190dc6)) (q (w 0xe42364c6c90b26 0x1b8e0a7834d1942 0x1b8c51686db05b9 0xa2c50f89dd0212) (w 0x441453a8aaf1486 0x1b243c187950f36 0x164c02380eb0e46 0x1efc3ca90ec81d7))) (q (q (w 0x164c0758a1b1422 0x124a023c723008e 0x1fac4138ae10e72 0x171c31689091202) (w 0x465a075c589168e 0x43c6d1861900d6 0x186641383768b27 0x3ac56e83f31212)) (q (w 0x427424946c984ca 0x1a1c28246db86ee 0x11e02390ca8e3f 0x1cc62c085fd0dad) (w 0x11e4623874f1c25 0x43c371474f9bd2 0x3f7c3018a828dc7 0x25260238a5510db)))) (q (q (q (w 0x2b74634897b1de9 0x2eec51e4a078d06 0x2b2c4da89f70c36 0x11c52a8949140e) (w 0x28a41df8cdc8c37 0x27dc5038acb0c36 0x28f230dc04714aa 0x21b44da814f16de)) (q (w 0x11c52a85c10b46 0x3f7a30dc61b0d66 0x3c2c5d1486d8c02 0x214c44c88a70312) (w 0x28f41a691d9112e 0x1cbc1e383b3142e 0x2a0a1e3c10f0e5a 0xf1c4a4c7af0bfa))) (q (q (w 0xf1e43689b50b12 0x53c51e83b32309 0x21b643689b5028a 0x252655483bf1291) (w 0x21b44a483c71451 0x11c52a861b1552 0x1c0c1c587fa878f 0x240449b89770b8e)) (q (w 0x1e1c6958fc68717 0x2edc316842916d6 0x1e6c51e8fe11452 0x1e0c2c4872f0e5a) (w 0x441c10692de8c37 0x26d407b82f113ee 0x186c1df8b9522b2 0x3f8451484290fca))))))))) (q (q (q (q (q (q (q (q (w 0x1cbc2c486830716 0x2b2c3c1872d0e56 0x28f43cb8abd0f2a 0x8dc368461b8f36) (w 0x16a4541862d0bfa 0x47641c588f30cf6 0x16241a68fe1022a 0xe2e396872b0e5e)) (q (w 0x1f94178823725bd 0x28a41df842922b2 0x2aa450f89d70716 0x2b2c55e8a3d0c36) (w 0x1e0c3ca87970f36 0x11c4fb8a55078e 0xe2e80c8374808f 0x117a1e3d2e706ed))) (q (q (w 0x331c0c4461b8e92 0x267c3018a0a8e5b 0x1f9494d849e8f2f 0x186e30d83ca8ff7) (w 0x11c436c713150d 0x45c85786289293 0x11c4a48abe93ef 0x281e05f82d09293)) (q (w 0x2ada508c62112bd 0x21b455f470b8e16 0x54c1448c86942b 0x289e11791e4943f) (w 0x490a514c9fd24c5 0x18fc4ec4a2d8c7e 0x2d2e48789d894eb 0x27da5b7c9fd1aa5)))) (q (q (q (w 0x27de08b84bd177e 0x29ca5cac0810335 0x37fc2514bb78102 0x3286216845c9777) (w 0x2684783810323cd 0x44d41a6828b2572 0xef41d88a2b147e 0x49e450c89b70b12)) (q (w 0x362451f4cdd958a 0x28a66028a29063a 0x45495c8a27147d 0x28644db8a2913b2) (w 0x4862513ccdd24f2 0xb5a514ca2b045e 0x2b8443c893b2306 0x99436c88a71156))) (q (q (w 0x11147e14e29869a 0x3c6271ace29225e 0xf2a72dc4650f42 0x2b441178e810ee2) (w 0x1c6c55b89b719ba 0x396c51f4cdd950e 0x26dc5138e3515a2 0x2adc93c8a1913fa)) (q (w 0x28a466e8a870e36 0x2a1c4db871b19ba 0x1ec46204a27a4f2 0x11c51389489453) (w 0x2f7c48192cc944f 0x33761a683731142 0x26dc2c483b1147e 0x495c51f4e35822a))))) (q (q (q (q (w 0x1a0c31f8b471892 0x27f44db902f259a 0x49e450c8e35022a 0x162466e4c49958a) (w 0x28b41cd4cdd822a 0x19ec12483131556 0x28fc904830d23ee 0x3124568845f19ba)) (q (w 0x10b41f989491c6a 0x4544fe8dff136e 0x10a4515842f13b2 0x2862186c047144e) (w 0x426c4ec4a27a4f2 0xadc43d81b310b6 0xd7c4cb83f100e6 0x125c5ae83470f86))) (q (q (w 0x124a1f8c9fd063a 0x2dac57085a91ca6 0x21744f24a2d978e 0x8cc481899711fa) (w 0x162411489d91692 0x118c2514c49821e 0x33ac2318a3e99bb 0x2b1462484a1088a)) (q (w 0x18b486a4ceb94e2 0x441c3418b489c6b 0x38cc06f4e5b841a 0x182c2c086570cce) (w 0x5ec0328073132e 0x9ec6a88aa09c67 0x99455b4eb19dce 0x27f45ae83f11256)))) (q (q (q (w 0xa941e88a2b021e 0x312423184a302f6 0xa945158ceb07a2 0xfc6023830d02f6) (w 0xac2371c28b0dc5 0x9744438997064e 0x49bc1c088171c4a 0x2b140bd80f7021a)) (q (w 0x36aa193c9fd14e2 0x2624251862d066a 0x111422983271cb6 0x24ec382839309b6) (w 0x1df41a98355115e 0x242448288730696 0x162456e9053190e 0xc340a7804713fa))) (q (q (w 0x470c93743278516 0x1fc43814ceb8b46 0x23cc4578be90726 0x38d42d44e2591fa) (w 0x17042d186d91c4a 0xa2c0a7817b0b12 0x38963418aab0cf6 0x389471ac71b156d)) (q (w 0x1a0c5558b4919d6 0x5ec2e083270cf6 0xc9e1f88047061a 0x29ac152871b1d61) (w 0xc9c51f83a706b2 0x13fa193c3f1008e 0x135c2b582b300ca 0x1c144cb84b904ba)))))) (q (q (q (q (q (w 0x24ec3ff85a70702 0x21cc479834b0efa 0x414c643890510a6 0x18240a7828b15ba) (w 0x3ed451f895f1556 0x3dc9378ee12192 0x5ec2c485c10b46 0x2cac1e585350c5a)) (q (w 0x11946ed8f5a990f 0x33ae1d383590f42 0x2cac3168c871311 0x1bec1528ceb147e) (w 0xbac19a8e20990f 0x49bc23582290946 0x23ca175c3cb13fa 0x38962d488fd2226))) (q (q (w 0xbac71287510c39 0x5ec2c48c870cf6 0xa2c0a78b2b0c5a 0x1bec1528ceb147e) (w 0x11c1f8832715a2 0x430c22d42eb861a 0x11c1758a26864f 0xbae4a48047150e)) (q (w 0x162496c8dc51205 0x164e364859287e3 0x2bb45ef92c91885 0x12f425d88991142) (w 0x1b641328bd906ee 0x1604057461d8b12 0x83c70889970e9a 0x3b6431684b904f2)))) (q (q (q (w 0x47f42d485ab003a 0x21546df88a117be 0x126430e8ab72492 0x5140a681491bc6) (w 0x10b454385890b26 0x2aac3718a3f054a 0x27f46ff82f907e2 0x2b1453883f31456)) (q (w 0x10a421789d9191e 0x1f8413288cc815f 0x1c6c86a8ab70fbe 0x28ac2c485c10b46) (w 0x3124057867b0852 0xbe40bd83f11556 0x276451589fd1bfe 0xfcc214842f191e))) (q (q (w 0xbac1868ac514e2 0x289c0238a871292 0x117493240af808e 0x4400a88de84f3) (w 0x118c90642eb8032 0xfc66638376861b 0x127c2c9c92b16b9 0x1876214827508b6)) (q (w 0x11e057804714b1 0x232a057c65f0fcd 0x18b48fd85a90806 0x1f8623882d08fbf) (w 0x46f2436c71110d9 0x316477a902f23da 0x2bb458f8bdf1242 0xddc86b88991142))))) (q (q (q (q (w 0x1a0c2c48265021e 0xcdc6aa492b843e 0x2cae0458bb69293 0x28ca5dbcafd06e9) (w 0x18b473d89f70386 0x1f9c39c87490ed2 0x2a2c13287bf0796 0x1c844f58a7f1502)) (q (w 0x2a2c2fe8aae9893 0x323e2fe8aa6990f 0x49ac43685891891 0x43c10f8cda9893) (w 0x2b748f085a899d7 0x21f45768bdf237e 0x33ac49989291262 0x480a6aac5890d06))) (q (q (w 0xd44413892f235a 0x16a45e788fd11f2 0x1b645ec84bb097a 0x23e6087858904ca) (w 0x47741a8834f21f5 0x24a417c882712a6 0x1f0c37482d11266 0x12f439c87490f62)) (q (w 0x2f643f587e72452 0x3c5a3efc7df145a 0x28b40758977028a 0x3ae3c686830b12) (w 0xe840cd84731d59 0x3dc0b182251a86 0xee43f2878d01d6 0x33ac37489a90e72)))) (q (q (q (w 0xe142c489f71aaa 0x2a0436c82650f36 0x11c95489cb0d06 0x4314831920a81d7) (w 0x2bb44a991bf15aa 0x1ba4499892910fa 0x1fac3f387390f62 0x1624075862d0c5e)) (q (w 0x99452f8a83008e 0x1f7a075ca810db2 0x29f474589a9021e 0x2a0413286d901d6) (w 0x2a0c4f58a5f14fe 0x312443685890e42 0x38a489740eb808e 0x254e519844d0fbf))) (q (q (w 0x44ba4fbca7f1502 0x11347d28b6796ce 0x1c844fb4dbf869a 0x21b402380eb13ef) (w 0x335c8ef40eb9892 0x5fc40b887d163e 0x246c07e814d231e 0x33f425e84bb124a)) (q (w 0x362c35e8cdb16a2 0x1f943f387390c5a 0x11c10f86830b12 0x477c1ef887e9893) (w 0x495444b8b1f0012 0x3f4086814d231e 0x2d4467e891d1236 0x1b642c486bd19b6))))))) (q (q (q (q (q (q (w 0x3ac93543df8d06 0x10dc3b08e7a81d7 0x4543f7487f8846 0x2a2c3df887f1396) (w 0x162439089eb14fe 0x323c54047ef87e6 0x1ce44979222912f 0x9941bb88cd113e)) (q (w 0x233445e8aa4919b 0x2cfc3df810f112e 0x1efc46648bd990e 0x29fc5408a8b021e) (w 0x2d541dc87211352 0x21b42c487ef117a 0x1fbe3cd80eb07e6 0x18ec317910b18b1))) (q (q (w 0x16244948d5515da 0x212a45ec103022e 0xd445768879237e 0x3f2c44c889f097a) (w 0x16241bb86c917b2 0x24ac81782650d06 0x42dc0cd4c87808e 0x233444f80f710f2)) (q (w 0xd2c3c6828106e2 0x48fc1dc8d430736 0x26a421b8163044a 0x1c844f58a811396) (w 0x4aa42c482651256 0x29fa647c3f3008e 0x323e6478cd78e42 0x6041d284451721)))) (q (q (q (w 0x70432886c9028a 0xac416982810872 0x251479790ff056e 0x46b476388171222) (w 0x48a41a8834f11f2 0x3f2c5768879125e 0x227c5e384a9097a 0x1e343d887c31132)) (q (w 0x1b64466837717b2 0x11f43e5858904ca 0x606087804707e6 0x60453f85fd1549) (w 0x10e63cd8b3f112e 0x29fc54081811351 0x10e43d787210772 0x21b43cd87ef191e))) (q (q (w 0x4a544e5418181d6 0x2a2c51987952556 0x11c2c4872113d6 0x272c91b923a8873) (w 0x26a41c88115028a 0xd341458e29119a 0x28cc53e87bf0dc6 0x27ac53f8a811516)) (q (w 0x162421c87211506 0x6044fb902f07e6 0x3ae075886d008e 0x246c482893b1c75) (w 0x22741618c4311c2 0x12f45ec41818b12 0x52431d818104ce 0x435c8818cdb029a))))) (q (q (q (q (w 0x2bf20c0c6d90b12 0x301c24584399712 0x3ac9354651889a 0x1d7c508880281d7) (w 0x1d243a38e7b08de 0x1efc4fe83cb0fce 0x4a0c76247ef8f42 0x24464ec8bcb119b)) (q (w 0x394c2d449f78806 0x22844978bdf2446 0x16244fb8377113e 0x39ea4fbc265008e) (w 0x4544884a118ed2 0x21b455f8a2b13ee 0xf1a488c0eb156e 0xfcc43f89d9022a))) (q (q (w 0x9944fe85891222 0x46ac0758a2b156e 0x45821e3c0eb15a2 0x440c0a6863b1202) (w 0x435c6758a2d17b2 0x11c2c4810f043e 0x488a488c6d904ca 0x227c317892f1d66)) (q (w 0xbec1a88375179e 0x12ec25e840107ea 0xbee36c826517b2 0x24bc3168be32445) (w 0xddc3bc889f179e 0x212456a82fb190e 0x1b2443a8901126e 0x9943e58589145a)))) (q (q (q (w 0x1a0c02389110db2 0x21245b28c588d93 0x2e324fbd1e1009a 0x36405281d5247e) (w 0x8844cb808f0176 0x7f44af89f716a2 0x58c11287eb0cbe 0x22f41ee92230e72)) (q (w 0x24444db86c9022e 0x1a0c95489d91796 0x29c456280470b12 0x1b641328a8713fa) (w 0x3cbc69f41d5870a 0xfd41a888171b76 0x209c1bb91dd19aa 0x1fac39c92231266))) (q (q (w 0x12f43e588f90c5a 0x24048df86d917b2 0x11c516887504ca 0x29c456292cd0b12) (w 0x4545a589b687bb 0x2aac1ee86c9821e 0x24d20eaca8703aa 0x35e46dd88171e5e)) (q (w 0x10041fa814d0292 0x87c49590d72206 0x2f6425d84bd0d06 0xf7636c858904ca) (w 0x124c2d4862f1d65 0x21d45e38b6b15c2 0x316456a804d05f6 0x9945ec84bb0f96)))))) (q (q (q (q (q (w 0x11c20086d90b12 0x21241a8880a85f7 0x239449d83751282 0x24244808905104e) (w 0x1d2424c6d904ca 0x20b48c084910442 0x1ee48628eb31d6a 0x23047e58bcf2446)) (q (w 0x2f1c1a88879125e 0x1341bb884b113e 0x212462c8ad505f6 0x2f6425d84bd0f96) (w 0xf7436c858904ca 0x3d8c7594075808e 0x477424983f51af2 0x18bc4138ae106ee))) (q (q (w 0x2b745a389091202 0x16245ec84bb00ea 0x1b6413280470f96 0x23c4a440758d06) (w 0x88435c89970aba 0x16945768b511236 0x108c62f822515ba 0x45c45e89f7136e)) (q (w 0x4aa403a892b13b2 0x2b1402385890d06 0x99454389fd14e2 0x3d7203ac3f30db2) (w 0x3af416982b1247e 0x5148c7894521fe 0x83486a42fb84ca 0xbec56e81870cf6)))) (q (q (q (w 0x17042d1817b07aa 0x27f4538847d0f96 0x2f6425d84bd008e 0x99491186d90b12) (w 0x16a431692cd1456 0x21e4497885b17be 0x226444f88a115da 0xfcc132858906ee)) (q (w 0xf1c0ea80751556 0x2adc4368abf070a 0x2aac36480eb1456 0xe141e381d500ea) (w 0x2afc55b8a871456 0x35ea03ac86d01d6 0x2f3c25d88990c5e 0x162494f8bd306ea))) (q (q (w 0x30a492541d5869a 0x75408b828f064a 0x38a44d08913259a 0x28fc371834d0516) (w 0x2adc55f826500ea 0x3ac5628a711456 0x1d6023858910da 0x1d2075c21113a1)) (q (w 0x1c6c54341d58e32 0x1d603a81d5051f 0x7563e0865f0fd1 0x1d417dcaf31431) (w 0xf1e3a48a1080eb 0x1fdc3f984491af1 0x124e238922487bb 0x82a364d2370dad))))) (q (q (q (q (w 0xee43d746e3a47e 0x1862416c79b0fd3 0x28241b8461987e6 0x1b32424c3f30e72) (w 0x48fc4a5484b8d3e 0x23962af86be917b 0xee447cc1630345 0x1cc10d8f129223)) (q (w 0x3c2461385aa9257 0x24048df494b897a 0x21544f249f790ea 0x1d3433987e29413) (w 0x1a9c35782ea9423 0x5340358da2945b 0x2d9610f91069697 0x2ea25e7c06b0315))) (q (q (w 0x8f436b4bd3869e 0xa7495b4be38c02 0x309e12f8370853b 0x31fa614cb1f15f9) (w 0x1e9414e44398872 0x2f1c57e8372853b 0x122445f88c1163e 0x323e03c8a72990f)) (q (w 0x4502675c5e51a59 0x58c9454d2d8bbe 0x355611a91b69a87 0x462a6e2c22b22ed) (w 0x12b45814de3848e 0x31ce3568c729607 0x462708c2db1de5 0x12a43de4119a05e)))) (q (q (q (w 0x38a62f191328f7b 0x448a729c7a72285 0x12ac8784e5ba05e 0x388665f8e209d5b) (w 0xce2758c10f22b5 0x48cc6324339875e 0x3ad632590d89d67 0x44aa629c4a918a5)) (q (w 0x4c8344eb78956 0x3b86255910a9d7b 0x10aa779c78d1e2d 0x48cc93b442b88d6) (w 0xb5e13282d69e17 0x134a653cef5194d 0x14c43788f890e42 0x1f8c2f987850b6e))) (q (q (w 0x1bc66ad87830cc6 0x391a15cc6f70571 0x104468c46f7844e 0x391e2878ebc9a33) (w 0x310a18ac11f0629 0x18b467a4c438b12 0x3bd61e18ee89d7b 0x44da78bcebd20e1)) (q (w 0x1e6c1d68ddb08ee 0x1c4403a8b5306b2 0x37a418b8f169bb7 0x2d9410f867b2202) (w 0x11c2c48aa713ea 0xc5e0a787bf0f2a 0x214c6f48aef1a09 0x11c5b28f8f0cf6)))))))) (q (q (q (q (q (q (q (w 0x1d448804b65829e 0x16244c48e250cf6 0x2742682c28b029e 0x18b47b98bc10d1a) (w 0x11c2c486d91a0a 0xa2c5b28aa90f7e 0x1d8493d468d8f2a 0x1efc4c4867b2202)) (q (w 0x1e541458b6513e2 0x441c33d874e9e2f 0x18b45e089d10422 0x27c43468aa51e2e) (w 0x11c18b828b16ca 0xc5e3df8795205e 0x441c33d80b319e9 0x225c54091b10422))) (q (q (w 0x53c02385890f96 0x3ef462340b38d66 0x18b45a0872113d6 0x35d418b80b31a0a) (w 0x376c5a98af31056 0x13c2059c0750e22 0x386c680831788e2 0x23cc5f48e1f0ea2)) (q (w 0x272a346c9eb0f7e 0x225e316863f1782 0x162453f868d0b51 0x28cc44b87191502) (w 0x2fdc59e86030f2e 0x1e54059817b0786 0x1c446ed8b530f7e 0x1a843a740b380ea)))) (q (q (q (w 0x1afc29e8eac8d1b 0x30ec4908ed91a06 0x25f44bc897b10ba 0x36c4c9474f8d06) (w 0x146435f8ee10aba 0x30ec4908ed91a06 0x25e44bd874f10ba 0x16843c98ef312fa)) (q (w 0x201c17382f103aa 0x1a0c2e086dd0392 0x1114720805900a6 0x311c655821f0f92) (w 0x5ec009814104ae 0x2c0238eb30b46 0x37741ac83a10542 0x110c38c879b075a))) (q (q (w 0x5140a487c9088a 0x1a0c10f8b4b21ae 0x1cd44e541d5808e 0x20ac5ed872105cf) (w 0x2a9a0eac1d5008e 0x383a2d0ca810e2e 0x2e5a3a7c4350cd6 0x7240a082c70026)) (q (w 0x1e6c1d68ccf06fa 0x1fc46c3414186b2 0x435c4298be91bbe 0xe740a28281030e) (w 0x10cc623923f1bba 0x272c108814107e6 0x27ac53f8a7d0e9e 0x16841ac85a30e42))))) (q (q (q (q (w 0x5ec1d6879b03aa 0x2eba0a0c719008e 0x1c440ea8141167e 0x5060598075075a) (w 0x4324127927f05d5 0x29f44e591fb0456 0x726023814f1df2 0xa2c144851f1d6d)) (q (w 0x2bbc1c98ce119ea 0x441c2a188530d0e 0x7241088fc915fe 0x16240a787211506) (w 0x7260238d75089a 0xd2c77087b91881 0x2f5c7e388a30976 0xb9c0a88435025a))) (q (q (w 0x16243418ef9177a 0xa2c5418047089a 0x1c44540871914fe 0xcac45b41d58786) (w 0x2cbc4c58065042a 0x48446f81611e7e 0x8c46bf827b06fe 0x38ac4e583f30866)) (q (w 0x29f43d7874f0f0e 0x2a0414581d5167e 0x35d422687110e32 0x1c844d483c3008e) (w 0x1d405981410392 0x1f0c96a40b395e6 0x108c0a0c7e70fd6 0x2ce39180b28393)))) (q (q (q (w 0x28bc52187951fbd 0x2fa443c82d683ab 0x1e6c1d987168513 0x121e45f848685cf) (w 0x49a22d0cee10e09 0x49e403a47978142 0x1e0c3c683a48f73 0x225e34a927c8fe3)) (q (w 0x4abc18c929305a1 0x228e90f81c88633 0x2764316829d0391 0x60439a8cdb157e) (w 0x27f45388ac50b12 0x1ee451f835906ce 0x2cc023821f0d06 0x2cc54380b31c6a))) (q (q (w 0x26dc10f90d7028a 0x2cc5688aab0d06 0x1cd44ec4181808e 0x2cc56887b917b6) (w 0x2cc513429d808e 0x28fc555829d0302 0x1f2c94241818166 0x217476c82c2853b)) (q (w 0x37aa45bc8fd11e6 0x1b0c4af8e330eda 0x8d427b86670cae 0x1b5227bc073132e) (w 0x3392361cd83112e 0x3b8428289050ea6 0x16ac25e881b1886 0x18de3248637116e)))))) (q (q (q (q (q (w 0x14e43f580991ed5 0x8d430588970e8e 0x63403984f7132e 0x16a447e885d10d2) (w 0x13e44db857f0b46 0x1c4c55f86d90c6e 0xd9c5388ac50b12 0x435c0a48a191696)) (q (w 0x26dc568829d13b2 0x17042d187b90302 0x4b24161460b8166 0x21544298b6b24aa) (w 0x1cc195818d1296 0x8d455f89970db2 0x276430586c30e26 0x2d2c86b8149053a))) (q (q (w 0x16242d185c11432 0x1ee41b3804714e2 0x2cc4db81810afe 0xa744ec42c38e4a) (w 0x4b42305c9b70422 0x231c06a81c70136 0x63442c885b107a 0x265c2b180730656)) (q (w 0x222c44a823511d6 0x2b1431686490da6 0x286404dc6b314e2 0x435427b86d481ab) (w 0x6340398997046a 0x3542d488fd10ba 0x26dc2bf85891432 0x276434386890cf6)))) (q (q (q (w 0x11c30582c3053a 0x168c3dc818115a2 0x35639280b30b82 0x2cc06a817b2599) (w 0x2cc71a81810d66 0x497206ac0b3150e 0x4a5a0c0d23f1ba2 0x8c48238d232072)) (q (w 0x71e2ff83ab02c6 0x168c2e0860b220d 0x53c77c8aab0f72 0x35402389b715a2) (w 0x26c67a429d8166 0x15fc3058077082a 0x16242d187cb0b82 0x2aac3dc8a71158a))) (q (q (w 0x11c4db814f1df2 0x1a1c344867b01aa 0x38d40598ad1053a 0x201c77840778166) (w 0x26e21a862d03ca 0xc0c37f88d720f9 0x1fe435c838d0a8a 0x22bc58f891d15fa)) (q (w 0x16a447e88f316d6 0x4b4112809b192a 0x3be439a815313b2 0x11343dc85890d06) (w 0x2cc36f807715a2 0x5ec966804701aa 0x38d439280b300ee 0x1de0598a870166))))) (q (q (q (q (w 0x27f43f7922f1cf5 0x4a0c18c409b9e3e 0x8644ec84351796 0x336a06ac9fd041a) (w 0x1efc886829d8b12 0x1ee403b814501aa 0x44345a380b3008e 0x2cc3dc80770f7e)) (q (w 0xb0e0a792cc81ab 0x27f45a3862d248d 0x26c51f82c31556 0x35405987b900ee) (w 0x1c6c47a8ab681ab 0x162416185c3221a 0x2a1c3dc809b147e 0x1efc33d8dc3157e))) (q (q (w 0x2012161c0b300ee 0x443471287510926 0x28fc78f89fd0b12 0x370c55f87b90136) (w 0x2cc03b87bf0cf6 0x48841088ebc8633 0x2fec4ec89fd259a 0xb0c18c87bf1556)) (q (w 0x19ec6e18abf0516 0x1efc023858901aa 0x1ee403b809b147e 0xc5c84840778166) (w 0x289a06ac7bf0eca 0x61a03bc0b300ee 0x302442940b38422 0x10e0218a728587)))) (q (q (q (w 0x2eda18bc1b5040d 0x22fc4608b1f178e 0x10561d88d528633 0x135221cc4390915) (w 0x87c4cd44d58076 0x439c77c44f78432 0x40bc473921b0ac7 0x3122305c109021a)) (q (w 0x431436c83df0f62 0x28f45028a391476 0x40bc873918f1486 0x424023821f021a) (w 0x18b42d28a5687bf 0x1a0c0be8b511262 0x16245218a3d1472 0x1696023821f01ee))) (q (q (w 0x40bc4e1856313b9 0x171a2b1c109021a 0x49546348ee10d0e 0xe541c988a7115a) (w 0x1df467743958516 0x300a31bc14f1eca 0x2a2a324c0730436 0x1c441ef85a51df2)) (q (w 0x1c64864860b0a76 0xd9c2b18435049e 0x181c86789a9008e 0x1d453e85c10b46) (w 0x3aca1efc0770e42 0x1dc07b807502c6 0x158e1ef83b90f36 0x396c53f84bd17ad))))))) (q (q (q (q (w 0xd9c0bd85890382 0x16960a983c30e32 0x2a0c4e58ce914fd 0x11c8178a330b4a) (w 0x3be451945a58e32 0x29f454585a5008e 0xf7c39080750ac6 0x47ac20b43df80ee)) (q (w 0x4544245831f064a 0x1ffc7984417843e 0x2424316885d03ca 0x220a2b1c5c716a2) (w 0x5fc0a6889d2302 0x3dc55b88070ac6 0x286410f8a71158a 0x1afc3a98eb88ac7))) (q (q (w 0x217448d91c70ffe 0x2bb4316862f0c76 0x16242e38b511212 0x1696023821f0d06) (w 0x53440b8f2f056d 0x1c3c55f85a502fe 0x112443d80fd021a 0x5f4463897b082e)) (q (w 0x43c3e586830212 0x29c403b80470e86 0x113c2b18a87158a 0x3abc12e84170892) (w 0x231c43d897b086a 0x42407e817d1456 0x26dc937810d021e 0x1dc07b85890f96)))) (q (q (q (w 0x11f43418a19158a 0x478c5a8417f808e 0x40410c863f19fa 0xe145ed89d90226) (w 0x11c34180770b12 0x20ec4c1441782f6 0x396c25e82670042 0xd9c0bd8a190382)) (q (w 0x27e40a9807700ea 0x2adc0238683089a 0x158c67489d88ac7 0x11c03b8a71158a) (w 0x5fc03a8417147e 0x2aac5688a87156e 0x5fe1ef828f07be 0x1d7c3b085131c25))) (q (q (w 0x144a1efc795187e 0x3eec1ef8e210d5e 0x93c8648f1f0f2a 0x267408489bc882f) (w 0x169666589a88ac7 0x1d403b8721082e 0x422c516441782fe 0x1efc7dd8a61188e)) (q (w 0xb3a305cf1f0f2a 0x3eec27844218842 0x3dc91987950f7e 0xe0a278c3c30842) (w 0x311c16883cb05e2 0x2f1a466 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412530502476195242009),(2,101715093749800),(4,1805979735667294212),(8,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(22,16711860310),(23,515044718053547161499015979150),(27,8117414157133615939717),(30,626461740068109465145184551058),(31,7342691439533838475398),(33,136349240819719),(35,139094060081216),(36,31133566412661804285370376),(58,1139509673046237269),(59,139094060081172),(77,1148557009844887733),(79,9150557956290641444996),(87,1139548159376588957),(89,10330469431197724491796),(91,1117016417478754461),(94,1337586683192983560),(99,68916741670855888258367620),(104,14508622639543973983731720),(106,1148557008704020642),(116,12544200348019135275027),(117,8264843959344669401113),(119,314473646016451012195346997273),(140,15717068780756244143063044),(142,207993875794555024665588318212),(160,1139531664621682850),(171,51509329287318229683920247373133037572),(172,15237582613718174720022),(190,8701468188776658409987367395074069),(191,9372085523306754269269),(192,549700692145365843807141281937),(194,227806659927586938473215590408),(219,9224371956933029240979),(225,32644797613767974375989252),(227,9150598480989296959641),(228,1139531663682060445),(230,8412688192242479177875),(234,75263602084189761928953910),(235,29319919473846178935898120),(252,8228238735114278961292),(254,136354073288905),(294,2988723844902211919876),(295,139101979713693),(296,7674705805214861066376),(297,16712130614),(310,28317776298909169624835092882556359134184931999748),(313,828761848849604741),(315,8449437547608159715461),(316,7121289991447958012064),(317,1026915284316102788),(318,1026919682362613892),(319,455616342612931225477283119236),(322,74961592143371466979074180),(324,8621046651157975999391358970568708),(326,10920936384940078211079),(327,2031845),(329,252559716987521837668862312452),(334,29319919527919615060738068),(336,1035923583082487942),(337,1035927981128999046),(339,6491138615640223706682639711019045),(342,900826040695693328),(348,139102516584605),(349,68009493773203469805756551),(353,1265541735216627734),(354,38085074311363111413989420),(359,8412562077158187901096),(360,102266259734690),(363,7261835529744121302002566739337220),(366,76473745681688467896443048),(368,9408947485158948569250),(369,269902967459890680502558244892),(371,1121520015763841207),(373,119860593524936),(376,77078355890704604829434004),(381,1376296),(387,124825649438156246720233486),(390,1107991623554752675),(394,8191345248616529993875),(395,8191340761509778399382),(396,97020982920441166886633492),(403,76471679394125893476884642),(407,32038895664264827462058000),(412,9334921796641772290208),(414,869296994543485073),(427,163425616602537183589726994436),(434,837769598330101906),(439,1866130252360779871084523250941964),(453,28320028710927873761723731219455199240286527176710),(458,11601851326022682475921791372200483273406073159684),(461,855785096552431766),(465,9297978721614351212598),(468,101717107875892),(475,136349710737540),(480,101715093651496),(483,1148557009106690210),(485,140204713017532),(494,63473212966837899587181743815665393708),(495,77078356174452274557976748),(497,15237452002731508555814),(498,38386973864499874327928857),(503,1144052860663316671),(504,1265544484197007380),(511,1711436584052023325),(522,9334921796641302511769),(523,76473745578072688365854805),(525,869298643609600157),(528,9335079424828760301736),(529,1139514621251829917),(533,9408947485158948487325),(540,314465182133603519358027694100),(541,9298023808193998979227),(542,1135012671898681500),(544,1135011022027219100),(545,2398355975300804935697),(555,14462814842529937571886),(556,846777347407683748),(557,869299743725289634),(558,106115691282594),(559,1148524020670759074),(560,1008906931979452512),(567,1148522920622260386),(573,9371810785588281720979),(576,38388006895679902000398401),(579,15200409884801336999968),(585,140200551743650),(599,1121500773102297223),(600,887298196832829572),(601,896305396087570564),(602,950348591616016516),(603,124804368744580),(607,1459212463857246212),(608,1459221259950268420),(612,1031445275377049801),(617,1026932878649892996),(618,1026937276964839565),(622,16711745638),(623,1468229558850871302),(626,1040453574143418569),(630,999917878962151559),(632,631425893781140034433328554005),(633,1035941177416278150),(634,1035945575865442438),(635,702645111263600673),(640,1616818657256849416),(642,15053020595190753755202),(644,923326993851793540),(645,1139531116745236680),(646,932334193106534532),(648,986377388634980484),(649,119860593524899),(652,1585320401457225760),(662,1139529467276435661),(680,9076770979996205965462),(681,1076486768202145926),(689,734172511369601045),(697,68010047270111171421732997),(701,1117016417277452433),(709,1783494729120989230),(713,9335083931727190958242),(720,59485103001838242485684987619474292740),(722,900805697582309397),(742,959366236432547868),(743,65894390187793823386845316),(744,38388006895683750760792096),(746,999917878962077846),(749,1148536666665328775),(773,9408979025200216973474),(778,15237452008780970213426),(779,12986944727088527310875),(780,1950162546057314324),(781,9408978994413287473314),(782,626466878002847332019993878690),(783,124826092304153396034289690),(785,9076816019291618558130),(788,11363649242107861958661),(795,31133049957879182753316889),(804,19647332181198187853430801),(807,2150173130585465956269840052797468),(808,38386863053417298511839264),(831,7674633752568625479820),(838,77078356160945324436136098),(839,7969961829224622252167),(858,1148553157863153826),(868,68010194893607202269691932),(869,5132014198391870860210784898973858),(877,7221300466436869578084988995534868),(878,15436906723),(881,67102135271651103980306574),(883,38385793119740276307787798),(887,38388006873149807692054560),(888,1139547610023633080),(889,76473745600617077198487733),(890,112163609419941),(891,779215654804922503),(900,131405062922374),(901,16644890724),(907,1121531562246611128),(910,65289853441461269392728214),(911,1010197459362780702218998349890),(918,1391626030229389320),(920,9187491979583284314257),(921,1144045712428351662),(923,136903627571353),(927,1639370194458083372),(928,1639378441399271468),(935,76472970819333990231900317),(939,886396201694690895436865437737),(940,1648386740299874350),(942,127008023109777),(947,1013428127551529110),(949,8818611126460476784800),(960,1927607717301207090),(971,9150409305613543809165),(974,631424381738385789956677410968),(981,4990042273254063605149242020479144),(990,3689691126247949647876),(995,1148555905367113890),(996,1121500773102297238),(1007,31133566480219647456485417),(1008,1148522920018280610),(1012,1121531561642483865),(1016,1130507972356915350),(1021,76473782331960244600963234),(1023,10330613552982870114321),(1026,140203706269886),(1027,125355601207437),(1029,1751936540138848260),(1030,8191210140627708854419),(1031,1769950938648330244),(1032,9408956488511255027847),(1033,1148524020133961878),(1034,124824616366432827151122451),(1035,1823994134176776196),(1036,3318039),(1037,1842008532686258180),(1038,7748447747163028619411),(1039,15385147558008749203476),(1040,4612100396326377136148),(1041,1751958533056086060),(1042,562996686222671901),(1043,3547445),(1044,38388006895683750760775712),(1045,16711352344),(1046,136903694672025),(1049,3318029),(1050,3350797),(1051,9408708756992618053774),(1052,3350799),(1053,31133566403654604560826376),(1054,3481873),(1055,12987070831177568362525),(1056,76473265944715673285705885),(1057,1769972931565568044),(1058,262462330902642123870004674578),(1060,71635828136344082803212324),(1061,1013430876934635727),(1062,1112492474201571476),(1063,65289853477475222736257169),(1064,139104060145843),(1067,3449113),(1069,3514649),(1070,3547417),(1071,3219739),(1073,3318043),(1075,3514653),(1076,3547421),(1077,3318049),(1078,231),(1079,15385147558008279416877),(1080,12876304794493026664514),(1083,3449129),(1084,3481897),(1086,3547433),(1087,9408978992213727133853),(1088,126035017979635242799349786),(1089,1783483730447679532),(1090,14352044320389790793794),(1091,1819512527466643500),(1092,1842030525603495980),(1094,1589840494832894014),(1097,14794766178158820032578),(1098,14942340130748496445506),(1099,136354543165644),(1101,29319919505397767626555414),(1102,1787965337157812228),(1105,9408979010358152020125),(1106,9335043398231032996002),(1108,3137847),(1111,3547447),(1112,1896082519909613618),(1113,1945622115810689074),(1114,38085074315869460290191404),(1117,959372835784401053),(1118,8523224525002107011222),(1124,3547457),(1125,1535760461839237140),(1126,1148557009845059767),(1127,3252551),(1128,140204713124047),(1129,3318085),(1132,2990417),(1134,38387896201692564689485856),(1135,109960961769604),(1136,14610298737421724516418),(1137,954843394345042004),(1138,12986944728737727643665),(1143,981902380337037398),(1144,999917878961037335),(1147,1873515038850056200),(1148,7969822202790015082632),(1149,106115624304785),(1151,1860038328989663302),(1153,12544222866021097578525),(1155,869295895300382880),(1157,819735405523927094),(1158,4503229787095005882048728666259588),(1159,1139534414273028249),(1160,9187451426842921345160),(1161,1396163716931960851),(1162,684627416702812184),(1163,1008886589873487968),(1164,314473645684265489936201023517),(1167,2941239),(1168,3514721),(1169,810728206269186100),(1171,657604719426961424),(1173,19646815640836177815306257),(1174,3449189),(1175,3481957),(1178,33249260523574189116170278),(1180,3449191),(1181,3481959),(1182,8301904128514037399709),(1188,936844940499099784),(1192,13134568224770857803817),(1193,4056932569291829220163469974085673),(1194,15385039458423552778281),(1195,1134992872366907445),(1196,51177427936563469212387987540404125700),(1197,51177427936563469212387987541813526534),(1198,68915560935102388437680265),(1199,136354073264332),(1200,56825601668094157741260933),(1201,115759333124481663594061846),(1203,7674624745369370738828),(1204,1139548160584810669),(1209,3137877),(1210,968391031363379333),(1217,16644644966),(1220,28413151353713248679698452),(1226,1715907196182986784),(1232,3800421137435417001991),(1235,824258248953725061),(1248,810733703222796349),(1251,88515182559248),(1252,1013431976714764495),(1266,10330613552982870097937),(1267,1148541614803321039),(1268,119311306506264),(1275,15348082927576656674823),(1277,828762948495548566),(1279,869295345544487036),(1281,8191327264457543041159),(1283,837764099563708551),(1284,15348127941031868137489),(1287,9371909852130196578344),(1288,1139548160047816861),(1290,2031718),(1295,28412966863738020437499911),(1296,9408708773486836179104),(1298,689132662241525788),(1299,2031656),(1300,75864781077185156463607846),(1302,140202699489480),(1304,19647258416744840498020384),(1315,9334921797192467628177),(1328,9408965512753543741602),(1330,990909030103941189),(1331,1585320401323024416),(1333,846777897163571333),(1335,626466575771392427262316134560),(1337,136349240836228),(1338,1116978476005171285),(1339,1747442840008957956),(1346,9076770979996205965513),(1355,981901280825409620),(1360,869298094457921712),(1370,1013431976714739913),(1379,77078356160925530878091426),(1382,6916611196730894402570426700242964),(1386,12618036870511105556559),(1387,9076653869361651949718),(1388,6936804533563372576901),(1389,1720444885033271358),(1390,1540282755446382614),(1391,314466089898014508338383159316),(1392,3416421),(1393,28412966809682178847457288),(1394,11363577188362718978073),(1395,11363577188362450542617),(1396,869294245831483545),(1397,9408812373322977894598),(1398,3383639),(1399,3383607),(1400,1337624621243465764),(1401,16711483432),(1402,3416445),(1403,37782916796576829731733536),(1404,37783433354953239219109920),(1405,37783433323428041827393568),(1406,1720444882952634419),(1407,10330568524683647590420),(1408,140203706269907),(1409,32039670540121858879045636),(1410,1265563178176782358),(1411,1265563178176757782),(1412,8412697195593711812805),(1413,38388006882169101775986713),(1414,9150274186628532019249),(1415,1540282755446104086),(1416,1130524467246309524),(1417,9335115471769868869780),(1418,1396149973036736534),(1419,140204713017564),(1420,12544348973408069525524),(1421,9408852906269715611798),(1422,1148536666665402521),(1423,3383679),(1424,314474552489432276284576596023),(1425,140200014946457),(1426,7969952822025367224453),(1427,7969952822025367494789),(1428,11363464594523139842073),(1429,1117003218775326857),(1430,139104798736604),(1432,7969862735735947444360),(1433,1148557009710866622),(1434,1612349146651205702),(1435,136903761535060),(1436,14563876948),(1437,14563311640),(1438,14563876960),(1439,14563409944),(1440,140204712886460),(1441,8302025742199402438809),(1442,136901412290614),(1443,3468402264857574031380),(1444,136350247157824),(1446,2531613),(1447,1400652473018236948),(1448,29319919527919614859411478),(1449,17047691390),(1450,136903694680190),(1451,9408695258289840373902),(1452,12950091770787864870978),(1453,38387896273767753061204000),(1454,106115355779234),(1455,8302007694811517321352),(1456,3449141),(1457,1148555360443490497),(1459,11400551742402673942569),(1460,1148519072331612310),(1461,3416405),(1462,29319919527918515348176916),(1463,9335169500119842611360),(1464,29319919527919614859722784),(1465,29319919527907518755242016),(1466,2629941),(1467,7932955736791659724950),(1468,1040449725718405270),(1469,101709120864280),(1470,3449173),(1471,1866192158128120523177374324523020),(1472,1121520016703504534),(1473,115465033918161135642271766),(1474,8117540287063797637321),(1475,14093884498192558989367),(1476,3137857),(1477,2629943),(1478,7010469897823791005838),(1479,1445688469291827220),(1480,160950945671151468505186172948),(1481,9335025395928627650708),(1482,60755311558114304230326407),(1484,8117540287063462060180),(1485,869298094524932256),(1486,999917878961578119),(1487,1860020734655873062),(1488,1121520017038975136),(1489,11363577185613537116185),(1490,1116976830227316788),(1491,139103590645948),(1492,262470492037476332793191841836),(1493,136903694934200),(1494,118760679080022),(1495,136903694680247),(1496,846777897163399315),(1497,959370087072440467),(1498,7933005284632488460420),(1500,1148524020201029785),(1501,76471679389618445088997536),(1502,314467903397401868480129982505),(1503,30528513261094473547677716),(1505,38387453479834795660148768),(1506,105015844151461),(1507,3416373),(1508,139102986543292),(1509,139101979771037),(1510,2793781),(1511,10330361346455935041543),(1512,25692699239112873404039188),(1513,2150158270771006118239079124811820),(1514,14563876950),(1516,30528992889958886600376340),(1518,1391648023012311072),(1519,3514709),(1520,9076770979995400429718),(1521,9187491979583754051737),(1522,68010047053911997807755400),(1523,1013428677844189334),(1524,3383655),(1525,1720444883154198590),(1526,950360688727212182),(1527,1139534415481462938),(1528,7010483406423381401742),(1529,9335065933273479381197),(1530,15384967400829514850324),(1531,140204444418232),(1532,1148541614534819993),(1533,1139548159779184797),(1534,115465033918152339079282710),(1535,703187724824897537175839735820),(1536,7932928714643804045462),(1538,9334921797191997825177),(1539,38385793119740276106379296),(1541,3121461),(1542,122609976541310),(1543,3121509),(1544,1391681012522254396),(1545,37783433282875301464145940),(1546,14020097521897922011165),(1547,7969952819276588228756),(1548,7969898747490334834833),(1549,314474552304843223513463930918),(1550,1121498015665127448),(1551,9187433413538822406168),(1552,11437553318590417354790),(1553,3121473),(1554,1616826354777866278),(1555,11363464594523139973161),(1556,1860056471401119795),(1557,65288783381671362859958405),(1558,103366442524835),(1559,9371954918370892693659),(1560,1445724208050700348),(1561,37783433282875301464260644),(1562,314466088827936701284025155613),(1563,1387154318989631508),(1564,274854729019115366590001463342),(1565,3449175),(1566,1724930340168548422),(1567,1148557009711120606),(1568,38387896201690914952200230),(1570,564568668108900889777277214868),(1571,1139514621721690274),(1573,1878069772278267964),(1574,37783433305411993916112928),(1575,37783433305410893599178784),(1576,1387141674270367780),(1577,32040223973969267557703684),(1578,1603349094557589540),(1579,1121496924677243028),(1580,12618144956902162448454),(1581,139102919516317),(1582,1396149973036736550),(1583,13134545706772720951337),(1584,38387896215219308503482400),(1585,519972560299795235629690440237428496515116),(1586,74355727132377067843403924),(1587,314474552489432276285918773270),(1588,3514711),(1589,869298644079460514),(1590,21104030009139818081447655068085469228),(1591,1121517267924459668),(1592,1711437685778513980),(1593,1148557007630278818),(1594,7121271975399509983389),(1595,29319919527907518889558048),(1596,1927609368179474524),(1597,4612235510912603635741),(1598,19647332235247982129479712),(1599,19647332235247982129446932),(1600,1544788004811014176),(1601,37783433354935644885319712),(1602,37783433354935644281241632),(1603,314465182133603519358027825172),(1604,1148553159809269922),(1605,1108005919353659542),(1606,869295894964748445),(1607,9150274191577006022788),(1608,3121493),(1609,114860497212360430753120276),(1611,869298094524981415),(1612,1531274456545517588),(1613,1139516820342235293),(1614,9076667380160534036630),(1615,8191210155471317213334),(1616,1139516821416157346),(1617,1396198901773951014),(1618,4612100396326712680473),(1619,945824577910268267328631742508),(1620,15385147574503235821645),(1621,846777897297813668),(1622,1950092727203282982),(1623,1139547059999326365),(1624,8449437548707872874653),(1625,136903627808952),(1626,108210298332287599078989862),(1627,38388006841633956350369812),(1628,37783433354950489835978772),(1629,14021128846212858519629),(1630,623979815286658158755778363540),(1631,851279847053607069),(1632,1711436584052219964),(1633,15385147558010427047996),(1634,1148538865957093533),(1635,2531609),(1636,1914052384171261960),(1638,12987070831177568526368),(1640,828761849185280148),(1641,11400659830442998251558),(1642,11363577184513824161817),(1643,16711975012),(1644,1121499673590669476),(1646,869298094457880736),(1647,18740379517029239962648584),(1649,1265558230038773780),(1651,12987070831176427241489),(1653,999917329071923353),(1654,12987070831177568067609),(1655,26297162157928486757777430),(1656,1148555359906676919),(1657,309510702520422038815782387732),(1658,27808430166941764950343700),(1659,31133455808773400576704534),(1660,10330424401798990340103),(1661,2629913),(1662,38386973855493775927328800),(1663,19647332235236435579535368),(1664,1148557009711120574),(1665,12618144956902162473030),(1667,1396146124611698710),(1668,1540278906014556182),(1669,19647258394216945212899336),(1670,38388006873149807557795872),(1671,10330415389651463372805),(1672,314467903544831696534270951432),(1673,8117414157133615890579),(1674,62870636653085369849487502),(1675,1711436584052031539),(1676,1878069769794920477),(1677,8449599696438547423365),(1678,7748434238013413949587),(1679,117110270566547),(1680,15790975927630359339028),(1681,7969822190145161576581),(1682,62870046267194771252543621),(1683,16711843924),(1684,8117553784115428565140),(1685,1531305793096949842),(1686,1139534415213011077),(1687,122408425186410819356295234),(1688,7674552683927042113669),(1689,113260906021007),(1690,11806208974137992675345),(1691,7084252354570109820981),(1692,19647332212727234408218646),(1693,8302025743298780012704),(1694,990910679572062229),(1695,32644723813277031559643172),(1696,11806479192864883712025),(1697,84122774044726),(1698,1603340847750209572),(1699,119688342092277903713206338),(1700,1130504673687797908),(1701,6715317487940734992405),(1702,12544348967910376710169),(1703,136904298913976),(1704,1139511872942645421),(1705,9334921797192467628192),(1706,140202833838225),(1707,1013430876934242449),(1708,136903425572948),(1709,1121531562246709432),(1710,1607853794636169276),(1711,74357239914028594649227462),(1712,9076811514592278274246),(1713,972895730301067411),(1714,1117010917370028164),(1715,4685896367176019271718),(1716,900799093062967305),(1717,140204511600823),(1718,7121289990349184581792),(1719,8302025743848334500000),(1720,869298094524874897),(1721,1013431976446255264),(1722,16711598134),(1723,609126650177158998776142250116),(1724,314470321470415540720478142508),(1725,4605248180335926218953484603356482119204487172),(1726,569516195697485668369336287366),(1727,65288783476258500376731781),(1728,869295345544478880),(1730,37783433354946641343717405),(1732,38387195256937462955900969),(1733,32644723813301223768604740),(1734,139104999022653),(1735,869298094524874912),(1736,1013428677844271264),(1737,968375087236669593),(1738,1013428677844263072),(1739,8302007725051778171037),(1740,8302021240249377882269),(1741,65289410679057909577621637),(1742,7121298997547902492832),(1743,8191327264457543311495),(1744,69823657410009289765077124),(1745,28412966877232324765974536),(1746,626465669335282133316797669397),(1747,1040432681274720431),(1748,1720444885033402462),(1749,9335043396581027332258),(1750,9224227824150620029085),(1751,7969930299079226622021),(1752,9408708773487305965734),(1753,9076811516241478590614),(1754,846777897163235461),(1755,8117414171977224265876),(1756,139105000005820),(1757,2150190453584585897409895756611588),(1758,7969952822025031950489),(1759,314467902954580923272155963421),(1760,9408708773487171616928),(1761,140204511650014),(1762,1013428127954239645),(1763,66498484090639526938181777),(1764,8302021240249378193558),(1765,9408852906269715513494),(1766,74356059178275094828277920),(1767,1130533264211607716),(1769,7674750854956036792455),(1770,14020088513048594579485),(1771,9298023808193663434908),(1772,9076874545743393079471),(1774,9076626847213997645974),(1775,1612349146651205670),(1776,8523251547150365401238),(1777,8302034753246343667857),(1778,8301827554674377588872),(1779,66497856797758229383905413),(1780,1148557009710989502),(1781,8781650092015966797969),(1782,77078355904215403845820578),(1783,1148555360443285679),(1784,140204712829133),(1785,6494006103054195196039),(1786,8301904129064263057570),(1787,954848893111279751),(1788,1121518367436087446),(1789,9335065929974743187604),(1790,1013428674152357981),(1791,1139516821281816738),(1792,12544348966810663952413),(1793,7969952822021810364549),(1794,74659139314011080502747269),(1795,1720444885033402430),(1796,9297978754048064987190),(1797,9408947485158747242658),(1798,1135017067729657917),(1799,76472970796818191319736488),(1800,4575283464424686755886),(1802,14647012062339038109700),(1803,7121289990348714803263),(1804,936844940499099788),(1806,10330320812410021150725),(1807,13208364209366676987945),(1808,9408654724793481052317),(1809,11363649248705133256724),(1811,64382089111547529435299997),(1812,75264118773201901591314632),(1814,968371786755506323),(1815,118209647976595),(1816,25994340335139282386731012),(1818,16644644964),(1819,886461785994385625646570528800),(1820,1067478469435760772),(1821,108211847827261846859669536),(1822,906280312266797301755026128942),(1823,4021840609817492029444),(1825,3456759802610970293228846808983953707041439748),(1826,98530332310453589293457414),(1827,8191286701821307068551),(1828,1117010918041362486),(1829,12987079838376621506589),(1830,12987079838376621940768),(1831,140204712845502),(1832,1612345298024800335),(1833,67103352950426848959185046),(1834,9408956492909435797708),(1835,7674638256168252850309),(1836,11806208974138261053457),(1838,139102986404027),(1839,140204712845505),(1840,1026918033095172228),(1841,1148538315999994054),(1842,13208332681418425950249),(1843,12544240884268098854917),(1844,14020088513050138124341),(1845,8117540287063797440669),(1846,9335025395928627847325),(1847,9408812373322977894601),(1848,9335025395928628043977),(1849,1013428677307343008),(1850,136354408882380),(1851,9335169512216416821431),(1852,14942159953224739758086),(1854,11437229051169969717255),(1855,62871559003799854209179781),(1856,1148524020469465248),(1857,255044968012293734397450125334),(1858,9076667383459068944534),(1859,999917878962102407),(1860,9335178524913900683425),(1861,136904298651801),(1862,12987070831176964505632),(1863,208924121587772),(1864,4624934147632914851794182187778205),(1865,208915598762076),(1866,990910129817329812),(1867,8117535783463566090397),(1868,9335065929974743072916),(1869,972895730905170070),(1870,1711436584052072507),(1871,9408965508355497582782),(1872,139105000005852),(1873,139104999932113),(1874,136353871487108),(1875,115464222261428487545389103),(1876,623989487689483388551901184148),(1877,1720444882952527919),(1879,614076294861681134167680811156),(1880,3136189716049103593478),(1881,9076626847213997441172),(1882,4612068857384486019092),(1883,32040297760945562395926534),(1884,32039854998555396720312336),(1885,869296445055221784),(1887,3099395315889445421062),(1888,13171389646529085603860),(1889,9076798001594171465878),(1890,140204712902839),(1891,195720251220004),(1892,9408839382824302059682),(1893,65289927228437014676447380),(1894,1148544911525945506),(1895,11437229051170506792998),(1896,114859759342597481028755488),(1897,1878069770868924493),(1898,140200686092433),(1899,5010319740769923903644907185840276),(1900,10330559509787811454981),(1901,6896281739058667973788143892611076),(1902,1013431976714281105),(1903,77078245480477032210555014),(1904,262474421489161483201370275844),(1905,1396220891536703526),(1906,1603340847884836932),(1907,1139516820879220900),(1908,1148554809278136473),(1909,13208364209364596613161),(1910,9335178507319365796000),(1911,968378385771675814),(1912,9335043396581295685780),(1913,115461676867485035196833886),(1914,1148554809278111897),(1915,609131788111892360949530787975),(1916,38386973832974677137874966),(1917,140203236507838),(1918,139104999932013),(1919,7748752081750438496603893685411872),(1920,11806488233050628382752),(1921,108312969494662),(1922,1540298698834763798),(1923,1333088032240345093),(1924,10920927381589449711621),(1925,475426708082689692630238068884),(1926,1391629878721429524),(1927,1265537886321950728),(1928,74357129233564152391721113),(1929,14508622630536774728974344),(1930,115465402853036562720612384),(1932,77078356160925530878050466),(1933,1148557009711014095),(1934,140204712624301),(1935,140204712566957),(1936,1724948484660625468),(1937,38388006895683748747452445),(1938,932341890627543180),(1939,269902968788186869195566759980),(1940,33551602663459632861003820),(1941,139102986404013),(1942,65289927187904617560219783),(1943,14905446628855839596585),(1945,63778253305456582278062212),(1946,4990042280206309504225034221305990),(1947,609136020532996765652469596294),(1948,74961075566961964667256977),(1949,75264118746180302954217619),(1950,7969822190145161461895),(1951,972878684850626695),(1952,1445681871416770568),(1953,1013430875927609497),(1954,66796730625444760787353622),(1955,1121513417351692441),(1956,7969822190145161560199),(1957,309514329740872988338164072470),(1958,68915560935102388437680260),(1959,62870636653085369849487496),(1960,1148524020201005209),(1961,1148539963119689881),(1962,55616491367525793297211525),(1963,6457112614906776092808),(1964,9076770979996407218326),(1967,1148557007496159389),(1968,1067459227311112376),(1969,38387453520385335926317078),(1971,9076622340864584368191),(1972,1148557009912316094),(1974,77077212183564285625335970),(1975,1035925232349929606),(1976,1139540463198052540),(1978,1540353673946374166),(1979,8449437547608159789189),(1980,29319919527921814218211350),(1981,4612122917624860639254),(1982,1013431975439237273),(1983,1013431976379097248),(1984,12617964804669589348377),(1985,1139516820744904864),(1986,1387141674270367764),(1987,18135842874288826065534996),(1988,990910679573217413),(1989,1400676115538296870),(1990,12986944727638283100185),(1991,10330613566177009647636),(1992,12544222866020157857817),(1993,103670074941846170930438166),(1994,1535760461839351828),(1995,140202632265903),(1996,1013431976714756297),(1997,8117540287063193264261),(1998,631425893818114609917518667938),(1999,38388006841624610300231709),(2000,140202162692249),(2001,140202833731774),(2002,11363577191111095369757),(2003,8523368657784919343254),(2004,1139540462862344349),(2005,7969862735735947444372),(2006,1139548159443738781),(2007,140203706294462),(2008,17114456254),(2011,1878056574447427625),(2012,2039875),(2013,140204713099439),(2015,8302034751047723122833),(2016,2924853),(2018,123709488177287),(2021,36875853429412795251048468),(2022,9187347846801680384148),(2023,136903627645081),(2024,1400686560898859058),(2025,9335174021313602404500),(2026,972894631594926228),(2027,9408960992110882447510),(2028,19647332235249081641074710),(2030,11806353092076256960529),(2031,1121531561642565785),(2033,8302034753246813757597),(2034,1950087779065298964),(2035,1148541614534819985),(2036,9408852906269715611783),(2037,9076798002144061571207),(2038,1121518367436087431),(2039,9076838537839242788999),(2040,9076770979996205637767),(2041,1013430876934611104),(2042,1148541614803320989),(2043,13245334237813953413158),(2044,115457101809195093984813111),(2045,1139528917520589001),(2046,9335025395928627650713),(2047,1139528917520195737),(2048,11363757329598631878676),(2049,1130525566757953671),(2050,11806208975238779346969),(2051,8301958157414907936913),(2052,8302034753247350726816),(2053,35893456234921920675547322936431018116),(2054,68010268698602297154412704),(2055,1148541614467653792),(2056,9408852908468806017232),(2057,990910679572709523),(2058,1071986467646464175),(2059,8302025743848535875744),(2061,139104060408019),(2062,8302034751047790502041),(2063,8302034751047790600349),(2064,11437553318590417379350),(2065,9076798003793396162695),(2066,9187469458837173674137),(2067,62871706577752443885592712),(2068,7563957791726800871560),(2069,1139536614907093149),(2070,1148557008569802909),(2071,67),(2072,1117019166727536681),(2073,11806353092076257116189),(2074,4990042282019735149658621567631494),(2075,9076798003793396162710),(2077,68010047175511386971357332),(2078,7932955736241568268438),(2079,140204712960220),(2080,136903493345433),(2081,9335065929974743187652),(2082,7859141737249454194841),(2083,8302007711856162185364),(2084,68008866462291280396451976),(2085,1148518522240155798),(2086,11806479192865823432736),(2087,65289853509024612403519621),(2089,15237433991081509568534),(2090,9408654726442077364369),(2091,15053034108739421585474),(2092,38388006895667805359087654),(2093,1117003217700716560),(2094,21103705478202829551900480125868154935),(2095,9187437916045448609949),(2096,38388006954232195318456352),(2097,15089819494550180372486),(2098,15385147560759206117436),(2099,959366236768223379),(2102,15237433991081979469849),(2103,1720444884026613847),(2104,9335178522162974015650),(2105,62266801009150399167463567),(2106,6789194545579406041221),(2107,9187591054926460166291),(2108,41210611658986026705897795244264685713),(2109,8302007727800893153481),(2111,37783433305411992103944221),(2112,1121520014555783321),(2113,1603411766250586148),(2114,8301827550826086908040),(2115,10330361346455935025169),(2116,534855083523314630902685024391),(2118,950360688592978068),(2119,140204712845375),(2120,140204712976574),(2121,136903627546777),(2122,11474446838077608960055),(2123,1148554809278390456),(2124,14093884498193632993367),(2125,10330307299411780313096),(2126,139102985756733),(2127,136899399041048),(2128,1130524467044843668),(2129,869299194304995481),(2130,15237573608719084118071),(2131,64987179156600257604927636),(2132,1013430876934627488),(2133,1013430876733251744),(2134,9224227824150620070045),(2136,1945624866401779772),(2137,4612122914324513988628),(2138,65289115463598735545761925),(2140,1013428677843878033),(2141,1148541614467260561),(2142,139101979811997),(2143,869295894964731965),(2144,8301940153461960220805),(2146,123314344747336099095494722),(2147,900803498021822473),(2148,139102919237789),(2149,16711680064),(2150,139101979844796),(2151,136903694672053),(2152,1540278906014343187),(2153,30528992813381748808515604),(2155,28412966877236173258014740),(2157,1396149423549374502),(2158,139102986346669),(2159,693271812246240726328182636550),(2160,12617996332616565071891),(2161,954862087519248519),(2162,65289927187903518518485139),(2163,215421516141055859897210675204),(2164,1013431975707672733),(2165,1139534415213011140),(2167,126041880375618785197236244),(2169,2576128491667288936085707345477676),(2170,1013429776952729733),(2171,1121515609998917656),(2172,1116979029519540358),(2173,262463237744553761983627837444),(2174,17614096561584327188230061121174118446),(2175,901327947572958998693593579561),(2180,1148554259522642124),(2183,1000352269719158943043713048608),(2184,124833028351988749761298454),(2185,130881457479341079802462230),(2186,999917878961954963),(2187,11363649242107862130708),(2188,139104060407987),(2189,8302025743298779947161),(2190,9076622342514455814294),(2191,7933050317332106633369),(2192,864795044384989340),(2194,119687567288493311217205314),(2195,990909029500002437),(2196,11437373172956055117849),(2198,1112492474403037317),(2199,11437445230550093045801),(2200,309514329408786528776199782420),(2202,89767428043307229095829545),(2203,609136019573626447386241253544),(2204,8302025743848535761041),(2205,103367843486942513972305945),(2206,65289853400915678338400403),(2207,462799306899207946952516221462738133770261),(2210,2251609936497372893390938420232236),(2211,15089914069593136472110),(2212,1391648023146627120),(2213,2150190453584401461496005454520324),(2214,4612122914324849532953),(2215,119688342114800850189107244),(2216,11806353092076257017881),(2217,1139548160047980757),(2218,7932955736791659626649),(2219,999917878962077849),(2222,1035941177416278183),(2223,96716463884617087231197205),(2225,93096623194273017586163732),(2226,1531274456680013892),(2227,130881604994736979389620253),(2228,1441255788969967664),(2229,11363649245956354228265),(2230,1724914395572043824),(2231,1035941177416278159),(2232,810742502202318997),(2233,1387177408666705956),(2234,14093884496543895789647),(2236,32947139744644019507281964),(2237,89464606292576719482421256),(2238,2150098845719447346883892655210500),(2239,1000352269719158943043914375200),(2240,10920927390935567114248),(2241,13134536697925339521029),(2243,14020088513050138288205),(2244,8215069155849715135436939159814150),(2246,17613609726801645310645872814238875652),(2247,15089828501747556081668),(2248,9076653868811761819798),(2249,96718677692073663508422681),(2250,14905541226988472623148),(2252,1612356293946564646),(2253,119989097627488584571437060),(2254,1612345298024652847),(2255,65289853400911829846261893),(2256,17614238560735380151424580822902341649),(2257,7748456756011550802067),(2258,999908529421893767),(2259,119989023840511190087385094),(2260,10330568516986596392967),(2263,631418941572030871145016434838),(2265,53803323994527483543601180),(2266,115465033918169381509677135),(2268,140203236532407),(2269,14020088513049668362285),(2272,76472970796820940098805928),(2276,119687567144357779625852969),(2277,14093884496544365289527),(2278,9408708772937214402710),(2279,1148527868290211894),(2280,93091014645392451370721300),(2282,1837536825003573292),(2283,74356059178275094828253334),(2285,14610298719827592028177),(2286,11363487112520941248532),(2292,7305658333200229924999),(2296,9408695262138332397718),(2298,65289115526649130328965268),(2300,119688268305299409180672066),(2301,1139532215182163996),(2304,119687567306487366009823269),(2306,140204712976577),(2307,1035923583082487951),(2310,1107989974287311011),(2313,100616253898804),(2314,855785096552431751),(2315,14905446628856175190060),(2318,123709958094993),(2319,17114579119),(2320,9408979010358152175778),(2321,1603340847884836900),(2323,14020088505352482988085),(2325,114859316620739711664037924),(2326,14905446628856040955950),(2328,5756032705080064180249),(2330,140203706269871),(2331,88520954478620),(2332,88520953921552),(2334,10330320810210796642311),(2335,105015642783906),(2336,172884213794315999365151217887529065201710),(2338,6678405983748827086872),(2341,11363649248705133297709),(2342,172881056005580874663032708443925809012742),(2344,855785096552456327),(2345,9335065917328345866402),(2346,15385048483766427336781),(2348,11363685274753373192237),(2349,1013431976714690720),(2351,8301904129064732737693),(2354,7121298999747663904928),(2355,74355727132377067843428500),(2356,136351724003460),(2357,16711581748),(2358,1474612),(2359,1116978479696093205),(2360,75263934134592488791523476),(2361,9371648634557662142485),(2362,6752210975541687255068),(2364,169),(2368,1062963875161702575),(2369,140204377366732),(2371,227806659927573427674333478929),(2372,6308091860250353609142682482032660),(2374,55617266207344130883035289),(2375,9408979025201693687970),(2376,1139534415682797725),(2384,314470018906806646047871598609),(2385,1116979029653635204),(2387,101553347880813606199631905),(2390,2535563671855448907461402672087084),(2391,9408839379524223475862),(2392,1117016417277452492),(2393,1117016417277452494),(2394,1117016417411727520),(2396,314467903544966805623409025044),(2397,227807264501402406704774324244),(2398,1878122546353291284),(2399,11474257655553352679453),(2400,8117553768722064375948),(2401,58337459990954185596313753),(2403,7674777876553801015432),(2405,1139547060267884750),(2406,139104864698392),(2409,9335169494616445280343),(2411,1148557009844944998),(2413,1855500640340590612),(2414,6493961058811382956168),(2418,15827743311141397766173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755836 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc20b871909e1 0xbc220bc17f00ea 0x44b42108b3308f2 0x432413d83d312be) (w 0x3abc78f809b1796 0x11c23e926f086a 0x5fc03b80f700ea 0x1dc937902d082e)) (q (w 0xbc620b817f00ea 0x48d2278cb2300e9 0x1d7c4fe8e212506 0x3c7c5e58b41195e) (w 0x105c0bf8075086a 0x298412e884c8d87 0x12ec6bd89290dd2 0x370c55f86d91b16))) (q (q (w 0x14d433a860f0c42 0x168c5a083cb0e72 0x2b143df80f70b12 0x40408989fd14e2) (w 0x3c7c4ec863f00ee 0x2b542c58e1e8a6b 0xac44398aed17d2 0x111c243458b8516)) (q (w 0x48042c543e387c6 0x136c0348048890f 0x265c1f18487113a 0x1d1c3b9831d066e) (w 0x1b649418a870aea 0x11e455f88050516 0x11c3f6858901aa 0xbe44fe8a71158a)))) (q (q (q (w 0x14d41f98c470ec2 0x1dc080811313fa 0x1b0c4ec80470432 0x1d455b84f1147e) (w 0xbc420b8a1902fe 0x406041819c81ab 0x35620b828f01a9 0x35606a84171555)) (q (w 0xeb438b8da51351 0x1d406a80770f36 0x10d46228ef08227 0x44c6a5417f8cd6) (w 0x3dc06a807502fe 0x3b5c3d7411380ee 0x26fa178c3c30c02 0x27521f1c99f0212))) (q (q (w 0x53c4eb89d3072a 0x1624086810901fa 0x11341f187111056 0x5fc178811324e6) (w 0x11c06a807701ee 0x8ac369404780ea 0x11e38c80468227 0x3dc17887210b49)) (q (w 0x1a32178c7bf17f6 0xbc43df8bfb0ac6 0x1d40238ef50f2a 0x288a023c0d500ee) (w 0x5fa178c9cb022a 0x1d406a807701ee 0x3543598b3c80eb 0x11c03b807524de))))) (q (q (q (q (w 0x4b2c44b8d7282ff 0x5fc11892b50cce 0x1dc03a926f01aa 0x225c3694075808e) (w 0x40ac515417f8456 0x1dc4db926f021e 0x1d603a804701aa 0x11c06a86b32599)) (q (w 0x11e93c807502f6 0x1d632b86950da1 0xb4203bc567202d 0x3f9206acc471cba) (w 0x2b8436d439584ca 0x61a1f1c265178e 0xc648a84417960e 0x52478683748633))) (q (q (w 0x2f748ee448786a2 0x205c2279195245a 0x1a0c10f84870632 0x105a18cc07100d6) (w 0x347220bc5910292 0x9ac4ac44f18b32 0x10e229ace2306ee 0x2f1c8774563a32a)) (q (w 0x18868ca848a8b17 0x19d609385991725 0x13a40b9807d23d1 0xecc3d744e9853e) (w 0x1b0e1d986f08d1b 0x3ea236dc3e311ed 0x25a458b470f8ce2 0x95c1d047178f7e)))) (q (q (q (w 0x15148a2473584b2 0x1e9439a88bc8ecb 0x28409c81e48f73 0x7d487a80d88fdf) (w 0x2ec10541f5836a 0x2a5a43dc69f109b 0x37a445c6570cce 0x22b605d820b0a9a)) (q (w 0x229625088a5094d 0x22de32d866d12bd 0x257a185c30b05a1 0x22f63c587c11ce2) (w 0x7d6050822b03e9 0x235e1fb8407110d 0x39c2294c52909a5 0x4542473c7472036))) (q (q (w 0xd3c1b948eb8646 0xa4e2c8829291eb 0x29ca47bc1271a25 0x114c1494905824e) (w 0x2bb483690530b8e 0x1242149c14f205e 0x24c6200837705aa 0x44624a5c41d16b9)) (q (w 0x6425849698ede 0x13442668513002a 0x6425a85bc899b 0x144c00a80111612) (w 0x229612188a4933b 0x9b24fcc14d179d 0x44ea136c26504be 0x2bb48298293009e)))))) (q (q (q (q (q (w 0x2292027c683029e 0x457c15b4293885e 0x216442d8879118e 0x12b462c48a58316) (w 0x22a45fe44ab8956 0x1a0c22690211f26 0x122c2248f2e895b 0xd341364a058922)) (q (w 0x6dc00c426da05e 0x290e43f8bca9473 0x40bc40588470235 0x114c1418c5c8237) (w 0x295e3218ba8908f 0x267469285590d9d 0x133c01d84d121ea 0x17d42dc85970b7e))) (q (q (w 0x298605a80d889a3 0x410a583c1531cf9 0x6428984b50962 0x142c2bc80150022) (w 0x198c7a186d72152 0x2c5e1188b098bea 0x2cbe1328d4522d5 0xf8c4aa80f714c9)) (q (w 0x255469e837694cb 0x2d2e11784149667 0x1fac3e1874904f1 0x134c82142798fce) (w 0x2e5e8a4916a96cb 0x3afa5dbc34d22d5 0x61a5e0c37706a2 0x53c1a6828b0586)))) (q (q (q (w 0x445c08882d68587 0x22ac5e388791276 0x257a5e7c34d114e 0x331c7c24bd78c56) (w 0x2e45ab4bdb830e 0x84c0838f8696af 0xdca5eec34d029e 0x214c5e38aed161e)) (q (w 0x9e2601c18710aa 0x300a604c6710452 0x1e441ce4c43820e 0x1dec2e24c458f0a) (w 0x41c10982c29893 0x80c617820a8587 0x127a456c0b9115a 0x1ffa617c3430776))) (q (q (w 0x17ec7ef4c95829e 0x10b422f8ac69997 0x144c2cb879288bf 0x186a12cc25904b6) (w 0x1e4a12dc79508be 0xba43b943e987d2 0x100c4e1461b8e92 0x2f744cf4ac7945e)) (q (w 0x226488b4ccf937e 0xb4425a83e899b7 0x144c00c8011002a 0x42447d886a70dba) (w 0x1e547dd87bf1ed2 0x143c35783de87d3 0x1f9c1f4907104b2 0x37c43df903f0e2e))))) (q (q (q (q (w 0x237a12cc7951f76 0x6400880150e42 0x96432d8df11f62 0x11c423b836487bf) (w 0x144c25a879307be 0x4400a84b70f2a 0x196c46880190f7e 0x16f212ccdf104b2)) (q (w 0x4400a84b5027e 0x1d3426685130032 0x16f4078836487bf 0x38e42db43658f26) (w 0x1f921f4c7e31f12 0x36244fa44719ec2 0x2d7450089df13e6 0x2f3c8974717863a))) (q (q (w 0x277c4f989f50e9b 0x1294222845d137a 0x1c5e216841d0e2e 0x11746ff80bf0405) (w 0x6fc4f18d431216 0x3bb4216841d0e2e 0x8bc70284d320ee 0x142c7fe83e90cda)) (q (w 0x1c843c187850e32 0xf246658711105a 0x3c1c88b40bf8bf6 0x488c499887d104e) (w 0xa2c1a682650386 0xfa63bf8c588387 0x18a41808e43009d 0x2f1c577905320da)))) (q (q (q (w 0x105c0c3885510a6 0x84c20683fb029e 0x284c4cf8ccf020e 0x286c5078a17137e) (w 0x13e817834d0b82 0x220c197806f1139 0x2c1c42382db08a2 0x70c62e82b31226)) (q (w 0xa2c89a8d89179e 0x1036132902f069a 0x26ec4cd89b1213e 0xb5a38bc47d136a) (w 0x99449d82b300e2 0x27744e988ab226a 0xd3414582c30722 0x3c3488b48d1829e))) (q (q (w 0x27544cfc1070426 0x53c46887111562 0x13e1a6804f0e2e 0x277c4f981c313e9) (w 0x10bc7d482790e72 0x13c33887110452 0xecc59d8bae809f 0x63238bc0471346)) (q (w 0x2284523885b1ad2 0x35d41bb83b3061a 0x84c083872107e6 0x11c43c687aa91a3) (w 0x234451983b308c6 0x272c39082650df6 0x335c57982530e42 0x1372129c04f0e2e))))))) (q (q (q (q (q (q (w 0x94e12984718e42 0x278c3c183b30619 0x8a421782790fce 0x2fc02782530ce2) (w 0x36348b5404f8e32 0x1f9a05fc34d0386 0x1fc41a591191092 0xfc40c64253874a)) (q (w 0xfc6201810704f3 0x4b6a38bc6711f59 0x100c5ee4849a0a6 0xe443bd8f8a91a3) (w 0x27ac30549b199de 0x1dfc4d8460b8e42 0x1bcc16e46378c6e 0xb7621483bf0f5e))) (q (q (w 0x16cc7e6878d0ff5 0xb742108e0f16ba 0x1c6421483bf185a 0x6409f4421a196) (w 0x1fee1248b088de7 0x1ce42de84b912a1 0x420c3f149518f16 0x29948b5878b0efa)) (q (w 0x26c61328ae10cc6 0xfcc7b889510fcd 0x198c1f180f71362 0x44379495195c2) (w 0x42a42858579133a 0x10bc24d90ab0dae 0xdda24dc7fb0cc6 0x155c3b946f39f82)))) (q (q (q (w 0x16f22abc56d24b6 0x4a0237cc6f922e2 0x107620e8dff16ba 0x25424d8c6931b85) (w 0x1cc0c14951978e 0xe9c535827a8307 0x26fe21483591dce 0x5024eec6af243d)) (q (w 0x10bc60441419bfe 0x278e2358fb093bf 0x26724f9c14f17b5 0x26762858b130e8e) (w 0x27d63318f8916c9 0x18da500c5f91ce1 0x4fa31bc28b029e 0x2d3c8944a0f81da))) (q (q (w 0x84413283f09427 0x1a363cd868c87e3 0x27d250bd041145d 0x3dc43f387470f16) (w 0x126e331849b1437 0x1f9c71c878b2085 0x2bce1bc813d1ee2 0x2d3e50581c31445)) (q (w 0x227c25c892f18bd 0x264c6dd4b658b6e 0xd3c1a8832b130e 0xdc48c082b70566) (w 0x24cc06d8827218e 0xd401d83f30ab2 0x1f9c3669223003a 0x15b439c87711c72))))) (q (q (q (q (w 0x26745898e990f16 0x9942f986631fa6 0x3a2201ac95110ea 0x1b5c499878b0c32) (w 0x1dbc91189f50d9a 0x99433187390e8e 0x1e2c5b2837681b7 0x36c7b887e307e6)) (q (w 0x282c132803501ee 0x2a042f9817b0cc6 0x15b442540358e22 0x2bca06dc663133a) (w 0x406c82146198cc6 0xf7e33184cd07be 0x543b7c5130969 0x19d468d878b1422))) (q (q (w 0x198c26683df2086 0x1056124841487bf 0x352425c579152d 0x15b420e40d5a1ba) (w 0x16e02d820a92a3 0x1f8205fcb67017d 0x3cba3f0cfb113ba 0xc7c247499d912a)) (q (w 0x3cca4fac44b13bb 0x449c2dc819d0b32 0x56c2584a118bf2 0x17e450885bf02c2) (w 0x4bc3388a11a24e 0x39e420b918895e7 0x277622789dc96cb 0xbe06e82f3005d)))) (q (q (q (w 0x2782179c33705a1 0x1e2c77e4b67985a 0x29965708a65165e 0x2cbe09a83ab24cd) (w 0x20ee133806f1075 0x2552329c8710ca5 0x21c6132916b1782 0x38725d7c071231d)) (q (w 0x1c46874bc180e2 0x2bb477f86be97b7 0xc942484c09963e 0x20c46f4c2d880e) (w 0x333e1d58eb29997 0x288a66bc0270235 0x5448cd4ce1a39e 0x2bce1128af299cb))) (q (q (w 0x33a608580fb1035 0x30ba2b5c56b258d 0x272a193c429064e 0x33be524870f8e1e) (w 0x239e2f8866311cd 0x4082682c12f0b71 0x165c6624d0f829e 0x344e0b983a4998b)) (q (w 0x245268dc2372155 0x136c2e54d25827a 0x16448704d3d829a 0xa7e14f8d129a87) (w 0x2d2a689c0e50235 0x31f25a5ca3f13fa 0x29fa6a2c4030432 0x2fa5a7ca81169e)))))) (q (q (q (q (q (w 0x282c5118a8b089a 0x23326a5ca8114fe 0x3f7c52448cd9be2 0x1ce46774d7b8f2a) (w 0x282c5458b4f081a 0x35ec5408a7f1506 0x103651187270bf6 0x28740ea87ed009d)) (q (w 0x17ec4168a2f146e 0x1c9a0eac727081a 0x1a0c514440d84b2 0x352c145834d089a) (w 0x29f45058a231516 0x28cc0ea840d1502 0x75639385fb105a 0x26a439c82c30e1d))) (q (q (w 0x2a0453e8a49169e 0xb0e51181d51416 0x1e6c027825b1e31 0x27ac5248a330766) (w 0x288c1618a8714fa 0xb0e12c8a86809f 0x2a2c6a587b101dd 0xb0c5408a7d1352)) (q (w 0x2c4a161c1d5009e 0x2f1c532440d8ce2 0x2b8487f470f90ea 0x22940c5832510aa) (w 0xa0438782b2914b 0x11cc452814504a6 0x206c40b8945245a 0x2a0c3e580fb0216)))) (q (q (q (w 0x87c13286d914be 0xbe41f889cb0ce2 0x272c33881c90db6 0x94e10f89eb07e2) (w 0x5b40b980a111bd 0x89c05c88ad01ae 0x19c40e4833708e6 0x1b6e4f581071396)) (q (w 0xc9440b922d0ac5 0x1b6c18c8487063e 0x94c0328071218e 0x99452f8a830b82) (w 0x26a410f8a870f36 0x94e53e8a8b0d06 0x53403584db15c5 0x2a2c34182530633))) (q (q (w 0x26a410f8a8704b2 0x2a041618a3314fa 0x13c0ea8a7f1416 0xd44d4404f9446) (w 0x1bc424d8a49162e 0x13c5438a7f0be6 0x16cc06a40359446 0x3c12027cddd18ca)) (q (w 0x1a0c0a780ef1f26 0x14642248ba881ab 0x2ff48c089dd1c96 0x2c7c43c88c7124a) (w 0x216442d885d15da 0x2b8c0c584d910a6 0x45fa077c6830426 0x2d945fe88d70892))))) (q (q (q (q (w 0x21745768b1f13ba 0x756492891b1192 0x146475c85411ec5 0x1cc0ea8e4b0d7e) (w 0x13c0a280ef00d6 0x28cc1d690cf0f36 0x182c545868301aa 0x297c4f58a830842)) (q (w 0x84c5058a7f0db2 0x3d1c4d482b91396 0x2a0401a8a7d150e 0x1bc430c80da809f) (w 0x13c01a87270be6 0xd43888a86806b 0x8641108980809f 0x12445ba916a81b7))) (q (q (w 0x1fda077c2190806 0x39a20eac7bb08a2 0x994763892f12da 0xe6a129c72f0e52) (w 0x22c8cf4259a2ba 0x37b41e383ca8587 0x10863908a82878f 0xee45d54451958a)) (q (w 0x5dc43d45638bde 0x18660bb8db28c17 0x111436dc177073d 0x1c9e1d98c9c8e1f) (w 0x61a397cc370b51 0x1e6c39348a5821e 0x19142088c4c8e4f 0x235e141918c915b)))) (q (q (q (w 0x23848fc86390235 0x27208dd02f113a 0x5ac1d248df8a4e 0x394429f8c4892db) (w 0xfb41a082d09303 0x21ec05d8205210a 0xfb6123856d1292 0x28763c187871b59)) (q (w 0x192c1b98c0b0fb1 0x2d723ecc411022a 0x363c6fa84198832 0x3e547004a29920e) (w 0xc3c6ce4a37822a 0x1f0432b8ea2861f 0x4082532c6570d9a 0x2d3e51f834d257e))) (q (q (w 0x3caa030c0610749 0xcf45dd4b65885a 0x25a481e433d8172 0x5dc105833d1a66) (w 0x2fbc28781bd08c6 0x27f434886570da6 0x8dc3488a650bd2 0x6f41d98aa2837b)) (q (w 0x8dc0de89ef1aa6 0x11c4f68d52837b 0xcf43788b6e867b 0x17c4750803492d3) (w 0x8dc4b483b31532 0x1f0432b886d008e 0x8dc03a82a5037a 0x27f419c8a1880eb)))))))) (q (q (q (q (q (q (q (w 0xc3419c8a0c92d3 0x1e6c1d987af0be6 0x11c11b807512d2 0x1fec54c4075837a) (w 0xe9c53741bd936e 0x42ac01a430d8672 0xecc6a949698cc6 0x21b44b48a0d9532)) (q (w 0x1d0c4a849698672 0xecc19e49519b72 0x2544445433d9532 0x25464b48ea112d2) (w 0x10a413a845b0941 0x254213acee7074e 0x133222dc96922a6 0x373437c84990aae))) (q (q (w 0x1d42168dff0fba 0x1e343c487830672 0x2e9c3c5866304ea 0x9d622d833d0cc6) (w 0xb9c2f890a91179 0x21b45068663006a 0xd619c845b04ea 0x9d64f686c313f9)) (q (w 0xd613a82370069 0x27fc1d3861d1dcd 0x445401e42758f96 0x1b2c33186c7151a) (w 0x9d4186874f2382 0xd43e589ff074e 0x3dc45bc8e38807b 0x10b41508a9921d6)))) (q (q (q (w 0x5c48eb83a1058e 0x4c00687a71a9e 0x1b0c551400d86c2 0x3601a800d151a) (w 0x2a62186c4e10ba5 0xd4546833d9a9e 0x34b409f8dfa885b 0x2a8c22dc5950bbe)) (q (w 0x10b433186c30526 0x3601e8035001a 0x90c86690a90a25 0x43ac22d8663085e) (w 0x5c4f789ed0bbe 0x173c6b184b0885b 0x34b424d8ffb0d1e 0x1d42ca85df21d6))) (q (q (w 0xecc54c83b31546 0xd401e842d001a 0xecc6a7400d80ea 0xd45468a990937) (w 0xa1434b83de8aaf 0x2a8c2ca85df1a5a 0x342ab80750d86 0x494a006c035007a)) (q (w 0xd4006803d93de 0x1f2c4ff8326850b 0x12548668018864f 0x5c488a839f0d2e) (w 0x24f419c845b06c2 0x177c8758327085a 0xd403a82850f4e 0xcf20b8c00d075e))))) (q (q (q (q (w 0x340b88a8d075e 0x27f4929400d806a 0x11c01e83af1a9e 0xb9c53d4035801a) (w 0x11c551800d008e 0x179c186403d801a 0x16a42c38a870d2e 0x83c0c6885516d6)) (q (w 0x18b433592cb13b2 0x2e9a0b8c10f00e6 0x2adc5e3837307e6 0x458a142c10f07c6) (w 0x1dfc2d582e78972 0x2adc5b58bc7050a 0x28ac0b8810f07c6 0xf43d3849b074e))) (q (q (w 0x34cc3f84285801a 0x1b4c10587e70a9e 0x5144ec869b085e 0x6340c4820d041e) (w 0x43c0b8828510aa 0x1e9c00683a71456 0x126c4cb846300e6 0x325c1ce4285807a)) (q (w 0x1f9c24f878d1b56 0x2adc1738bf4861b 0xf424d800d07c6 0x83c0c68855178e) (w 0x10a4515420f80e6 0x49bc18683f3041e 0x1e9c006829313b2 0x83e231803d0936)))) (q (q (q (w 0x9d44df8d51093d 0x83c0b88a2b0852 0x1e9c01a800d050a 0xf424d899708c6) (w 0x92c34d86d2801b 0x27f400680750af6 0x182a03ac03d0936 0x92c03a92cb08c6)) (q (w 0xf424d89fd001a 0xf424d80351432 0x3601e849b136e 0x11c4f64035882a) (w 0x11c54b403d93de 0x364c01e407591de 0xd600683b1006a 0x5ec01a85a30379))) (q (q (w 0x13ca006c00d1d16 0x402a01ac54b002a 0x64008809502ca 0x199c2f58249002a) (w 0x9246ca86570cd6 0x212c88d403d8bd6 0x17ac36886912152 0x3f3c95940958492)) (q (w 0x1b4434890a92236 0xf40b8c2490bd6 0x144c0b2890c807b 0x15bc36290f5002a) (w 0x6f632b86670bd6 0x83e2f582491b21 0x5c42d181bd0079 0x3efc01e4171841e)))))) (q (q (q (q (q (w 0x924331888b0d2e 0x25201ec1710bd6 0x9240b8803d1612 0x13cc6e48018807b) (w 0x1c548718143031e 0x3e0c2f587fb04fe 0xcc4602830f058e 0x256124803d078a)) (q (w 0x199c0b8c5792235 0x3e1204ac095031f 0x238c4538115178e 0x248c6fd834d071e) (w 0x57c48584b50036 0x2540cf8f49028a 0xb2c7c185eb001a 0x111425383f3180a))) (q (q (w 0xf41e28331094a 0x41d485a40958492 0x924198830f012a 0x25601e83c50bd6) (w 0x2e6a0dec69114c9 0x2540c785131bfe 0xf412483c5037a 0x17ac1248d950bd6)) (q (w 0xf434d8f7c807b 0x8dc7bf403d8492 0x942d740958d36 0x249442e810d031a) (w 0x33120c7c91d16d6 0x840c3420f8cba 0x3a74441424b8316 0xd0407042759da2)))) (q (q (q (w 0x11476d427f8b06 0xa167338187031a 0x23c045815b124d 0x262c0ad8cca8527) (w 0x6940cf8f490526 0xb2e2318b768527 0x1412173c40f184d 0xc8c75c430d8c62)) (q (w 0x1e1c3c885d2861f 0x12cc25a85d2864f 0xce611a90b88663 0xfcc2058a2506f9) (w 0x8ec63a433d86ce 0xd7c5ae43df8772 0x10b689b84a5082b 0x34d222dc7191521))) (q (q (w 0xd3450944958436 0x144e32c85128937 0x27aa2a5c3c30f5d 0x155e4fe854f8e42) (w 0x144a2b7c5eb0da9 0x149432745138cd2 0x1d4c5ac868a8c17 0x193e334900c8c3b)) (q (w 0xd34081811702ad 0x1b0e2a18ba88d17 0x1b160cf90a7079d 0x812363c103234d) (w 0x302c60a41bf837e 0x1d7c27985dc8d97 0x1e7c40188050f16 0x1d3e3308d6e8df3))))) (q (q (q (q (w 0x1e264f0842916cd 0x227a2b7c6990add 0xa261a688990512 0x36ca3eec6650b7d) (w 0x14ac36847fb8d32 0x222e32a86d09097 0x421a471c1772095 0x118c1d248ef8436)) (q (w 0x602485c7a702ee 0x17a42e9492382ee 0x5945f3493d8f32 0x102490b49518bd6) (w 0xd342028fd892d3 0x3f40868816937f 0x27b61df8d4e93c3 0x77249ec6991279))) (q (q (w 0x1a045d449ef814a 0x16f24ffc6410c62 0x173631686450b9a 0x1f72506c5f317ed) (w 0x8c472347dd8bea 0x1a447f54a138d3e 0x28962c291389433 0x36c2537c1330b75)) (q (w 0xd641d3881300ba 0x2d6609a837c952f 0x203a5b3c12d2091 0x467471b480f81f6) (w 0x1f45304b6f8db2 0x230457a87da96ef 0x3f5437a85ba9737 0x2eee57a922a8deb)))) (q (q (q (w 0x2f1c57a8d1722d5 0x2fbe1108d3497cf 0x28da5ddcbc71775 0x111c4ff4a378822) (w 0x122c36086bf05fa 0x1b6471d49ff8922 0x3ec132848697ef 0x302e3268ba897fb)) (q (w 0x34fa05ec0bd056d 0x341a613c28b0db2 0x331c0c54c498516 0x31f2632c14f18a2) (w 0x198401a4c7d880a 0x325e36886d50caa 0x3276337865d0021 0x33163d184eb1abd))) (q (q (w 0x3fca665c6d921a5 0x10441bb4cef8cc2 0x150c75b4d07820e 0x53491e832c9a2f) (w 0x221c4218817111e 0x34b6248848b05fa 0xc5269ac5f10d9d 0x10ec0f24315844a)) (q (w 0xb3c5ae443b83be 0x102c10a8490859f 0x352e1d890889a7f 0x40da665c2651995) (w 0x1a942664d518d22 0x29be2658a6e9abf 0x1f726b1c65d0b71 0x199469a47dd825e))))))) (q (q (q (q (q (q (w 0x166409485b89a6b 0x1de43bf8d849adf 0x24948b3891c9af7 0x8440838c7e9b07) (w 0x151c3fa4d85869a 0x12c58f811b170e 0x193445f802701fe 0x122c63e8c7f1fb2)) (q (w 0x1ecc1a68c071a1a 0x31f6205844d1b0a 0x2a22486c69b1219 0x3dc8e84d858e42) (w 0x141c28786769b0f 0x20a634188288cef 0x173e2e784e10021 0x27064e08f21170d))) (q (q (w 0x34fa6c5c12b0339 0x2bbc6514d8d9736 0xad426b88730baa 0x16447e84ca38092) (w 0xe926c9c3551226 0x1c0414084d717c2 0x1c6402747038e06 0x36762be8e1897c3)) (q (w 0x36840ba816f0661 0xcc6005813e82eb 0x32d645789391969 0x3686133810d1e25) (w 0x1eaa6d2c2410dad 0x1c2449e4dab87e6 0x1862384c78b2006 0x1a0c5a346198f4e)))) (q (q (q (w 0xa7631e829c927b 0x36b64b8911312c9 0x10aa6e8c35311ad 0x105424f4ddb8d5a) (w 0x8ec51092c2882b 0x25f465a89789443 0xfcc4144cb58fea 0x258e4b18ada9bdb)) (q (w 0x37d66c783350835 0x258a6fdcc8d0452 0x164a700c683029e 0x1e4a2c9c3351bfe) (w 0x3b407885d70c4e 0x398c81184f28c4f 0x5dc3d385dc9c0b 0x386e3d38f109c27))) (q (q (w 0x38760bb8229040d 0x40da712c5ed1c35 0x2c045754e2b82ca 0x1e642f78e2a95d7) (w 0x178c2ca85d29c57 0x2b545d44e338f32 0x38e60148c529c6f 0xccc11980b9005d)) (q (w 0x39060b28c18805f 0x2052721c5811fcd 0x2ac29c41ad835a 0x1e7c61f40ab898e) (w 0x2982263c75f0d52 0x89c491481580f2 0x13be2778fa69247 0x38261fc1331c05))))) (q (q (q (q (w 0x2f92122c245068e 0x3b42594be5825e 0x12ce7198fed1bf2 0x221a701c1b91c59) (w 0x8d436743038606 0xcc600983309c5b 0xfe2db803f0c55 0x376a723c65d2581)) (q (w 0x1d1429c4ddb8f3e 0x3e744014e51899a 0x12cc6374e5b8f7e 0x12ce2ca85e31f12) (w 0x22b272ec44d1fb9 0x30dc48148ad8f66 0x24944138115186f 0x16e2738c91d16d6))) (q (q (w 0x4b44d44e7b93d2 0x203a73eca231396 0x594598480f8216 0x260629e89809d13) (w 0xc2a604c6831811 0x2dda174c3e705d2 0x34cc101430b8aee 0xf9e1af81b3074a)) (q (w 0x2cea2bbc21920fd 0x2dde61d86ff1a06 0x3941ed838906ad 0x22c43eb836d004e) (w 0x2b7431e84db0b52 0x40bc59d87010b12 0x2bd45b586830f66 0x2ddc49c8c3b12ee)))) (q (q (q (w 0xdac1ab436d92f2 0x12f407283db0712 0x1bac2d488b10fae 0x162456e863d09b6) (w 0x2ddc59d870106da 0x2dac34187b3205e 0x30ec4bb8af515c2 0xd5e36c89791272)) (q (w 0xdac25e81c50231 0x22c42d387d701ca 0x2b7431e84db0b52 0x2cec3828589199a) (w 0x30ec4bb8af516d6 0x25ec49089791272 0x1a0c3d983570db2 0x71601284be81cb))) (q (q (w 0x16ac2d4851f0f79 0xdae2cf862286af 0xa7a1b6c31f0589 0x11c4d6429f8f4a) (w 0x45475a43899356 0x20944ec43db904a 0x167e54c8a2b159e 0x188e54c80471545)) (q (w 0x34fa380c1291a49 0x17e416147058656 0xbf428d8ba88587 0x3a74248848b0fb6) (w 0xf6417147a59da2 0x2096083909a85c7 0x22c65e089f91139 0x3b72149cb3b0525)))))) (q (q (q (q (q (w 0x1e7c3fd49ad8c5a 0x122416d87d48ff7 0xc146d44a2b8812 0x18044884b7795b6) (w 0x232c2d54d258462 0x1954330895e9197 0x12246118c709a7f 0x822611c44d0816)) (q (w 0xb9446f4e998366 0x186634d861891bf 0x380a715c6a51c55 0x4d4380436386c6) (w 0x21ee11a887a8e03 0x15ba701c5f120f5 0x5dc165456f8492 0x25b63d3896c8597))) (q (q (w 0x2f9250cc59b1431 0x1e8c0ba4be58bea 0x59e0b38d4a82eb 0x2baa6a5c4631c39) (w 0x10441ed4aeb8d52 0xb8e39482e287b7 0xb5a70ec72b1e51 0x89c0c042d7869a)) (q (w 0x24ae195892a8303 0x121a324c32b0c91 0x449c268448781f6 0x21260a7884889a3) (w 0xc3a1f6c69f07d9 0x102c6c642c18582 0xa4e0bd8292861f 0x3682362c5ed0d89)))) (q (q (q (w 0x2f1c4384d8d80e2 0xb0616090fc90e3 0x1c0a13ace9304e9 0x40bc34547038f4e) (w 0x1e9674987a48d17 0x38e26d0c2491ef9 0x38e62d385a91d26 0x1acc2ff92370d9d)) (q (w 0x26c63e289b09d47 0x44a6bdcd7b146d 0x382a089c6590d2a 0x102472c446f88de) (w 0x11be3d0846e9cb3 0x156a71ccca91c71 0xb1c6eb4ead8ada 0x1ed430887d69baf))) (q (q (w 0x2b43a585389d5f 0x87c0a78b509d6b 0xb5616a86e89d6f 0x262a75ececf0561) (w 0x69c05a81cb042e 0x2ca20d3c2070416 0x29c1854b298822 0x19942f98ff48617)) (q (w 0x9401090d29d8f 0x44d462882b30512 0x99436c834d0516 0x847458a328043) (w 0x1c6454083f314fe 0x27ac1e487111b1e 0x3102767c2311416 0xa2c2268c1b1bfa))))) (q (q (q (q (w 0x2a047458a33069a 0x8c43d98a0b0c02 0x1c447678a49080a 0x3dc65b8e7c9837) (w 0x1e1c2c48d7f1e9a 0x2eb438c8a791492 0xf0c7a38a290f5e 0x27ac1188c1b1446)) (q (w 0x11c544860102f6 0x1c8c7a38bad14f2 0xf0c7748a8b0c02 0x19841754a239446) (w 0x49c8094c1b8caa 0x37f61d98c749aff 0x191c31a828b1a2d 0x2c1c1c88f810b8e))) (q (q (w 0x2dac5778aed0b52 0x53c2c4885510a6 0x3b6a68bc10f069a 0x233c53f8bdf23f2) (w 0x2e8c26f870d1142 0xa2c15485431502 0x2bb41c88f810b8e 0xd342c48a5f15de)) (q (w 0x345c0c480712352 0x53c54180471512 0x4a24489470d821e 0x2e8c88b83570552) (w 0x1c4386889911e6 0x43c68b91a90312 0x162452f8a83069a 0xd5e0238a89029e)))) (q (q (q (w 0x3cbc8878969091d 0x23244fc8aff13c2 0x4340c4470d90ba 0x28ac46b496980e2) (w 0xd541a98779070e 0x235e38c8a7e870f 0x212e34d884b1b21 0x348c0d180551219)) (q (w 0x5944a885eb0462 0x19fe2c2867e921b 0x272257fc2411aad 0xe1c1c94ba38d2e) (w 0xe1e817844d071e 0xc5e3538225062d 0x222a2a5c54b24d5 0x14ac36a488b8d2a))) (q (q (w 0x22c6c5452b8da2 0x1cc10d80d09a2f 0x445c08582d69aaf 0x24ec43c88a7178e) (w 0x3a2e1c88d8b9156 0x390a5dfcbbf17a1 0x19947cd4ecf8bfa 0x6d432c862a9daf)) (q (w 0x22bc46482a68c57 0x39062f68e40854f 0x3022773c28b1269 0x3ba6429885d124a) (w 0xa22776cd85159d 0xf246c74ef1897a 0x9861308c269deb 0x309e26d815319ed))))))))) (q (q (q (q (q (q (q (q (w 0x33de3e286a71005 0x13d206ec53701b9 0x19545a14efd8e26 0xcc8464b438b2e) (w 0x35da77fc135187e 0x35de1ac81310242 0x632600c3591801 0x12425d7c187175e)) (q (w 0xc94204873d1736 0x2fe62bf8bf89737 0x3bea782c68316ed 0x221453b4efb88d6) (w 0x3c1e0a689e094ef 0x437c5d788d50389 0x2c2a0e2c9f91d7e 0xd4c7ec4f0d8d06))) (q (q (w 0x34241c74f1187f2 0x16fa684caef15da 0x376489b44cf899e 0xbce1a082f29bb3) (w 0x1b326cbc22b1b2d 0x192c6114f178d36 0x3c863258d0c9e33 0x39726ddc0fd1b75)) (q (w 0x46ea794c97d1192 0x26562048325132a 0x3022798cb8913b9 0x3cce45f88c71242) (w 0x3fe27a4c63d22c9 0x11348194f299e52 0x303e6078ee49e9b 0x3e324b3c0a512cd)))) (q (q (q (w 0x4ac0804ee58c8a 0x1ae428d87d29eb7 0x160c6e94f5d8c82 0x8ac69a4dd3868e) (w 0x15548b74f618d42 0x128420c84a48aab 0x10a42c982ce8833 0x2e9c70742cf8686)) (q (w 0x22bc43e8ebc8b27 0x1a746b94e0f8506 0x107620e87e49d7b 0x49b23f2c1152001) (w 0x10a49364f6398d6 0x1ba429081c49ecb 0xa453b41c58dd6 0x3aae755832e8dd7))) (q (q (w 0x89c10481d31c31 0x1e146674f698172 0x34a632e8d28999f 0xa9e41382a718a1) (w 0x3952233c4670835 0x198426746a98d52 0x13be0b484ee899f 0x41121aac3551ba1)) (q (w 0x382a6e8c3590756 0x382e4f5867b1ea2 0xbc46c081911d65 0x1e6c59b83c901ee) (w 0x395630189eb07be 0x36040c881951d65 0x28da0c8c79b0792 0x2b740a291cd0696))))) (q (q (q (q (w 0x30545a984651c16 0x2bb44b7819124da 0x39542d488f317be 0xf243cd83df1396) (w 0x18f4301858913d6 0x2cf45ea80471dda 0x37d46464191966e 0xf2451b89cb0476)) (q (w 0x16240238eed13d6 0xd343018b3717aa 0x39456d43dfa4da 0x37042228b530d06) (w 0x1c44540822f0832 0x5ec38c8a7f07be 0x3bb44f58b3d0792 0x180c59b8bd5008e))) (q (q (w 0x3940c88a3281cb 0x64634680e58c06 0x362418e90bf0041 0xf7e1e48a230492) (w 0x8ec62e8bcf1395 0xfcc24f84a7088a 0xa2c6c4831d0042 0x37b477a44a79416)) (q (w 0xf24156822f042e 0x2eb453e863d13d6 0x2a243c38ae91396 0x3d1c16e87af14f2) (w 0x2a041ef84a724da 0x29fc3918a0b0e22 0x28cc5aa83c90e32 0x39607283c90322)))) (q (q (q (w 0x3920c8c0811e79 0x450540e58e42 0x181c2e087230e32 0x106216ec9a914fa) (w 0x153c1df890708ba 0xf7e37f913a8793 0x332a1e4c3c924d9 0x129e1a691171de2)) (q (w 0x16a22a7c073065d 0x43c8594a378c7a 0x34043b583ca95d3 0x3a2a12dc25b08be) (w 0x1e5412d43cb8516 0x211c86d854e84b7 0x84159872905b6 0x70c6c491351b16))) (q (q (w 0x153e145834d04ca 0x1dae1a68d8b225d 0x10b259bc77f146d 0x1c44220842d88c6) (w 0x37f46b687231aa6 0x27ac1b383b30f36 0x414c4298c94967b 0x32363418c15829e)) (q (w 0x3406540854f11ad 0xf2459e8a3308fa 0x354e38887211416 0x20965948cc71049) (w 0x1c448b582891501 0x1c423584a307e6 0x33226c0c347069a 0x45ac540889f0516)))))) (q (q (q (q (q (w 0xd3425183f30e22 0xd1c6c0846b04ca 0x29ec606842a9993 0x10ae54589eb192a) (w 0x1e542158cc91315 0x3b34740442b9516 0x45cc1f987571502 0x2f1c5f4916b05ce)) (q (w 0x27ac215885510a6 0xb9e1328a8b069a 0x11ac0d387110df1 0x53c4338a7b181a) (w 0x2ca44cf88a1028a 0x272c08384110c8a 0x354c54588d705ce 0x2cf4519834d1416))) (q (q (w 0x69e39183c90e42 0x282c1ab8be114f1 0xd5e3888d0085cf 0x96c54587231416) (w 0x2cf451981a71512 0xf2423e872113d6 0x5147eb8e28834f 0xd5c1c88a8b181a)) (q (w 0x29fc1a6828b1b16 0x1c645198a811416 0x29ec34687110e46 0x96e1e4847d14f2) (w 0x69e07281a71055 0x22d43e78e0f1165 0x1cf408b828922d6 0x1b640e184a70fbe)))) (q (q (q (w 0x10ae1a6858904ca 0x29fc25387231415 0x43c38887191502 0x1a36415872114f2) (w 0x29fc505814f0795 0x1c64391825b1502 0x20ac53e85f30e22 0x69c34685a3069a)) (q (w 0x96e39080e50792 0x110439187110859 0x27ac6fe83671ada 0x10b61d9879b001a) (w 0x110650582651a0d 0x29f412d842d1465 0x69e1e481a70e42 0x2284497885b0389))) (q (q (w 0x8a44e58441113e 0x29fc36c826517fa 0x1c4453d8a810e32 0x297c10685a31966) (w 0x29e20e2c7231416 0x445a12dc1c507b6 0x29fc5e38b6b166e 0x262c4f2871910aa)) (q (w 0x272c121823f14fa 0x71453c810f04b6 0x7160d387231416 0x272c4c590c71049) (w 0x28cc1a682290466 0x1c8c50581c50766 0x2a2a0e2c0e5034e 0x282c23e8e5f06ae))))) (q (q (q (q (w 0x71454482e714f6 0x1dfc67a425b8e46 0x2f1c1f191170c5a 0xb9e08788a510aa) (w 0xd5e659804f14f5 0xd2c4f28cc719a9 0x51452387271316 0xd5c53c810f05ce)) (q (w 0x1c6453e8a7f04ca 0x96c51983b3001a 0x1c8c50581c51512 0x360d3820d13d6) (w 0x320e2cd791c39 0x1a0c14e400d8e42 0xc1402690fa84b7 0x45c630840f07fa))) (q (q (w 0x20a48308b510206 0x1a0c12d8cfd0f66 0x20aa173c63d0b12 0x3182006c0e5001a) (w 0xd5e3418b510eee 0xd5c31687230b25 0x10a4167849f088a 0x30bc5054357877e)) (q (w 0x31341568c9507e6 0x3184492844510ba 0x8a44e5864519da 0x53c1ab8a890f66) (w 0x1a0c1df89eb041a 0x36aa1abc5f314fa 0x19146308c4d088a 0x272c0278a890f66)))) (q (q (q (w 0xd6445d87190e46 0x1a0c1ab8a330f36 0x1c4410685f314fa 0x323453e404f877e) (w 0x282c14582ad046e 0x20ac8678a330e46 0xd5e1df87111502 0xd5c02782370c0d)) (q (w 0x3052027c5c11056 0x3a1418d8a330502 0x1d8433d81ed03e2 0x127c2128c6b05c2) (w 0x8dc53e846b055a 0x1e5439186b51416 0x1c844f5804f1516 0x34936882b077e))) (q (q (w 0xb72027c0e5034e 0x29ec5d689ed1966 0x49b40278721077e 0x341a006c0e5001a) (w 0xd341e5404f8d96 0x7c634a862a834f 0x1f1435181b71769 0xab62908e3e836f)) (q (w 0x4d416ec6611731 0x299c14242e18bfe 0x141489288e4850b 0x81c2ac820286af) (w 0xe9e1d3926c8767 0x1eaa1dfc69908dd 0x1a5c2ad43c9882a 0x3bf42b943cb89c2))))))) (q (q (q (q (q (q (w 0x141c00585ff0116 0x14c028839a882b 0x10963488f9880a3 0x49b216ec5f105b9) (w 0x2cbc93644299d92 0x110645d926c885b 0x1152283c9491bfd 0xb7c1bb44559172)) (q (w 0x2d7420d8db68ab3 0x1cfa2adc229066a 0x15ce28d856511b2 0x127c6178ecd1edd) (w 0x18ae018850c8b27 0x31b2346c5190ca5 0x210c22a46b58c82 0x30ec1f4837088ab))) (q (q (w 0x42644be8979104e 0x1b2e1fa8ae487d3 0x1c9e4ee922d1409 0x1eae35e8bbb1239) (w 0x6f23e7c10f1631 0x1de473447df8bd2 0x22ce0238a9e904b 0x22c245acc810b95)) (q (w 0x102444448b99a86 0x209641283729177 0x23f45ef882712de 0x1a6c94848d9880a) (w 0x273402389ce933f 0x9945e38b32939f 0x27ac3168be693d7 0x282e3388c6e940b)))) (q (q (q (w 0x2e5a000c00124d9 0x291e1a783f50892 0x1252533c2171159 0x2402572c10f171e) (w 0x25cc84c4b2f9896 0x43c52e8a4d1632 0x2e2456d4973a29a 0x1347584a4da326)) (q (w 0x11c58c8eec809b 0x2cde3358da49667 0x2cf61ae81290701 0x2e261a6826521a5) (w 0x6747ad80790969 0x2e663ba87d6971f 0x2eb62ca85e30b6d 0x34825f0cf2f22a1))) (q (q (w 0x10147c24bfd9242 0x30562238f10981b 0x485c0a98027102d 0x244c1b883732496) (w 0x22bc4138c5d0722 0x1a2a617c34d205e 0x44fc58c468b8096 0x25dc2028b6b1df2)) (q (w 0x16248178ff91642 0x1a2c1c64b198c7a 0x2a3a345c34d071e 0xd541c948b39166) (w 0x1cfa1aad02f071e 0x250c15e831f172e 0x14942a388951872 0x1f545c387f50c22))))) (q (q (q (q (w 0x2a447d289d2857b 0x31c474782bc871f 0x1ecc153897112fa 0xaf6202834d205e) (w 0x358a2a3c1651d35 0x8b440a46118b2e 0xaf622682bc902b 0xaf24a1cc551cd1)) (q (w 0x11e410442bd8f96 0x32fc4f744798172 0x4940d884791c42 0x7740528e2093df) (w 0x25a41c34b8788f2 0x22fc4b28853115e 0x53c7c08d091212 0xd521c3c589089a))) (q (q (w 0x443b74b9792d2 0x18cc7bc476f802a 0x1ecc63d4c398cfa 0x1af262ac44d1897) (w 0x18fc142488d911a 0x42548104c5d8426 0x345244c6b8f66 0x24bc4b8894298db)) (q (w 0x10141b8889f104e 0x103c92c87d49287 0x200c38488049903 0x1c2634c85e90f2a) (w 0x175a642c7b31909 0x2ca2646c59d02de 0x2ca632584111822 0x31fa663c2112461)))) (q (q (q (w 0x2ad263fc34d089a 0x1e646b04cc98cc6 0x33f63388f9a99ab 0x16e2680c4d71b5d) (w 0x354e3e0865b007e 0x49b26b0c2f31cad 0x109c9364c7398e6 0x1c4464b8e32884f)) (q (w 0x469427a4c978bd2 0x1624084928689eb 0x35b60b28faa9ac7 0x409a6c0c12f182d) (w 0x49b211fc23f068e 0x29ac93645cd8b9a 0x362e357884c94d7 0x369627085ed0a8d))) (q (q (w 0x1286252894b0941 0x17524a5ce671c29 0x395c04b4dab82de 0x15f40704daf81be) (w 0x1e9675787a49b6f 0x2fca09dc13b24d9 0x40544004bf38af2 0x1ab46444ded8ec2)) (q (w 0xd3c17e8e369913 0x18c48c984910efe 0x2bb446383731262 0x214c42d8bc7103e) (w 0x37d610f840510aa 0x2082096c12d24d9 0x1f249364dfd880a 0x37d4320881e8f93)))))) (q (q (q (q (q (w 0x8b40804dff90aa 0x143c3518e048203 0xd761ae926c9c0b 0x37d610f8df50319) (w 0xdca705c3b91ded 0x124417e893117a6 0x18c46264bd38916 0xba406b4e0f8f6a)) (q (w 0x158457b42098412 0x4cc2674e1d8e76 0x11dc67b44cf8bea 0xef61de926c9c53) (w 0x38ce10881071261 0x324e47e89711925 0x192c6498869039d 0x10c6218926c9927))) (q (q (w 0x49b2137c26f24d9 0xdec93643c38786 0xdfe1bf926c86f7 0x49b2139c27324d9) (w 0xdf49364ad795ae 0xeb61d6926c86fb 0x49b209ac13524d9 0xe0c93643818702)) (q (w 0x2b6656c926c8707 0x49b209fc367027d 0xd9c0a14137826e 0x496092926c8287) (w 0x49b2090c12124d9 0x4c493641298252 0xde61bc926c8263 0x49b209ec13d24d9)))) (q (q (q (w 0x9c493643bb8776 0xeae1d5926c84e3 0x49b21acc35924d9 0x107c936435b86b6) (w 0xf561b383d4883f 0xf321e8c36707a1 0xd9c1e743cd86ce 0x9f61b3827c879f)) (q (w 0x49b221ec3670879 0x10cc9364435886a 0x32ae655926c8867 0x49b266cccd924d9) (w 0x32fc9364e379d66 0x315e62b926c997f 0x49b2483c90724d9 0x36d493648139026))) (q (q (w 0x2c8e591926c9b6b 0x49b26decdbd24d9 0x32f49364cd199a2 0x311e623926c997b) (w 0x49b26eecddd24d9 0x3924936427784ee 0x3926736926c9c7f 0x49b2717ce2f24d9)) (q (w 0x3c7c936495d92ba 0x2a86550926c9cab 0x49b2736ce9124d9 0x734936424f849e) (w 0x2c9e593926c839b 0x49b2713ce2724d9 0x12bc9364bfb97f6 0x37066e0926c895f))))) (q (q (q (q (w 0x49b2742ce9724d9 0x3ddc9364cb19962 0x3a3e849926c9d17 0x49b240ec81d24d9) (w 0x25d49364e91a0ce 0x3a5e82f926c92eb 0x49b274dd05524d9 0x43949364eb1a1ba)) (q (w 0xae615c926c9d67 0x49b222cc45924d9 0xd9c8904ec9a23a 0x3bc68c8926c9d9b) (w 0x49b275dcebb24d9 0x48849364de19bc2 0x3bde922926c9deb 0x49b2710ce2124d9))) (q (q (w 0x2ec49364ef99e16 0x3c2e946926c9763 0x49b204dc09b24d9 0xd9c17841c7838e) (w 0xd961b3836485e3 0x49b219ec33d24d9 0xf1c9364a299452 0x3c46867926c878f)) (q (w 0x283a78fd08124d9 0xd9c3624a0f86ce 0x2d9e5b3926c8d8b 0x49b25accb5924d9) (w 0xd9c21d4d6f9ade 0x27061b389c08877 0x49b24f6c9ed24d9 0x2a5c9364bb39766)))) (q (q (q (w 0x167e1b3859e952f 0xcc2380c70124d9 0x2d0c936433186ce 0x2d0e600926c86cf) (w 0x49b2600cd4924d9 0x269c9364d49a11a 0x35de6bb926c934f 0x49b277fceff24d9)) (q (w 0x10649364dd19ba2 0x333e667926c8833 0x49b259ecb3d24d9 0x164c93642cf859e) (w 0xb86170926c8b27 0x49b24f7c9ef24d9 0x39ac9364b87970e 0x35666ac8a989cd7))) (q (q (w 0x131605384c50a71 0xd5229cc25f06ed 0x90c4ec4f3d85a6 0xbe0178f628487) (w 0x455a45dc3f91175 0x11e465f4f478d5a 0x3e6c4824479970e 0x1a4c32c8edc920b)) (q (w 0x16542f08e6e970f 0x3dae1d58ad69ea3 0x230c57688571171 0x30b48ca48b9917e) (w 0x225447088b92066 0x190c31986830432 0x227473c84169ee3 0x11248ca888313f2)))))))) (q (q (q (q (q (q (q (w 0x40cc61689dd1782 0x8647b88f331dd2 0x14646314bc18d06 0x3ba458f89251c96) (w 0x2774616885310ba 0x39e607c8416985b 0x3ae42228bf725ad 0x2adc1f984952066)) (q (w 0x29c4562903f1682 0x1afc28c862d0c66 0x2b4441f8acf0d7a 0x21746168be9124a) (w 0x2b1445c88b110a6 0x15da45cce7914e2 0x2bd441247778eee 0x147c25f4825978e))) (q (q (w 0x3dc62ca8e02985b 0x36cc7b9cf89141d 0x626d9c5950bce 0x1d9c2ea8017007e) (w 0x1e0c7c48a0f027e 0xfe7b885950bce 0x527bbc72114e5 0x139c2f387671b92)) (q (w 0x1a4401f90369b93 0x35bc07687670032 0xfe7b885e70026 0x179c3cc8f8914e5) (w 0x3b601f8fc50b2a 0x36cc7e289751eed 0xfe01f869b01da 0x16dc25881691b91)))) (q (q (q (w 0x179c89381230aae 0x3712076cf710b2a 0x16e4076803f0afe 0x1d9a01fc5950bce) (w 0x198432a801902de 0x2e7431540ed807e 0x1432258c5b509fe 0x13842ca84b1164a)) (q (w 0xfc2f38fc513fa 0x1a5c390857f01da 0xfe01f87211a7e 0x3b632b86670b9d) (w 0x43a2258c6390c39 0x349c54c44e18456 0xe343be8e648b6b 0xb6c16a438d97d2))) (q (q (w 0x18760238eec85ab 0x3752315c78706fd 0x16146d746618822 0x2f1c5b5872e8d23) (w 0x17b40b4819c8d2f 0x47c284472f8102 0x100c7ec4b258256 0x149439f4b9d869a)) (q (w 0x36be20287d71cd2 0x363a6d9c28b20b1 0x152a250c4a11942 0x317a650c3c30c56) (w 0x2a8a6e2c2b3004a 0x3fdc8cc4dc9805a 0x37562268cb50ef2 0x328665087850de9))))) (q (q (q (q (w 0xb5a734c599018d 0xd3488b8c5f0052 0x13c61ae84f085af 0xf227b8c35d06f9) (w 0x28a21e4c3b12146 0x191440f4a29846e 0x18cc52b4f798822 0x16642cb876e94af)) (q (w 0x3df618e8d408b2f 0x124202fc05f00c1 0x2da451f40618582 0xccc05c80dc9f07) (w 0xbe1198f63005e 0x215c45880f9175d 0x2ebc4fc8ce881bb 0x2bb43418b828667))) (q (q (w 0x452c1ba4b83963e 0xeb41e342a98552 0xf1e2bf8d3486eb 0x3e1e74d80a11e49) (w 0x325a58ace171629 0x1a643fd870903d6 0x28409b81e48e13 0x1e40b4819a8ff7)) (q (w 0x1a2e087868a992f 0x17a466a8a1909e5 0x13ce388850f0f32 0x1282287c40318fd) (w 0x3040314a19845e 0x33561d58e3680c7 0x1e9258ccb190c39 0x38e23d2c53f080a)))) (q (q (q (w 0x18742c48b6b15ea 0x41943728bba9c2f 0x2bd431e8405244e 0x2f2c6f684228dcb) (w 0x2baa2bac5750e8e 0x1faa575c5cf0ebe 0x33c2484ded886a 0x84495d40cd819a)) (q (w 0x187432585890212 0x20c641888de819f 0x188a5e4c6671791 0x346a71cc095001a) (w 0xbea71cce390cc6 0x23c438343c5878a 0x1c5638a82fa8e0f 0x188a478ce39150d))) (q (q (w 0x344784b099612 0x286e3318a1a91e3 0x1ac4539854d1a61 0x80c10581b50362) (w 0x32263cf8c888a9b 0x17045438bd51405 0x205c3934a0382d2 0x29ac5394d3197b6)) (q (w 0x27f44fd8cbf1762 0x27ee1d4925106b2 0x27ec9348137134d 0x21403d8a72934f) (w 0x11cc81e407b85f6 0xe92042c1790536 0xe8c51a429b82da 0xecc6998b8c8747)))))) (q (q (q (q (q (w 0x1c413c49fb844a 0xa346984b8d8216 0x21f6464885d10fa 0x2f446bc8ddf0981) (w 0xc9415588d30c76 0xd44074858d0892 0x122c24887271c9a 0x9e40358b8d1a62)) (q (w 0x24845ef889917d2 0x216c0c38bc71182 0x3a610f83771142 0x2fe2155c72305f5) (w 0x8b442644c18bfe 0x1c9e2f78aaa8b1b 0xbea1c1c4270705 0x17b474443438686))) (q (q (w 0x29e431f89ca909b 0x2f4648f8e6491a7 0x3b225fcc1211ee1 0x5a45394d3382d6) (w 0xa0c69c4ddf82be 0x3d267a4861c9c73 0x252474d8f4f1c41 0x2e560b08b949e9f)) (q (w 0x11727b8c22f0321 0xef41178419120e 0x1fc17d43bd8aae 0x5c6334817080ff) (w 0x17bc388815f1e75 0x104432287da8833 0x19b432d8014920f 0x1c9639282fa9e77)))) (q (q (q (w 0x173a7c5c3b122a9 0x139c2ca8ffb1aa6 0x38bc64b8a729aa7 0x325e0b28f55025a) (w 0x124422483251111 0x3d564ee91470916 0x82c10380b52545 0x22dc45e87e69f1b)) (q (w 0x9e0138d129f27 0x48341ce8295197d 0x3d5a689c3a906b2 0x245471080a10066) (w 0x3bdc0b68c5719a2 0xeb425787c9073a 0x3e5623b87a106b2 0x7e63578c9d03f1))) (q (q (w 0x25fc27b8f95136d 0x83410c82211646 0x17c476b46af8aae 0x3ebc93c8dd89daf) (w 0x1e841ac89b7075a 0xeb45064f9588ee 0x29ac6eb9136941b 0x3e544d74f9d86b2)) (q (w 0x481a357cb230d5e 0x11dc1058ef10172 0xe1466391b30d42 0x1e843f6820d06b2) (w 0x46ba778c6af0422 0x2da2778cef106b2 0x3bc61ac8ef10752 0x3bc423b87c91555))))) (q (q (q (q (w 0x35a778c6af043e 0xa8474580b912ba 0x5cc1ac83991ede 0x35e23080a1026e) (w 0x35c1ce83ad1555 0x35e23b87a106b2 0x35c1d48d1315b1 0x27444c6846108ee)) (q (w 0x9bc22c40d78f42 0x48341ce82951c42 0x1e841ac83a91a26 0xeb479c445988ee) (w 0x3d3c6ec8e9b012e 0x35542c28faf0a26 0x1e841ac89271f46 0x4222cc45908ee))) (q (q (w 0x1a847d184e119ee 0x11dc0b9816d08b2 0x84477880d70f42 0x1abc0bd821b043e) (w 0x3b3c4e54459841a 0x35c22c8cc713b2 0x86c10f82111de2 0x46e406bc20d0d5e)) (q (w 0x1c4410f8aaa88b3 0x1c444db80d708b2 0x6a06bcb2301ae 0x26ba00dc9170432) (w 0x265a075c4f701d6 0xe843cd89d9042a 0x58c1ac807900a6 0x162465b44598756)))) (q (q (q (w 0x188c5518acf09ef 0x4d44ec8ba515a2 0x11640cd8d2501ee 0x83450982bb121a) (w 0x58c2ab83ab01ae 0x4c40908a728577 0x58c1d5819b1a4a 0x144478f895e88b3)) (q (w 0x4c409085090a1a 0x334421f45138aae 0x188c40e81b917f2 0x17ac2fa847d14e6) (w 0x8544cb80830c02 0x411c667860113b2 0x58c15d84590a26 0xaee1d5820d06b2))) (q (q (w 0xd640288cd1247d 0x48fc3158ad6887f 0x10fc53982730066 0x49c45b38ccf2346) (w 0x4b42ab83ab02c6 0x8544e842bb8576 0x3b2478580db131a 0x66c04180330c56)) (q (w 0x155c1d5820d0262 0x245a22cc1630576 0x66c667843f2346 0x144e2ab83ab025a) (w 0x2aac315c79b1c6d 0x1abe15d81630756 0x22cc54f84f71dd9 0x6c79f8727151e))))))) (q (q (q (q (q (q (w 0x1abc07b81350242 0x144c4e88215131a 0xeac06b820d155e 0x13de22c81630576) (w 0x3cfc4ec86031cf9 0x4b409080db0036 0x116415d817b0756 0x8644ec401b8432)) (q (w 0x58c27b801b0c56 0x2e42a640db8756 0x389c4cb843f08e6 0xaec2ab83590bca) (w 0x8340cf819b0442 0x58c27b801b0c56 0x10fe06d80d70756 0x10fc4cb8c9720f1))) (q (q (w 0x88400d862b01b6 0xaec1d5820d09ee 0x7d40ee401b82c6 0x298206dc0a11b6a) (w 0x87c4c6405380a6 0x8844d741dd92fe 0x2f146f941f58436 0x32fc052891719b2)) (q (w 0x48fc2368137024a 0x1f2431583a11bba 0xd644f88aab0f36 0x37cc7308cd88577) (w 0x32fc65880a50dee 0x377491f81371dee 0x1e6c3e4862b0742 0xaec10f8557136e)))) (q (q (q (w 0x7740e0820d06b2 0xe7215dc01b03ea 0x48fc65f80331eae 0x33441be837f0142) (w 0x3bdc48a879b087f 0x7041ac8557136e 0x1e6c09b843e88b3 0x87c4f88aab08c2)) (q (w 0xaec0b9816d08b2 0x8341ac81f503ba 0x28433f41dd8036 0x1c8434841f58172) (w 0xa5418481f524d2 0x3620fac0b902e6 0x4dc13b80a112ba 0x7c4934857b134e))) (q (q (w 0xe7462287830f36 0xd6423980b903ea 0x36e09b80da83eb 0x1e4c03a83ef226d) (w 0x12dc388879b0e46 0x144425a85090a1a 0x389c65f80db24d2 0x5b40b9817706b2)) (q (w 0x44dc04b825080eb 0x1e6c66c81d90e46 0x484c2c287210e22 0x1d4007825513fa) (w 0x7741ac817303ea 0x1d610680d70036 0x6c04bc82b136d 0x265c390898a81af))))) (q (q (q (q (w 0x1d406dc0d70436 0xa84403805280eb 0x33642c287230e32 0x1cd41d08ddd197e) (w 0x8341ac87110f36 0x76606d807503ba 0x14444b80a714c1 0x2d44b3923f0302)) (q (w 0x257a0fac58513fa 0xa840f88e19014e 0x21ec4d387830f0a 0x161456b8de10736) (w 0x2ec4539425183ea 0x11cc91f8cbf04e6 0x7644fe81f504a2 0x8340ee807501b6))) (q (q (w 0x276410889b680eb 0x18ac6ad8df681b7 0x5cc07580db0f36 0x35f20ecc01b00ea) (w 0x155c0bb8b810e46 0x1c8c15041dd8e22 0x9461ac83a11bba 0x3e7212ac7110f36)) (q (w 0xd6438086f1197a 0x82213bc79b0e22 0x7dc0ff80a30062 0x375c91f8ef90402) (w 0x1c8c13b83891f3a 0x9540b6891514d6 0x266c10a897f03ba 0x83423e83590aae)))) (q (q (q (w 0x1e6c38881d901d6 0x77600d807501b6 0xba405180311bc9 0x3e746eb923f1df2) (w 0x26f423e835914d6 0xe846ee82a08063 0x1c4401840a386b2 0x1bc44e740318f36)) (q (w 0x28c018927483ef 0x7dc391879b0e22 0xc40bb82508063 0x1e6c0ee8211198e) (w 0x3ac0ec80db0e22 0xc600d820d00ea 0x36a03acd431139 0x6e01883ad0036))) (q (q (w 0x37b2051c34105ed 0x1fea075c66b0e92 0x7667c681810862 0x32fc3fd805314e5) (w 0x76444b80a71c32 0xd641d2887b016e 0x2dc0f140538b0a 0xd044b38f2503f6)) (q (w 0x11cc91f8cbf014a 0x386416841d98b0a 0x225c4b38a1d014e 0x49a47c680b500a6) (w 0x7642c287fb14e6 0x19fc053889680a7 0x161465f8f690172 0x49a474c8d6083bb)))))) (q (q (q (q (q (w 0x2dc44b887b0176 0x7820fbc5850cd2 0x14c0f0c1b1024a 0x265c0ec81dd03ee) (w 0x6c01883ad041a 0xeb44fe80d70436 0x35c10f8aab0062 0x383a00dc031075a)) (q (w 0x1e9c7b340319d5e 0x16dc338813e80a7 0x3ddc17540d78b76 0x155c28685090a22) (w 0x77600c876e83b3 0x18720fbc6ab09d9 0x1e8471441fb9a9a 0x806240861c83ff))) (q (q (w 0x374a104c2391eb5 0x89c18542518466 0x9de0b691a284ab 0x187214ac7cf0c39) (w 0x1e24167425b84b6 0xb3e2b383ca8577 0x3812174c5f10e9d 0x18042a542eb8f3e)) (q (w 0x8fe2be823e8617 0x37ba1c4c5f914dd 0x333430e43a188d2 0xf2e654861c874b) (w 0x35da14ec29d0c39 0x1e6c70543ef8756 0x11660078d60887f 0x1342234c72922f1)))) (q (q (q (w 0x101419e4481848e 0x3ce0798626867b 0x3c9a25ac291184d 0x12a453b44b78e52) (w 0x12a625486ea89a3 0xba00bc01713dd 0x1014412402f884e 0x7e609c81f889db)) (q (w 0xf9a0bec68302f9 0x1ea476f43e788da 0xb9e173861c89ef 0x2e3a284c7b31d4d) (w 0x11ec68e45118472 0x11e6113847888f7 0x9b2007c00f1f0d 0x95c2c9426d84c6))) (q (q (w 0x25bc2c492e484af 0x144e30e87b30cc2 0xbea19dc33b05f5 0xebc17d426f84de) (w 0xeee1dd82fa875f 0xbea1a2c34505f5 0x24417d408d811a 0x24e04982fa8123)) (q (w 0xbea044c08905f5 0xed417d427184e2 0xea61d482fa876b 0xbea14cc29905f5) (w 0xa941514297852e 0xa8615282a08547 0x9f213dc2a504f5 0xa941a4427d854a))))) (q (q (q (w 0xd2615283d285f7 0xf421e9c2a507a9 0xa941e643d1854a 0xa9615283ce879b) (w 0x31721e7c21f1171 0x10146ff41098212 0x294438d8a4887ab 0xf2623283c88a9b)) (q (w 0x2d622b3c3c51441 0x2c822bdc3590756 0x152a2c9cb190816 0x101468645e58f2a) (w 0xd0c1d784a48c07 0x86c72c8620875f 0x21544fc8d30894b 0x19041ab46219182))) (q (q (w 0x206c4478275065a 0x42c07d880f113a 0x87c20280310a6a 0x3b82018d19305fa) (w 0x3d247c08e8d0a2e 0x43447e8909124a 0x3054898870d01fa 0x87c0a78f7b0b12)) (w 0x6af 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8412152194057900466201),(2,101715093749800),(4,1805979735667294212),(6,2040001),(7,77076658673141387415822388),(8,119860593524869),(10,119860593524871),(11,77077212075463598836686900),(12,119860593524883),(13,100609676443681),(16,38387195256940211869229097),(19,25388807397082652425232390),(22,16711860310),(23,66800826248541567880142900),(24,156340611225826199587454925324633355531647176175028343143189913606),(26,8486484173537817460935),(27,8117414157133615939717),(30,1139534415212847257),(31,123709488275657),(33,136349240819719),(35,16979255381),(36,31133566412661804285370376),(38,3136266277794537988117),(39,38388006895661207014055961),(40,855785096552194183),(41,7932924208294592167999),(45,8191250689517230932103),(47,9076694405056833142919),(48,435579043755362817560307727573784619073568),(49,7637843850511506276487),(58,983027757818548724374880436228),(59,8302025743848468717728),(61,1116972981668618280),(63,84121834545192),(66,968374537145409671),(68,84121834528808),(70,84122371432488),(72,110510650499112),(73,110511187370024),(74,123709488177345),(75,1245208),(77,1148557009844887604),(79,9150557956290641444996),(81,8707709974639616860300),(85,71334740861516989435453573),(87,1139548159376588957),(89,10330469431197724491796),(91,1117016417478754461),(94,14508622630536774728990728),(95,626473221542612510257459929129),(99,68916741670855888258367620),(102,11806281034482084618249),(103,3210116310531607601177),(104,14508622639543973983731720),(106,38387195238940657437827097),(107,5131984484203892311316472209113141),(109,1116978479695929377),(110,8539907198078586317027548869140505),(114,16711688345),(116,11601851326022017821312032847459316725868117827604),(117,1139534412393979956),(118,76472860120872193237770402),(119,250093206785087918140614320157),(121,74357276821028091041325203),(128,7969682573058819367045),(132,7140250064340820585500926894383129),(137,123709756670109),(140,15717068780756244143063044),(141,20771337599837721755763337266649415684),(142,207993875794555024665588318212),(144,84122639949876),(146,86321663205428),(148,117107988783156),(150,86321931657268),(152,84122639835188),(154,117108257234996),(155,86321663090740),(157,117108525670452),(158,117107988668468),(159,5756068780064155664437),(160,1139531664957227170),(161,7822122130718134927413),(171,51509329287318229683920247373133037572),(172,15237582613718174720022),(179,65289927228437014676447367),(184,8302003219802078027929),(186,8523395679932774629508),(190,1062190941012775680964485652501),(191,9150598491436335333533),(192,67102135271651103778979985),(193,84626320150167019860426769),(194,227806659927586938473215590408),(199,13023815693936053395461),(200,7969898764533436194951),(211,31133566345106709893292054),(214,68627115144758503900436649918075142163),(219,5172559208745083154613084496306308),(222,1139534415481471191),(223,549711270762787296477539614862),(225,3984960646211910934569),(226,2576140869556192473976843096408108),(227,9150598480989296730164),(228,1139531663682060445),(230,8412688192242478899252),(234,1720444882952609847),(235,29319919473846178935898120),(236,9798992004),(238,119860929085644),(240,8117414157133615882292),(248,1126023616599310493),(250,5030594710340632617528804766785671),(251,118761685901447),(252,77077249207642526774820997),(253,1531271707766267929),(254,136354073288905),(255,17114554551),(256,4685909891720541683777),(260,7969700589106730508421),(263,140202431127709),(287,923344037020311688),(289,1117016415599337500),(290,7674714813513627435144),(293,1261025489527685125),(294,2988723844902211919876),(295,139101979516980),(296,110513871790215),(297,4612167959117216260137),(298,923348435066822791),(299,631407757716949871962086228020),(300,569514685130579030131716055190),(301,4685909891720541372436),(304,32644797613767974040477737),(310,51509734987502575441508606129801043986),(311,95118829191208),(312,90718635196456),(313,828757449729155124),(314,980563370873363775201135149088),(315,945856537599049875),(316,18135842811238431282331656),(317,1026915284114505769),(318,1026911433608568873),(319,7416370328337436999816),(322,479174070493839378320782106385083955093524),(324,93393320049403090404974596),(326,10920936384940078211079),(327,2031845),(329,6789122479188066598928),(330,12544222867120810532889),(331,100616522227752),(332,127005875298344),(333,9076653868811560468627),(334,3579091736499086163988),(335,1040435979809603719),(336,1035923583015108649),(337,1035927981061619753),(338,9150449853405432553513),(339,130868618329269356340879401),(340,419245490406791950403391823703690264518660),(341,2039848),(342,490947339595644932),(348,139102516387892),(349,1139516820946296884),(350,38388006918185803495940137),(352,2150158271677774314969489882955825),(353,7859218300090709098629),(354,38085074311363111413989420),(357,968380035106267314),(359,8781663607213298098318),(360,102266259734690),(362,1603336999258169389),(363,7261984144513478249273217291558953),(366,1013427027905683604),(368,8301994212603360124980),(369,32945590051500394952376348),(371,314468810091766587698415312928),(372,1013427027905683616),(373,9408875425917187055816),(376,900805693085753365),(377,102266460979345),(381,7084346957107567919145),(385,14905469169393964777511),(387,124825649438156246720233486),(389,1121531562246217780),(390,1010196854899879905402200621122),(391,37782916774043986040168465),(394,999920074092650643),(395,9408825870374407446678),(396,31133308234798268361678855),(403,999917878962077875),(407,32038895664264827462058000),(408,702645114753835061),(409,1012719580152844824450391343129),(412,123709555400849),(413,97318390079528),(414,55617155432282650738958397),(417,12953460776),(418,11879456808),(420,9150449853405433364521),(426,767554863178799545422083964932),(427,170158797820741757708019516983358532165657),(428,12282388532),(429,12550823988),(430,12013690932),(433,118210050556051),(434,41543364900656515875497789603230171189),(435,1013430326977044532),(437,9076816019291618295955),(438,2555846072995808093765112258986025),(439,1866130252360779871084523250941964),(442,9408979025199075967028),(444,103916265185332),(445,846777896962129972),(446,846777896961998900),(447,828760198978109492),(448,846774597487591476),(449,7121271964953813876788),(451,21104029996755581542489947193884352537),(452,959382182840967301),(453,28320028710927873761723731219455199240286527176710),(454,1022632168001088806074351689766),(455,762639980793634386975482355762),(458,15975335260535250034708),(461,855785096552431766),(464,1148555360443310255),(465,9298113876332685008950),(466,12986944728738264948768),(467,106115288719412),(468,101717106917416),(469,101717107744820),(470,136901614297140),(471,869299193969377320),(473,932349587209011350),(474,101717107744808),(475,136349710737540),(477,106115287646248),(478,12953264180),(479,9408852905717812002978),(480,101715093651496),(481,136901614051380),(482,106115288473640),(483,8302034749398053027997),(484,631423777459821811893649293465),(485,1878068120661958733),(486,7084382990301290471465),(487,8052730660229118212312928069328921),(488,9150418326556760252457),(489,9150449853403419287593),(490,382498151756759435198178190410558245904404),(493,68725181423645),(494,63473212966837899587181743815665393708),(495,6936898554770341732061924385153049),(497,126039851738173835412054036),(498,38386973864499874327928857),(499,609128765908023778923515134096),(500,2576175537922622588514282166984740),(502,68009715035036669172654216),(503,74356280534688833165500468),(504,30527775260712291088408584),(511,1711436584052023325),(518,9335115469570643828884),(522,8301998716202987495557),(523,3468379716618840866835),(524,1121514518138265747),(525,869298643609600157),(526,76473782525626025237815458),(527,103916399468596),(528,2039915),(529,1139514621251829917),(530,1013430877136019657),(531,106115556941876),(532,9408839382824301903924),(533,171523084265777589059811838985334428180521),(534,9076757451601916141620),(536,103915459944500),(537,139100905906228),(538,139100905775156),(540,314465182133603519358027694100),(541,5111711971772292256281481385705525),(542,1135012671898484789),(543,75263602088707107264299143),(544,959372835784204340),(545,2398355975300804935697),(552,107),(554,32038895686787773938122796),(555,14462814842529937571886),(556,7674683292164526555269),(557,136903425556564),(558,106115691282594),(559,9408979023550479835298),(560,1008906931979452512),(563,869299744127860893),(564,4021840609816753848364),(567,1148539963052490914),(568,2039910),(572,631416521395984781813470076980),(573,5152252032179510928849073786224787),(576,68010194880066166482673797),(579,3209972179399069605907),(585,140200551743650),(586,11806208974137992618001),(589,26296424243129542303227924),(592,1139516820946174112),(594,8194885799888424430850827299790865),(595,31133566480215799031472148),(596,32039855012066195602448405),(597,1540300898059345987),(598,38386973832963681350492182),(599,1121500773101920308),(600,1416267479735343670697610428981491993435193373),(601,9187478468785342161058),(602,3800470679781909127175),(603,32946918338680239438708780),(607,1459212463857246212),(608,140202833682585),(610,584376917663376681140766351505),(611,140204712845519),(612,1031445275377049801),(614,1031444175731146949),(615,1013427027905290373),(616,32039855012066195602448388),(617,1026932878649892996),(618,1026937276964839565),(622,16711745638),(623,1468229558850871302),(624,123709957972125),(626,1040453574143418569),(628,1040442027123286151),(630,15385147566805177770004),(631,8523368657784918974599),(632,7859020123015071555636),(633,1121520016971981000),(634,69521425946093487897444506),(635,631424987086748312311124402310),(640,1616818657256849416),(642,15053020595190753755202),(643,626460531142316861668681982088),(644,115464222261430136812830767),(645,1139531116745236680),(646,932334193106534532),(647,38385793097221177249865748),(648,4381522934052627903213456376086673),(649,4685909891720541544477),(652,1585320401457225760),(660,1026935627428962436),(661,1013431976446238880),(662,1139529467276435661),(666,51177428023221085793878941840464576518),(668,11363464594522804396052),(675,972895730905170073),(677,1121531561642238004),(678,12885721152),(679,314467903544872230031234244633),(680,9076770979996205965462),(681,1076486768202145926),(682,126457260597391),(683,163),(684,11363685274753373151252),(685,8117436684477937197204),(689,136903627563161),(691,77076142236367667170844712),(693,7637857366808617689224),(695,9408852905719489896601),(697,4021840612566875078672),(698,631425893818114600570394525853),(699,4612235510914549817373),(701,959370087005102132),(709,15385071001762416369684),(710,8191286718313780134033),(713,314474552489432276285918814263),(715,117112150016204),(719,9298276022415903858738),(720,59485103001838242485684987619474292740),(722,900805697582309397),(730,1736788),(742,527425932572828993108897931316),(743,8043748802220925706402),(744,38388006895683750760792096),(746,999917878962077846),(749,1148536666665328775),(754,1148554808673902644),(769,38388006873149807222235168),(773,2211045119104011747347490360803356),(776,986407079945412756),(778,15237452008780970213426),(779,12986944727088527310875),(780,123709488275639),(781,1139541561568633005),(782,8322211925),(783,124826092304153396034289690),(784,566250962201025528246124754894071349321746),(785,139104865665236),(788,11363649242107861958661),(795,3800421130838347161625),(804,2398355975300804952081),(807,68010268680581851062206621),(808,38386863053417298511839264),(809,2515281262251981731506388558430236),(826,1139529467276009619),(827,1135030266232430748),(837,93694924242954495960981525),(838,3925099952609621029030692009547774545323360284),(839,7969961829224622252167),(843,15384998935372755279892),(852,1148554259388358860),(858,2576175538225075449395465035399212),(865,2150170653798176453410861072367660),(866,41210429085107108116559043130914144309),(867,14647097636781151133702),(868,68010194893607202269691932),(869,11363577191111498047513),(877,9076766462650938220722),(878,15436906723),(881,67102135271651103980306574),(882,126035128835760413234176053),(883,38385793119740276307787798),(887,38388006873149807692054560),(888,1139547610023633080),(889,1607818055877165076),(890,7969952822025300254868),(892,631418941461494533986939224198),(897,7261637493191042687327402715832418),(898,11806479192864413949969),(899,886432171481282662989432143895),(900,9408960997608574853320),(901,16644890724),(902,4828281494279376103629624057510669823911395353),(903,9076766459352336187455),(906,1892392),(907,1139548158973976733),(910,65289853441461269392728214),(911,1010197459362780702218998349890),(914,1646632),(918,1391626030229389320),(919,7933005263191407755399),(920,9187491979583284314257),(921,1144045712428351662),(923,136903627571353),(927,1639370194458083372),(928,1639378441399271468),(934,31133566376633007601950749),(939,886396201694690895436865437737),(940,1648386740299874350),(942,127008023109777),(946,2251609936497299083896645445173292),(947,1013428127551529110),(949,31133566376633007601950745),(955,4612122919273859915805),(960,1927607717301207090),(971,9150409305613543809165),(974,631424381738385789956677410968),(978,63144820480370397701593152072028954656),(981,309514329740872973494287368224),(988,1040432681274671254),(990,3689691126247949647876),(995,1148555905367113890),(996,1121500773102043188),(1004,37783433354946639397535773),(1006,1013427027301343385),(1007,1139547610023682263),(1008,140201625485474),(1010,11363757346091440709661),(1012,1121531561642483865),(1015,66498779238544706290983045),(1016,1130507972356915350),(1021,66497856775238581174181940),(1023,10330613552982870114321),(1026,140203706269886),(1029,1751936540138848260),(1030,8191210140627708854419),(1032,9408956488511255027847),(1033,1148524020133707828),(1034,936832844864520327),(1035,1823994134176776196),(1036,3318039),(1037,1842008532686258180),(1039,15385147558008749203476),(1040,4612100396326377136148),(1041,1751958533056086060),(1043,3547445),(1044,38388006895682650913603616),(1045,16711352344),(1046,136903694672025),(1048,1783485376896278532),(1049,3318029),(1050,3350797),(1051,9408708756992618053774),(1052,3350799),(1053,31133566403654604560670725),(1054,3481873),(1055,12987070831177568362525),(1056,76473265944715673285705885),(1057,1769972931565568044),(1058,262462330902642123870004674578),(1059,11437553313092724973609),(1060,28412966742131483441569812),(1061,1013428677844246688),(1062,7933005281335430029448),(1063,65289853477475222736257169),(1064,139104060145843),(1067,3449113),(1069,3514649),(1070,3547417),(1071,3219739),(1073,3318043),(1075,3514653),(1076,3547421),(1077,3318049),(1078,231),(1079,15385147558008279416877),(1080,1032472521240347729596321701894),(1083,3449129),(1084,3481897),(1085,1013423728363749521),(1086,4828284216538635942648966024136528921958227986),(1087,9408978992213727133853),(1088,126035017979635242799349786),(1089,1783483730447679532),(1090,14352044320389790793794),(1091,1819512527466643500),(1092,1842030525603495980),(1093,1013430327178862752),(1094,38387453493361539474243616),(1097,14794766178158820032578),(1098,14942340130748496445506),(1099,136354543165644),(1101,29319919505397767626555414),(1102,1787965337157812228),(1105,9408979010358152020125),(1106,10330559516384881221654),(1108,3137847),(1110,38388006895683748143300637),(1111,3547447),(1112,8052809885368284702762095335383058),(1114,29319919527919614054105110),(1115,1139547059999383758),(1117,15089999660526313381934),(1118,76473819473161766634635465),(1124,3547457),(1125,25692699239116721896062996),(1126,1148557009845133495),(1127,3252551),(1128,29319661151887798854459417),(1129,954873082635100253),(1131,16711745636),(1132,12581242467601325924372),(1134,38387896201692564689485856),(1135,1207024624592855044),(1136,14610298737421724516418),(1137,1148536114761842854),(1138,12986944728737727643665),(1139,1139534415078727881),(1141,96717644530288697423372305),(1143,10330469437794794242065),(1144,16980385985),(1146,1387141674538803220),(1147,8117526762517664342163),(1148,7969822202790015082632),(1149,106115624304785),(1151,1860038328989663302),(1153,12544222866021097578525),(1154,614084758375580238029186572422),(1155,14020088505352818434077),(1157,968380035039117478),(1159,1139534414273028249),(1160,9187451426842921345160),(1161,1396163716931960851),(1164,314473645684265489936201023517),(1167,2941239),(1168,3514721),(1169,67103315912816914985099409),(1173,2398261396959851085841),(1174,3449189),(1175,3481957),(1176,96725429056282854917668884),(1178,33249260523574189116170278),(1180,3449191),(1181,3481959),(1182,38386973855493776128262164),(1185,37782916814576383022219300),(1188,936844940499099784),(1189,8052958442405198745915195285250071),(1192,123709488152729),(1193,4056932569291829220163469974085673),(1194,15385039458423552778281),(1195,1134992872366907445),(1196,51177427936563469212387987540404125700),(1197,51177427936563469212387987541813526534),(1199,136354073264332),(1200,56825601668094157741260933),(1201,38388006882169101574660118),(1203,7674624745370176069774),(1204,10330559509787341668357),(1206,7932955736241568268441),(1209,5152261935697389953410177455005721),(1210,968391031362986036),(1216,13209409044479287631951),(1217,16644644966),(1220,28413151353713248679698452),(1226,37783433323410446352719904),(1230,2150158270771006118245676664365097),(1231,1139534415280136349),(1232,3800421137435417001991),(1238,1013431972486324317),(1240,140203236532443),(1247,37781330218940160975044630),(1248,386275680263920817619081814069),(1251,88515182559248),(1252,1013431976714764495),(1262,11806488200064071442464),(1263,1139527816666431645),(1264,14942245541958624911366),(1265,17114456257),(1266,10330613552982870097937),(1267,1148541614803321039),(1268,119311306506264),(1269,1032508491654038715962998825001),(1270,1121520016703365172),(1273,26296350433634148407255060),(1274,11806208971389616332832),(1275,15348082927576656674823),(1276,10330568516987066195975),(1277,57430138351365318950174864),(1279,32156604310670426799206251203684471897698089664544),(1280,9335011883480142913689),(1281,1117014767808225415),(1282,1032507282617142320124358205481),(1283,837764099563708551),(1284,15348127941031868137489),(1285,9335174015816043831444),(1286,9408960997608440389684),(1287,5756068781163868618805),(1288,66498779297092601159819412),(1289,1013423726082072711),(1290,2031718),(1291,9187437920991371067446),(1292,1139516820946174105),(1293,76472970819351584565690556),(1294,1112493574183149725),(1295,28412966863738020437499911),(1297,1121520015696404532),(1298,1013430876934512785),(1299,2031656),(1300,1013416031379800116),(1301,114859759342613973703311405),(1302,140202699489480),(1304,19647258416744840498020384),(1307,12544348973407935283220),(1308,75566055071188231870718099),(1313,9408979001009820156061),(1315,38387121307833780555612201),(1318,314474552489441271389002047513),(1323,2150175606465101724096830399414301),(1330,1139534415682822360),(1331,38388006895683748143276049),(1333,846777896961876020),(1337,136349240836228),(1338,1116978476005171285),(1346,9076770979996205965513),(1355,1148524020133584948),(1360,869298094457880628),(1370,1013431976714739913),(1379,7084369465202650300469),(1382,6916611196730894402570426700242964),(1386,12618036870511105556559),(1389,1720444885033271358),(1390,1540282755446382614),(1391,314466089898014508338383159316),(1392,3416421),(1393,28412966809682178847457288),(1394,210469453936931386624741416977),(1395,11363577188362450542617),(1396,4612122914324513988633),(1397,631415314462674765064131125410),(1398,3383639),(1399,3383607),(1400,1337624621243465764),(1401,9335011878529454547097),(1402,3416445),(1403,37782916796576829731733536),(1404,37783433354953239219109920),(1405,37783433323428041827393568),(1406,1720444882952634419),(1407,1013430876934217873),(1408,140203706269907),(1409,32039670540121858879045636),(1410,1265563178176782358),(1411,11437373169107428777991),(1412,9335169517714041733273),(1413,38388006882169101775986713),(1414,9150274186628532019249),(1415,1540282755446104086),(1416,1130524467246309524),(1417,9335115471769868869780),(1418,6288024878813484704637954325651478),(1419,139103322153113),(1420,38386973832974677137874972),(1421,9408852906269715611798),(1422,1148536666665402521),(1423,3383679),(1425,140200014716980),(1426,7563894739682481840262),(1427,7969952822025367101492),(1428,37783433251346255580471321),(1429,1117003218775326857),(1430,139104798736604),(1431,1544803399852851260),(1432,7969862735735947444360),(1433,1531277205459083284),(1434,1612349146651205702),(1435,9335065929974407209105),(1436,14563876948),(1437,14563311640),(1438,959370085729984564),(1439,14563409944),(1440,140204712886460),(1441,7932928714642998607924),(1442,136901412290614),(1443,3468402264857574031380),(1444,136350247157824),(1445,1139547058119843894),(1446,2531613),(1447,614073270296196918405652258838),(1448,29319919527919614859411478),(1449,17047691390),(1450,136903694680190),(1451,9408695258289840373905),(1453,38387896273767753061204000),(1454,106115355779234),(1455,8302007694811517321352),(1456,3449141),(1457,1148555360443490497),(1458,139102986444973),(1460,1148519072331612310),(1461,3416405),(1462,29319919527918515348176916),(1463,108210667235642776568061984),(1464,29319919527919614859722784),(1465,29319919527907518755242016),(1466,2629941),(1467,1720444885033271343),(1468,1040449725718405270),(1469,101709120864280),(1470,3449173),(1471,1866192158128120523177374324523020),(1473,15237582622516415488022),(1474,8117540287063797637321),(1475,1148541614735728785),(1476,30528992813382848521510932),(1477,2629943),(1478,18135842833758628912242693),(1480,160950945671151468505186172948),(1481,9335025395928627650708),(1482,7416419867933875011719),(1483,51513264173823492832552645276297535510),(1484,1711436584522055740),(1485,37782658519626953905217568),(1486,19647332212729982784610326),(1487,1860020734655873062),(1488,1121520017038975136),(1489,1013430876934693071),(1490,1116976830227316788),(1491,139103590645948),(1492,262470492037476332793191841836),(1493,136903694934200),(1494,1121517267924459716),(1495,1012719580152844817852717539348),(1497,959370087072161844),(1498,7933005284632488460420),(1499,11363649245956488470569),(1500,1148524020201029785),(1501,15385147558008749203492),(1502,314467903397401868480129982505),(1503,30528513261094473681895444),(1504,172881056634404904272801227475779668123673),(1505,38387453479834795660148768),(1507,3416373),(1508,139103322087612),(1509,139101979771037),(1510,2793781),(1511,93997782959210404992327709),(1512,11474338738489728098345),(1513,3568538477255042852988783921808678113652244500),(1514,14563876950),(1515,619044981234851520566003335322),(1516,30528992889958886600376340),(1517,10330415394599735599109),(1518,29319661129369800717606937),(1519,3514709),(1520,8194885793540530675556662273974297),(1521,9187491979583754051737),(1522,8301994186211859808392),(1523,126035128835757662777286697),(1524,3383655),(1525,1720444883154198590),(1526,950360688727212182),(1527,11806353092076122742801),(1528,7010483406423381401742),(1529,1139534415682797773),(1530,15384967400829514850324),(1531,108211847827263496127111200),(1533,1139548159778988084),(1534,13023964316573926596628),(1535,703187724824897537175839735820),(1536,1130504672546816052),(1537,232759023736076107084845989908),(1538,9334921797191997825177),(1539,38385793119740276106379296),(1540,124834577955048838641868832),(1541,20771337599841348607198328976205774877),(1542,11363757335096324431892),(1543,1715930838569099332),(1544,1391681012522254396),(1545,37783433282875301464145940),(1546,4611978784842451255318),(1547,7969952819276588228756),(1548,7969898747490334834833),(1549,1013431426489106632),(1550,1121498015665127448),(1551,9187433413538822406168),(1552,11437553318590417354790),(1553,38388006873149807222194205),(1554,1616826354777866278),(1556,1860056471401119795),(1557,65288783381671362859958405),(1558,1459217412196442116),(1559,8782545832198088765692615363829798),(1560,1445724208050700348),(1561,37783433282875301464260644),(1562,314466088827936701284025155613),(1563,841892317581220102634742194196),(1564,3579078225696647258134),(1565,3449175),(1566,1724930340168548422),(1567,7969952822022145908869),(1568,38387896201690914952200230),(1569,232759023736076107085114449942),(1571,1139514621251829812),(1572,11437445226701668032534),(1573,4686035998006323953693),(1574,37783433305411993916112928),(1575,37783433305410893599178784),(1576,1387141674270367780),(1577,32040223973969267557703684),(1578,4686035998006323896349),(1579,1121496923536261172),(1580,12618144956902162448454),(1581,139102919516317),(1583,13134545706772720951337),(1584,38387896215219308503482400),(1585,519972560299795235629690440237428496515116),(1586,215419702752330945951726510088),(1587,314474552489432276285918773270),(1588,3514711),(1589,38388006954214600514904086),(1590,16711745600),(1591,1121517267924459668),(1592,1711437685778513980),(1593,1148557007630123060),(1594,7121271975399509983389),(1595,29319919527907518889558048),(1596,1927609368179474524),(1597,4612235510912603635741),(1598,314474552821352054828417941533),(1599,38385793119740276307656724),(1600,114859316620756203868667949),(1601,37783433354935644885319712),(1602,38388006945207401125904416),(1603,314465182133603519358027825172),(1604,140202162356386),(1605,1108005919353659542),(1606,1108007568621101203),(1607,9150274191577006022788),(1608,3121493),(1609,37782068079683264107937804),(1610,84628386433217748785111057),(1612,1531274456545517588),(1613,1139516820342235293),(1614,995412629462950021),(1615,8191210155471317213334),(1616,616568798703433396775889829940),(1617,302206635342652659244911572934223169110024),(1618,4612100396326712680473),(1619,945824577910268267328631742508),(1621,846777897297674292),(1622,1950092727203282982),(1623,1139547059999326365),(1625,136903627808952),(1626,38387896273771049448300582),(1627,38388006841633956350369812),(1628,37783433354950489835978772),(1629,14021128846212858519629),(1631,851275997957562420),(1632,1711436584052219964),(1633,15385147558010427047996),(1634,8523409190731657134287),(1636,1139534415682773193),(1637,31133566403653505653219348),(1638,12987070831177568526368),(1639,7785350241959946649652),(1640,828760199582089268),(1641,11400659830442998251558),(1642,9076622327119615262772),(1643,25388807397082652290990086),(1644,1121499673590530100),(1645,15200572009439448866836),(1646,869298094457880736),(1647,18740379517029239962648584),(1648,1148527866410352692),(1649,1265558230038773780),(1650,14647106643980540108804),(1651,12987070831176427241489),(1652,15089733919008555704326),(1653,999917329071923353),(1654,12987070831177568067609),(1655,1013428677710028960),(1656,1148555359906676919),(1657,309510702520422038815782387732),(1658,27808430166941764950343700),(1659,140204243116222),(1660,10330424401798990340103),(1661,2629913),(1662,9335025395928023670917),(1663,19647332235236435579535368),(1664,7969930299075065339973),(1665,12618144956902162473030),(1666,8117540287063797244057),(1667,11363757328497979400217),(1668,15237402456538739040278),(1669,19647258394216945212899336),(1670,38388006873149807557795872),(1671,93696436884977388666396697),(1672,314467903544831696534270951432),(1674,62870636653085369849487502),(1675,65289410570969868984828037),(1676,1878069769794920477),(1677,1013430876733251777),(1679,117110270566547),(1680,15790975927630359339028),(1681,7969822190145161576581),(1683,16711843924),(1684,8080633274370245238932),(1685,1531305793096949842),(1686,239478005721006349672821270983615739864671376789094404),(1687,122408425186410819356295234),(1688,3568500369119495685656052648375407914512433158),(1689,9076766458802043297844),(1690,68010268667072701447536797),(1691,7084252354570109820981),(1692,19647332212727234408218646),(1693,8302025743298780012704),(1694,12618036868861837647879),(1695,1117016417478811854),(1696,11806479192864883712025),(1697,1540282755445891091),(1698,29318849481636657039179805),(1699,119688342092277903713206338),(1700,950360687451996212),(1701,8191322748762079862938),(1703,136904298913976),(1704,9076811514592278274198),(1705,626464763231352861892042875042),(1707,19646815640837277326950417),(1708,14227914836),(1709,1121531562246709432),(1710,1607853794636169276),(1711,8449613206687674122437),(1713,27808503967427209403219985),(1714,1117010917370028164),(1715,4685896367176019271718),(1716,900799093062967305),(1717,140204511600823),(1718,7969961819877632319636),(1719,990910679572701236),(1720,869298094524874897),(1721,1013431976446255264),(1722,16711598134),(1724,314470321470415540720478142508),(1725,4612172453921891459101),(1727,990910679572783251),(1728,7969952819276588228761),(1729,13023838211936405069853),(1730,16913473660),(1731,93092785694959711948185629),(1732,38387195256937462955900969),(1733,9408771827179080302737),(1734,30528513107957241534947333),(1735,869298094524874912),(1736,1013428677844271264),(1737,4501446954581060010003),(1738,1013428677844263072),(1739,1013428677374484637),(1740,8302021240249377882269),(1741,65289410679057909577621637),(1742,923334141616988300),(1743,8191327264457543311495),(1744,1013431975439507609),(1745,28412966877232324765974536),(1746,118211393167513),(1747,1040432681274720431),(1748,1720444885033402462),(1749,999917878962077843),(1750,14056914436754229215254),(1751,940944446718709452740103675948),(1752,9408708773487305965734),(1753,314474552710815711071929016361),(1755,7563957791725995524232),(1756,139105000005820),(1757,144296839109091881226960008858410225410052),(1758,7969952822025031721012),(1759,314467902954580923272155963421),(1760,9408708773485896532020),(1761,140204511650014),(1762,7221270710536817952140875106910213),(1763,66498484090639526938181777),(1764,1753174),(1765,9408852906269715513494),(1766,74356059178275094828277920),(1767,1130533264211607716),(1768,959367336950964276),(1770,4685968447310448222246),(1771,1135012671898640540),(1773,1148536115432800413),(1775,1117010915356762244),(1777,8302034753246343667857),(1778,8301827554674377588872),(1779,66497856797758229383905413),(1780,1148557009710989502),(1781,8781650092015966797969),(1784,140204712829133),(1786,1393940871747516479141375800033539079272562696),(1788,1121518367436087446),(1789,106115221438621),(1790,4612100396326712680468),(1792,38388006895679900456771609),(1793,1013427028241260745),(1795,1720444885033402430),(1796,9297978754048064987190),(1798,1135017067729657917),(1799,4612122919274396745760),(1800,4575283464424686755886),(1801,999917328870719671),(1802,14647012062339038109700),(1803,1032478868691268590847188967502),(1804,936844940499099788),(1805,8191327264458147291289),(1806,309515538777373061912037949457),(1807,13208364209366676987945),(1808,9408623198495906701364),(1809,11363649248705133256724),(1810,8191322758109136871577),(1811,64382089098034530724585524),(1813,136903896260761),(1814,8302034753247350751377),(1815,118208037281844),(1816,25994340335139282386731012),(1817,96725429056282854917644313),(1818,16644644964),(1819,9076626847211917049908),(1820,160950945486661509220533534742),(1821,108211847827261846859669536),(1822,906280312266797301755026128942),(1823,1117010918040322100),(1824,968384431072116881),(1825,1148541614534762641),(1826,98530332310453589293457414),(1827,8080633258976881049740),(1828,9335025395928627650612),(1829,12987079838376621506589),(1830,12987079838376621940768),(1831,140204712845502),(1832,567043036956522767729437548684),(1833,67103352950426848959185046),(1834,140204712501300),(1835,7674638256168252850309),(1836,11806479192864682352657),(1837,9408979023552426246306),(1838,96718751479049957876768785),(1839,140204712845505),(1841,1148538315999994054),(1842,13208332681418425950249),(1843,12544240884268098854917),(1844,68916741670850387210559620),(1845,8117540287063797243956),(1846,4624934147632914851794180778467380),(1847,9408812373322977894601),(1848,13023838211936069525533),(1849,1013428677307343008),(1850,136354408882380),(1851,9335169512216416821431),(1852,3468379716619109343251),(1853,8117526774611486359576),(1854,900801842580258840),(1855,62871559003799854209179781),(1856,1148524020469465248),(1857,255044968012293734397450125334),(1858,8117535783463565893684),(1859,999917878962102407),(1860,7969961819877632319624),(1862,12987070831176964505632),(1863,136903627317300),(1864,959351393092788276),(1865,208915598762076),(1866,990910129817329812),(1867,9187437916044307701812),(1868,8191210155471317213326),(1869,9408636703796895031348),(1870,1711436584052072507),(1871,9408965508355497582782),(1872,139105000005852),(1873,68010268698597898839072796),(1874,136353871487108),(1876,623989487689483388551901184148),(1877,7748194937404919084473470171840528),(1878,8781663611061588770958),(1880,139102986281012),(1881,65289927187891973176582196),(1882,8117504253867792375965),(1883,240188780772717484930513690649),(1884,32039854998555396720312336),(1885,869296436532379672),(1886,1148541614534811808),(1887,3099395315889445421062),(1888,13171389646529085603860),(1889,9076798001594171465878),(1890,140204712902839),(1891,1148554809278374045),(1893,65289927228437014676447380),(1894,864795044049289269),(1896,114859759342597481028755488),(1897,1878069770868924493),(1898,140200686092433),(1899,1013427027636887685),(1900,10330559509787811454981),(1901,6896281739058667973788143892611076),(1902,1013431976714281105),(1904,262474421489161483201370275844),(1905,1396220891536703526),(1906,12987070831176628543513),(1907,33249260523575288963399721),(1908,10367642179909597126688),(1909,13208364209364596613161),(1910,2064508),(1911,968378385771675814),(1913,115461676867485035196833886),(1914,9408979010358152020020),(1917,140203236507841),(1918,963883583445459078),(1919,65289853400911828973822004),(1920,11806488233050628382752),(1921,108312969494662),(1922,14093884498192760496175),(1923,122406949352292283289100309),(1924,10920927381589449711621),(1926,38388006895679900658098201),(1927,1265537886321950728),(1928,136903694671924),(1929,14508622630536774728974344),(1930,115465402853036562720612384),(1931,1013430876934693072),(1932,38388006841624609830600733),(1933,1148557009711014095),(1934,140204712624301),(1936,314474552046588806481530060829),(1937,38388006895683748747452445),(1938,932341890627543180),(1940,314474552489409746191140593681),(1941,139102986404013),(1942,65289927187904617560219783),(1943,14905446628855839596585),(1944,14130777953351474946080),(1945,11843381705806361255968),(1946,4990042280206309504225034221305990),(1947,609136020532996765652469596294),(1948,74961075566961964667256977),(1949,1139532216055480455),(1950,767575114309623100191906381828),(1951,972878684850626695),(1952,1445681871416770568),(1953,1013430875927609497),(1954,66796730625444760787353622),(1955,1148536666665304217),(1956,1531277205459083332),(1957,309514329740872988338164072470),(1958,96718751479049958212427805),(1959,631412290155629643059306758196),(1960,1148536116775346377),(1961,1148539963119689881),(1962,1012731670886960647221872500768),(1964,9076770979996407218326),(1966,114860939934234693262360653),(1967,1148557007496159389),(1968,9408852904619978334365),(1969,869298643609600052),(1970,139101174472756),(1972,67103057689934427164221585),(1973,9076653868809882615860),(1974,77077212183564285625335970),(1976,7969898769482849132679),(1977,4462664967283387007182228157538357),(1978,1540353673946374166),(1980,15385147560757058314260),(1981,4612122917624860639254),(1982,11806713413031996661785),(1983,1013431976379097248),(1984,12617964804669589348377),(1985,9408956471466475569206),(1986,1387141674270367764),(1988,990910679573217413),(1989,7932969250889076621465),(1991,10330613566177009647636),(1992,12544222866020157857817),(1993,76473708648580486564225212),(1995,140202632265903),(1996,1013431976714756297),(1997,8117540287063193264261),(1999,38388006841624610300231709),(2000,140202162692249),(2001,140202833731774),(2004,1139540462862344349),(2008,17114456254),(2011,1878056574447427625),(2012,2039875),(2021,36875853429412795251048468),(2026,972894631594926228),(2030,11806353092076256960529),(2033,8302034753246813757597),(2036,9408852906269715611783),(2039,9076838537839242788999),(2040,9076770979996205637767),(2044,115457101809195093984813111),(2045,1139528917520589001),(2047,1139528917520195737),(2049,1130525566757953671),(2050,11806208975238779346969),(2051,8301958157414907936913),(2052,8302034753247350726816),(2055,1148541614467653792),(2056,9408852908468806017232),(2062,8302034751047790502041),(2063,8302034751047790600349),(2066,9187469458837173674137),(2068,7563957791726800871560),(2071,67),(2072,1117019166727536681),(2073,11806353092076257116189),(2074,4990042282019735149658621567631494),(2077,68010047175511386971357332),(2078,7932955736241568268438),(2080,136903493345433),(2083,8302007711856162185364),(2085,1148518522240155798),(2086,11806479192865823432736),(2087,65289853509024612403519621),(2089,15237433991081509568534),(2091,15053034108739421585474),(2093,1117003217700716560),(2094,21103705478202829551900480125868154935),(2096,38388006954232195318456352),(2097,15089819494550180372486),(2098,15385147560759206117436),(2103,1720444884026613847),(2105,62266801009150399167463567),(2108,41210611658986026705897795244264685713),(2119,140204712845375),(2123,1148554809278390456),(2124,14093884498193632993367),(2126,139102985756733),(2128,1130524467044843668),(2130,15237573608719084118071),(2132,1013430876934627488),(2134,9224227824150620070045),(2136,1945624866401779772),(2141,1148541614467260561),(2142,139101979811997),(2144,8301940153461960220805),(2146,123314344747336099095494722),(2147,900803498021822473),(2149,16711680064),(2152,1540278906014343187),(2155,28412966877236173258014740),(2159,693271812246240726328182636550),(2163,215421516141055859897210675204),(2169,2576128491667288936085707345477676),(2171,1121515609998917656),(2172,1116979029519540358),(2180,1148554259522642124),(2184,124833028351988749761298454),(2187,11363649242107862130708),(2188,139104060407987),(2191,7933050317332106633369),(2194,119687567288493311217205314),(2195,990909029500002437),(2199,11437445230550093045801),(2200,309514329408786528776199782420),(2202,89767428043307229095829545),(2206,65289853400915678338400403),(2211,15089914069593136472110),(2213,2150190453584401461496005454520324),(2214,4612122914324849532953),(2215,119688342114800850189107244),(2222,1035941177416278183),(2228,1441255788969967664),(2229,11363649245956354228265),(2230,1724914395572043824),(2233,1387177408666705956),(2234,14093884496543895789647),(2237,89464606292576719482421256),(2238,2150098845719447346883892655210500),(2241,13134536697925339521029),(2243,14020088513050138288205),(2247,15089828501747556081668),(2250,14905541226988472623148),(2252,1612356293946564646),(2254,1612345298024652847),(2256,17614238560735380151424580822902341649),(2260,10330568516986596392967),(2266,115465033918169381509677135),(2269,14020088513049668362285),(2276,119687567144357779625852969),(2277,14093884496544365289527),(2278,9408708772937214402710),(2280,93091014645392451370721300),(2282,1837536825003573292),(2285,14610298719827592028177),(2286,11363487112520941248532),(2296,9408695262138332397718),(2298,65289115526649130328965268),(2300,119688268305299409180672066),(2301,1139532215182163996),(2306,140204712976577),(2314,855785096552431751),(2315,14905446628856175190060),(2318,123709958094993),(2319,17114579119),(2321,1603340847884836900),(2323,14020088505352482988085),(2332,88520953921552),(2335,105015642783906),(2336,172884213794315999365151217887529065201710),(2342,172881056005580874663032708443925809012742),(2346,15385048483766427336781),(2351,8301904129064732737693),(2354,7121298999747663904928),(2356,136351724003460),(2359,1116978479696093205),(2369,140204377366732),(2375,9408979025201693687970),(2384,314470018906806646047871598609),(2387,101553347880813606199631905),(2390,2535563671855448907461402672087084),(2391,9408839379524223475862),(2392,1117016417277452492),(2396,314467903544966805623409025044),(2398,1878122546353291284),(2405,1139547060267884750),(2409,9335169494616445280343),(2414,6493961058811382956168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755836 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2841a282411bc9 0x18ae28c8ee08c4f 0x1ef2330c3451b6d 0x21840d785031db6) (w 0x2607380450012 0xafc35d855f0139 0x148c58180091a8e 0x22845ef8f911206)) (q (w 0x202c44e8ae7105e 0x21540c680451c62 0x39c0878e710d2e 0x73c5a68ae68013) (w 0x63402280091c62 0x39c087869710aa 0xdbc3bf8b7e8013 0x1160118025003e))) (q (q (w 0x21945be8b61186d 0x63402280090396 0x26087869710aa 0x116562800d14a9) (w 0x2ba15fc00d2195 0x127a057c7c1085e 0x2f542ea436f8776 0x394529449f82ca)) (q (w 0x489a281c7111366 0xa9404945238c7a 0x241233fc19f033a 0x19c42f08b930d1e) (w 0x440ec46918b2a 0x13cc008c019002a 0x17a42958d951efe 0x14ae2f48ba28033)))) (q (q (q (w 0xa82357c69b1519 0x4ec1c146eb816a 0x16f66a485bc8707 0x14647c805103b1) (w 0x76237bc07f03b1 0x348c0b38701823e 0x5ac1d8823b1d96 0x1c8e03f8e8882cf)) (q (w 0x16547ac855104b1 0x3cb438042598f4e 0x1c060b581a3033e 0x1daa393c12303b1) (w 0x3e6a394c54f089a 0x19740db4735993a 0x6de7a887351cc6 0x1d3e0b0815b03b1))) (q (q (w 0x9da3b7c3b118e9 0x5ac12c459d8b3a 0x166421f81d884b3 0x2e6473247898f22) (w 0x22644138be912e2 0x1df47718e9e8f53 0x2fa47758e650ea2 0x3d623bec28b15de)) (q (w 0x3cd47ac47bd976a 0x201e0a781a68f9f 0x203e1d88f2d1d11 0x44ba391c3c50e45) (w 0xa94098481d97a2 0x3c82412c19d0346 0x4d4650482f8816 0x1e2437a454b8a96))))) (q (q (q (q (w 0xaaa37ac1351ba2 0x2123c4cbab079a 0x14c419881c92232 0x35c06384d30a5e) (w 0x1c642ca80130016 0x19d409c81d8810b 0x16543e740d79416 0x3cdc02a8f588273)) (q (w 0x1563cc87110b2a 0x6c40d98a0703b1 0x29f20e4c2070416 0x14c6555852f8e42) (w 0x23d222bc84308ad 0x150c2e3467587fa 0x1db440045438b92 0x1f3e29284688b8f))) (q (q (w 0x219622787551c0d 0x1e00380fb12b1 0x1682396c72d06ed 0x1f347e583512296) (w 0x488c2d4873d0c6a 0x22845f4892f17be 0x12ec25e8899113e 0x1b641328bd906ee)) (q (w 0x7622d0c61d0b12 0x467436147cd8e6a 0x35e43fa8b351b52 0x1ba2361c7b30db2) (w 0x1cf46ae873d04d2 0x1a0c69e47f5881e 0xd0c1e28c049167 0x1aee2af86ba9173)))) (q (q (q (w 0xe84400875b0541 0x3e2c0b591cd0f1a 0x21321d0c79f08ca 0x195c008475b8126) (w 0xbec3b946578cce 0x11ba17dc7330c36 0x3fa481a446f9e56 0x1b4a30dc79f0d32)) (q (w 0x42333c6550d26 0x1d2c3b9484d8ada 0x17d480e474b8af2 0x15b432a801091eb) (w 0x92447a8cef0da2 0x3654008456d8bea 0x1baa32ac84b1116 0x177c32a46eb8172))) (q (q (w 0x222c34f80108cab 0x36640b8801091eb 0x420b8c2491b2a 0x15fc33386d50d3a) (w 0x1b52174c5f105d2 0x762333ccef11ea 0x32aa03fc07f0112 0x48471b408984de)) (q (w 0x5e45a1415d82ba 0x22234ec3a9052e 0x174a044c3a90866 0x20143c590030aa6) (w 0x42219c79f1006 0x184c30a4553a052 0xbde21e82f68c27 0x4221ecbf30021)))))) (q (q (q (q (q (w 0x33dc00846158cd2 0x2ec00846d59f46 0x2202486c9671207 0x210c0d587b706a6) (w 0x6ae196888f10be 0x4242fc23b1855 0x1efc2638c5b0aea 0x197c23745758f3e)) (q (w 0x290c43f80110d46 0x15fc69d446f898e 0x19d423484ec8cbf 0xc5c6c580108d47) (w 0x2bac0084881845a 0x179c2ab86690cb2 0x28da447c6991f32 0x18f45b58af51982))) (q (q (w 0x245e2bc8010922b 0x382493c35b06f5 0xcee11380a50676 0x1df24acc0b90541) (w 0x175c2ea878b09ae 0xc4c150477d8f3e 0xc4e02f880923e2 0x8e46e348098f22)) (q (w 0x4dc6f3838092bb 0x1f146628010934f 0x1e2c18947c58f16 0x1a643cf8b1b1b96) (w 0x4060b281008627 0x1e7c71288090ba9 0x348c028480982d6 0x25664ac820280a3)))) (q (q (q (w 0x26be35381b508f1 0xe4c1c8835308ad 0x21bc156852286a7 0x28bc1de89a2855b) (w 0x115e0b58f6a8723 0x10f2290c52108d1 0x1a643cf8f1b14ca 0x419474e8520887b)) (q (w 0x101457a863d0a46 0x2ae423789d28a43 0x27840a38f8e88df 0x30ca437d02f102e) (w 0x196430a49bd880a 0x38404181d88c2b 0x15f417980b50362 0x82c0c08207015a))) (q (q (w 0x89c0b18881255e 0x3c0418552815b 0x154e34088e4801f 0x1a3a153c405054d) (w 0xe8623283a1223e 0x177232cc65b0021 0x76202ed15d00ba 0x8e481448818266)) (q (w 0x2ab47ff89d091cb 0x34da4e7c4050806 0x240c06f49ef880a 0xd14481c2272052) (w 0x155c1e28a1893e3 0x27f62b88010878b 0x27ea503c4b91d69 0x14c57e49fb8366))))) (q (q (q (q (w 0x367400840538696 0x248c10186ab03a6 0x108c21b84730172 0x155c62d822702ee) (w 0x259c35586e283a7 0x89c0bb85710176 0x3d5486244378aae 0x2c9235bc6850d6e)) (q (w 0x29c2be895d102a 0x316c21b81d30022 0x19cc00846e38aae 0x19ce62d84370dc6) (w 0xeca182c30508a9 0x499400884558366 0x8a42178c5b217a 0xac62946e38aae))) (q (q (w 0x2f1c4638bd28057 0x1a2a491c85510b6 0x1a2e226848b1716 0xaa4aec2ab150d) (w 0x2f1c5fa83771c46 0x25f478a8e3a8057 0x2572505c925127e 0x1a2c63f495d8e4a)) (q (w 0x416c4f889968d17 0x37c435449f183fa 0x1aa62ab879f1cb6 0x3e2473a8d53013d) (w 0x2a1c50cc5e11ff6 0x762510c5570b2a 0x13be2ca812309de 0x28de2ab86ad251d)))) (q (q (q (w 0x3ce00886dd01e5 0x4e42a88ffb0992 0x16545078331027e 0x241460b895e9487) (w 0x17844088e6f036e 0x3412482c5570b2a 0x347c0ec4a6193d2 0xb441af839e94cb)) (q (w 0x1ef2537c557247e 0x8451f87a71a3e 0x24145bc8ad1157e 0x17847cd8ab71d4a) (w 0x2a644ec8a870e36 0x317a3dec557080a 0x29fc379c2650de6 0x1fd44bb83dc94ef))) (q (q (w 0x29fc3d986d9140a 0x133452f8a811516 0x19ec35686ab0d4a 0x10142598bad0bc6) (w 0x1fc2546c5570e22 0x200c37c878b00ba 0x1c4423b81771f62 0x2a3453c405d8f32)) (q (w 0x191432086310f7a 0x1be6316895d0c7a 0x1be2352c6a50021 0x18f432287bd0e42) (w 0x357a37cc62d12ba 0x56466d47bd8d56 0x3dc51f8145069a 0x3a543488b79156e))))))) (q (q (q (q (q (q (w 0x1aa45688a870e36 0x2b3c4ae862d0cf6 0x56655f89d90df2 0x2afc0ac84e5150d) (w 0x210413e80a282b3 0x12e45c440a38846 0x3dc51f85b70db2 0x3a5434885e1156e)) (q (w 0x27640ac8a870e36 0x2b3c2ca895d0c5a 0x3dcc5bc41598df2 0x5ec5438e950bc2) (w 0x1bca211c1c10b2a 0x2adc2db86918972 0x2afc543871b0bc2 0x56420181070846))) (q (q (w 0x5664ae862d0b2a 0x28a211c5570ae9 0x1d1c05380ab1c32 0x265c113875d12be) (w 0x7f436f82651256 0x43c385855718b6 0x6c40ec40a3950e 0x29c12a80ab03c6)) (q (w 0x316c113895f0e8e 0x113c8d040ab8b06 0x110c523840103ae 0x87c1958ae500e6) (w 0x2afa2bac265021e 0x2a6431f89d90146 0x257437c8acf02b2 0x10dc05540a38c5a)))) (q (q (q (w 0x3a451f899707e6 0x43c13287290aea 0x2b14538842315a2 0x18bc31d862d1c6a) (w 0x28c543863f13b2 0x1be456781591532 0x2c4183457592ba 0x2ea48ca806b0552)) (q (w 0x6344778d791e5e 0x20e436591dd17b6 0x230c8628bc710ae 0x1a1469788bf1182) (w 0x108c56885750d6e 0x29c4562895d150e 0x18bc10f86f9159e 0x18fc4ec810f0c76))) (q (q (w 0x28e05181591532 0x28fc1a6828b180d 0x1aa456887bd1c36 0x1bcc55b82190b2a) (w 0x3ffc4ec84030972 0x3dc2778abf159e 0x27a473d8f890b6e 0x18b42e08a990b2a)) (q (w 0x28c4db86f912ba 0x1cbc68b81d88163 0x19fc2ce81d882b3 0x8940b2872f1a2e) (w 0x170407b8a8717aa 0x276405189b708fa 0xe52183c0b10c7e 0x1c0c4b6893f0696))))) (q (q (q (q (w 0x2f0c49a84450502 0x2dd47aa43958db2 0x1d4c6bc90c51c46 0x7622bac63b0c5e) (w 0xe5433d83151406 0x8841958a470aea 0x129c51f8673132e 0x59468b871b156e)) (q (w 0x2f542118ad1044a 0x18b42e08307150e 0x2b3c5388ac512ba 0x276405189b70df2) (w 0x28e50a80b10c7e 0x282c5d440b188e2 0x24d41548287104e 0x35e41328d8d1e26))) (q (q (w 0x162c4bb87f8850f 0x3cbc708847f1a5e 0xfd46bc8287063e 0x99410f80e90802) (w 0x2a6c51b8a9c81d3 0x40f43fe8ad2850f 0xfcc1a58bcb0f26 0x2aea154c6f31996)) (q (w 0x1b7426982a908de 0x1c641e681791fe2 0x12e407b812f03b2 0x3e246bf87211966) (w 0x12cc5d685e318de 0x1e6438882870b2a 0x349a143c5570382 0xaa631680f718de)))) (q (q (q (w 0x3fc44948b1f00a5 0x29046658c5f02f2 0x1ca433d84b903b2 0x2eb42f18f891afe) (w 0x2a6c4dc85950966 0x1e22029c5570f32 0x332a0bcc0d7010a 0x34c45ed8351185a)) (q (w 0x87c1468f5511aa 0x21d442a88c104ca 0xaa402983e308a2 0x1be405180b1050e) (w 0xc1e316847d12ba 0x26aa06bc08501ad 0x1c842e090f702f2 0x297c18341798aae))) (q (q (w 0xa1c029872102f2 0x28c154862d08fa 0x14e058895d0df2 0x18b402990251a4d) (w 0x1ef45d640538146 0x5e654d8ab90966 0x35a143c5570c5a 0x35e2ab87210bc6)) (q (w 0xaa63c485e308b5 0xa1c15480d708b5 0x14c23e86f90146 0x35c812845a81af) (w 0x14e051862d00a6 0x178c6378f891485 0x35e3cc87110b2a 0x283c09c428788b6)))))) (q (q (q (q (q (w 0x31bc7c4871b0662 0x2a6c55c85950bc6 0xa1e3cc8711050e 0x2aec1a6828b1869) (w 0x20b438c8b4513a6 0xa1c0bc85ef146e 0x35c46941798aae 0x1a4206bc62d0e42)) (q (w 0x255c4dc8bad020e 0x5e406b8a9b13b6 0x2b1c37940d78c5a 0x31bc25c80f71712) (w 0x82143c6d9175a 0x2a744e68c1f0806 0x28dc5d5882d050e 0xaa62f7817b08fa))) (q (q (w 0x31bc25c80f70de5 0xaa454d8957175a 0x18b4029817901ae 0x2c405186f912ba) (w 0x35e39088d680a7 0xf3402ec6ad00b9 0x26a452f80e882f3 0xaa408789a88553)) (q (w 0x2a2c31d862f08a2 0xaa63168721146e 0x994665877f177d 0x35c1548d84860f) (w 0x29fc4a98a8a8553 0x1c8451b882d0e32 0x361415485ef0c5a 0x1be405180b100a6)))) (q (q (q (w 0x1ef4552405392ba 0x2c621284f28147 0x2c400885791b2d 0x2c448b42a98a56) (w 0xe562958be3062b 0x10964778cfb0929 0xaa222dc0530a5d 0xaa622d85e90c5a)) (q (w 0x154426484c301e5 0xcc4507813f0272 0x2eb42f18c6f1f12 0x3ce3cc87110b2a) (w 0x442bc86af0d99 0x17a42e0852b0162 0x1d2a079c0f3151e 0x1f0c168873305e6))) (q (q (w 0x2f243f18ecd05f6 0x14ac00887470af2 0x155c3ef8a370e22 0x11f43168d85027f) (w 0x1c844e543318a5e 0x272418a445b8c96 0xc562f486990d9a 0x3cc155845b0661)) (q (w 0x3ce15480530c5a 0x1c4455386f30145 0x3dc15584b9139e 0x2a3c2598bad18de) (w 0x15e478b40a38aae 0xcc629580b10022 0x1b22051c0a30bde 0x446c285790c96))))) (q (q (q (q (w 0x18b429580b1027e 0xaac29785ef08fa 0x18b415480f30146 0x186451f40a380a6) (w 0x15e43e28dc28163 0x3ce4f390110c36 0x267c154c5e7150d 0x8ac32f8a8688b7)) (q (w 0x28c0298aab0c5a 0x35443c181f088df 0x2c454c44c98b36 0x14c555864b18fa) (w 0x28c23789d9158a 0x14c1548aaa8163 0x2e8c00842a98146 0x2c20decbf3037a))) (q (q (w 0x2c6051846f01b6 0xfc05880f315a1 0x2b3c3258a990b2a 0x1a6c4ec82a9037a) (w 0x28c0298aab08de 0x5ac5a740b18c5a 0x1a6c0de40f3828a 0x2c431682a98bd6)) (q (w 0x15d602980a31556 0x28c029869b1555 0x1b3c2c289968c37 0x28fc63e820d042a) (w 0x2b14316861b19d6 0x14c55580b10bd6 0x15d4567864b1532 0x11be051846f13b2)))) (q (q (q (w 0x15e400889b105d5 0x2b4480889e70afe 0x2aac05885eb08de 0x14e31680530146) (w 0x18f452d40a3857e 0x1dac51a40b1949e 0xbae87b8d591522 0xc6a058c0b11495)) (q (w 0x1da400880c31936 0xcd47d490bd015e 0x155c5b2845d0282 0x70c84e8020815f) (w 0x50620785388187 0x72622e8e750391 0xc6e2ab85951431 0x11be051862d1441))) (q (q (w 0x2ba0e4c0a50391 0x2a6431f89d90c5a 0x28c52c8aab08de 0x119c103446f80a6) (w 0x8a40b781b111ee 0x3a1c0ec44678aae 0x15d63d18fee8a73 0x3e6a02dc05b1c25)) (q (w 0x16a30dca870bc2 0x2afc2a78a3f08c6 0x186c75281d90aea 0xa3c55b82290b2a) (w 0x18f454c864513b2 0x16e316805314b2 0x39d454385e11709 0x2a64513859500b6)))))))) (q (q (q (q (q (q (q (w 0x26dc2378acf0c7a 0x16e051862d1556 0x1e3c73a853306c9 0x119c0ef87870f1a) (w 0x347c0d8836301ea 0x8a402d812702de 0x27640298a590c5a 0x18f454c85950c8a)) (q (w 0x28c555846f159e 0x19146ed89d880b7 0x2b44555846f159e 0x28c0298a5900b6) (w 0x155c6ed405b8aae 0x1b5c32582428147 0xfc2f3857f1532 0x2a1c4788acf0c5a))) (q (q (w 0x3d602d805314b2 0x16c07a85e90661 0x1c8c393405b8c5a 0x16544f48e7b1f12) (w 0x29d40bd85c11532 0x154207ac62d1172 0x3e242db84cd1bbe 0x276431f8a9913d2)) (q (w 0x10bc596878b0f82 0x17045d387431d42 0x49e52c817b0c5a 0x203c36c8b89147d) (w 0x13bc0ec84b9157e 0x3e242db80f70246 0x2a642ca89e91cf6 0x16c0bd862d0b82)))) (q (q (q (w 0x27620b7c05314b2 0x2adc0b7863f015e 0x18b456780f5024e 0x2aac0298a5900b6) (w 0x27642ca8a60815f 0x2bc31e86451532 0x5ec31685c11556 0x195454c40af80b6)) (q (w 0xf456782490c96 0x2bc0298a5900b6 0x27642f58170807b 0x14c52c80af007a) (w 0x2be155803d80b6 0xa1c528850b0999 0x154427387370772 0x48c0ec81691eb2))) (q (q (w 0x16545d68c6f1f12 0x18fc3228a4b14b6 0x17bc3cc862d138a 0x14c527817b0a06) (w 0x2bc02d803d01ca 0x28bc0618a5081eb 0x28dc52e882d0e32 0x2bc07a90250162)) (q (w 0x140c07285ef0c5a 0x14c02d817b007a 0x8450b8a4a815f 0x29446c289ef0c96) (w 0x140c4e28719027e 0x18b418a8a5d02f6 0x2bc1ca82ab01ca 0x18b4029805b007a))))) (q (q (q (q (w 0x14e6088f84807b 0x16e337865d0021 0x2be1fe840f1105 0x3d440db866f0021) (w 0x2c62ab85e1120a 0x3d626388b70d51 0x249435e87a50d81 0x216c42e8af5118e)) (q (w 0x19ec456412790aa 0x5dc73b8ec3159e 0x215445241698f4e 0x84c08786970012) (w 0x2dac64c91168013 0x153c55f416f978e 0x39dc73a8a3f09ca 0x289c7fd871b156e))) (q (q (w 0x3d45688a87136e 0x31fc73b8a3e82e3 0x3d456881710806 0x26dc0838aab0426) (w 0x2d8a0b8c9d9150e 0x6ba0dbca590f3e 0x20cc43188df0006 0x6dc3828d411e5e)) (q (w 0x241c3eb87b10f6a 0x25c40e581cf07fe 0x2304568882710ce 0x3de40278d071a42) (w 0x9940b88acf0822 0x41c543871b156e 0x2b1401e89d90426 0xe5138aab136e)))) (q (q (q (w 0x35c447d846307a1 0xf4458a404f8aae 0x51c1c54171947e 0x28fc0b8834d0296) (w 0x51e4db8a71158a 0x347c3478a850f99 0x52e2f085950f4e 0x2de454287351d49)) (q (w 0x28fc2a78abf0f46 0x2adc2f085950296 0x2a1c0588ad10e36 0x6be0018a27136e) (w 0x180c56786710635 0x2b4401e814b147e 0x6bc10f8a870162 0xe0018aab136e))) (q (q (w 0x2adc4cb816f1411 0x241f9871b009e 0x2b142e08e5f15a2 0xf4543810f14e2) (w 0x2aac1ed8acf14b2 0xc54c8a27136e 0xa145e691d08013 0x1a5c38d8855156e)) (q (w 0x2a1c00484031b06 0x289c562803d0426 0xc54c810f1556 0x5dc3714009936e) (w 0x8a425083d108c6 0x1a1425b40b18aae 0x33343608e4d0a2e 0x2bd449285af0fa6)))))) (q (q (q (q (q (w 0x1ecc42a885d16d6 0x38473f81c8835f 0x1942c18347047e 0x27940c68145132e) (w 0x155c114810f114a 0x21540b781ae836f 0x43c538803d036e 0x2ba42078ddb15a2)) (q (w 0x2f7c4a541af8aae 0x51c42388a11106 0x29c45628a3f02e2 0x26dc087816f114e) (w 0x19475582ae828f 0x39d4485823f0502 0x51c6a583610cf6 0x9940b7887512ee))) (q (q (w 0xd1c79c81b11c6a 0x6bc10e89970b06 0x2ba41fe840f07e6 0x8a456880b1159e) (w 0x289c562803d1bb6 0xc54c810f1556 0x296400489d9136e 0x2aa058c557150e)) (q (w 0x74c21b80ab995e 0x31fc2128a3f132e 0x28fa0a3c42315a2 0x265c70a80ab086e) (w 0x3b6445289e51106 0x2b14460885513ba 0xfcc2118ad114e2 0x2a1c0a383f50802)))) (q (q (q (w 0x43c10f914d159e 0x2ac0b78e348157 0x2c401e8a87021e 0xc54c800913b2) (w 0xe5138aab136e 0x155c02782330a0d 0x1d9c264895e8013 0x3544008404f8bce)) (q (w 0xb42055c5e70ece 0x155c22e40b18aae 0x5c62ab87c6828f 0x3d8a0d7c557197d) (w 0x155c20d41b78aae 0x74e2ab8d8e8393 0x14320efc557188d 0x155c639423f8aae))) (q (q (w 0xa162ab84288487 0x2d72143c5571c4d 0x155c6e042d18aae 0xcc62ab85ce8637) (w 0x3a6a1b1c5571ed9 0x155c77a43658aae 0xe562ab923e8717 0x497a1e8c5571c41)) (q (w 0x155c0c0441b8aae 0x108e2ab887e8303 0x2bca214c55708bd 0x155c508442f8aae) (w 0x11762ab89de886f 0xfb21bac55706e9 0x155c0ba43ed8aae 0x117e2ab849282eb))))) (q (q (q (q (w 0x12ca216c5570859 0x155c93244678aae 0xbce2ab82f288df 0x37ea1f7c55707dd) (w 0x155c2ad44938aae 0x12ce2ab85108943 0x10721dfc557077d 0x155c644441d8aae)) (q (w 0x11e62ab8478896f 0x3b2263c5571451 0x155c01740ed8aae 0x13362ab8bb4805f) (w 0x3d3a272c5571145 0x155c3f044e78aae 0xf262ab83c889df 0x1dba283c5570acd))) (q (q (w 0x155c042450d8aae 0x14462ab89ae810b 0x2962056c5570159 0xc543854f812a) (w 0x39c0c1809c8aaf 0x25044a2880b106a 0x12ec25e82e50e82 0x2afc62f828d2446)) (q (w 0x9940878a710e26 0x216c43381cb039e 0x227c4508879125e 0x1f2c1478ab723a2) (w 0xfc54c810f007a 0x289c4db8003150e 0x155c4ec840301b6 0xd2c3d386da813b)))) (q (q (q (w 0x1bbc5948a3f088a 0x2b1401e87b318fa 0x2a1c01f8a99136e 0x11f451383d30006) (w 0x155c4ec840301b6 0x394a04ec09d159e 0x367c16382a102ee 0x2afc2538a3f077e)) (q (w 0x1a641478713156e 0x43c2f3809d15a2 0xc543803f1532 0x11f451383d3136e) (w 0xc22d809d8aae 0x407c0bb804e81cf 0x1ecc0298a3f0d36 0x2b440738acf080a))) (q (q (w 0x43c04e857f111e 0x2a1c01f85e71532 0xf44db80030aae 0x170433d849e8007) (w 0x3dc469181d8809f 0x14e2f68165045e 0x11dc58e878b1011 0xa04ec5ed0d5a)) (q (w 0x13ac2a340e79f42 0xb967d08ad08307 0x55a22dc2190a1d 0x116c1a680ff0222) (w 0x301c45f829115de 0x3d4568844d1e9a 0xc0bd8a710b82 0x276410c834d0806))))))) (q (q (q (q (q (q (w 0x2b1463e82e481eb 0x2b3a088c2190006 0x3d64ec811101ea 0x3652088c34d0b3d) (w 0x17ac15492cb0462 0xa4696582a882af 0x2dec001875b150d 0xaa652c800302f6)) (q (w 0x2adc0618da5116d 0x28fc54380030e36 0x127e95c8e3485cb 0x27641728a99022a) (w 0x28fc55f8ad1150e 0x8471a42e58552 0x28fc1728acf0822 0xaa455f8a8713b2))) (q (q (w 0x3c46b642e595a2 0xb941d882cb00a6 0x29640018a870bda 0x4542538e3480a7) (w 0x28fc07380f19532 0x296415480530742 0xc54385ed13b2 0x1a2c54c4053957e)) (q (w 0x86420185c101ea 0x2a1a073cad113b2 0x5a64ec821902d2 0x12441f08c711c21) (w 0x2dbc91181cb2066 0x24bc43388c112e2 0x22845e3882717d2 0x9948e88899113e)))) (q (q (q (w 0x2a6408a871b156e 0x257c28a872502d2 0x39c51f87a71916 0xf456881651b4a) (w 0x2afc0018a870bda 0x39e4ec82190806 0x2a1c4ec80f501e1 0x3c404e8a3e81e3)) (q (w 0x2afc02980e7144e 0x1c4c5558003150e 0x2a1c04a8053950e 0x3cc3b3829081cf) (w 0xfc54c89d90006 0x38d2078ca8700a6 0x25c44138a2723a2 0x100c0788acf18e2))) (q (q (w 0xf456880e714b2 0xfc54c89d9022a 0xc4a073ca8700a6 0x5ac71284450f22) (w 0x129c1328a3f1722 0x2adc202820d0656 0x2b3c807899714b2 0x42ec392856f0e36)) (q (w 0x2afc073843d0d32 0x4542bf80030bda 0x2a1c029803f1532 0x14e543871313b2) (w 0x68c0cf811f00fd 0x377c03f885e81cf 0x14c11d80e702be 0xc0bd8b7b0006))))) (q (q (q (q (w 0x167453940e794b2 0x2a62040c081032e 0x2b4407b812f093e 0x2afc0738167147e) (w 0x2a1c2f6805314b2 0x344455b40f18006 0x3c40ce80650e36 0xa2c11d8ad102ca)) (q (w 0x14c52c8167147e 0xc54385ed01ce 0x14c52c80a3157e 0x24ec16b8e348147) (w 0x22ac5e38ae110f2 0xd341458c21114e 0x12e47608c5e81cf 0x133434784ff0b0e))) (q (q (w 0x67407b811f21f2 0x1c0438d8081156e 0x322c68b8a9903fa 0x14c01e82250296) (w 0x1e9c001816b0bda 0x1c9456880e7147e 0x20655f8a870146 0x176c04e90f90d89)) (q (w 0x17b4029822502ca 0x28c392847d0006 0x2a1c3898081150e 0x14e0fb823e8007) (w 0x25446c8884b0069 0x101415390b0806b 0x8c401a4081889a 0x2762018f4c806b)))) (q (q (q (w 0x28e48e8e4d01d1 0x39e524800d0005 0x2a22074c3410301 0x4e2078ca79229a) (w 0x1c443c4808502ee 0xc2f1847d0f32 0xa3440b408581ce 0x42c07d919510ea)) (q (w 0x1ecc60986ef1776 0x2a241328b9b080a 0x297c5418a8114fe 0xaac38c8711010a) (w 0x39c10f803d0006 0x12ec05140859516 0x29e4087830702de 0x297c5418a8114fe))) (q (q (w 0xaac38c87110f96 0x21410f803d0006 0x21407380f101ce 0x18641e640859516) (w 0x11f43cc8a7d1ab6 0x21407380030556 0x195c11a8d948147 0x11f42c28b37027e)) (q (w 0x47448fd40f38bd2 0xadc43a8bc707c6 0x3cc863898b0656 0x29fc53c8265021e) (w 0x3ce155871914fa 0x29f44c585e90671 0x31c44b888c9092a 0x2a2c0798d85080a)))))) (q (q (q (q (q (w 0xc15580850146 0x2164d480e7007a 0x11f465981790555 0x2a4c8a68ac08147) (w 0x170484782ea81e7 0x44bc51940f58006 0x11141f98697114e 0x43c25b8e4f1e3a)) (q (w 0x1c443c48a8101ea 0x1c6415580a308fa 0xc01e80e7010a 0x3c4001808500ba) (w 0xc07380850146 0x19a429b82f680bb 0x1db4005801504fa 0x2c0427b87690ebe))) (q (q (w 0xe5c58d8dcb0f16 0x1ebc21e83cd077e 0x13cc18a86990866 0x1c641558a7d0bd2) (w 0x11f43cc871100ba 0x26a4001808501ce 0x96202ec0030e42 0x2161dc891103e6)) (q (w 0xbea051c0e51491 0x1fac2998ecd01b2 0x1d1c29681930b6e 0x39438887af1e76) (w 0x276a06ccfd5025e 0x39e5698a4108b6 0x73c2be80991029 0x2664e189850432)))) (q (q (q (w 0x270460687a91585 0x23044338bef0132 0x255c073881f1a42 0x3dc09780d9010a) (w 0x135c2aa80151faa 0x4e402a85510cf6 0x1c442ca8df91eb2 0xaac05185ef0f32)) (q (w 0x310200ace2b02ca 0x19ec26b881d0eea 0xa2c1a685d70bb2 0x263c69584b280ab) (w 0xb5c72e8a91071e 0x21e449d88bf0b0e 0x1545e38b6b15c2 0x44bc45388ab15de))) (q (q (w 0x28cc1a6844d1502 0x10642f787990e22 0xaac05187191516 0x2b0200ac01502ca) (w 0x1fa400a4055857a 0x274a00ac5ef0f32 0xfd4201893b0eae 0x44bc60388ab0802)) (q (w 0x2161a6844d0516 0x38ac2f787110069 0x207200ac01514fa 0x3d1c21984d7088a) (w 0x1c4453f86d90d5a 0x17bc00a82ab0e32 0x1c842b18a3309ba 0xe01e800300ba))))) (q (q (q (q (w 0x561cc86eb0415 0x2aac01ac22b078d 0x38b201ec67b0d06 0x26612a805d912e) (w 0x310a06cc3d5030d 0x314a073c21f0806 0x24040c480250a86 0x236427685ab10aa)) (q (w 0x18d43238589021e 0xf9a078c61d194a 0xd1c16881b30766 0x2ada07ac22908c6) (w 0x2a1c38d8a27034e 0x2a8c4db8a3f029e 0x199a09ccabf0006 0x3ce209fc57f0be2))) (q (q (w 0x21b409c414b8b06 0xfec708858a8273 0x9e442a85610642 0x1cc4f281d71e26) (w 0x57e109810704ca 0x241f9806504f1 0x57a004c58311f6 0x2b3c004899725a6)) (q (w 0x9940018aa308c6 0x264db8213020e 0x488c458883117fd 0x24bc42d886700e6) (w 0x227c4508279171a 0x121c0838d070822 0x240afc2650426 0x26dc0018aa314e2)))) (q (q (q (w 0x2afc09c8a8714b2 0x160c3b94009944e 0x27943a88739132e 0x24bc42d90992446) (w 0x226444f88a1163e 0xc55189b706ee 0x1d4c282416784ca 0x3b8457183e9231e)) (q (w 0x8740398afb1c1e 0x5a634187b304ca 0x3ec0b4814b132d 0x128c1f981670216) (w 0x8a44db8ac514e2 0x2f20a5c0031546 0x87403980f5028a 0xb4424c8997143a))) (q (q (w 0x2f6231831d068e 0x3dc10e807304f1 0x130c79c90a1132e 0x4a0c400805b03fa) (w 0x1d844f187a119ee 0xfcc0e48ad11f2e 0x124c05e84a30296 0x2adc13289b708c6)) (q (w 0x2b3c68f82290e36 0x2adc00489d908ba 0x4e45438a590e36 0x1412004ca27157e) (w 0x15cc29381cb0c2e 0x57c2088baf039e 0x21a431e82131af6 0x21744f28b6b123a))))))))) (q (q (q (q (q (q (q (q (w 0x187447e88270282 0x23cc5768ad5021e 0x35e205ec589052a 0x1ecc84c860f1eba) (w 0x7247408ad10d62 0x81c101867b0172 0x3ce493481b10766 0x8cc05e89d91cfe)) (q (w 0x19d44cb8583068e 0x24744b789e50282 0x2f7c42e8827163e 0xa5447e88f316d6) (w 0x2454c810f0c3a 0x2b145388abf144e 0x296409c8463150e 0xc55189b70d66))) (q (q (w 0x39cc69f400990da 0x38d205ecd1b0be2 0x29c4208814b8b42 0x43c4788acf158a) (w 0x57e4db80031546 0x29c425183f30295 0x52e0018aa3158a 0x62401b92bd10a9)) (q (w 0x1cc07a814524d2 0x12644cb81b3143a 0x106c0a5834705a2 0x118c1d7815f13b2) (w 0x2f454c8589021e 0x28544db80031546 0x4e40048aab1692 0x2b42004ca59150e)))) (q (q (q (w 0x11b48564037919a 0x37c494184e4817b 0x36610f80d881eb 0x62c44a8641024d) (w 0x28fc0a789bf242e 0xc5518ac514e2 0x4e600489b7043e 0x41c32281270319)) (q (w 0xc94685414b843e 0x87c51f8139029e 0x19f40048405136e 0x4e60018aa30d02) (w 0x31c42848e331815 0x2bd420286870d12 0x216c4638853163e 0x21545e381070cea))) (q (q (w 0x415c16d888882bf 0x1f544328f010922 0x2bd458f88c718e2 0x1ecc42a885310b6) (w 0x11dc27086d482cf 0x32040d541698f42 0xbfc5e38af501f6 0x1b9c63588a70936)) (q (w 0xd340a78d0f089a 0x22220b7c7b3080a 0x19d482b82df0a12 0x207c2768b1f118e) (w 0x2154429885b178e 0x5e620281890e5a 0x1ecc638860b0fa9 0x24c429a87ce8313))))) (q (q (q (q (w 0x2f1c40f84ed118e 0x10140c6885510b6 0x49a403d86268327 0x11248be407b82da) (w 0x2ddc13286a2832f 0x2c7c0a083770a4a 0x214c5e3881f09da 0x6020d3c40510aa)) (q (w 0x332431141ab8d2a 0x147c32584d08393 0x1c413286f31826 0x1c4c3928ab7157e) (w 0x1ecc0af818d0e36 0x1a2455581c9159e 0x2b1453886830d0e 0x19ec54380031546))) (q (q (w 0x41c004840301b6 0x28fa0afc9b713b2 0x7245558ec511a2 0x244db80031546) (w 0x2b444ec867b150e 0x147475c41cb82be 0x23045ff8ee5019a 0x348440f88671242)) (q (w 0x19f434086450296 0x1c920a5c1070806 0x2438d8ab707e2 0x390a0e7c9b7150e) (w 0x2adc2d08a990be2 0x265c389871b157e 0x29c40e7872500e6 0x2a1c0018aa3158a)))) (q (q (q (w 0x26dc08380090806 0x2b3c0a58aab039f 0x36c0af8ad10396 0x2a8c5628a7113b2) (w 0x57e4db80090006 0x19c401e84e515a1 0x19ec5518acf0c46 0x21540159194807b)) (q (w 0xae087818d19fe 0x232a0e5c4051245 0x61c8c78023004a 0x43c202802b0396) (w 0x191c28288950b12 0x373c55b4023994a 0x28e417a82ed097a 0x98c75a81e31196))) (q (q (w 0x3ce404884fb0362 0x2941a0827f1e4a 0x53c8c78a3f0302 0x16240878405028a) (w 0x18b436786470a0a 0x8c10d8997194a 0x19ec1158d351532 0x1a243418aab0afe)) (q (w 0x2a1c0af803d0d0e 0x29c456280031546 0x81a012c009136e 0x6d451f839524d2) (w 0x27c40b7833b0c4e 0x8c10d89970382 0x940bc80650d0e 0x34d454c810f0d12)))))) (q (q (q (q (q (w 0x2aac2bf867b0456 0x57c01e8aa30d06 0x26dc0048003150e 0x6b2015ca71158a) (w 0xdcc179889907ae 0x227407183511e72 0x5e4015806b00e2 0x8c10d8997004a)) (q (w 0x191c8fc889310c2 0x2a640878589194a 0x2aac2bf822b1a6a 0x29c434186870d12) (w 0x19ec4db8aa3158a 0x57c01e84050382 0x960048003150e 0xae09386410395))) (q (q (w 0x44943208bfd19cd 0xbca048c06d113a 0x265c1138f39255e 0x5140a681490122) (w 0x347c015818d030e 0x2b1453889f3147e 0x19f410f84050cf6 0x2a6410781fd0d02)) (q (w 0x26dc01e8009229a 0x2a8c0af802515a2 0x38f2048ca870006 0x22547708323129a) (w 0x2fa446386410922 0x1014429885b024e 0x3872071c6d9043e 0x463c0b7c5050c82)))) (q (q (q (w 0x1c5455f80e30316 0x10145628a7113e2 0x83c340867d043e 0x2adc551802515a2) (w 0x248a68a990e36 0x2a1c001815f007a 0x26dc04880fb0216 0x45cc4ce849081c7)) (q (w 0x49c5e388c70c82 0x49e202885510b6 0x1e344af875f19e1 0x5142828b690a2a) (w 0x4e4093818b0666 0x29c407183d304ca 0x87c33d847d158a 0x2b4410786810cfa))) (q (q (w 0x1c6c55b8aa3004a 0xf4004914d1532 0x2a1c4db800302be 0x19c674816e81c7) (w 0x23043208bba80cf 0xc7467484910a0a 0x27c4481806b04ca 0x38c0328067132e)) (q (w 0x83c55b81fd0122 0x1a048a68a990e36 0x2b14538821f0cfa 0xf420289b71546) (w 0x240018a8702be 0x28fa033c02515a2 0x26dc55189f302d2 0x57c01e84050cf6))))) (q (q (q (q (w 0x2b440048003150e 0x43c0338aab004a 0x2aac01a8a99136e 0x2a1c33d815f00ce) (w 0x1b4c3168ca4804b 0x24001803d041a 0x2aac01a8a990afe 0x2a1c33d815f00ce)) (q (w 0x182012c025136e 0x1afc28c8c091c96 0x22845e389211182 0x113c22485351132) (w 0xdc01ec4030872 0x29c4311871b156e 0x41c06d8a87158a 0x100c5ee8a3f029a))) (q (q (w 0x244ec802501ce 0xde4db80031546 0x2b3c3228bfd107d 0x242018025006e) (w 0xde4db89d9020e 0x1860e488e7112d 0x216c4608d310e49 0x2adc29a88a1178e)) (q (w 0x2b4421c844f0e36 0x5345438ac514e2 0x36c0838c030292 0x244ec8403004a) (w 0x73c4db80031546 0xde01b8aab13b2 0x334329860f13e1 0x146435e8c091a62)))) (q (q (q (w 0x2484460818d0d7e 0x22644508bc710b6 0x10e40a6844f0a6a 0x7045628a711806) (w 0x1c6c55b861d006e 0x2410f8417150e 0x940018aa3136e 0x451c8ea86e880cf)) (q (w 0x184c83783690eaa 0x2c7c49286bd0ca6 0x2154429885d15c2 0x75c0c6855f0ac2) (w 0x100410f86d90c3a 0x38e1a28f388123 0x75c048855d132e 0x2a1c38d8ab7004a))) (q (q (w 0x70468f8067043e 0x188c01b8a71158a 0x21b455f80d5147e 0x240018aa3159e) (w 0x49344f84091936e 0x1af4329860f17d6 0x2c7c49288b30a32 0x214c42e8ee915da)) (q (w 0x18740e08ac514e2 0x1d549504127843e 0x227440b8883232a 0x160c071413980da) (w 0x53409c899701c7 0x2a1c0488127030e 0x1004012821f082e 0x2b1468f806707ea))))))) (q (q (q (q (q (q (w 0x28fc311803714e2 0x2b3c4368abf01aa 0x26dc00480031546 0xbcc77980bc8123) (w 0x89c3f78f3924d2 0x21f44cb897d0b06 0x2441e982651256 0x28fc03383f31a3e)) (q (w 0x11f45628a7101aa 0x2adc55f80370ce2 0x105c54386230e36 0x21b44db8009043e) (w 0x940018aa3159e 0x300c0a78a3e80cf 0x2b445a083f30846 0x26dc004821f00ce))) (q (q (w 0x188c3388aa3004a 0x19e01b8003159e 0x2aac2bf88e702fd 0x2b3c311867100ce) (w 0x19e01b8a870006 0x36a460491bb0389 0x209c58f892112e2 0x2bec29a88991142)) (q (w 0x29343d9844f0892 0x383c5628a7115a2 0x9410f8c03029a 0x2adc0018aa3080a) (w 0x26dc03380090e36 0x157c0154091950e 0x87c70781d7031a 0xc4248402b880a)))) (q (q (q (w 0x2bd446389251c46 0x215442d885d178e 0x23fa018c21f080a 0x34b457d88bf1dc2) (w 0xdcc33a87790efe 0x53401881491c1e 0xc6202821f1806 0x248446080cd0d7d)) (q (w 0x2afa05ec8a1178e 0x2f4711806d0062 0x27c45388ac50056 0x87c01b8091041e) (w 0x9420280031546 0x453454c871b156e 0x2454389b700ce 0xd2c14c904a8063))) (q (q (w 0xac05e83730062 0x2a1c5628a7113e2 0x83c0a289f3147e 0xdc8a68a990122) (w 0x1014012821f1806 0xc551800900ce 0xbcc79c402b936e 0x10945b4899706be)) (q (w 0x83c0fe802b07a6 0x28fc0a28d1f0122 0x45344f98c031532 0x11f40018aa3043e) (w 0xdc0128a87136e 0xae0048067080a 0x23046428bc70ab1 0x205c44184a50652))))) (q (q (q (q (w 0xc6202806d113a 0x15fc4f8833b0355 0xb4c3dc406d932e 0x7d444e82a11106) (w 0x1b41e980710736 0x19401889971292 0x105c0a2814d0326 0x11f45628a711806)) (q (w 0xc5518a870afe 0xac55580370456 0x113c2228c7f147e 0x10144db84390892) (w 0x2b44004802500ce 0x416c03d806c8063 0x3b5c532406d932e 0xc7c413853480f7))) (q (q (w 0x3bcc6438ab712fa 0x111417a82ed1b9e 0x3ad410381e31472 0x3ce479284fb0362) (w 0x1b3c052834104fe 0x10145628a710302 0x18b40d391a90afe 0x7d403d8a99194a)) (q (w 0x11f403683d30456 0x28fc018821b132e 0x940018aa31616 0x2a1c01b802b1556) (w 0x19c0048ad1136e 0x2963a284c48123 0x2afc4658a070f71 0x29455b85a104ca)))) (q (q (q (w 0x32943168091112e 0x7d403d8a990b12 0x15fc2028ac514e2 0x1b41e989970456) (w 0x2a8c5688b0b147e 0x26dc018821b0006 0xac5558067004a 0x2423e8a87006e)) (q (w 0x209c0a0895a8123 0x321c56e844f1212 0x3ce403d831d1532 0x2440a2816d02e6) (w 0x28fc03681a72352 0xdc5628a711616 0xac555857f080a 0x940018aa3150e))) (q (q (w 0x86c4cb806715a2 0xc600489b70062 0x1b4c51f862d1311 0x3d843508a9902d2) (w 0xc2bf8aa30456 0xdc0128a87136e 0xae018802b1556 0x317a018c4e300c5)) (q (w 0x24cc45985191d7e 0x99443e8909124a 0x18e10f80fb021e 0x29c44368abf144e) (w 0x1c6c55b8025158a 0x2a8c5688a870056 0x19e00489b70006 0xb7411588971a69)))))) (q (q (q (q (q (w 0x2a1c0338aab0afe 0x43c54c80f7006e 0x3d2033c9b70056 0x43c54c80370ce2) (w 0x1b603389b70056 0x1ee24a8cfb0ffd 0x28c4032831d1205 0x10ea048c34d18ca)) (q (w 0xcdc1a08a6f0f2e 0x28fc3d08d1f1e72 0x7f407b82270122 0xf4c0338037041e) (w 0x9943d5862d08fa 0x2a6438d8ab7144e 0x94543802b021e 0x2b3c20280031546))) (q (q (w 0x26dc004821f00da 0x5141a58f82804b 0x1cc03d8a3118ca 0x99401289970656) (w 0x2adc23e8a2707a6 0x10140338a870e36 0x26dc10f80031546 0x26004806d159e)) (q (w 0x2aac16e91090069 0x43c54c80670012 0x2a1c01b802b01ee 0x4cc1db4009936e) (w 0x961178b31034a 0xae52c83c50011 0x1c6c55b80211429 0xd60048a871696)))) (q (q (q (w 0xde3d084290791 0x2f3c033c28f156d 0x2afc01b8a3f1892 0x2b447af920513b2) (w 0x2b3c311802b006a 0xae52c80090006 0x9201ac3430a0d 0x2b7201bca991672)) (q (w 0x1ecc01b863d165e 0x24c5dc8ad10d06 0x2a8c0028343150e 0xac52c80090006) (w 0x18f46338ad0800b 0x2ce438e89d880db 0x1a0c53380919532 0xc5518ad100da))) (q (q (w 0x3bec56840a58012 0x3d2a05ec67b0d06 0x27644cb8645042e 0x3365dc8493068e) (w 0x229c5e38bb71c69 0x241d88a3f1892 0x38d207acabf150e 0x2ee451f831d1dce)) (q (w 0x2a1c00480f51ea6 0x20143a880bd157e 0x1a0c568867b08d6 0x3d205ec0031546) (w 0x29207aca870e26 0x23c0458997076e 0xc551806d006e 0x2a8c07a80cd0012))))) (q (q (q (q (w 0x2f454380090006 0xedc89e8a72806f 0x8bc0128f710116 0xac01b8004804b) (w 0x1fc0cd400594b2 0x29641e28ace8057 0x371414440378012 0x24bc4368abf0516)) (q (w 0x9945db889f10f2 0x289c543871b156e 0x2452c83b1147e 0x22e61e87f280ff) (w 0x24631e86450121 0x18743118b390049 0xc5518009159e 0x7541368370814b))) (q (q (w 0x9205ec34d02a2 0x340a012c0090bf2 0x9454c8b33009a 0x2c7c5be8b77017a) (w 0x25ac457882715da 0x2443eb897112ca 0x2b4434180a50f66 0x240018aa3158a)) (q (w 0x289c002814514b2 0x50a012ca8700fe 0x2c0c88b950bf2 0xfac41b80c50026) (w 0x74c1a382d1066a 0x8bc5dc89e30926 0x51403f8a87004a 0x1652c8009000a)))) (q (q (q (w 0x9678288a9108d 0x12741a389fb05a1 0x8ec23181630736 0x241178a5880ff) (w 0x1f0c3b8841c8123 0x3e4c2b4846f0946 0x2afa05ec0030c46 0x2f422287130e9a)) (q (w 0x187459c871b156e 0xfcc5438acf0012 0xc5518a59000a 0x1c5a01bc091006e) (w 0x246338812f1622 0xdc51f83b10149 0x187459c809113b2 0xc3118a871546))) (q (q (w 0xde0048a59159e 0x2463ab891f1891 0x13f42dd40a59306 0x5140ce8b2b0b32) (w 0x1c6c0978ab7014a 0x296004823b0bf2 0x158423488270c51 0x2db465c8ce511fa)) (q (w 0x88c363893d1666 0x162431e82e7143e 0x5ec53880a51532 0x27645438a590012) (w 0xd343d986830822 0x94443886b1106 0xc5518ad1144e 0xdc1fe8ac5081e)))))))) (q (q (q (q (q (w 0xec403f40a5800a 0x27641f980a5147e 0x296400280370822 0x16c250407f8012) (w 0x4bc052ce8113c6 0x38d205ec0090476 0x2b143898abf0856 0xd43f680031546)) (q (w 0x2411d850d147e 0x1fc05e8a9914b2 0x2a1c01b841113b2 0x1652c800507e6) (w 0x2c7c40b83030ff1 0x9a407f804b0f76 0x2e7446e88bf04d6 0x2746a2850f0ca2))) (q (q (w 0x11341a682190806 0xd421789d8806b 0x188c543871b156e 0x245628a71159e) (w 0x2a8c5688683000a 0x54c01340378006 0x209c2568c0d06e2 0x3fe4791897d1632)) (q (w 0xd342268037080a 0x1a0c002800902f6 0x9e0018aa315a2 0x2d401bc1231101) (w 0x89468f802a8097 0xae09783b502c6 0x2f5a03fc083191d 0x22f40f981e71402)))) (q (q (q (w 0xc445b839b17da 0x299c5398acf052e 0x23e40d089d90246 0x2a6459c802b0586) (w 0x2b14538822105ce 0x2a8c5688683000a 0x2a1c04983b50006 0x9c51f800902c6)) (q (w 0x276408f80e28057 0x66c0d18b390a26 0x58c0158997045a 0xed456880031546) (w 0x2a1c0498027147e 0x18b44f5402b8012 0xcac5f78b731182 0xc620182190d06))) (q (q (w 0x48c09980430079 0xc44cb8c1901ee 0x2a6459c871b156e 0x2b1453882190a26) (w 0xc5518ad10d06 0x58c002802b150e 0xae0138a3f0012 0x4bc018cb2b0339)) (q (w 0x58c54c8b391a3e 0x1346fe403d844a 0x804202863d00da 0xac4ec803d0c3a) (w 0x2b4400480031546 0x145438027147e 0x257c0548660804f 0x2e40dc81bb0162))))) (w 0x8b42c6820b040e 0x2b811a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8412152194057900466201),(1,1761333),(2,136345951928373),(3,51177427936563469212387987540739776516),(4,16644243509),(6,2040001),(7,5172554243986944112202939708252212),(8,14631420108),(10,4665503911648129457602633107906601),(11,77077212075463598836686900),(12,1121520017173307552),(13,100609676443681),(16,38387195256940211869229097),(17,1416267478904251615160973151242813155257352217),(18,314474552489409740693448286249),(19,139654620520501),(21,614085361878989109495017381928),(22,16711860310),(23,8154397735417671721012),(24,614083548896119584019725844626),(26,21103644618596734414470504948317986845),(27,117108257235078),(30,9150490384700890357844),(31,123709488275657),(34,876608),(35,16979255381),(36,31133566412661804285370376),(37,959350843269849231),(39,118210788794463),(40,534847527736942039470343110802),(41,972895730904744068),(42,623991297720391897348741439529),(45,121510330744989),(46,74961702841850857367634065),(47,9076694405056833142919),(48,9335169517714042167497),(49,11601851326022682678768171840729217871297533648917),(51,2031716),(54,628948497969912202083290284054),(58,983027757818548724374880436228),(59,8302025743848468717728),(61,29318849472622859036835857),(63,1116976830026489993),(64,38388006873149807222235177),(66,4624775665312032990113618190475296),(68,1139511322648936488),(69,38387896273766103323918406),(72,255046175609803645685705547798),(73,110511187370024),(74,123709488177345),(75,1245208),(76,5030594721222182695366304008904839),(77,1148557009844887604),(78,96718751479049957876867101),(79,9150557956290641444996),(81,136902620684352),(82,77076880182706103070728340),(85,9076811512392449597590),(86,77077212210585881980117137),(87,14610384314609596538926),(88,12483674284),(89,10330469431197724491796),(91,1117016417478754461),(95,626473221542612510257459929129),(97,626464155484418144716439593001),(99,68916741670855888258367620),(103,3210116310531607601177),(104,14508622639543973983731720),(106,38387195238940657437827097),(107,2039908),(108,170158797820741757707318536198358858645524),(109,1116978479695929377),(110,8539907198078586317027548869140505),(113,9150490370406500933672),(114,16711688345),(115,240188780588150949056281255958),(116,8191178624776166097041),(117,1139534412393979956),(118,9335065932723656401095),(119,250093206785087918140614320157),(120,2190762710709064513080842594230294),(121,623991300856338407472222347289),(128,7969961797884983779461),(132,7140250064340820585500926894383129),(136,9298276022415903875125),(137,123709756670109),(140,15717068780756244143063044),(141,20771337599837721755763337266649415684),(142,207993875794555024665588318212),(144,84122639949876),(146,86321663205428),(148,117107988783156),(150,86321931657268),(152,84122639835188),(154,117108257234996),(155,86321663090740),(157,117108525670452),(158,117107988668468),(159,123709353959584),(163,12953575596),(165,170158797699042348325251372133576224251929),(171,1139547060267835545),(172,4381532849360079625978780190933138),(174,9076626847212118368308),(179,382498484449131593350447798069839689908256),(180,1148541614937268381),(184,140204578291884),(186,1040453574210543748),(190,1062190941012775680964485652501),(192,8191178622027387027601),(193,1040450275608486041),(194,227806659927586938473215590408),(196,517250301749823222766139517874676651491356),(199,13023815693936053395461),(203,21103644531931259114162261711701196804),(215,103915527053364),(219,106115557081140),(222,9335065933273747882199),(223,549711270762787296477539614862),(225,3984960646211910934569),(227,9150598480989296730164),(230,8412688192242478899252),(236,9798992004),(238,119860929085644),(239,139100905914420),(240,8117414157133615882292),(248,1126023616599310493),(251,118761685901447),(252,77077249207642526774820997),(253,1531271707766267929),(254,136354073288905),(255,17114554551),(256,4685909891720541683777),(260,7969700589106730508421),(263,140202431127709),(289,140204712845364),(290,7674714813513627435144),(293,1261025489527685125),(294,2988723844902211919876),(295,139101979516980),(296,110513871790215),(297,4612167959117216260137),(299,631407757716949871962086228020),(301,4685909891720541372436),(304,32644797613767974040477737),(311,95118829191208),(312,90718635196456),(313,828757449729155124),(314,980563370873363775201135149088),(315,945856537599049875),(317,1026915284114505769),(322,1148539963723669556),(323,7859141735599918260276),(324,93393320049403090404974596),(326,10920936384940078211079),(327,2031845),(329,6789122479188066598928),(331,100616522227752),(332,127005875298344),(333,9076653868811560468627),(334,3579091736499086163988),(335,1040435979809603719),(336,1035923583015108649),(337,1035927981061619753),(338,9150449853405432553513),(341,2039848),(342,4650222623862570666762513321887046147733078020),(348,139102516387892),(349,1139516820946296884),(350,38388006918185803495940137),(351,2039872),(352,2150158271677774314969489882955825),(353,7859218300090709098629),(354,38085074311363111413989420),(359,8781663607213298098318),(360,12953534641),(362,1603336999258169389),(366,1013427027905683604),(368,8301994212603360124980),(369,32945590051500394952376348),(371,314468810091766587698415312928),(372,1148541614333436064),(376,900805693085753365),(377,12483698833),(386,33551602492314600683782188),(389,1121531562246217780),(390,1010196854899879905402200621122),(391,37782916774043986040168465),(394,1148554809278431447),(395,9408825870374407446678),(396,31133308234798268361678855),(397,1148524020200898612),(403,999917878962077875),(407,32038895664264827462058000),(408,981902929958609095),(409,1012719580152844824450391343129),(413,7674624743720103247912),(414,55617155432282650738958397),(417,12953460776),(420,9150449853405433364521),(425,6287858970060813398005301656207382),(426,767554863178799545422083964932),(427,170158797820741757708019516983358532165657),(428,12282388532),(429,12550823988),(430,12013690932),(433,9408839377876499710124),(434,1148515222295814196),(435,1013430326977044532),(437,9076816019291618295955),(438,2555846072995808093765112258986025),(439,7121298999746991915048),(442,1148557009911996468),(444,103916265185332),(445,846777896962129972),(446,846777896961998900),(447,828760198978109492),(448,846774597487591476),(449,7859182271294428389428),(451,21104029996755581542489947193884352537),(452,959382182840967301),(453,1148557008100360244),(454,1022632168001088806074351689766),(456,819690320177823768),(458,12819292332),(465,9298113876332685008950),(466,12986944728738264948768),(467,106115288719412),(468,101717106917416),(469,101717107744820),(470,136901614297140),(475,136349710737540),(477,106115287646248),(478,12953264180),(479,1148541614467506348),(480,101715093651496),(481,136901614051380),(485,1878068120661958733),(487,8052730660229118212312928069328921),(488,1148513574035103796),(490,382498151756759435198178190410558245904404),(493,68725181423645),(494,63473212966837899587181743815665393708),(495,6936898554770341732061924385153049),(497,126039851738173835412054036),(498,38386973864499874327928857),(500,2576175537922622588514282166984740),(502,8301967162414870962312),(503,9076694401206528942132),(504,30527775260712291088408584),(511,1711436584052023325),(518,9335115469570643828884),(522,8301998716202987495557),(527,103916399468596),(528,2039915),(530,2398346968101550194705),(531,106115556941876),(534,1108002618603675700),(535,1139527817203261593),(536,103915459944500),(537,77077507502624395243356350),(538,139100905775156),(539,8117526769664489889940),(542,1148557008301654231),(543,75263602088707107264299143),(544,959372835784204340),(545,2398355975300804935697),(552,107),(554,7637807833260030664854),(555,9076766462650870865972),(556,7674683292164526555269),(558,139102516682909),(559,17114325164),(560,1008906931979452512),(563,1121518367771648213),(568,2039910),(572,77077212061951150754242612),(573,5152252032179510928849073786224787),(576,68010194880066166482673797),(579,3209972179399069605907),(586,11806208974137992618001),(596,32039855012066195602448405),(597,1540300898059345987),(598,38386973832963681350492182),(599,1121500773101920308),(600,1416267479735343670697610428981491993435193373),(602,3800470679781909127175),(607,1459212463857246212),(608,140202833682585),(611,123708011642932),(612,8302021240249377857686),(614,968384434159108228),(615,1013427027905290373),(617,1026932878649892996),(618,1026937276964839565),(622,16711745638),(623,1468229558850871302),(624,123709957972125),(627,77076695566629534834950196),(628,1040442027123286151),(631,17114456236),(632,7859020123015071555636),(633,1121520016971981000),(634,69521425946093487897444506),(640,1616818657256849416),(641,136896043286552),(642,15053020595190753755202),(644,115464222261430136812830767),(645,1139531116745236680),(648,9408825852231861542964),(652,1585320401457225760),(656,8458074319959292453412463599534124),(657,114852565035850290759737397),(660,1026935627428962436),(661,1121520017039089871),(663,16711942240),(664,1835104),(668,8191327264457543008388),(673,1540278906820091926),(677,9187451443338280116276),(678,12885721152),(679,1117016417076060224),(681,12986944724889436946449),(693,7637857366808617689224),(694,1013431976244813977),(699,4612235510914549817373),(701,959370087005102132),(713,314474552489432276285918814263),(715,117112150016204),(720,17614360282429496646496306924706144276),(722,900805697582309397),(730,1736788),(734,66498779274586697919266868),(739,1148555360443285681),(742,527425932572828993108897931316),(744,38388006895683750760792096),(746,999917878962077846),(754,1148554808673902644),(776,986407079945412756),(778,123709890871453),(780,123709488275639),(782,8322211925),(783,124826092304153396034289690),(784,566250962201025528246124754894071349321746),(785,139104865665236),(789,479135186984953884648568406876631385391108),(795,3800421130838347161625),(804,2398355975300804952081),(807,68010268680581851062206621),(808,38386863053417298511839264),(811,139103322218702),(812,1139532216055480524),(827,1135030266232430748),(831,41210449367516711768229467078165430325),(838,3925099952609621029030692009547774545323360284),(846,968374534258720808),(850,122609976590540),(858,2576175538225075449395465035399212),(861,106389051217826614836723729),(865,4259929638372809800673419578667973449609592876),(867,14647097636781151133702),(878,15436906723),(882,126035128835760413234176053),(887,38388006873149807692054560),(888,1139547610023633080),(890,616559429417592362816523763764),(891,689131016531509288),(898,11806479192864413949969),(899,886432171481282662989432143895),(900,9408960997608574853320),(902,4828281494279376103629624057510669823911395353),(903,9076766459352336187455),(911,1010197459362780702218998349890),(914,1646632),(920,9187491979583284314257),(927,1639370194458083372),(935,10268893316),(940,1648386740299874350),(946,2251609936497299083896645445173292),(947,1013428127551529110),(955,4612122919273859915805),(958,8377266582831528379438565226373161),(960,1927607717301207090),(974,631424381738385789956677410968),(978,63144820480370397701593152072028954656),(981,309514329740872973494287368224),(996,1121500773102043188),(1004,37783433354946639397535773),(1006,1013427027301343385),(1010,11363757346091440709661),(1018,4612235513113841410093),(1021,66497856775238581174181940),(1023,10330613552982870114321),(1026,140203706269886),(1027,31133566489222998286213145),(1030,8191210140627708854419),(1032,9408956488511255027847),(1033,1148524020133707828),(1035,1823994134176776196),(1036,3318039),(1037,1842008532686258180),(1039,15385147558008749203476),(1040,4612100396326377136148),(1041,1751958533056086060),(1042,41210449345230767934855319466225475625),(1043,3547445),(1044,38388006895682650913603616),(1045,16711352344),(1047,38388006841624609830469661),(1053,31133566403654604560670725),(1054,3481873),(1057,1769972931565568044),(1058,262462330902642123870004674578),(1060,28412966742131483441569812),(1062,123709689569484),(1063,65289853477475222736257169),(1064,139104060145843),(1067,3449113),(1069,3514649),(1070,3547417),(1073,3318043),(1074,14093884498193162969135),(1078,231),(1079,8215069165220513699564082417418244),(1080,1032472521240347729596321701894),(1083,3449129),(1084,3481897),(1085,1013423728363749521),(1086,4828284216538635942648966024136528921958227986),(1089,1783483730447679532),(1090,14352044320389790793794),(1091,1819512527466643500),(1092,1842030525603495980),(1093,1013430327178862752),(1094,38387453493361539474243616),(1095,1148541614467653789),(1098,14942340130748496445506),(1099,136354543165644),(1101,29319919505397767626555414),(1102,1787965337157812228),(1111,3547447),(1112,8052809885368284702762095335383058),(1114,29319919527919614054105110),(1117,15089999660526313381934),(1124,3547457),(1125,25692699239116721896062996),(1126,1148557009845133495),(1127,3252551),(1131,16711745636),(1134,38387896201692564689485856),(1136,14610298737421724516418),(1137,1148536114761842854),(1138,7563957790077264994440),(1141,96717644530288697423372305),(1143,10330469437794794242065),(1144,16980385985),(1146,8302039254647753506976),(1149,106115624304785),(1153,8043717261627418091656),(1158,65894131933361395673047185),(1159,1139534414273028249),(1161,1396163716931960851),(1162,15385147560759206051860),(1163,123709689569486),(1164,314473645684265489936201023517),(1168,3514721),(1171,846779546632224820),(1174,3449189),(1180,3449191),(1182,38386973855493776128262164),(1185,37782916814576383022219300),(1188,936844940499099784),(1192,123709488152729),(1194,15385039458423552778281),(1196,4665424676533369262663500282511401),(1198,40),(1200,56825601668094157741260933),(1201,38388006882169101574660118),(1203,7674624745370176069774),(1204,10330559509787341668357),(1209,5152261935697389953410177455005721),(1210,968391031362986036),(1216,13209409044479287631951),(1217,16644644966),(1226,37783433323410446352719904),(1232,3800421137435417001991),(1235,66497856856305024539598900),(1238,1013431972486324317),(1246,37783433282878050243330084),(1251,88515182559248),(1262,11806488200064071442464),(1264,14942245541958624911366),(1266,10330613552982870097937),(1269,1032508491654038715962998825001),(1270,1121520016703365172),(1272,9150566955790159380496),(1274,11806208971389616332832),(1275,15348082927576656674823),(1276,10330568516987066195975),(1278,119860794851473),(1279,32156604310670426799206251203684471897698089664544),(1282,1032507282617142320124358205481),(1286,9408960997608440389684),(1289,1013423726082072711),(1290,2031718),(1293,76472970819351584565690556),(1297,1121520015696404532),(1298,1013430876934512785),(1299,2031656),(1301,114859759342613973703311405),(1302,140202699489480),(1308,75566055071188231870718099),(1318,314474552489441271389002047513),(1323,2150175606465101724096830399414301),(1333,846777896961876020),(1339,564561108005449693760470720532),(1355,1148524020133584948),(1360,869298094457880628),(1370,1013431976714739913),(1382,6916611196730894402570426700242964),(1386,12618036870511105556559),(1389,1720444885033271358),(1390,1540282755446382614),(1391,314466089898014508338383159316),(1392,3416421),(1396,4612122914324513988633),(1398,3383639),(1399,3383607),(1400,1337624621243465764),(1402,3416445),(1403,37782916796576829731733536),(1404,37783433354953239219109920),(1405,37783433323428041827393568),(1407,1013430876934217873),(1408,140203706269907),(1410,1265563178176782358),(1411,11437373169107428777991),(1412,9335169517714041733273),(1413,38388006882169101775986713),(1414,9150274186628532019249),(1415,1540282755446104086),(1416,1130524467246309524),(1417,9335115471769868869780),(1419,139103322153113),(1423,3383679),(1425,140200014716980),(1427,7969952822025367101492),(1429,1117003218775326857),(1433,1531277205459083284),(1437,14563311640),(1438,959370085729984564),(1439,14563409944),(1441,7932928714642998607924),(1443,3468402264857574031380),(1448,29319919527919614859411478),(1449,17047691390),(1450,136903694680190),(1451,9408695258289840373905),(1453,38387896273767753061204000),(1455,8302007694811517321352),(1461,3416405),(1462,29319919527918515348176916),(1463,108210667235642776568061984),(1464,29319919527919614859722784),(1465,29319919527907518755242016),(1467,1720444885033271343),(1470,3449173),(1473,15237582622516415488022),(1475,1148541614735728785),(1477,2629943),(1478,18135842833758628912242693),(1483,51513264173823492832552645276297535510),(1485,37782658519626953905217568),(1487,1860020734655873062),(1488,1121520017038975136),(1490,1116976830227316788),(1492,262470492037476332793191841836),(1495,1012719580152844817852717539348),(1497,959370087072161844),(1499,11363649245956488470569),(1501,15385147558008749203492),(1502,314467903397401868480129982505),(1504,172881056634404904272801227475779668123673),(1505,38387453479834795660148768),(1507,3416373),(1512,11474338738489728098345),(1514,14563876950),(1519,3514709),(1520,8194885793540530675556662273974297),(1521,9187491979583754051737),(1522,8301994186211859808392),(1523,126035128835757662777286697),(1524,3383655),(1525,1720444883154198590),(1527,11806353092076122742801),(1528,7010483406423381401742),(1529,1139534415682797773),(1531,108211847827263496127111200),(1533,1139548159778988084),(1536,1130504672546816052),(1542,11363757335096324431892),(1543,1715930838569099332),(1545,37783433282875301464145940),(1546,4611978784842451255318),(1548,7969898747490334834833),(1549,1013431426489106632),(1550,1121498015665127448),(1552,11437553318590417354790),(1553,38388006873149807222194205),(1554,1616826354777866278),(1556,1860056471401119795),(1559,8782545832198088765692615363829798),(1560,1445724208050700348),(1564,3579078225696647258134),(1565,3449175),(1567,7969952822022145908869),(1568,38387896201690914952200230),(1572,11437445226701668032534),(1573,4686035998006323953693),(1574,37783433305411993916112928),(1575,37783433305410893599178784),(1576,1387141674270367780),(1577,32040223973969267557703684),(1578,4686035998006323896349),(1579,1121496923536261172),(1580,12618144956902162448454),(1584,38387896215219308503482400),(1585,519972560299795235629690440237428496515116),(1588,3514711),(1590,16711745600),(1592,1711437685778513980),(1595,29319919527907518889558048),(1596,1927609368179474524),(1597,4612235510912603635741),(1598,314474552821352054828417941533),(1601,37783433354935644885319712),(1606,1108007568621101203),(1608,3121493),(1609,37782068079683264107937804),(1610,84628386433217748785111057),(1615,8191210155471317213334),(1617,302206635342652659244911572934223169110024),(1619,945824577910268267328631742508),(1621,846777897297674292),(1622,1950092727203282982),(1626,38387896273771049448300582),(1627,38388006841633956350369812),(1628,37783433354950489835978772),(1629,14021128846212858519629),(1633,15385147558010427047996),(1639,7785350241959946649652),(1640,828760199582089268),(1641,11400659830442998251558),(1642,9076622327119615262772),(1643,25388807397082652290990086),(1644,1121499673590530100),(1646,869298094457880736),(1647,18740379517029239962648584),(1648,1148527866410352692),(1649,1265558230038773780),(1650,14647106643980540108804),(1651,12987070831176427241489),(1654,12987070831177568067609),(1655,1013428677710028960),(1657,309510702520422038815782387732),(1658,27808430166941764950343700),(1660,10330424401798990340103),(1662,9335025395928023670917),(1664,7969930299075065339973),(1668,15237402456538739040278),(1670,38388006873149807557795872),(1674,62870636653085369849487502),(1676,1878069769794920477),(1679,117110270566547),(1681,7969822190145161576581),(1683,16711843924),(1684,8080633274370245238932),(1687,122408425186410819356295234),(1688,3568500369119495685656052648375407914512433158),(1689,9076766458802043297844),(1692,19647332212727234408218646),(1694,12618036868861837647879),(1695,1117016417478811854),(1696,11806479192864883712025),(1697,1540282755445891091),(1703,136904298913976),(1707,19646815640837277326950417),(1708,14227914836),(1709,1121531562246709432),(1713,27808503967427209403219985),(1714,1117010917370028164),(1715,4685896367176019271718),(1716,900799093062967305),(1717,140204511600823),(1719,990910679572701236),(1721,1013431976446255264),(1722,16711598134),(1724,314470321470415540720478142508),(1728,7969952819276588228761),(1730,16913473660),(1731,93092785694959711948185629),(1732,38387195256937462955900969),(1736,1013428677844271264),(1737,4501446954581060010003),(1739,1013428677374484637),(1741,65289410679057909577621637),(1743,8191327264457543311495),(1744,1013431975439507609),(1745,28412966877232324765974536),(1747,1040432681274720431),(1748,1720444885033402462),(1749,999917878962077843),(1750,14056914436754229215254),(1751,940944446718709452740103675948),(1752,9408708773487305965734),(1753,314474552710815711071929016361),(1756,139105000005820),(1757,144296839109091881226960008858410225410052),(1758,7969952822025031721012),(1759,314467902954580923272155963421),(1762,7221270710536817952140875106910213),(1764,1753174),(1766,74356059178275094828277920),(1768,959367336950964276),(1770,4685968447310448222246),(1771,1135012671898640540),(1777,8302034753246343667857),(1780,1148557009710989502),(1781,8781650092015966797969),(1784,140204712829133),(1786,1393940871747516479141375800033539079272562696),(1790,4612100396326712680468),(1792,38388006895679900456771609),(1793,1013427028241260745),(1795,1720444885033402430),(1796,9297978754048064987190),(1798,1135017067729657917),(1799,4612122919274396745760),(1802,14647012062339038109700),(1803,1032478868691268590847188967502),(1804,936844940499099788),(1807,13208364209366676987945),(1815,118208037281844),(1818,16644644964),(1819,9076626847211917049908),(1820,160950945486661509220533534742),(1823,1117010918040322100),(1824,968384431072116881),(1825,1148541614534762641),(1826,98530332310453589293457414),(1827,8080633258976881049740),(1828,9335025395928627650612),(1832,567043036956522767729437548684),(1834,140204712501300),(1835,7674638256168252850309),(1836,11806479192864682352657),(1838,96718751479049957876768785),(1843,12544240884268098854917),(1844,68916741670850387210559620),(1845,8117540287063797243956),(1846,4624934147632914851794180778467380),(1852,3468379716619109343251),(1854,900801842580258840),(1855,62871559003799854209179781),(1857,255044968012293734397450125334),(1858,8117535783463565893684),(1862,12987070831176964505632),(1863,136903627317300),(1864,959351393092788276),(1865,208915598762076),(1866,990910129817329812),(1867,9187437916044307701812),(1868,8191210155471317213326),(1870,1711436584052072507),(1873,68010268698597898839072796),(1876,623989487689483388551901184148),(1878,8781663611061588770958),(1880,139102986281012),(1881,65289927187891973176582196),(1883,240188780772717484930513690649),(1884,32039854998555396720312336),(1885,869296436532379672),(1886,1148541614534811808),(1891,1148554809278374045),(1896,114859759342597481028755488),(1897,1878069770868924493),(1898,140200686092433),(1900,10330559509787811454981),(1902,1013431976714281105),(1904,262474421489161483201370275844),(1906,12987070831176628543513),(1908,10367642179909597126688),(1910,2064508),(1911,968378385771675814),(1918,963883583445459078),(1919,65289853400911828973822004),(1920,11806488233050628382752),(1921,108312969494662),(1923,122406949352292283289100309),(1924,10920927381589449711621),(1926,38388006895679900658098201),(1927,1265537886321950728),(1928,136903694671924),(1932,38388006841624609830600733),(1938,932341890627543180),(1940,314474552489409746191140593681),(1944,14130777953351474946080),(1945,11843381705806361255968),(1948,74961075566961964667256977),(1950,767575114309623100191906381828),(1951,972878684850626695),(1952,1445681871416770568),(1953,1013430875927609497),(1954,66796730625444760787353622),(1955,1148536666665304217),(1956,1531277205459083332),(1957,309514329740872988338164072470),(1960,1148536116775346377),(1970,139101174472756),(1972,67103057689934427164221585),(1978,1540353673946374166),(1980,15385147560757058314260),(1981,4612122917624860639254),(1982,11806713413031996661785),(1983,1013431976379097248),(1984,12617964804669589348377),(1995,140202632265903),(1996,1013431976714756297),(1999,38388006841624610300231709),(2001,140202833731774),(2008,17114456254),(2011,1878056574447427625),(2012,2039875),(2021,36875853429412795251048468),(2030,11806353092076256960529),(2033,8302034753246813757597),(2045,1139528917520589001),(2050,11806208975238779346969),(2051,8301958157414907936913),(2052,8302034753247350726816),(2068,7563957791726800871560),(2071,67),(2072,1117019166727536681),(2073,11806353092076257116189),(2077,68010047175511386971357332),(2080,136903493345433),(2083,8302007711856162185364),(2085,1148518522240155798),(2086,11806479192865823432736),(2087,65289853509024612403519621),(2089,15237433991081509568534),(2091,15053034108739421585474),(2094,21103705478202829551900480125868154935),(2096,38388006954232195318456352),(2097,15089819494550180372486),(2105,62266801009150399167463567),(2108,41210611658986026705897795244264685713),(2123,1148554809278390456),(2124,14093884498193632993367),(2128,1130524467044843668),(2130,15237573608719084118071),(2132,1013430876934627488),(2144,8301940153461960220805),(2147,900803498021822473),(2149,16711680064),(2152,1540278906014343187),(2155,28412966877236173258014740),(2159,693271812246240726328182636550),(2163,215421516141055859897210675204),(2169,2576128491667288936085707345477676),(2172,1116979029519540358),(2184,124833028351988749761298454),(2194,119687567288493311217205314),(2195,990909029500002437),(2200,309514329408786528776199782420),(2202,89767428043307229095829545),(2215,119688342114800850189107244),(2228,1441255788969967664),(2229,11363649245956354228265),(2230,1724914395572043824),(2233,1387177408666705956),(2234,14093884496543895789647),(2237,89464606292576719482421256),(2241,13134536697925339521029),(2243,14020088513050138288205),(2247,15089828501747556081668),(2250,14905541226988472623148),(2252,1612356293946564646),(2254,1612345298024652847),(2266,115465033918169381509677135),(2269,14020088513049668362285),(2276,119687567144357779625852969),(2277,14093884496544365289527),(2285,14610298719827592028177),(2298,65289115526649130328965268),(2314,855785096552431751),(2315,14905446628856175190060),(2318,123709958094993),(2319,17114579119),(2321,1603340847884836900),(2332,88520953921552),(2336,172884213794315999365151217887529065201710),(2346,15385048483766427336781),(2356,136351724003460),(2359,1116978479696093205),(2387,101553347880813606199631905),(2390,2535563671855448907461402672087084),(2392,1117016417277452492),(2414,6493961058811382956168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755836 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x864322877716e1 0xc9413285208087 0x2dcc3d5891d05fa 0x101431e83a518ee) (w 0x1edc63d404d8c3a 0x23644a8ba9242e 0x8b479f80370349 0x3bc1958997011e)) (q (w 0x11f44ec8a27054a 0x17e451f834d000a 0x2a1c38d8ab70012 0x366c15287248153) (w 0x4bc112867f076e 0x17e4002847d0152 0x3d22054c009150e 0xb044b5851716fa))) (q (q (w 0x124436084470f4a 0x18f4460891d209a 0x1a0433e861d080a 0x330c37282ac817b) (w 0x37f408b840515ea 0x2f41d240c58c7a 0x2b1453880c5123a 0x18740028a3f069a)) (q (w 0xc55180a91532 0x56c22f802a817b 0x160c04780e30676 0x172462484de8057) (w 0x41e4831814511b6 0x1a0401582a5160e 0x11f43598a710cf6 0x37f407b8589004e)))) (q (q (q (w 0x188c088863d044a 0x2f411089970012 0x18740628901114e 0x28fc1a680a91532) (w 0x140018aa3150e 0x27c4353802a819b 0x2b740a2819b054a 0x23c0628901019a)) (q (w 0x89405e8221132e 0x18f46fe811101ee 0x2a454c86230c3a 0x11f40048a3f069a) (w 0xc5518005004e 0x12c06f402b950e 0x12e0b1822d033a 0x449c82786771df9))) (q (q (w 0x12a054c5830bf2 0x265c18e808f0b06 0x2eec46087050922 0x276410c84030c8a) (w 0x99400280090bf2 0x2a1c38d8ab7144e 0x9c01588cd159e 0x2a1c00485a3007a)) (q (w 0x1de4062403d8056 0x2fbc4608be71c2e 0x19f434080ad132e 0x101431e80090cf6) (w 0x187451383db13b2 0x2a8c002803d1532 0xac01384770006 0xd040b885c68097))))) (q (q (q (q (w 0x265c04789031292 0x7f4025804d0442 0x11dc0b18225062e 0xac3d08a870012) (w 0x289c1ed89d9004e 0x1401e8a990c3a 0x1b3a002c0031546 0xec44b8e472562)) (q (w 0x199411e85f5099e 0x812013c12f0fba 0x15b2015c1d10182 0x17d41248cef112e) (w 0xee00480051556 0xf61688497193d 0x5a2015c02b21f1 0x2fc4028404b8d42))) (q (q (w 0xec423191f520e6 0x361c55b405182c6 0x4ac1db802a815b 0x2f610a8c7c8057) (w 0x2f7c2d686e11c69 0x1f943ec8fcb1142 0x2a643168589022a 0x2f452c803b1e86)) (q (w 0x2a8c5438ac5069a 0x1ecc4ec8411132e 0x2aac1188b09159e 0x2b440018009000a) (w 0x18b461887048077 0x17fc6d086cf14b2 0x2b416e40bd8afe 0x2f1c68c8a990e36)))) (q (q (q (w 0xcac10a84911182 0x225c34f805114b2 0x1ecc01d8a3f017a 0x8c45848acf0822) (w 0x2a1c2ff8a270006 0x2b440028aab0012 0x203201dc9d9132e 0x6742448b2b088a)) (q (w 0x28fc4b881631192 0x10140408c710056 0x296431680b70656 0x17fc5138da11d46) (w 0x2b3c11e81c10afe 0x2a1c0028aab121e 0x365c44b402b8012 0x265c56885ff0056))) (q (q (w 0x14555803b0afe 0x225a015c009150e 0x368451282450a6e 0xee04785810bfe) (w 0x6946df80371531 0x296415282bd1e7e 0x2b442ff8a270076 0x2c245678a87011e)) (q (w 0x14555802b048e 0x276451f80030012 0x304c1328e34806f 0x67407b87b30c5a) (w 0x2c24567841102c6 0xc51389d915a2 0x2a1c2ff808f006e 0x14555802b048e)))))) (q (q (q (q (q (w 0x16042ff86d70012 0x2aac0158247150e 0x69201bc009000a 0x43e2028cf3f21f2) (w 0xfb40ce80b70132 0xec02882a502c6 0x23c2c085ff144e 0x2aac0158247150e)) (q (w 0x130401b8009000a 0x145558009150e 0x268208d26800b 0x2ac2015c2631719) (w 0x2b0c281871b006a 0x14388902f157a 0x26d40728a54806f 0x297407289ba8077))) (q (q (w 0x26638d8ab880a3 0x31dc5b9814d032d 0x3067a08704815b 0x1412062c68d0d79) (w 0x247449b833317ee 0x28c4d440cd90aa 0x38e0798aa68147 0xd341458cd31819)) (q (w 0x3be155800481cb 0x3ce00280030059 0x2bb45c183df20a5 0x28b46f440f58d06) (w 0x45d416040ff888a 0x31a4464897b0922 0x3b8444d85cb1212 0x1ecc06c810b01f6)))) (q (q (q (w 0x101441486411c1e 0x2a0c3418a4d0892 0x35cc00840d994be 0x17cc677888b11ea) (w 0x14ba085c20d01f7 0x11c400241118de2 0x2a2c38d8aba822b 0x35c4038d74823f)) (q (w 0x454077800501e6 0x49e11580fa8247 0x12095c7190009 0xac056412f857e) (w 0x100c0738e791782 0x29fa056c683043e 0x39e00287210256 0x141412f875307d1))) (q (q (w 0x463c40b88871dc2 0x53422784490c82 0x20a4707802b0292 0x2a2420280d9149a) (w 0x188206cc683043e 0x18c338848707c6 0x1c8407389cb04ca 0x1a0c10f8115000a)) (q (w 0x3cc077812f015a 0x18c39080d880c7 0x3cc08a80ef000a 0x3edc5364063825e) (w 0x297c255871b1202 0x2b42108062815b 0x18e00280f301de 0x12544c5823501f5))))) (q (q (q (q (w 0x286c1f989eb1182 0x1c643d6866314fe 0x3bc088872114fa 0x2b6031812f000a) (w 0x52440f88c11a61 0x101408380b30c9a 0xc9400340b393f2 0x209c4ee84911a62)) (q (w 0x2cc0c489711192 0x59c4fc83330a0a 0x101401586870d12 0x242469e8816800f) (w 0x121c46e887d232a 0x1ecc202802b000e 0x1b0c39d9222800f 0x2fa458f892d22e6))) (q (q (w 0x25c44b2896b104e 0x101434386890312 0x1ecc36c87f504ca 0x36607d8a7c8167) (w 0x120c8ca8f09102d 0x25dc1468d4315b6 0x17dc50288751202 0x83410880b301b2)) (q (w 0x3cc20285a3000e 0x3bc09787f504ca 0x1ecc08a80d70db2 0x1403180ad1b0a) (w 0x361406b8fb904a6 0x14077812f015a 0x103c41188e8800f 0x2ba428d856507fa)))) (q (q (q (w 0x2db410e87550ea6 0x18f44b987b31972 0x18742c4810f05ce 0x1145298a451496) (w 0x1c3f687110006 0x1400680f30d06 0x87c0268d26808b 0x3bc0028683008a)) (q (w 0x12022c00701e6 0x2bfa026c0071a4e 0x27544c880638bfa 0x1438880e31502) (w 0x162465b8047000e 0x1014410862d084a 0x13430e810f025e 0x22a003c0ef01e6))) (q (q (w 0x11e344875309b2 0x209c16989711b5d 0x98c23083770302 0x1cfa045c405003a) (w 0x463c46580f104be 0x2504282858918a6 0x208431a8647110a 0x2b630e810f080a)) (q (w 0x21e42e2917b1b51 0x226444f8aed163e 0x98c04583770cf6 0x27444c680ad00e2) (w 0x25042d08425196e 0x1ecc0238647110a 0x101441086350b12 0x8345d0861d021e))))))) (q (q (q (q (q (q (w 0x142d0802311ae 0x18d431680450246 0x3bc08784051042 0x1ecc0978007008e) (w 0x3cc02685890c3a 0x275c0318992800f 0x1cc2011ca831552 0x297c5348987138e)) (q (w 0x20843168023000e 0x3bc0028cb7084a 0x10140878589008a 0x4bc079804d0c3a) (w 0x8e7288010800f 0x116002800716a5 0x52c7bc891d19d9 0x297c541821f020e))) (q (q (w 0x18e33e8e0e809b 0x255418c86810951 0x1c6453f80cd10e2 0x145452f8a8308e2) (w 0x2a24202806301de 0x11dc7d880111be2 0x48c022872103fe 0x3cc097821f000a)) (q (w 0x12fc0118a768117 0x35a446a857d014e 0x22c6fa83d5175e 0xac02689cb00b6) (w 0x14546f88a89080a 0x11dc0ff8fb10022 0x87c23880ef01e6 0x1c8452f8a83025e)))) (q (q (q (w 0x349c0028123008a 0x35a41f84023800a 0x3ec76382351396 0x14390812f01de) (w 0x35c5a9872114fa 0x349c0118005000e 0x168446b4007800a 0x1c445408a8314be)) (q (w 0x101408780ef000a 0x1c09780f30c3a 0x3142003c0050e42 0x8e1a6837319ae) (w 0x22643188b1f18c5 0x250c8b589bd0e76 0xc6e48683205e 0xae13287b3080a))) (q (q (w 0x316435a8be71201 0x1fd4015877f069e 0xc6e4902f0db2 0x1d4c3aa87b3080a) (w 0x13673481d8808b 0xc6e4868316a5 0x1c415408b800a 0x1c8405140ad800a)) (q (w 0xdc21789d48167 0x143888a811582 0x19c44e94037800e 0x8c1f98db90fce) (w 0x1ec45e388bf013a 0x31040a888a715de 0x11342568c2109b6 0x37241a6811f177a))))) (q (q (q (q (w 0x3bc1458003000e 0x121433880848047 0x1b7c6c480c30042 0x4bc01b802316a6) (w 0x3bc04580ad000a 0x276c42789988047 0x12b401a832b028a 0x2b4c56480991b12)) (q (w 0x4bc01b80231512 0x22c0018dc9205e 0x1c59d80ef015a 0x2b40048d748047) (w 0x3392004c0050046 0x2bc197809100de 0x70c16d82b307fa 0x44d4012802104ca))) (q (q (w 0x1442a6828b1b12 0x3724817803b0a06 0x140068003000e 0x1c4402a8ac28043) (w 0x21d46e24023800a 0x30bc50282891266 0x47c1328025976e 0x8c1458db31596)) (q (w 0xc6e48021080a 0x863e580071676 0x20641a88155161d 0x1148ca802b09b6) (w 0x14246d48adb22ea 0x101434187b30fea 0x1b6400180071b92 0x24044bb8b5304a6)))) (q (q (q (w 0x11c406b8a051182 0x2401080b3080a 0x3bc0038b3b000a 0x37c407f80be8013) (w 0x92010ca330f7e 0xa2c0108a89080a 0x29fc1dc82651466 0x11c45248a831352)) (q (w 0x1e5438c872116aa 0xc6e480090fda 0x1c59d8005001a 0x260028d2701de) (w 0x14056823101f5 0x1469380090a62 0x2f8c85489168013 0x180436886930c02))) (q (q (w 0x8f475e8615047a 0x1af495386b88043 0x148a011c8ed224a 0x12ec39d8f491922) (w 0x94c01140258c3a 0x11c456a89f70d8e 0x1b946fe8901123a 0x4bc01280ef04ca)) (q (w 0x14298863d01ce 0x242c4861d205e 0x46a011c0031b92 0x268408181170c8e) (w 0xaac1a680e50102 0x4bc2c48047000a 0x3724004861d0f66 0x411a003c003000e)))))) (q (q (q (q (q (w 0x1c6453f85a101ee 0x2a2c0038a330772 0xaac300902f1506 0x10140118005015a) (w 0x3724004861d025e 0x1439081150006 0x863008020800f 0x2a0c53f82f10b41)) (q (w 0x4bc20282ab205e 0xc6e480090c3a 0x1c01081150e32 0x130400280ad0046) (w 0xe0568023000e 0x162ef86630379 0x1962003c5791099 0x187453c40098cda))) (q (q (w 0x39fc0ec402194f6 0x9605a81d88047 0x8cc1a382510045 0xae35586a48047) (w 0xc32011c5830045 0x350c0d440358c82 0x19f42c787b50c3e 0x260435f403795da)) (q (w 0x7c4008403b8d02 0xb7403b8b110b2e 0x2272022c6650be2 0x8ac02240478292) (w 0x1460258a32808b 0x5dc3d3864f0155 0x7dc6d581d880ab 0x2426583310d56)))) (q (q (q (w 0x178474a85bb0cb6 0x1e9c055406f8b2a 0xd8414d407782ee 0xee01d8ba88103) (w 0x1a8475e8c1b0da1 0x22e2fa8231010b 0x2c2037cffb00dd 0x15c44b3839508aa)) (q (w 0x1e40ec40918176 0x2760b58cd48133 0x152a055c0031d1d 0x2962056c0030bf6) (w 0x1e441c040afa196 0xc09d84351c92 0x2ce38c828e8163 0x2d6001813b0819))) (q (q (w 0x2a0453e80d51465 0x30e00184c6817f 0x27f2066c00309e1 0x76403c84e711ca) (w 0xd94007874f019a 0xc1078225026a 0x356577838c801f 0x36600183bb0705)) (q (w 0x244c86885431c89 0x40bc467889d0b22 0x4d404e40e3829e 0x131a04ec0030f4e) (w 0x16a072c003074e 0x16547358e2f00a6 0x48e414940538006 0x4ec00189a90786))))) (q (q (q (q (w 0xc79485a30382 0x39c62a89ca81cf 0xc3328e6a81cf 0xe4c5c5900481df) (w 0x53c14589cb1c1a 0x3ce577911081e3 0x4b41128e2f02b1 0x3fe00181650bda)) (q (w 0x122c45f8779173d 0x40e10c840b18f6 0x41e30e863d0b25 0x139a087c8910659) (w 0x2f82088c003044e 0x21bc74e8ed1242e 0x232442e8af519f2 0x87c492891d031e))) (q (q (w 0xb8c0be8c78822b 0x3804036893d08a6 0x1ecc3f68ac5029e 0x41c051406d8006) (w 0xc20f89268147 0x113c4228780822f 0x3f40be84090dfa 0x20a410085d120c2)) (q (w 0x87c3d9868304b6 0xb208dc0030b12 0x21c0ec402d8c3a 0x36b4749407d80fa) (w 0xa2c0a783570e56 0xc21840878c7a 0x48e001837a823f 0x9ca095c00306fd)))) (q (q (q (w 0xc1be412f8006 0x4e600183a68267 0x4ea0a0c0030701 0xc090413b8006) (w 0x4a600181288243 0xde2098c0030261 0xc09e41438006 0x52e001835c827b)) (q (w 0xd6a0a8c00306b1 0xc7b241538006 0x56e001843482ab 0x32aa0afc0031749) (w 0xc66c41678006 0x5be00187c882d3 0x30720b8c0031c6d 0xc0d741798006))) (q (q (w 0x5fe0018c5682fb 0x204a0c4c003036d 0xc591418f8006 0x64e0018dbc8323) (w 0x77a0cbc00319a1 0xc71f41a58006 0x6a60018e2e834f 0x90a0d5c0031ca9)) (q (w 0xc55041ad8006 0x6d60018e6c835f 0x7320dbc003049d 0xc14241b98006) (w 0x6f60018b268377 0x208ec0030239 0xc14340018006 0x71600184ae8387)))))))) (q (q (q (q (q (q (q (w 0x29aa0e4c0030635 0xc74241cb8006 0x73e0018bfa839b 0x25d20e8c0031d21) (w 0xc74b41d38006 0x75e001836483ab 0x4620efc0031d61 0xc87341198006)) (q (w 0x7c60018eb283c7 0x33820f9c0030571 0xc75d41f58006 0x7fe001838a83ef) (w 0x26a100c00307a1 0xc0e3409b8006 0x80e0018374838f 0x35ba102c0031e21))) (q (q (w 0xc2e642078006 0x84600189ec8417 0x2a5a10bc0031765 0xc73e421b8006) (w 0x8be001842c8447 0x2d0a11dc0031445 0xc600423d8006 0x90e00183ee847f)) (q (w 0x3742122c0031dfd 0xc66742478006 0x93e0018b3c8493 0x95a129c0030575) (w 0xc17042558006 0x966001844084af 0x49212fc00306cd 0xc1d541258006)))) (q (q (q (w 0x99600183ac84c7 0xf0a134c0030615 0xc23c426b8006 0x4b6001812c84db) (w 0x109a09ac0030269 0xc00b42738006 0x4de0018136802f 0x1fea017c003005d)) (q (w 0xc1de42798006 0x9fe00183c084fb 0x3aa142c0030775 0xc13840eb8006) (w 0x78600181e084e3 0x283200dc0030035 0xc1d442878006 0x9be001826e8513))) (q (q (w 0x1792146c0030de9 0xc699428f8006 0xa4e001857a8523 0x57214ac00306dd) (w 0xc044415d8006 0xa6e00185bc8113 0xe42152c0030d39 0xc4d342a78006)) (q (w 0xab600185108553 0x353a001c00308ad 0x1e54134426b84d6 0x674104809884d3) (w 0xa2c06a4099825a 0x276406d882e81ab 0x4de09b81d88413 0x1e72100d21f0401))))) (q (q (q (q (w 0xace2228fa3016e 0x161447d802f2439 0xade1398132805f 0xae64d4823b150d) (w 0x32d43bc8c252331 0xaf638380f28577 0xb064db82111349 0x76215ecbe90579)) (q (w 0xb431142cb8296 0x4c408042d79dda 0x8d400a417582ea 0x1cc78788ee802b) (w 0xb7e7cf89d885b7 0x4b4170ccb713b1 0x18f408d42e381ee 0xb8693782e085cb))) (q (q (w 0x2962173cdd70541 0x2a8a175c9b704fa 0x178429c42ed834e 0x178402942f183a6) (w 0xac178405383a6 0xae0378ffb0252 0xac4ec8c4b159d 0x28fc2268a8700a6)) (q (w 0x2aac52c8aa31532 0x85c0e581d88057 0x1be0e5827a80a7 0x85e094813d03b1) (w 0xbc609e82710255 0x35940ec812902e1 0x414482a505e2 0x1e9c54c809d136e)))) (q (q (q (w 0x2a8c059802b02a2 0x4b40ac402b9556 0x4a62f681650352 0x2cc0a9806f022d) (w 0x2094090802480df 0x23c720858301be 0x397418e8997045a 0x17b451f844d091e)) (q (w 0x13c614402582ca 0x2bbc06a8c2109ae 0x2afc1458025117e 0x2aac51f844d0e26) (w 0x2762012c9b70e4a 0x9410682190252 0x965438aab136e 0x2dac42b89210211))) (q (q (w 0x13e46088c3118e 0x9406fc001144d 0x9652c80b31556 0x684090813103b1) (w 0xa240b585ed0126 0x166c0df4093854a 0x177402c82c9032a 0x59c0ec827b0baa)) (q (w 0x5c40d281310486 0x98c148823d02ba 0xe5202cc0b30f4e 0x6a41cf81d9025e) (w 0xa243d3815102ee 0x24c5434109854a 0x2cac0d04093936e 0x92423d8a8717aa)))))) (q (q (q (q (q (w 0xc0b58263025a 0x45e3d389b70522 0x5c433d80f715bd 0x5ac1318eed00b2) (w 0x312c3d38003088a 0x24c08b89d90c7e 0x1e9c4db8003088a 0xe3f68a590036)) (q (w 0x1663d381510e1d 0x219469780cb021d 0x23044bb851d091a 0x102c48a8c93189e) (w 0x22455f8acf0f66 0x8f41ca829905a6 0x1641f28177073e 0x4244ec926f0c7e))) (q (q (w 0xc0bd80010512 0x29645388aab0036 0x940a887a708a2 0xe55180b30056) (w 0x960aa83430529 0x9ea015c13b056d 0x5140b840898082 0x2144091409381ee)) (q (w 0x940a3826f0e92 0x4da012c155050a 0x37c55540cb824a 0x2cc001827d136e) (w 0x4ca06fc2ab0007 0x11141f981c50196 0x5443d98c61189a 0x43e39080028213)))) (q (q (q (w 0x43c00080ab1351 0x37e05980df0006 0x51426b8bd10725 0x43e14585d70ba6) (w 0xe00180df0a5d 0xaec328873b0961 0x1ecc2058c831a1a 0x375206fc28b089a)) (q (w 0xc6e441178516 0x48627181d88007 0x4a614482972429 0x46a097c79b1465) (w 0x28f451a8a3b0746 0xb94548411b8f96 0x4de0598ab31562 0x18f412d809316a1))) (q (q (w 0x9ea049c6830b12 0x33f405a80b10e92 0x32b449241598166 0x295c63086bd0ef2) (w 0x19443aa8753080e 0x113414581171ace 0x5644ec8a150432 0x22208bcac50bf2)) (q (w 0x2d405885bf0e92 0x2a1a044c0b30ce2 0x2c60018683022e 0x2d62c381451e89) (w 0x45e1c482c3224e 0x16fc0c980b50341 0x2cc37d9030816b 0x5646d38abe82b3))))) (q (q (q (q (w 0x65c0d2827b022e 0x98c00d8293048e 0x57c0588a3f02a2 0x40bc7768a59136e) (w 0xc30e895d0d06 0x22c447040b18166 0x87c28c861d018a 0x2dcc22491c8818b)) (q (w 0x6945e082f918ee 0x45e10f868307e6 0x1f9c85084f91621 0x101c5e08b7282b3) (w 0x57610f8683064a 0x1a0c1e7811702b1 0x453a0acca71158a 0x59e63b888d07ee))) (q (q (w 0xf3c10f81590c5a 0x29c4562815d0d06 0x113c224888282b3 0xf3c0ae815902ef) (w 0x29c434181f313b2 0xc7c5e14159958a 0x18cc1fb8d791106 0x87c34186431782)) (q (w 0x57410f868302ce 0x27641e7815d02ee 0x29c434181590276 0x1eec48c4159958a) (w 0x24845f580c482cf 0x231c7998b1f10ae 0x220c4ee88bf1186 0x87c3418e7902ce)))) (q (q (q (w 0xf3c0ae817702ba 0x3165628a710d06 0x56600181591305 0x4ec0ac860d0111) (w 0x170456780c513b2 0x2c452c800302f6 0xc30e8a9912ba 0x33459d80988113)) (q (w 0x265c4b18239028a 0x26dc0af8f29089a 0x1a0c2bb89d90b46 0x1e1411740b18f66) (w 0x20a400580410416 0x91c0cb833d04f6 0x28fc0a8801b04c6 0xc4db815f0162))) (q (q (w 0x257452c80b30b46 0x437c376400b8112 0x22742e280710ef6 0x350c35f853d04ba) (w 0x2ea40a0888313f2 0x21745708c3b1242 0x18c41f983f90fa2 0x25f44bb897912f6)) (q (w 0x168c56d85d111ba 0x87c4ca868315f6 0xdc48d40418f66 0x1a0c6bc86b50d7a) (w 0x226c00e8046806f 0x15142a081d913f2 0x2afc653829f1dd2 0x2bec5389099006e))))))) (q (q (q (q (q (q (w 0x28fc0a8821f132a 0x1a0c55b85771e1a 0x2afa01bc0b30f66 0x2fdc4cb81d909d2) (w 0x205c01a855f003a 0x27e46a186bd0d7e 0x217461d89391242 0xdc4be897912f6)) (q (w 0x220c44488631a3e 0x1042228449232a 0x87c4ca8ac514e2 0x4ec7868a3f02a2) (w 0x1a0c55b857713b2 0x2dda01ac0b30f66 0xd454340379e62 0xc341821f006e))) (q (q (w 0x2244ae800b14b2 0x9dc59586048017 0x58c124819f0336 0x28fc4ec8263044a) (w 0x162408382e30aee 0x1a0c2e08a99136e 0x465201ac7b30006 0x96c5a885d11e0e)) (q (w 0x87c2c4863d1736 0x29c45628ab71532 0x2240058a59006a 0x2cc4ae80030d06) (w 0xd60cb827a8017 0x2c39080ad1351 0xc1c280be8083 0x39e444e8116808f)))) (q (q (q (w 0x2a0454189cb0632 0x7410f868314be 0x5fc0cb813304f6 0x2cc13281510e22) (w 0x23741f98168803b 0x77c22287b104f6 0x16c42d981c50f26 0x74102813d042e)) (q (w 0x7cc51981510f36 0x87c38886dd0d06 0x1c840238a890166 0x1c444ae80030082) (w 0x7600590cb0016 0xa020c7210015 0x91405a404781ce 0x91c21f828d1e06))) (q (q (w 0x6e451981510036 0x26a405985fb026a 0x1a0c020804702f2 0x74005895d0006) (w 0x1c67868a32808f 0x1ecc34185771395 0xc4496e898a8113 0x1ec222839d0612)) (q (w 0x51446e80390066 0x65c0b883f304f6 0x4ec0ea81c30266 0x5443cd82650112) (w 0x11c10f872100e2 0x2c4ae80030d06 0x432c059801d0f66 0x1c84010401d8016))))) (q (q (q (q (w 0x3c0401d40338b82 0x232461d89391242 0xf744be897912f6 0x35644e681090c62) (w 0x9940498a9514c6 0x2bec4ca80370f36 0x87c08d8577026e 0x1c4400186831e1a)) (q (w 0x6c049403b8f66 0x28c0978a3302f2 0xcc01d804114f2 0x74005895d0006) (w 0x9ec01c8e18803b 0x5fc099819702fa 0xce059826502a2 0x2e005801d057d))) (q (q (w 0x18aa00ec025159d 0x39e461c8849020a 0x18dc48d8213029e 0x276455f828b01ea) (w 0x1a0c567845d158a 0x1c4c13e89b7029e 0x55412981ae804b 0x9451f8139159e)) (q (w 0x2a1c001800b003a 0x9613e89b6803b 0x22d41ec84130ec9 0x3d2c57d85d116b6) (w 0x1a0c10986451872 0x1e44063403b8f66 0xac138860d0083 0x276406c813b0e4a)))) (q (q (q (w 0x53c5628ab70076 0x9f42e0902f004a 0x2c142801d0006 0x9c402040478166) (w 0xa1406c813b0056 0x1114094402b8166 0x191417885d103b2 0x28fc4ec81510426)) (q (w 0x1c9430681b90056 0x17041428047004a 0xc005827d0d06 0x2a015c0b3003a) (w 0x417457c4041804a 0x1a0c57d8f7b1052 0x214a023d02f0f66 0x265c55f8c9501ea))) (q (q (w 0x53c0f0802310da 0x9ea038c2730452 0x3c941278d150142 0x265c1a380230176) (w 0x16c29d8047043a 0x258c0fe80710c5a 0x9cc1148d290d06 0x2adc01d89d90276)) (q (w 0x2cc817814f158a 0xc0058041150e 0xc12011c02b003a 0x2d6c2e883d90826) (w 0x276410986451052 0x945628a3f04b2 0x1a0c00e87b30046 0x76001800b08fa)))))) (q (q (q (q (q (w 0x74001861d1531 0xec31e806c8047 0x40bc5628ab71532 0xa72015c0b3029e) (w 0xee4ec926f0426 0xd0c168833f00dd 0xec139822919ba 0xac51f8a990272)) (q (w 0x1a0c00e8023004a 0x2c13e847d0006 0x9ea001c00b001a 0xc298400b92c2) (w 0x7632692408007 0x53c67c824b01c5 0x9619582da8047 0x112015c0d700cd))) (q (q (w 0x348c37b403b8276 0x8c40b281f10346 0x10600185eb04fe 0xc776826b02ad) (w 0x2dc8048010808b 0xcac0248abf0306 0x67404c8065132e 0x17ac09684c90352)) (q (w 0x594118869b0156 0x31a023c95109ae 0x165401f819d187e 0x2cc2f58a9902be) (w 0x3540ba8abe8093 0xcac638899712ca 0x102c0248f190c96 0x254426b804713b2)))) (q (q (q (w 0x2ac34d823102ca 0xac02280030bd6 0x40ea020c44d0082 0x16454c82df025a) (w 0x6c04e816b04c6 0x2ac00185eb147e 0x42020c0450082 0x13cc33581b70a56)) (q (w 0xcac65140458e42 0x6411a897f218e 0x26cc14587210d36 0xaac10289a30e22) (w 0x8144d1844d0bd2 0x372402089b70bd2 0x2962020c02b0006 0x3724160827d0156))) (q (q (w 0x1da020c0030082 0x9ec091404797e6 0x1143c683490396 0xe140ad80eb039e) (w 0xb3a022c0b311e2 0x72c0f481a50ec6 0x3b404f8767064e 0x1a6c7cc8bf30cae)) (q (w 0x179c2bf83491b22 0x3bb447883850e42 0x262c14580248093 0x8d40bd85a51502) (w 0x29e454387110032 0x114024869b000a 0x3bb4020817b12ba 0x3bb447880af0006))))) (q (q (q (q (w 0x1a6c02340058006 0x3bb439085e7147e 0x1161028a32804b 0xc0128a870bd2) (w 0x3dfa002cdc9000a 0x5ec104869b0456 0x153c001803f1532 0x28ac5cb40258006)) (q (w 0x2324457885d15ea 0x2a1a01fc97d12ee 0x960028041004a 0x2a0c4e580df1501) (w 0xac00186b318da 0x8341158711205e 0x1c84155869b0032 0x960028003004a))) (q (q (w 0x8ac34d85e700a9 0x10651f8003150e 0x2a1c4cb87130029 0x3bbc14488c90e0a) (w 0x31c4222805912e2 0x2764205864b0dde 0x296454c801b0082 0x28fc0d381510c32)) (q (w 0x28d200ac0030d36 0x1f5c316864b08ce 0x261438288c115ea 0x8d45178e091386) (w 0xaac00c82050456 0x1a6c00a82110bd2 0x1ecc3e58003004a 0x1cec8c34005800a)))) (q (q (q (w 0x160028dc8802b 0x963118061150d 0x3434641801d11b9 0x276406d840b182a) (w 0x11345388ac5000a 0x381a00ec02b0f66 0x2c7c68483930dfe 0x1e440da404195de)) (q (w 0x111479e8146808f 0x4d45af4049805e 0xbbc13d40558bea 0x4ec0f282a90282) (w 0x2c5c31140598166 0x15aa036c5c10006 0x2f418e8997011e 0x2764316840b1846))) (q (q (w 0xec21b88970022 0x1ecc13e8a5904ae 0xc118825f026a 0x2b6c1f9916c80e3) (w 0x2f9433d8059161a 0x14a40ec86cf0f22 0x19943ee80ef076e 0x8c413e8a59004e)) (q (w 0x2cc00185f50372 0x15424083b6804f 0x265c638807f0c5a 0x23744bb821515ea) (w 0x4d43d9800315b6 0x15613e8a590816 0x1344cb80bb1cad 0x308c509831d0656))))))))) (q (q (q (q (q (q (q (q (w 0x19ec367862d1a7e 0x9c4ec800700aa 0x97c11880710372 0x3bb400185f5026a) (w 0x11340028a2700da 0x2cc4db827d14b2 0xcac8b481e0804f 0x30640ce89971656)) (q (w 0x3a8c44b8415076e 0x4b4118827d14b2 0x35e2026c57f13b2 0x1ecc00a91bb1d3a) (w 0x3542e18040802b 0x21b455f801512ca 0x19ec3438ea30c5a 0x29c401587f72396))) (q (q (w 0x11340368eed0f66 0x2a644db827d14b2 0x145138a3f004e 0x560018a870afe) (w 0x16a425e81e306a9 0x28ac026862d0b4e 0x23244578b6b15ea 0x2cfc00a897d12ee)) (q (w 0x170400186b3150e 0xac3d98a71158a 0x2964226806d1dda 0x2a642c489b704fa) (w 0x145138a3f004e 0x13d426a84fe802b 0x14dc33c86250e26 0x23c6f180e10ad6)))) (q (q (q (w 0x8c43598a87167e 0x19ec0598585136e 0x25944cb8b1f0fee 0x3c64638831d0656) (w 0x540e0840b0c96 0x28fc22680271532 0x3bb43d985c10006 0x29640028a2700da)) (q (w 0xae200ac9b704fa 0xc4db8015038e 0x7418f8e38802b 0x70a00ec44d01b6) (w 0x9e059817d008e 0x29c269827b0535 0xb3405c8e1908b2 0x265c2c28027058e))) (q (q (w 0xec332813b0c92 0x28e2013c0b30456 0x47c803827b047e 0x3ce409281e10362) (w 0x2cc05b822b2182 0xd040be806e8083 0x37ac020833705e6 0x472c4cb867b0ea2)) (q (w 0xfc3248b0b09ae 0x2a6454383870afe 0x2b3c3d9801d004e 0x11f42268349004a) (w 0x2b1451385c10006 0x5451f814f02f6 0x4fc543401d800a 0xc00e8a59046e))))) (q (q (q (q (w 0xe4c1458982804b 0x53c56e8909115e 0x49547338ee0804f 0x364c1c988a716d6) (w 0x53c36c86370516 0x18b44c1803f8b12 0x9c33d86871fc6 0x545628a27000a)) (q (w 0x23c456787b3147e 0x2a64015801d14b2 0x9e001857f004a 0x2e059800b0281) (w 0x19ec01e80571d31 0x2c07b80cb1b46 0xcfc03981530366 0x23ec251899705a2))) (q (q (w 0x2e13982370186 0x2c2228027150d 0x296451f814f144e 0x9454c8003003a) (w 0x122013c015000a 0x21744cb867b12d2 0x23f46b18b47115e 0x276493781fb0c96)) (q (w 0x2b3c0128a99004e 0x53c00e8a5911e2 0x289c0028003147e 0x7600a817b158a) (w 0x9605980350255 0x1fcc2a0854901a5 0x18e4326850521e6 0x2c7c57a883d0fae)))) (q (q (q (w 0x1c1445f88c1118a 0x102c3d980730656 0x1e1402f40279112 0x130c70184ff042e) (w 0x81c02e807d05ba 0x3df472b403582a2 0x21ec4b892691192 0x18b469f8c710176)) (q (w 0x9c4cb8235006a 0xd6222844f0892 0x230c82b80dd11c1 0x122c34486870e76) (w 0x1446e8c830dde 0xf6205802b0f66 0x1ecc2058995006a 0xec03089d9159e))) (q (q (w 0x1704015857f0be2 0x29c45628a27000a 0x39452c801b002a 0xd6543801d0006) (w 0xf2c56d91b50e3d 0x230440d8aed163e 0x43407e814d117e 0xcac2218649091e)) (q (w 0xee30e87b30b12 0x220c76c89f900e9 0x25e41fc885d1876 0xdc56d88dd12fa) (w 0x3ce201bc61d0f66 0x9e40f0926901d2 0x5f42398f688083 0x3a6422c9268808f)))))) (q (q (q (q (q (w 0x2ec4b383950302 0x19ec0238041016e 0x2b1401d8997006e 0xb84115801b14e2) (w 0x296430e817b0b12 0x106001857f01ca 0x3b62023cb050315 0x278440b84bd19c6)) (q (w 0x1262c4814d0292 0x11c86b806b13c1 0x21544fc89e0808f 0x43cc95683cb19ea) (w 0x465402480470d12 0x26542c4844f0892 0xac002861d0f66 0x11c0208a86808f))) (q (q (w 0x2a6430e87b3132a 0x39452c801b006a 0x2b145388015003a 0x140158003144e) (w 0x5200ec2ab002b 0xc15c80358e42 0x1d1c34f85968083 0x50c3668b130b72)) (q (w 0x198c2858a1b000e 0x1e05985f30de2 0x1c44540812701e1 0x1262268003000e) (w 0xf42278449004d 0x49c11a89c3130a 0x28f4085899501f6 0x1c6c287b30092)))) (q (q (q (w 0x54002802b006a 0x104817801d0006 0x262c4d6803e800f 0x2c2c324867b0d0e) (w 0x29e45408a8301e2 0x7400180150e22 0x53c01587b30f96 0x84020844d000a)) (q (w 0x142e08007006a 0x31b2003c0351466 0x1e0038015006a 0x8600186b3167d) (w 0x440b98e190121 0xcc08980cb03b6 0x8ac27085851dba 0xec33d89cb1316))) (q (q (w 0x2a0c0238037007a 0x7400d899514be 0x81401087b30056 0x356c3908a790c3a) (w 0x543cd800304ca 0x1c846368005000e 0xb9c0294003802a 0x54438881c5073a)) (q (w 0x7fa002c79b04ca 0x13bc00480110d4e 0x732003cdf10356 0x52c1b5400980b6) (w 0x85c0ec85b91d52 0xfe4223848a802b 0x8622588ea803b 0x32400f853f0499))))) (q (q (q (q (w 0x63477286bd05b2 0x13c42a891d1a82 0x36c56289151926 0x192c205817b24de) (w 0x10a00fca9913b2 0x3a0a013c68109b2 0x303a015c6810abe 0x1cec57b87db0a2e)) (q (w 0x3ae439e8af68067 0xd6322840b011a 0x2201bc191136d 0xc56840099ea2) (w 0x2a2c3908ad08077 0x1c776403d8006 0x24543403f807a 0x46741a940099546))) (q (q (w 0x2574001828b0726 0x99c03488168083 0x22bc15882b51226 0x387c079893f10e6) (w 0x485c42189470eb2 0x89421b862d1736 0x4ec69c8c150896 0x25741958ac50516)) (q (w 0x33401840438006 0xc609d8145044a 0x265a021c2210085 0x14ec0188043001e) (w 0x2a1c3088d810022 0x4ec81782eb1676 0x28542da80670012 0x3e0a580248013)))) (q (q (q (w 0x52004c009136d 0x1e7c40881d30dba 0x2a1c55187130b2a 0xf42da87cb1676) (w 0x58405440118166 0x40a00acc190e9e 0xc64ae844b0506 0x1ed45d486810d75)) (q (w 0x248439d83ff0fae 0x2304463830f15ea 0x2e6c20587050656 0x10e4ae86450432) (w 0xc40218015132d 0xbac59d8a8713b2 0x1f2c8178135158a 0x17042da8aab00ce))) (q (q (w 0xfc00489b70022 0x26555803d0b6a 0x9cc09d82290149 0x260048a3e8023) (w 0x1c8400ac28f1351 0xf4004803f9676 0x442004c03d0322 0x26da023c58300fa)) (q (w 0x2601e803f0012 0x24045803d0982 0x262da8097007a 0xfe4ae832b1aad) (w 0x3b5411989490311 0x257405980008093 0x265c0328110809b 0x25740a78c950316))))))) (q (q (q (q (q (q (w 0x39642a98ba8809f 0x3dec60a8ce70042 0x216c463814f043e 0x3a010c85d124a) (w 0x75c1138f391cfe 0x7f40278021132e 0x87c562813b041e 0x25743908007159e)) (q (w 0x21745768022801f 0x1f6c4b88965115e 0x220c34080350e76 0x102c5cd8f4b0086) (w 0x3c4ec86450062 0x1c5678c151ef6 0x5ec23e821f0692 0x1c8455b8ac5205e))) (q (q (w 0x2401e804d029e 0x122007c0b312ba 0x62c4cb80650b06 0x2764109814f192a) (w 0xf43908a590022 0x982008c95d0012 0x1b6402082d50e7a 0x1c5678713157e)) (q (w 0x214c5708aef17d2 0x53c007801110aa 0x2adc5628009009a 0x2cc4ae803d0e42) (w 0x2aaa007c721147e 0x3e00780118e42 0x8e390809b159d 0x2afc15786d915e1)))) (q (q (q (w 0x1c4c13380290502 0x27940a2811d2096 0x2adc0a889f90ffe 0x265c03981c114e2) (w 0x25743908d1f008e 0xc0415740298166 0xfe40a082c504ba 0x3f745f78e5907e6)) (q (w 0x216442d8879118e 0x265c039832b0052 0xe1409d8d1f008e 0x24000821f02a2) (w 0xf40118721158a 0xa6059800312ba 0x1914013803311c1 0x22c44c1840b00c6))) (q (q (w 0x29c456281490083 0x87c3908001156e 0x102021c0b312ba 0x2b14021818701f2) (w 0x87c0008ab714e2 0x106059895d0e42 0x3a74248836d2065 0x215442d8af5118e)) (q (w 0x19142058b9b0082 0x2b1455b802913b2 0x2410f83850e42 0xc4ae803d0046) (w 0x722011c00f0166 0x4e40c781bb03da 0x42014c72114b2 0xf400780290046))))) (q (q (q (q (w 0x44481489fc801f 0x27fa008c22703ae 0x231c4928ba91976 0xc7c23f8ae115ea) (w 0x215442d885d064a 0x87c0c580d119be 0x2cc4ae8001029e 0xa610780108047)) (q (w 0x191401880330069 0x19401489cb1c1a 0x2a2460a8f7b0046 0xfc26c898b000e) (w 0x28cc0a7828b0c6e 0x87c53f8a5f1506 0x29f40048c6d0002 0x3c01e8a8708e2))) (q (q (w 0x7e2003c0b312ba 0x5c423a8f970072 0x75409d81c3004a 0x257413281510f2a) (w 0x8c23b80048047 0x2a1c00680070406 0x164ae803d001e 0x3ab40e881bd0241)) (q (w 0x7ac0f781e71602 0x2ad469f8fa30ebe 0xba439085f10d42 0x262a003c005007a) (w 0x53c0428235007e 0x11c4145870914f6 0xf40048a870be6 0x25740038a33000a)))) (q (q (q (w 0x246368a868013 0xa1c5434009800e 0xf400280070012 0x27d44ae40058b6a) (w 0x1e41658024800f 0x264ae81990106 0xc4dd827d14b9 0x40108c94801f)) (q (w 0x2aaa010c0b312ba 0x8e4ae80b30002 0x265a012c5a30009 0x22fc09881010e0a) (w 0x32343be84cd13b2 0x1ab40b28f4701fe 0x1c4c55f81ad159e 0x1e7c5438a3f14b2))) (q (q (w 0x2f544ae803b136e 0xa60118aa3136e 0x2ea470f8ed3126d 0x18747bd802b0eb2) (w 0xae001895d000a 0xac67284bd1075 0x7445d8883129e 0x8845f78b9b000e)) (q (w 0x144ae861d0c7a 0x23c2c18110803b 0x2ccc8c181188057 0x2bbc5b58ae11226) (w 0x12d400e88bf1182 0x25742c486d90516 0x265c4c1801d800a 0x2adc56281c10056)))))) (q (q (q (q (q (w 0xae05989b714e2 0xc401380330119 0x102c031863d1736 0x257400282190c3a) (w 0xac4ec8983004f 0x2cc55b8a71158a 0x2aac0148a59150e 0x3402015c03b147e)) (q (w 0x6c47a48f8100fa 0x9b42ae88fd1212 0x3dc4cb8e8d0e1a 0x4543048c150cf6) (w 0x7c75b91310042 0xac0bd821f029e 0x170430e85890c7a 0x2b1452c8a870052))) (q (q (w 0x28fc5558ab714e2 0x944ae80050076 0x8c01b40218166 0x2dba014c03b0042) (w 0xfe416283010a02 0x1cc1958bef1fba 0xc4ae863d1736 0x5b44ac402b800a)) (q (w 0x89c00980810362 0x257423b87a1008e 0x3a746dd82b48027 0x2bd443b8b331cce) (w 0xac46088c316d6 0x4c4cb80730656 0xe145388ac5157e 0x6c0c889b71736)))) (q (q (q (w 0x257430e8ab70c7a 0x7c38980b3000a 0x296455b8191136e 0xa430e8a870042) (w 0x94002803b1556 0xcac06040138166 0x26dc721899700e6 0x3bb455f828b0982)) (q (w 0x223c21e871313b2 0x296451f895d0bce 0x7e01d8a870026 0xefc16382a111c5) (w 0x1a646cf81510e26 0x257400985e70076 0x11a00fca87003e 0x265c12086a1002e))) (q (q (w 0x33c4ec82b30c92 0x2a1c26089b7029e 0x25740128a3f1546 0x2b340fd4017800a) (w 0x35ac4db926f0f62 0x12c4ec840b0322 0x2adc3898abf0db2 0x2a8c2c482d7150e)) (q (w 0x2964009801f002e 0x2cc01280050076 0x4c0018b528027 0x29f400089a8802f) (w 0x1c8405580b312ba 0x43a00fc0130b82 0x25744028b01088a 0xa60598a7e8043))))) (q (q (q (q (w 0xe4c2058e151335 0x1c24582752306 0x25944948669115e 0xaf40ee893f117e) (w 0x43c3a8875f1c3e 0x1a6436c828b0042 0x28cc002895d0c5a 0x9a43cc802909ba)) (q (w 0x13cc84b8265205e 0x111418a8019041a 0x1a6438887210866 0x7c0d68d850bd2) (w 0x4c8658013002e 0x25740438000800f 0x4a000c0b3000a 0xab400840198e42))) (q (q (w 0x88c00e898b0012 0x2a0c00a80271396 0x372429880291352 0x6400b8013000e) (w 0x453e4009a05e 0x4c003802d0012 0x2a04002902f0032 0x600c80130e22)) (q (w 0x5e43d781f50c0d 0x4c00b8795000e 0x2601280010032 0x240bd86070089) (w 0x400c8013000e 0x4340714001804a 0x2bbc57690a523b6 0x87442980d1030a)))) (q (q (q (w 0x53c2c48c9500e6 0x2ba004c00512ba 0x1c6e440018002 0x411d80128023) (w 0x804270890c802b 0x9042c28b870d42 0x33c01f89cb1316 0x6454582b9029e)) (q (w 0x14008828b0002 0x2a0200bc95d0006 0x4c38880170032 0x6415c8000802f) (w 0x7e0018a8a803b 0x514519847702dd 0x4c00b8019003e 0x5c00c80508043))) (q (q (w 0x169467940018002 0x28cc00d80011396 0x5400e801f0042 0x4c003802d0032) (w 0x1400880170b12 0x1e23e8001815e 0x8a008c27d0001 0x344db8aa3012a)) (q (w 0x622009c0110002 0x3b541a382a316ae 0x244cb825108d6 0xa2c37d83850c7a) (w 0x12d430e8ac515a2 0x4c03386d90b12 0x2574000800d136e 0x260088003000a)))))))) (q (q (q (w 0x53c568846b0015 0x2455589b70026 0x25740008005001a 0x265a005c0110006) (w 0x358c350846b005e 0x2aac00589d90c96 0x4c30e814f0012 0x400689b715a2)) (q (w 0x260c0088003000a 0x345438001001a 0x7b41b140038002 0x36c415082c71b9a) (w 0x1c440a8818f0436 0x7dc4db82a70f2a 0x4008895d001e 0x952003c0070006))) (q (q (w 0x5446d884650436 0x401d8a3f0272 0x2600082730006 0x2e00182ed0001) (w 0x23cc5768f750375 0x63c0a2800b03f6 0xec00489d9147e 0xc0038001000a)) (w 0xc00680008007 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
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
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h36 h44 h58 h59 h64 h79 h116 h120 h122 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755836 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3259 u128 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z769 79),Z4016,(R u79 Z769 79),(R u79 Z769 79)⟩,Z1511,Z2268⟩,⟨⟨Z176,Z3519,Z176,Z176⟩,⟨Z936,(R Z4107 u36 36),Z936,Z936⟩,Z1609,Z2387⟩,⟨⟨Z466,Z3718,Z466,Z466⟩,(R u21 Z1140 21),(R u37 Z1875 37),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z570,Z3896,Z570,Z570⟩,(R Z1339 u122 122),Z2055,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3333,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z797,Z4037,Z797,Z797⟩,Z1533,(R u101 Z2304 101)⟩,⟨⟨Z284,Z3569,Z284,Z284⟩,⟨Z985,Z4128,Z985,Z985⟩,(R Z1655 u128 128),(R u79 Z2418 79)⟩,⟨⟨Z488,Z3762,Z488,Z488⟩,Z1188,(R u37 Z1911 37),(R u120 (R u116 Z2690 116) 120)⟩,⟨⟨Z615,Z3923,Z615,Z615⟩,Z1391,Z2112,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3399,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z818,Z4063,Z818,Z818⟩,Z1551,Z2343⟩,⟨⟨(R u79 Z344 79),Z3615,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u21 Z1052 21),Z4152,(R u21 Z1052 21),(R u21 Z1052 21)⟩,(R Z1735 u36 36),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z507,Z3810,Z507,Z507⟩,(R u120 Z1224 120),(R u37 Z1961 37),(R Z2777 u56 56)⟩,⟨⟨Z671,Z3944,Z671,Z671⟩,Z1434,Z2170,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3446,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z896,(R Z4080 u36 36),Z896,Z896⟩,Z1584,Z2366⟩,⟨⟨Z405,Z3665,Z405,Z405⟩,(R u21 Z1084 21),Z1796,Z2547⟩,⟨⟨(R u79 Z543 79),Z3866,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u121 Z1277 121),Z2026,(R u120 Z2841 120)⟩,⟨⟨Z720,Z3984,Z720,Z720⟩,(R u21 Z1461 21),Z2251,Z3204⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3263,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u79 Z774 79),Z4021,(R u79 Z774 79),(R u79 Z774 79)⟩,Z1515,Z2272⟩,⟨⟨Z181,Z3525,Z181,Z181⟩,⟨Z944,(R Z4112 u36 36),Z944,Z944⟩,(R (R Z1628 u28 28) u64 64),Z2399⟩,⟨⟨Z472,Z3724,Z472,Z472⟩,(R u85 Z1156 85),(R u101 Z1890 101),(R u116 Z2626 116)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3905,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1355,(R u57 Z2067 57),(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3341,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z806 79),Z4044,(R u79 Z806 79),(R u79 Z806 79)⟩,Z1539,(R u101 Z2317 101)⟩,⟨⟨Z289,Z3575,Z289,Z289⟩,⟨Z992,Z4135,Z992,Z992⟩,(R u37 (R u1 Z1666 1) 37),Z2425⟩,⟨⟨Z495,Z3775,Z495,Z495⟩,Z1196,(R u101 Z1932 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R (R Z639 u5 5) u15 15),(R Z3928 u36 36),(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1422,(R (R Z2140 u44 44) u58 58),(R u116 Z3087 116)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3417,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z822,(R Z4067 u36 36),Z822,Z822⟩,Z1557,Z2347⟩,⟨⟨Z365,Z3619,Z365,Z365⟩,⟨(R u85 Z1062 85),Z4158,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1752,Z2468⟩,⟨⟨Z516,Z3821,Z516,Z516⟩,Z1229,(R u37 Z1974 37),(R u120 Z2794 120)⟩,⟨⟨Z693,Z3948,Z693,Z693⟩,Z1439,(R (R Z2194 u44 44) u59 59),Z3155⟩⟩,⟨⟨⟨Z147,Z3458,Z147,Z147⟩,⟨Z901,Z4085,Z901,Z901⟩,Z1588,Z2370⟩,⟨⟨(R u1 Z421 1),Z3689,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1104 85),Z1801,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z547,Z3875,Z547,Z547⟩,Z1293,(R u120 Z2043 120),(R u120 (R u116 Z2886 116) 120)⟩,⟨⟨(R u79 Z755 79),(R Z3993 u36 36),(R u79 Z755 79),(R u79 Z755 79)⟩,(R u85 Z1478 85),Z2255,(R Z3209 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z789,Z4025,Z789,Z789⟩,Z1519,(R u37 Z2278 37)⟩,⟨⟨Z186,Z3550,Z186,Z186⟩,⟨Z956,Z4116,Z956,Z956⟩,(R (R Z1632 u28 28) u64 64),Z2409⟩,⟨⟨Z476,Z3749,Z476,Z476⟩,(R u85 Z1167 85),(R u101 Z1898 101),(R u120 (R u116 Z2678 116) 120)⟩,⟨⟨Z598,Z3911,Z598,Z598⟩,(R (R Z1365 u28 28) u59 59),(R u57 Z2080 57),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3375,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z810 79),Z4052,(R u79 Z810 79),(R u79 Z810 79)⟩,Z1543,Z2332⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z3591,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,⟨(R (R Z1011 u28 28) u52 52),Z4141,(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,(R u101 (R u65 Z1692 65) 101),Z2429⟩,⟨⟨Z499,Z3782,Z499,Z499⟩,Z1213,(R u101 Z1937 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u79 Z645 79),Z3932,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1426,Z2147,Z3105⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3428,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4071,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1566,Z2353⟩,⟨⟨Z374,Z3637,Z374,Z374⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z4166 u60 60),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,Z1758,(R Z2484 u128 128)⟩,⟨⟨Z528,Z3830,Z528,Z528⟩,(R u57 Z1245 57),(R u101 Z1995 101),Z2806⟩,⟨⟨Z704,Z3952,Z704,Z704⟩,Z1444,Z2214,Z3178⟩⟩,⟨⟨⟨Z155,Z3505,Z155,Z155⟩,⟨Z923,(R Z4097 u60 60),Z923,Z923⟩,(R u79 Z1595 79),Z2374⟩,⟨⟨(R u65 Z440 65),Z3696,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1109 85),Z1813,(R u116 Z2579 116)⟩,⟨⟨Z554,Z3879,Z554,Z554⟩,(R (R Z1310 u28 28) u58 58),(R u120 Z2047 120),(R u120 (R u116 Z2898 116) 120)⟩,⟨⟨(R u79 Z759 79),Z4000,(R u79 Z759 79),(R u79 Z759 79)⟩,Z1496,Z2260,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3326,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z793,(R Z4031 u60 60),Z793,Z793⟩,Z1527,(R u37 Z2287 37)⟩,⟨⟨Z247,Z3563,Z247,Z247⟩,⟨Z971,(R Z4121 u60 60),Z971,Z971⟩,Z1643,Z2414⟩,⟨⟨Z480,Z3757,Z480,Z480⟩,(R u85 Z1171 85),(R u37 Z1907 37),(R u120 (R u116 Z2684 116) 120)⟩,⟨⟨Z611,Z3916,Z611,Z611⟩,Z1375,(R u121 Z2100 121),(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3390,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z814,Z4057,Z814,Z814⟩,Z1547,Z2339⟩,⟨⟨(R u79 Z334 79),Z3608,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u116 Z1030 116),Z4146,(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z1712,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z503,Z3787,Z503,Z503⟩,Z1219,Z1957,Z2753⟩,⟨⟨(R u79 Z656 79),Z3938,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1430,(R Z2166 u122 122),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3436,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z4076 u60 60),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R Z1579 u15 15),Z2359⟩,⟨⟨Z401,Z3649,Z401,Z401⟩,(R u21 Z1079 21),Z1782,(R u57 Z2490 57)⟩,⟨⟨(R Z538 u15 15),Z3840,(R Z538 u15 15),(R Z538 u15 15)⟩,(R u121 Z1265 121),(R u101 Z1999 101),(R Z2830 u56 56)⟩,⟨⟨Z714,(R Z3958 u60 60),Z714,Z714⟩,(R u21 Z1449 21),Z2220,(R Z3183 u58 58)⟩⟩,⟨⟨⟨Z172,Z3512,Z172,Z172⟩,⟨Z930,(R Z4103 u36 36),Z930,Z930⟩,(R u79 Z1599 79),Z2380⟩,⟨⟨Z460,Z3712,Z460,Z460⟩,Z1129,(R u116 Z1858 116),(R Z2592 u122 122)⟩,⟨⟨Z558,Z3883,Z558,Z558⟩,Z1326,(R u120 Z2051 120),(R u57 Z2925 57)⟩,⟨⟨(R u79 Z763 79),Z4008,(R u79 Z763 79),(R u79 Z763 79)⟩,Z1504,Z2264,(R (R Z3236 u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3260 u128 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z771 79),Z4017,(R u79 Z771 79),(R u79 Z771 79)⟩,Z1512,Z2269⟩,⟨⟨Z178,Z3521,Z178,Z178⟩,⟨Z941,(R Z4108 u36 36),Z941,Z941⟩,Z1614,Z2388⟩,⟨⟨Z469,Z3719,Z469,Z469⟩,(R u21 Z1142 21),(R u37 Z1879 37),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z586 u28 28),Z3899,(R Z586 u28 28),(R Z586 u28 28)⟩,(R Z1340 u122 122),(R u120 Z2056 120),(R u121 Z2935 121)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3334,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z798 u15 15),(R Z4038 u36 36),(R Z798 u15 15),(R Z798 u15 15)⟩,Z1536,(R u101 Z2310 101)⟩,⟨⟨Z285,Z3570,Z285,Z285⟩,⟨Z986,(R Z4130 u60 60),Z986,Z986⟩,(R Z1656 u128 128),Z2420⟩,⟨⟨Z489,Z3763,Z489,Z489⟩,Z1190,(R u37 Z1912 37),(R u120 (R u116 Z2691 116) 120)⟩,⟨⟨Z616,Z3924,Z616,Z616⟩,Z1392,Z2117,(R u121 Z3039 121)⟩⟩,⟨⟨⟨Z88,Z3401,Z88,Z88⟩,⟨Z819,Z4064,Z819,Z819⟩,Z1552,Z2344⟩,⟨⟨(R u79 Z346 79),Z3616,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u21 Z1057 21),Z4153,(R u21 Z1057 21),(R u21 Z1057 21)⟩,Z1749,Z2462⟩,⟨⟨Z510,Z3816,Z510,Z510⟩,(R u120 Z1226 120),(R u37 Z1969 37),(R u120 Z2790 120)⟩,⟨⟨Z681,Z3945,Z681,Z681⟩,Z1436,Z2188,(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z139,Z3447,Z139,Z139⟩,⟨Z897,Z4081,Z897,Z897⟩,(R u79 Z1585 79),Z2367⟩,⟨⟨Z406,Z3666,Z406,Z406⟩,(R u21 Z1085 21),Z1798,Z2551⟩,⟨⟨(R u79 Z544 79),Z3868,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u121 Z1280 121),(R (R Z2032 u36 36) u56 56),(R u120 Z2842 120)⟩,⟨⟨Z721,Z3986,Z721,Z721⟩,(R u21 Z1462 21),Z2252,(R (R Z3205 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z775 79),(R Z4022 u36 36),(R u79 Z775 79),(R u79 Z775 79)⟩,Z1516,Z2273⟩,⟨⟨Z182,Z3536,Z182,Z182⟩,⟨Z945,(R Z4113 u36 36),Z945,Z945⟩,(R (R Z1629 u28 28) u64 64),(R Z2404 u15 15)⟩,⟨⟨Z473,Z3733,Z473,Z473⟩,(R u85 Z1157 85),(R u101 Z1891 101),(R u120 (R u116 Z2674 116) 120)⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z3906 u36 36),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1358,(R u57 Z2070 57),(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3351,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u79 Z807 79),(R Z4047 u60 60),(R u79 Z807 79),(R u79 Z807 79)⟩,Z1540,Z2325⟩,⟨⟨Z291,Z3577,Z291,Z291⟩,⟨Z995,(R Z4138 u60 60),Z995,Z995⟩,(R u37 (R u1 Z1672 1) 37),(R u79 Z2426 79)⟩,⟨⟨Z496,Z3776,Z496,Z496⟩,Z1199,(R u101 Z1933 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z3929,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1423,(R (R Z2141 u44 44) u58 58),Z3088⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3424,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z823,Z4068,Z823,Z823⟩,Z1558,Z2348⟩,⟨⟨Z369,Z3620,Z369,Z369⟩,⟨(R u85 Z1065 85),Z4160,(R u85 Z1065 85),(R u85 Z1065 85)⟩,Z1753,Z2474⟩,⟨⟨Z520,Z3823,Z520,Z520⟩,Z1235,(R u101 Z1985 101),(R u120 Z2795 120)⟩,⟨⟨Z694,(R Z3949 u36 36),Z694,Z694⟩,Z1440,(R (R Z2195 u44 44) u59 59),Z3158⟩⟩,⟨⟨⟨Z149,Z3473,Z149,Z149⟩,⟨Z903,Z4086,Z903,Z903⟩,(R u79 Z1589 79),Z2371⟩,⟨⟨Z429,Z3690,Z429,Z429⟩,(R u85 Z1106 85),Z1808,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z548,Z3876,Z548,Z548⟩,Z1294,Z2044,(R u120 Z2889 120)⟩,⟨⟨(R u79 Z756 79),(R Z3994 u36 36),(R u79 Z756 79),(R u79 Z756 79)⟩,(R u85 Z1481 85),Z2256,(R (R Z3210 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3322,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z790,Z4026,Z790,Z790⟩,Z1520,(R u37 Z2281 37)⟩,⟨⟨Z187,Z3557,Z187,Z187⟩,⟨Z959,Z4117,Z959,Z959⟩,Z1634,Z2411⟩,⟨⟨Z477,Z3752,Z477,Z477⟩,(R u85 Z1168 85),(R u101 (R Z1904 u69 69) 101),(R u120 (R u116 Z2679 116) 120)⟩,⟨⟨Z603,Z3912,Z603,Z603⟩,(R (R Z1366 u28 28) u59 59),(R u57 Z2083 57),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3378,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u79 Z811 79),(R Z4053 u36 36),(R u79 Z811 79),(R u79 Z811 79)⟩,Z1544,Z2333⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3596,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,⟨(R (R Z1013 u28 28) u52 52),Z4142,(R (R Z1013 u28 28) u52 52),(R (R Z1013 u28 28) u52 52)⟩,(R u101 (R u65 Z1698 65) 101),Z2435⟩,⟨⟨Z500,Z3783,Z500,Z500⟩,Z1216,(R u101 Z1938 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u79 Z647 79),Z3933,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1427,Z2156,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3432,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4072,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1571,Z2354⟩,⟨⟨Z378,Z3639,Z378,Z378⟩,⟨Z1076,Z4167,Z1076,Z1076⟩,Z1761,(R Z2485 u128 128)⟩,⟨⟨Z532,Z3833,Z532,Z532⟩,(R u57 Z1248 57),(R u101 Z1996 101),Z2823⟩,⟨⟨Z705,Z3953,Z705,Z705⟩,Z1445,Z2217,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨Z158,Z3508,Z158,Z158⟩,⟨Z926,(R Z4098 u60 60),Z926,Z926⟩,(R u79 Z1596 79),Z2375⟩,⟨⟨(R u65 Z441 65),Z3707,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1110 85),Z1814,(R u116 Z2580 116)⟩,⟨⟨(R u79 Z555 79),Z3880,(R u79 Z555 79),(R u79 Z555 79)⟩,(R (R Z1311 u28 28) u58 58),Z2048,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u79 Z760 79),Z4002,(R u79 Z760 79),(R u79 Z760 79)⟩,Z1500,Z2261,(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3327,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z794,Z4033,Z794,Z794⟩,Z1529,(R u37 Z2290 37)⟩,⟨⟨Z261,Z3564,Z261,Z261⟩,⟨Z979,Z4122,Z979,Z979⟩,Z1644,(R u79 Z2415 79)⟩,⟨⟨Z481,Z3758,Z481,Z481⟩,Z1180,(R u37 Z1908 37),(R u120 (R u116 Z2685 116) 120)⟩,⟨⟨Z612,Z3918,Z612,Z612⟩,Z1388,(R u121 Z2102 121),(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3394,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z815,Z4058,Z815,Z815⟩,Z1548,Z2340⟩,⟨⟨(R u79 Z335 79),Z3610,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1036,Z4147,Z1036,Z1036⟩,Z1729,(R Z2457 u44 44)⟩,⟨⟨Z504,Z3789,Z504,Z504⟩,Z1220,Z1958,Z2770⟩,⟨⟨(R u79 Z657 79),Z3939,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1431,(R Z2167 u122 122),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3437,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4077,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1580,Z2361⟩,⟨⟨Z402,Z3651,Z402,Z402⟩,(R u21 Z1080 21),Z1785,Z2511⟩,⟨⟨(R u79 Z539 79),Z3841,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u121 Z1268 121),Z2009,(R u120 Z2837 120)⟩,⟨⟨Z715,Z3959,Z715,Z715⟩,(R u21 Z1452 21),Z2221,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z173,Z3514,Z173,Z173⟩,⟨Z932,(R Z4104 u36 36),Z932,Z932⟩,Z1601,Z2382⟩,⟨⟨Z462,Z3713,Z462,Z462⟩,(R u21 Z1130 21),Z1859,Z2594⟩,⟨⟨Z565,Z3885,Z565,Z565⟩,(R Z1336 u122 122),Z2052,(R u57 Z2926 57)⟩,⟨⟨(R u79 Z764 79),(R Z4011 u60 60),(R u79 Z764 79),(R u79 Z764 79)⟩,Z1506,Z2265,(R Z3237 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3261 u128 128),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z772 79),Z4018,(R u79 Z772 79),(R u79 Z772 79)⟩,Z1513,Z2270⟩,⟨⟨Z179,Z3522,Z179,Z179⟩,⟨Z942,(R Z4109 u36 36),Z942,Z942⟩,Z1620,Z2390⟩,⟨⟨Z470,Z3721,Z470,Z470⟩,(R u21 Z1144 21),(R u37 (R Z1888 u5 5) 37),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z587 u44 44),Z3902,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1341,(R u120 Z2057 120),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3337,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z804 79),Z4039,(R u79 Z804 79),(R u79 Z804 79)⟩,Z1537,(R u101 Z2311 101)⟩,⟨⟨Z287,Z3572,Z287,Z287⟩,⟨Z989,Z4133,Z989,Z989⟩,(R Z1657 u128 128),(R u79 Z2421 79)⟩,⟨⟨Z491,Z3764,Z491,Z491⟩,Z1193,(R u37 Z1913 37),(R u120 (R u116 Z2692 116) 120)⟩,⟨⟨Z617,Z3925,Z617,Z617⟩,Z1393,Z2135,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3403,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z820,Z4065,Z820,Z820⟩,Z1553,Z2345⟩,⟨⟨(R Z349 u69 69),Z3617,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z4156 u60 60),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1750,Z2463⟩,⟨⟨Z512,Z3817,Z512,Z512⟩,(R u120 Z1227 120),(R u37 Z1970 37),(R u120 Z2791 120)⟩,⟨⟨Z683,Z3946,Z683,Z683⟩,Z1437,(R (R Z2191 u44 44) u59 59),(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z141,Z3454,Z141,Z141⟩,⟨Z898,Z4082,Z898,Z898⟩,Z1586,Z2368⟩,⟨⟨(R u1 Z408 1),Z3668,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1086 21),Z1799,Z2560⟩,⟨⟨(R u79 Z545 79),Z3873,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1282,(R (R Z2034 u36 36) u56 56),Z2850⟩,⟨⟨Z723,Z3988,Z723,Z723⟩,Z1470,Z2253,(R (R Z3206 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3318,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z777,Z4023,Z777,Z777⟩,Z1517,Z2274⟩,⟨⟨Z184,Z3545,Z184,Z184⟩,⟨Z946,Z4114,Z946,Z946⟩,(R Z1630 u64 64),(R Z2406 u15 15)⟩,⟨⟨Z474,Z3742,Z474,Z474⟩,(R u85 Z1159 85),(R u101 Z1894 101),(R u116 Z2675 116)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z3909,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R (R Z1363 u28 28) u59 59),(R u57 Z2074 57),(R u121 Z2941 121)⟩⟩,⟨⟨⟨Z61,Z3359,Z61,Z61⟩,⟨(R u79 Z808 79),Z4049,(R u79 Z808 79),(R u79 Z808 79)⟩,Z1541,Z2329⟩,⟨⟨Z293,Z3578,Z293,Z293⟩,⟨Z1001,Z4139,Z1001,Z1001⟩,(R u37 (R u1 Z1677 1) 37),(R u79 Z2427 79)⟩,⟨⟨Z497,Z3778,Z497,Z497⟩,(R Z1205 u56 56),(R u101 Z1934 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z3930,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1424,(R Z2142 u58 58),(R u116 Z3098 116)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3425,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4069,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1560,Z2349⟩,⟨⟨Z371,Z3632,Z371,Z371⟩,⟨(R u85 Z1066 85),Z4161,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1755,(R Z2482 u128 128)⟩,⟨⟨Z521,Z3824,Z521,Z521⟩,(R u57 Z1239 57),(R u101 Z1986 101),Z2796⟩,⟨⟨Z695,Z3950,Z695,Z695⟩,Z1441,Z2197,Z3166⟩⟩,⟨⟨⟨Z152,Z3488,Z152,Z152⟩,⟨Z906,Z4087,Z906,Z906⟩,(R u79 Z1591 79),Z2372⟩,⟨⟨(R u65 Z434 65),Z3691,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1107 85),Z1809,(R Z2566 u58 58)⟩,⟨⟨(R u79 Z550 79),Z3877,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1305,(R u120 Z2045 120),(R u120 (R u116 Z2892 116) 120)⟩,⟨⟨(R u79 Z757 79),Z3996,(R u79 Z757 79),(R u79 Z757 79)⟩,(R u85 Z1487 85),Z2258,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3323,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z791,Z4027,Z791,Z791⟩,Z1521,(R u37 Z2284 37)⟩,⟨⟨Z190,Z3559,Z190,Z190⟩,⟨Z967,Z4118,Z967,Z967⟩,Z1635,(R u79 Z2412 79)⟩,⟨⟨Z478,Z3755,Z478,Z478⟩,(R u85 Z1169 85),Z1905,(R u120 (R u116 Z2680 116) 120)⟩,⟨⟨Z604,Z3913,Z604,Z604⟩,(R Z1367 u59 59),(R u121 Z2093 121),(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3380,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u79 Z812 79),Z4054,(R u79 Z812 79),(R u79 Z812 79)⟩,Z1545,Z2335⟩,⟨⟨(R u79 Z331 79),Z3598,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1014 u28 28) u52 52),Z4143,(R (R Z1014 u28 28) u52 52),(R (R Z1014 u28 28) u52 52)⟩,(R u101 (R u65 Z1703 65) 101),Z2437⟩,⟨⟨Z501,Z3784,Z501,Z501⟩,(R u120 Z1217 120),(R u101 Z1939 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u79 Z648 79),Z3934,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1428,Z2161,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3433,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4073,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R Z1574 u15 15),Z2356⟩,⟨⟨Z379,Z3641,Z379,Z379⟩,(R u21 Z1077 21),Z1763,(R Z2486 u128 128)⟩,⟨⟨(R Z533 u15 15),Z3835,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u57 Z1251 57),(R u101 Z1997 101),Z2824⟩,⟨⟨Z706,Z3954,Z706,Z706⟩,Z1446,Z2218,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3509,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z927,Z4101,Z927,Z927⟩,Z1597,Z2377⟩,⟨⟨Z455,Z3708,Z455,Z455⟩,(R u85 Z1111 85),Z1817,(R u116 Z2583 116)⟩,⟨⟨(R u79 Z556 79),Z3881,(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z1312 u28 28) u58 58),(R u120 Z2049 120),(R u57 Z2923 57)⟩,⟨⟨(R u79 Z761 79),Z4004,(R u79 Z761 79),(R u79 Z761 79)⟩,Z1501,Z2262,(R (R Z3233 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3328,Z35,Z35⟩,⟨Z795,Z4034,Z795,Z795⟩,Z1530,(R u37 Z2291 37)⟩,⟨⟨(R Z270 u5 5),Z3566,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z980,Z4123,Z980,Z980⟩,Z1653,Z2416⟩,⟨⟨Z484,Z3759,Z484,Z484⟩,Z1182,(R u37 Z1909 37),(R u120 (R u116 Z2686 116) 120)⟩,⟨⟨Z613,Z3921,Z613,Z613⟩,Z1389,(R u121 Z2106 121),(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3395,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z816,Z4059,Z816,Z816⟩,Z1549,Z2341⟩,⟨⟨Z336,Z3613,Z336,Z336⟩,⟨(R u21 Z1044 21),Z4148,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z1732,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z505,Z3791,Z505,Z505⟩,Z1222,(R u37 Z1959 37),Z2771⟩,⟨⟨(R u79 Z660 79),Z3942,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1432,(R Z2168 u122 122),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3439,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z883,Z4078,Z883,Z883⟩,(R u79 Z1582 79),Z2362⟩,⟨⟨Z403,Z3661,Z403,Z403⟩,(R u21 Z1081 21),(R Z1787 u36 36),Z2537⟩,⟨⟨Z541,Z3854,Z541,Z541⟩,(R u121 Z1271 121),Z2011,(R u120 Z2838 120)⟩,⟨⟨Z718,Z3960,Z718,Z718⟩,(R u21 Z1456 21),Z2222,Z3193⟩⟩,⟨⟨⟨Z174,Z3515,Z174,Z174⟩,⟨Z933,(R Z4105 u36 36),Z933,Z933⟩,Z1606,Z2383⟩,⟨⟨Z463,Z3715,Z463,Z463⟩,(R u21 Z1131 21),(R u116 Z1860 116),Z2606⟩,⟨⟨Z566,Z3886,Z566,Z566⟩,(R Z1337 u122 122),(R u120 Z2053 120),(R u57 Z2927 57)⟩,⟨⟨(R u79 Z765 79),(R Z4012 u60 60),(R u79 Z765 79),(R u79 Z765 79)⟩,Z1507,Z2266,Z3253⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3262 u128 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z773 79),Z4019,(R u79 Z773 79),(R u79 Z773 79)⟩,Z1514,Z2271⟩,⟨⟨Z180,Z3524,Z180,Z180⟩,⟨Z943,(R (R Z4111 u36 36) u60 60),Z943,Z943⟩,(R Z1627 u28 28),Z2394⟩,⟨⟨Z471,Z3722,Z471,Z471⟩,Z1154,(R u101 Z1889 101),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3904,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1352,Z2064,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3339,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z805 79),Z4041,(R u79 Z805 79),(R u79 Z805 79)⟩,Z1538,(R u101 Z2316 101)⟩,⟨⟨Z288,Z3574,Z288,Z288⟩,⟨Z990,Z4134,Z990,Z990⟩,(R Z1658 u128 128),(R u79 Z2424 79)⟩,⟨⟨Z492,Z3774,Z492,Z492⟩,Z1194,(R u37 Z1915 37),(R u116 Z2697 116)⟩,⟨⟨Z618,Z3927,Z618,Z618⟩,Z1421,(R (R Z2138 u44 44) u58 58),(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3412,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z821,Z4066,Z821,Z821⟩,Z1554,Z2346⟩,⟨⟨Z353,Z3618,Z353,Z353⟩,⟨(R u85 Z1060 85),(R Z4157 u60 60),(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1751,Z2465⟩,⟨⟨Z515,Z3820,Z515,Z515⟩,(R u120 Z1228 120),(R u37 Z1972 37),(R u120 Z2793 120)⟩,⟨⟨Z691,Z3947,Z691,Z691⟩,Z1438,(R (R Z2193 u44 44) u59 59),(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z146,Z3456,Z146,Z146⟩,⟨Z899,Z4084,Z899,Z899⟩,(R u79 Z1587 79),Z2369⟩,⟨⟨(R u1 Z417 1),Z3670,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1103 85),Z1800,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z546,Z3874,Z546,Z546⟩,Z1288,Z2042,Z2858⟩,⟨⟨(R u79 Z753 79),Z3992,(R u79 Z753 79),(R u79 Z753 79)⟩,(R u85 Z1475 85),Z2254,(R (R Z3207 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3319,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z788,Z4024,Z788,Z788⟩,Z1518,Z2276⟩,⟨⟨Z185,Z3546,Z185,Z185⟩,⟨Z954,Z4115,Z954,Z954⟩,(R (R Z1631 u28 28) u64 64),(R Z2408 u15 15)⟩,⟨⟨Z475,Z3746,Z475,Z475⟩,(R u85 Z1166 85),(R u101 Z1895 101),(R u116 Z2676 116)⟩,⟨⟨Z593,Z3910,Z593,Z593⟩,(R (R Z1364 u28 28) u59 59),(R u57 Z2076 57),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3372,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z809 79),Z4050,(R u79 Z809 79),(R u79 Z809 79)⟩,Z1542,Z2330⟩,⟨⟨(R Z298 u69 69),Z3579,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1010 u28 28),Z4140,(R Z1010 u28 28),(R Z1010 u28 28)⟩,(R u37 (R u1 Z1678 1) 37),(R u79 Z2428 79)⟩,⟨⟨Z498,Z3780,Z498,Z498⟩,(R Z1206 u56 56),(R u101 Z1936 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z3931,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1425,(R (R Z2143 u44 44) u58 58),(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3427,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4070,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1562,Z2351⟩,⟨⟨Z372,Z3635,Z372,Z372⟩,⟨(R u85 Z1069 85),(R Z4165 u60 60),(R u85 Z1069 85),(R u85 Z1069 85)⟩,Z1756,Z2483⟩,⟨⟨Z522,Z3825,Z522,Z522⟩,(R u57 Z1242 57),(R u101 Z1988 101),Z2797⟩,⟨⟨Z697,Z3951,Z697,Z697⟩,Z1442,Z2203,Z3167⟩⟩,⟨⟨⟨Z153,Z3491,Z153,Z153⟩,⟨Z920,Z4088,Z920,Z920⟩,Z1592,Z2373⟩,⟨⟨(R u65 Z437 65),Z3694,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1108 85),Z1811,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u79 Z551 79),Z3878,(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1309 u28 28),Z2046,(R u120 (R u116 Z2897 116) 120)⟩,⟨⟨(R u79 Z758 79),Z3998,(R u79 Z758 79),(R u79 Z758 79)⟩,(R u85 Z1488 85),Z2259,Z3227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3325,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z792,Z4028,Z792,Z792⟩,Z1525,(R u37 Z2285 37)⟩,⟨⟨Z191,Z3560,Z191,Z191⟩,⟨Z970,Z4119,Z970,Z970⟩,Z1637,Z2413⟩,⟨⟨Z479,Z3756,Z479,Z479⟩,(R u85 Z1170 85),(R u37 Z1906 37),(R u116 Z2681 116)⟩,⟨⟨Z605,(R Z3915 u60 60),Z605,Z605⟩,Z1373,(R u121 Z2096 121),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3384,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z813 79),Z4056,(R u79 Z813 79),(R u79 Z813 79)⟩,Z1546,Z2336⟩,⟨⟨Z333,Z3602,Z333,Z333⟩,⟨(R (R Z1015 u28 28) u52 52),(R Z4145 u60 60),(R (R Z1015 u28 28) u52 52),(R (R Z1015 u28 28) u52 52)⟩,(R u101 (R u65 Z1704 65) 101),Z2439⟩,⟨⟨Z502,Z3786,Z502,Z502⟩,(R u120 Z1218 120),(R u101 Z1940 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z651,(R Z3937 u60 60),Z651,Z651⟩,Z1429,(R Z2164 u122 122),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3434,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4074,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R Z1577 u15 15),Z2358⟩,⟨⟨Z400,Z3645,Z400,Z400⟩,(R u21 Z1078 21),Z1765,(R Z2487 u128 128)⟩,⟨⟨(R Z534 u15 15),Z3837,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1256,(R u101 Z1998 101),(R Z2829 u56 56)⟩,⟨⟨Z710,Z3955,Z710,Z710⟩,Z1447,Z2219,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3510,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z929,Z4102,Z929,Z929⟩,(R u79 Z1598 79),Z2379⟩,⟨⟨Z459,Z3710,Z459,Z459⟩,Z1128,(R u116 Z1852 116),Z2586⟩,⟨⟨(R u79 Z557 79),Z3882,(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z1314 u28 28) u58 58),Z2050,(R u57 Z2924 57)⟩,⟨⟨(R u79 Z762 79),Z4007,(R u79 Z762 79),(R u79 Z762 79)⟩,Z1503,Z2263,(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3331,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z796,Z4035,Z796,Z796⟩,Z1532,Z2299⟩,⟨⟨(R Z272 u5 5),Z3568,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z982,Z4124,Z982,Z982⟩,(R Z1654 u128 128),(R u79 Z2417 79)⟩,⟨⟨Z486,Z3760,Z486,Z486⟩,Z1187,(R u37 Z1910 37),(R u116 Z2687 116)⟩,⟨⟨Z614,Z3922,Z614,Z614⟩,Z1390,(R u121 Z2109 121),(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3397,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z817,(R Z4062 u60 60),Z817,Z817⟩,Z1550,Z2342⟩,⟨⟨(R u79 Z343 79),Z3614,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u21 Z1046 21),(R Z4151 u60 60),(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R Z1734 u36 36),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z506,Z3792,Z506,Z506⟩,(R u120 Z1223 120),(R u37 Z1960 37),(R Z2776 u56 56)⟩,⟨⟨(R Z669 u69 69),Z3943,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1433,(R Z2169 u122 122),(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3443,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z894,(R Z4079 u36 36),Z894,Z894⟩,Z1583,Z2365⟩,⟨⟨Z404,Z3663,Z404,Z404⟩,(R u21 Z1083 21),(R Z1788 u36 36),Z2541⟩,⟨⟨Z542,Z3861,Z542,Z542⟩,(R u121 Z1274 121),Z2020,(R u120 Z2840 120)⟩,⟨⟨Z719,Z3982,Z719,Z719⟩,(R u21 Z1458 21),Z2250,Z3194⟩⟩,⟨⟨⟨Z175,Z3517,Z175,Z175⟩,⟨Z934,(R Z4106 u36 36),Z934,Z934⟩,Z1608,Z2385⟩,⟨⟨Z465,Z3716,Z465,Z465⟩,(R u21 Z1133 21),Z1866,Z2613⟩,⟨⟨Z567,Z3895,Z567,Z567⟩,(R Z1338 u122 122),(R u120 Z2054 120),(R u57 Z2928 57)⟩,⟨⟨(R u79 Z767 79),Z4014,(R u79 Z767 79),(R u79 Z767 79)⟩,Z1510,Z2267,(R Z3258 u128 128)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
