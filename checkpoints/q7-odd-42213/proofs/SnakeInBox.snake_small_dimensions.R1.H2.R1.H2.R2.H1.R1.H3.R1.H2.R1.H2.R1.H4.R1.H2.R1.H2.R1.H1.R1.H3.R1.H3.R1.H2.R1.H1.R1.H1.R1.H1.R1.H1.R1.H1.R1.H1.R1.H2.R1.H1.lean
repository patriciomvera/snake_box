import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2337835 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1531274456545656852) (lf 3227975) (lf 141838207991812)) (node (lf 103914654638235) (lf 139103053652125) (lf 3539325) (lf 103914654638235)) (node (lf 20804255782) (lf 69826572574767) (lf 20804255782) (lf 20804255782)) (node (lf 119310502125765) (lf 17249067261) (lf 119310502125765) (lf 119310502125765))) (node (node (lf 11208417415) (lf 999917878962176198) (lf 3473749) (lf 11208417415)) (node (lf 6912598055) (lf 1843297) (lf 1638472) (lf 6912598055)) (node (lf 16980091053) (lf 13577312605488242360368) (lf 16980091053) (lf 16980091053)) (node (lf 14027432133) (lf 3227907) (lf 14027432133) (lf 14027432133))) (node (node (lf 10403111059) (lf 6376087579) (lf 3514795) (lf 10403111059)) (node (lf 1532079) (lf 129757540286628) (lf 126458065109076) (lf 1532079)) (node (lf 1459208065542299652) (lf 2097368) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 16040714439) (lf 3490073) (lf 16040714439) (lf 16040714439))) (node (node (lf 188423) (lf 68725718556701) (lf 3441009) (lf 188423)) (node (lf 11745419407) (lf 1941613) (lf 139654889193596) (lf 11745419407)) (node (lf 56630687883271) (lf 1711436585126035516) (lf 56630687883271) (lf 56630687883271)) (node (lf 123709085556881) (lf 3375413) (lf 123709085556881) (lf 123709085556881)))) (node (node (node (lf 9798992004) (lf 972894631594852500) (lf 3424585) (lf 9798992004)) (node (lf 6509830161) (lf 69825498701915) (lf 3473791) (lf 6509830161)) (node (lf 12819341499) (lf 140203907735783) (lf 12819341499) (lf 12819341499)) (node (lf 7969930299079227113608) (lf 2105599) (lf 7969930299079227113608) (lf 7969930299079227113608))) (node (node (lf 4899020807) (lf 123709622509781) (lf 3424599) (lf 4899020807)) (node (lf 6912598055) (lf 1585320401457348640) (lf 1884262) (lf 6912598055)) (node (lf 8523341883) (lf 1153054011731607728) (lf 8523341883) (lf 8523341883)) (node (lf 15906480325) (lf 3350935) (lf 15906480325) (lf 15906480325))) (node (node (lf 5704425491) (lf 9224371956933029675162) (lf 3359079) (lf 5704425491)) (node (lf 7315234853) (lf 13208337187768711561254) (lf 123159664394326) (lf 7315234853)) (node (lf 14295834821) (lf 8389615675) (lf 14295834821) (lf 14295834821)) (node (lf 62127843434569) (lf 3375401) (lf 62127843434569) (lf 62127843434569))) (node (node (lf 10134634630) (lf 123709890977949) (lf 3539313) (lf 10134634630)) (node (lf 7583703085) (lf 1639378441399271468) (lf 7583703085) (lf 7583703085)) (node (lf 127007486189767) (lf 1153060609606779068) (lf 127007486189767) (lf 127007486189767)) (node (lf 6107603027) (lf 3506485) (lf 6107603027) (lf 6107603027)))) (node (node (node (lf 11074183301) (lf 52232641470535) (lf 3162443) (lf 11074183301)) (node (lf 15100813469) (lf 69825364418639) (lf 109960827043856) (lf 15100813469)) (node (lf 4094124061) (lf 131407143362735) (lf 4094124061) (lf 4094124061)) (node (lf 1695949) (lf 2105597) (lf 1695949) (lf 1695949))) (node (node (lf 4899086345) (lf 15101272279) (lf 3178845) (lf 4899086345)) (node (lf 3288637449) (lf 9445746397716005191840) (lf 116561655005256) (lf 3288637449)) (node (lf 17114325167) (lf 811091) (lf 17114325167) (lf 17114325167)) (node (lf 6375989319) (lf 3547567) (lf 6375989319) (lf 6375989319))) (node (node (lf 696341) (lf 53332555816989) (lf 3506535) (lf 696341)) (node (lf 15906218149) (lf 130857387704518) (lf 126458870415456) (lf 15906218149)) (node (lf 954875284611965060) (lf 17114816731) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 62128917192781) (lf 3506473) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 153933775552532) (lf 123709890928845) (lf 3449251) (lf 153933775552532)) (node (lf 16174686383) (lf 16980484269) (lf 16174686383) (lf 16174686383)) (node (lf 1035941177416278150) (lf 69827243532351) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 14430150867) (lf 3424567) (lf 14430150867) (lf 14430150867)))) (node (node (node (lf 4764917767) (lf 1540278906820018198) (lf 3359055) (lf 4764917767)) (node (lf 303109) (lf 140202833862871) (lf 109961632350236) (lf 303109)) (node (lf 8389107741) (lf 62129722499121) (lf 8389107741) (lf 8389107741)) (node (lf 5436448837) (lf 2105569) (lf 5436448837) (lf 5436448837))) (node (node (lf 10109185061857406386195) (lf 15101272265) (lf 3408225) (lf 10109185061857406386195)) (node (lf 483375) (lf 1892579) (lf 131954818023496) (lf 483375)) (node (lf 1153025970829394080) (lf 2056371) (lf 1153025970829394080) (lf 1153025970829394080)) (node (lf 14027448519) (lf 3375385) (lf 14027448519) (lf 14027448519))) (node (node (lf 85771907383428) (lf 53332555767837) (lf 3211631) (lf 85771907383428)) (node (lf 4228243495) (lf 62129454243913) (lf 138553901154406) (lf 4228243495)) (node (lf 56630687899719) (lf 1711436586065690716) (lf 56630687899719) (lf 56630687899719)) (node (lf 132506252353743) (lf 3309867) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 1270064576834273307) (lf 139103322218653) (lf 3391869) (lf 1270064576834273307)) (node (lf 20670021668) (lf 69826572574823) (lf 20670021668) (lf 20670021668)) (node (lf 12101424440460528091144) (lf 1153061709118554334) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1744981) (lf 3277117) (lf 1744981) (lf 1744981))))) (node (node (node (node (lf 1106053) (lf 121510599237829) (lf 3342663) (lf 1106053)) (node (lf 1318945) (lf 8265136760400524181660) (lf 3359103) (lf 1318945)) (node (lf 20804255766) (lf 69826438291535) (lf 20804255766) (lf 20804255766)) (node (lf 119311039013063) (lf 17249067261) (lf 119311039013063) (lf 119311039013063))) (node (node (lf 13355901063) (lf 999917878962176150) (lf 3490133) (lf 13355901063)) (node (lf 319495) (lf 53332690051105) (lf 1736788) (lf 319495)) (node (lf 16980091037) (lf 13577312604388730732592) (lf 16980091037) (lf 16980091037)) (node (lf 14832771277) (lf 3252619) (lf 14832771277) (lf 14832771277))) (node (node (lf 12013723795) (lf 14967087323) (lf 3539297) (lf 12013723795)) (node (lf 12483674284) (lf 1892455) (lf 131955623329876) (lf 12483674284)) (node (lf 1459212463857246212) (lf 2056315) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 16040845519) (lf 3522841) (lf 16040845519) (lf 16040845519))) (node (node (lf 5838659591) (lf 105180088500219139439820828) (lf 3457393) (lf 5838659591)) (node (lf 16040452263) (lf 68727060930637) (lf 16040452263) (lf 16040452263)) (node (lf 12027664488512367419398) (lf 139105067180253) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 132506252353737) (lf 3391797) (lf 132506252353737) (lf 132506252353737)))) (node (node (node (lf 4630585349) (lf 990909030104334484) (lf 3457353) (lf 4630585349)) (node (lf 1297089471455658000) (lf 53332690001999) (lf 3506559) (lf 1297089471455658000)) (node (lf 12685107355) (lf 140203907735727) (lf 12685107355) (lf 12685107355)) (node (lf 972891882211819656) (lf 17249067249) (lf 972891882211819656) (lf 972891882211819656))) (node (node (lf 73733) (lf 119311441764553) (lf 3473751) (lf 73733)) (node (lf 6912532487) (lf 1585320401457250336) (lf 1966192) (lf 6912532487)) (node (lf 8523341871) (lf 1153054011597390000) (lf 8523341871) (lf 8523341871)) (node (lf 15906611405) (lf 3416479) (lf 15906611405) (lf 15906611405))) (node (node (lf 237589) (lf 1810525) (lf 3408231) (lf 237589)) (node (lf 11879686309) (lf 13208364209916567142438) (lf 126458199326806) (lf 11879686309)) (node (lf 117111478853765) (lf 17114833147) (lf 117111478853765) (lf 117111478853765)) (node (lf 62128917192783) (lf 3408169) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 2214780949) (lf 139103053766869) (lf 3359091) (lf 2214780949)) (node (lf 7583703057) (lf 16980517101) (lf 7583703057) (lf 7583703057)) (node (lf 127008023060679) (lf 1139548160517701820) (lf 127008023060679) (lf 127008023060679)) (node (lf 5704933395) (lf 3522869) (lf 5704933395) (lf 5704933395)))) (node (node (node (lf 13221666949) (lf 52232641372183) (lf 3244363) (lf 13221666949)) (node (lf 15100813457) (lf 123710025195735) (lf 116557896908816) (lf 15100813457)) (node (lf 8389107771) (lf 1080995317645164718) (lf 8389107771) (lf 8389107771)) (node (lf 1794253) (lf 17249050849) (lf 1794253) (lf 1794253))) (node (node (lf 598025) (lf 14564384969) (lf 3244381) (lf 598025)) (node (lf 1333122666856742920) (lf 9445746397715736690848) (lf 117661166649416) (lf 1333122666856742920)) (node (lf 139650796044462) (lf 203417839222866) (lf 139650796044462) (lf 139650796044462)) (node (lf 5302181903) (lf 3383707) (lf 5302181903) (lf 5302181903))) (node (node (lf 5704491029) (lf 68725718605909) (lf 3539303) (lf 5704491029)) (node (lf 15906349229) (lf 130857387704486) (lf 131956428636256) (lf 15906349229)) (node (lf 1630279) (lf 17114816699) (lf 1630279) (lf 1630279)) (node (lf 62128917192777) (lf 3162411) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 153933104447496) (lf 139103322218709) (lf 3187075) (lf 153933104447496)) (node (lf 16174686381) (lf 15906480301) (lf 16174686381) (lf 16174686381)) (node (lf 1646665) (lf 1720444884832075870) (lf 1646665) (lf 1646665)) (node (lf 14698586323) (lf 3473719) (lf 14698586323) (lf 14698586323)))) (node (node (node (lf 10134560903) (lf 1540282755446259734) (lf 3375445) (lf 10134560903)) (node (lf 11544076420) (lf 140202699612375) (lf 116558702215196) (lf 11544076420)) (node (lf 11658900734477227884572) (lf 13577312605488510992464) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7315529805) (lf 3162371) (lf 7315529805) (lf 7315529805))) (node (node (lf 10134659219) (lf 1008925627905638600) (lf 3440993) (lf 10134659219)) (node (lf 163831125229612) (lf 15839543492) (lf 139651399532616) (lf 163831125229612)) (node (lf 1613893) (lf 1859795) (lf 1613893) (lf 1613893)) (node (lf 14966989007) (lf 3408153) (lf 14966989007) (lf 14966989007))) (node (node (lf 1237015) (lf 68725987057741) (lf 3285391) (lf 1237015)) (node (lf 7449468967) (lf 7584161895) (lf 139653412798566) (lf 7449468967)) (node (lf 47833655336967) (lf 1711436586065690684) (lf 47833655336967) (lf 47833655336967)) (node (lf 123709085573265) (lf 3326251) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 102265051635858) (lf 139103053717709) (lf 3416479) (lf 102265051635858)) (node (lf 20670021652) (lf 62129856897103) (lf 20670021652) (lf 20670021652)) (node (lf 12101532526851584983048) (lf 1153061709118554302) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1531274456545771588) (lf 3277119) (lf 1531274456545771588) (lf 1531274456545771588))))) (node (node (node (node (lf 1204357) (lf 990910679573217476) (lf 3375433) (lf 1204357)) (node (lf 2214830097) (lf 1826911) (lf 3383707) (lf 2214830097)) (node (lf 20804059158) (lf 69826438291503) (lf 20804059158) (lf 20804059158)) (node (lf 119310502125705) (lf 17249067249) (lf 119310502125705) (lf 119310502125705))) (node (node (lf 13356032135) (lf 972895731106496662) (lf 3539285) (lf 13356032135)) (node (lf 843815) (lf 53332689952801) (lf 1753174) (lf 843815)) (node (lf 139100905906333) (lf 141303419363537) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906513101) (lf 3293443) (lf 15906513101) (lf 15906513101))) (node (node (lf 1220629) (lf 16846135515) (lf 3309923) (lf 1220629)) (node (lf 7315267629) (lf 13208364209916567371846) (lf 138552693194836) (lf 7315267629)) (node (lf 117111747322053) (lf 8523849851) (lf 117111747322053) (lf 117111747322053)) (node (lf 1712209) (lf 3293467) (lf 1712209) (lf 1712209))) (node (node (lf 712727) (lf 123709890978005) (lf 3482023) (lf 712727)) (node (lf 16040583343) (lf 68727060930605) (lf 16040583343) (lf 16040583343)) (node (lf 12027736546106405347334) (lf 1153060609606910172) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1728595) (lf 3424565) (lf 1728595) (lf 1728595)))) (node (node (node (lf 10000343173) (lf 990910679573102740) (lf 3490121) (lf 10000343173)) (node (lf 10805813393) (lf 69825498701911) (lf 3539327) (lf 10805813393)) (node (lf 12819325107) (lf 140203773452495) (lf 12819325107) (lf 12819325107)) (node (lf 972891882211803272) (lf 17249050865) (lf 972891882211803272) (lf 972891882211803272))) (node (node (lf 4899020805) (lf 14564384981) (lf 3490135) (lf 4899020805)) (node (lf 11678310534) (lf 1585320401323032608) (lf 2064508) (lf 11678310534)) (node (lf 1432213954964701230) (lf 1007715) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 15906480269) (lf 3449251) (lf 15906480269) (lf 15906480269))) (node (node (lf 172037) (lf 53332555817045) (lf 3424615) (lf 172037)) (node (lf 15906250925) (lf 127008828350631) (lf 131955757547606) (lf 15906250925)) (node (lf 14295867589) (lf 16980599003) (lf 14295867589) (lf 14295867589)) (node (lf 53331750395977) (lf 3424553) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 2214764553) (lf 121510733455517) (lf 3506547) (lf 2214764553)) (node (lf 11216124826914795126800) (lf 16175177901) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 127008023109831) (lf 1153060608667254972) (lf 127008023109831) (lf 127008023109831)) (node (lf 6107619411) (lf 3359031) (lf 6107619411) (lf 6107619411)))) (node (node (node (lf 13221798021) (lf 1540282755446358086) (lf 3293515) (lf 13221798021)) (node (lf 1351717) (lf 140202833862875) (lf 117657408552976) (lf 1351717)) (node (lf 4094009373) (lf 1144046262788145326) (lf 4094009373) (lf 4094009373)) (node (lf 1794255) (lf 17248952545) (lf 1794255) (lf 1794255))) (node (node (lf 95118293082253) (lf 15101272277) (lf 3318163) (lf 95118293082253)) (node (lf 1333122667527847944) (lf 9445746396616225063072) (lf 123158724870216) (lf 1333122667527847944)) (node (lf 1564833) (lf 2056419) (lf 1564833) (lf 1564833)) (node (lf 7449731087) (lf 3358995) (lf 7449731087) (lf 7449731087))) (node (node (lf 117108525670547) (lf 53332555767885) (lf 3178861) (lf 117108525670547)) (node (lf 8707709976289488437388) (lf 127008761233574) (lf 139653010145376) (lf 8707709976289488437388)) (node (lf 47834058006599) (lf 2072701) (lf 47834058006599) (lf 47834058006599)) (node (lf 62127843385361) (lf 3244331) (lf 62127843385361) (lf 62127843385361))) (node (node (lf 153933775552520) (lf 123709890928797) (lf 3219847) (lf 153933775552520)) (node (lf 16174686353) (lf 1135039063399170220) (lf 16174686353) (lf 16174686353)) (node (lf 44535120453701) (lf 1720444884832075838) (lf 44535120453701) (lf 44535120453701)) (node (lf 14295916691) (lf 3506487) (lf 14295916691) (lf 14295916691)))) (node (node (node (lf 11208302727) (lf 119311441748167) (lf 3391829) (lf 11208302727)) (node (lf 1368103) (lf 140202699579599) (lf 131951865233436) (lf 1368103)) (node (lf 16980091067) (lf 13577312605488510992432) (lf 16980091067) (lf 16980091067)) (node (lf 6241755205) (lf 3187075) (lf 6241755205) (lf 6241755205))) (node (node (lf 10403094675) (lf 6376104027) (lf 3473761) (lf 10403094675)) (node (lf 1433773) (lf 15839543460) (lf 117661971955796) (lf 1433773)) (node (lf 46734412161093) (lf 137454121795762) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040730831) (lf 3424537) (lf 16040730831) (lf 16040730831))) (node (node (lf 188435) (lf 68725987057693) (lf 3375473) (lf 188435)) (node (lf 11879702695) (lf 7047274569) (lf 138554572243056) (lf 11879702695)) (node (lf 56629748359175) (lf 1711436586065559612) (lf 56629748359175) (lf 56629748359175)) (node (lf 123709085556937) (lf 3178801) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 1286173) (lf 121510330736797) (lf 3441021) (lf 1286173)) (node (lf 20669825044) (lf 62129856897071) (lf 20669825044) (lf 20669825044)) (node (lf 12101532530700077023240) (lf 1153061709118423230) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1531274456545771540) (lf 3178821) (lf 1531274456545771540) (lf 1531274456545771540))))) (node (node (node (node (lf 1204359) (lf 990910679573217428) (lf 3408201) (lf 1204359)) (node (lf 6509830173) (lf 53332690034775) (lf 3441023) (lf 6509830173)) (node (lf 4228358203) (lf 13503584176538181550126) (lf 4228358203) (lf 4228358203)) (node (lf 119311039013061) (lf 17249067233) (lf 119311039013061) (lf 119311039013061))) (node (node (lf 73735) (lf 999917878962077846) (lf 3359063) (lf 73735)) (node (lf 6912532487) (lf 1585320401457348688) (lf 1835104) (lf 6912532487)) (node (lf 1564735) (lf 1153054011731837104) (lf 1564735) (lf 1564735)) (node (lf 14832738501) (lf 3326211) (lf 14832738501) (lf 14832738501))) (node (node (lf 172051) (lf 16846151899) (lf 3342691) (lf 172051)) (node (lf 4094009381) (lf 13208364209916567371814) (lf 139652204838996) (lf 4094009381)) (node (lf 13758963909) (lf 8389615707) (lf 13758963909) (lf 13758963909)) (node (lf 53331750412361) (lf 3211553) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 5838659591) (lf 139103322218715) (lf 3506545) (lf 5838659591)) (node (lf 7583703087) (lf 1639371844329504812) (lf 7583703087) (lf 7583703087)) (node (lf 118211393167559) (lf 1153060609606910140) (lf 118211393167559) (lf 118211393167559)) (node (lf 5839167571) (lf 3473717) (lf 5839167571) (lf 5839167571)))) (node (node (node (lf 11074084997) (lf 1761367) (lf 3539273) (lf 11074084997)) (node (lf 123705863938193) (lf 69825498701903) (lf 1179664) (lf 123705863938193)) (node (lf 1548349) (lf 140203773452463) (lf 1548349) (lf 1548349)) (node (lf 181425459019852) (lf 17249050849) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 139273) (lf 123709622509769) (lf 3539287) (lf 139273)) (node (lf 2617548809) (lf 9445746397716005191888) (lf 2080894) (lf 2617548809)) (node (lf 17114325179) (lf 1007699) (lf 17114325179) (lf 17114325179)) (node (lf 1695823) (lf 3514795) (lf 1695823) (lf 1695823))) (node (node (lf 5704425477) (lf 68725987057755) (lf 3457383) (lf 5704425477)) (node (lf 12684992677) (lf 131407143297191) (lf 139652339056726) (lf 12684992677)) (node (lf 14295801989) (lf 16980598971) (lf 14295801989) (lf 14295801989)) (node (lf 62127843418185) (lf 3457321) (lf 62127843418185) (lf 62127843418185))) (node (node (lf 1261025489326342152) (lf 139103053766813) (lf 3252619) (lf 1261025489326342152)) (node (lf 11879702673) (lf 16980484301) (lf 11879702673) (lf 11879702673)) (node (lf 963883583378350214) (lf 2089087) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 5839151123) (lf 3408183) (lf 5839151123) (lf 5839151123)))) (node (node (node (lf 2617434119) (lf 1540282755446358038) (lf 3342667) (lf 2617434119)) (node (lf 368677) (lf 123710025162959) (lf 1277980) (lf 368677)) (node (lf 8389107757) (lf 1974385) (lf 8389107757) (lf 8389107757)) (node (lf 14631420108) (lf 2105585) (lf 14631420108) (lf 14631420108))) (node (node (lf 7674638247921714299016) (lf 14564368585) (lf 3375457) (lf 7674638247921714299016)) (node (lf 1333122667527831560) (lf 23757373539) (lf 126457259802696) (lf 1333122667527831560)) (node (lf 1548449) (lf 2056403) (lf 1548449) (lf 1548449)) (node (lf 100949364644900102929432590) (lf 3490067) (lf 100949364644900102929432590) (lf 100949364644900102929432590))) (node (node (lf 117108525670533) (lf 68725987057749) (lf 3309933) (lf 117108525670533)) (node (lf 4228259887) (lf 130857387475110) (lf 131956831289446) (lf 4228259887)) (node (lf 56630151028807) (lf 68726792364093) (lf 56630151028807) (lf 56630151028807)) (node (lf 123709085573321) (lf 3260715) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 153933775536136) (lf 139103322218701) (lf 3375485) (lf 153933775536136)) (node (lf 12483715218) (lf 1957999) (lf 12483715218) (lf 12483715218)) (node (lf 40136939708425) (lf 1720444884831944766) (lf 40136939708425) (lf 40136939708425)) (node (lf 14698602707) (lf 3522871) (lf 14698602707) (lf 14698602707)))) (node (node (node (lf 13355786375) (lf 122610110881991) (lf 3424597) (lf 13355786375)) (node (lf 385063) (lf 1008928926708973774) (lf 139648446742556) (lf 385063)) (node (lf 139100906021021) (lf 111225344864161882050265136) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315497029) (lf 3195139) (lf 7315497029) (lf 7315497029))) (node (node (lf 12013707411) (lf 6376087635) (lf 3490145) (lf 12013707411)) (node (lf 1532077) (lf 15168209060) (lf 123159530176596) (lf 1532077)) (node (lf 46734143692805) (lf 2105561) (lf 46734143692805) (lf 46734143692805)) (node (lf 14966972615) (lf 3473689) (lf 14966972615) (lf 14966972615))) (node (node (lf 5838659603) (lf 68725718556749) (lf 3408241) (lf 5838659603)) (node (lf 12819226791) (lf 7584161865) (lf 139654083887216) (lf 12819226791)) (node (lf 56630687948871) (lf 14020088513050138345532) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506252353741) (lf 3309873) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 88521223397525) (lf 139103053717661) (lf 3473789) (lf 88521223397525)) (node (lf 169328817504276) (lf 69826572574799) (lf 169328817504276) (lf 169328817504276)) (node (lf 12101532530700077006856) (lf 1153061708313116862) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1531270608053633044) (lf 3227973) (lf 1531270608053633044) (lf 1531270608053633044))))))
set_option maxRecDepth 65536 in
private def p2337835 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ea271c1590429 0xaa41dec3bd08e2 0x139e1a2837689cb 0x7ea274c1e7042d) (w 0x30a0fdc359065e 0xdda097c12f0262 0x109c10d4131865e 0x3ea1bbc3b90766)) (q (w 0xa7411044eb80a2 0x13be242842689db 0xfb2278c21b080a 0x13d61dc84f3890a) (w 0x13e603884f78206 0x10e423cc47b08f1 0x4ac04f810089f7 0xe8c1ea80bb09fb))) (q (q (w 0xde227fc0010742 0xf403d4501866e 0xfd4081403d80fe 0x2203fc42d075e) (w 0x814103801300aa 0x140e1a5836480ab 0x120a282c1e703f9 0x59c1134507890a)) (q (w 0x11e422f4509852e 0x3ea285c31b06b2 0xe04281450d8096 0x130c17584c48a07) (w 0xd2c1c183688a1f 0x109c242841a8a23 0xe241c884e0884f 0x145624284368a27)))) (q (q (q (w 0x11ac19945178906 0xb8418f446b8766 0x146623883e4863f 0x10ae22784650855) (w 0x10e428dc47b0839 0x10fe220843e8a3b 0xdca28fc471083d 0x148e10a8521865e)) (q (w 0x1172292c34b06cd 0xbac1b6445d890a 0xf6421a84148a4f 0x148a294c0bb031e) (w 0xf6a0d9c1b3036a 0x30a0dac0bb0752 0x9f40cb43db869e 0x11ec1f1426d84da))) (q (q (w 0x14ae22083e88a47 0x14b60ff80fd0846 0x1122297c4410845 0xd341244449890a) (w 0x14ce17583268a63 0x2ea137c26f032d 0x117424143d987b2 0x90c0d3819688bb)) (q (w 0x2b406080f68907 0x10c0a780088a6b 0x69c0cb8245067a 0xafa122c2070412) (w 0xec00480130022 0x9160f88223048a 0x3ec29bc51908f9 0x97408c853986ba))))) (q (q (q (q (w 0x9b402a453b8096 0x6ac0d382ba80ab 0x65a136c243032e 0xcf4123853d829a) (w 0x8140098009007e 0x7c4122826d040e 0xb34012816f0962 0x51402b820c848b)) (q (w 0x7d40cb800904fa 0x8220a2c05503e6 0x120c10341f58292 0xf2a123c2230412) (w 0x22136c3e308f6 0xfc123427d8076 0xfe0f885350086 0x940b781f100a9))) (q (q (w 0x91e04a82bc8087 0x85424384710851 0x10ec23884088853 0x10ee155817d0813) (w 0xfc2241c34b06f1 0xe821f8c48708e2 0x41ea853f88de 0xe741fe81428a83)) (q (w 0xbd22a1c18f0822 0x151615d82bf01a2 0xf3623084710799 0x63c000853f0825) (w 0x13ee27d835c8a7f 0xfb40824547855a 0x15122a5c3b30a93 0x11ec203454d829e)))) (q (q (q (w 0x494061441d883a 0xa04137411f823e 0x9be1d483a6824b 0xe9e245843f054d) (w 0xea61d584390551 0xfd4216c4410859 0xe741fe81408a9f 0xcf20a0c18f0822)) (q (w 0x14c0fe4551869a 0xbbc0cb455384b2 0x155e10f83408aab 0x942acc0df0159) (w 0xf8c04483a88ab7 0x95c0f380fd092a 0x11f41ac43a980a2 0xea40fe841f075a))) (q (q (w 0x2b407080dd006e 0xaec04a82e1035a 0x60c0288257057e 0x87c11d81850302) (w 0xd0c1a881970682 0xa140df855b06f6 0xb3416780250542 0x74c156403783f2)) (q (w 0x6162ac837e81c3 0xde1678025006e 0x6120d6c4fb0551 0xd0411b816f037e) (w 0xdfa0c2c025097a 0x8b41a0421f8aae 0x61420fc4a30753 0x6fc1a8829e830b)))))) (q (q (q (q (q (w 0x83c2ac837f06f6 0xb3c01282a1030a 0x60c19484c2830b 0x3740564183846e) (w 0xde01b8184853f 0x2ca0c2c3530185 0x10341d783d1048e 0xcc16f81d302fa)) (q (w 0x37419484cd05ea 0x6440dc80ad017a 0x12f411b816f0966 0xb3c012809d02a6) (w 0x91e1a08355059a 0x86c1a9c54f0209 0x13ee146849580ca 0xec4207455782a6))) (q (q (w 0xcc16f83f702fa 0x19425d810503a6 0x54c2ab84c7046e 0xca427d84de8aaf) (w 0x155c0c1816f0372 0x2740a980ad01ba 0xb3c1a08247004a 0x1566220840c848f)) (q (w 0x1dc1e1c3b10785 0xdc20f82468ab7 0x80428f847c806f 0xafc170813b06b2) (w 0xcbc0fe4247857a 0xebc23e842306ba 0x147e1f283e9075a 0xe861d183a10001)))) (q (q (q (w 0x3ea1d1c095048d 0x4ec15d451f8a3e 0x108c1ac820105c2 0xfa41d683af08fa) (w 0x1441d180fd07ca 0x87429a833c8abb 0x6a40a8823b000a 0xaf415f83410302)) (q (w 0xebc1f480fd012a 0xcbc1a181fd0846 0x5e20c0c1f9004a 0x15720fcc201083a) (w 0x95c16682a10302 0x3f201bc03700a2 0x11f41d683e50746 0xf8c07e418186b2))) (q (q (w 0x37c06e81388543 0x108e27280768747 0x1d2272c1c50651 0x5404d4535805e) (w 0xe7422a82e68abb 0xfda173c18f0822 0xb7c0be43f78762 0x157e019845583a6)) (q (w 0xfaa2b0c05101f9 0x74c0fc43b18762 0xfae2a080ba83f3 0x11f41d683e50ac1) (w 0x5415d82e106b2 0x25405680bd0136 0x941a28051048e 0xa82123c257059a))))) (q (q (q (q (w 0x4ec1d582bf012a 0x137c22a81f9080e 0x12ec0198051072e 0x54c123838904ae) (w 0x7e601b816b059a 0x63a123c3d50175 0x119423142a18826 0x13721eac43d075b)) (q (w 0xeea1f2c381070a 0x542209c3e308f6 0x33c04d4463802a 0x102e232840a88f7) (w 0x115403b847d877e 0x125a2a0c0510066 0x20c04383a30246 0x54c1c880ad0a82))) (q (q (w 0xef415643a3804a 0xe8c250454180ee 0x26427f43a382d6 0xcfc29984aa8ac7) (w 0x9405680dd059e 0xe441a040dd8746 0xeea06ec0dd0747 0xe6c00045338a36)) (q (w 0x374256439b873a 0x11941e740dd83f2 0x8621cec3bf03f3 0x159603283cf86a6) (w 0x2740a9856783ce 0xdea06ec0dd094a 0x104c07e45698696 0x60c0dc816e8ad7)))) (q (q (q (w 0x137a194c3170652 0x6fc24a8483051a 0xca40a9818302de 0x12f20c1c341041e) (w 0x133225ec16b046e 0x60e1a081830652 0x18409480e90ac5 0x40405a80b300ba)) (q (w 0xebc1f683d1020a 0x1154202840d0766 0x133c194c03305be 0x8dc0c185570966) (w 0x15a41a08153045a 0x130c28783268307 0x13ec25e84b10652 0x37c2b48183098e))) (q (q (w 0x54c1a0829f015a 0x3741678025013a 0x374251418386aa 0x1141258206853f) (w 0x9ec1358196864f 0x60e1c8818284d7 0x127213dc14f057d 0x54c1cb80550652)) (q (w 0x137202ac025013a 0x15429d83970652 0x7c4116809d02a6 0xd0c01f833c80ab) (w 0x8b40f8824500aa 0xb34012816b02da 0xfe14f818301ba 0x27401f84fb0949))))))) (q (q (q (q (q (q (w 0x8dc0a2403f82a6 0x10a02ac02502de 0x10e02a816b045a 0x1561e0852b01f5) (w 0x134014825b0a7d 0x3760388075055a 0x5ac15681d30975 0x15941d584cf0872)) (q (w 0x14ec07d832f07c6 0x5160a9804b0232 0x74c2a485150559 0x5a426784bb00ca) (w 0x51424f804302da 0x3720a2c29f013a 0x15241d983b9086e 0x159403281d303de))) (q (q (w 0x5b40b484cf0976 0x93c24f8043035e 0x2740a9814504ba 0x1b407e40dd853e) (w 0xaf409d809502f2 0x11dc1ac82e10a8a 0x15241d983e1080a 0x1940e9832f0546)) (q (w 0x133c25d8565092a 0x10c0c8816d02d2 0x137c06e8087093e 0xfc1c483970a26) (w 0x60c166809d02a6 0x11f403a403f853e 0x1b60a7820c8087 0x60c01f80370959)))) (q (q (q (w 0xfe2ad8442806f 0xf2206ec55d0575 0xd6a0a2c3ed090a 0xc720b5c2e5022e) (w 0xc04073837308ba 0x8e424a84c882f3 0xa140df834102de 0x2b406f821f06fe)) (q (w 0x37e0128153013a 0x37a0c1c2390681 0x131a06fc2cf006e 0x8c411a84cf0ace) (w 0x27426a81530682 0x26a06fc03701be 0x6a415e421f85e6 0x15142ae82bc8473))) (q (q (w 0xf3405a424585ea 0xe1c01b84a684bb 0x63206fc0df095e 0xe7403b400f801e) (w 0x63601982df016a 0x5a60b681690475 0xa7e16f80330169 0x864166c3310589)) (q (w 0xbce17c8372859f 0xc761b9845d0641 0x5fa194c2b905a9 0xa4c110439d883a) (w 0x109c0fe43ab83ee 0xbc24843af89d2 0x110422843b38066 0x70418a43cd881a))))) (q (q (q (q (w 0xf8e19682c487a3 0x113a18ec3450639 0x9a415843ed88ca 0x54c16a42698526) (w 0xbac1b3440d813a 0x130c17c84c0884f 0x13340ac84b8889f 0x11f609d817e88cb)) (q (w 0xad224ac1d502fd 0x9bc000449d834a 0x6160c2837a84df 0x124e24980eb0985) (w 0x12ce25c80eb0921 0x81a226c4710899 0x474061447184e6 0xae4168411d8242))) (q (q (w 0xebe0f383ae897b 0xb061b283350581 0x6ca264c22f0a11 0xe9400041b38522) (w 0x61cf8000874b 0xe21cfc3b50071 0xf4c05d4039876e 0x2ee1eb80ba876b)) (q (w 0x63a1dbc411031d 0x105c0c743d3882a 0x6de20c81b6831f 0xada1ebc447056d) (w 0x11b419942b7888a 0xe7e242839e8667 0xf020dbc485036d 0x110401c43c18882)))) (q (q (q (w 0xed623983b48073 0x21dbc473076d 0x11bc1ff400188ea 0x1006237840087ff) (w 0xf1205dc45b0175 0x10d41d243c5886a 0xf4e21a83d2874b 0x104624683f70205)) (q (w 0x86c0f7815b0741 0x7a429f4415842e 0x74c0bf441783d6 0x1dc29982008833) (w 0xda406683da886b 0x29c1f540cd86da 0xd2c1be40a78142 0xfae02e83a087b7))) (q (q (w 0x7460e581d1031d 0x11a2220c3370449 0x115c17444458786 0xa6c0cb42e987a6) (w 0xfe605d83f887a7 0x412223c1ab06d1 0x1841f544578146 0x4b405d83fa87d7)) (q (w 0xd241ae40bb820e 0x3b41da83dc825b 0x5c00c82c8876b 0x66019817c802f) (w 0x89a1eec1c702f9 0xfee02d8153050a 0x3cc078812f0309 0x29405940f18716)))))) (q (q (q (q (q (w 0x6161fb84528167 0x116e14782890541 0x11a60f8822d040d 0xaaa236c3810a49) (w 0x59c0cb43bd877a 0xb4407180ac82cf 0x394189446f85aa 0x111e223846c8627)) (q (w 0x882236c1bd0629 0x2ac082447382a6 0x121614d822088eb 0xdbc16880df05a5) (w 0x13360e0817081bf 0x142a27dc1d3054d 0xd7a284c2f9068a 0xe0c2b4435f865e))) (q (q (w 0x88c0df81708a1f 0xb4401b82d2837f 0x144e15c82bc806f 0xca228ac2b90575) (w 0x7c4112452b82a6 0x48c13f85108a67 0xde15c80368a77 0x151602f806304dd)) (q (w 0x1526150818f082a 0xbfc0aa81b3036d 0xb120d9c50709de 0x117418d41b78856) (w 0x10ae17c82f305ff 0xdf222ec1f10409 0x112416745578712 0x10140be42cf89de)))) (q (q (q (w 0x8f411f81fc8ab7 0x158e0328218847f 0xac22b2c2b90679 0x4c10345678732) (w 0x12c0384013840a 0x78c11782ae840f 0x15c0a5820c83c7 0x15a602980fa8297)) (q (w 0xd9a068c0d10135 0xd9e178834b0242 0x88a0edc1db0565 0xe041ed456d845a) (w 0xcce21683328adf 0x8e11080230445 0xd022b8c1f1045a 0xdf22b9c231072a))) (q (q (w 0x8a189c3790626 0x12741b64379866e 0x15d615c82be893b 0x8a298c2930a61) (w 0xa14155457783ee 0x11760a4845c8af3 0xaea2bdc1f70445 0x34619d82bf01a2)) (q (w 0x157219dc2350681 0xcd415e82bb019e 0xe34175852706ca 0x99c0fb8530819f) (w 0x75c0ee81968a4f 0x14c6032810283af 0x424061457d89e6 0x30e1b4836501a6))))) (q (q (q (q (w 0xd72069c1f70909 0x19c22b4109822e 0x115e1ec83a500cf 0x45c07c80c906c1) (w 0x85a1b0c4790a46 0xbc03b44858a42 0xd4e1a98216805f 0x14860f8822b03e9)) (q (w 0x15fe17b828506fd 0x14122c0c3f106e9 0xc2406f450584ae 0x80e10185148b07) (w 0xad2185c30b0239 0x9dc24e41bb8376 0x15b60f8856c893b 0x11721b3c38306cd))) (q (q (w 0xd2c223422b8456 0x6ce14881b2888f 0x6ca148c381088d 0x9540c741b38392) (w 0xf5c2354447849a 0x6a60d4836c87af 0xaf422ec1a708c5 0x7bc02f82188b0b)) (q (w 0x564162405f82b2 0x161e0328072858b 0xba20ddc1bb0561 0x162618d8321018a) (w 0x6e00d801f044d 0xd0200fc40302c9 0x74c1904403871a 0x163604681388b17)))) (q (q (q (w 0x4ba2c7c3f70209 0x1604080436786ce 0x2a4182812b0b03 0x69e0d381a88153) (w 0x126a0d4c30b0a1d 0x98a185c0510096 0x14fa1dbc3b70862 0x10040b2449b827a)) (q (w 0x29408041658542 0x164602880728a7f 0x152a2c9c2e50a51 0x19410d459580ca) (w 0x11f6019847c8b2f 0xaf200fc26f003d 0x54c22a40dd81ba 0x9cc0f8801288ab))) (q (q (w 0x166e01980b68b33 0xa9a2cec2fd0a51 0xee22cfc1d3051a 0x10a417942cf859e) (w 0xcc422682c48853 0xbe41798429090e 0xfc07042c582b2 0x3861f58246807f)) (q (w 0x1c2214c28d0b2d 0xc0c1b9444d80ba 0xcc0bf4487851e 0x91c05183a08b2f) (w 0xaac12781d08b43 0x44c1ad45a38552 0xd1417945a58692 0xc84062831a8b4f)))))))) (q (q (q (q (q (q (q (w 0x15e02b806c8b53 0xbcc036c32d058d 0x9c03945ab85f2 0xdac1a183728b5b) (w 0xdce04884a686d7 0x50200fc0a3003d 0x1cc0d8800b02ee 0x674274823f0432)) (q (w 0x2e0f381fd03fe 0x65a08dc3f90235 0x31405b4141852a 0x5de04b84fe818b) (w 0x91a1fcc3090979 0x3e225ec0e901ce 0x9e424b44ff8226 0xdc41eb4279895a))) (q (q (w 0xdc60828103014a 0xc2615c830905a5 0x26a1ebc0a50595 0xd2423542f185e2) (w 0xdce1b9849688d7 0x65a2d7c2570959 0xbf419045b183c2 0xc8609f849a85fb)) (q (w 0x126e024804f04dd 0x2a064c0c901f1 0xfd428d83c1085a 0x5542ad442d87de) (w 0xbe41f141b38366 0x156e171859287c7 0xa0a06dc0db06e9 0xa403942438486)))) (q (q (q (w 0xb5e17b82d68507 0x164e032842d0a61 0x2a230c51908c1 0xfa427783c10a5e) (w 0x194275800b87c2 0x274082451980a2 0x97c12985288b67 0x41406c80ba84a7)) (q (w 0x138c19681b68b6b 0xa9a0dbc2c502b2 0x13aa196c1fd0a3a 0x54c16b451d821e) (w 0x77e0ef819685af 0x31e08380c70235 0x1c2083c2f9036d 0x47c1b4411b8772))) (q (q (w 0xc6c1ea82aa823f 0x5de04c8176836f 0xdf2018c0310929 0x48c28843d586ce) (w 0xdec0e183da892b 0x22429a437b8696 0x1574079832a87b7 0xae415d82bd030e)) (q (w 0xbe044802e830f 0x1ca29ac0510b25 0x10bc2b083c3015e 0x194274800b06a6) (w 0xee2274c05103ce 0x2bc0da807306e2 0x4ac0828561012e 0x14d4216800b0252))))) (q (q (q (q (w 0x13a402881e700ca 0xdc61c88182815f 0x158404f80970175 0x2c08281030a32) (w 0x1440578065085a 0x2be0bb80fc8017 0xafa05dc41300e5 0xb52081c2bb05e2)) (q (w 0x155429240218042 0x474187850e857f 0x12342d5411d86ce 0xd040c3858485e3) (w 0xaf20c3c2b90a2a 0xb5a065c0dd0196 0x69c23142d7813a 0x109c19a82bb057a))) (q (q (w 0xd9219ac2eb071a 0xac2140c2ef0502 0x1d20a0c1bb0282 0x5440814027804e) (w 0x1e2213c0030827 0x4ec08142418482 0x118e17d859c8207 0x166207cc09701f1)) (q (w 0xb7c01842298452 0xb1616c82c48063 0x6ca083c2d9020d 0xa040cb41b38392) (w 0x143e01985868503 0x146616f82dd09ad 0xee20c2c1850591 0x26407e45258a96)))) (q (q (q (w 0xae418680de8a6b 0x15761d683f281bf 0x1c22c2c2370681 0xe3c19d437786ee) (w 0x164e26184d30b0f 0x8ea2ccc00b0945 0x100c17580cf0406 0x80c19d81868407)) (q (w 0x61e1c682eb019e 0x832101c587094d 0x460a7827b0022 0x33609c80ef0199) (w 0x1212077c4610635 0x141c214854b05ae 0x836146806509de 0x4a410b81ef015d))) (q (q (w 0x2be08280a3051a 0xb7c0bd80030205 0xb4c0a981c102de 0xae40c383290b26) (w 0x115426f410382e6 0x8ee0b981870652 0x15bc142852b0435 0x27408180af0476)) (q (w 0x102c2988105024e 0xefc29184f309de 0x143c01983bb0772 0x2760058065041e) (w 0x128c1c885850941 0x13bc057857c8207 0xeec1dc852309e6 0x2c04e8102815f)))))) (q (q (q (q (q (w 0x40e13f811e813b 0x11f208fc1b9032d 0x7b4150820b039e 0x73e10b841503ca) (w 0x115a013c063004d 0x12f405b423b812e 0x1fc1fb812902ee 0x56c0e783a1085e)) (q (w 0x1941e484050abe 0xcc16f81b3051a 0x83421b407f841a 0x11403f824b0b3e) (w 0x1fe2558047009a 0x13bc2a5801f0851 0x39401b401f80ca 0x124404680cd0266))) (q (q (w 0x6bc00f83b907b6 0xd3410581a7032e 0x48c1b48337069e 0xe442c2849904fe) (w 0x114161820300fe 0x11c026804b06de 0x61a00fc065013a 0x83c00f8403046e)) (q (w 0x1d200fc4af0b32 0xc3c081407f877a 0x129c1a58381006e 0x12c2c3801f092e) (w 0x7e00584a3013a 0xdea046c38f0681 0x154038409d86ce 0x194043804b016f)))) (q (q (q (w 0x48409781a8819b 0x4860f9833c8207 0x5f208dc54b0235 0xcc40c240438086) (w 0xb52099c3cf020a 0x2bc28741858b66 0x19409940af80ca 0x4ca0c3c0a50267)) (q (w 0x1620d3c0a502b2 0x15ac28741a98076 0x12e416d84b6835f 0xb740d341b38a32) (w 0x73e093857e834f 0x41e162832f020d 0x742015c02b0a89 0x80e15582a904a2))) (q (q (w 0x6160a982130309 0x9ba103c065040d 0x159a105c04d008e 0x27c2d042138122) (w 0x9ee16f858a84a3 0x13412883eb0209 0x9405642a9808e 0x1ea056c2d305a2)) (q (w 0xda4020810b0102 0x1ee00584a48083 0xac41a680410af5 0x2c252852704ce) (w 0x924085803c8083 0x99c1a681f308e2 0xac41a683690946 0xdb201ec04104ce))))) (q (q (q (q (w 0x76a020c2ef026e 0xa4c01e4081852e 0x42e2208364807b 0x332034c00300d1) (w 0x58409941378232 0x9418441338156 0x45c07c402587f2 0x41e146810681f3)) (q (w 0x144a0b0c29d07a5 0x7ac0fe41db85d6 0x926142847283e7 0x97c09e82e303f5) (w 0x12402783a483f7 0xa3c2ad83588093 0x38c18a404f8512 0xbc212fc2d505a2))) (q (q (w 0x99e1f983f707da 0x812162c0330b21 0xa4c01142d3846e 0x86619782188047) (w 0x11aa090c3510241 0x11c00042d583da 0xab612d82ac8003 0xcc03f42d7839a)) (q (w 0xbc6052810480ff 0xe5c1a0430980ca 0x2ac2928074861f 0x2f418a40ab8052) (w 0x994138811e867b 0x89a1a6c2b10566 0x2ca0e1c1c10386 0x8423740b38066)))) (q (q (q (w 0xd3e08982508043 0x50a0b2c1b102c9 0xe5415741998332 0xec29041b183b2) (w 0x1654206821a8077 0x4120ecc06509de 0x86e05282db04ce 0xd0202cc00300b1)) (q (w 0xf3416543678462 0xeba165c2dd0abe 0x163c240436f851a 0xe3620884e686f7) (w 0xebe16f80e90645 0xe3614680650719 0xd9a0c1c3990305 0x15dc0b843678732))) (q (q (w 0x940b740d381a6 0x55c190402587f2 0x1404276415d82ba 0x8820dcc1bd0372) (w 0x11d20dec22d03e2 0xe0c1ea4017802e 0xf361c1809c877b 0xa9a1e7c0f50b19)) (q (w 0x10ea0e3c28f038e 0x8941118153050a 0x15c413e856c8447 0x9f61388196844b) (w 0x5ea02cc00700b1 0x15520bdc17d0332 0xd44189417d8536 0x30c07284828333))))))) (q (q (q (q (q (q (w 0x11a2061c34b06fa 0x7c41168013044a 0x6026800081cb 0x65a1a8c1f70aa1) (w 0x128a090c30d0242 0x14f415d407b80f6 0xc3410f8574861b 0x20210fc2b90a7a)) (q (w 0x11740ed40938126 0x8a0edc2eb0a2a 0xa740dc402383ee 0x2ce16e80b28373) (w 0x2aa08dc0650235 0x8f41ae40ab80c2 0x18424d41f7868e 0x113211ec07700ea))) (q (q (w 0xb4014826f0936 0x4642864029847a 0x158c0b28216847b 0x16c415a416580ca) (w 0x5c2040c2690102 0xabc1bc822103ba 0xaca0eec3370322 0x68c15942eb8372)) (q (w 0x6ac28a41a38562 0x5be0b7846e8357 0x86e032828d0435 0x7f40f481eb0641) (w 0xa4412142b18402 0xcc21142438a22 0x1c401580768523 0x63c0e882ac8057)))) (q (q (q (w 0x1c62d1828b050e 0x920c7c15507b9 0x66c1ac402581be 0xeba0cdc25b054e) (w 0xb40bf41d185ca 0x5fe0308282805b 0xbca0ccc1950331 0xa6c0cc428387c6)) (q (w 0x45c1b785b4855b 0x95c07d80650a62 0x141421283b107ee 0x161403d42b380a2) (w 0xc3a172c4ab072e 0x128425582e50466 0x3e429b810885cb 0x78e14981e28213))) (q (q (w 0xc52004c00d0011 0xbd2006c3970712 0xae42ba82bd029a 0x76c06742f58136) (w 0xc3620e820083b7 0x684006832b0629 0x5405e81510322 0x5615d80cb01ba)) (q (w 0x442a6814f0355 0x8c401e40118572 0x8c4253403d871e 0x53e0f082b48197) (w 0x10a0a8c27f08d1 0x88c02d807f0492 0x6142b140438066 0x7fc20d84ef03b2))))) (q (q (q (q (w 0x1fe03281e7085a 0x740c5832508d9 0xae4194846f01c6 0x11bc0c88426803b) (w 0x38e15c83d1062a 0x8120c2c2930a79 0x15ba0c5c1f1045a 0x43614d8351021a)) (q (w 0x720c8c3990681 0xd0415c80ad07a2 0x6ae08b834e803b 0x3dc0908193043d) (w 0xc440714121817e 0xc7c15e40e381be 0x3f420c80950162 0x10841d8840b075a))) (q (q (w 0xb7c0e98201084a 0x76605e82f48163 0xcf20f0c2390ae9 0x30a0ffc0dd019e) (w 0xa140de40c38702 0x53e047814e843f 0x70a040c08f0101 0x782010c16d0042)) (q (w 0x13c40c7416d8572 0x12920c7c28b02aa 0x4340cb41c38466 0x78611984a0821b) (w 0x1292111c00501ed 0x7860f0801f803e 0x8e615c800302dd 0x7840b981930825)))) (q (q (q (w 0x1415c801f045a 0xcfc1b240f781ee 0xce407b819705de 0xbbc28181fe81ef) (w 0xdc07b8351032e 0x159207bc01f0572 0xbbc1b184130446 0x97c05e821d01ba)) (q (w 0x8b40f08173062a 0x90a0c9c2b9003e 0x64c1a583bd023a 0x8b411880f7024a) (w 0x76a07bc037003e 0x7c11681e102e6 0x47407b84a6823b 0xc5207bc01f0462))) (q (q (w 0x37405682ef021a 0x3dc06080bf0572 0xb42056c11d003e 0x474056816901c6) (w 0x8c40f081730572 0x1ca00fc01f045a 0xe8a056c3f50782 0x13d4162401f803e)) (q (w 0x91c12883eb020a 0x3061c48340817f 0x5b40d2800f0135 0x2f412280dd028e) (w 0xae400f80c1003a 0x6740b2400f861e 0x19c11f852d03fa 0x13cc02884e903ce)))))) (q (q (q (q (q (w 0xfa429783e109de 0x70c007401d8ac2 0xae409d807e8137 0x14400e80950aea) (w 0x128c04d81730586 0x12b2007c00f046e 0x764006401d803e 0xdc1a080110042)) (q (w 0x8b4187801f0572 0x3c00a82bc801b 0x3425140118572 0xb8407780fc802b) (w 0x4ec2ba8515012a 0xae40e982df0162 0x95c028803705ee 0xd1417081808043))) (q (q (w 0xdc15c84af0022 0x12aa008c25700a2 0x5401080110b06 0x3615c800d003a) (w 0x34008c00f0941 0x341b384a6801b 0x9041cf400d894a 0x26411d841503de)) (q (w 0xf6415483c5035e 0x41404f84ef048e 0x98a00ac06509e6 0x10cc15b807105aa) (w 0x11c1d083a504de 0x2dc04c835d05c6 0x13fc1a484eb0b4a 0x3e403380150226)))) (q (q (q (w 0x11e42798443047a 0xeec1dc83c30a46 0xb0c008803300ea 0xeda010c00d00ca) (w 0x5ec0f6841902aa 0xadc1fe846b0286 0xb8c02383a50736 0x169407d809906ba)) (q (w 0x44c27f834909d6 0x102c07c8067002a 0xefc291847909e6 0xb7c01983bb0772) (w 0xc8c0cf814280eb 0xb7c20583ad0062 0x98a018c0eb03aa 0x11fc2d2835d05c6))) (q (q (w 0xd24089808b0062 0x96c171850a8063 0x74c0c783070542 0xff423581ed0062) (w 0xf1c22c8433056e 0x41d083a50736 0x13cc29880670252 0x19416282df0066)) (q (w 0x1d4287804d008e 0x1062000c3490172 0xc60c7824f0a86 0xe9410b82b70665) (w 0x98c0ad81ed03ee 0xd741fe843102f6 0x6418c80b480cf 0x19c1cd815b0146))))) (q (q (q (q (w 0x16941ae82e30062 0x423b83c9080a 0xb7c01981130692 0x1340238065058a) (w 0x5ea000c0750a1e 0x12f41ff83a102b6 0x9441e48405016a 0x5616f8033002a)) (q (w 0x25c07c826d0b35 0x8f2018c2df01d2 0x52033c04b0176 0x143c02682c5008e) (w 0x19c01880750002 0x3416180650066 0xcec25140018042 0x860a78140802b))) (q (q (w 0x482000c0010021 0x8e40b782f5000e 0x4256400781be 0x153c20a4001803e) (w 0x13403282470552 0x45c064835a8023 0x2c1ca80148063 0x440574015801a)) (q (w 0x4ac23b83e10062 0xa341c6820d0252 0x12bc00684a7068a 0x41728015003a) (w 0xda008c0010956 0x7c26182b9000e 0xacc000820f001e 0x940068011003a)))) (q (q (q (w 0x34008820f001e 0x83c0078024800f 0x130a007c00d0022 0x134c1c3833b0016) (w 0x40068007001e 0x1e25480018022 0x52a006c05500dd 0xd340de400f84fe)) (q (w 0xa540cc40118462 0xe9c2d340158002 0x9ac29e818a803b 0x13b40e08482803f) (w 0x11c01c4025853a 0x65414d80d28063 0xe600084c0806f 0x3fa02ac0610b59))) (q (q (w 0x13f40704067812e 0xcc4163406f820a 0x2b4082407583fa 0x22e026853480ff) (w 0x25c080812900dd 0x7e4059806f8132 0x26e1f083e709e6 0xe601c800b0995)) (q (w 0x9940cb803b0991 0x2201dc22b04e2 0x5240fa81890036 0x75c0b3829703e2) (w 0x9c4132822f032e 0xbaa004c03b0456 0x148c07d401b8532 0x27e04b80c48077))))))))) (q (q (q (q (q (q (q (w 0x14bc240835f03f9 0x1b2051c3e90762 0x14fc1f9858107da 0x39c17e406d814a) (w 0x81402b80d0815b 0x9c10540578292 0x852013c0710056 0x57c2778449059a)) (q (w 0x80a015c28b05f6 0x7a038c443036a 0x14741b5401f804a 0x2be14e817c804b) (w 0x5c2058c1c90635 0x8e11883ab0046 0x88415781dd023d 0x6c0cb40b7866e))) (q (q (w 0x654011401b8346 0x1403440238002 0x1a62c3807a800b 0x20c04282790acd) (w 0x123c25580eb031a 0x24c14b84a300a2 0x158203dc0a50462 0x148c279808580de)) (q (w 0x12cc05a83cb0792 0x29403d84b10976 0x24c0d983b3013a 0xe4c1aa82310ae6) (w 0x1a4161858706e2 0xe4c020407b800e 0x8c0cb404184ee 0x10603d83710082)))) (q (q (q (w 0xc00281710215 0xad40d082c108f6 0x65c13b849d05de 0xe4c0008231007a) (w 0x1a4020807b06e2 0x1603283768007 0x13cc28380db0201 0xc9c1ae403d8256)) (q (w 0x131c00584ce8083 0x1ee17f837480d3 0x1282049c2570945 0x10407d40b9820e) (w 0x352020c52308f2 0x4bc09c40bb81e6 0xe1c00a40bd8716 0x3160008312802b))) (q (q (w 0x82056c2db0159 0x7cc1d24021811e 0x114414140498092 0xbec058408f8916) (w 0x7e0f8801e8163 0x87a064c1bf0a65 0x7c406440d382a6 0x35608980fa8193)) (q (w 0x3460a480d105a5 0x138c0f6808b0a91 0xde4266822081b7 0x3761be837f066e) (w 0xd2c1e682ad0501 0xab415f40df8706 0x125a070c383079a 0x1740d540df81be))))) (q (q (q (q (w 0x12f2071c2c5053e 0x38e16280e307d6 0x4b2070c10f01c1 0x39c13d40e98226) (w 0x31c07e40eb8602 0x141c01240c781f6 0x110c21b82e10762 0xa3c0e582ab036e)) (q (w 0x2bc061402585f2 0x58425740af8a06 0x16411580c88187 0x8b423480130352) (w 0x129a009c00103e2 0x15cc2534059811a 0xe540f18022811b 0xa5c0c240c983be))) (q (q (w 0x6e405b80c481df 0xe1c00a8299055e 0x32200ac2310002 0xa6400a82af0362) (w 0x62a00ac231070e 0x92c06740b781de 0x32611684a2818b 0xc3c06284a70b5e)) (q (w 0x26e052809a818b 0x14a403783f1090d 0x2a405280d501fa 0x129a067c0f9068a) (w 0xea2077c4a30b5e 0x15642af40f38722 0xa2047c2d9011e 0x942238589088a)))) (q (q (q (w 0x95412683550496 0xa8c16c81d305f2 0x12840e984a90856 0xda41b6834305c2) (w 0xe44000824b0246 0x8cc0d984ab092e 0x425182590746 0x1ea012c0c501e6)) (q (w 0x94253402985f2 0x93c04d80ce804b 0x128425484ad04b6 0x114000824b0456) (w 0x129c012824b08d2 0x24e04984ac80f7 0x3ba033c11700cd 0x12ba012c02500f6))) (q (q (w 0xc3a03dc24b015e 0x53406140af845a 0x24c125818b01ca 0x96253802500f6) (w 0x94a016c13f0059 0x3ec1ab80b102f2 0xec41d6806701aa 0xd14179848d0912)) (q (w 0x984251407b85b6 0xc2568013092e 0xc72009c0250496 0x131c261844f0926) (w 0x12a403d84a08127 0x24c02884ab095e 0x75c0d081b30316 0x9a41428197038a)))))) (q (q (q (q (q (w 0x84c04081bb056a 0xc25680130122 0x5411880010732 0x942b980250496) (w 0x141c06381308027 0x110c21b803d0762 0x5619682a7065e 0x960f581e902b9)) (q (w 0x1ee0898117048d 0x6b42a381cd08b5 0x2a405583a100f6 0xfac03d4081868a) (w 0x157c1fd82a68123 0xeec2038439058a 0xb5c173409383a6 0x11e4221806706b2))) (q (q (w 0xa3c1dd83c30a46 0xcc14880770512 0xed405a4067868a 0xfcc23c81f901d2) (w 0xbc405482dd07de 0x2ae1a28109014a 0x3608c804b0019 0xb609f830d0059)) (q (w 0xf64100813f0091 0xf841f4803d0a5e 0x7ac05f40b180a2 0x146c01e808b03fa) (w 0x1441dd83b90a46 0x5dc0a280e2807b 0x17405885610116 0x44c01e82c502fe)))) (q (q (q (w 0xd14028851f022e 0x13f42ae80ea807b 0xb240ab84168163 0x4fc09e8331002e) (w 0xfa429782010aa6 0xec2b483ef0896 0x145c0e3401780a6 0x7ec2944053890e)) (q (w 0x30e28d847901d2 0x972062c1130ab5 0x28605680e70142 0xc6c09e828905d1) (w 0x165c0e382a70b52 0x74c203843908be 0xba40638028819f 0x7a42b08053012e))) (q (q (w 0x8040fe813d065e 0x28406785230a36 0x6cc1aa800705f2 0xfc043800103a6) (w 0x8b425180510066 0x14c14480c48053 0xd1400e85090a3e 0xa400380a1095a)) (q (w 0x128c0d980510066 0x128400081d3045a 0xe74100401d8956 0x112416681fc8053) (w 0x5d41dd83b90a36 0x32a01fc43500ee 0x9400c401d803a 0xefc28d840b03fa))))) (q (q (q (q (w 0x6601980290776 0xec41fb80a50109 0x4c00e84ae804b 0xeec070803a803b) (w 0x21c06f40538002 0x128c028805300ee 0x8b4029c0010066 0xfe01f8018810b)) (q (w 0x284256807b0a3d 0x144052807f07d6 0x12a401981d3005a 0x12ac06480510002) (w 0x128404280010366 0x4c118801d094e 0x157c06982a6803b 0xefc1e1840b0886))) (q (q (w 0x23c254408583a6 0x15b40a98285095e 0x125a047c0010a66 0x16c039804502a2) (w 0x10c0438085011e 0x6cc0f881d30066 0x13dc02a40438002 0xa8406382b107d6)) (q (w 0xa24291851b027a 0x24c0168029051e 0x136c26080b1002a 0x74c0198541010e) (w 0x146c15884c6802b 0xb2c20382f905f6 0x18411381530abe 0xcc052807f00b6)))) (q (q (q (w 0xec4063853e80ab 0xa14153844307ee 0x21c00a80a100aa 0x40e980330a82) (w 0x10c251805106aa 0x7a00ac0010366 0x5401b80530702 0xa9a00ac4ab0002)) (q (w 0x54c142855f0812 0x7e0e985330ada 0x103c1fb82f10951 0x114104813b0b2e) (w 0x21400f805b00e6 0x7c40e980330002 0xb2a00fc0010366 0x30c053846302ae))) (q (q (w 0x25c0f581e901aa 0x148c28d81fd01fa 0x1c05084ad00a2 0x1440168029027a) (w 0x40d984a30126 0x7c0e980150066 0x2ac0458090802b 0xcc04d80fb0152)) (q (w 0x54255401f868a 0x56250801d0026 0x892014c01d00b2 0x11c41148273016e) (w 0xdca016c1f1094e 0x4402d8083001a 0x2da006c3990ada 0xcc006829704fa))))))) (q (q (q (q (q (q (w 0xb425684a70046 0x1d2006c015003a 0x94052842508a6 0x136c01e84c08023) (w 0xb602880108047 0x1da01ec2f90946 0xf201fc033007e 0x401184af0366)) (q (w 0x22c02e80be8047 0x1fc18280f901aa 0xcc05280110136 0x135c26f84c300a2) (w 0x4c01484ad0046 0x128400680010366 0x5600a84a6801b 0xe1c06e81350035))) (q (q (w 0x5400080370532 0xe8a006c01d001a 0x5600684ad0466 0xfac133837b009d) (w 0x29407e808b00de 0xb6c17c806d0252 0xd14054853900f6 0x121c03081628037)) (q (w 0x112428382f107ae 0x100400d83e109e6 0x2a417c82db00f6 0x12bc10783450a72) (w 0x6e255800702e6 0x11402885210945 0x5400680130036 0x2600484a6802b)))) (q (q (q (w 0x6e000819109a1 0x64200ec183097d 0xbe401640238466 0x8c26a402985b6) (w 0x2400d801d0052 0x4c00a84ab0466 0x8cc0604009801a 0x7a004c00d0012)) (q (w 0x107a006c0670112 0x10941584015872e 0xb7400880250606 0x294019807f00c2) (w 0x48c00b849e8023 0x442708335021e 0xc5c17282dd002a 0xe5c1d48007014a))) (q (q (w 0x3600684c6802b 0x3b404c804907bd 0x2d4297809f01ae 0x28c29f802f0166) (w 0xfbc1dd83cb07d2 0x18416e803b09d6 0x5e052803300fe 0x540068011095d)) (q (w 0xea4003831705ca 0x48c19a400d872e 0x22403580aa802b 0x131c00a84c50102) (w 0x144026830b008e 0xb940198007001a 0x4c1cb83a9062e 0x144008400d8012))))) (q (q (q (q (w 0x15cc26884d5097e 0xea418b82e50002 0x24009800d072e 0x460578008801b) (w 0x139200ac1030669 0x1dc17b801901e2 0x6616e8033007e 0xfcc04a81f90165)) (q (w 0xd4176853f0176 0x3d41e780bd024e 0x640418089091e 0x5c0878119092e) (w 0xb941c284a300a2 0x5425484ad062e 0x3400980110002 0x36004808d0012))) (q (q (w 0x5cc004831705c9 0x44c2314009801a 0x1c05c84aa801b 0x2425284a7095e) (w 0x81c03282ce8023 0x110c2bc85568027 0x12c27c83c3024e 0x74c1a58065040e)) (q (w 0x49c1428556802b 0x12c03284f9000a 0x400a84d708ca 0x44004834b094a) (w 0x129c2508497010e 0x5e00484a4802b 0x13e200cc13709b1 0x1940098005039e)))) (q (q (q (w 0xb640ac83890096 0x4404380010032 0x1372002c015002e 0x5400b8005026e) (w 0x1625384a1092e 0x81c1dc84f305e1 0xa3400084db00ca 0xf0c06c80708023)) (q (w 0x44408a811b09f2 0x12c0668065040e 0x12ac00b80110027 0x15bc2564011810e) (w 0x12c03284f9024e 0x130a009c013050a 0x2c00983e50b0a 0x5c0028011010e))) (q (q (w 0x9a002c017026e 0x1424b4011887e 0xc2564005894e 0x143c25b4003800a) (w 0xfa427983c105e2 0x12c03280fb07c2 0xc08c8001002e 0x4e2c384ac8007)) (q (w 0x125c00281830005 0x12d410d84ba8007 0xc256853b034e 0x160038009094a) (w 0xc13f800f01a1 0x1600284ad046e 0x3e000821b0071 0x1a424a809d0249)))))) (q (q (q (q (w 0x131425f8391001e 0x12940058003000a 0x128c00984ab0012 0x1600484a50016) (w 0x86404580630741 0x3a4123855b06b2 0x2614380270546 0x2427d825b01b5)) (q (w 0x119c21e805f03a2 0xec423c84ef0056 0x10142ac840b0786 0x157c050840f080e) (w 0x6cc0ac81d30066 0x1400384a10002 0xf040084009802e 0x2c1fa83088017))) (q (q (w 0x1e4018400b800e 0x2b41ec83c5074a 0xd841d6808b01d2 0xfcc1fa852308f2) (w 0x4cc184821107de 0xa8c16d8065030e 0x1c03e8287054a 0xc00280170016)) (q (w 0x5ac0cd800c8017 0x10dc1f68041058e 0x79419881ed08ee 0x16541f783f3065e) (w 0x194052830906a6 0x1c11b800b05b6 0x129c00280170012 0x8d410940098956)))) (q (q (w 0x2e001800904ea 0x841d984b30169 0x12341cc85a70976 0x69c1f983f703f2) (w 0x5c00380a50612 0x8d4002800b050a 0x6cc004800304ea 0x9d411a80570002)) (w 0x166425580030012 0x69c2544003802e 0xc5c1728001002e 0x6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2337835 : (runProg 5 (evenMask 217) (s2337835,get4 s2337835 0) p2337835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h32 h44 h58 h59 h64 h79 h92 h114 h116 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u96 := (R (R (R Z3966 u15 15) u32 32) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u124 := (R (R (R Z3978 u15 15) u60 60) u79 79)
  have u91 := (R u124 (R u96 (R u92 Z1427 92) 96) 124)
  have u90 := (R u124 (R u96 (R u92 Z1433 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 Z1438 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1439 92) 96) 124)
  have u122 := (R u124 (R u121 (R u114 Z2974 114) 121) 124)
  have u12 := (R (R (R Z3919 u15 15) u76 76) u79 79)
  have u20 := (R (R (R Z3963 u15 15) u79 79) u84 84)
  have u26 := (R (R (R Z3964 u15 15) u79 79) u90 90)
  have u27 := (R (R (R Z3965 u15 15) u79 79) u91 91)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2337835 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z2143 u44 44) u58 58),Z3645,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z700,Z2375,Z3879,Z700⟩,⟨(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z2815,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59)⟩,⟨Z1846,(R u124 Z3291 124),Z1846,Z1846⟩⟩,⟨⟨(R u65 Z128 65),(R Z2217 u123 123),Z3712,(R u65 Z128 65)⟩,⟨(R u20 Z943 20),Z2435,(R (R Z3969 u15 15) u79 79),(R u20 Z943 20)⟩,⟨(R u96 Z1541 96),(R Z2884 u64 64),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u101 Z1932 101),Z3321,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨(R u65 Z443 65),(R u37 Z2291 37),Z3763,(R u65 Z443 65)⟩,⟨(R u85 Z1066 85),(R (R u114 Z2592 114) u122 122),Z4117,(R u85 Z1066 85)⟩,⟨(R (R Z1735 u33 33) u50 50),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u101 Z1996 101),Z3437,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨(R u27 (R u12 Z520 12) 27),Z2348,Z3828,(R u27 (R u12 Z520 12) 27)⟩,⟨(R u85 Z1167 85),Z2753,Z4167,(R u85 Z1167 85)⟩,⟨Z1785,(R (R Z3184 u58 58) u64 64),Z1785,Z1785⟩,⟨Z2052,Z3563,Z2052,Z2052⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z2167 u122 122),Z3654,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u12 Z795 12),Z2385,Z3884,(R u12 Z795 12)⟩,⟨(R u85 Z1475 85),Z2837,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z1866,(R u124 (R u96 Z3297 96) 124),Z1866,Z1866⟩⟩,⟨⟨(R u12 Z150 12),Z2250,Z3719,(R u12 Z150 12)⟩,⟨(R u27 Z954 27),(R (R Z2458 u44 44) u64 64),(R (R Z3974 u15 15) u79 79),(R u27 Z954 27)⟩,⟨(R u27 Z1566 27),(R Z2910 u116 116),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z1937 101),Z3328,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R u12 Z463 12),Z2325,Z3784,(R u12 Z463 12)⟩,⟨(R u21 Z1083 21),(R Z2618 u59 59),Z4124,(R u21 Z1083 21)⟩,⟨(R u114 Z1752 114),(R u57 Z3112 57),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2017,Z3508,Z2017,Z2017⟩⟩,⟨⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z2359,Z3832,(R (R (R Z559 u76 76) u79 79) u91 91)⟩,⟨(R u20 Z1195 20),(R (R Z2778 u50 50) u53 53),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z1797,(R Z3207 u122 122),Z1797,Z1797⟩,⟨(R u57 Z2070 57),Z3569,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2181,Z3661,(R u65 Z69 65)⟩,⟨(R u96 Z819 96),Z2399,Z3906,(R u96 Z819 96)⟩,⟨(R u26 Z1506 26),Z2851,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u101 Z1889 101),(R u124 (R u96 Z3303 96) 124),(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨(R u20 Z160 20),(R u124 Z2255 124),Z3742,(R u20 Z160 20)⟩,⟨(R u20 Z1001 20),Z2484,Z4103,(R u20 Z1001 20)⟩,⟨(R u96 Z1588 96),(R u57 Z2926 57),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u37 Z1969 37),Z3339,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z2333,Z3791,(R u26 (R u12 Z475 12) 26)⟩,⟨(R u85 Z1109 85),(R (R Z2641 u116 116) u123 123),Z4134,(R u85 Z1109 85)⟩,⟨(R Z1760 u97 97),(R u121 Z3143 121),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2025,Z3514,Z2025,Z2025⟩⟩,⟨⟨(R (R (R u12 Z588 12) u28 28) u44 44),Z2366,Z3861,(R (R (R u12 Z588 12) u28 28) u44 44)⟩,⟨(R u96 Z1217 96),(R u114 Z2797 114),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z1814 u97 97),Z3227,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u121 Z2093 121),Z3575,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z2194 u44 44) u59 59),Z3680,(R u1 Z103 1)⟩,⟨(R u26 (R u20 Z897 20) 26),Z2414,Z3949,(R u26 (R u20 Z897 20) 26)⟩,⟨(R u26 Z1519 26),Z2875,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u37 Z1906 37),(R u124 (R u96 Z3309 96) 124),(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨(R Z429 u25 25),(R u124 Z2266 124),Z3759,(R Z429 u25 25)⟩,⟨(R u21 Z1050 21),(R u121 (R u114 Z2516 114) 121),Z4110,(R u21 Z1050 21)⟩,⟨(R u96 Z1656 96),(R u121 Z2941 121),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u101 Z1985 101),Z3432,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z2342,Z3820,(R (R Z506 u76 76) u90 90)⟩,⟨(R u21 Z1140 21),Z2653,Z4152,(R u21 Z1140 21)⟩,⟨Z1773,(R (R Z3179 u58 58) u64 64),Z1773,Z1773⟩,⟨Z2045,Z3524,Z2045,Z2045⟩⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z2371,Z3874,(R (R Z642 u5 5) u15 15)⟩,⟨(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58),Z2811,(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58)⟩,⟨(R Z1840 u44 44),(R Z3258 u123 123),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2117,Z3602,Z2117,Z2117⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2154,Z3651,(R u65 Z19 65)⟩,⟨Z777,Z2377,Z3880,Z777⟩,⟨(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z2823,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59)⟩,⟨Z1849,(R u96 Z3294 96),Z1849,Z1849⟩⟩,⟨⟨(R u65 Z129 65),(R Z2219 u123 123),Z3713,(R u65 Z129 65)⟩,⟨(R u27 (R u20 Z944 20) 27),Z2439,(R (R Z3970 u15 15) u79 79),(R u27 (R u20 Z944 20) 27)⟩,⟨(R u96 Z1542 96),(R Z2885 u64 64),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u101 Z1933 101),Z3322,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨(R u65 Z446 65),(R u101 Z2304 101),Z3764,(R u65 Z446 65)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2594,Z4120,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1737 u33 33) u50 50),Z3105,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u101 Z1998 101),Z3439,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩,⟨⟨(R u12 Z521 12),Z2351,Z3829,(R u12 Z521 12)⟩,⟨(R u85 Z1168 85),Z2767,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R Z1787 u33 33),Z3192,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2054,Z3564,Z2054,Z2054⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z2168 u122 122),Z3656,(R u1 Z39 1)⟩,⟨(R (R Z801 u15 15) u32 32),Z2387,Z3885,(R (R Z801 u15 15) u32 32)⟩,⟨(R u85 Z1481 85),Z2841,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z1869 u116 116),(R u96 Z3299 96),(R Z1869 u116 116),(R Z1869 u116 116)⟩⟩,⟨⟨(R u20 (R u12 Z155 12) 20),Z2251,Z3721,(R u20 (R u12 Z155 12) 20)⟩,⟨(R u27 Z956 27),(R (R Z2460 u44 44) u64 64),(R (R Z3977 u15 15) u79 79),(R u27 Z956 27)⟩,⟨(R u27 Z1571 27),(R Z2911 u116 116),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 Z1939 101),Z3331,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R u26 (R u12 Z471 12) 26),Z2329,Z3786,(R u26 (R u12 Z471 12) 26)⟩,⟨(R u85 Z1103 85),(R Z2619 u59 59),Z4126,(R u85 Z1103 85)⟩,⟨Z1753,(R u121 Z3132 121),Z1753,Z1753⟩,⟨Z2019,Z3509,Z2019,Z2019⟩⟩,⟨⟨(R u12 Z566 12),Z2361,Z3833,(R u12 Z566 12)⟩,⟨(R u20 Z1201 20),(R u114 Z2790 114),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z1799,(R Z3209 u122 122),Z1799,Z1799⟩,⟨(R u57 Z2074 57),Z3570,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2188,Z3665,(R u65 Z70 65)⟩,⟨(R u96 Z823 96),Z2409,Z3907,(R u96 Z823 96)⟩,⟨(R u26 Z1507 26),(R Z2855 u117 117),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u101 Z1891 101),(R u96 Z3306 96),(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u20 (R u12 Z161 12) 20),(R u124 Z2257 124),Z3745,(R u20 (R u12 Z161 12) 20)⟩,⟨(R (R u20 Z1013 20) u28 28),Z2486,Z4104,(R (R u20 Z1013 20) u28 28)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u37 Z1971 37),Z3341,(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩,⟨⟨(R u26 Z478 26),Z2335,Z3792,(R u26 Z478 26)⟩,⟨(R u85 Z1111 85),(R (R Z2642 u116 116) u123 123),Z4137,(R u85 Z1111 85)⟩,⟨Z1765,(R u121 Z3144 121),Z1765,Z1765⟩,⟨Z2028,Z3517,Z2028,Z2028⟩⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z2367,Z3866,(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨(R u96 Z1223 96),(R u114 Z2798 114),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z1818,(R (R Z3232 u59 59) u64 64),Z1818,Z1818⟩,⟨(R u121 Z2096 121),Z3577,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z2195 u44 44) u59 59),Z3707,(R u65 Z116 65)⟩,⟨(R (R (R Z930 u81 81) u84 84) u90 90),Z2420,Z3950,(R (R (R Z930 u81 81) u84 84) u90 90)⟩,⟨(R Z1524 u32 32),(R Z2880 u64 64),(R Z1524 u32 32),(R Z1524 u32 32)⟩,⟨(R u37 Z1908 37),Z3317,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨(R u65 Z434 65),(R Z2271 u76 76),Z3760,(R u65 Z434 65)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R u114 Z2588 114) u116 116) u122 122),Z4113,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1712,(R u121 Z2942 121),Z1712,Z1712⟩,⟨(R u101 Z1986 101),Z3433,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨Z512,Z2343,Z3823,Z512⟩,⟨(R u21 Z1142 21),(R u20 Z2654 20),Z4153,(R u21 Z1142 21)⟩,⟨Z1774,(R (R Z3180 u58 58) u64 64),Z1774,Z1774⟩,⟨Z2046,Z3525,Z2046,Z2046⟩⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z2372,Z3875,(R (R Z665 u69 69) u79 79)⟩,⟨(R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58),Z2812,(R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58)⟩,⟨(R Z1842 u44 44),(R Z3259 u123 123),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R Z2138 u44 44) u58 58),Z3610,(R (R Z2138 u44 44) u58 58),(R (R Z2138 u44 44) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2164 u122 122),Z3652,(R u65 Z21 65)⟩,⟨(R u12 Z788 12),Z2382,Z3881,(R u12 Z788 12)⟩,⟨(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),Z2824,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59)⟩,⟨Z1853,(R u124 Z3295 124),Z1853,Z1853⟩⟩,⟨⟨(R u65 Z130 65),(R Z2220 u123 123),Z3715,(R u65 Z130 65)⟩,⟨(R u27 (R u20 Z945 20) 27),Z2444,(R (R Z3971 u15 15) u79 79),(R u27 (R u20 Z945 20) 27)⟩,⟨Z1546,Z2893,Z1546,Z1546⟩,⟨(R u101 Z1934 101),Z3325,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z459,(R u101 Z2310 101),Z3773,Z459⟩,⟨(R u21 Z1080 21),(R Z2615 u59 59),Z4122,(R u21 Z1080 21)⟩,⟨Z1749,(R u57 Z3106 57),Z1749,Z1749⟩,⟨Z2011,Z3447,Z2011,Z2011⟩⟩,⟨⟨(R u27 (R u12 Z522 12) 27),Z2356,Z3830,(R u27 (R u12 Z522 12) 27)⟩,⟨(R u85 Z1170 85),Z2768,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R Z1788 u33 33),(R Z3205 u122 122),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2064,Z3566,Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z2169 u122 122),Z3658,(R u65 Z63 65)⟩,⟨(R u96 Z817 96),Z2388,Z3886,(R u96 Z817 96)⟩,⟨(R u85 Z1484 85),Z2849,(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R Z1870 u116 116),(R u124 Z3301 124),(R Z1870 u116 116),(R Z1870 u116 116)⟩⟩,⟨⟨(R u12 Z156 12),(R u124 Z2252 124),Z3722,(R u12 Z156 12)⟩,⟨(R (R (R Z983 u81 81) u84 84) u91 91),(R (R Z2461 u44 44) u64 64),(R (R Z3979 u15 15) u79 79),(R (R (R Z983 u81 81) u84 84) u91 91)⟩,⟨(R (R Z1577 u15 15) u32 32),(R u57 Z2923 57),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R u101 Z1941 101),Z3333,(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨(R u26 (R u12 Z473 12) 26),Z2330,Z3787,(R u26 (R u12 Z473 12) 26)⟩,⟨(R u85 Z1106 85),Z2636,Z4129,(R u85 Z1106 85)⟩,⟨(R u114 Z1755 114),(R u121 Z3137 121),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2022,Z3510,Z2022,Z2022⟩⟩,⟨⟨(R u12 Z576 12),Z2362,Z3840,(R u12 Z576 12)⟩,⟨(R Z1206 u32 32),(R u114 Z2792 114),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z1808,(R Z3210 u122 122),Z1808,Z1808⟩,⟨(R u57 Z2076 57),Z3572,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z2191 u44 44) u59 59),Z3668,(R u65 Z71 65)⟩,⟨Z883,Z2411,Z3908,Z883⟩,⟨(R u26 Z1517 26),(R Z2856 u117 117),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u101 Z1895 101),(R u124 Z3307 124),(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z287,(R u124 Z2261 124),Z3756,Z287⟩,⟨(R (R u20 Z1014 20) u28 28),Z2487,Z4105,(R (R u20 Z1014 20) u28 28)⟩,⟨(R u96 (R u92 Z1638 92) 96),(R u121 Z2939 121),(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,⟨(R u37 Z1974 37),Z3401,(R u37 Z1974 37),(R u37 Z1974 37)⟩⟩,⟨⟨Z492,Z2340,Z3810,Z492⟩,⟨Z1128,(R (R Z2644 u116 116) u123 123),Z4140,Z1128⟩,⟨Z1770,Z3158,Z1770,Z1770⟩,⟨Z2030,Z3521,Z2030,Z2030⟩⟩,⟨⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z2368,Z3868,(R (R (R u12 Z590 12) u28 28) u44 44)⟩,⟨(R u96 Z1228 96),(R Z2803 u117 117),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z1819,(R (R Z3233 u59 59) u64 64),Z1819,Z1819⟩,⟨(R u121 Z2100 121),Z3578,(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2198,Z3708,(R u65 Z117 65)⟩,⟨Z936,Z2425,Z3957,Z936⟩,⟨(R u96 Z1530 96),(R Z2881 u64 64),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u37 Z1910 37),Z3318,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R u65 Z437 65),(R u37 Z2278 37),Z3761,(R u65 Z437 65)⟩,⟨(R u85 Z1060 85),(R (R (R u114 Z2589 114) u116 116) u122 122),Z4114,(R u85 Z1060 85)⟩,⟨Z1723,(R (R (R u121 Z2945 121) u122 122) u123 123),Z1723,Z1723⟩,⟨(R u101 Z1987 101),Z3434,(R u101 Z1987 101),(R u101 Z1987 101)⟩⟩,⟨⟨(R u27 (R u12 Z515 12) 27),Z2345,Z3826,(R u27 (R u12 Z515 12) 27)⟩,⟨(R u85 Z1156 85),(R u20 Z2657 20),Z4163,(R u85 Z1156 85)⟩,⟨Z1775,(R (R Z3181 u58 58) u64 64),Z1775,Z1775⟩,⟨Z2048,Z3545,Z2048,Z2048⟩⟩,⟨⟨Z671,Z2373,Z3876,Z671⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z2813,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R Z1843 u44 44),(R Z3260 u123 123),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R (R Z2140 u44 44) u58 58),Z3632,(R (R Z2140 u44 44) u58 58),(R (R Z2140 u44 44) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2166 u122 122),Z3653,(R u65 Z25 65)⟩,⟨(R u12 Z790 12),Z2383,Z3883,(R u12 Z790 12)⟩,⟨(R u21 Z1449 21),(R Z2832 u53 53),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z1855,(R u124 Z3296 124),Z1855,Z1855⟩⟩,⟨⟨(R u20 (R u12 Z149 12) 20),(R Z2221 u123 123),Z3716,(R u20 (R u12 Z149 12) 20)⟩,⟨(R u20 Z946 20),(R (R Z2456 u44 44) u64 64),(R (R Z3972 u15 15) u79 79),(R u20 Z946 20)⟩,⟨Z1553,(R Z2907 u116 116),Z1553,Z1553⟩,⟨(R u101 Z1936 101),Z3327,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R u26 (R u12 Z462 12) 26),(R u101 Z2316 101),Z3774,(R u26 (R u12 Z462 12) 26)⟩,⟨(R u21 Z1081 21),(R Z2616 u59 59),Z4123,(R u21 Z1081 21)⟩,⟨(R u114 Z1750 114),(R u57 Z3111 57),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2016,Z3470,Z2016,Z2016⟩⟩,⟨⟨(R u27 Z532 27),Z2358,Z3831,(R u27 Z532 27)⟩,⟨(R u20 Z1189 20),(R (R Z2776 u50 50) u53 53),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z1796,(R Z3206 u122 122),Z1796,Z1796⟩,⟨(R u57 Z2067 57),Z3568,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2170,Z3660,(R u65 Z64 65)⟩,⟨Z818,Z2390,(R (R Z3897 u15 15) u79 79),Z818⟩,⟨Z1500,Z2850,Z1500,Z1500⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u124 Z3302 124),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨(R u20 (R u12 Z158 12) 20),Z2254,Z3724,(R u20 (R u12 Z158 12) 20)⟩,⟨(R u20 Z992 20),Z2482,(R (R Z3980 u15 15) u79 79),(R u20 Z992 20)⟩,⟨(R u96 Z1583 96),(R u57 Z2924 57),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z1958,Z3337,Z1958,Z1958⟩⟩,⟨⟨(R u12 Z474 12),Z2332,Z3789,(R u12 Z474 12)⟩,⟨(R u85 Z1107 85),Z2639,Z4132,(R u85 Z1107 85)⟩,⟨(R u114 Z1758 114),(R u121 Z3138 121),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2023,Z3512,Z2023,Z2023⟩⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z2365,Z3854,(R (R u12 Z586 12) u28 28)⟩,⟨(R u96 Z1216 96),(R u114 Z2796 114),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z1813 u97 97),Z3211,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u57 Z2080 57),Z3574,(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z2193 u44 44) u59 59),Z3670,(R u1 Z102 1)⟩,⟨(R u26 (R u20 Z894 20) 26),Z2413,(R (R Z3940 u15 15) u79 79),(R u26 (R u20 Z894 20) 26)⟩,⟨(R u26 Z1518 26),Z2859,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u124 (R u96 Z3308 96) 124),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨Z402,(R u124 Z2263 124),Z3758,Z402⟩,⟨(R (R u20 Z1015 20) u28 28),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z4107,(R (R u20 Z1015 20) u28 28)⟩,⟨(R u96 (R u92 Z1644 92) 96),(R u121 Z2940 121),(R u96 (R u92 Z1644 92) 96),(R u96 (R u92 Z1644 92) 96)⟩,⟨Z1983,Z3408,Z1983,Z1983⟩⟩,⟨⟨Z503,Z2341,Z3816,Z503⟩,⟨(R u21 Z1131 21),(R (R Z2645 u116 116) u123 123),Z4150,(R u21 Z1131 21)⟩,⟨Z1771,Z3178,Z1771,Z1771⟩,⟨Z2042,Z3522,Z2042,Z2042⟩⟩,⟨⟨(R (R (R u12 Z591 12) u28 28) u44 44),Z2369,Z3873,(R (R (R u12 Z591 12) u28 28) u44 44)⟩,⟨(R (R (R Z1282 u81 81) u90 90) u91 91),Z2806,(R (R (R Z1282 u81 81) u90 90) u91 91),(R (R (R Z1282 u81 81) u90 90) u91 91)⟩,⟨Z1822,(R (R Z3234 u59 59) u64 64),Z1822,Z1822⟩,⟨(R u121 Z2102 121),Z3579,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2201,Z3710,(R u65 Z118 65)⟩,⟨(R u27 (R u20 Z941 20) 27),(R Z2430 u79 79),Z3960,(R u27 (R u20 Z941 20) 27)⟩,⟨Z1536,Z2882,Z1536,Z1536⟩,⟨(R u37 Z1911 37),Z3319,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨(R u65 Z440 65),(R u37 Z2287 37),Z3762,(R u65 Z440 65)⟩,⟨(R u85 Z1062 85),(R (R (R u114 Z2591 114) u116 116) u122 122),Z4115,(R u85 Z1062 85)⟩,⟨Z1727,(R u124 (R u92 Z3097 92) 124),Z1727,Z1727⟩,⟨(R u101 Z1995 101),Z3436,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨(R u12 Z516 12),Z2346,Z3827,(R u12 Z516 12)⟩,⟨(R u85 Z1166 85),(R u20 Z2666 20),Z4164,(R u85 Z1166 85)⟩,⟨Z1782,(R Z3183 u58 58),Z1782,Z1782⟩,⟨Z2051,Z3550,Z2051,Z2051⟩⟩,⟨⟨Z698,Z2374,Z3877,Z698⟩,⟨(R (R (R u26 Z1314 26) u28 28) u58 58),Z2814,(R (R (R u26 Z1314 26) u28 28) u58 58),(R (R (R u26 Z1314 26) u28 28) u58 58)⟩,⟨(R Z1844 u44 44),(R Z3262 u123 123),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2141 u44 44) u58 58),Z3635,(R (R Z2141 u44 44) u58 58),(R (R Z2141 u44 44) u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2337835 ok2337835)
