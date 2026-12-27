import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s2725868 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15436636262) (lf 57349) (lf 57349)) (lf 3288703013) (lf 6376005711) (lf 16846119099)) (node (lf 112709673787525) (lf 12550840499) (lf 12839366271999406604316) (lf 3195173)) (node (lf 1677901832) (lf 106115557187765) (lf 9076843046387410583718) (lf 3318163)) (node (lf 125906229502117) (lf 1630403) (lf 15906709713) (lf 10469965852))) (node (node (node (lf 1409392645) (lf 983126) (lf 1409392645) (lf 1409392645)) (lf 1433647) (lf 8781650092566125265038) (lf 9445872513899808129212)) (node (lf 360314359609671688) (lf 9002857885867424759972) (lf 69825364418639) (lf 3211569)) (node (lf 103914386186381) (lf 7084401006900703232156) (lf 15638241449) (lf 3195259)) (node (lf 88858040197222780681601030) (lf 12027736546106338197510) (lf 1007715) (lf 11275165736))) (node (node (node (lf 1543626759) (lf 15435915366) (lf 1543626759) (lf 1543626759)) (lf 1450033) (lf 1794259) (lf 17249067261)) (node (lf 7748434236364146507923) (lf 1531963) (lf 1876069) (lf 3178821)) (node (lf 14966513807) (lf 12953575599) (lf 13429788191944845393964) (lf 15771762704)) (node (lf 57727649128457) (lf 647245) (lf 2056419) (lf 138550545711156))) (node (node (lf 22541666164743) (lf 97318390276241) (lf 8255152219) (lf 3227913)) (node (lf 12147990677) (lf 33539064504349) (lf 61029942616135) (lf 3211601)) (node (lf 1351717) (lf 106115557171377) (lf 17114718439) (lf 876568)) (node (lf 8560118009301034123400) (lf 5436448837) (lf 2007269) (lf 12885606464)))) (node (node (node (node (lf 548883) (lf 1925315) (lf 548883) (lf 548883)) (lf 7315234853) (lf 5302181903) (lf 68726792364093)) (node (lf 918828892453707908) (lf 29140480991253) (lf 16980353229) (lf 3211559)) (node (lf 1270064574820999186) (lf 139100906021045) (lf 66527500755045) (lf 3195245)) (node (lf 1026915284316102788) (lf 1459208065340948484) (lf 15906513073) (lf 548899))) (node (node (node (lf 9463472261) (lf 15435874400) (lf 9463472261) (lf 9463472261)) (lf 4228243495) (lf 1513254010252525584) (lf 69827243532351)) (node (lf 114910844559501) (lf 9002857885867424645268) (lf 17114587343) (lf 3227955)) (node (lf 6936696433977169445004) (lf 35738356244535) (lf 909419) (lf 3342715)) (node (lf 127005338443943) (lf 127007486173319) (lf 811059) (lf 139649252048936))) (node (node (node (lf 4765048839) (lf 139653412798566) (lf 4765048839) (lf 4765048839)) (lf 35737416605737) (lf 1810581) (lf 141304291885248)) (node (lf 29139004465171) (lf 4228341811) (lf 4280131071041755430948) (lf 3342661)) (node (lf 999903581619568790) (lf 17114325167) (lf 16980484301) (lf 10469212184)) (node (lf 468400752277356552) (lf 745551) (lf 1859763) (lf 1597494))) (node (node (lf 9740061023700435124228) (lf 11879686289) (lf 4501428942933745877018) (lf 3195149)) (node (lf 47830433718291) (lf 35738221977629) (lf 56631493189671) (lf 3342673)) (node (lf 55528894308389) (lf 7121298999747529801888) (lf 17114718383) (lf 17046683672)) (node (lf 876589) (lf 6241755205) (lf 2056315) (lf 12885778496)))) (node (node (node (node (lf 1204359) (lf 16913031292) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 14027448519) (lf 563017030879117372)) (node (lf 13892722831) (lf 522450545680990228) (lf 1135028616763637916) (lf 3326247)) (node (lf 14698127515) (lf 139101174472885) (lf 15638257893) (lf 3162479)) (node (lf 30239724216359) (lf 1613957) (lf 1071986469257216176) (lf 11274731560))) (node (node (node (lf 11074117765) (lf 16912449632) (lf 11074117765) (lf 11074117765)) (lf 7449600047) (lf 1712333) (lf 69827176415294)) (node (lf 7674638256168252850312) (lf 34088551858214) (lf 53332622934096) (lf 3277117)) (node (lf 8117414155484147122316) (lf 69823350956079) (lf 1958123) (lf 9664118800)) (node (lf 126455112851590) (lf 14027382921) (lf 2056437) (lf 13087703092))) (node (node (node (lf 11208351879) (lf 16913358972) (lf 11208351879) (lf 11208351879)) (lf 11215908654132681343016) (lf 52232641372183) (lf 3227907)) (node (lf 29139004465157) (lf 12819341499) (lf 130307497435301) (lf 3342663)) (node (lf 10805813393) (lf 35738289143856) (lf 139104127393965) (lf 442392)) (node (lf 101716705222821) (lf 1925325) (lf 8121131109) (lf 15435874358))) (node (node (lf 11342520453) (lf 7084346957107568115856) (lf 9224371956933029675162) (lf 3178773)) (node (lf 47832446984211) (lf 68723839311901) (lf 4058752127208773959718) (lf 3293523)) (node (lf 88253503491431971867082756) (lf 9445602264933327044768) (lf 131407143362735) (lf 105563585773596)) (node (lf 10994736881380318609442) (lf 14832771277) (lf 8523833435) (lf 139650862661696)))) (node (node (node (node (lf 1089541) (lf 15301640278) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 14966972615) (lf 139104127525053)) (node (lf 13892968591) (lf 99517816152213) (lf 53332690001999) (lf 3260715)) (node (lf 51131384569877) (lf 103915996946589) (lf 15638257833) (lf 3309935)) (node (lf 56627600613383) (lf 1630279) (lf 1007733) (lf 11274993704))) (node (node (node (lf 1105927) (lf 15772450916) (lf 1105927) (lf 1105927)) (lf 12819226791) (lf 1728595) (lf 9445881521099733975230)) (node (lf 5570207763) (lf 106115288703145) (lf 1859683) (lf 3277119)) (node (lf 12819062935) (lf 11732696719620923932718) (lf 68726792429645) (lf 9664380944)) (node (lf 22542605918217) (lf 1613961) (lf 2056439) (lf 126455917625396))) (node (node (node (lf 13356032135) (lf 17046683768) (lf 13356032135) (lf 13356032135)) (lf 11879702697) (lf 51682885550102) (lf 3326211)) (node (lf 10537312403) (lf 1548349) (lf 9003056068993060733092) (lf 3260747)) (node (lf 303139) (lf 4362567728) (lf 69826438291503) (lf 704536)) (node (lf 6789194545579406164104) (lf 1794243) (lf 7852564533) (lf 16912449590))) (node (node (lf 42333143965709) (lf 3557187603) (lf 68725987057741) (lf 3277079)) (node (lf 10134634630) (lf 68723570745373) (lf 135805189808295) (lf 3293533)) (node (lf 125905692598437) (lf 581699) (lf 16040960209) (lf 125354795368476)) (node (lf 1925295) (lf 15906480269) (lf 16980599003) (lf 1597536))))) (node (node (node (node (node (lf 155653) (lf 876611) (lf 155653) (lf 155653)) (lf 4094042157) (lf 7449747535) (lf 2072701)) (node (lf 95118293082253) (lf 12148170899) (lf 12839492372788972978204) (lf 3227941)) (node (lf 1677885448) (lf 106115557187741) (lf 9076870068535266164902) (lf 3195235)) (node (lf 125905692565637) (lf 1728707) (lf 15906709681) (lf 138548935098396))) (node (node (node (lf 2483200005) (lf 16912449622) (lf 2483200005) (lf 2483200005)) (lf 3288719399) (lf 1712209) (lf 9335178535360133824700)) (node (lf 360314359609655304) (lf 9002857885867424759956) (lf 12913288357932669026382) (lf 3260721)) (node (lf 121506572230797) (lf 9298023808194401632412) (lf 1908905) (lf 3219847)) (node (lf 88859811084653856798556166) (lf 15503843527) (lf 1007699) (lf 15771959336))) (node (node (node (lf 2617368583) (lf 15772467302) (lf 2617368583) (lf 2617368583)) (lf 35737416622121) (lf 1728659) (lf 141304359002305)) (node (lf 1220629) (lf 4228358203) (lf 59930162520101) (lf 3195205)) (node (lf 14966841495) (lf 140200686117039) (lf 16980484325) (lf 9664659472)) (node (lf 468400752277372964) (lf 630851) (lf 2056403) (lf 139650057355316))) (node (node (lf 13745036271621) (lf 11879686313) (lf 6376087635) (lf 3260681)) (node (lf 12147925125) (lf 68723570860085) (lf 61029942616103) (lf 3244369)) (node (lf 29140078370853) (lf 141300197728441) (lf 16040911055) (lf 1925144)) (node (lf 8560118009301034107016) (lf 6241787981) (lf 16443547829) (lf 12885688384)))) (node (node (node (node (lf 9518817198302440767492) (lf 983107) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315365933) (lf 7449862223) (lf 563017031416119388)) (node (lf 1216014783430647814) (lf 33538661720085) (lf 14832738461) (lf 3227943)) (node (lf 1270064576834265106) (lf 139100906021021) (lf 57731273498665) (lf 3244397)) (node (lf 1026919682362613892) (lf 1679557) (lf 17248886993) (lf 704547))) (node (node (node (lf 10000343173) (lf 876640) (lf 10000343173) (lf 10000343173)) (lf 3154436111) (lf 1712335) (lf 69826438225983)) (node (lf 6493974569610265067656) (lf 34638307680295) (lf 139652943790286) (lf 3309875)) (node (lf 8117288054694580748428) (lf 69823350956091) (lf 876643) (lf 9663873040)) (node (lf 127004935774343) (lf 1035941177349128326) (lf 679987) (lf 12080037940))) (node (node (node (lf 10134560903) (lf 983147) (lf 10134560903) (lf 10134560903)) (lf 26941055115281) (lf 14832672917) (lf 3162371)) (node (lf 15944596496389) (lf 4228341787) (lf 4280113054993776934948) (lf 3211591)) (node (lf 999903581619568782) (lf 1144019871287689390) (lf 16980484269) (lf 286744)) (node (lf 101716168335525) (lf 12175328519692063703106) (lf 1728691) (lf 704566))) (node (node (lf 9731907719) (lf 12953460905) (lf 14967087323) (lf 3260685)) (node (lf 30238247673863) (lf 68723839311925) (lf 61029808136231) (lf 3162451)) (node (lf 55528088969221) (lf 9445602264933595545776) (lf 16040714415) (lf 92369446043676)) (node (lf 483375) (lf 7315497029) (lf 8523849851) (lf 15772155968)))) (node (node (node (node (lf 1597575) (lf 17046683715) (lf 1597575) (lf 1597575)) (lf 15906250925) (lf 14966989007) (lf 563013732344234044)) (node (lf 113811198713999) (lf 522446697188851732) (lf 1826911) (lf 3162411)) (node (lf 14698373275) (lf 106115557073053) (lf 15638257893) (lf 3211631)) (node (lf 56628003282983) (lf 15369543813) (lf 1153052362329948336) (lf 105564391079976))) (node (node (node (lf 11074183301) (lf 17046683744) (lf 11074183301) (lf 11074183301)) (lf 4058562945784431820814) (lf 14027432081) (lf 69826371108926)) (node (lf 7674638256168252833928) (lf 34088551858198) (lf 6510329948) (lf 3309885)) (node (lf 8117414157133615890572) (lf 69823216705591) (lf 1925347) (lf 105562780467216)) (node (lf 126455515504774) (lf 1630345) (lf 2007267) (lf 12080300084))) (node (node (node (lf 13355835527) (lf 17046683755) (lf 13355835527) (lf 13355835527)) (lf 11215841098488869093392) (lf 51682885648454) (lf 3252619)) (node (lf 10182728842672787832836) (lf 12685107379) (lf 9003074085041039229124) (lf 3162443)) (node (lf 12953329821) (lf 35738289143856) (lf 9298226494919463764140) (lf 12885426200)) (node (lf 101716168319113) (lf 1695939) (lf 8121131061) (lf 876598))) (node (node (lf 11342585993) (lf 1466419) (lf 1810525) (lf 3277077)) (node (lf 47832446984199) (lf 33538661785629) (lf 468430992672604198) (lf 3342675)) (node (lf 88255274378863047984037892) (lf 9445602263833815416992) (lf 140203773255855) (lf 13087506460)) (node (lf 1433773) (lf 15906513101) (lf 8523833403) (lf 704579)))) (node (node (node (node (lf 1409359877) (lf 15435874390) (lf 1409359877) (lf 1409359877)) (lf 12684992653) (lf 16040714439) (lf 9445872513900345131228)) (node (lf 1187857) (lf 101716973625493) (lf 69825498701911) (lf 3309867)) (node (lf 414347110381682700) (lf 139100905971885) (lf 15638257833) (lf 3342703)) (node (lf 30239724199943) (lf 56630687948871) (lf 958563) (lf 11275075624))) (node (node (node (lf 1543577607) (lf 15301804132) (lf 1543577607) (lf 1543577607)) (lf 16040452263) (lf 6107619411) (lf 9445881521099197104318)) (node (lf 1812127763) (lf 12886417588) (lf 6913040483) (lf 3309887)) (node (lf 14966546583) (lf 11732696719070832541742) (lf 68726792429613) (lf 9664462864)) (node (lf 26940786663433) (lf 1908945) (lf 2023651) (lf 12080472116))) (node (node (node (lf 7305658333200028598407) (lf 139654889193596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751783057) (lf 1794139) (lf 3350935)) (node (lf 12147925139) (lf 35738222026805) (lf 9003074083391570215076) (lf 3293515)) (node (lf 319523) (lf 106115691421873) (lf 69826438094895) (lf 786456)) (node (lf 8560118009301034123428) (lf 1925339) (lf 16980549861) (lf 17046683702))) (node (node (lf 9887797121270329483268) (lf 3959873587) (lf 53332555702301) (lf 3244315)) (node (lf 13745439023113) (lf 95507501207548606221221916) (lf 9076870068535266394310) (lf 3342685)) (node (lf 99517145063557) (lf 680003) (lf 16040960177) (lf 126454307012636)) (node (lf 1925307) (lf 8707854109071898083468) (lf 16980598971) (lf 15301640259))))) (node (node (node (node (node (lf 155655) (lf 1925187) (lf 155655) (lf 155655)) (lf 7315267629) (lf 6375989319) (lf 68727732019293)) (node (lf 112710479126669) (lf 12550824083) (lf 16980353243) (lf 3309861)) (node (lf 1269787) (lf 139101174472891) (lf 9076870067985174806694) (lf 3228003)) (node (lf 125906229436549) (lf 1859779) (lf 17248919761) (lf 139648446742556))) (node (node (node (lf 4630683653) (lf 17046683734) (lf 4630683653) (lf 4630683653)) (lf 4228259887) (lf 53331750412305) (lf 9445872510601273245884)) (node (lf 97316510998665) (lf 9002839869819446395028) (lf 12913288357382577635406) (lf 3309873)) (node (lf 88521223348365) (lf 9298010295745849426076) (lf 1925227) (lf 3277179)) (node (lf 88859811120685952352403462) (lf 13893165191) (lf 1007667) (lf 11275272232))) (node (node (node (lf 2617434119) (lf 15436021862) (lf 2617434119) (lf 2617434119)) (lf 26941189333009) (lf 1810643) (lf 17249067201)) (node (lf 15944596496403) (lf 4094124083) (lf 59930430971973) (lf 3227973)) (node (lf 855771900466610318) (lf 17114341567) (lf 15906676941) (lf 138548129792016)) (node (lf 468396903785332744) (lf 745549) (lf 2056371) (lf 12885426230))) (node (node (lf 22541666164741) (lf 106114751766673) (lf 8255168603) (lf 3293449)) (node (lf 1237015) (lf 68723570860061) (lf 57731273252903) (lf 3260753)) (node (lf 55528357437477) (lf 141300197728433) (lf 16040911023) (lf 983064)) (node (lf 385069) (lf 7315529805) (lf 2007221) (lf 125357211287616)))) (node (node (node (node (lf 1106053) (lf 1597560) (lf 1106053) (lf 1106053)) (lf 3984766962290204639244) (lf 7449731087) (lf 563017031416119356)) (node (lf 9731956871) (lf 270245118056103956) (lf 16980353181) (lf 3260711)) (node (lf 10537361555) (lf 106115557138605) (lf 66527500754985) (lf 3309933)) (node (lf 1026919682631049348) (lf 15369609413) (lf 1153052362330144976) (lf 15301640227))) (node (node (node (lf 11074084997) (lf 1925216) (lf 11074084997) (lf 11074084997)) (lf 7449468967) (lf 14027448465) (lf 69827176546398)) (node (lf 7674638247921714299016) (lf 34638307680279) (lf 53332690051153) (lf 3178813)) (node (lf 8117414157133615939732) (lf 35738356211759) (lf 1007723) (lf 85771570872336)) (node (lf 127005338427527) (lf 1630405) (lf 549502932790951986) (lf 105565196386356))) (node (node (node (lf 11208302727) (lf 1925240) (lf 11208302727) (lf 11208302727)) (lf 35737416605713) (lf 1098999269451923604) (lf 3187075)) (node (lf 29139004497941) (lf 8254906427) (lf 4280131069392286416932) (lf 3227975)) (node (lf 999903581619536014) (lf 1581121) (lf 15906480301) (lf 11274616856)) (node (lf 92919941079177) (lf 1695949) (lf 9224480056518695862450) (lf 786486))) (node (node (lf 11342520455) (lf 11879653521) (lf 16846135515) (lf 3326221)) (node (lf 47830433718279) (lf 35738221912093) (lf 495453140528414790) (lf 3227987)) (node (lf 55528894341157) (lf 9445602264933595545760) (lf 140203773452495) (lf 98966515908636)) (node (lf 876591) (lf 7315628109) (lf 8389615707) (lf 12885884992)))) (node (node (node (node (lf 1597587) (lf 17047249022) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 16040730831) (lf 141304224653501)) (node (lf 11745222791) (lf 522450545680875540) (lf 53332690034775) (lf 3195179)) (node (lf 981886983818403986) (lf 139101174472877) (lf 128108608659625) (lf 3244399)) (node (lf 30239321546759) (lf 15369609413) (lf 1153052362061512880) (lf 11274838056))) (node (node (node (lf 13221798021) (lf 126459138850916) (lf 13221798021) (lf 13221798021)) (lf 11879702695) (lf 14027432081) (lf 9445881521099734106334)) (node (lf 1204243) (lf 30239925518358) (lf 6510329936) (lf 3211583)) (node (lf 10805797007) (lf 69823216672815) (lf 2056427) (lf 9664225296)) (node (lf 1384489) (lf 1712325) (lf 2007251) (lf 12080382004))) (node (node (node (lf 11208417415) (lf 17047576702) (lf 11208417415) (lf 11208417415)) (lf 11215908654132681342992) (lf 51682885648406) (lf 3260675)) (node (lf 10182836931262867980292) (lf 16845873339) (lf 9003074085041039229092) (lf 3195211)) (node (lf 12953329809) (lf 4362584124) (lf 1957999) (lf 548888)) (node (lf 128105521160357) (lf 1794255) (lf 8389566565) (lf 1925174))) (node (node (lf 1155085) (lf 3691421747) (lf 68725987057755) (lf 3211543)) (node (lf 10256632912558071889926) (lf 68723570810925) (lf 495453140528185382) (lf 3178845)) (node (lf 88255274414894044026257412) (lf 1597507) (lf 9372022478413690945710) (lf 10469687324)) (node (lf 1925293) (lf 15906480325) (lf 114248139091603012690067514) (lf 1597526)))) (node (node (node (node (lf 2483101701) (lf 876630) (lf 2483101701) (lf 2483101701)) (lf 15906349229) (lf 13893165199) (lf 9445872513900345131196)) (node (lf 44533509398537) (lf 103915996881045) (lf 69825498701903) (lf 3326251)) (node (lf 414364153013288972) (lf 139100905971869) (lf 1908965) (lf 3252619)) (node (lf 56628540203047) (lf 56630687883271) (lf 958547) (lf 125355600674856))) (node (node (node (lf 2617319431) (lf 138553766936676) (lf 2617319431) (lf 2617319431)) (lf 16040583343) (lf 5839151123) (lf 9445881518900173848766)) (node (lf 10134659219) (lf 12416614568) (lf 106993846205060452603936802) (lf 3326271)) (node (lf 14966841499) (lf 12953575611) (lf 59930162339885) (lf 125353990062096)) (node (lf 57727112241161) (lf 1712265) (lf 2023635) (lf 15772057652))) (node (node (lf 1122313) (lf 12953460911) (lf 6376104027) (lf 3178761)) (node (lf 99516339626117) (lf 35738222026781) (lf 9003074085041038983332) (lf 3342667)) (node (lf 417827) (lf 141300197744825) (lf 13503516619794991923246) (lf 15301640216)) (node (lf 8560081976655523119240) (lf 1053962173398220994) (lf 2072821) (lf 12885450816))) (node (node (lf 9887797121271134789636) (lf 3691405331) (lf 68725987057693) (lf 3277083)) (node (lf 1677901844) (lf 95509714830349899919622172) (lf 9076870068535266394278) (lf 3162463)) (node (lf 125906229469349) (lf 811075) (lf 17248936145) (lf 10469859356)) (node (lf 128655344124076) (lf 1695823) (lf 17114816731) (lf 15302418532))))) (node (node (node (node (node (lf 286727) (lf 1597547) (lf 286727) (lf 286727)) (lf 4094009381) (lf 7449731143) (lf 68727329366109)) (node (lf 918828891648401540) (lf 1482805) (lf 14832853149) (lf 3162407)) (node (lf 50029725442067) (lf 103916399665309) (lf 1908841) (lf 3178861)) (node (lf 810742502202318980) (lf 1613893) (lf 17248919729) (lf 442403))) (node (node (node (lf 4630814725) (lf 15301640288) (lf 4630814725) (lf 4630814725)) (lf 7449485359) (lf 53331750395921) (lf 2089087)) (node (lf 114908697043081) (lf 9002857884217955877012) (lf 17114587355) (lf 3326257)) (node (lf 103914386137229) (lf 1564735) (lf 893035) (lf 3309947)) (node (lf 96218610196615) (lf 15503777927) (lf 811091) (lf 138549740404776))) (node (node (node (lf 4764917767) (lf 138553901154406) (lf 4764917767) (lf 4764917767)) (lf 35737416622097) (lf 1810629) (lf 17249050817)) (node (lf 29138736029715) (lf 8254890043) (lf 4280131071041755430980) (lf 3293509)) (node (lf 999887088542466190) (lf 17114325179) (lf 15906676909) (lf 139647641436176)) (node (lf 468400752277372936) (lf 876621) (lf 1859795) (lf 548918))) (node (node (lf 22541666230281) (lf 12953460909) (lf 6376087579) (lf 3326217)) (node (lf 30238247673875) (lf 35738221977645) (lf 61029808365639) (lf 3293521)) (node (lf 29139809902597) (lf 141300197695665) (lf 17114718415) (lf 16912449560)) (node (lf 483373) (lf 5436448781) (lf 17114783975) (lf 126456722931776)))) (node (node (node (node (lf 1597573) (lf 16912449603) (lf 1597573) (lf 1597573)) (lf 11879686309) (lf 4058707078566841466894) (lf 563017031415988284)) (node (lf 11745239183) (lf 522450545680990244) (lf 139103053652125) (lf 3309863)) (node (lf 12550643867) (lf 106115557138589) (lf 66527500738601) (lf 3342701)) (node (lf 1368103) (lf 1876165) (lf 1153052362330144944) (lf 98967321215016))) (node (node (node (lf 10000375941) (lf 983136) (lf 10000375941) (lf 10000375941)) (lf 4228243471) (lf 14027448465) (lf 69827176546366)) (node (lf 7674638256168252850316) (lf 34638307581975) (lf 53332622934096) (lf 3195197)) (node (lf 8117414157133615939724) (lf 69823350956087) (lf 1941739) (lf 98965710602256)) (node (lf 95668787273862) (lf 1712327) (lf 2023669) (lf 12080144436))) (node (node (node (lf 13355786375) (lf 16912449643) (lf 13355786375) (lf 13355786375)) (lf 35737416572945) (lf 52232641470535) (lf 3195139)) (node (lf 29138736029701) (lf 4501284810151336230938) (lf 4280131071041755185188) (lf 3293511)) (node (lf 999903581216882830) (lf 35738356260913) (lf 139104127590573) (lf 12080021528)) (node (lf 128104984289447) (lf 1679555) (lf 8389599349) (lf 15301640246))) (node (node (lf 9731907717) (lf 12953460881) (lf 14967070875) (lf 3326223)) (node (lf 47832447000599) (lf 68723839311917) (lf 495453140528414758) (lf 3277139)) (node (lf 55528894275589) (lf 9445602264933595480224) (lf 140203773452463) (lf 10469425180)) (node (lf 876603) (lf 6241755149) (lf 8389615675) (lf 138551351017536)))) (node (node (node (node (lf 106662426886276) (lf 786518) (lf 106662426886276) (lf 106662426886276)) (lf 11611185293) (lf 14027448463) (lf 141304224522429)) (node (lf 13892706439) (lf 103915996995749) (lf 69825498701915) (lf 3244331)) (node (lf 1286173) (lf 139101174472861) (lf 1908967) (lf 3285391)) (node (lf 56628540153895) (lf 15369543813) (lf 1153051262549885104) (lf 13087604776))) (node (node (node (lf 7231862348606289805445) (lf 15301697636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819243183) (lf 1712273) (lf 9445881521099734106302)) (node (lf 1543675923) (lf 34088551759894) (lf 6510313552) (lf 3244351)) (node (lf 14966595739) (lf 11732417495893935570990) (lf 1941613) (lf 13087408144)) (node (lf 26940786663461) (lf 1908933) (lf 2007219) (lf 125356405981236))) (node (node (node (lf 13355901063) (lf 16912449656) (lf 13355901063) (lf 13355901063)) (lf 97318524493969) (lf 47834259308566) (lf 3293443)) (node (lf 99516339626131) (lf 9224227824150620029082) (lf 8707908163813707907236) (lf 3244363)) (node (lf 106113677893777) (lf 4362584112) (lf 69826438291535) (lf 1597464)) (node (lf 101716705222793) (lf 1925327) (lf 8389566517) (lf 983094))) (node (node (lf 24740957921293) (lf 3959857203) (lf 53332555816989) (lf 3227927)) (node (lf 10256777044238822162438) (lf 68723570810909) (lf 128108608413863) (lf 3277149)) (node (lf 99517413531813) (lf 565315) (lf 17248936173) (lf 10469769244)) (node (lf 1532079) (lf 15906611405) (lf 17114833147) (lf 786499)))) (node (node (node (node (lf 4630585349) (lf 1925206) (lf 4630585349) (lf 4630585349)) (lf 15906218125) (lf 16040845519) (lf 9445872513900345000124)) (node (lf 360297316978098184) (lf 6936804533563976614036) (lf 69825364451415) (lf 3178801)) (node (lf 86322065875085) (lf 139100905906333) (lf 15638241449) (lf 3187075)) (node (lf 56628540137479) (lf 12027664488512300269574) (lf 958515) (lf 126455112319016))) (node (node (node (lf 4764803079) (lf 139653278580836) (lf 4764803079) (lf 4764803079)) (lf 8781505959783715618958) (lf 12470404365078690807826) (lf 9408965512754617893054)) (node (lf 10403094675) (lf 12886417576) (lf 15504023779) (lf 3350935)) (node (lf 12819030159) (lf 140200686117051) (lf 13429720636300764741676) (lf 126453501706256)) (node (lf 26940786647049) (lf 1044949476048404616) (lf 2023603) (lf 12080578612))) (node (node (lf 13745036271623) (lf 11879702673) (lf 6241869907) (lf 3211529)) (node (lf 10537312389) (lf 68723839311931) (lf 1892455) (lf 3178833)) (node (lf 811043) (lf 141300197744817) (lf 13503584176538449985582) (lf 15435874328)) (node (lf 8560118005452542083208) (lf 1679437) (lf 16980549813) (lf 13087801408))) (node (node (lf 86321394720901) (lf 92484965266054652776169490) (lf 68725718491165) (lf 3178789)) (node (lf 13745371906056) (lf 95509714816837451367415836) (lf 8781695141208057757862) (lf 3211615)) (node (lf 125905424130181) (lf 1614019) (lf 17248919785) (lf 15771861020)) (node (lf 1417261) (lf 5436465223) (lf 17114816699) (lf 15435874371))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x114a2fac52d0be9 0xaa242ec39b0932 0x18c214fc29f0b6e 0xd0c0fe42a98bd6) (w 0x168c318433f867e 0x18942d8862090bf 0x13cc2d482b48c43 0x218623c84b28c4b)) (q (w 0x218e03080650015 0x135e26b85b309b9 0x7c419a81910561 0x194c33f869702e6) (w 0x2c32586510c9a 0x16f42e1863489bb 0x219e2d282b290cb 0xaca434c5ab08a9))) (q (q (w 0x17dc30d486b84ea 0x17ac307486d8bba 0x21c6066829090df 0x1eda346c7170d19) (w 0x7f2439c7c10a86 0x13b243ac33d0682 0x190c30f48778976 0x15a411f48798bee)) (q (w 0x1f942a1886c90f7 0x1b5243ec7ef0fe2 0x17dc30f487f8e46 0xc442ef88789103) (w 0xe3c2a184d29107 0x221e2d1862c910b 0xae43a9488988a6 0x17dc30e488b8e9a)))) (q (q (q (w 0x5f441c81fc911b 0xcbc318488f82ee 0x3d633a80f49123 0xac233ac5bf0545) (w 0xa4a115c22f0456 0x167c146422f84ea 0x150c310428d852a 0x16dc2e2861c852b)) (q (w 0x1a6c38086da9127 0x7f244ac1f10796 0x226629888978ad2 0xa8a44dc305062a) (w 0x222244ec0db0506 0xdaa206c409081a 0x5dc14f488984d6 0x177c188861e913f))) (q (q (w 0x7c432d869c9143 0x228e42f84528d3b 0xc440bb833f06d5 0x229e2d484ca914b) (w 0x22a618e85df0c3d 0x19da455c5fb03f9 0x174c11746778e3a 0x20364068016915b)) (q (w 0x123e24785490c41 0x1132457c49b0969 0xe3c458c2a70b96 0x78a459c5e502fa) (w 0x14dc31048b584d6 0x22e62f88630916f 0x78234dc69b03e1 0x165a45dc51b0356))))) (q (q (q (q (w 0x115245ec54b04c6 0x9ac0f048bf90be 0x183a461c5231183 0xac2462c47d05ee) (w 0x11bc25548c7865e 0x5340a2841908df 0x232e1c784d89193 0x23361e5887f0e25)) (q (w 0x5840e148cf8aba 0x234e2d2889091a3 0x17dc31a48d5918e 0x236638e865091af) (w 0x7f246dc00b0d2e 0x1b5a46ec3090636 0x23661e5800b11b2 0x1b5a46fc275051d))) (q (q (w 0x168426448e18e3a 0x239624d845291c7 0x7f2473c2750561 0x1962185c30b063e) (w 0x5a40e146598cb6 0x23a616c836e8cb7 0x163c208854d07b9 0x1632475c3810b2a)) (q (w 0xd52476c5950426 0x17fc0fe48ef85d6 0x23ce175835891e3 0x23d624d80ef08b1) (w 0x21d247bc24106b1 0x54c1b983710626 0x23ee21184b691f3 0x23f632986510015)))) (q (q (q (w 0x163c2ca83f30aa5 0x2406033810091ff 0x182a481c69d0e35 0x6a40fe490587d6) (w 0x236e46d81f0920f 0xac234bc69703e1 0xc9c31f49098b52 0x24362d084c69217)) (q (w 0x7f236bc6d70795 0xc1c0fe490f8602 0x44423843198632 0x244e2fe84a71223) (w 0xa9a48ac2150545 0x1944431491784e6 0x169431846518ca6 0x1934325800a8ca7))) (q (q (w 0x193629a88f08c97 0x17f4431c4a70c7d 0x246624984b291e3 0x40248dc0670e71) (w 0x30c07e491d81d6 0x24862fb8636923f 0x8c42ae832b1205 0xad2481c62d0c62)) (q (w 0x16ac15a492384ea 0xe5c26c492588ae 0x24a62d58456924f 0x40a495c49b0965) (w 0x434096492d819e 0x24c62d2860e925f 0x126c3d449338522 0xd1c31f49358f32)))))) (q (q (q (q (q (w 0x24e6088812c926f 0x10a205fc0bf028d 0x1c6449dc7010dce 0xf2c43f86fe927b) (w 0x17fc49b487f894a 0x24fe1278358926f 0x243a4a0c5a308a5 0xbc41ac430d861a)) (q (w 0x250e2d484c8921f 0xfcc2c749458526 0x169c27643f38b2a 0x2640a5494788ae) (w 0x252e04780b09293 0xc324a6c56f03f9 0x7f24a7c31110a2 0x1b0a4a8c3030626))) (q (q (w 0x254e37086c38e46 0x25562ab85591129 0x21d24abc5a709e5 0x25661b6837304ce) (w 0xdb41b9826510e9 0x256e2e7886e86e7 0xb5a4abc95708ad 0xe1c265495d821e)) (q (w 0xac016829e92bf 0x25862aa84fa8057 0x18724b1c10f0259 0x172415249658a86) (w 0xfe404449678b66 0x196632c800a92d3 0xa924b5c08d0161 0x13ba4b6c5e3030a)))) (q (q (q (w 0x2454152496f8976 0x25c60188132922b 0x10824b9c4bb09e5 0x193431b49758122) (w 0xc5418281fc92ef 0x25861cc896092f3 0xc960f981f70649 0x19324bdc5eb0c5d)) (q (w 0x25f631e86390ad2 0x23861e588e10d89 0x25fe30d85c109b5 0x19340fe83470c71) (w 0x18ec2dc863c9303 0xc410b81888c77 0x15d629885748c7b 0x154a1d5c3810755))) (q (q (w 0x149c2a045538a5e 0x14fe293853e8a83 0x6920d0c15b0341 0x56c0d141a582b6) (w 0x9fe0ae827e8347 0xe7a21fc37b087d 0xde41d0439f86f2 0x5c60ac81708743)) (q (w 0xe222afc5290abd 0x14a42ae438986ee 0x12f629584bc8abb 0x5d20b9c15902e5) (w 0x1b445d417582b2 0x232e2f088ca9177 0x25fa493c5e1124d 0x7d4475497f8bb6))))) (q (q (q (q (w 0xdce0aa837291d7 0x2552206c4a10819 0x56426e49558a52 0x195e32b800a89bb) (w 0x2a327c64f0015 0x1a4c0f8400b8caa 0x1a4e34a81f08cab 0x9fa0f8c69903e1)) (q (w 0x1aac13f46958d52 0x1a6636983ca84ff 0xf2a354c6d50795 0x1b6c1e546ab8db2) (w 0xf2e36e83ca8da7 0x10fa36ac6f1087d 0x1bbc21f46d98dda 0x1b76379843e8db7))) (q (q (w 0x12f221fc6eb087d 0x1c0c25e46eb8e0a 0x1bb639285f4897b 0x17d2377c7290be9) (w 0x1c9c2fa46f18e42 0x1a1e38f86868beb 0x1c42379c71f0df9 0x1c7c32a46fd8e3e)) (q (w 0x1a6638f86988cab 0x19a221fc71f087d 0x1c8c34046698e46 0x1abe39186ae8d03) (w 0x193a381c7230e11 0x1c8c349464f8e46 0x1aa639186a88d27 0x1bc225ec7230979)))) (q (q (q (w 0x1c7433046f18e46 0x1a0e38e86828cc3 0x1b12345c71d0d15 0x1c7436646c58e3a) (w 0x1a5638e86948d9b 0x1baa36cc71d0db1 0x1c5c33146eb8e3a 0x19ae38b866a8cc7)) (q (w 0x1b92351c7170d45 0x1c5c00546e58e2e 0x7c638b81f08017 0x1992355c7170d55) (w 0x1c0436346658e02 0x1b3e38086ce8d8f 0x1be2373c7010dcd 0x1c0432b46f98e02))) (q (q (w 0x1b4e38086d28caf 0x1af236ac7010da9 0x1afc33746bd8d7e 0x1a4635f86908cdf) (w 0x19b2333c6bf0ccd 0x1afc353466d8d7e 0x1afe40480168d4f 0x5a1e9c3d3002d)) (q (w 0xdfc00b43838706 0x1c06403801686ff 0x5a1bac375002d 0xe1400b43818702) (w 0xf3e1e78016870b 0x5a1ecc3d9002d 0x1ff400b47058f2e 0x1c463ef80168e13))))))) (q (q (q (q (q (q (w 0x5a38bc811002d 0x1fd400b471d902a 0x1c863e480168e3f 0x5a391c801002d) (w 0x1fe400b47258eae 0x1ca63d880168e4f 0x5a39bc737002d 0x541ee40178ee6)) (q (w 0x3e00783dc802b 0x12f2009c01307b9 0x57c37543dd82be 0x1bae15c88a4897b) (w 0x133a3abc1691289 0x229c147477382d2 0x9dc46d479782d2 0xa440b387b184f2))) (q (q (w 0x17643cb47c9851a 0x4c00a880c8f2f 0x187a3efc84d001e 0x9d414847f5843a) (w 0x1ff617483588ff3 0x149c10283eb1129 0xa92400c4c90996 0xbc43b6480782f6)) (q (w 0x174441e480985d6 0xe1c26348118b9e 0x22961c3844c902b 0x4ca453c0330541) (w 0x168430549458c7a 0x22aa4c1c5d50992 0x84e310861f0426 0x22ae0c9819911b5)))) (q (q (q (w 0x7f24c2c5f70c71 0x23f24c3c26504b6 0x125c45c498981ce 0x262e06581029173) (w 0x25724c6c19712dd 0xabc0e3498f8502 0x5640e149918202 0x3ac32c499382b6)) (q (w 0x1940308658932b 0x9ec07382b2932f 0x6540c8869d0cb2 0x7240e3816b02ca) (w 0x266e13e82b29333 0x265c4cc499d81ce 0x64434b4997933a 0x267e24b84b29333))) (q (q (w 0xaca4d0c3450fb5 0x17ec30f49a38b56 0xbfc0f886b0934b 0x26a60058672934f) (w 0xe224d5c477133d 0x174426384c902d6 0x46a4d7c5a1135b 0x5443b849b1818a)) (q (w 0x31407e49b38e66 0x194434b49b581ce 0xd5c194832d1322 0x26d44c9835905da) (w 0x26de10589a68ca3 0x12ec4dcc19709e5 0x26f606286569377 0x3c00980150e21))))) (q (q (q (q (w 0x27062d282b0937f 0x1c724e1c1950569 0x271642a800f0026 0x271e03f806f0165) (w 0x25aa4e4c6431309 0xd141b7496b80d6 0x57c264878c9397 0x3ac4c4415f82b2)) (q (w 0x40406589948f1b 0x213a4c4c103136a 0x2656293852d0c1a 0x1ae24e6c6ad05f5) (w 0x273e161833903e2 0x21fa4e8c52d0c15 0x274e4ad860f0bda 0x21fc34d82c30c5d))) (q (q (w 0x1941c449d58da6 0x183a4ebc1c9099e 0x276e17289d98bde 0x277611282270c5d) (w 0x277e11282270c65 0x21d24f0c6431119 0x279629789e38a96 0xa7a4f3c5550b25)) (q (w 0x1140e249e9857e 0x272a4f5c0610202 0x1c1c2a049ed82a6 0x8141f289ef8d32) (w 0x149c4f749f18a4e 0x27ce43a836e93df 0x27724fac20513dd 0x270611282231382)))) (q (q (q (w 0x18b24e5c6451395 0x195434f49f78aba 0x9426749f984aa 0x10a434c86de93f7) (w 0x27fe19982b093fb 0x16a410081b713f2 0x28061f084c7099e 0x1b0c354837d1359)) (q (w 0x2804501c4290dc2 0x281610285409403 0x19540db827b13fd 0xddc1be87070996) (w 0x149c4f785410f12 0xe2432c86c893ff 0x2362503c377004a 0x133c295837d02d6))) (q (q (w 0x27fc0af8a07098e 0x57e24b80b701d6 0x2814501852b1359 0x10a437086c30e06) (w 0x1c0e0b089168d87 0x1a5a46cc52b0991 0x2802164c2c90d2a 0x57c08049178ba2)) (q (w 0x19c12584270206 0x125c20085d1122e 0x16a4279415f9382 0x95435383ca922f) (w 0x277410185270a72 0x256c24b849d0c16 0xada353c5d10bd6 0x16b24ffc2250446)))))) (q (q (q (q (q (w 0x200c1be89f9058a 0x2774101837b0f12 0x17442f5895b0d4e 0x27e611282b08d4f) (w 0x27f44e8c52713a1 0x14e424b84b70802 0x28062e885eb0c16 0xdf434b86950b59)) (q (w 0xb7c1bd87890012 0x17444e886a71402 0x256c10185eb13ba 0x225417280d48013) (w 0x19e407b80070002 0x2dc34c86ab0ce2 0x19c08181010f8e 0x10044e882870012))) (q (q (w 0x80c4ee8497096e 0x17ac305853912b6 0x279c31740078ba2 0x9041a6834f0c92) (w 0x262f586270c06 0x9ec2ae84bb0b59 0x1b4c38c889513aa 0x56c0ac81c48cf3)) (q (w 0x1aac36d86788f13 0x16b42f287028cf3 0x19e41bd837d0996 0x2dc0758789140e) (w 0x19c08181010186 0x14e400380090d4e 0x277416c82030a6e 0x17ac4ad84970c16)))) (q (q (q (w 0x100421185d113a2 0x80c3094007896e 0x276233cc53b0013 0x26c417d46a785be) (w 0x19a4357864f00f6 0x19403084290dc2 0x1abe0aa89ca8cd3 0x1ffc29b85610b25)) (q (w 0x204c27884c70c8a 0xde41bb837d0fba 0xf84486860a89e3 0x24ec34d47038a72) (w 0x12dc381840113a2 0x10a23c4c5d10d4e 0x130c2d6490d92a6 0x254e4d480d48987))) (q (q (w 0x27a24d4c1531395 0x11c27949b182c2 0x89c111896e93ab 0x282625d84c89403) (w 0x102c2764a0b8ba2 0xc3c3c14a0d880a 0x1144ea4a0f8622 0x5ac01284ca93ab)) (q (w 0x284e1f083889423 0x21543a3815513e5 0x28562b0859493e7 0x27ea50bc4bb098d) (w 0xf1421449fb82d6 0x191c3e243c58792 0xfb42674a198fb2 0x3142414a1b87d2))))) (q (q (q (q (w 0x1b5c35588fd0dee 0x203c32387dc943b 0xa9c2e2861e943f 0x288e2ef83111443) (w 0x1c3a512c3ed13e9 0x28162938a050d3a 0x289e29685290c59 0x18b2514c47701a9)) (q (w 0x225420189ad0b42 0x1a7433986c91452 0xd541958a0503e2 0x30c05b89e905b2) (w 0x6fc0b581010206 0x6d4143816102b2 0xf8c1248243069a 0x22e20acca27096a))) (q (q (w 0x28965028a250656 0x132450585a11205 0x289651385d1144a 0xcac2d08a050991) (w 0x289420186330c5a 0x26b2512c3e30ba2 0x17cc317855d0976 0x225438986c50656)) (q (w 0x18c24d6c6a90dae 0x1fc2515c32b0be6 0x216a516c6410c8e 0x28b651687ef0c8a) (w 0x28a41e5847b12a5 0x3ac32c800b0ce6 0x28a6080810301ce 0x18ea510c5df1441)))) (q (q (q (w 0x12ec4ea4a2f8ac2 0x28ce50581a49463 0x27da51ac437077d 0x95404f84ad084a) (w 0x1bf433586a300fa 0x10451886710ce6 0x40c05b895301aa 0x8040df816b0202)) (q (w 0x17ac4ee847d08f2 0x12d4201862c8083 0x149c46c407d893a 0x14ec101860c81ab) (w 0x19ae195835484ab 0x254a261c6050985 0xd41bf4605816e 0x14ec47182548ce7))) (q (q (w 0x1bf62a581888d47 0x71246cc0611239 0x4c384491d8046 0x224fbc00f002a) (w 0x158431f4009840a 0x70c4f58a32946f 0x1a4c34681650416 0x28ce4c986b50d72)) (q (w 0x1b4c2a089af00f9 0x1c1c17f847708f6 0x195434d86ad0d82 0xb0c519833b1326) (w 0x1b224d7c35706b2 0x282c4eb81a50d22 0x82c0e18a1b13d6 0xd642e889af02ca)))))))) (q (q (q (q (q (q (q (w 0x5ac03281c8935f 0x40c022860493d7 0x28ce4c981c70202 0x26c251cc0e30e2d) (w 0x26c608181c90186 0x26c24a2c94513d1 0x1fac4df49b1836a 0x28ee0b084ce937f)) (q (w 0x274c0e382f91331 0x23f4371842900ce 0x12cc20088d9136a 0xcfa4ccc9db096e) (w 0x18c251ec36f0106 0x9bc3a34a3f893a 0x1a5c33b80f69483 0xd5c35389910452))) (q (q (w 0x71c02289d11326 0x3de0808103016e 0x1f744e982d91361 0x7240b289d101ee) (w 0x12dc38184b30802 0xf8448640f78ba2 0x8a44db46779426 0x264c0e180d5099e)) (q (w 0xcc44d347dd8586 0xf1421484a5078e 0x1ab435886f30dca 0x264c3ee816505fe) (w 0x69217fc2c30802 0xdf425d868b0ca2 0x35426582290d2e 0xf1e1ab89930386)))) (q (q (q (w 0x1ec214866d0dd1 0xf0c214407b87ce 0x42c33e86e50016 0x1ec08d80bb08ce) (w 0x5844f480c301fa 0x19dc17f82ed078e 0xb0c4d8806100ce 0xa1c1ac835705b2)) (q (w 0x27ac4c985d1036a 0x2e25b84b30802 0x19140dc89e709e1 0x1cd440984cb04de) (w 0x1b8429b86a906fa 0x19c33b84291406 0x1ee1a684230ba2 0x2ee293852b098d))) (q (q (w 0x223217fc5f30c5d 0xf0e2ef831b0a96 0x177c1e3c6411101 0x25f4133836e87cf) (w 0x1296322834502a6 0x13c6369870d0a7d 0x165a328c71b0ab9 0x1132336c36f13c6)) (q (w 0x19de2e384b9102a 0x1b0430682df0ca9 0x133c26483890b42 0x9241218065037e) (w 0x181407587ca8cfb 0x19f4080810313f6 0x145c2b085910a6e 0x20743f9878b050e))))) (q (q (q (q (w 0x93c39c84370482 0x5ac265467d8fc2 0x2dc3028a070de7 0x12ec080810313aa) (w 0xe2420388e08e6b 0x6ec265897312de 0x12ec39a8065037e 0x1e2c143867d1036)) (q (w 0x143c2e8881d0fe6 0x145c2b084fc8cfb 0x282c0e1881b031e 0x18244f4867702c2) (w 0x38433e835905b2 0x11f423c84750eea 0x143c3f085d1036a 0xc9c49046778bca))) (q (q (w 0x237416c856906aa 0x19dc41183e70c82 0xd5a33bc7e1103e 0x1c542af82430462) (w 0x25cc203839f0d9a 0x1f2c46c8197131a 0x189c28785e71036 0x235c2b488dc8cfb)) (q (w 0x1e2239ac3e70c82 0x12cc12782430492 0x23444f447dd8a1e 0x1dd43c480e10452) (w 0x243c16c82ef00ce 0x1f741ac835701ee 0x124c39a882301ef 0x6d433e86770966)))) (q (q (q (w 0x143c3f0878b103e 0x19ae16f866a8cef 0x1cd612182490d35 0xd5c17783311129) (w 0x19ac39a83590f13 0x11e423a807d0da6 0x56451247dd8bd6 0x924121850f096a)) (q (w 0x143c4fa89ac82b3 0x27a240ac2490486 0x584468c0e1063a 0x238623d8a1b0eea) (w 0x56422e849d1029 0xcc44d741598fba 0x23840ac8357065e 0x6d414387dd1046))) (q (q (w 0x174440e87f30f16 0xd5a0acc50f0fc2 0x1c3c447dd8662 0x1e2c4ad86a70e06) (w 0x10042e8881d0fe6 0x143c2598497096e 0x231c3e547899032 0x133c26381b70b52)) (q (w 0x93c4f886c307c2 0x100424b87890016 0x20940ac84b3096e 0x1f842e887f30cee) (w 0x3da0acc8190a1e 0x1f84259878b036a 0x263440d40f78a1e 0x15542b087cb0cef)))))) (q (q (q (q (q (w 0x2056320850f11ae 0x124c07b88230cfa 0x1f840ac84730966 0x19041e140f79032) (w 0x186430b85968cfb 0x206c061851713d2 0x5840df84bb0206 0x1b0c1f084cf098e)) (q (w 0x6d4120824f13e2 0x108c20085d10fe6 0x11cc2598497096e 0x2c411850f0fc2) (w 0x1e2428787e108e6 0x56423980f7104a 0x26a2005c8190fc2 0x28f409940f78482))) (q (q (w 0x19c39c826f02ae 0x38407b89eb1466 0x208c23e8775061e 0x207c14384731106) (w 0x3de322850f0fe6 0x183a0acc30f1351 0x1ec2f684670cd2 0x10041a6806500ce)) (q (w 0x1ee28785d10e06 0x1ba434b82450789 0x1f2c46c898911fa 0x40c05b80cb10fe) (w 0x1dd44ed807b0202 0x1fcc3c5828702b2 0x12cc2008627103a 0x19e412084b70e06)))) (q (q (q (w 0x20642e8850f01ee 0x19c137873880f7 0xa1c3ba8a3302b2 0x26643f9850f13d6) (w 0x1c0c40e87f30f16 0x1f2c4f585d1096e 0x206403d80f70a1e 0x179c2aa867680f7)) (q (w 0x3de28788150c76 0x5400780130e3d 0x11ac2548159903e 0xcfc07b87ca848b) (w 0x91440f86450786 0xc4444189e107ee 0x206403d88230bbe 0xccc30482ce80f7))) (q (q (w 0x10412a8895099e 0x17ac28785d11382 0x2c2020c47508f2 0x19c39c80f784de) (w 0x25c02089eb1466 0xed41dc871f02b2 0x11341c383910716 0x43415382730b96)) (q (w 0x4b431e81050222 0x3843e581530266 0x11f43ba85e5061e 0x1e2c0da828708e6) (w 0x1f41a6881d0fe6 0x209440c850f0bd6 0x26d417d404180f6 0x23644cb88fd0666))))) (q (q (q (q (w 0xf2c35987cb13d6 0x1c0c29d86d70da6 0x256c3058497000e 0x1f402084b3096e) (w 0x1fcc3c582870bd6 0x20941a685d1103a 0x2064287800b00f6 0x40c4fd8a28800f)) (q (w 0x288a020c5d10a1e 0x55c31e8089005e 0x10ac04980b1015a 0x10402e80670e72) (w 0x7f403e825d0f96 0x17a42fd85f902b2 0x187c29b85490a96 0x6d414384730c42))) (q (q (w 0x20743f9878b103e 0x191c18885df1032 0x1f2c287815e805f 0x20743f9878b13e2) (w 0x125c25b8401069a 0x2064411802f0966 0x206a020c07b104a 0x63c1cc84f712e6)) (q (w 0x26411f85950842 0x5640fe88750ad6 0x15242a585fb0bf2 0x191c40f86210c3e) (w 0x145c2b188ec8127 0x12ec1b7881b10ea 0xf8439c84c702aa 0x23f436b83e5084e)))) (q (q (q (w 0x12143ba8159136a 0x207c049848d0912 0x174440e87f30f16 0x124c32383110bbe) (w 0x12dc21184b30802 0x24e28788d913d6 0x109c51989890795 0x24c137873900ce)) (q (w 0x20743f9878b050e 0x27ac25b84b30802 0x125c02087cb0a1e 0x1c411802f0966) (w 0x2064005807b104a 0x1ae419d40079042 0xbe2e0863e8017 0x25f2020c8d30565))) (q (q (w 0x25da03dc645067e 0x1914133825d067e 0x57e38c855c8127 0x916137815506dd) (w 0x9bc21b81550cd9 0x101c27942558c8e 0x65c25d850b131a 0x145c2b083f285f7)) (q (w 0x119e32285610126 0x13de21584310fbd 0x27f230bc5fb0c39 0x1872334c47708f6) (w 0x19b60fe88dd0a96 0x183a33bc0130ce5 0x1b5a33cc47d05e2 0x2712359c49d092e))))))) (q (q (q (q (q (q (w 0x12ca361c855002a 0x109c25b478988e6 0x21fe23e84b2902b 0x234e133825d03f9) (w 0x5a1e1c3c3067d 0x4a2470c0e101c6 0xe02476c2a70c7a 0x36c470490d81b6)) (q (w 0x106197804091c3 0xa8a4bbc32f06ad 0x17ac31648a7914e 0x264604281329313) (w 0x264e2a4848910d9 0x265e2b483490c6d 0x266607083190545 0xa82225c44b054d))) (q (q (w 0x16fc30e88a70dfa 0x28041ab46fd8b72 0x8c3418170914f 0x26be50684b4935b) (w 0xac24d8c049073d 0xad24dac32d033a 0x195c3c689b7833e 0x13b24e2c69b0d2e)) (q (w 0x26bc4e9c40307fe 0x276e2b08590935f 0x9341ac49e38a32 0x27c6104817093cf) (w 0x280e2b0851709f5 0x222506c2eb0c19 0xa605780b10052 0x114a044c4190755)))) (q (q (q (w 0x150c30d44198926 0x179c2b080929447 0x289629b84d68127 0x2482514c5450b2d) (w 0x259c26c4a338c86 0xa9448a8188947b 0x291604180b29487 0x1352523c4410899)) (q (w 0x1352524c5470302 0x123443c4a4b897e 0x10342074a4d862e 0x5544c38368881b) (w 0x11d424a84b2881f 0xbbc0048358949f 0x294607784568013 0x1732529c37b06f2))) (q (q (w 0xa0c3394a55897e 0x3f2339c29f0546 0x19cc2264a57819a 0x29662b4863a8ce7) (w 0x13ea52dca530fe5 0x179c2b68a5d8746 0x298628784ca94bf 0x298e2f385610c69)) (q (w 0x29961bd837911c9 0xdf41bb816914c1 0x8640c34a618ba6 0x29a618b862094cf) (w 0x1132535c3170c3d 0x12a431d4a6d89a2 0x12343114a6f8ace 0x12fc4654a718bba))))) (q (q (q (q (w 0x29d61c784d694e7 0x164253bc5f7132d 0x93c1ab4a798aca 0x22462f5889094f7) (w 0x224253ec38f09a5 0x175c14848918936 0x9d42d64a7f84ea 0x2a0e1be837b1503)) (q (w 0x165a511c5db1445 0x150c30b4a8584d6 0x25962ed89648c2f 0x2932543c32f06a5) (w 0x105431d4a4d8bba 0xcbc1594a898826 0xbac1474a8b84ea 0x10d404280b2951b))) (q (q (w 0x1f1e52d87c6886b 0x163a52dc42b0b29 0x174c4384a8f882a 0x190453b4a9184ea) (w 0xe3c25f84d294ef 0x2a5624984b49527 0x1d5254bc56b0b1d 0x2a242c947c78f8e)) (q (w 0x136453384d29533 0x186a2dac5b50b8e 0x176c2fb85430c82 0x2a6e116855e94cf) (w 0x1fda10bc217030d 0x12fc4424a9d94ca 0x2a8643482b4953f 0xc644c7c347131d)))) (q (q (q (w 0x9a412f81fd0c9a 0xca405b88da84d3 0x2a8e15889b5056a 0x2a960be82810541) (w 0x2a9e0d4825903c1 0xf2a554c5e709f5 0x140a555c3ed08ba 0x2252556c5610bce)) (q (w 0x61a557c333066a 0x8b40d04ab1806a 0x25d2559c4ed09e6 0x167c159442d885a) (w 0x4c00a872492eb 0x2fa55ac763001e 0x21a415940bf817a 0x7f255cc0ef156f))) (q (q (w 0x187c30d821d05a2 0x1ec63d88290843b 0x5ca462c5eb1189 0x195c34180f31386) (w 0x1bba55dc69b0d2e 0x824309446588ca 0x115a55ec2f5051e 0x2afe07982b50092)) (q (w 0x22fa560c3ff0741 0x2b245fc32f0936 0x201a092c0b1024a 0x1152403c5e501c6) (w 0x1b3438a4ac38926 0x221e4438454958b 0x18b403e893d0ab9 0x126c25a84b307c6)))))) (q (q (q (q (q (w 0x2b1e0338102927b 0x56e0ae815b0569 0x5762b085e71241 0x1b6a0adc0ef02b5) (w 0x124c31d4ac98d56 0x18b2566c5551597 0x1832567c5eb0936 0x56c3a54ad18a7e)) (q (w 0x1d2e2f3863882b7 0x56e3c5815b0f0d 0xae42f183011549 0x17841c7844c8603) (w 0x1e2e2b38a5a8f0f 0x113245bc2d9116d 0x123430f4a5b8b86 0x2b4e12b894a954b))) (q (q (w 0x239256ac3e30905 0x2b5e03e83ff0b46 0x123a56cc05d0389 0xdf425e448f862e) (w 0xf761be83dc897b 0x123a0aec64102b9 0x14244b9448f8c8e 0x2b6e284896e92e7)) (q (w 0x1aba56ec5091461 0x294c3aa46af84de 0x185e2ed861694a7 0x2aaa553c519154d) (w 0x17643b94aab8a4e 0x282e2848a0a8ee7 0x2312541c5d31505 0x28b443e48c58bae)))) (q (q (q (w 0x1bae32186ea90fb 0x2662233c5e708cd 0x16bc37e49998bca 0xf0e32283c28dfb) (w 0x1d5a339c5e50ce5 0x177c33647578bb2 0x1c0e2ea87028cdb 0x130a351c2010d45)) (q (w 0x179c51b44c38c0e 0x13fc2dd85028c0f 0x140e285898c89ff 0x119a3fcc5d30ff1) (w 0xf8c381446787a2 0x1a8e2ea86a28e07 0x2636286850f1069 0x28de3d280730e85))) (q (q (w 0x2b7e3d2806d1019 0x132a570c1691159 0x2b8e25d81690bb2 0x26f60ad80cb1379) (w 0x188451085c314d9 0x38418e848d0c3e 0x19de00a867694db 0x7441da85950ad6)) (q (w 0xd41fa818903aa 0x86422682a303fa 0x170c2e285fb0bf2 0x22a451086210a6a) (w 0x177424680e1063a 0xfd62848ae2806b 0x236a454c5d30521 0x89416180b713aa))))) (q (q (q (q (w 0xad40e18293051e 0x56c0cb827511ce 0x70c101828e91b7 0x236e0cb827511b6) (w 0x9d446d801b0525 0xfac1c448db8f8e 0x1b141c44ae5803e 0x5bc1494ae78dae)) (q (w 0x66403081c495d3 0x2bb60cb82b495d7 0x115a386c6e70e19 0xac2577c43d01d2) (w 0x13ba578c2c3058a 0x242611382251212 0x1d2a579c0ef01fd 0x27da3a5c5f70c86))) (q (q (w 0xc6c31049f79072 0x2dc503431b8a96 0x2bd60ad81030202 0x1ea257bc0e908a9) (w 0x38c4864af98a1e 0x24341d6844c921b 0x3c413e82b4875b 0x5d6100817495f7)) (q (w 0x1d1257ec0ef1541 0x8fa57fc72d08fa 0x14c44a64b018aaa 0x15024a6c5e70a0a) (w 0x167426584c70412 0x118c36d4b038b4e 0x1b6e1a4894888c7 0x25262f8849f0c59)))) (q (q (q (w 0xe82433c8670c5d 0x128444a4b058da2 0x1132583c15b093e 0x12ca584c5b30b8e) (w 0x240a1f1c4b507c6 0x56c4aa490382b6 0x1f260ad87c892ab 0x2002455c15b1155)) (q (w 0x56c325480182b6 0x193e0ad864e8c97 0x23f232cc15b0cb1 0x56c32b48fd82b6) (w 0x1a6e0ad869a8caf 0x1a5a34ec15b0d39 0x56c32a469782b6 0x1a4e0ad86928cab))) (q (q (w 0x22520f8c15b03e1 0x56c164489582b6 0x1cd60ad87348593 0x281a4d3c15b134d) (w 0x56c50e4a0782b6 0x254e0ad8952943b 0x2812302c15b0c09 0x56c4e74a0582b6)) (q (w 0x1e360ad878c939f 0x2a8a4e2c15b1389 0x56c5574aa382b6 0x1ec60ad87b0955f) (w 0x165a0adc15b1575 0x10a255dc2410846 0x1aa444a86e1049a 0x195c34781a28dc3))))))))) (q (q (q (q (q (q (q (q (w 0x1f3c28487d09617 0x1bde35586f6961b 0x29cc40d4b0f95aa 0x195c34d4a739032) (w 0x2c4e47e87149623 0x2b8c26483eb0a81 0x15060b485d90976 0x1976034864b0cb9)) (q (w 0x5cc58ac6570d09 0x1a5c34581a0962f 0x3c00987269633 0xf2a58dc82d002a) (w 0xca439a4b1d8cb2 0x2ad258fc35506b2 0x1ec519846b083e 0x177c4f0888307ee))) (q (q (w 0x19f43b183c30622 0x58422482a687ef 0xfdc2df87651416 0x1d8c1e1815d0ebe) (w 0x177c4f085371106 0x190c4b2875d0622 0x13ba1fbc3110bee 0x239a590c2b50b52)) (q (w 0x4ca591c19d066a 0xa4a09bc131026e 0x1bd42404b2582d2 0x8c58b4b278d32) (w 0x3d258bc28f0522 0x125436b40f58c9e 0x89c2ae4b298932 0x1794071844c844f)))) (q (q (q (w 0x17042e482d69657 0x2cbe07782b2965b 0x9ac3d14b3184ea 0x144c53e4b338a1e) (w 0x29f6299852f0bc2 0x215459ac49b0551 0x2c6c0ac8327068a 0x2cde1ed83d107ae)) (q (w 0x14bc29a85dd0c39 0x2ce459b88509673 0x13f21adc35f06b6 0x16427d435f8a22) (w 0x2cde299853109fa 0x2ce636b86cd0741 0x134a59dc19711cd 0x14cc297838f0bc2))) (q (q (w 0x2cfe0cb81c6967b 0x2d0641c851d1679 0x1f540cb8afd0ec5 0x1e8c31d8493103e) (w 0x2bf25a1c53106b6 0x19145a14b45832e 0x2d1e0638a069687 0xf441eb83db02b1)) (q (w 0x2d2e31582b69693 0x65c5a280ef0a06 0xf5c1e88ab50faa 0x2d0c42a87a307b6) (w 0x2d061358b411692 0x13fa5a1c5e70c6d 0x11640c78b498732 0x126c3ea80ef1542))))) (q (q (q (q (w 0xf6c55a881f1636 0x2d0c42a83d107ae 0x14c41ad8b411086 0x126c416435b8a6a) (w 0x2d3e00387bc969b 0x182a582c6591609 0x145c4214b518bd6 0xd6e1ad8b539682)) (q (w 0x2d564288a710efd 0x21540778b4d08b1 0x13fc2f383990faa 0x14cc5a9881f09fa) (w 0x2ad45a088430a62 0x2d361e883d707b6 0xa840e181690f79 0x9044fb81891666))) (q (q (w 0xf5c1ed884d03ea 0xd6c1b3836507a2 0x342df85af031e 0x1e8c5a681f9035e) (w 0xd6e5a0884314fa 0xd6c1b2cb37035d 0x210c5a981f9169a 0x16ac528435b9682)) (q (w 0xf460778367856a 0x13ec0c783990faa 0x14c4299881f09fa 0xd6e135835a94fb) (w 0x2ac626a8ab109a5 0x16b2599c43d0b59 0x3c422a44bd897a 0x28ce2f38a32966f)))) (q (q (q (w 0x168c42f83311279 0xe6440f849b11ca 0xd9427e493d90aa 0x7e4299853106cb) (w 0x2d042f3893c9683 0x7d4138809b09be 0x20b41ad87eb03f2 0x53c0a881148137)) (q (w 0x4402a8051029a 0x2aa41a581af0956 0xf5c0fd853109fe 0x7d4138853307b6) (w 0x145c04d835b03f2 0x14d42ee861a80a3 0x223c26a409b8a5e 0x14bc0fd81f91072))) (q (q (w 0x25dc3ea41158a66 0xd6c3f5824110aa 0x7d632982b0829f 0x179c31f832706ad) (w 0x9042988535029e 0x29420a7c35b0fd6 0x228a0fdc0ef1346 0x9c62f38855065e)) (q (w 0xd2e298851709fd 0x73c55488d510a9 0x14c43ea834b031e 0x1441ad87eb0a66) (w 0x1d8a028c14f0926 0x14428b84f914fa 0x73c13884fc839f 0xe6428b881f0faa)))))) (q (q (q (q (q (w 0x14c40a7849300a2 0x1461ad87eb0a66 0x53e1ad88f70fd5 0xa9a0e7c4731255) (w 0x3f406182a303a2 0x9c616c876301de 0xd621a5c95f0899 0x207c2df824104e2)) (q (w 0x16bc1ad87eb0faa 0xba41758b5487af 0x53c297853505b2 0x1ef41edc35b0fd6) (w 0x178c08a43d787ae 0x114415b41159072 0x1ef227cc9730957 0x8c0b8488f8bca))) (q (q (w 0x1a5c4d680fc9147 0x1d8c07782b30652 0x23560da8525040e 0x18fc24984b51059) (w 0x14d4193832f10aa 0x3bc3b1493d8a62 0x1f5413882730566 0x1ef440f814f111e)) (q (w 0x10ec229495f87b6 0xefc36984930732 0x215421189d30c7e 0xca4197893d0d36) (w 0xfac105895f064e 0x235426584c9070e 0x201429285310a6a 0x9c413989b50976)))) (q (q (q (w 0x14240a7888f0faa 0x14442181150ba2 0x1fac1eb83db0f7a 0x1afa08ac81f06b6) (w 0x4540eb802b00da 0xb643ea82710506 0x1ef440f814f111e 0x82c264402b87b6)) (q (w 0x2cf441c4115840e 0xac426414f8a12 0x65c48b88c68057 0xe74079895683af) (w 0x1a5c103835884e3 0xca4196827111fa 0x149440f8afb06ae 0x1444218241100a))) (q (q (w 0xd6e00e835b0fd6 0x9040e181c70faa 0x14442187a30a1a 0x65c3ea43d78056) (w 0x1e8c028884307ae 0x70a015c84d0056 0x1f540cb8b3f06b6 0x141c02888430482)) (q (w 0x148c01540518056 0x1a5a015c0510f46 0x65c15b40518d06 0xf5e16c835886b7) (w 0xcbc0eb84ab03e9 0x1a7438d41d7832e 0x14d62f5860c87b7 0x223e24d832f0c65))))) (q (q (q (q (w 0x231e197849b0c61 0xa3246ac47512a9 0x126c257491782c2 0x5a42ec828e927b) (w 0x191428b858e92af 0x257e015852f0a62 0x14c44d1c5230b1d 0x26b6322802b0a5e)) (q (w 0x4040b480ef169d 0x20e43a08067038a 0x164c283851d086e 0x14bc298802b0b1e) (w 0x1f544d687a3032e 0x20b44af88430c8a 0x33c06389c492bf 0x164c1dd858e935b))) (q (q (w 0xeee015852f0a62 0x61a5a0c78d0d2d 0x126c40f4b4d8066 0x2d4e2c88423096a) (w 0x215429785310056 0x2d563f5882d12be 0x131a5abc6590db9 0x1afa5acc4cb13e2)) (q (w 0x2c7235fc0b5011a 0x9dc1474b5b818e 0x12742ab862c96bb 0xa4c067838896bf) (w 0x2d8e032892c96c3 0x1b145b0827911fa 0x12ca5b0c169100a 0x1acc36b8b6588ea)))) (q (q (q (w 0x282c575853916c2 0x2014292816907ea 0x21342f585cf16be 0x2d863f5895f10aa) (w 0x1c24d8b450fa9 0x1e8c4218b610f7a 0x147429185171072 0x20b44288b550a0e)) (q (w 0x257c42a83bb0c8e 0x1c1a3f5c7630fd6 0x9240e4495f8caa 0x3bc5594b5582ca) (w 0x2d8625d8add08a2 0x132c26380c713e1 0x6c02f83890cb2 0x207c5b0810101fa))) (q (q (w 0x1b5c342868f0d8a 0x12ec4d786d30796 0x11e40a78b3d1072 0x149425b84b508ea) (w 0x53e42685cf100a 0x53c42185e714f9 0x10dc41686490e82 0x6d429185910846)) (q (w 0xd34015852f0a62 0x64c19d414f8c06 0x71c1ab8b3f05be 0x1434127806706b2) (w 0x281c37986588677 0x40408180b715ba 0x12ec426850d100a 0x2c435f86588d8b))))))) (q (q (q (q (q (q (w 0x201402e806500c2 0x1b1441c46bf8056 0x16444e386bf0a3a 0xcec3a0843702a2) (w 0x126436983cb0d76 0x11e423e877f103e 0x14c425b84b508ea 0xac402852f0a4a)) (q (w 0xcee42685cf0c4e 0x40456e8af507e9 0x1c07787d48d8b 0x213408086c50f7a) (w 0xbac5a746c59072 0x11d4259860f092a 0x1b1403389fd0bda 0x20e425d8703135e))) (q (q (w 0xcec21185910a3a 0x14bc29285310a1a 0x21342e7802b100a 0x179c28b83648677) (w 0x14c4324833b1086 0x180c1a6853303f2 0x71a0a7c14f0f46 0x149432b88ab0e6a)) (q (w 0x2b7405b8a11100a 0x2134080810316aa 0xe744b941f98976 0x53c41641998332) (w 0x53e1dd87eb0ec6 0x1ba40a889c70d7d 0x1d0433484290efe 0x12d41f181f900ce)))) (q (q (q (w 0x149424d892b1456 0x12ec4d785d1100a 0x145c421851d1072 0x14bc298802b0b22) (w 0x21543d1881f109a 0x214441687eb0c82 0x28720fcc763029e 0x40c021802107de)) (q (w 0x19c05080a3038e 0x1d0422e849d049e 0x108c21b84b7096a 0x1e8c402852503f2) (w 0x20b43f5864110aa 0x10e3b1814f10a2 0x14c4021850716a5 0x190442a802b0a5e))) (q (q (w 0x10e0a78851105a 0x20b425b84730135 0x14c402185930846 0x53c428802b0a5e) (w 0x14c42918b528087 0x132a04dc02b0a5e 0x26c42a40a38046 0x268c428882d0c82)) (q (w 0x14bc298814f0086 0xcac17f402b8056 0x26e116869c8087 0x53e08180650cad) (w 0x7e634b819511f9 0x182a19dc43d11f9 0x19621b2c5ed08ba 0x18321ddc0e901da))))) (q (q (q (q (w 0x18ea1f7c5ef05c6 0x80c44a4525864e 0xfc01e83668a5f 0x1a4c344453181de) (w 0x19a619383548a67 0x1a6a299c5330345 0xada35fc3310656 0x80414746c5831e)) (q (w 0x2252379cb170dd3 0x11e440a4741892a 0x1dfe1938aca8ec7 0x23f23d1c4950795) (w 0x67c13847bd81e6 0x8a411884ee84e3 0x239c0db828e8fab 0x236c0e247eb86a6))) (q (q (w 0x772402c1690976 0x3b407f4815831a 0x1240e3481f80c2 0x1afa416c3a1007e) (w 0x3cc32c483985da 0x19641ce84569087 0x101c2af484d8776 0x11842d6485192e6)) (q (w 0x22ae203898890ab 0xeaa46dc4a108a6 0xefc058841d011a 0x107629d860c8757) (w 0x7140e482230349 0x268e03381c88447 0xce24f8c0490389 0xd143a54a118d6a)))) (q (q (q (w 0x29f62f7860c8e97 0x71a565c4e90b59 0xada0bac1c502ea 0x2d3e4338b3d89d6) (w 0x2c1437f84a3065e 0x196a251c4050c9e 0x7c435846ff89d6 0x195c13f46b185fa)) (q (w 0x1294189897c84ff 0xb9c0b6828c894b 0x1076177841c96a7 0x29f25b0c51d0b2d) (w 0xb1c2d64a7d85be 0x1d9c1fb876896cf 0x14dc51d43f78e9e 0x2472510c6211442))) (q (q (w 0x28ee157891d8036 0x2da600d80230391 0x2dae296852b0b59 0xf2a5b6c5171559) (w 0x58c26e4b6f8be2 0x16a5b8c16904ea 0xb0c3184b73811a 0x12fc5544b758be6)) (q (w 0x1f125bbc5110ac2 0x135a5bcc76f062e 0x2d725bdc5430a3a 0x186426d4b5d85c6) (w 0x16943054b7d8bb6 0x1edc53387c096ff 0x2db44234b818f86 0x2e1613b87349707)))))) (q (q (q (q (q (w 0xa5416c891712fd 0xb4444b49178a86 0x8542dd897d11ae 0x176c28e8b7b09a6) (w 0xac2fb89650a86 0x25f601f89f0912f 0x115c022803b0389 0x191c3f1497d92fa)) (q (w 0x2e1e47e870a93e3 0xa32018c031042d 0x2d0a10bc16305e6 0x15841af4b438ac2) (w 0x13d21afc5e7097e 0x170426944f5832e 0x2e2e2dd84d29713 0x266a5c6c51109a5))) (q (q (w 0x7c0e2499b81e2 0x2e3e57d8659004e 0x1edc3e1835f0f71 0x153e2a781869723) (w 0x2e325c9c1970741 0x21cc2ed8b8d897e 0xcfa5cac7b70f72 0xac0fe433f8056)) (q (w 0x21d6015887483fb 0x23e2375c02b0dd5 0xac47f48f98056 0xc2e015830a91ff) (w 0xc3218cc02b0631 0xac4a8430d8056 0x2566015895892a3 0x25e21b9c02b06e5)))) (q (q (q (w 0xac46e49798056 0x2606015898091bb 0x84a007c02b001d 0xac4c342138056) (w 0x4e0158012930f 0x95200ac02b0029 0xac33642558056 0x1ee015807a8cdb)) (q (w 0x234a4ccc02b1331 0xac1e148d38056 0x24e01580928787 0x872207c02b081d) (w 0xac134421d8056 0x19de015867684d3 0x1ee2015c02b120d 0x1d2e3d687c30e96))) (q (q (w 0x213a483c27b16cd 0x2dc07a4b6793a2 0x3c39440f58eaa 0x2e5e196869a8e53) (w 0x1c824e6c6551399 0x1c5a5ccc00f002a 0xc741f34b9b802a 0x540098722973b)) (q (w 0x149427c4b9f801e 0x13e628181970aaa 0x26cc0aa81530e59 0x26ce2b4830c8a4b) (w 0xdaa5d0c275157d 0x178c51e49b39366 0x1dda51ec17d0a3e 0x15a44a84ba382a6))))) (q (q (q (q (w 0x9ac31d8ba59352 0x1ca25d3c3450c8a 0x135a394c0150026 0x2ea628f81790a8e) (w 0x2eae43a826b06d1 0xc4414f826b0dd5 0x2eb61e188888dd7 0x1c1600780150e09)) (q (w 0x2eb618886431759 0x29624c0c9971301 0x2ec646e8baf8692 0x19d25d9c34903f9) (w 0x226431f46758b5e 0x184a44cc5c50502 0x16941474bb585d6 0x3c0098b9a976f))) (q (q (w 0xb6c173869a9737 0x2eee178876a9773 0x135a5decbb70c1d 0x132a5dfc51f0a86) (w 0xd2431d4bc18976 0x225e32088969787 0x14025e2c5550c75 0x2ec41f345018b92)) (q (w 0xb7c1aa4bb18c82 0x2f2602f8100978f 0x2f2e12c826303f9 0x7f25e6c52303ba) (w 0x4b40418bcf821e 0x1d4a5e8c30b0266 0x16dc4ae4bd387ee 0x129c25489be8b6f)))) (q (q (q (w 0x2f2c2b4859297ab 0x18741f8830911ba 0x177c2fb85490c36 0x5400980168613) (w 0x129c2548bd7801e 0xc2632083091762 0x2f66173816d051d 0x2e62382c0130e09)) (q (w 0x8a40d14b998026 0x2f7657d899b17b7 0x22d25efc06d1185 0xa3a45ac17d0a42) (w 0x27741a94be18412 0x150c2ed8b8897c7 0x1d745f2ca230a3e 0x234c1b74be78ece))) (q (q (w 0x2fae10589cc97d3 0x12c07c4bed8462 0xc3c44f8baa81f3 0x2eae2b284fc913f) (w 0x263e0fe864d131d 0x2fbe12c81a703c1 0x18ea5f8c0ef01f9 0x26ce322826b1366)) (q (w 0x186412c856b0b25 0x129c3ef4bf391ba 0x2fde253863a97eb 0x2fe62a1851f09a9) (w 0x7f25fdc8fd1651 0xa8c14f828102ee 0x2ffe1cd845897fb 0x18ba600c53b160d)))))))) (q (q (q (q (q (q (q (w 0x159c3ef4c03845a 0x301e2b9863e980b 0x30262a2838d09ad 0x2f2a5fac4a917e9) (w 0x15a447f4c0b868e 0x2f8a606c9510626 0x155427f4be38662 0x30461dd83ca981f)) (q (w 0x16be2d785bb09b1 0x273a609c03d09e5 0x305e15a8c158452 0x257c29f4c199662) (w 0x306e218859692bf 0x307602e8399077d 0x2c7260fc68b1651 0x2c4258ec39d0736))) (q (q (w 0xe646074c21833e 0x308e04880b0981f 0xd5a028c05102e5 0xca45cb4c25848e) (w 0x15bc1a48920972f 0x18c1dd4c278bce 0x30ae031892c9853 0x1ac2616c01d0519)) (q (w 0x30be16186b1840e 0x30c625384a91731 0x2dc2619c30b0c3d 0x9040e44b7182ce) (w 0x188429b8772986b 0x30e60b484c8986f 0x17dc31b841f1309 0x84e23982129877)))) (q (q (q (w 0x1f2261ec2d90519 0x22dc3ab4217842e 0x158c27f48b7851a 0x31062a5833e987f) (w 0xdaa569c07315a5 0x223230ec61d13ca 0x16524f2c15d1882 0x153c26c4c438ac6)) (q (w 0x163a2a7c5db09a6 0x24c2b0815d1882 0xe4c0c284d89883 0x19dc21585968727) (w 0x134c2fc88d3071a 0x143c41344d589aa 0x170426a46778f36 0x150c2ed89650c2e))) (q (q (w 0x2be657c883e89ab 0x13f2519c56f1465 0x143c3c74c458ade 0x13543ae4c478f6e) (w 0x312e2a187ce9893 0x28ca620c5171881 0x28ce4bc8315067e 0xad226ac51d09a9)) (q (w 0x13544134c4d8b3e 0x2fa643a8be8989f 0x85a628c4d5107d 0xe8c61f4c538442) (w 0x7f40158c44987f 0x10ac6214c458bce 0x15842b186c29887 0x315e2a581fc98ab))))) (q (q (q (q (w 0x252a62cc34703f9 0x158c52e4c5b84be 0x28262858a088ac7 0x2eca52ec18f181d) (w 0x14445254bb3868e 0x303e21284b49497 0x1c1262ec6571771 0x17045584c5f894e)) (q (w 0x1840804c618c36 0x3196074865698c7 0xc82633c4a7173d 0x58c1474c6985a2) (w 0x302628e8c0898d7 0x281a61fc517187d 0x142c5714c6d87d2 0x1b6e25486da95c7))) (q (q (w 0x2d42536c5e314d9 0xae43754b518b9e 0x2eb615c8bac8dd7 0xe4a5fcc5db17f1) (w 0x145c2b143938bc6 0x28161028a048ac7 0x2cfa574c5d915d1 0x180c5ca4b3f8a1a)) (q (w 0x2c161bc8b04972b 0x22d25ecc5d917b1 0xc644c748b58572 0x28362eb8a0c931f) (w 0x2af25dac5d71769 0x17941d64abd8bae 0x2ce61bc8b38875b 0x22624d9c2b91365)))) (q (q (q (w 0xae444f48998b7e 0x2c761bc8b1c913f 0x2422637c5cf0c1d 0x142c2a04909833a) (w 0x12961a284a48a83 0x30325eec00517b9 0x289c4814c0d8c8a 0x128e1bc84a29207)) (q (w 0x7f41dc83b717dd 0x3410c81890502 0x172c22684d10ce6 0x123415185c50c46) (w 0xc74070829f0bbe 0xd6536803489a3 0x1292339c153113d 0xc5c60644a58c8a))) (q (q (w 0x29b62538ab4913f 0x315a606c3470cd9 0x315e30f86210bf6 0x15ac2ca4c718616) (w 0xe941df4c738856 0x2fe60be8bf898eb 0x18ea59dc3271675 0x302e2b3878b1816)) (q (w 0x188a63bcbaf18e1 0x2b142ae4b899712 0x309c606815c958b 0xa4a63cc6410bee) (w 0x8d40d7416782ce 0x31ee28b8c3f1886 0x31f6080805d077d 0x2f0e4c78bf51785)))))) (q (q (q (q (q (w 0x301e2548349180d 0x2ff2569c43715a5 0x14243cf4c7f91ba 0x20a24c6c98d0f3a) (w 0x1d7a640c79b0a1a 0x2122641c74d0a1a 0x18ca642c7a90a1a 0x126c47281f514ba)) (q (w 0x1e4428787ce990f 0x322e1978c869913 0x12fc52582151561 0x2f2c4758c44842b) (w 0x298c1a38aa9094e 0x17dc320815d0ac2 0x20fc284884891d7 0x1edc28487b89553))) (q (q (w 0x31fe2ef8c7e991b 0x323e3ae85090ebd 0x177c46e89a503f9 0x5400783848bbf) (w 0x16cc30f4c918026 0xb6c58b45b38b82 0x101c59c4c9383ce 0x325e0338742992b)) (q (w 0xa4a45bc169116d 0x1f44814c9984f2 0x3f264dc5a51207 0x3b407e4c9d81d2) (w 0xa340b787b0993f 0x114a650c5d916a6 0x1b3c3698ac108be 0x329607684549947)))) (q (q (q (w 0x329e3698ca308be 0x22120d2c03d0349 0x221625f85dd0a26 0x32a624284890e09) (w 0x1d2e249849b0e95 0x21e2534c48d14d1 0x15942ca4cab9466 0x95612a826f12f2)) (q (w 0x232c2a7803312e1 0x12fc2468513071e 0xd640df828c8a9f 0x123444087da837f) (w 0x2ee43b783570662 0xb6416d82e90e6a 0x1940df80e90cae 0x177440f810301fa))) (q (q (w 0x22063e387ab0fa6 0x17742fb87f510d9 0x220644087908feb 0x1d1c21b851704a9) (w 0x2de4629897884ab 0x207c398837305b2 0x1f4c15e85d3158e 0x1f1c3e287910f56)) (q (w 0x1cd21b9c7d71102 0x126c516488185b6 0x2de656b84b492e3 0x8a4644865b0f9d) (w 0x1cd40a883570a9e 0xba416d8bb90ede 0x1f4c3c881bf05b2 0x3a432b8a190f56))))) (q (q (q (q (w 0x40c07e873100ca 0x1f1c3c88ac7103e 0x6fe1b987d70c06 0x1e4a1b9c4071609) (w 0x2a943a4454f8c8e 0x12142448ab4954b 0x6fe0df875098a7 0x20ca644c2430fb9)) (q (w 0x10145824cad8c82 0x32c6048814c995f 0x32ce25f85131195 0x2440a684130161) (w 0x32de01f8b04996b 0x1f7a005c1f10015 0x7f265cc4850912 0x12245eb4cbb846e))) (q (q (w 0x24ac3c24cbd890a 0x32fe239848d0eee 0x249e25f817f124d 0x3282660c5c10439) (w 0xbb434d4cc39772 0x17c42344cc585ba 0x30c2234c49f0876 0x32ac4e48cc78912)) (q (w 0x27263ed89a10bce 0x330c35f8c2500d1 0x2d4c32786570cbe 0x309464d8ae8984b) (w 0x2a7c3e74b5396a6 0x1f1c26f849b16a6 0x3a408185dd0fa6 0x330254fc0fd01da)))) (q (q (q (w 0x5744cb8a63198e 0x17dc2f3864111d6 0x1f143e68a9f0fb6 0x1eac28c85dd036a) (w 0x17744e448eb837e 0x7f44bc89a49393 0x9ac2ca88bd0aca 0x12cc21184731432)) (q (w 0x1f344e4849b096a 0x177428c88eb069a 0xa420dfc1bf0c06 0x6fc3a848bd84ee) (w 0x15545a481fa837f 0x3bc36280ef10ce 0x23ae197851b0d8b 0x2c2a4d2cbf1037d))) (q (q (w 0x2dac34949c9887a 0x68c5858689087a 0x7429882070586 0xad457987f90452) (w 0x9d445685d31662 0x221a50cc0ef0f8e 0x23d45508a5d94ba 0x24be06c892e953f)) (q (w 0x27225a4c0ef1515 0x2ae45508455066a 0xd624e4c0ef0f8e 0x2d4e173828d0402) (w 0x2a7e24d80ef153d 0x104c11f8bcf0295 0x17645924bcf882a 0x17dc4638768964b))))))) (q (q (q (q (q (q (w 0x146464548c78bd2 0xcbc24d885f184b 0x322c32087689917 0x12343ad88c70c3e) (w 0xb643a982e90e92 0x32cc3ae48c78bba 0x326e3a68ae11917 0x22b40b087f9118e)) (q (w 0x26943a781bf0eca 0xac2a88ab4918f 0x155427d84fd0746 0x17a42fd85f90c5a) (w 0x187c31085b30b72 0x1cc61145518a36 0x17743c485509983 0x326c2a8c75b0936))) (q (q (w 0x1fe416c88ad02c2 0x6fc4d2874f0eca 0x32ac61d8c52837f 0x1da42f38c53868a) (w 0x269446385dd037e 0x126c42f8c86837f 0x321e0248458934b 0x6fa64dc0f3056a)) (q (w 0x2a920dfc8c70c8e 0x231e2ee82d905d2 0x2a962ee848d1865 0xe54009801506fd) (w 0x101c65b4395872e 0x33c07d8459110e 0x23921cbc49b018e 0x1bec5608ad50876)))) (q (q (q (w 0x40407683bb0da2 0x1f1c25a892b072e 0x33c06684df0c06 0x18458243978936) (w 0x116444384070202 0x6fc1cb87cc9583 0x30ce2b187de872f 0x318a655c43908a9)) (q (w 0x330e4de8c6381da 0x221c203843b13f9 0x126c22c890108aa 0xe5e1cb87aa998f) (w 0x12342fc84411221 0x146454f87e29993 0x141c203882c9997 0x126c54f8459110e))) (q (q (w 0x1b2c34d82030fc6 0x2dc43278657051e 0x1fa46658793032a 0x2a2c15a83350666) (w 0x3bc26f85d31662 0x22fa416c2750f8e 0x2a2c3f64ccb81de 0x3bc06780c7105a)) (q (w 0x333628b86c4905b 0x6fc41687ad065e 0xf4080482d872e 0x6d4668cb0b199f) (w 0x9d407782b50f8e 0x56a669cb31066a 0x1df43b5816902c6 0x1f1c16c8317051e))))) (q (q (q (q (w 0x96c5e8415b84ea 0x145c54f416386d2 0xccc0ad836d1746 0xaf45988327066a) (w 0xe5c26f85d319a6 0x6fc06380cf019a 0x30ca0adc82d0c8e 0x16cc30f85b90bf2)) (q (w 0x1e0418b848d091e 0x334323815b0bba 0x27220adc82d037e 0x123e0778aa1190e) (w 0x272628c8a9f0f69 0x55418b848d02c5 0x1db40658ac082c7 0x1cbc193843d02c6))) (q (q (w 0x1d2c4808ab908aa 0x1ed41a680ef0186 0x56c4e482bd0f1e 0x6fc26f8397105a) (w 0xe5e12f859482b7 0xd543a5c32b0e69 0x309c552482d86b2 0x2ee458f49c98bee)) (q (w 0x2f462988b0a9747 0x115422b8499196d 0x2e841148b0a984f 0x30ce1c5844c9743) (w 0x402643c3ff1439 0x33560778cb78a62 0x1d1c0b18ba30fe1 0x2c2c0da8901057a)))) (q (q (q (w 0xc9c1148cd50cae 0x3bc13a8b31056a 0x137c42987850fb6 0x33c066815b0186) (w 0x58e3e381bf018e 0xc9c59889c90edd 0x3340b1864102ba 0x12243944163837e)) (q (w 0x265c10e84a70952 0x17dc320815d14c6 0x1f0c2ee81bf8bce 0x11520b1c16302b6) (w 0x2e8e24f89978876 0x34a66ac1630eb5 0x335e3aa864b0ce2 0x322e0b081691915))) (q (q (w 0x2f3259bc43d166d 0x5842ca84ff0762 0x25e4147802b0aca 0x154416c8315060a) (w 0x145c3b285d304d6 0x84c259402b8c8e 0xa3c16c836b04ba 0xac3a682bd1916)) (q (w 0xc9c19787530c8e 0x1d4413a8517134a 0x1da42ee8cd50936 0x58c3a787650ba6) (w 0x3d421e84548057 0x64447340f599ae 0x190c6294213866a 0x19a21d8c5e70bba)))))) (q (q (q (q (q (w 0x1d4c320815d118e 0x17dc0b1874f0762 0x3cc4e143b18056 0x231e16c87968aa3) (w 0x5a44a1c94312ad 0x288c30d88270a6e 0x1e5c06188a48c37 0x209a4e1c5dd116e)) (q (w 0x314e29b85431872 0x2fa2328c69d0ca1 0x187c31085fb0a96 0x176e2ed8a4a8bf7) (w 0x255a525c27512ad 0x3445744be985d2 0xa3413c8a069917 0x278416c828f19ab))) (q (q (w 0x282c0cc853707d6 0x33662e983f502d2 0x279266dc0cd17e1 0x23c43d49e59466) (w 0x28ce13a8aec90f7 0x129c43c889b0c75 0x264c2ee87051952 0x27da44dc34514de)) (q (w 0x177443c8965090a 0xc82576c9930bee 0x11c43fa861f0226 0x18e44df85bd090a) (w 0x2ebc55285dd14de 0xc862fb899317aa 0x2eba66ec1691415 0x85266fc9791862)))) (q (q (q (w 0x17ea10ac5430a22 0x17ee2ee848d02a6 0x33863c28cdb0fb5 0x17ec6704ce3862e) (w 0x85a670c76919c6 0x33407e80cd01da 0x9143a342178ba6 0x33466d8ac71342)) (q (w 0x338e66d8ab49343 0x337c5d784a717ae 0x2f5e1a28a6f12f2 0x121465e8ce31731) (w 0x29342ee8bd710f2 0x2f5e1a28a6f1326 0x337e2af8b8f0e35 0x85a671c0ef1465))) (q (q (w 0xc5c4bc87850442 0x3396409885305b2 0x339e21c85a70695 0x32d40a2846f0299) (w 0xed42ca446f811e 0xdaa65ac523089a 0x1632674c26b0572 0x129c5d74ceb8a3a)) (q (w 0xc54182872903fa 0x33b61a28a6f0622 0x18ec50984930961 0x140c5c785550d92) (w 0x282c0b584c704e2 0x14242e887c7032e 0x2eb444d87210976 0x2e7c3948015001e))))) (q (q (q (q (w 0x11cc24285370026 0x33b443c89e115da 0x17744c989e514de 0x3bc480416b868a) (w 0x1ea43a387690963 0x1f0c1888ce9048a 0xae40bb82a090f3 0x180c5a283f693c3)) (q (w 0x1ea40cb89730956 0xd0433685c513c2 0x21e41938875067a 0xcf63e183110bba) (w 0x31421a0c44b09b5 0xcf63e18311067a 0x187443a85c513c1 0xc4413582b919d2))) (q (q (w 0x3bc480825487ef 0xcf442487a90ed2 0x17740b587c307ee 0xcf61a38a6e84ab) (w 0x1c821a3c66d137e 0xd2410e444b9662 0x14dc504421d8bee 0x17742468a6a8957)) (q (w 0x2f942fc83948c3b 0x121455a48799446 0x209c66e882893c3 0x29ae3da882f0f36) (w 0x17744e185c30c35 0x11341c387728c37 0x187c31085c30a6e 0x30c30d82d90ee7)))) (q (q (q (w 0x1d6a30dc5dd116e 0x1d6a4e1c28d019a 0x41c325801f15ea 0xfac4f7870708d2) (w 0x29ac1fa85410332 0x270c17987f71052 0x20bc3cd882702d2 0x10ac2c941078f6a)) (q (w 0x147463049ef8ad6 0x2c6a535c3150a86 0x29ac242848913de 0x1774182897911a6) (w 0xc162608c4f0a86 0x177422680c3122d 0x136c5a6844c922f 0x124c5a2875a93df))) (q (q (w 0x2c6c3e685670c76 0xf0c4f284851052 0x264c3cd85dd1106 0xedc1cb873a8787) (w 0x113408083b500ce 0x1d6c07780fd0186 0xe5e2b487cd0bba 0x23741cb85bd14ed)) (q (w 0x164c11b8a6e872f 0x121430c8b1b0856 0x264c46e8569072e 0xc9c2498ab8872f) (w 0x1bf449088d7076b 0x159c3e6875b057e 0xe5c1f384851636 0xe5e3cd89930786)))))))))) (q (q (q (q (w 0xf0e2608311189d 0x1cea30cc4a9175d 0x9041278593085e 0x17744528a208dfb) (w 0x229645085c30622 0x2052490c97918ad 0xee41db823b0722 0x8ee0f9844d196a)) (q (w 0x33445482750f99 0x187430f877705b2 0x2484135823b0b86 0x20bc3ad87b50bba) (w 0xee65f887cc876f 0xee22fdc3170bf5 0x1d6c1db861d8186 0x29ba1dbc5dd07ee))) (q (q (w 0x16f411d4815868a 0x1ddc638825914ee 0x1d6c45480c3019a 0x17dc30f82d9105e) (w 0x1f343da82750bba 0x10e456188648477 0x3bc07e80c3196a 0x177c12c85690f9a)) (q (w 0x1d6c2ee87f50476 0x1ed406683b88477 0x20a42098a628773 0x7540e88a0b0b2a) (w 0xa0429b82a702c2 0x237463f866d111a 0x17dc07e80c30c32 0x7562b387cd01de)))) (q (q (q (w 0x219624284891635 0x2a5c4bc48a990f2 0x14c432b497984d6 0xca434d80c7019e) (w 0x2f6407e8101065a 0x279613a80ef1662 0x1412510c19707a1 0xea62b881ad0752)) (q (w 0x16f421c8ac31309 0x1fe419380c3089a 0x141607785dd1662 0x7ec4a383271789) (w 0xc6c2ef457181de 0x15c42498458930b 0x65c402457181de 0xe8c04b8420900b))) (q (q (w 0xccc34d409798f6 0xb6466a895694d7 0xe5e1cb87b494ef 0x2a5e537861918b1) (w 0x2232561c3271599 0x282c1f5853714ee 0x29de0b4819907ea 0x12a4576c4a713ed)) (q (w 0x187c246877a971f 0x1e7c4ab82d905d2 0x2fa43824bc58bba 0x12a4253821d197a) (w 0x2f14531815d1392 0x2f164c985f70bba 0x2f1441a8b8f14c5 0x2e3e4c985f704ea))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,8412530502476195242009),(4,563013731270271021),(5,38085074311363111413989420),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(20,515044718053547161499015979150),(21,1144053409076641879),(23,9408947493957323702462),(24,98967322140813),(26,140754468380829),(32,572008834085085206),(33,69826370871355),(40,262473513614020486333089488900),(61,1148553159809441964),(62,69827176439887),(68,126458804101254),(73,140203236270257),(75,77380034145968926601371816),(77,15089936610131060293671),(81,35062686146509020650971141),(93,522476387627212868),(95,999887088206897294),(106,522476387627212836),(122,232759023514602583811332030468),(123,7674714817361918148744),(124,10134634633),(131,313097664216392971387152959112219948859421),(138,4280113054993776877613),(146,62870636581021727692275848),(155,8228238752157111845004),(167,122406174390860263559675910),(172,119860593524822),(173,9335092931775525740569),(174,140204712976574),(175,1819515279198765102),(177,1139537711398051865),(179,4279883343371408932869),(181,633902378470036895910318497844),(184,10773132750418941878276),(185,10773348923201055662084),(186,722988418703555085364703068164),(204,4464575992130506661895),(208,10846928735012546469894),(209,10847144907794660253702),(210,10847144912193109417993),(223,9408979022453518270516),(231,121504558489687),(234,2854842515467963906552446462194395865934389273),(235,38387232159450402621153321),(248,1806001728584532012),(250,572008833883758630),(252,17613609726801645310645872814238875652),(253,391851654649405465),(254,12483674284),(265,571987392802971689),(266,76473561142190686250369192),(267,20106723587086355980262834326122766361),(270,9445881522748867182783),(273,727940178934492589958258294790),(275,1648378493358686257),(277,30239925592079),(279,522447796901806100),(285,633902378470194576327933952087),(290,1153027620231151761),(298,5192923314530025951850914837356596),(308,1148517422661345425),(312,468430991934283783),(319,163425616602537183589726994436),(326,32988905898004),(330,1153060608197492924),(335,846777897163456660),(340,69827377741886),(356,262462330902642123870004674578),(381,463926292258414633),(383,69826370846779),(384,1031430430090764457),(386,77380587539267993835208800),(388,77078356043825342087135260),(389,139100905914525),(390,106115557138606),(396,103915996954781),(397,1153060607593193645),(400,77380661434330130645680192),(402,1135011022027219100),(413,14647106653327127003140),(414,140754602811579),(415,140200686117036),(416,4949492320208892379590602559733924),(419,42540468506039464894707521927037435968),(421,4949452700382359439252672786219044),(429,463904850170945558),(431,140203236565158),(434,563013732344258651),(435,3210048751038498021398),(441,4095636590559383044100),(442,80273342496835),(447,108311694327940),(448,109411205955716),(449,116008275722372),(450,124804368744580),(452,178125984538628),(457,1044961022799421573),(458,125908712800453),(459,633902378470194547735732609076),(463,1468220762757849094),(464,1468229558850871302),(468,9076838540037728886919),(469,574473699137772625688639185032),(470,990907380098572422),(472,139103724535895),(474,1004407726102994969),(475,633901773084911521687443079255),(476,810700715323531289),(477,15089828501747556081668),(481,9445872502352050036832),(482,184724061036560),(483,1148557009576755388),(485,15053020595190753755202),(487,112709740839044),(488,391851654179504153),(489,113809252466820),(491,12684107824),(492,120406322233476),(493,1652879341253935148),(494,216060880781411),(497,6510329933),(499,1148557007965880501),(503,563013732343963701),(505,1153052362061488304),(506,4464575992129231691817),(507,9445872510598387245225),(518,38387453479846891496267846),(519,7121298999747664085137),(524,122601385640006),(526,4612235521360380043309),(534,1071978770998018193),(538,7563957791726800871560),(543,1751949738842415122),(549,44130736737868702766506009),(561,1801492083522560018),(562,15053110685878018891834),(563,140203236368577),(564,572007736318550042),(567,628930970427447006386103394440),(583,314467601055266492132563820548),(593,15952663001182005286527008519512702980),(594,1148553159809441949),(597,8744279165126729605156),(600,391843406902665233),(606,119990389124779569299734578),(609,37782953708079925550268453),(616,139100570427549),(618,1153060608197271740),(619,1062977070777794724),(622,1416241616446957777358985134688689933623803908),(632,269902968788186869195566759980),(634,4058752127206894788649),(635,14631444600),(636,42540468429248190358116312044968271913),(639,1071984270166769830),(640,9076843046385531379878),(641,495452590638030889),(642,348491518001401013362932256468611168116761),(658,88514981232656),(663,2150158270771006118243477641109550),(664,391843405828792327),(665,262474118076930293647676858374),(666,572025879938302012),(671,1639370194458083372),(672,110016824841387825380556841),(679,1157564203729944616),(680,391843407506776071),(681,1135037413527748780),(686,1648378493358686254),(687,1648386740299874350),(689,135255434215631),(696,633902372972501819284898897945),(698,1144045712428351662),(727,1112516666678870180),(729,1153060608063275196),(730,70126147096801536703266948),(731,9224475523229704216733),(749,1139540463600836772),(751,9445872497403442348204),(762,14905536733288342437946),(765,140754468479133),(770,19949194611138482535448580),(771,1148555359436914878),(779,1153060608197230779),(780,140754602811567),(781,5192923322689906222809193537511465),(782,81920059432985),(784,1153060608667254972),(786,3837386676579804168214),(797,1153061708313116862),(798,125355601207437),(805,1751936540138848260),(806,140204578291884),(807,1769950938648330244),(808,33551602663459632861003820),(809,69825297104947),(810,1751958533056086060),(811,1823994134176776196),(812,1842008532686258180),(813,3837377660034230853670),(814,19948751844240868136501252),(816,3252489),(817,3285257),(818,3318025),(819,3350793),(820,12818325564),(821,69827377504315),(822,9445872513896452366510),(823,3350799),(825,869294245227503764),(826,1112492474403037332),(827,1026913082138239072),(828,4612235521360111607837),(830,140204712566957),(832,3219749),(833,3252517),(835,3186983),(837,3252519),(838,3285287),(840,3350823),(841,1769972931565568044),(842,14646976032994075500562),(843,1783483730447679532),(844,14352044320389790793794),(845,1819512527466643500),(846,1842030525603495980),(849,563007134804353069),(851,563013731270271035),(852,14499618272979467206722),(853,14794766178158820032578),(855,140200686092433),(856,307041168638452088749129244700),(857,119688342092277903713206338),(862,3350847),(863,14905541226988472623148),(865,1144034165945630846),(866,70126220505415531538866201),(867,3318085),(870,3252551),(871,3318087),(873,14942340130748496445506),(874,1824007332880343058),(875,14610298737421724516418),(876,1787978535861379090),(877,1148531716178313370),(878,1837518131762454546),(880,17614096561584327188230061121174118446),(882,3285329),(883,3318097),(884,4279914870218672185389),(885,9408978994412616229012),(886,14757962780698666025018),(887,15053110685878018850874),(888,14499708363666732302394),(889,19275834343267866352692091558798966790),(891,12876304794493026664514),(892,3318109),(894,633897239908177271878941286441),(895,274854124593148583168899940393),(896,80273342496875),(897,563007134804615245),(898,981897982156013608),(900,1026900988382969956),(902,2990417),(904,864771401797632064),(907,1134987379439861884),(910,1143994578694602878),(911,80273342496854),(912,80273342496822),(913,1035908187637710950),(914,80273342496792),(915,80273342496864),(916,981897982156111924),(922,14905446628855839596585),(923,657604719426961424),(928,17614238573116594006839822205619388460),(933,122106193731489567728869417),(939,3984965149811403989012),(945,68725986926609),(953,42540427918928268833525824979953164329),(959,1153061708312076351),(963,125908847050900),(964,14831853662),(965,1153061707910340784),(966,14647012062339038109700),(971,3837377668281373466665),(977,1010191112170186332089059213378),(984,19275956037725488262696618093675855876),(990,119989097627488584571437060),(995,67),(996,19275956037725488262696618095085256710),(1002,468430992672546863),(1006,69823350833199),(1007,119860593524856),(1013,287221736446443472858439368745),(1018,1153061709319733421),(1020,544968543952085012),(1022,35737685065757),(1024,157908300264026684373581145366796356141092),(1026,287234129485814705071961055273),(1027,828761849185247365),(1028,810733703222796349),(1030,80273342496888),(1032,138553766912117),(1034,140754602811585),(1039,391835709247488007),(1046,14905541226988472598569),(1052,122106193731489567728967709),(1057,123615875086332472095555588),(1062,1012666085185398941849200246788),(1064,906210194384828244073138995238),(1066,4280086028997496553522),(1070,463924093772251215),(1071,69825297276990),(1072,68725987065933),(1073,9408965512754617868478),(1074,139103053660256),(1075,572017629976780822),(1076,51682885394454),(1077,34088551882774),(1078,1153061709319864540),(1079,572025879938170940),(1080,4279914870218672021529),(1081,1067452076055625780),(1082,12953575596),(1083,495453140528439366),(1084,9445872502353862181033),(1085,9408695258289840373905),(1086,8117432152838212714560),(1087,68725987065885),(1088,122105418783588687511167017),(1089,1148557007965921461),(1090,16980435173),(1091,572017632124526614),(1092,9445602264933595545769),(1093,833265441161150488),(1094,9445881522748867313852),(1095,4685968444013389815863),(1096,4686035998007800373303),(1097,1153060608666992819),(1098,262470492037476332793191841836),(1099,1148557008570138820),(1100,9408839381174900383916),(1101,9445881522745444204584),(1102,1098981675520925843),(1103,77077581316609641717039261),(1104,9445872513898734166197),(1105,10773132750418941878293),(1106,5192923322692747368199555981836389),(1107,3837386693622905684015),(1108,9445872502352922353760),(1109,572025878461669447),(1110,544965795038658580),(1111,69825498636368),(1112,73752592446693705065463956),(1113,8449599681043237249172),(1114,1031430429688012936),(1115,633901772789241148365995319316),(1116,69825498669118),(1117,1040432680804884615),(1118,522450546083667988),(1119,4685909891719199383574),(1120,8560158546095726968968),(1121,869295894495019144),(1122,572025878662783005),(1123,6973337689753358082089),(1124,9371842310234642235534),(1125,127558718603428),(1126,13540387581146570522690),(1127,274854729019115366590001463342),(1128,9334917291942566199453),(1129,12953534641),(1130,21104030009139818081447655068085469228),(1131,9445881522749001547998),(1132,30239321432071),(1133,572025877991931983),(1134,139100905971886),(1135,522450545815232548),(1136,99515802632220),(1137,4538421519069932724260),(1138,572010484829143110),(1139,34088551882790),(1140,9445602264932790042685),(1141,69821701654246734462115865),(1142,40546078726349731936860903593536077972),(1143,68723839320117),(1144,1148553160883396798),(1145,68723839246384),(1146,4685909891719534927897),(1147,11878801468),(1148,1153027619828400285),(1149,14026547292),(1150,1787965337157812228),(1151,77380550686333686760472748),(1152,22541666271249),(1153,38387896237738956042018860),(1154,4612235521359776161861),(1155,4280086022948169146423),(1156,468430989786751023),(1157,9408965512754617892927),(1158,109413554888838),(1159,68723839205405),(1160,9224371956933029675165),(1161,1148538865957093533),(1162,9002839869819446468756),(1163,77380587539282839255679029),(1164,14966071388),(1165,648565628093014025),(1166,468396903785209861),(1167,9999425558),(1168,9445872510600199282862),(1169,30240126844950),(1170,391851654179504150),(1171,1044962122512277637),(1172,47833453846550),(1173,69825498677335),(1174,29138735923205),(1175,990895282853224595),(1176,563013731270230067),(1177,4612208486565724725268),(1178,1144006670839177256),(1179,1148553160883421371),(1180,8117553784115428565140),(1181,1824002384541089808),(1182,572010485164728400),(1183,35738154770449),(1184,67626274054214),(1185,287234733948715482647170981924),(1186,4624934141285242556498746354671764),(1187,4058752127208035762198),(1188,69826371084375),(1189,7674638264415596716168),(1190,77077544414117043620905126),(1191,869298644079460476),(1192,106115557081245),(1193,19949194611137382822494212),(1194,314470321470415540720478142508),(1195,454896551270432809),(1196,1153027620096901280),(1197,572025880273715260),(1198,9224227824150620029085),(1199,32947139744644019507281964),(1200,9076843046387409870919),(1201,8117414171977224265876),(1202,1153060609606852796),(1203,1022418282630906004),(1204,1067447680156934276),(1205,936845490254913671),(1206,8449437547608159715461),(1207,495453140528439334),(1208,9482184953573193474112),(1209,544992186539229222),(1210,64325591425046),(1211,69823350890544),(1212,633901773380113477760517120169),(1213,69827377872958),(1214,3837314625581896466439),(1215,77380587570812985120686244),(1216,9445881521099733975212),(1217,4612172464368527310884),(1218,1153060607593193646),(1219,106115355779217),(1220,69827377872990),(1221,15944596389893),(1222,1035953269896061033),(1223,1148517422460141725),(1224,66498484090639526938181777),(1225,140754603188429),(1226,138546250604604),(1227,51683154124822),(1228,828761849185288349),(1229,47832917008403),(1230,34088551653395),(1231,69825498677339),(1232,42540448075058314783859531095268892697),(1233,3837138962656105013265),(1234,70126220505421030774784055),(1235,307041168527758110209454997532),(1236,1148524020469465245),(1237,69825498669085),(1238,144296838723706290810587421937615168020501),(1239,468430992672825423),(1240,1468220762757849127),(1241,9408839382824771821737),(1242,463906499438460975),(1243,463901001544548359),(1244,3837386691973973729321),(1245,3837386693623241170985),(1246,14942159953224739758086),(1247,981897982156210240),(1248,69822679752751),(1249,432378553133465629),(1250,144296838723706290810476723457673614475268),(1251,7674638256169058181253),(1252,1153061709319823517),(1253,1148524020469465248),(1254,262462633392378466706752110620),(1255,38085074315869460290191404),(1256,68727262240860),(1257,468430992672694351),(1258,468430992672219143),(1259,53836086856229600729910086411296735257),(1260,563013731270230075),(1261,9408902454662783434928),(1262,69827176046639),(1263,69825296998447),(1264,1139532215585701912),(1265,9408902454111483855017),(1266,262473816915476629803963424793),(1267,35738154803217),(1268,7084396500551491420308),(1269,3837377657284981891077),(1270,9445881489759759892637),(1271,40546241087151246336811815460194844840),(1272,141304223498304),(1273,633902074024950215651345022992),(1274,37480722203628425615786033),(1275,1026940575633997924),(1276,247725470584791078),(1277,35062833733974056664997893),(1278,32039854998555396720312336),(1279,30239858483222),(1280,468430992873758767),(1281,1148553160413692102),(1282,4575283464424686755886),(1283,342311506240749574),(1284,4280131070491999150116),(1285,544994935452770340),(1286,563017030878896181),(1287,869298644079050780),(1288,14462814842529937571886),(1289,178126320082948),(1290,9445881511203122577584),(1291,4280131071041889673284),(1292,299612320325443395514253123604),(1293,4280113054993441464356),(1294,168797668150216573936684183442075429158916),(1295,141295566217280),(1296,3800421130838347161625),(1297,1153060609606852828),(1298,1044961020786016365),(1299,8523702366),(1300,9445777926760882086064),(1301,69825297129531),(1302,141295700901952),(1303,1153061707843354814),(1304,468430992873545735),(1305,463901001746030614),(1306,1044943978355630216),(1307,75324599894032),(1308,9297974246605583335548),(1309,31434395847454166983286789),(1310,8449491592453157101716),(1311,572024229395554366),(1312,1144020420103487504),(1313,604183654732200676539210301572),(1314,62870636653085369849487496),(1315,1098999270055903380),(1316,9003056068993060610221),(1317,454896551404675113),(1318,140204712665245),(1319,68725987041367),(1320,391858252256043033),(1321,5839020087),(1322,75566940623003906559590578),(1323,29139004497942),(1324,1153061707239112879),(1325,1130537661654139028),(1326,574473998380395573308752715798),(1327,1148545463832297679),(1328,544991084745760809),(1329,1153061709118496990),(1330,69825498636355),(1331,140204712960220),(1332,1153060608667033757),(1333,122106193731488467680346156),(1334,1148540514352070680),(1335,140754602811582),(1336,1139548160517439645),(1337,1044925280349356118),(1338,129757943210148),(1339,42540468506037647926854836087169654825),(1340,8707908164912011411631),(1341,35738288988177),(1342,563013732344012859),(1343,562982942461566996),(1344,4501528025423478710325),(1345,549505679489425461),(1346,9445795942808658911401),(1347,571992890830938160),(1348,1153061706366836926),(1349,571992890495377430),(1350,4612208471721847963684),(1351,9445795942808726134960),(1352,4464382312055480492057),(1353,1099008067021627621),(1354,14966071376),(1355,140754602811564),(1356,77380661366800326631866544),(1357,1648386740299874343),(1358,8523538499),(1359,70126220505421030774726681),(1360,423386197419933718),(1361,144296838723723621971026709771024144056324),(1362,1153060609606402205),(1363,1040432680737775752),(1364,9371981942711529709673),(1365,15053034108739421585474),(1366,1148545463832068262),(1367,2576128490155799620174094440783916),(1368,604186074354943536044875022504),(1369,727940178971584252433408524294),(1370,119860593524760),(1371,423386197889835030),(1372,423386197889835033),(1373,1153051262548844593),(1374,563000534513369133),(1375,391858251249369095),(1376,2576118587844743040491321496322052),(1377,1153061699789250623),(1378,1472738107891236910),(1379,22541666254865),(1380,262470492332655769768214151186),(1381,36876517606787136805552167),(1382,1153061705090981983),(1383,572025879535558743),(1384,901258132033147823810859728940),(1385,96218610139281),(1386,12839492372788973019164),(1387,572010484829134927),(1388,617050326306177060),(1389,544996034964398118),(1390,544992186538844167),(1391,657600871001948200),(1392,4464566959640202780692),(1393,463926291520200745),(1394,178128199131145),(1395,32039854985043497856811012),(1396,454892702778163205),(1397,3837386660635610390535),(1398,9408866420916284391524),(1399,47833453633555),(1400,33539064520742),(1401,391843405828882440),(1402,342311506509103110),(1403,423386199231766547),(1404,9371972902526926135401),(1405,47832447107091),(1406,423386197419933721),(1407,9297861653862831333392),(1408,7010555477762455486575),(1409,110016824845891427021455428),(1410,3763487110841554223108),(1411,2576128491667288936085707345477676),(1412,124809335308436),(1413,252559716987521837668862312452),(1414,1035953266741813302),(1415,2515281262251981717995589676318748),(1416,262463237744553761983627837444),(1417,1652857348336697348),(1418,1319590975911280644),(1419,19275834343267866352692088810019897350),(1420,262460819745340580137078677510),(1421,119860593524832),(1422,262474421489161483201370275844),(1423,14905446628855973863465),(1424,4058752127205888016406),(1425,572013781216305199),(1426,454892702778335252),(1427,262472305979671133941301526556),(1428,119687567288493311217205314),(1429,990907379897245829),(1430,1022421581635739802),(1431,391847256133091353),(1432,391847256133115929),(1433,4501528025423814213651),(1434,572025878663061566),(1435,51682885427219),(1436,32040297760945562395926534),(1437,860244157368016937),(1438,4095641094161963606038),(1439,4464575966839121977352),(1440,2150098843603716468584700197396484),(1441,1153061709118496958),(1442,3800452665381587591193),(1443,2804215876716876439558),(1444,4685864843627626668057),(1445,4685972946511357853718),(1446,810742502202318997),(1447,4685936904520669257750),(1448,572025880273846364),(1449,35737685041172),(1450,3837377666631099293704),(1451,27204004155144888637243396),(1452,5922750837791199965689772211765252),(1453,17614096554156082120614521895129235460),(1454,563013729055580196),(1455,572024229798355023),(1456,1153051262348558512),(1457,29139809804293),(1458,68725987065947),(1459,138546250604636),(1460,468400752277233669),(1461,63778855731250),(1462,140203236311206),(1463,123315119627687931564097602),(1464,21103644531929143198848045331077283846),(1465,7305658333200229924999),(1466,69825297096763),(1467,140203236565190),(1468,572010485298946127),(1469,139103590449316),(1470,76473007717346079250292900),(1471,563013732344234035),(1472,8117378109642684268596),(1473,9408974493560760926310),(1474,122105418783584289330438185),(1475,1643850149081956356),(1476,626471413061307075291919188156),(1477,9113790580479540109508),(1478,1099008066954502340),(1479,5192928284427833735054418592063541),(1480,6641575533349660557364),(1481,98530332310453589293457414),(1482,9334935305786890158132),(1483,14905446628856175190060),(1484,119860593524790),(1485,1135026966690889852),(1486,1148557007965823133),(1487,1035947774888738918),(1488,138849662721518068680408353185193921757188),(1489,69825095983126),(1490,1148549309572448413),(1491,1148539963723554973),(1492,125907236135081),(1493,9076843046387410395302),(1494,1148557006153883817),(1495,140754602934447),(1496,1148557008100360373),(1497,17114325164),(1498,563009333223759925),(1499,554006529867948068),(1500,14905446628856040955950),(1501,6198808639032118452264),(1502,4612208486565724725284),(1503,1139536612960837796),(1504,4280113056093489889316),(1505,633902377916684146285315596408),(1507,68723839320123),(1508,13745371881479),(1509,12483698857),(1510,837762450564874376),(1511,4239536171769933726358021428453518),(1512,138849662396972275202629149292962311643140),(1513,567521727064997912),(1514,1148540514217754688),(1515,9445881522745443541045),(1516,454899300049502253),(1517,10847144917140509089798),(1518,10847144930335655264275),(1519,869295894495019143),(1520,4280135550448905371693),(1521,572024227247915055),(1522,9445872502353862099113),(1523,77379369905527143403388952),(1525,269902967459890680502558244892),(1526,2251617368972795316747496375877660),(1527,8560118008751278063751),(1528,47832447000596),(1529,633901772826603069157905178793),(1530,140202699489400),(1531,1153061708313092286),(1532,1139536614974202025),(1533,2150175607069896720337864199553028),(1534,73751411801025943365296276),(1535,463922444504784918),(1536,172884213794315999365151217887529065201710),(1537,572024227046481959),(1538,1148549311250399352),(1539,1148555360443424943),(1540,15369609380),(1541,9445881511202518589609),(1542,77380661434362016550002862),(1543,53332622827537),(1544,2150158273491163044391430960373764),(1545,3837386691973973352455),(1546,38085074315869460290175015),(1547,2555846072693576652372803670343702),(1548,171519926963825246001728762837231802195990),(1549,1153051262549860528),(1550,1044949475913162761),(1551,89162190343223924555874370),(1552,17614360195764928077432756408097587204),(1553,7674777876553801015432),(1554,571979379951634296806367043639),(1555,252569087675446006927650267140),(1556,123615875086315979421130761),(1557,29138735996933),(1558,270245116042616837),(1559,307041168638461097597651427356),(1560,140202699489334),(1561,1098999269451997332),(1562,797194311400980488),(1563,5192923322692562553955805833895977),(1564,35062833733974060490465321),(1565,9445881522749001294014),(1566,103907405889556),(1567,15503843494),(1568,1153061709319823553),(1569,1153049063459512496),(1570,77077581330138582339649705),(1571,8412526037911579992116),(1572,77380587552778793253634072),(1573,139104126533686),(1574,64325121523734),(1577,626469293013327639221933350953),(1578,1076487319165960318),(1581,936844940499099784),(1582,2150098845719558045365482201071620),(1583,9408843893572164190248),(1585,47831507476487),(1586,122406949266701350246334468),(1587,9408875428115539132518),(1588,7084410015749225414812),(1589,4279914870218672152617),(1590,418872699906048006),(1591,563017031751532604),(1593,1153049061848645807),(1594,8560226112736332939399),(1595,77380661434358720095813789),(1596,140204712976565),(1598,8560226107788529704982),(1599,9334881263145949929620),(1600,1035920281392980064),(1601,1035920281392979992),(1602,9371981909726180876393),(1603,1382790497486574181116957251121854086912196612),(1604,69823350825001),(1605,454892702778236933),(1606,8486529193585601749044),(1607,1035953266741813272),(1608,124809201172684),(1609,19275834343269377731341050078419894278),(1610,33551602663466231138934790),(1611,648584319790686217),(1612,522446696249196563),(1613,423386197420032007),(1614,47830433693715),(1615,47830433693703),(1616,2150185501824687082370019671310342),(1617,551275048751903001356574278560723528859654),(1618,423386199231766535),(1619,551275048751903001356574278560723528859673),(1620,1139532215585407016),(1621,116004785676310),(1622,141304223744096),(1623,3763563672035219521540),(1624,8191286718314249896081),(1625,15504023716),(1627,391843405828898823),(1628,139103053660280),(1629,105015844151468),(1630,1139532215585308700),(1631,1144053408404791324),(1632,7674777876554405118097),(1633,122406949266710146742165525),(1634,14905446628856040898589),(1635,21103644608690191306068116804829650966),(1636,139103120875677),(1637,4685909891719199383577),(1638,8522967767039405907993),(1639,21442154643463),(1640,2068969201561778894187169428160516),(1641,3428041690617929169605897503260676),(1642,22972136493605244360753158),(1643,1033125766064871882756),(1644,42374274419446991628064080839970299945),(1645,391843407708004377),(1647,1405098050160070862573454566704537912681480198),(1648,77380624540842528686661685),(1649,3800421122591875735577),(1650,42208120793702784395571200120074870809),(1651,604181235552103099311567036452),(1653,1153052362330120400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2725868,get4 s2725868 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2725868 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cd45e2c97d0cad 0x16ac13b8279004a 0x3544ab8797051a 0x2fa62e9850f02d2) (w 0x313e31d8baf1819 0x2e7a628c4a918cd 0x2ebc242866d067a 0x17dc3dc8c511762)) (q (w 0x129c5d8433d9326 0x17dc6188c4e8cdb 0x5a406a8804973f 0x1e1467289a0989f) (w 0x26863f88a690ed2 0x1dca534c02b1091 0xb641748785091a 0x2be457089570186))) (q (q (w 0x1dce13a85dd0f52 0x2fa61748be90ff9 0x31463f882550fb5 0x12da58fccc5163d) (w 0x90c1ab4c5788f6 0xd6262ccb1f065a 0x1cd441cc3571072 0xeea630c9ab0da6)) (q (w 0x2b5c6304c678196 0x33141ac4c71896a 0x1e4c44d87a898f7 0x27f403186589137) (w 0x327464f8cb58796 0xf8c4d580cd0206 0x1daa64fc49b096a 0x12ec4d78c9f0bf6)))) (q (q (q (w 0xac3a6898d0f3e 0x1e3c31387a10f2a 0x2c2a4c6c7931136 0x12419a80cb09d6) (w 0x2ae407e8aa1110e 0x2cdc3a680ef11ea 0x263401a87910ed6 0x32e3ca889b0936)) (q (w 0x12cc5038473186d 0x143c59b898d87c6 0x1f9a61bc2d915c2 0x29a42fb8a6317ae) (w 0x255c2a88c370926 0x5a406a8275100a 0x250a61bc5d10a1e 0x187c43682d90a6e))) (q (q (w 0x250e2fb81690bba 0x2dc4c68a07118d 0x30c673845512fa 0xf8c2598473116e) (w 0x5a42e8850f0bba 0x29dc53187d0918f 0x12ac4d0498d8bee 0x231c249898d14d2)) (q (w 0x17442ee8169186e 0x31440b587ac8957 0x12ae06584ab131b 0x264c4418bd51761) (w 0x2f545d783469107 0x264c2fb8883090a 0x31441a3c28702d6 0x12ae2558883850e))))) (q (q (q (q (w 0x331a534c49b118d 0x30de24d8a2701de 0xea40b28a090ebd 0x18c43928ab5155e) (w 0x26ac29b854900fa 0x17a42fc80db01c6 0x1d2431085b30b72 0xc6c45088a50bbe)) (q (w 0x30dc3a780350622 0xf8c25a84b308e6 0x143c24d8a2714ca 0x30dc3a9431b8ba2) (w 0x126c53283e3096a 0xc6e0658a690636 0xf2c1d4cc67158d 0x12ec4d589af13fa))) (q (q (w 0x17ec66387b90eda 0x2994313874f0056 0x126c25a83e3144e 0x26ac4fe45b38a1e) (w 0x1d443b7807d158e 0x228445285e90186 0x12cc23985b3006a 0x289c53283e3096a)) (q (w 0x29a424d85d10a1e 0x1f12065c31b0196 0x32e25580cb0636 0x20fc0b5cbd702d5) (w 0x30dc3ae431b8fca 0x126c25a83e30ff6 0x32c18d879d0f9e 0xe5c66c88288197)))) (q (q (q (w 0x209c3cd85dd1882 0x1ddc1fe81068637 0xec4239848d10ca 0x1e6c30182870c36) (w 0x20cc41385d10cee 0x41e06587e30636 0x9bc21b81551845 0x19c452873b10ca)) (q (w 0x3f408080c300ba 0x1ed43ad87cd01de 0x174433b879b020e 0x32e06587e3104e) (w 0x1dac53782e90cd1 0x1412083c48d1952 0xb64263874d070e 0x41c436861f0a6e))) (q (q (w 0x2e3c28484bb189e 0x17442ee87730bee 0x28241f586d6820f 0x21244be88fd07ea) (w 0xac67380cf018e 0x250c45b80c30ed2 0x126424a876f091a 0x35453082870bba)) (q (w 0x231c28785d102d2 0x41c3c88a6117d2 0x186460640d58196 0x19b2083c5f714de) (w 0x264c08387051952 0x2fda18dc7a90f1e 0x29bc28187290aaa 0x264c0df821d0f72)))))) (q (q (q (q (q (w 0x131a0dfc5dd0f86 0x65c28182fb19be 0x57419e84bb0332 0x17445298327065a) (w 0x14dc16c83550a1e 0xbee0df886d07ce 0x3bc46c89bd01f9 0x26141108b1f0ed2)) (q (w 0xd417d88530f0a 0x6fe18d8a53037e 0x124c53184f90679 0xbee23984b30bee) (w 0xcb421386d3163d 0x114421682b70e8e 0x140c4b985550732 0xff44298a53032e))) (q (q (w 0x25a1f3c4950926 0x124c1f3884918aa 0x1b0c21584b3096e 0x121424482fb0f0a) (w 0xc6c0df8473091a 0x6fe25d89ae812f 0x6dc4b78555173d 0xc9c0ae833d1412)) (q (w 0x143c2e8835506b2 0x1eac16c886d0a6e 0x264c2fb85dd0c3e 0x1eac0838b98836f) (w 0x6de4c981b7090a 0x29ec1ac87d51989 0xbee36989fd049e 0xbec1f083e5098d)))) (q (q (q (w 0xc6e28785d10976 0x25c3c881b70fb5 0xe8204bc0cb01aa 0x13ac1168407158a) (w 0x18cc32982b111ca 0x22fc19780f310be 0xa2450540d58936 0x6de1ac8ca1140a)) (q (w 0x126c46380d50f21 0x225417689e68513 0x8841f3cad713fa 0x12cc1f18473130a) (w 0xd43b589ab096a 0x28ac5138a650f1e 0x1945aa43f58936 0x1eaa13fc2c904fe))) (q (q (w 0x2b5c630876f006a 0x289c53284b507c6 0xa241fa849b1456 0x25e065809701aa) (w 0xd6412182170eb9 0x1e743fd883705d2 0x2a8a144c0cb012e 0x65c2a8850d123a)) (q (w 0x92413a8b8f0ff2 0x187c16c83590f9e 0x17741448779091a 0x25c3ce87fb106e) (w 0x2ec2144c0cb0bee 0x27da1fac10715da 0x10b61fa8485020e 0x25c4c982890f6e))))) (q (q (q (q (w 0x12ae06a87ce8513 0x12d41f189ab07cd 0x20fa1f3c49b1456 0x32c04b82890956) (w 0x29dc5c787cc812f 0x209c3cd85dd072e 0x2c6a144c0cb012e 0x187c62183f30bf2)) (q (w 0xb6412085170aca 0x75c1aa83571052 0x32740a74397865e 0x1cd463d414f937a) (w 0x6640768ac089f3 0x13e40a780050002 0xe5c3e6414f9456 0x177430d87b5130a))) (q (q (w 0x209c2e886770f36 0x25c14488330196 0x90428b8c42872f 0xcbc0eb83571052) (w 0x26f422880fc83af 0x21940eb87cc8a0b 0x32c33b879b072e 0x25e04b82891066)) (q (w 0xc54188838f13dd 0x288c14a85c10b86 0x1e242a185dd0197 0x25c3c9889b0936) (w 0x180c065887c83af 0x32e2a184c10bba 0x111c5eb8bd5112d 0x32c2a189a10912)))) (q (q (q (w 0x245a065c883131a 0xa2651185c3071e 0x12d41cbc42319d5 0x288c2f4862d0aaa) (w 0x16ce065849b0a86 0xa6057821b0051 0x32c24d87890b65 0xc541888ab08197)) (q (w 0x150c51182950b82 0x25c06581d68437 0x108c12085928197 0x11320ebc4b506b2) (w 0xe3c2ee897f053a 0x299c2a187c3062b 0x16ce14a8a230b86 0x150c316855503ad))) (q (q (w 0xa5416c8a230bd2 0x16ce14485b30936 0x12dc120842316c1 0x150c16c85df86b2) (w 0x177a2fcc5b308e6 0x17e4446878505d2 0x11cc24685430bba 0x16cc239892b0b66)) (q (w 0x9041938a988bbf 0x1ca42b3835906aa 0x17e616c85430f86 0x15a41aa877f03ad) (w 0xb642a186c311ba 0x18662b588dc83af 0xd6412088fb0b25 0x150c2fc81d70c32))))))) (q (q (q (q (q (q (w 0xb64244848508e6 0x12da0ebc5b30bbe 0x6040fe856b072e 0x171436187c30682) (w 0x259430b888d0b82 0x11cc2a185dd03ae 0x177c2d98489090a 0x32c2d984731256)) (q (w 0xf0c18240cb812e 0x20a20ebc0cb012e 0x1ed410a8a6f1676 0x223443287cd020e) (w 0x25c2a185dd14ce 0x25a10ac0cb0f36 0xc543da42898512 0x150c51185c30512))) (q (q (w 0x1d6a144c0cb012e 0x20ac3fb8c89042e 0x1e6c3da877705b2 0x1bf41ac42178fc6) (w 0x219410b88dd0ad6 0x150c16c8289091a 0x75c3f1879b012e 0x85e06582151066)) (q (w 0x90437e841516c1 0x1ddc2a182e906b2 0xd5c19787cc8513 0x6040fe856b0dfa) (w 0x219414487b50682 0xa542e085c5091a 0x20cc10b89650c2e 0x1e6c0eb87e3042a)))) (q (q (q (w 0x177404b85430196 0x7240d281c2812f 0xde41bd84528197 0x85659b8cd683af) (w 0xe5400a838516f9 0x12242428013001e 0xa2629b84d2842f 0x2c8214ac05d1869)) (q (w 0x2b5c49d4305832e 0xd5425a83e30d7e 0x126c1ac8249049e 0xd062a78096862b) (w 0xf9c19889df06ad 0x1e5432087a9126a 0xd0404b83798f42 0xf0e61583c4872f))) (q (q (w 0xcc45dc86e70cae 0x10ec22a80e91172 0x282c00c8b048a9f 0x7fc103820b0312) (w 0x1e3c4d380e113d2 0x1e843ca82d90a9e 0x2b5c515876b069a 0x11c45c8331096a)) (q (w 0x10ec22a80e911ca 0x285a2d9c74d0f3a 0x56c07d879f15ea 0x1e843ca82871942) (w 0x7c582415b8e9a 0x5842678a0b15ea 0x1e3c18e80e113d2 0x16cc1ac8a0502b6))))) (q (q (q (q (w 0x28ac3b5834d0ba2 0x239402388b90662 0x2c3c21d845501d2 0x1e841f184b515ae) (w 0x1ea41a0892b072e 0x190449a86030f2a 0x56e3a6879d012e 0x56c2848ca302bd)) (q (w 0x239422a8331008e 0x2c3c21d88b91292 0x24ac1f184b515ae 0x180c32087a9126a) (w 0x1e743d08795012e 0x2e720adc3970682 0x1bdc2414397891a 0x27f22d9ca1b0907))) (q (q (w 0x2b5c1e58cc70752 0x126c4d583e3096a 0x17161c583fa8753 0x10ec22a80ef0f89) (w 0x12cc25a8ad70906 0x1d4c1d4849b07c6 0x180c50f8a2d0fd2 0x177e04b864702b6)) (q (w 0x5a44ab8cd50f2d 0x185e03283ba8bf3 0x18660eb8b371085 0x196430c88691935) (w 0x287230ccb3703ae 0xeec07e810100c2 0x187e032898a8c37 0x289c310ca2b18e1)))) (q (q (q (w 0x120c259466987c6 0x1bfc651466d8c06 0x143c18a8bb9069e 0xc5625a84b30662) (w 0xf2a33bca2710a5 0x284c581461b8c36 0x11641dd86c90e1e 0x187c30d83ff08a6)) (q (w 0x12d433b876908ee 0x75c33483e30966 0x240421446698a1e 0x186c36f83bb096e) (w 0x1f6a30dc6990796 0x29e2361c0c317e2 0x27a430a88dd04be 0x133c28b81610d86))) (q (q (w 0xf941f088490e8e 0x12dc18d8423084e 0x2fa43e1861b08f6 0x1da440988530c3e) (w 0x19a424d8499092a 0xd3404b86030c82 0x177c0ad850f0ba2 0x19dc0eb866d04bf)) (q (w 0x171218dc0970c82 0x4d42108ab50a92 0x18f409981370262 0x1d3c070831d13d2) (w 0x22e44a48555062a 0x97c1a687690e92 0xe6422d867703ae 0x10ec2298455008e)))))) (q (q (q (q (q (w 0x25c32084b50846 0x177c259847302b6 0x7c5c341318636 0x2124571854115ea) (w 0xa1c2fc82e70056 0x93c4d141358c06 0x4cc0a88747026f 0xd344f481610c7a)) (q (w 0x4d43e1831d01c2 0x329c0af41338f0a 0x9fc2d684bb026b 0x22e44a48c89062a) (w 0x3bc07481331456 0x12cc23984610262 0x75c12f850f0ba2 0x114c22a80470cee))) (q (q (w 0x190418d84b50876 0x4c60ad85df012e 0x116407680e90265 0x2b5c23983ff0ed2) (w 0x143c2ef84b3096a 0x25c320825f02b6 0x2512098c13103ae 0x4ce24680e1063a)) (q (w 0x27ea098c3e30261 0x1944f5810313ea 0x57e28785d10c36 0x5840b488d10f85) (w 0xf941f084ce84ff 0x57c13f85b3096e 0x1da440988530f0a 0x4c424d8499092a)))) (q (q (q (w 0xd3404b86030c82 0x56c28785d10bbe 0x126c310413184be 0x57e24d8b7882b7) (w 0x190441f84ab0bbd 0xf8a098c131012e 0x58414a425f8936 0x14745bd8591077e)) (q (w 0x114c2aa8399071e 0xea4587843b1292 0x12cc25a84230ea6 0x28b43f4849b16f2) (w 0x180c3238543143e 0x9fe1a08131012e 0xa5631682310ab9 0x2ce218ac5a310be))) (q (q (w 0xc6e2298455008e 0x314030884d1609 0xeec22b80fd0202 0xf861e583a98c3e) (w 0x180c13f897107c5 0x2a4c3f3427f812e 0x14342ee86470a86 0x25c1a0827f0a0e)) (q (w 0x191c04b427f8262 0x64e0c9855e8683 0x12ca255cb85051d 0xbea2a4c49508ee) (w 0x12e425f8849135e 0xde433b84d302b6 0xe3c32085430a3a 0x177425a83e303ae))))) (q (q (q (q (w 0x9fc2a48131012e 0xf8419d8b2885f7 0x64a19dc61f0932 0x196427684f30e36) (w 0x31f21f0c43d089e 0x13ca2d9c39908a2 0x1c6c2d984ed0326 0x12dc21183e10752)) (q (w 0x2124575833b08f6 0x58430f84b9097e 0x204c3b4885309a6 0x150c28e8b7b06f2) (w 0x126424d85490c82 0x25c2ee82fb071e 0x1e420c9c27f0262 0x1d3432087a91996))) (q (q (w 0x88a17dc27f012e 0xeec0b089af00ca 0x2dec2d380ed01de 0x1da42298459071e) (w 0x1bec5bc83ff0d0e 0x180c56a84830dea 0x19dc0eb83e3096a 0x40c146874e8447)) (q (w 0x188c06182d9053a 0x5842e08b0900ba 0x14745bd84d3077e 0x10ec2298399071e) (w 0x177432085430446 0x12d421184b308e6 0x64c098809705f6 0xb641468b808447)))) (q (q (q (w 0x2c2453880c301c2 0x2dec26981610b82 0x1e14246838f0a3a 0x177430186410a86) (w 0x64c111849b0982 0x1daa0c9c131012e 0x88e04b827f06f2 0x1dec420825f02b5)) (q (w 0x134c25f8c850ffe 0x88c2868507071e 0x19040c9827f0bba 0x56e0988543012e) (w 0x37c070831f030d 0x134c2e08b0914e2 0x56c246838f16f6 0x141c09885dd0a86))) (q (q (w 0xa643c341318326 0x4c1c1415b8b9a 0x16542b289208327 0x12d4259842308e6) (w 0x191c5eb42238c8e 0x956323825484bf 0x335a13fc5190445 0x2ec34d42998046)) (q (w 0x8041948657162e 0xd546368023044a 0x174c3fc828f06b2 0x279c1e240bb84ea) (w 0xc7e3238a8485f7 0xcee17480d10ff1 0x21e41bcc473096d 0xc7c2c78423082a)))))))) (q (q (q (q (q (q (q (w 0x150c28f864704d6 0x190410e83208753 0x3c43de421d8bba 0x31a42238ba881e3) (w 0x1fc42468321111a 0x1774301887d145a 0xa1c260849b0262 0x2aec1ac43c58a86)) (q (w 0x259423982d9096e 0x150c2fb8a670c82 0x1056194869287c3 0x7f2223c51f07c1) (w 0x110423881130fea 0x2ebc6058b99090a 0x17dc32089930a46 0x2cc419383208b8b))) (q (q (w 0x180c5168bd70ea6 0x1962190c2870c4e 0x1eea2efc0cf018e 0x287230dc7e90dd6) (w 0xf8c22c83ff08ee 0x315a23bc4b50966 0x11dc5948621884e 0x23f4327865f00d2)) (q (w 0x1db223bc01b018a 0x1eb2316c6eb149a 0x11dc3168771072e 0x40406185310c36) (w 0x1f1c0da860301fa 0x180c1908bd301de 0x2c421cbc6270262 0xcb4194820104e2)))) (q (q (q (w 0xa3c3b0875f0192 0xba466d87f906aa 0x174c3e387fd0676 0xb641e3433b84ea) (w 0x177459b84b30176 0x9c43e38131036a 0xcec3a4848d0ebe 0x2ee1cb82870762)) (q (w 0x124c30dc64118ed 0x17743a4848d0176 0xe5c14383b10676 0x115421d8ad48177) (w 0x2b2a316c4b50966 0x17d42af8947089e 0x1bd43168499092a 0x193c32586570e26))) (q (q (w 0xcb419485311616 0x40415a80cf018e 0x2ec07780fd1662 0x1f1c09881b50c06) (w 0xcec13a85d30c4e 0x2ee1cb82870762 0x264c5d8810714d9 0x1d3c25984730c82)) (q (w 0x41c4f0433b8176 0x124c32089931762 0x41e05d874f0676 0x197408c809d06b1) (w 0x2cdc25a84b312a6 0x20da04ec01b0f8e 0x111c0b8833d1416 0x1eec342864118f2))))) (q (q (q (q (w 0x11dc4de852703d2 0x6c09881b50c06 0x2a943b641198202 0xd465e830883d3) (w 0x19045d78a6f03d2 0x254c4ce83270bee 0x124c00d87c70232 0x3f40808531013a)) (q (w 0xe5c05d810701de 0x1d7204ec131036a 0xf2c30c83a91916 0x1d843e381311356) (w 0x1da424d83e316f2 0x16b205dc275013a 0x11844a4845309ce 0x1d7c05d84830876))) (q (q (w 0xa1c2e982750056 0x2de43b087c70c06 0x1da424d83e30966 0x191c1fb402b813a) (w 0x1774015874f0177 0x321a015c7530262 0x12d425983e30876 0x41e33b845908aa)) (q (w 0x9ac1938a2d06dd 0x19cc0a987c31662 0x1fc423b8785062e 0x6c083849b10a6) (w 0x3f408080c30a62 0x6d4301802b01de 0xae04e87c70262 0x4663f88a2d19c1)))) (q (q (q (w 0x33c50c41e98c06 0x12420384eb160a 0xcec44381188677 0x2cdc09881b50c06) (w 0x19ca08cc0ef08b2 0x1b3c347433b81c2 0x30943af43978742 0x217c319845309d6)) (q (w 0x1da424d832f03ea 0x7d6015809d0262 0x27145dc86e906b1 0x324c19686571616) (w 0x279459880c7056a 0x3bc3e385d304ea 0xfde08a89e68753 0x1bb433181f100d2))) (q (q (w 0x22cc41f85d10b5a 0x10f442981b509d2 0x1aa41ef8c548beb 0x2f7428c868909fe) (w 0xca41cc85f51092 0x2674528818f0452 0xc7421e8afb04fa 0x33241d487c312a6)) (q (w 0x1e142498499092a 0x6c23b8107197e 0x40406188530a62 0x7d407780fd1996) (w 0x180c3e3809d0056 0x1d44015c131036a 0x14841c783be813b 0x5f41c78bbe820f)))))) (q (q (q (q (q (w 0x87612f821c83eb 0x40421e80cf0cb9 0xe740eb845501fa 0x11cc10e425f88b2) (w 0x87601587ab0966 0x3f421d80cf1439 0xf8c25981d708aa 0x193c37283c28753)) (q (w 0x9dc19b86b50d72 0x139c07680e90b5a 0x252422a84530462 0x2c3c21d84611172) (w 0x174c0f48b79193e 0x19dc25a84b307c6 0x27410e860303ae 0xac3d5421d8056))) (q (q (w 0xac3e8421d843a 0x171210ec21d0762 0x4c432089931862 0x3c0c943c38056) (w 0x109401f83a88327 0x12d412f810108b2 0x11dc21e895284bf 0x115422c801b007e)) (q (w 0xea60eb810101fa 0x9040db8c4b0b21 0x155427383590b5a 0x25242a784530662) (w 0x2c3c21d84611172 0x57c5158523193e 0x108c1f181d70fb6 0x12cc12f80ed0ba6)))) (q (q (q (w 0x180c0da8677096a 0x6de04e81310056 0xf9c36989df1071 0x57c1f181d70a92) (w 0x1b8c08a82fa84bf 0x17442d686950592 0xf0c0db87aa85f7 0x15720dbc21d0056)) (q (w 0xf9e45c89490662 0x329c64f8719161e 0x1ee41e1884902be 0x12cc1f181b71082) (w 0x180c10e81d7096a 0x4c20dbc3b1013a 0x75e249802b0b8a 0xac3ed421d836e))) (q (q (w 0x6de10e81b70936 0x304210ecbad0f89 0x282c26389af004e 0x15241fa85d10976) (w 0x21b429b83090c82 0x19044c98447006a 0x4c401581b7043a 0x6d430183a9013a)) (q (w 0x12cc23983e3050e 0x1f4c04e8131036e 0x2ec3e240278056 0x6dc01581310bba) (w 0x139c17d87ce806b 0x252445984530662 0xc7421d84611172 0x97c3b78b0f01c2))))) (q (q (q (q (w 0xac3ed815f1456 0x12cc23983e3096a 0xd433b83a901d2 0x6d40db8287004e) (w 0x9e04e86030262 0x131c0b083871161 0x177431185371416 0x232a01ac4bb0ba2)) (q (w 0x75c013421d8a42 0xac013849b0fb6 0x9ac13f40278f8e 0xac3e881310bba) (w 0x8c409a41d7804e 0x97c58788b91292 0x57c01387d30c06 0x1f141f184b3096a))) (q (q (w 0xac1e187db03ae 0x31e43ed409d813a 0xac3e8809d0936 0x9e3e38027036e) (w 0x25e45f3843113c1 0x31242a1838f063e 0x137c3018647191e 0x4c401385070a12)) (q (w 0x190c0b5402b8ea6 0x4d61d8875e813b 0x7a43e1402b8056 0x3bc08c8aa082d7) (w 0x21e424287288233 0x135418f89790862 0x141c3018c8d10e6 0x25220dbc6470a12)))) (q (q (q (w 0x108c24185950aaa 0x12d425983e3193e 0x6dc24d8b790cee 0x180c135864702d6) (w 0x9c0b185070262 0x5ae04e802b0f8e 0x212406780c719a5 0x5ac3e887b91432)) (q (w 0x58c09881b5013a 0xc8408c409d8056 0x1f1428487e5078a 0x58c04e87ad0fce) (w 0xd62015c0270056 0x9d459b8c9b0de6 0x299c1e38b0d05b2 0x137c3e384b308e6))) (q (q (w 0x323a04ec5d30a12 0xac013850707c2 0x2c3208cc13509be 0x4d626f8aa901aa) (w 0xac3a880d50ed1 0x35442441198232 0xcbc4d240d58fa2 0x2ebc552877882d7)) (q (w 0xf8424987cf19b6 0x4c40da85dd013a 0x142408c802b0a0e 0x27632085f7004e) (w 0x1ca463485bb1875 0x12342428ba909a6 0x21cc5c08965071e 0x19044c9809d191a))))))) (q (q (q (q (q (q (w 0x177430186270bee 0xac1a685070262 0x9c284811902c6 0x6de58484d2813b) (w 0x3f465f838f0186 0x141c2ee80ef19b6 0x138447241d7804e 0x327c241843b1292)) (q (w 0x126c0af892b07c6 0x150c0eb87d30fb6 0xac3e38603026a 0x75e04e80270232) (w 0x75c3d58ccb0f85 0x27608c802b013a 0xad40ebcbd10201 0x21ac06780c7065a))) (q (q (w 0x7a607782751432 0x2743e387d10f72 0x6d4015811902c6 0x19041a3402b8262) (w 0x4661c78b7a813b 0x17740fa80bb0fc9 0x97e01385090262 0x9fe32089930859)) (q (w 0x2fcc2b3841311ad 0x299c4b282170b76 0x19042fb817d17f2 0x1424098827f042f) (w 0x7d409a427f804e 0x9fc12f80270262 0x126c11141358056 0x1d4c5e981f584d6)))) (q (q (q (w 0x4c42ee86030ebe 0xac14380270a0e 0x2ec3f34223826a 0x9c2838a9e84bf) (w 0x9fc12a87f084ff 0xa1c09885dd04be 0x1f6c0fa87d084ab 0x27411182550f8a)) (q (w 0x9c28381310bba 0xcf204ec1350056 0xa1c63c81f58c82 0x141c0b587688447) (w 0xac11180d5004e 0x3563a8809d026a 0x21220b5c28703e9 0x5ae077816b117e))) (q (q (w 0x7d60ae83b514c5 0x2942111c5f70c82 0x254c21e8bdd072e 0x6c298849908ee) (w 0x3bc07e81010752 0x5ac1118a9f10a6 0x141c09881b50c06 0x1f42013c287004e)) (q (w 0x27406a802718f2 0x5ae09a87c70056 0x1c6418a83e70635 0x12d41f180ed1946) (w 0x57c24d892b0752 0x9c3e9816b0fb6 0x180c09a809d01aa 0xa1c3e38131036a))))) (q (q (q (q (w 0x139422c40278056 0x14243f2402b9542 0x30c61e409d8fce 0x17042ee8b090c46) (w 0x192c401865481ab 0x9e407681730cfe 0x2d4c146822504ee 0xd641aa829101fa)) (q (w 0x4c62e982e9019a 0x4c409acc2d0205 0x352098c2e9019a 0x1564317416b82c2) (w 0x1c1c2f486550662 0xb9c3bb854114e2 0x17e416c82e905b6 0x6646298a0907d6))) (q (q (w 0x180c25d816915c6 0x88e2e980271056 0x12343bb82e91385 0x2dec269816101aa) (w 0x209c2a1838f0a3a 0x1e6c2ee87b50446 0x9c04b89f1195a 0xd644de874a8447)) (q (w 0x6da12ac10306aa 0x17742a1838f0a3a 0x28241f58af4836f 0x5842e884bb0996) (w 0x3840db89e9104e 0x1fdc12a8777063a 0x32b4323879b1056 0x9c04b89f10eb6)))) (q (q (q (w 0x26f464e865684ab 0xd64195873504bf 0x6dc099427f86aa 0x9fc3bb80e102a2) (w 0x95403280670e76 0x191c3cd882b0fee 0x25c65689f10eb6 0x14745c441b7804e)) (q (w 0x9562ee8543071e 0x1144515814f134d 0x180c5aa8c890202 0xa1c3cd882b0fee) (w 0xbee01388270eb6 0x322427c8505029d 0x544099430985ba 0x19c39d83090eee))) (q (q (w 0xb6412a882705f6 0x20ac3fb839d036e 0x27c43ad86470f36 0xbee0138097195a) (w 0x2bac41381610231 0xd2a08cc0270332 0x27a401a81610b86 0xd625d85d10bba)) (q (w 0x3a403286571989 0x38407e81030eee 0x21dc2ac80350186 0x6dc16c8255104e) (w 0x191c41587f705f6 0x27c43ad8119195a 0xd6013879b012e 0x322413f825f1989)))))) (q (q (q (q (q (w 0x46401a8cbf0c3e 0x27c465682230eb6 0x25c3cd8c810c82 0x9c3fb882b1052) (w 0x4664de8cc4806b 0x1d6a0dbc4411225 0x2ec1dc4223804e 0x1f8c1db848d0eee)) (q (w 0x27c411180350bba 0x7541dc40bb804e 0x8ec24688650eee 0x209c2ee8cad1066) (w 0x2d3c0fd41d5804e 0x40a11dc0ef065e 0x10c400742558186 0x8ec3e6425f8856))) (q (q (w 0xd401381d505f7 0x116205dc0bb0446 0x2bda184c0ed073a 0x2a3c454431d887a) (w 0x150c4f8826b063e 0xc8601387e30a3e 0x123411d8a671065 0xc8426081310eee)) (q (w 0x9c3e68027036a 0x8ec10b87b48477 0xbec4194217804e 0x85e0138321042e) (w 0x7ec4a3862b08b1 0x85c111423b81de 0x20a201ac0350176 0x1f8a05dc035004e)))) (q (q (q (w 0x230210bc0270682 0x17428d8c7f0352 0x3bc5f881010186 0x88c0b182b90f9a) (w 0x9c05d87e3042e 0x316446c89bc842f 0xafc268877701fa 0xd3441587f701de)) (q (w 0x2ec0b180270f36 0x9c656809682c7 0xcac16e83548447 0x58434580ca85f7) (w 0xf5c17689e90d2e 0x1e6c1a6882b06b2 0x185453c88dc8197 0x169c4be827e8643))) (q (q (w 0x20042d0862f069e 0x89c19089e902c2 0x1a4c39d8713086e 0x32c1208249049e) (w 0x128430f83b109be 0x1744644814f093e 0xbec3cd87f71056 0x32e1a685170eb6)) (q (w 0x30c07e881f18c9 0x187c17d84f90196 0x25c41587f71912 0x58c05d82230f36) (w 0x9c41382170eb6 0x58409b873a812f 0x1ddc09988d102a2 0x1e6c3ad83b1012e))))) (q (q (q (q (w 0x85c1a680270176 0x25c0ea875a812f 0x1f343ad88eb004e 0x25c10b80270176) (w 0x32b42fb81f4812f 0xcbc36240cb9066 0x1d6c10b87cd0196 0x2ec01380970a0e)) (q (w 0x25e05b8cd6804f 0x9e01388850175 0x2ee12986550d3d 0x32e2f983330c61) (w 0x25b2099cc39106d 0x28343f4413781c6 0x1434277414f8f76 0x70a0b1c52b0a52))) (q (q (w 0x6440fc41d5803a 0x7e629b8a0c83eb 0x274c20085a708a5 0x7d43c682b4842f) (w 0x88e13a80c7019e 0x6ba13fc5b10b6d 0xbee27e84fb00b2 0xc862dc85bf12b9)) (q (w 0x2062198c0270fc1 0xcf63cc88210a1e 0x184a1a0c59f16fd 0x6da1a3c6110b32) (w 0x148426b41b7890e 0xbdc548434b871e 0x40400d80fc870f 0x67c1ce83d08037)))) (q (q (q (w 0xe763b183ca872f 0x91c34e8ab90932 0xd541ab82ef05be 0x1a9c34b43a9949e) (w 0x1641af43b58012 0xbd463543b796ee 0x3d610a80f48773 0x70a10ac537068d)) (q (w 0x11d41e543c3840e 0xf401f84f2878b 0x27f21e8cadd0202 0x27fc1ab43d7848e) (w 0x9ec01e8b1087c3 0xacc15b801b0202 0x165a1f3c99d07c2 0xfd628c89e30c92))) (q (q (w 0x5842d281f909ad 0x7e6175828d0522 0x2ff2216c5cf1519 0x1e62223c2b9061a) (w 0x9c3d94477800e 0x282410281c2898f 0x150c2ed44d182ca 0x13861f68b2689ab)) (q (w 0x219a272c2f106a9 0x11cc1a344f9865e 0x17dc32089648a0b 0x152620288948a83) (w 0x13b217fc33305fd 0x32922a7c4ef1362 0x120432b843b093e 0x1be406780cd018e))))))))) (q (q (q (q (q (q (q (q (w 0x166604181288abb 0x11cc23e88e10899 0x1694637459f8bca 0x16fe2d184568b6f) (w 0xc8a2e2c5e5148d 0xc8e16881f30686 0xd422edc0c70c9d 0xd4625d87d51402)) (q (w 0x1f1c4cd8b3112a5 0x12ec3ea88a68beb 0x184649889568bef 0x18565ee8c1f166d) (w 0x2aa42e88bc11091 0x8141ac4619907e 0xbdc146462d8416 0x1e8c2594643819a))) (q (q (w 0x69c48f8bfc8cbf 0x20940778bdf0572 0x179444e871d0fb6 0x281a331c17b0572) (w 0x1864505866987d6 0x1742988aa71092 0x58407e8101018a 0x2164412883f01de)) (q (w 0xc3418787850572 0x18663ed817d0cc6 0x198e2b283b309fd 0x237c11482f5139d) (w 0x173c4298b31056a 0x216c13a80ef069a 0x18643e18161004e 0x186642c87db104a)))) (q (q (q (w 0x31c06782e303e9 0xad445688df0772 0x1f0c336c2750b9e 0x216c0b0881310a6) (w 0x19ce3d480ef004e 0x19de1d3806b077d 0x63c343c57709fd 0xb6415a836f0732)) (q (w 0xd040aa88750b7e 0x110c2cf860b0c26 0x290421b86770e3a 0x14dc41989010e8e) (w 0x61425f838f09a6 0x141c6428af90302 0x3bc013885b0b9e 0x1a5633985e50f52))) (q (q (w 0xe640c7868713e5 0x184c2df82b505b2 0x2e3429b860b0682 0x65c56c46879482) (w 0x55434388490756 0x24043a38a41086e 0x110c06d878708e6 0x3bc013885b0b9e)) (q (w 0xe3c28e85e5104a 0x194589855e8757 0x70c0e28b2113fe 0x28840cb839b15f6) (w 0x10dc33b468781de 0x19dc48087468cef 0xe434388490d87 0x14741c783ab0e3a))))) (q (q (q (q (w 0x5844098181030a 0x1b0a1d5c82501de 0x101459c46c38a2e 0x1b9602e81008dc7) (w 0x1d1c21b81550166 0x2ca373c20f1202 0x290421b86e982aa 0x62401689010e8e)) (q (w 0xeac31e80ef0dce 0x1ea441286730d2a 0xeae42c87db0c32 0x26641cc86750a01) (w 0x316c22b818f0632 0x254c0a8843d15f6 0x216c077866d0f0a 0x214c4098161004e))) (q (q (w 0x6d415f88250ce6 0x140606183ab10b2 0x145c28089bd18b1 0x17434384371092) (w 0x1d1c08088d90036 0x3bc1d587f11202 0x214c4098161104a 0x140641280ef01fa)) (q (w 0x22743c382d90a09 0x14dc38e844301b6 0x6141c78b8d0d86 0x216c2808c8515f2) (w 0xeac15f80ef004e 0x20940da86730bca 0x9d4216418590b2 0x115455f86e28a03)))) (q (q (q (w 0xfa42d184610b7e 0x118626283470c1a 0x131630685a10999 0x1a4c3448cb717b5) (w 0xacc1968329056a 0x1184262450581de 0x173c28282ef0a76 0xf82230c50901de)) (q (w 0xbbc3698895172e 0x1834266836507d2 0x20fc40988530682 0x58428087c302fa) (w 0x16a42d281850f52 0x16ac22b840504f6 0x216c2e780ef10d2 0xeac3f88825004e))) (q (q (w 0x23ec1fa436590b2 0x38415181d11066 0xb6430482f10f0a 0x1f0c2f287f110b6) (w 0xcb41f043f58a6e 0x31bc555869d07c3 0x10141b2853b07ea 0x16ac13d886908ae)) (q (w 0x2aa423082730b4a 0x20fc077881310a6 0x1fc428087c302fa 0x2094013885b0756) (w 0x6143d4816110b2 0x118629c8a0687eb 0x16a413e83650996 0x3f43e1817d107e)))))) (q (q (q (q (q (w 0x6143d481010a62 0xfd407781610a02 0x2094013885b0b9e 0xd9642c83ab0fe2) (w 0x282c50d86151615 0x2252262c5cf1306 0x14ec29c8505037e 0xad4194832d098a)) (q (w 0x6c29883650566 0x204c4298a4f0202 0x1f0c0be883f01de 0x216c1d587f10a02) (w 0x58442c8825004e 0x20cc1fa81850f52 0x3b45e48252830b 0x1a6c34986570d42))) (q (q (w 0x6fe1ac8355044a 0x6163b481850fb5 0x76a1b2cc170565 0xfd615c83ab84d6) (w 0x2324237823516e5 0x153460d446f811a 0xf341ea8490898b 0xc4c2b288fe879b)) (q (w 0x9744a843d592a2 0x23e40a984cd92b2 0x26244b084528a0b 0x18562188a288acb) (w 0x113230cc5451719 0x2d440c384730066 0x13643e085370a8e 0x17842608b95171a)))) (q (q (q (w 0x18f628884bf09be 0x298a339c17f0439 0xcbc31746758c8a 0x27c01081028d0f) (w 0x151c5c6402180c6 0x1a564ea89b6813f 0xa2361c4c70f7d 0xa612d8155011e)) (q (w 0x262214ac2950c61 0x256c161860b17da 0x15d2373c5eb0552 0x15d62c885970c8a) (w 0x41e03683a5020d 0xe3c22180d90899 0x2dd456846eb8bc2 0x133a376c5eb03ce))) (q (q (w 0x1f5431746f3840e 0x225417783368deb 0x18c44c4823116ea 0x1bde36986bb0bd6) (w 0xd5237cc4871221 0x80c1ab46fd865e 0x1bfe19783e70dfa 0x14d2382c95106d1)) (q (w 0x191451745358b9e 0x1dce32089928e97 0x85a2edc0cf0bb5 0x84465d421787fe) (w 0x74456421185a2 0x1dd2168c92d019e 0x1ecc3bfc759019a 0x7e00f83888f13))))) (q (q (q (q (w 0x29223cbc027101d 0x37401b47a38bc6 0x1ef62ff894c81bb 0x134a3fac2430015) (w 0xfea1cac5e1072a 0xe3c04f43fb8062 0xf9444a409f8bc2 0xd641aa8613044a)) (q (w 0x2faa3fec0090d4e 0xf449248018586 0x318c47e4803807e 0x17fc62248398c3e) (w 0x2a6c43b45ff8b82 0x1242fa484392e6 0x7ec5f882b70036 0x178452a45f581de))) (q (q (w 0xacc5ed82b490bf 0x89c4e083da90cb 0xd4c102860c87b7 0x8c44c4435385de) (w 0x43c0a548678552 0x2056322881490db 0xd228ac515124d 0x179444e403589be)) (q (w 0xfbe2eb83ee90e7 0x19da30ac51d0c29 0x110437c46778a2e 0x17ee32385fa8df3) (w 0x1ef21dcc5d70771 0x149c40047bd8b82 0x194629486509003 0x13d210dc6470435)))) (q (q (q (w 0x142c26844f58a1a 0x21e62eb8bbc89a3 0xf5a43ec0c71931 0x175430841ed83da) (w 0x105e20b8bce87af 0x20120adc5e302b5 0x7b4370450b8a16 0xed64e883b483db)) (q (w 0x1bda1e8c50907a1 0x27443fe45e3944e 0x211c284883c8c23 0x15141fd8c088dc3) (w 0x53e293814e87f7 0x14d230cc38d0c31 0x2ad237bc2d90a6e 0x33023fec7690f16))) (q (q (w 0xbbc4f3480584da 0x20f428787a69107 0xf2c24f8294910b 0x237a446cb6f0e36) (w 0x173c17a85350412 0x17b422e860e9137 0x227610084c888bb 0x1942450c9f90385)) (q (w 0x12bc4aa82310806 0x21c2452c2a91312 0xaca438c5d705ee 0x1152162c2c50586) (w 0x1b8e0778a510dc6 0x2622453c4051155 0x52a201c4030802 0x2fc08681290422))))))) (q (q (q (q (q (q (w 0xd601a8782817f 0x1892454c0270f4d 0x16b2312c50d032e 0x9ec05c899d059a) (w 0x2d6433f86550c96 0x2f0450b80230412 0x15dc31f48ab8976 0x126c42d86391163)) (q (w 0x25d422a83270926 0xd2c10e85af0b82 0x65c3d3817d0a42 0x20443e0838f189a) (w 0x876418859d0ba6 0xd2e15c817d0755 0x126c1d5c4eb110d 0x193a11dc0ef0476))) (q (q (w 0xce435a880f0036 0x1bc4565459d869a 0xce421e86b508ae 0x67407782ab0b3a) (w 0x26cc3e042ab869a 0x3bc55b849310d6 0x2adc24d885b068a 0x125415546f181de)) (q (w 0xaac59b859c8557 0x8ec0ce839701de 0x22de077821c8557 0x12ec26486691781) (w 0x1740ec817d107a 0x1e0c5f880c50202 0x237c3e082b90676 0x22dc15582c304d6)))) (q (q (q (w 0x1e9c1cb80ef031e 0x126c13d859c8557 0x8c457e82b515f6 0xe5c07782ab1642) (w 0x167607782b68557 0xaae3d382ab0de1 0xf9c1ab820306a9 0x1e9c0be8bcc8cd3)) (q (w 0x63c5058197107a 0x1ef430346f195f6 0x124c1cc86f1108e 0x2cdc0fb8457031e) (w 0x254c4c7843d15f6 0xbb410587c10f06 0x203c0ff82e7040e 0x269a0fbc7ef01de))) (q (q (w 0x1a6c32b89bd018e 0xc9c407884f03ee 0x7de3f78329065a 0x1bbc274821d0b59) (w 0x115c0dd84950346 0x10f457d8b3704fa 0x1a5c34e86570d16 0xd64194832d0d36)) (q (w 0x40402e853103ee 0x3f437f885b0036 0x213c40780ef0cd2 0x54456941bb8fde) (w 0x31c3c187c1131e 0x1e9c3a2865d018a 0x6ec0ff824913ce 0x17429881f706b2))))) (q (q (q (q (w 0x3f442d81010036 0x213c3f786ff0cd2 0x11920ddc0ef101e 0xca41f341f7859a) (w 0xd2a10ec1ef03ce 0x99c4c7434b8a3e 0x11962498baf1352 0x18e2377c0571191)) (q (w 0x200a378c5fd094e 0x191450a47bd8076 0x2ddc54f885a9007 0xecc3ec88231062) (w 0x143442388850a0e 0x23d442d43b38f4e 0x11b4141885f0bce 0x24342e287d90e2e))) (q (q (w 0xe641c784bf0726 0x3bc3ec485f8882 0x1e0c45bc0cd01fa 0x61c0198787090e) (w 0x2e6c220885f0f82 0x20c41df83a31046 0x27c30c86770766 0x141c2f08cb3071e)) (q (w 0x10dc2868847110a 0x1d121d9c7670f4e 0x1f643b383b30962 0x20c21d9c8230f4e) (w 0x1f644118767153e 0x1e1a33bcb7710b6 0xcc3c18885890e 0x217c3e0818714ae)))) (q (q (q (w 0x2e6c07784411062 0x27c30c87670fb2 0xe9c41185e11966 0x2d3233bc6770746) (w 0xa9a42fc787075a 0x39c07e48bf8302 0x187c62c8657137a 0x40c03182529183)) (q (w 0x195c4de869f118f 0x25dc4e08cc50caa 0xb7417680eb01ce 0x3172176c6fd0dfe) (w 0xbb2468c7c705a2 0x1f1c37f80eb1182 0x1a4438d822685db 0x10c51f82278346))) (q (q (w 0x10e4d382c715e2 0xf6a163c4790c15 0x17ac4bd82df147e 0x80c0218203065e) (w 0x1f1c37f80eb11a2 0xcbc4ce89771382 0x285a021c2ed0dfa 0x40a176c5d10a12)) (q (w 0xd621edc0fd0c2e 0x201230bc24905de 0x1d8c394872f02a2 0x2e5c3d546fd87be) (w 0x1bf40f686d306ae 0x108c3088809036e 0x12cc25b8401092a 0x1ebc3dd80090d4e)))))) (q (q (q (q (q (w 0x7b63d985cf0f1e 0x1ca237ec5f50e9d 0x5440598805010a 0x9343978073086e) (w 0x2e5c17783590482 0x1b0c3e087bb0dfa 0x2e9c3d687ab0eda 0x124c24c86d3036e)) (q (w 0x11d43c787af0f76 0x1f0423e876d08f2 0x154a126c7b30d86 0x14d21fcc21f07f2) (w 0x2d922a9c53b022a 0x126c43346fd8936 0x26e04d871a8e5f 0x2bd41ed86c9003d))) (q (q (w 0xaca00fcc63140e 0x175420e471b9252 0x20265778952900b 0x14d22a6c54d0b21) (w 0x200430748d18c5a 0x20062f585cf16a2 0x18fa0bacb1502e9 0x10662e184390832)) (q (w 0x12da46bc47d096d 0x11f417888dd8c22 0x23ee00d8b1c91d7 0x11e425783e50c15) (w 0x9bc21b896a921b 0x245e19686549223 0x2ddc04983af1005 0x2b3459043af8a3a)))) (q (q (q (w 0x1d3c0778afd068a 0x19141d787b9032e 0x1f0c3db878f0f56 0x1bc439443af8f66) (w 0x205432285e708ce 0x2d143a747b7868a 0x140c2aa863b0926 0x1eac1a287b70f72)) (q (w 0x1e3c1d786450f66 0x2db43dc43af8f86 0x63c0cb83990f6f 0x6c4a98afb15de) (w 0x1ecc46080ef01fa 0xebc3d6874f11b2 0x1eac3d787bb0f86 0x229c46743af8f1e))) (q (q (w 0x1cbc24d88f5168a 0x65c268491d959e 0x1d3a490caaf119e 0x24343d787bb123a) (w 0x173c3d587b30936 0x1ecc37e87bf0bd6 0xebe3da83af0f1e 0x8e42fe84a70c0d)) (q (w 0x2e4452f81af0e52 0x12fc28785070f86 0x61c00685e10c32 0x14343dc809f1966) (w 0x1f041d78c470f1e 0x15920d7c7bf0d86 0x18f424d85bd0872 0xe3c25f87b3035e))))) (q (q (q (q (w 0x141c2868c470f72 0x1e3c36187c1075e 0x1d3a0d7c7bf0f6a 0x1ed43d987ab153e) (w 0x2a821d7c1af0a46 0x3bc2b2c02b0476 0x126c1d787b90e9e 0xebe3d587b50f66)) (q (w 0x1eda31ec475119d 0x11640c783990736 0x12643a780ef15fa 0x1ed41d787c30f56) (w 0x1eb45d3876c8d87 0x19740f6c1ed018a 0x1f0c0d781b50f5e 0x124c00d80fd075e))) (q (q (w 0x3bc08087bd0966 0x1f043d587b50e9e 0x1962394c7bf098e 0x1ca421383cb03da) (w 0x3f400d84930f7a 0x1eec2598a4f0202 0x1f0c0d781b50f5e 0x1d3c07786c3075e)) (q (w 0x131c3e087ab0f6a 0x7b63da84b70f7e 0x1ef44a9824d166d 0x11f408080fd0036) (w 0x1ebc3a780ef03da 0x1f0c0d781b50f56 0x1efc26387c1075e 0x25a20d7c7b30f6a)))) (q (q (q (w 0x1340d941ed843e 0x147c0bc81db03c6 0x2d2c57e417984c6 0x64445041b381de) (w 0x12fc28882fa83b7 0x2cfa10fc5e70ac2 0x936120826f1236 0x6ba17dc30d035d)) (q (w 0x1dc10643018602 0x14ec08a81650496 0x45618881ae80ef 0x29fa106c3e91209) (w 0xc344a881af0f12 0x69c38b424b85b2 0xa94403894f01b6 0x63c15a82730542))) (q (q (w 0x1d9c07785e50696 0x69e0be82b9004e 0xc3422388731471 0x198a186c2b90bca) (w 0x22ec1868aa70352 0xae428386e104d6 0x58413581d8861b 0xc3441882ab0dca)) (q (w 0x1d9c0da80ef034e 0x211c3ec82b9004e 0x69c3ec41d9804e 0x126c41841a7804e) (w 0x2fc2155c02710b6 0x1794188c4470186 0x1f621a5c0270ece 0x9c3b385e50622)))))))) (q (q (q (q (q (w 0x12400d8b0a8623 0x203c22c8afd166e 0x1d9c07784df036a 0x18fc28d85fe875f) (w 0xaac2f383430ade 0x7cc11083af0926 0xaae01387d90622 0x2bf442d84931365)) (q (w 0x211c1868b210366 0x9c3b380ef031e 0x69c15581d90472 0x69e01387d90696) (w 0x28e207dc0fb0389 0x2fc441141d981b6 0x21d2155c0c30ece 0x1f6415585e5122a))) (q (q (w 0x1d9c59788228557 0xaac1398327061b 0x3bc41142ab8fb2 0x1bc21986e88623) (w 0x20614089870102 0x1d408e82cb0215 0x19ec1c8806f006e 0x1244062845b11fa)) (q (w 0x283c187829717e2 0x203c239840f05b2 0x154418680190502 0x3bc480874504e6) (w 0x113201bc7671046 0x1d1404080370722 0x179441180ef1202 0x7642e582830e2e)))) (q (q (q (w 0x39c4e240378ece 0x13241f5801e80eb 0x12ec613401f8996 0x314080801f0b4e) (w 0x208c41880ef17e2 0x6409b883d1022 0xa8c5078767101e 0x76401b82a502c2)) (q (w 0x9ec15a40818bca 0x126c0cb859d0672 0x1940778455184e 0x4de2898676823b) (w 0x2bf435d844f0239 0x40407e811d937a 0x211c0cb83971442 0x20c441180ef026e))) (q (q (w 0x2d43b387a7101e 0xd3404087171486 0xa8c4a78221141e 0x1f641d982ab006e) (w 0xde2f281d90f4e 0x3f411880c50239 0x28842ce8b210202 0x20c4077880f032e)) (q (w 0xad40dc801e8103 0x309c139801f8b4e 0x19406180c51486 0x20f4408810101fa) (w 0x20c40408847026e 0x3bc1d987a7101e 0x3401c88230ece 0xd342f287d9006e))))) (q (q (q (q (w 0xe64698368806f 0xe40ab89010e89 0x1e0c07082a30502 0x208c0778037141e) (w 0x1d9c3d385e50556 0xc443b340378fb2 0xe63a287671202 0x2b9a08ecafb12a5)) (q (w 0xf041c44025804a 0x196458284cb0d92 0x2cdc22c81b90b4e 0x3bc57e8b4508aa) (w 0x27ea0ecc06500c2 0x24844a986510a7a 0x64421d8af3080e 0x76444380cb032a))) (q (q (w 0x2d1455b8455166e 0x3bc47a849b15fa 0xa1c41e8811000e 0x6463b3880f109e) (w 0x1554423851109fd 0x221c1cc818f032e 0x76607788f515fa 0x1d9c3d38a2d1046)) (q (w 0xa5c24d8822852f 0x9bc1b78a2d0322 0x54c507834d0072 0x1f641d987831062) (w 0x22fc43a40398f4e 0x1674158800704e6 0x9ce1938767032e 0xa5e25f85110f45)))) (q (q (q (w 0x64455c846510b5 0x211c43a8297000e 0x1d9c3c18a0f04e6 0x20c401c835d064e) (w 0xecc3d387d90bca 0xe63c180e1006e 0x20641183970101 0x31461385ab003d)) (q (w 0x204408080fd00ca 0x211c4188137107a 0xd34411808101de 0xecc3b387a7101e) (w 0x7e42b80390fb2 0xb34314869d03ed 0x110416980c08073 0x2344fb81fd0e12))) (w 0x2060a28091011e 0x27dc37c82d503f9 0x20c0488141011e 0xc1810a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,8412530502476195242009),(4,563013731270271021),(5,38085074311363111413989420),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,1677901829),(15,1135013221117526140),(16,360301715225952261),(18,32039854985043497856811029),(19,16979533911),(20,62871669760841434258440337),(21,3874280177923510427670),(23,9408947493957323702462),(24,98967322140813),(26,5755942663878540451868),(27,76169447907695938407202937),(28,37481238784529428497416236),(32,572008834085085206),(33,2576165633193566998331438053785625),(40,262473513614020486333089488900),(58,144296838723706290810476723457673614516228),(59,2535588433981371004877936124993553),(61,1148553159809441964),(62,69827176439887),(64,2542562654616897225127836373165316999220330596),(68,126458804101254),(73,140203236270257),(75,1033125767164584837124),(77,13540410107939457957927),(78,8486529200182671515712),(79,15504023725),(81,35062686146509020650971141),(93,32038674262801896899411984),(95,67101913856676274285691020),(96,564557785452067958995228401764),(101,69825297080375),(106,76473265976266161054457892),(110,59244043621148172366184581),(120,14647106643980540108804),(122,28412966620526596182818820),(123,7674714817361918148744),(124,10134634633),(125,31433584114150981452881941),(131,1031438677770051719),(138,139101174472756),(140,2150098845719558013830939430526982),(142,1764733060227529649316694904061956),(146,62870636581021727692275848),(152,299611715862578624195939508249),(153,564535720747880891862640664617),(154,270245116378251269),(167,864790092891242603),(172,119860593524822),(173,619044377030223157378940313765),(174,140204712976574),(175,69825498636367),(177,544994385696464934),(179,4279883343371408932869),(181,76473265976266161055375413),(184,10773132750418941878276),(185,10773348923201055662084),(186,17281992349588074248921233700893540356),(188,8486533699387809702057),(194,17047003262),(201,981900731069595794),(204,4464575992130506661895),(208,10846928735012546469894),(209,10847144907794660253702),(210,10847144912193109417993),(211,7121258456901496021079),(215,1474612),(217,4685972942113311342617),(219,17114554525),(221,623979812814510679916578005017),(223,144294180267732053650733324581469184737284),(231,121504558489687),(234,3837138962656239099909),(235,138849662396972275202629149292962580152324),(236,41875326853498336486983386145241767961),(237,3837170492802037260324),(244,2454424128106438178473826943565849),(246,130302598029444),(248,1806001728584532012),(250,2150098843603716459575852614696964),(252,574473396463276075697048035348),(253,391851654649405465),(254,12483674284),(262,563017031415865413),(264,12819341489),(265,571987392802971689),(266,130300517253180),(267,468430991934496847),(269,76473561146694287958220968),(270,2435262984144724107286),(271,1148544913941840040),(273,65965089389670053909351535265074847765),(275,274853519207667371243443904518),(277,30239925592079),(279,522447796901806100),(285,314468205850262746363389599769),(290,1153027620231151761),(293,7121294488447360876599),(294,477898354596250717334064668697),(298,9999425544),(303,14631444613),(308,1148517422661345425),(312,468430991934283783),(319,1103486374928408733),(324,9003056068993060733037),(326,32988905898004),(330,13503588686185123004494),(332,1365185175439622160390),(335,846777897163456660),(340,69827377741886),(354,33539064520726),(355,4612235521360850067533),(356,262462330902642123870004674578),(360,544965795038568453),(374,544994935452770372),(381,106115557081140),(383,69826370822199),(384,1031430430090666036),(386,4058752127205888040982),(388,463922444504342535),(389,139100905914525),(394,13503588675189469765710),(396,103915996954781),(397,262474119405294048980687765580),(398,51682885181459),(399,9335115478366401601705),(400,1112493574183149725),(401,9408974489714014150812),(402,1135011022027219100),(408,139101106806848),(413,106115020169373),(414,125355600715862),(415,140200686117036),(416,68726725247027),(419,68726725247036),(424,3837386693622905667631),(425,4612235521357964099629),(429,463904850170945558),(431,140203236565158),(434,311992928795593608199726792726),(435,3210048751038498021398),(441,4095636590559383044100),(442,80273342496835),(444,14831853648),(447,108311694327940),(448,109411205955716),(449,116008275722372),(450,124804368744580),(451,4612230984222426505241),(457,1044961022799421573),(458,8707908163813708087502),(459,463918594066161671),(462,1010196854899879903752933097489),(463,1468220762757849094),(464,1468229558850871302),(468,20771337609743961784390301034488209425),(469,38387195225429858958237718),(470,990907380098572422),(472,139103724535895),(473,1134999473396588649),(474,14610384320109235150894),(475,140203236565127),(476,562979093835259945),(477,15089828501747556081668),(481,3837197513300155637798),(482,1010196854899879905402200621122),(483,1148557009576755388),(485,15053020595190753755202),(486,138553297854620),(487,112709740839044),(488,4464575992131244728327),(489,113809252466820),(490,5192920850440848420526422031204509),(491,4612140932571314167849),(492,120406322233476),(493,15089828501748629839892),(494,216060880781411),(496,35737819275286),(497,6510329933),(499,262463238002880242658658426902),(503,68726724976693),(505,1153052362061488304),(506,8560158544446459527332),(507,35062686146509020449841169),(508,138554371768461),(509,69219120677191388044361896),(513,69827377635407),(518,38387453479846891496267846),(522,118780872779649556926545964),(523,517521505343009488080813162653),(524,77078097870489597529219142),(526,4612235521360380043309),(534,4612230989719984816164),(538,7563957791726800871560),(543,1751949738842415122),(549,44130736737868702766506009),(558,563013731471810620),(560,37782953708066727316832262),(561,1801492083522560018),(563,140203236368577),(564,572007736318550042),(567,628930970390485958746379976839),(571,8412530541509596594201),(577,307041169708493860410606764060),(583,314467601055266492132563820548),(593,15952663001182005286527008519512702980),(594,1148553159809441949),(597,8194380714003321626260839476830244),(600,391843406902665233),(606,119990389124779569299734578),(609,37782953708079925550268453),(610,1153049061714428077),(614,9445602261634322268317),(616,4280108551390592573478),(618,139103724937380),(619,1062977070777794724),(622,1416241616446957777358985134688689933623803908),(624,269902968640626434001976442908),(626,68723839320093),(632,269902968788186869195566759980),(634,4464607518426269147177),(635,14631444600),(636,572017630178107414),(639,1071984270166769830),(640,4612230989720119058468),(641,495452590638030889),(642,140750441873565),(645,35062759942494163139207209),(650,127008962322565),(658,88514981232656),(663,2150158270771006118243477641109550),(664,391843405828792327),(665,262474118076930293647676858374),(666,572025880273846332),(671,1639370194458083372),(672,140204712960188),(676,2150170653798176453410861072367660),(678,8781695128562264572077),(679,98531513050719486512644174),(680,391843407506776071),(681,314474553374984087561957031981),(686,67294743390343628106073905321132367893),(687,1648386740299874350),(689,135255434215631),(690,314467903397433403022699077654),(696,633902372972501819284898897945),(698,584377824726676274136057512110),(716,56825896815999337094086801),(719,63475837468670134038831197),(727,1112516666678870180),(729,70125372265940914912419865),(730,70126147096801536703266948),(731,563016480049299507),(735,67625804152854),(738,990912327699570836),(749,14499438108649850052614),(751,15089733919008555704326),(753,2576175533086661015109635825705014),(762,391847256132911129),(763,468430992873889839),(764,31435797894589808457883654),(765,16980123805),(770,19949194611138482535448580),(771,1148555359436914878),(776,2535588430354187641121376945315900),(778,140752857964720),(779,68723839180841),(780,134155922612429),(781,9408979022452914618525),(782,81920059432985),(783,22541934731269),(784,53331481567249),(786,4464575975085928947734),(790,7315398701),(797,1153061708313116862),(798,20771439044079435365527062735395242030),(801,562979092895604761),(805,1751936540138848260),(806,140204578291884),(807,1769950938648330244),(808,4095636594410358423596),(809,69825297104947),(810,1751958533056086060),(811,1823994134176776196),(812,1842008532686258180),(813,3837377660034230853670),(814,19948751844240868136501252),(815,1010191112170172821290177101890),(816,3252489),(818,3318025),(819,3350793),(820,32038969482773467121262614),(821,69827377504315),(822,20771641868164590000148104024988786710),(823,3350799),(825,125909249368197),(826,1148555359436914881),(827,9298203975272126283900),(828,4612235521360111607837),(830,140204712566957),(832,3219749),(833,3252517),(835,572024230267854903),(837,3252519),(838,3285287),(840,3350823),(841,1769972931565568044),(842,3837386691972967055367),(843,1783483730447679532),(844,14352044320389790793794),(845,1819512527466643500),(846,1842030525603495980),(849,563007134804353069),(851,563013731270271035),(852,14499618272979467206722),(853,14794766178158820032578),(855,140200686092433),(856,307041168638452088749129244700),(857,119688342092277903713206338),(862,3350847),(863,14905541226988472623148),(866,70126220505415531538866201),(867,3318085),(870,3252551),(871,3318087),(873,14942340130748496445506),(874,1824007332880343058),(875,14610298737421724516418),(876,1787978535861379090),(877,1148531716178313370),(878,1837518131762454546),(880,9298194966416557285481),(881,2150187984959132326649424527958022),(882,9194119190),(883,21104030033902548208114913833243803676),(885,125908846616723),(886,901258736606738095568912482363),(887,9371842310234642169991),(888,1153061708849963198),(889,35062833733974058477264941),(890,38387896273771601955930159),(891,1067457024059482233),(892,137453853434013),(894,572025878663094359),(895,38387305779781415947411478),(896,80273342496875),(897,563007134804615245),(898,58337681387912967446855837),(900,1026900988382969956),(902,2990417),(904,864771401797632064),(907,1134987379439861884),(909,391851654649405462),(910,1143994578694602878),(911,80273342496854),(912,80273342496822),(913,1035908187637710950),(914,80273342496792),(915,80273342496864),(919,572025878663061551),(922,14905446628855839596585),(923,657604719426961424),(928,17614238573116594006839822205619388460),(933,1148544913472233662),(939,3984965149811403989012),(945,68725986926609),(953,17114833101),(959,85767678763029),(963,125908847050900),(965,1153061707910340784),(966,14647012062339038109700),(971,68177841807427),(984,19275956037725488262696618093675855876),(990,47832446869511),(995,67),(996,19275956037725488262696618095085256710),(1002,468430992672546863),(1006,69823350833199),(1007,119860593524856),(1013,287221736446443472858439368745),(1018,2555846072995808093765112258986025),(1020,544968543952085012),(1022,77379812726483349178138648),(1024,2576175541246984021427135044763676),(1025,9408884439712974512304),(1026,563017030409134125),(1028,1764742967072389891261478786351108),(1030,80273342496888),(1032,138553766912117),(1034,17114456257),(1039,391835709247488007),(1046,14905541226988472598569),(1052,119989097627480888392753170),(1057,906210194384796718875747663942),(1062,1012666085185398941849200246788),(1064,906210194384828244073138995238),(1066,4280086028997496553522),(1070,463924093772251215),(1071,567043036661311792361541771398),(1072,68725987065933),(1073,9408965512754617868478),(1074,88859811125191751070040070),(1075,69827377741871),(1076,51682885394454),(1077,34088551882774),(1078,8191210155471317213326),(1079,572025879938170940),(1080,562979093835128857),(1081,103366442524819),(1082,12953575596),(1083,495453140528439366),(1084,563000534983155748),(1085,9408695258289840373905),(1086,522446696249237523),(1087,68725987065885),(1088,122105418783588687511167017),(1089,68723839180817),(1090,1031444725285232788),(1091,572017632124526614),(1092,9445602264933595545769),(1093,833265441161150488),(1094,1010197459362812227416389943362),(1095,4685968444013389815863),(1096,4686035998007800373303),(1097,1153060608666992819),(1098,262470492037476332793191841836),(1099,1148557008570138820),(1100,9408839381174900383916),(1101,4686036011199792324653),(1102,35062833733974060490432557),(1103,77077581316609641717039261),(1105,10773132750418941878293),(1106,21104029974474776713881922919289274412),(1107,69827377619015),(1108,756672915240050728),(1109,86811188852483266791432993065827530352248280485896198),(1110,544965795038658580),(1111,69825498636368),(1112,77682892875752679025655998),(1113,8449599681043237249172),(1114,1031430429688012936),(1115,9297717507335720771609),(1116,69825498669118),(1118,522450546083667988),(1120,262463238002848709763678806022),(1121,869295894495019144),(1122,572025878662783005),(1123,752682354924100121502851170309),(1124,9371842310234642235534),(1125,127558718603428),(1126,13540387581146570522690),(1127,274854729019115366590001463342),(1128,4686036011200463470637),(1129,12953534641),(1130,21104030009139818081447655068085469228),(1131,68725986951197),(1132,30239321432071),(1133,572025877991931983),(1134,2535588431865418743148354898239548),(1135,522450545815232548),(1136,99515802632220),(1137,4538421519069932724260),(1138,572010484829143110),(1139,34088551882790),(1140,9445602264932790042685),(1141,309520072249187610122347094045),(1142,40546078726349731936860903593536077972),(1143,68723839320117),(1144,1148553160883396798),(1145,68723839246384),(1146,4685909891719534927897),(1147,11878801468),(1148,1153027619828400285),(1149,2150190460839210870385625769623570),(1150,1787965337157812228),(1151,77380550686333686760472748),(1152,22541666271249),(1153,38387896237738956042018860),(1155,4280086022948169146423),(1156,468430989786751023),(1157,9408965512754617892927),(1158,4612235521360111845453),(1159,68723839205405),(1160,106113610686599),(1161,1148538865957093533),(1162,9002839869819446468756),(1163,117571946960034927953240108),(1164,14966071388),(1167,9999425558),(1168,11601962840638541921971008097147377341580806832169),(1169,30240126844950),(1173,69825498677335),(1174,29138735923205),(1175,990895282853224595),(1177,4612208486565724725268),(1178,1144006670839177256),(1179,1148553160883421371),(1180,8117553784115428565140),(1182,572010485164728400),(1183,35738154770449),(1184,67626274054214),(1187,4058752127208035762198),(1188,69826371084375),(1189,7674638264415596716168),(1192,106115557081245),(1193,19949194611137382822494212),(1194,314470321470415540720478142508),(1197,572025880273715260),(1198,9224227824150620029085),(1199,32947139744644019507281964),(1201,8117414171977224265876),(1203,1022418282630906004),(1209,544992186539229222),(1211,69823350890544),(1213,69827377872958),(1214,3837314625581896466439),(1216,9445881521099733975212),(1217,4612172464368527310884),(1219,106115355779217),(1220,69827377872990),(1223,1148517422460141725),(1224,66498484090639526938181777),(1226,138546250604604),(1227,51683154124822),(1228,828761849185288349),(1230,34088551653395),(1231,69825498677339),(1233,3837138962656105013265),(1235,307041168527758110209454997532),(1236,1148524020469465245),(1237,69825498669085),(1238,144296838723706290810587421937615168020501),(1239,468430992672825423),(1242,463906499438460975),(1244,3837386691973973729321),(1245,3837386693623241170985),(1246,14942159953224739758086),(1247,981897982156210240),(1248,69822679752751),(1250,144296838723706290810476723457673614475268),(1251,7674638256169058181253),(1252,1153061709319823517),(1253,1148524020469465248),(1254,262462633392378466706752110620),(1256,68727262240860),(1257,468430992672694351),(1259,53836086856229600729910086411296735257),(1260,563013731270230075),(1261,9408902454662783434928),(1262,69827176046639),(1267,35738154803217),(1270,9445881489759759892637),(1275,1026940575633997924),(1278,32039854998555396720312336),(1281,1148553160413692102),(1283,342311506240749574),(1285,544994935452770340),(1286,563017030878896181),(1288,14462814842529937571886),(1292,299612320325443395514253123604),(1293,4280113054993441464356),(1296,3800421130838347161625),(1298,1044961020786016365),(1299,8523702366),(1302,141295700901952),(1304,468430992873545735),(1305,463901001746030614),(1306,1044943978355630216),(1307,75324599894032),(1309,31434395847454166983286789),(1310,8449491592453157101716),(1311,572024229395554366),(1314,62870636653085369849487496),(1317,454896551404675113),(1318,140204712665245),(1319,68725987041367),(1320,391858252256043033),(1321,5839020087),(1323,29139004497942),(1324,1153061707239112879),(1325,1130537661654139028),(1326,574473998380395573308752715798),(1327,1148545463832297679),(1330,69825498636355),(1331,140204712960220),(1333,122106193731488467680346156),(1337,1044925280349356118),(1338,129757943210148),(1341,35738288988177),(1342,563013732344012859),(1343,562982942461566996),(1344,4501528025423478710325),(1345,549505679489425461),(1347,571992890830938160),(1348,1153061706366836926),(1349,571992890495377430),(1354,14966071376),(1355,140754602811564),(1358,8523538499),(1359,70126220505421030774726681),(1360,423386197419933718),(1366,1148545463832068262),(1367,2576128490155799620174094440783916),(1369,727940178971584252433408524294),(1370,119860593524760),(1374,563000534513369133),(1375,391858251249369095),(1377,1153061699789250623),(1379,22541666254865),(1380,262470492332655769768214151186),(1383,572025879535558743),(1389,544996034964398118),(1391,657600871001948200),(1392,4464566959640202780692),(1394,178128199131145),(1395,32039854985043497856811012),(1396,454892702778163205),(1399,47833453633555),(1400,33539064520742),(1401,391843405828882440),(1402,342311506509103110),(1405,47832447107091),(1406,423386197419933721),(1407,9297861653862831333392),(1408,7010555477762455486575),(1411,2576128491667288936085707345477676),(1412,124809335308436),(1413,252559716987521837668862312452),(1414,1035953266741813302),(1416,262463237744553761983627837444),(1419,19275834343267866352692088810019897350),(1420,262460819745340580137078677510),(1421,119860593524832),(1422,262474421489161483201370275844),(1424,4058752127205888016406),(1425,572013781216305199),(1426,454892702778335252),(1428,119687567288493311217205314),(1429,990907379897245829),(1430,1022421581635739802),(1432,391847256133115929),(1433,4501528025423814213651),(1434,572025878663061566),(1435,51682885427219),(1438,4095641094161963606038),(1440,2150098843603716468584700197396484),(1441,1153061709118496958),(1442,3800452665381587591193),(1443,2804215876716876439558),(1444,4685864843627626668057),(1448,572025880273846364),(1449,35737685041172),(1451,27204004155144888637243396),(1452,5922750837791199965689772211765252),(1453,17614096554156082120614521895129235460),(1454,563013729055580196),(1455,572024229798355023),(1457,29139809804293),(1458,68725987065947),(1459,138546250604636),(1460,468400752277233669),(1461,63778855731250),(1462,140203236311206),(1464,21103644531929143198848045331077283846),(1466,69825297096763),(1467,140203236565190),(1469,139103590449316),(1473,9408974493560760926310),(1477,9113790580479540109508),(1478,1099008066954502340),(1481,98530332310453589293457414),(1483,14905446628856175190060),(1484,119860593524790),(1485,1135026966690889852),(1488,138849662721518068680408353185193921757188),(1489,69825095983126),(1490,1148549309572448413),(1492,125907236135081),(1493,9076843046387410395302),(1495,140754602934447),(1496,1148557008100360373),(1497,17114325164),(1498,563009333223759925),(1499,554006529867948068),(1500,14905446628856040955950),(1501,6198808639032118452264),(1504,4280113056093489889316),(1505,633902377916684146285315596408),(1506,8214633407304260020702206515888132),(1507,68723839320123),(1508,13745371881479),(1509,12483698857),(1516,454899300049502253),(1518,10847144930335655264275),(1520,4280135550448905371693),(1521,572024227247915055),(1522,9445872502353862099113),(1527,8560118008751278063751),(1528,47832447000596),(1530,140202699489400),(1533,2150175607069896720337864199553028),(1535,463922444504784918),(1536,172884213794315999365151217887529065201710),(1537,572024227046481959),(1538,1148549311250399352),(1539,1148555360443424943),(1540,15369609380),(1543,53332622827537),(1545,3837386691973973352455),(1546,38085074315869460290175015),(1548,171519926963825246001728762837231802195990),(1550,1044949475913162761),(1552,17614360195764928077432756408097587204),(1555,252569087675446006927650267140),(1556,123615875086315979421130761),(1559,307041168638461097597651427356),(1560,140202699489334),(1561,1098999269451997332),(1567,15503843494),(1580,14905446628855638204445),(1581,936844940499099784),(1582,2150098845719558045365482201071620),(1583,9408843893572164190248),(1585,47831507476487),(1591,563017031751532604),(1593,1153049061848645807),(1594,8560226112736332939399),(1596,140204712976565),(1600,1035920281392980064),(1601,1035920281392979992),(1602,9371981909726180876393),(1604,69823350825001),(1605,454892702778236933),(1607,1035953266741813272),(1608,124809201172684),(1610,33551602663466231138934790),(1611,648584319790686217),(1613,423386197420032007),(1616,2150185501824687082370019671310342),(1621,116004785676310),(1623,3763563672035219521540),(1624,8191286718314249896081),(1625,15504023716),(1626,17614096561584327188230039128256880646),(1628,139103053660280),(1633,122406949266710146742165525),(1637,4685909891719199383577),(1638,8522967767039405907993),(1639,21442154643463),(1640,2068969201561778894187169428160516),(1645,391843407708004377),(1649,3800421122591875735577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2725868 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x261c11f818f15f9 0x332c3f289510606 0x27dc0db883e826f 0x5062aa841f159e) (w 0x6dc0c8c4a913ed 0x20f40a0813683ef 0x7dc41f8493004e 0x52c3e7875d1076)) (q (w 0x1fc09380810182 0x21409081510106 0xd52040c8271032 0x21d43f280c185b2) (w 0x2060418081064e 0x1f3a053c0a70841 0x1b6c41f81219122 0x48c41e89f7104e))) (q (q (w 0x2c02091c48d090e 0x49e4bb888f0482 0x15cc11f80a90841 0x1f3c4138127107e) (w 0x4c09c805700aa 0x23c091892f0e12 0x21403f808102a2 0x13c05340578222)) (q (w 0x16c20880b0809f 0x8e411e8237009e 0x4440098057029a 0x48c497812d0e12) (w 0x20403f808502a2 0x24e2027c819011e 0x13411f4057890e 0x4f409d846f014a)))) (q (q (q (w 0x48441e404d811e 0x134096805b891a 0x209c0fb883f1032 0x20402b89f7083e) (w 0x136027808502a2 0x134384805b125d 0x13c0fb883f104e 0x1fc04281511032)) (q (w 0x12a40a5404d8102 0x48440c404f9766 0x20f4413804f107e 0x7f4087812d091a) (w 0x27dc0488083009a 0x2140a8808100ae 0x1cc47682bc809b 0xa1413780b106d2))) (q (q (w 0x12c07b404f8e12 0x43c13f8145009e 0x2bf43ae404f82a2 0x261c11f818f0f9e) (w 0x104c40c804f03fa 0x24403f8493083e 0x544040805713ee 0x1343f28875010a)) (q (w 0x105c058404f8106 0x434384804b00aa 0x21b40a5814d130e 0x1343f28875009e) (w 0x54402b89f70122 0x20403f80850106 0x162c0ee82bc809b 0x204092836f06d2))))) (q (q (q (q (w 0x1540258083031a 0x20fc3e78a8b0fca 0x39407081af03ee 0x1c24046814b028a) (w 0x47c0a8807f01b2 0x1f941378085009a 0x39441f87cf1516 0x5440a5814503ee)) (q (w 0x3840d7811f010a 0x13406c8709011a 0x2d2440c404b80fe 0x2ecc3f287cf107e) (w 0x1d740d7804b10ea 0x12e041804d01c2 0x122c026c1b713ed 0x20f42eb886f107e))) (q (q (w 0xc641858473035e 0x364094812b05b2 0x12c0a88091011e 0x104c4fb404f821a) (w 0x84423580af07e2 0x51c06c81290256 0x4340258151009e 0x2fc37280aa809f)) (q (w 0x39409f81430eba 0x13e0258151009e 0x13202ac46b0321 0x54402a814b0122) (w 0x304197883f0916 0x54405e87cf0256 0x136027810d0096 0x524235848b13ed)))) (q (q (q (w 0x54408681450122 0x15406c812a80ab 0x4340258151009a 0xfc44fb404d809e) (w 0x2f4209812b08d6 0x96c0a58145015e 0x1343f28951011e 0x13c086804b02a2)) (q (w 0x13406c8128809b 0x12e0258151021a 0x261c132887510d9 0x126c46d831a809b) (w 0x15626688f8809f 0x22b202dc36107a9 0x39c0758b7101f6 0x65c4738a330666))) (q (q (w 0xaa44868aae80ff 0x2062f5889b0ba6 0x21624d823b15f9 0x8ca046c2d10f19) (w 0x8ac2ac819d1382 0xb8c53f40a5866a 0x2c7435d80cf0672 0x10ec1cd890d0da6)) (q (w 0x115418e84590b46 0xad40ce8b310ba6 0x19b2053c27501de 0x8a435840a982d2) (w 0x2ae15a82b3058a 0x21ac15a82291841 0x2d7c44a40af84ea 0x1d8c36b40bd814a)))))) (q (q (q (q (q (w 0xbdc23e85b6817f 0x7432e40c190e2 0xf2c5948c0e81ef 0x44613c8b3281f7) (w 0x262208fc2670989 0xa32090c49d0ab6 0xbd429a81238412 0x234c4a88962824b)) (q (w 0x14fa093c15304ba 0x4ae1f284290e1a 0xcda096c1530ee9 0x69c01b41378dda) (w 0x243445240379046 0x256c17c82e50dfa 0x4e623e85eb0b9e 0x56209dc4730f0d))) (q (q (w 0xf8c241413d987e 0x506013881a827f 0x2d1a0a1c027102d 0x9c40c414587d6) (w 0x282c5728bc0828f 0x64623c88d48293 0x69e34986b5066d 0x20b20fbc0cf16b5)) (q (w 0x2c5a108cc891772 0x2832115c291018e 0xbbc34e42338b4a 0x8ce1198290846f) (w 0x1d22003c007035d 0x8ee25b847d02a6 0xa9a11ec45d11d5 0x265a12dc28301b6)))) (q (q (q (w 0xbac53f425d892a 0x9ce1948bc684cb 0x2e5c07980230cad 0x2bec147829117b2) (w 0x9d43e388e7056a 0x9e613a87ea81e7 0x238c506427f85d6 0x12343ba42858baa)) (q (w 0x23c1a4814a852f 0x263c18c8598811f 0x23e06b810d011e 0x35e3c98bbb0f4d) (w 0x23f2086c477102d 0x32bc22a414b933a 0xb2e2aa8ace8557 0x2abc166c78d10d5))) (q (q (w 0xb560c78aac85a7 0x3f2172c5d70c19 0x2f84306430b818e 0x1a5a186c5d705ea) (w 0x1f1c1dc8a7f0446 0xca448b431184ea 0xd0e18781ae8637 0x1b5a07cc0f90161)) (q (w 0x2afc47e8b170a72 0x168c2f680c901a2 0x2af463787f9068e 0x3262e7827505ee) (w 0x32463783ff1281 0x2fc32e40d185ee 0x3143de849911fa 0x40443f8a4f0036))))) (q (q (q (q (w 0x1e543a680ef17e2 0x1e643d288a90f42 0xd2655e8c14817f 0xaf21a5c59f035d) (w 0x234c4d4830f861e 0x1560a9864500aa 0xe6c43242c18582 0x1ad435c86a90d1a)) (q (w 0x168c48682c10672 0x21a422a80490452 0x1e5412e84591542 0x1e642e7834d0f42) (w 0x2fc3b58a4d0f4e 0x1d32160c7a50f52 0xb04159435d81de 0xb063cc835d10d2))) (q (q (w 0x15425283030641 0x1dac1608493068a 0x129202ac7a9017e 0x12a462f40bf8926) (w 0xc0e46989a88583 0x1e42190c4a91961 0xc3c1b8405580aa 0x26f434d430f86de)) (q (w 0xd862d88a5a86bb 0x1e6a1c4c5470ae9 0x22a43cc405580aa 0xee621d8a80875f) (w 0x1e5446780850f21 0x17ac2e7890d0f42 0x22a43978acf0936 0x22a437e80550f4a)))) (q (q (q (w 0x6ba042c0550f4a 0x2dd444a43d59116 0x1e6449a872f121a 0x82c31387a10f2a) (w 0x1e942e7860b18de 0x178a1f4c0550bd6 0x1e6a1f5c2a9155e 0x267c3cd43e987d2)) (q (w 0x1274257440f80aa 0x1e6c20783e90806 0x17ac03e43e980aa 0x4da207c79b00aa) (w 0xa54271850915fa 0xaa4567872f010a 0x189c1a68799126a 0x1543d285eb0b9e))) (q (q (w 0x1ad438987070e9a 0x11e420786a90d32 0x1e843ca83e908ea 0x2163d283af0f36) (w 0x1e4a09bc8d10d7d 0x3840d743af810a 0xfa62eb893281c3 0x184a141c283035d)) (q (w 0x9c427440f8a72 0x104e27588e48823 0x2eda20bc0cd16a5 0x18b41ac8a0d0402) (w 0x782223c2e70ba6 0x6ba227c1dd0536 0xa840d7417782ee 0xa9615281ae8543))))))) (q (q (q (q (q (q (w 0x6ba151c2a3035d 0xa7c0d742a7854e 0x36e06d81ae853f 0x6ba071c0e3035d) (w 0x17940d7429b8536 0xae615c81ae88cb 0x6ba0bdc17b035d 0xc1c0d742818502)) (q (w 0x5f60be81ae860f 0xaf20c0c181035d 0xa1c15d42bd850e 0x61e14381868577) (w 0x6320c5c2870315 0xa740d7418d850e 0x11be45981ae853b 0x6ba18cc319035d))) (q (q (w 0x259c0d74477922a 0xc9614383248907 0x6ba252c67d035d 0x23840d744c59332) (w 0x132e14385b4898f 0x6ba134c269035d 0x2cac0d743ad875a 0x138e44c81ae899b)) (q (w 0x6ba288cbb1035d 0x28f40d74513916a 0x14f64c781ae8a37 0x6ba2adcbc3035d) (w 0xe4c0d7456f98f2 0x56e0ad81ae8727 0x6ba1d8c2870761 0x21cc0d743f587ea)))) (q (q (q (w 0xc614380308ae7 0x53a2c5c5c5035d 0xa1c1fd414f850e 0x37606e81ae850f) (w 0x6ba19dc33b035d 0x96c0d74037806e 0x7e00f81ae84b7 0x6ba047c08f035d)) (q (w 0x113c0d7410d821a 0xfee10f881a835f 0x59a227c78d01fd 0x1dfc1484167819e) (w 0x32218bc2d9062e 0x34425740c988fa 0x31bc29680c90932 0x32617b87c708fa))) (q (q (w 0x2252068c2d9054d 0xc1c15344af8e06 0xa417d43078502 0x120e24184d88053) (w 0x14211bc2df046d 0xad4149819d003a 0xfc43ef405184ea 0x175c11943f188d6)) (q (w 0x4644f38b968467 0x2bbc19689530cae 0x297422c459983f6 0x6cc590459d9542) (w 0x16722cfc1970367 0x16c607786c50c56 0x22722dac5a91371 0x15544bd45b7840a))))) (q (q (q (q (w 0xac41cf85b48b8b 0x1b5a158c19711b2 0x16d606788fd07c6 0x134a2e5c0271061) (w 0xe361c685450a3a 0x94c04584270041 0x22e10c81868043 0xbac17482971045)) (q (w 0x109e1f6853e852f 0xbac2eb860f141a 0x179603e88948a7f 0x135a030c0610391) (w 0xcf2290c52102fa 0xcf63cc850d07f6 0xfee116823111cd 0x2d741f78169084d))) (q (q (w 0xbcc5a0442783ce 0xc5c41142f385c2 0x5dc19f424b8496 0xae417d83f506d6) (w 0x2f021fac26b0c8a 0x174426488ad028a 0x2820a2c4bb0a12 0x9442a789d30812)) (q (w 0x195c32c86a50da2 0x1b439c871f016a 0x77402e807100e6 0x5140b0816d02de) (w 0x6740cf852307ea 0x12ec56d8877031e 0x1d643e587f30a12 0x15543f0826b036a)))) (q (q (q (w 0x2862b0881b0ad2 0x4b2125c2750495 0xdbc2a0882310e2 0x1d6432283450496) (w 0x4b63e582750ba6 0xae4180817903f9 0x15a40508819025a 0x2863f0826b0ac2)) (q (w 0x16540bcc4230969 0x18ec24982518a46 0x9ac0508817068a 0x92a050c7e10c8a) (w 0xdac0ab8317064a 0x1f2c2e982bd06e2 0x43628e810c8497 0x208c06384750b69))) (q (q (w 0x1ce418b8ac7084a 0x1d643f9881d0496 0xaf41b585d30f32 0x12d4259810d04ea) (w 0x2364322863b0926 0xd143ac87cb0f32 0x43640b86450b2a 0x18ec40b849302f1)) (q (w 0x206a0bcc645068a 0x1e643e58093049a 0x92c0bc810c8497 0x19c0ba410d8eb2) (w 0x1abc3ba87390c3e 0x206409682fb13da 0x2c8407580e70a06 0x15a440d833d032e)))))) (q (q (q (q (q (w 0x92c08685550ac2 0x1fcc3e580a10f32 0x20843ac87e10c8a 0x43623e8c6e8143) (w 0x8f2096c2970fc1 0x35c3b584b30932 0x35e2e787990f36 0x1f620bac5a50c19)) (q (w 0xfa20bcc76f05ee 0xe5211ec2f708fa 0x92e2488c910a86 0x1dd441180c10eb1) (w 0xcc1358186849b 0x14746048615023e 0x10ac083411f8c8a 0x110c0c984cb0706))) (q (q (w 0x2212083c51d071e 0x6dc3b4429781c2 0x11f43a484b50936 0xc063ac8767156a) (w 0x2b1c39c849b0e8d 0xc5e25a81b7126a 0x1d14192cac70f4d 0x40c033872c867b)) (q (w 0xcf406083170ed6 0x11cc22087870186 0x10ac21b84b70602 0x134a18bc4230862) (w 0x97c64888cb0116 0x14741c785e1062e 0xd2a045c42b0862 0x4c00a8b9b0706)))) (q (q (q (w 0xc5e215843104be 0xcf63a48ac70ed5 0xcf423e83250ecd 0x162c06180e115fe) (w 0x12dc239808b062e 0x22e21b8423071e 0x19c24282550f0d 0x1e640ac87390b8e)) (q (w 0x150c01384d30eb2 0x14741c785e10116 0x22e2158431086e 0x61c24d80e10ee9) (w 0x11f43c38033096a 0x1f2a12ac4b708e6 0x30c45682510936 0x5845a884730f0e))) (q (q (w 0x162429b808b02fa 0x1be2128c5850af2 0x17044578775152a 0x9442698c91118a) (w 0x10c4211851d0bc2 0x22c0be838f0856 0xbac180887884a3 0x23a446f43178c06)) (q (w 0x1d4411d8645067e 0x8ee2e783170ea6 0x18ec03d85791715 0xcfc54a83178c8a) (w 0x1dc2192cba90846 0x178419289bf036e 0x21e4061813a864b 0xcf617581f90277))))) (q (q (q (q (w 0x74411d8643064a 0x10ac21884230a3a 0x5842e7838f1752 0x9440c2808b02fa) (w 0x8ee1c7833c83a3 0x1dc209dc13b0519 0x2222192c9bf1226 0xc9219ec645067e)) (q (w 0xcf44df8771090e 0x30411d813b05b2 0x2ea421584310a3a 0x5f40b085cf071e) (w 0x74412881850116 0x30c456875083a3 0x9441bc878684a3 0x5f40b0842303a2))) (q (q (w 0x2a5431a41d18116 0x1dd45f8876e84a3 0x38425b847d0602 0xde430187870186) (w 0x93424d87848603 0x8f425a84930df2 0xc041bc87870186 0x32442bc858504a2)) (q (w 0x16bc46584d70b82 0x108c28e860303a2 0x7461c7842b0862 0x8f624684850495) (w 0x2dec290816b09a5 0x14741c785e10a86 0x29642c2852082d7 0x44c3f781fd0262)))) (q (q (q (w 0x2ecc2388783062e 0x126c42d85fd036e 0x5ac41187671736 0x12dc25a84730926) (w 0x108c28e85e10982 0x2ea40da842b0862 0x22e0e8838f0116 0x5ae22184410325)) (q (w 0x7460b088ad0f99 0x3343c384870eed 0x142125c75b0186 0x22b4579820705c6) (w 0x1f340778a1914fe 0x1d6c41584c10496 0x20c42e781b51636 0x5ac04588170286))) (q (q (w 0x1662126c4310856 0x40400d87bd0946 0x2bec57e80ef17e2 0x16240ee818f0f9a) (w 0x5f428985210fc6 0xef428e838f049a 0x1cec3ad882b0fee 0x2c6c22d8817086e)) (q (w 0x10c4215816b0116 0x40407787cc849b 0xa5c3bb425180ce 0x1cec1288816852f) (w 0x22c3ad879b086e 0x22e218842b02d6 0x94624380d90f0d 0x772045c24d0115)))))))) (q (q (q (q (q (q (q (w 0x1b41df805903a2 0x9443c380df0e4e 0x1f8c135808b090e 0x173c28e824b03f2) (w 0x7461c781431062 0x16940b08a250c19 0x1ddc17b88710c86 0x1d6c28e838f03a2)) (q (w 0x7460a188310b9e 0x1f8c0d78241121d 0x1b41df851300b2 0x1e1c26680db0e4e) (w 0xd1a02cc51d071e 0x11cc22480d181a2 0x20c404585e100b2 0xe3c29085370286))) (q (q (w 0x7440be88cb0b92 0x1660e882970a3a 0x7f46398c070c91 0x146c18382b91796) (w 0x2ea40a185e101c2 0x232c2e0838f0b5e 0x31d20d7c51d02fa 0x92e1e981d180da)) (q (w 0xf343c384cd01b6 0x5f46048b1b035e 0x50c045851d071e 0x17ac17241af80b2) (w 0x1e2a126c8311066 0x1f8c135824d0c8a 0x13043bb82f70262 0x20c440b875b0a3a)))) (q (q (q (w 0xf4a098c1b50286 0x74409880df01b2 0x4c61c7851d0116 0x1f8c13586450b29) (w 0x20cc2b38bb5049b 0x4c43c3847316a2 0x302426b8b1b0a6e 0x20c4045851d071e)) (q (w 0x4c60d780590286 0x14742b3823b0499 0x50c41885cf0116 0x9360988161035e) (w 0x25ec0fe832712b9 0x17042e485550ad6 0x2d4429b84d30b22 0x9ac06c878708e6))) (q (q (w 0x190c16c87e30eee 0x1784419813b0476 0x2ea40a188310b9e 0xf4c0b0875b035e) (w 0xe3c28e808b03a2 0x746126813102fe 0x8ee13586450c29 0x221a126c2eb0275)) (q (w 0xccc077889b160e 0x1554110897b0f9a 0x8ec2c885751066 0x151412687e304d6) (w 0x74458d83df0c32 0x1640d7813102c2 0x1fdc045851d0bc2 0x20c440b875b1056))))) (q (q (q (q (w 0x41c0be40598286 0x1104465838d0ce6 0x14742f080590b8e 0x20a467187cc80b3) (w 0xe340c985630263 0x16f42e384430882 0x1643cd88170bc2 0xe8c09841938eb6)) (q (w 0x151c0c3802d077e 0x1e6c045851d071e 0x6be40b875b00b2 0x17840d78b8d0261) (w 0x1d6c02c879b071e 0x190c3bb41af902e 0x22c1c782870916 0x1d6c02c81431062))) (q (q (w 0x7cc133838883a3 0x121c3c380df030e 0x22c28e86430eee 0x1d6c02c824d0fc6) (w 0x2c6c0a188310326 0x7ce0d7816103a2 0x11b45a886751065 0xcc3c3847308d6)) (q (w 0x2e3404f8537030e 0x6bc0e88b1b03e6 0x17840b0824d0fc6 0x1640a18831071e) (w 0x15dc43141938326 0x32cc09841af8de2 0x1643cd88170326 0x2640fe41318eb6)))) (q (q (q (w 0x159c2548421126e 0x17f41c68b1a8327 0x189441441d18b82 0x22c0c983990746) (w 0x1f3407780590f36 0xada0f9c75b102e 0x2bf42aa84931216 0x20a464081971642)) (q (w 0x1732110c0ef0f36 0xe4c0b583810506 0x12fc30c83b716ee 0x1f340f981d10442) (w 0x205c3ad851d0bc2 0x135a0e8c13100b2 0x7120c0c5470302 0x3bc0cb8625183a))) (q (q (w 0x5843e688291902 0x22c0e885af0bce 0x1d6c02c879b102e 0xe3c28e81310302) (w 0x11cc30e878683a3 0x16f4269853716a2 0x14741c785e10b76 0x20c40e88833102e)) (q (w 0x167a0f9c75b0286 0x3bc3cd88291902 0x1c9c0d68baa8443 0x1e1c30080db03fa) (w 0x5ac5a8847302b6 0x158c1c985371636 0x12fc6598619171a 0x20cc0f987cd0442)))))) (q (q (q (q (q (w 0x164098818103a2 0x1d6c40b81431062 0x16628e838f0bc2 0x221c45384eb119d) (w 0x11d457e88f5144e 0x2cd45a8833508f2 0x4c6077849b0f8e 0x14dc09881d90f4d)) (q (w 0xf0a0adc49b0a86 0x1f1c0cb89550406 0x7460af88ce835b 0x32c3b087c7035a) (w 0xa4c07041d98936 0xab421c87870186 0x32cc2ce804f02c2 0x2b3c0ec8c830a1a))) (q (q (w 0x1d2429a872f0552 0x11cc23e847908ea 0x1d843a685cf16a2 0x147424d815b0ece) (w 0x13e2a1853700b2 0x1e1c06188ad01c1 0x233c0b083fd02d6 0x1f1c28e84c114e6)) (q (w 0x14340d6415b903a 0x2624154833502b6 0x18ac15841ad8196 0x76646c839f09ea) (w 0x9542de856302d5 0x130440d8a73097e 0x151c2a280590a3a 0x7620f9c5431046)))) (q (q (q (w 0x1acc36681f30a1a 0x14d40d684ad093a 0x11f423c84750eea 0x208c3cc8b5108e6) (w 0x1f1c027881d0eb2 0x150c2a2853700b2 0x226c1f780bc809f 0x11e42f587c704ea)) (q (w 0x11ba05ecb5108ea 0xb4416941ad81c2 0x7663e3849d0d66 0xfac4c4812102b5) (w 0x6b444d80bd03b2 0x11d43ba853505b2 0x2d44239847d08f2 0x1f1c40e87591046))) (q (q (w 0x150c2a2853700b2 0xe9c1df4121809e 0x32cc28a81d30e4a 0xb643af8369125e) (w 0x21d40a98535017a 0x1d4c3a4826b0676 0x4c4239847d0ec2 0x22c28e838f16a2)) (q (w 0x224402785470a6e 0x211a027c0590242 0x2bf447a888709d6 0x13c3b380ef153e) (w 0x14742a181210936 0xeac247404f80b2 0x126c0778afd11ea 0x208c18f812c817b))))) (q (q (q (q (w 0x4c606780bc8243 0x6d409080270ece 0x206c59189c482b7 0x9d43e380cf017a) (w 0x2d7c48683ea835b 0x1d643af849b0876 0x27442d680b9035a 0x56c2f5889b16ba)) (q (w 0x30c3c3828f08e6 0x14842e98275115a 0x1643e3808b036a 0x134c25c85c7171a) (w 0x13c26b81610bc2 0x1d6205cc51d071e 0x65c1b9415b9256 0x23d405e8c9b110e))) (q (q (w 0x6b624d80ef15fa 0x1e6440d850d00fd 0x33c06381ad103a 0x30c3c3847302b6) (w 0x1643e38275115a 0x178426985c7171a 0xe3c02784d702c2 0x13ca03fc0b90a3a)) (q (w 0x56e0cb81c5183a 0x6b63cc881b0a1a 0x74e077850d0b3d 0x97444381951929) (w 0x17ac550890d11ea 0x74c42088470b9e 0x1e4a0ecc0ef0936 0x9c0ec80851996)))) (q (q (q (w 0x11cc0708b0883b3 0x224409c86e70e92 0x7643b387610b9e 0x1fc0d680270936) (w 0x135c25c81610172 0x178402784d3171a 0x164045851d071e 0x320c0ad404f8f8e)) (q (w 0x309a03fc74d0ebe 0x2bec15a80650b56 0x7d205cc0ef038a 0x183c30582c50416) (w 0x16fc47e8b2908f2 0xefc1cc845915de 0x3bc3e3805d00ca 0x65608081950b9e))) (q (q (w 0x56c42088470172 0x164045851d071e 0x2bba05cc0ef004e 0x14044a9831d0b66) (w 0x6c1cb85cf11d6 0x1e9c3c980fd135e 0x97405c80850f3e 0x3bc01387c700b2)) (q (w 0xe3c28e808b00fe 0x16cc47588088173 0xac28087bd0932 0x1e4c07e801b0202) (w 0x173c3e380850f3e 0x3bc01383b304ba 0x6f4487811c8057 0x318c00d81010382))))))) (q (q (q (q (q (q (w 0x47607787c701fa 0x55418786150051 0x1f9c32286af04de 0x19b40c08bb3023a) (w 0x12c428688410e7e 0x2e41d98c850056 0x14741c7807f01de 0x13c3e380590116)) (q (w 0xb1c423402b804e 0xad412e84e90dc6 0x166c2d480ef14a2 0x1fe29585a70b42) (w 0x11e423a8af10a5d 0x76c305860d0386 0x320c3b3819710ba 0x14dc03f874d0ebe))) (q (q (w 0x14ac25c8abf09a6 0x16a42cd85a10b4e 0x14741c785e10056 0xae01387c700b2) (w 0x1c4c3a98a7d0d25 0x8042ca855f0c8a 0x1740e382411212 0xe641cd8555077e)) (q (w 0x65c2e789b909de 0x1da43af8c830ece 0x294203fc7610e9a 0x2bf415a85ab0b66) (w 0x22c44c040b981de 0x6543d482c11766 0x1e8208ec0b901de 0x2e408e8841032e)))) (q (q (q (w 0x211c519801e823b 0x3bc08e87a70376 0x12e429b854700fe 0x302446584d70b82) (w 0xe3c01581610b5e 0x13c02c808b0a3a 0x138c2e6401f804e 0x2ad421685e908d6)) (q (w 0x2e41a0860b0ea6 0x8d411c84731006 0xd7c0b5885f031e 0xedc5bb821f0bce) (w 0x61429b85cf14be 0x2e3404f867702c2 0x7c25f8cb30c32 0x22c28e838f0bc2))) (q (q (w 0x8f200fc027009e 0x1904533858d083e 0xe3c2a18773112e 0x5840d6402b8a3a) (w 0x134c5c684d70972 0x22c28e838f0bc2 0x16ec017407f803e 0x1945a082b4805f)) (q (w 0x7142d489090492 0x232c0b081ad0386 0x5642b384a9005e 0x14344608775036e) (w 0x14741c7881b032e 0x29f42a2879911b2 0x151c5d985cf0a6e 0x22c015882300fe))))) (q (q (q (q (w 0x2094050881d0eb2 0x19600f87c7009e 0x179c2b088f102b1 0x2ecc03284bf14be) (w 0x209403f85450a8e 0x7e027851d003e 0x1960b0850102f9 0x159c03fc4a9005d)) (q (w 0x17040d78159013f 0x16bc60488cb09ae 0xac4118bb300ca 0x22c28e88250142) (w 0xe3c00f8ba9009e 0x7c5d48bb28173 0x324204fc09f071e 0x302426b809f035e))) (q (q (w 0x2ecc2e085bb0a3a 0x27e1c7801f1752 0x58414780650691 0x4760be85d304ea) (w 0x257417383030fdd 0x4744238035015e 0xa3c5b382d90586 0x31c067892310d6)) (q (w 0x17043e388ad019a 0x174c0b084bf0b92 0xd6077817d04ea 0x1d4c3a4826b1351) (w 0xd43b380650192 0x58414782d9036a 0x11cc0be85d304ea 0x5f445680c31612)))) (q (q (q (w 0x1645d9809f02c2 0x7c1c78ba9009e 0x115201ac0b9004e 0x182c2d185bf0b66) (w 0x1da407785cf0116 0xe3c0c284d70a6e 0x9c027885b0a3a 0xbd4028409f8172)) (q (w 0x38407f8a7f07de 0x11f458487850186 0x3bc29b809f08e6 0x21243b484d70b9e) (w 0xd40c2885b10a6 0x14741c784c1097e 0x7c0da804f00b2 0x41a01ac0b9004e))) (q (q (w 0x176c50840518882 0x211c4e2819f05ce 0x1e1c2398b67023a 0x8a4161818f06be) (w 0x33c5988923051e 0x1f1c45680c3018e 0x13c0c28161004e 0x5f402882750ba6)) (q (w 0x7c339851d1196 0x3bc2f08035071a 0x121c3fe409f8172 0x30c13586450f0e) (w 0x32445687530e92 0x14404f876700ca 0x19cc0b0818502fa 0x9c01a88cb071a)))))) (q (q (q (q (q (w 0x13c00f81b50172 0x7e02c851d0bc2 0x16442aa8acf0f95 0xd61358b510a6e) (w 0x1f6c01a892b1045 0x7c02c808b0a3a 0xb644f68178806b 0x1f64322826b068e)) (q (w 0xd432285970a6e 0x11cc00f808b0a3a 0x150c18f403584d6 0xd6045851d006a) (w 0x584090877f0519 0x150c5bd8027091a 0x22c28e838f0c06 0x1f6412687c4809f))) (q (q (w 0x147426b816100cb 0x13c1c78445003e 0x2ed43e2409f806a 0x13c04f85370fb2) (w 0xd6239801f006a 0x2ecc5cc85670c7d 0x1dbc3ed84871862 0x1f643a880c116a2)) (q (w 0x170429b854708e6 0x30245bd88cb09ae 0x16428e838f0b5e 0x24342f1404f803e) (w 0x614234849b0bd6 0x4a432283fd020a 0x54c2828b9905b2 0x1dbc245848710f2)))) (q (q (q (w 0x9c3ec80650182 0x1f1c3e58751057a 0xd402781610062 0x11cc00f80590ba6) (w 0x1f6a018c449088a 0x7c02c87cb1256 0xb641a3403588e6 0x121c6038c90809f)) (q (w 0x1962e0853d0916 0xa9c151817d057d 0x1254271861105b2 0x12cc25b84930932) (w 0x173c3e387c51766 0xb5c0898490813f 0x7f417d853d071a 0x138c5d785b90b76))) (q (q (w 0x14740c085e100f6 0x1dba05cc645071e 0x124c618887f0916 0x1f6404f833f0172) (w 0x11243e5808b0056 0x178402c801f08e6 0xe3c28e80310302 0x15ec1b54031806a)) (q (w 0xbec26980358536 0x18ec5d785bb0b5e 0x1f14322833f00f6 0x125424d88eb0fb6) (w 0x1dbc43f84930932 0x173c3e385e101c2 0x27e01387d90302 0x1f6c0e28413159d))))) (q (q (q (q (w 0xefc0c9850d00ba 0x158c1d287910fa2 0x5ac1c1816102fa 0xe4c2de84390886) (w 0x2c243c388cb071a 0xe3c2f08181013e 0x1f64018808b0a3a 0x16400f87cb004e)) (q (w 0x1f6c5d98418813f 0xefc1cc841b11ca 0x5ac0288547005a 0x134c1c685bd0872) (w 0x178458487871196 0xc4045851d071e 0x27c02c801f0f96 0x53408f8c30820b))) (q (q (w 0xefc43a80531192 0x214072805d1752 0x1cc456380fd0206 0x1c843e281531222) (w 0x30c06f80d903f2 0x27c060876f020a 0x1d4401387d90b9e 0x22c28e838f0f96)) (q (w 0x1c9200fc01f00b2 0x32d425a408b8206 0x26ac081815f07c6 0x216204fc49b063a) (w 0x37e44880d99766 0x20bc06f88750fd9 0x1f5c1c7851d0302 0x144a06fc01f1042)))) (q (q (q (w 0x55c0f640e580da 0xefc02980ad0162 0x12c43a1826f00d6 0x20843b280e50f4a) (w 0x3428e838f09ae 0x120a029c01f0fae 0x4a056c5e1123e 0x2b415f824b035e)) (q (w 0x14c3f6889110b2 0x343eb80ef01be 0x208441787650022 0x135c60485af003e) (w 0x147446585c1071e 0x2034027825a8023 0x342027c5c70696 0x17242f0804f01c6))) (q (q (w 0x441a584d70a6e 0x171c1c7801f105e 0x2162008c51d1196 0x22bc42c404f9256) (w 0x20842d780df0c6e 0x16142bc84230b82 0x4400f882f09ae 0x461c7851d1196)) (q (w 0x362029c49b10fd 0x18fa056c327166a 0xe342de85c317ea 0x14f458487870ad2) (w 0x11cc23e878101c2 0x14740c080ad0bc2 0x1f5c4488859071e 0x34600f882f1042))))))))) (q (q (q (q (q (q (q (q (w 0x8fc21083a50361 0x156c52f80990b0e 0x134c1c68bf50fbe 0x15a40db80ad0bc2) (w 0x604008817d0a7a 0x224442c838f0a3a 0x7c41788210fae 0x16ec0328b088133)) (q (w 0x14740c080e10132 0x1f5c4488859071e 0x19600f882f1042 0x1741df83991441) (w 0x3bc25f88450202 0x26410a84d28133 0x344032878105e2 0x5f43d287650bc2))) (q (q (w 0xe3c28e87d70022 0xd2032c01f1042 0x18ec269878705f6 0x19142dd85bd175e) (w 0x126c42c80b900f6 0x2b430185e10926 0xe3c28e81810022 0xd600f882f1042)) (q (w 0x12cc2398cab0f0d 0x21fc3c080e101de 0x1f5c03287ed006a 0x7c3b2882f1042) (w 0x10dc4808742806b 0x440be87a5006a 0x1d9441087d701de 0xa743114011803e)))) (q (q (q (w 0x13a01ac5e10f0e 0xae65c842b0056 0x17042e3803508e6 0x215c2a18b7b09a6) (w 0x14741c785e10022 0x4600f8821105e 0x7c410802b105d 0x14dc5da402b88e6)) (q (w 0x18dc2358c04806b 0x13c19f864500f6 0x17042a380350fda 0x16bc60488cb09ae) (w 0x2084417851d071e 0x7c015885708e6 0x11cc02740358022 0xc9c59887d6809f))) (q (q (w 0x16ec2e083f10c72 0x83c26985970f16 0x19141c785e10a8e 0x20840088035009e) (w 0x147400f8765105e 0x26666d87d680cb 0x40a056c4870f02 0x18543d2826f192e)) (q (w 0x1e0424880cd0476 0x246431d40b98c8a 0x2e424587df0ace 0x1914032833f015a) (w 0x20844178765009e 0x7c01584730022 0x1fb41758878809f 0x215c01a8161009e))))) (q (q (q (q (w 0x4400f84730056 0x2c241c6816a8057 0xac1c785e10f0e 0x12d43b18b28806b) (w 0x171c144860c809f 0x1784147813b0b4a 0x442eb851d071e 0x7c3f6801105d6)) (q (w 0x150c06a84d280cb 0xe3c2f0806510ae 0xac008801f0a3a 0x191c5f2406582c2) (w 0x8bc3eb40ad8436 0x1443c380c30bae 0x2b442b81610c2a 0x7c2f0851d0056))) (q (q (w 0x9ac0bf838f0022 0x2fbc382405180ca 0xe3404340b984d6 0x21e087812f165a) (w 0x8fc2be86ef077d 0xd8c04381fd012a 0x54c48880b90396 0x203456f8b35064e)) (q (w 0x126c43f87810dd6 0x9ac028864510b2 0x20bc0da8ba902fe 0x19405688571042) (w 0x17841c7851d0056 0x2fc43eb4051803e 0x132c3c380c3010f 0x147401588210eca)))) (q (q (q (w 0x7c0288011071e 0x1ec47288588023 0x158c1df83990112 0xd42de84390856) (w 0x60c01687871612 0x194008800d0066 0x2084417851d071e 0x8ca006c02b003e)) (q (w 0x21c3b2401185d6 0x30c00f802d9042 0x147400688cb1612 0xf6a006c02b071e) (w 0x177a015c839018a 0x221a019c3db18c6 0x35c3d240358936 0x11f43c987950f4e))) (q (q (w 0x4e2028c1170f4e 0x126c3cd40658936 0x24aa03dc8a90552 0x1e7420e879b0322) (w 0x17ac2e78795001a 0x1ee03d832b1152 0x1ec4548acf0f35 0x21e09b835480f7)) (q (w 0x1af422a80ef066d 0x226467888d0876 0x1e4c495807b0c79 0x1e543d088a7010a) (w 0x126c486872f159e 0x22a42e785eb0f36 0x1e8403d81d0810b 0x24343978acf0f2a)))))) (q (q (q (q (q (w 0x22a42e785eb0936 0x214472843b075e 0x3bc3c8407b8f36 0x12d41ff8459010b) (w 0x196204ac79b0932 0x116400d8101007e 0xf8c23a83cb010a 0x1e543d0831d0966)) (q (w 0x2b604a879b1152 0x1a205cc5310f21 0x2e5c44a86650ec6 0x2ca4330806881a3) (w 0x344441800908f2 0x1e4410e83e10bea 0x1e8400d81010172 0x14445485cf0f2a))) (q (q (w 0x1ec02a8793004e 0x1e6c0568495012a 0x1463cc874d010a 0x11d4102866b0bc9) (w 0x28345f1835908f2 0x173c2f582eb10de 0x1ee24b8b6480ab 0x1e92042c48b1321)) (q (w 0x12458c405180a2 0x2b616d88bc812b 0x239a05cc20111bd 0x21aa068c3350336) (w 0x153a022c8e7008a 0x35636587130abe 0x105206bc20b0de5 0x21944358689065a)))) (q (q (q (w 0x1613a8005016e 0x36619a8c0311cd 0x100c2ab84a10819 0x137c00f8c8e81bf) (w 0x39c075864a803f 0xcd444d8a6a81cb 0x8dc4ee87dc820b 0x1ec36983cb010e)) (q (w 0x209203dc5eb0ec6 0x78c02840878142 0x41e1a1829e8143 0x316c1348a450a79) (w 0xbdc23e8346821f 0x4760ef80508227 0x2c6a08fc8c300a1 0x24c1f988031512))) (q (q (w 0x179c1a286370bfa 0x48628b86450ac2 0x4a619683291681 0x13f41cc818f06cd) (w 0xb52097c0ef09f6 0xc9c0fd82b70732 0x1584077812f005e 0x5a414241378bce)) (q (w 0x4ee20586508273 0x5362d286530d0e 0xd5420b82250f61 0x40c07e83590076) (w 0x56606682e90ba6 0x21ac0228023012d 0x14e410682ec812f 0x164417415b8b9e))))) (q (q (q (q (w 0x9c3e54059904e 0x2ca401583ca82d7 0x5e622e8b648057 0xf4c1ec80270fbd) (w 0x5f638f8717079e 0x96a0bfc52300a1 0x14b40a7418188ca 0x60e0aa8910829f)) (q (w 0x2d7201cc52d0071 0x149c4af41938bae 0x66e2e88552832b 0x13c20d6c529119d) (w 0xddc57341af8a4e 0x961bb80248377 0xa2026c1530099 0x142442140298686))) (q (q (w 0x3ce2ec80f2837b 0x1da0e0c5eb17c5 0xe6c06f40778baa 0x16e1b1805a81bf) (w 0x1420e1c4bb07a1 0x98c02841c584c2 0x5de0bb805083a3 0x1420ecc26b00a1)) (q (w 0x146402841db8a3e 0x78e15c805083bf 0x1420f6c26d00a1 0x95c02841f384b2) (w 0x1ce039805083f3 0x142036c06d00a1 0x6a4028417b82f6 0x6ae0d580508353)))) (q (q (q (w 0x142038c07100a1 0x73402841cb8396 0x7860f08050839b 0x6c2028c1dd00a1) (w 0x6d40c441b1836a 0x61e0da81868313 0xafa0c5c1b50315 0x6d415e41dd836a)) (q (w 0x7ee073830a836b 0x13642698219030d 0x5fc0398a34840b 0x8562ac86f4841f) (w 0x8660ed85e109b1 0x12ba10dc5e71405 0x86c39185090bee 0x131c22680310e12))) (q (q (w 0x12dc24c849511d6 0xdd435380090966 0x173c1c083850e02 0x5f41c1834b08ca) (w 0xc6406872706fe 0x2a10ec00d0e11 0xd641aa824704ee 0x7fc1078737085a)) (q (w 0x1404006818d0316 0xe040b0837f0e02 0x20340be82eb0c4e 0x636287821c8317) (w 0xe142b0838109f5 0x182426441ff8e3a 0x175c149828d0b52 0x7fe0ef81fe843f))))))) (q (q (q (q (q (q (w 0x8860be8a7f0e41 0x1c7c39283270895 0x61c2c184da845f 0x61e0ec8267040a) (w 0x8ce1b786f70b25 0x76439b80670115 0xfa416c836f048a 0x8bc060801702a6)) (q (w 0x268a045c17d0e4a 0x9040ec8737031a 0xb64145836f048a 0x8bc060801702a6) (w 0x1c9c045817d0e4a 0x8d62f084da845f 0x2cc40578ba11245 0xf5c39080af81de))) (q (q (w 0x14dc10482350e12 0xd1c0b085a30bde 0x31c117887918de 0x1c041ba808b019e) (w 0x5f4392838506fe 0x163a045c7270e3e 0x764322817f174a 0x1c9406080170a6e)) (q (w 0x8260b4872702fa 0x1c842d180c7015d 0x26a416c860d0442 0x5bc0ec820907de) (w 0x5c2eb816d02d2 0xdd438087250182 0x874393871f02fa 0x143c0ec89a8815f)))) (q (q (q (w 0x5f4110821f05b2 0xb6446f87208413 0x5f42eb81d91352 0x17e42d5897c843b) (w 0x184503421f851e 0x18244d484cf0482 0x8740c6821f05b2 0x343848209018e)) (q (w 0x19140458479015e 0x1c9406080170bae 0x186393871f02fa 0x1ad419b82231159) (w 0x1aea045c6970d26 0xcdc06785ab178a 0x22c44d8125061a 0xaa418e872f031a))) (q (q (w 0x18438e85eb0936 0xdd438087250e22 0x1c9c38f817d0326 0x3b4434830c8117) (w 0xcdc35a85db0d26 0x1cbc2f580cf017a 0x69a057c49b0552 0x2bc4568209824a)) (q (w 0xaa439781930116 0x1c44030871d0936 0x5f4392871f0e4e 0x1c82045c3750e02) (w 0x864384816f017a 0x18438e838506fe 0x58439287270e3e 0x16042bf8232815f))))) (q (q (q (q (w 0x17841028235030e 0x58405781690e12 0x155419381530116 0x1c7424d8acf0552) (w 0xdfc060801700c2 0x1c94393817d070a 0x5e40687110e3e 0x23f439a84270769)) (q (w 0x1c3c3e480c70cae 0x175c0198c6316c6 0x11e407d403385d6 0x196435083b504a6) (w 0x33c06385db11fa 0x175c17581791942 0x7fa030c8ef044a 0x70c391808b8bce))) (q (q (w 0xcc10c870900c2 0x62c4778447044a 0x203402a88f30e3a 0x5f43808375002e) (w 0x1c94393838506fe 0x277405d40178e3e 0x9ec116814c815f 0x237205dc2b3056e)) (q (w 0x3ee25b840108ba 0x1c9a045c08b0e39 0x1c84392871f153e 0x1424391808b029b) (w 0x5e64068507031a 0x53604581df0299 0x40a0c3c1bb16b1 0x1c9400b88a3003a)))) (q (q (q (w 0x2f040a48af48317 0x1b040c380010316 0xdd436986990d0a 0x12ec0cd80170e02) (w 0x1c8c06f85eb02b6 0x5f42e78179029a 0x6392880d0e3e 0xaa418e80ef0591)) (q (w 0x127c2d6855908aa 0x66c000843b1292 0x12ec00b87010bd6 0x1c940bc814d0e46) (w 0x203438f817d0b9e 0x3bc12e87268003 0x61e392871f0e42 0x9f4528815b11f5))) (q (q (w 0x61c38085a50b56 0x20340be814d0e46 0x62e392871f01de 0x2fc43b180251155) (w 0xe6c10787370e4e 0xdfc38083750732 0x6741388187002e 0x1c8c077818b056a)) (q (w 0x173c3928179029a 0x62e406871f02fa 0x102c0ad88cd0379 0x62c4a385bf08b2) (w 0x61c380837501de 0x5e40a687230002 0x203438f817d0e4a 0xc601887108003)))))) (q (q (q (q (q (w 0xada000c0010e41 0x65c2818b451586 0x145c097414d81de 0x53439185610bce) (w 0x1c9438f8001070a 0x4bc3228030825f 0x222018c71f002e 0x23d448680cb080e)) (q (w 0x224459a872f159e 0x2ea097c5eb0936 0x17ac1978687100a 0x74c66687228177) (w 0x203438f80310e3a 0x16c20a6c7250002 0x1c8c392871f0a2e 0x11fc06b89cc82b7))) (q (q (w 0x14e41068b510a6a 0x275a06bc5eb0b9e 0x14ec35181650d82 0x128406b8b070d32) (w 0xccc0ad89491312 0x74c05d814d066a 0x1c8407780310e3a 0x1c041ba81790002)) (q (w 0x1c7c0be85cf002e 0x343848725101a 0x1de4025873c8003 0xc60f18036802f) (w 0x28201bcadb1079 0xa4a025c1d902fe 0x35e06780ff003a 0x5620a6c465054d)))) (q (q (q (w 0x4d606682e9026a 0x7f20acc1e306d5 0x41a0adc1d103e6 0x13a4491410781c2) (w 0x5e62d380ef14a2 0x5ca0bec0270ecd 0x9dc0c982910046 0x61e340869305c6)) (q (w 0xfe01f804701fd 0x13fa023c1210fc5 0x282090c3a70356 0x5a410f418b83a2) (w 0x6ee287865a831b 0x22f20e8c6931421 0x101422a41ff85c6 0x1f542a4420588ae))) (q (q (w 0x255431788771312 0xc22106c5eb0976 0x1584090420f8936 0x34370421982fe) (w 0x77c0d48baa843b 0x21dc04d81bc843f 0x3c000409b92e6 0x1c2a007c0150026)) (q (w 0x1d2009c1730d06 0x117c42a401596a6 0x4e009853e80eb 0x3f20b9c091001d) (w 0x6f63e3808d811a 0x460ff81950021 0x2c2f780130325 0x94c3b18011019e))))) (q (q (q (q (w 0xd5411281870d42 0xbac22385d306b2 0x4e4f3865c8023 0x12ec0e1839f1565) (w 0x62e0bb818a830f 0x14657d818f00a1 0x65607e8c290205 0x29641f984a7001d)) (q (w 0x1e2c17d83230ad2 0x8861a181150c8a 0x22e03680710115 0x54404181c50165) (w 0x7cc0d481e08107 0xc6c33840b383be 0x1401180d3012e 0x1a2c5ee88fc800b))) (q (q (w 0xd5c4408354812f 0x6e60dc88ac81a7 0xadc15a827b03a1 0x3c40ea81c6838b) (w 0x8a40d240f1855e 0x6960b4865b0392 0x2de13e80b70569 0x71e637820b0c15)) (q (w 0x1a5a0e4c2e313b1 0xbac18841d5889e 0xca0f9c32d0652 0x126460740338486) (w 0x1a5c078825d0da6 0x1d8c16f832d172e 0x185c127893f14f6 0xd64223803281e3)))) (q (q (q (w 0x82e233800e8067 0x9d44da801501f9 0x8be242800e802b 0xbc443f847d01f5) (w 0x1fe416d801481f7 0x3043b7401585a2 0x174c07d42338f9a 0x8ce1198750846b)) (q (w 0x992086c2f70219 0x1d4c2808235000a 0x8d63c68922800b 0x181c017821f0c99) (w 0x6bc1f7402f8ac2 0x7cc13f41af83ce 0x87e0ef89da83e7 0x8e645686b10ff1))) (q (q (w 0x1ee335807b015d 0x54421a81730161 0x3a058c1ed015f 0x10d40578173885e) (w 0xfec319423b83da 0x11462e423d866a 0x84c2e9832f04f2 0xa446178292847f)) (q (w 0x8ee0a8823a8487 0x13dc51b80b10e85 0x122c243800e8163 0xb8c17a8696848f) (w 0x2c92125c78d0493 0x126c417424d84ea 0xaa443381a684a3 0x9d460c4253893e)))))))) (q (q (q (q (q (q (w 0x4444e2425581de 0x26604c882084af 0x227c47f82cb10b1 0x215c410836f0626) (w 0x21640988bf084b3 0x1d943eb88210c8a 0xd1459a885884b7 0x215c12d8259064e)) (q (w 0x2643c085fb02a6 0x5fc3b28821001a 0x3bc51987ed03b2 0x211441087650fae) (w 0xc9c59a4259905e 0x16c4e5836f10b2 0x16e0a988570a0a 0x96e3228a9f10b1))) (q (q (w 0x3428b81d900b6 0xec43eb8cdb0f02 0x141202dc8210eca 0x1e0402d81b504b6) (w 0x145c3b287d719b6 0x1fb412c882f1042 0x96643083ca80b7 0x208212dcbf50c35)) (q (w 0x2643b2426184a2 0x186c42c40998f02 0x215c2ee848d04a2 0x103a128c4931042) (w 0x99e1e5826388f2 0x212c40581010776 0x126424a82eb0bae 0x16c006883b1042)))) (q (q (q (w 0xb4067809904a2 0x177c133426b8eca 0x2ba02fc5d700be 0x17402f874311ee) (w 0x20ec27b802d04d6 0x125424c800d036e 0x1d94410884b1016 0x16c04c825105d6)) (q (w 0x2be417826110b2 0x1f5a128c0630cad 0x16c42c88211996 0x96a130c82f0eca) (w 0x2642ee848d0ee6 0x86c422425b84c2 0xe2c1cc839b1612 0x86e1fe87df08b2))) (q (q (w 0x11cc10d805f0201 0x30c425880b0966 0x20ec41080af16ca 0x96c42b82eb001a) (w 0xb40db80b100b6 0x17e04c82610eca 0x202c3ef83fd04b1 0x303c1e5421b9096)) (q (w 0x17c1dd821b07be 0x33c425880b0162 0x215c41080af16ca 0x1d9401681b704b6) (w 0x1f5a016c2610132 0xb40b485d911be 0x215c175800d1076 0xb6417805b04b6))))) (q (q (q (q (w 0x272c40a8247024d 0x22542f7867880b7 0x26609f84b280bf 0x2c72057c4750391) (w 0x3bc47a80d704ba 0x2c624d831d04ea 0x1c6038806d0001 0x49e4c1828b068d)) (q (w 0x1f2209fc49b0ac9 0xa6446f41c18382 0x1d7210dc2750522 0x4c450c4259801a) (w 0x68c5784131805a 0x193c17e868903d6 0x2ac07280e70d5a 0x8d2072c2070f8e))) (q (q (w 0x8d63e386970a66 0x21ac084878d0cf5 0x32c19982cf092e 0x237c01187c70be6) (w 0x9d414880c7019a 0xc44011c02d0ba6 0x5060a088468213 0x96e3c180270ee9)) (q (w 0x9864118a4d0fc1 0x2af434b81d10599 0x9d401685d30392 0x2a2c073823e83a3) (w 0x7fc0ea423f805a 0x13ba0eac02d0ba6 0xa4204ac4ed012a 0x5d601685d302ea)))) (q (q (q (w 0x25ea09ac1350059 0x4ee0d382a90276 0x4ca098c1310fb1 0xb42e985270a56) (w 0x118c1e483148267 0x2b2426142678db2 0xbd429d853484d7 0x1acc14a426d805a)) (q (w 0x7fc09d42798e2a 0x9ee01685d3024a 0x9fe2948acf1055 0x174c1f784e10391) (w 0x174c0f94285805a 0x191428241f3805a 0xb40da87c50466 0x22e45ab8906850f))) (q (q (w 0xb8c0114289933a 0xa3e13a89ac851b 0x72423a826b035d 0x174c13b819307de) (w 0x5ac3ec41af805a 0x22b405587f882d7 0x2ae016827501de 0x5d2135c3310fdd)) (q (w 0x2b2091c2f50246 0x2a1a056c02d0ba6 0xb9c01685d30172 0x8b4114897a8173) (w 0x17ac01689dd0376 0x6ee244822e82eb 0x1a3c1ee86d5120d 0x239c02281a30d12)))))) (q (q (q (w 0xccc0118497133a 0x68e01685d30196 0x295c64582f30ff1 0x8b613a802d019a) (w 0x2ba4121804501c9 0xb42e988ad0ff2 0x114585422f84ea 0xb84148404591ce)) (q (w 0xa4601685d304ee 0x295c01dc03b0205 0xec07e4295819a 0x2ba40a586b28077) (w 0x9d411e833501a2 0x40c168865c8297 0x52c3108297805a 0x334116829503f6))) (q (q (w 0x342fd88350ef6 0x52e42387e70fa2 0xa5416881fb09b9 0x22b413a822d0522) (w 0x68c11c41fb805a 0x68e01681fb045e 0x42c23d80790235 0x6f414b867b0d66)) (q (w 0x5bc40c4079805a 0x17c44ce807901ca 0x36411e833501a2 0x58426a81a303d6) (w 0xb413a88ad0ff2 0xf3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9798992004),(2,2141041700349123915053087196774154470141788184),(3,8412152194057900466201),(4,563013731270271021),(5,38085074311363111413989420),(6,229),(7,14631420108),(8,171523084570021160452959997526519249698841),(9,1338799984181665028756208254763012),(10,2454434036462455739974542835261460),(11,1026901535856230416),(13,1677901829),(15,66527500754968),(16,3390080791251400998552736499807782448725540869),(17,38386973711363192876605465),(18,3911115110478942609429),(19,16979533911),(20,7674764375102713897012),(21,144295842390978568464424461939687890853913),(22,983093),(23,77078097838970447452274728),(24,9298028276055538040872),(25,20771641868170937266583504091796021273),(26,572017632325853206),(27,76170738909532131192266790),(28,4575346525265165926444),(29,1677885447),(31,39034340671495),(32,572008834085085206),(33,2576165633193566998331438053785625),(34,2068969206398035638029838276771844),(35,140203235475520),(37,869295894159228968),(38,8191223660772439761038),(39,980486293957030775506220892177),(40,574457377015624084795383152659),(41,572025878663061533),(42,314474553374939047715043549237),(43,986391683225854100),(44,819296),(45,9408708775684785545364),(47,1393954483540653822527502854918244633885900829),(48,11419163618633396061733883742707852907070575812614),(50,38388007003771790749614109),(54,9195020328),(56,9799016488),(57,9731907624),(58,522471439086608434),(59,309516445619338729477898477585),(60,12706270033346412232881053602578553771809125467962619132583956),(61,1416267481563336408473866369136863974030409768),(62,69827176439887),(63,1148548762098589886),(64,172884214037704913400008563384017880539189),(65,7674624743720103247912),(66,7564011834922329342097),(67,8456421440),(68,95042822815491960840291923270454037870851494013943833),(69,1040411787466358824),(70,119990352006085598834270228),(71,77077212075463598836686900),(73,140203236270257),(74,18279035134983241956529536283118501928),(75,982955222011022847953982242820),(76,307041169856085833995996643356),(77,20937795367649191050651043086161362988),(78,8486529200182671515712),(79,2576128492271751800836682479206406),(80,8560118009300698333224),(81,35062686146509020650971141),(82,572013781216280623),(83,11510719355270048594807108448332263868180971560985),(84,20771641868175168506907115448537653270),(85,2515281260437633640774475589034004),(86,35738087759892),(87,4612208489316584218677),(88,21103847455073984823533015195330191385),(89,1040432680737505320),(91,30239120072723),(92,571992890495377453),(93,38388006918205595376345110),(94,38386973832958182785490948),(95,1148553157862989919),(96,4612231007312170688537),(100,309521583406448604964677025821),(101,69825297080375),(104,571987392802971655),(105,14905446628856108064809),(106,970583075800442688314964295726),(107,4279883343370335207429),(108,572024226576769071),(109,10000425012),(110,59243416400315122732539956),(111,572025879065714767),(112,10537312308),(113,10000310324),(120,20771337627078145423702417800708825105),(121,262473816915472123455556984870),(122,28412966620526596182818820),(123,19948751929810361037955078),(124,62870636594533626153148558),(125,4612208489314906546205),(130,1000293939749591038855433609269),(131,869295894159401012),(132,21104029996758602934634219489259233305),(134,4612235524108890578973),(135,77076695566629534834950196),(136,4501528025423814238227),(137,563009333559205917),(138,139101174472756),(140,2150098845719558013830939430526982),(142,8560118003803140194344),(143,869295894293446696),(144,1071984270166253608),(145,68723033874452),(146,4686036011199658041364),(147,37782916828106975730901013),(148,2150098845719631841347877252292612),(149,4021840612566875078672),(150,995401076537008181),(151,21104030021520125353151629971876667417),(152,5111481694370663414166069033893913),(153,1026879545892315177),(154,3911007016939516305433),(155,77077581330136376671658009),(156,37782916828106973918961705),(157,2576175536713881132751001185796140),(158,1040451374381580374),(159,38387195238940656766492694),(160,126452159684710),(161,16979533920),(162,299612623073407133235145809926),(163,139103522725988),(164,802221719743082816760656986121),(165,313080881576977736898109985758153422471193),(166,846774597487591476),(167,105561505751093),(172,77378373754336014173110312),(173,12483698728),(174,140204712976574),(175,69825498636367),(177,544994385696464934),(179,4279883343371408973829),(181,8322490422),(184,10773132750418941878276),(185,119860794851473),(186,4686036000204541780009),(187,95118829191208),(188,3800475183379724541977),(189,90718635196456),(190,68177841807384),(191,1908776),(192,103365100068916),(193,12953198727),(194,17047003262),(195,443777058048177936718159668127330583511065),(196,1026915284114505769),(197,8560118007649551155240),(198,287233524912152361977518661673),(200,2576175538225075449395465035399212),(201,68723436593188),(202,15089828501747556057105),(204,4464575992130506661895),(205,38388007003775639980097581),(208,10846928735012546469894),(210,5963285945833097389970071075815465),(211,32038895686787773938122796),(212,127005338427432),(213,127004801294376),(214,33551455035463848864268334),(215,20771337609743659995706796941416767506),(216,126455045472297),(217,314468205850217692773788885014),(218,12415574057),(219,17114554525),(220,36572035423903963441954825),(221,16980353230),(223,144294180267732053650733324581469184737284),(224,1416267480566111076446249475873965450614439942),(225,544992186538860551),(226,311992928795566581653757542422),(227,4612235524110165966893),(228,563013731270221877),(229,101716034101288),(230,91820295004200),(231,121504558489687),(232,171523084265750343799997953649853990117380),(233,38387859348748908074704921),(234,170158797070188605132299327490936994332676),(235,138849662396972275202629149292962580152324),(236,12953460776),(237,15638241320),(238,12886417449),(239,15638257704),(240,8560118009300832550952),(241,106115287646248),(244,2454424128106438178473826943565849),(246,11879456808),(248,1806001728584532012),(249,37782842865465004040462361),(250,2150098843603716459575852614696964),(251,2150158270771006118239077379776518),(252,97318524297256),(254,12483674284),(255,563013729055580180),(258,47834259382294),(260,172884214037704903425226709302374109134868),(261,1148544913203904705),(262,172884213733463819398723349341585698930732),(263,4685936918815997894663),(264,14905541226988472541225),(265,571987392802971689),(266,4686022491058282971183),(267,468430991934496847),(268,140203235794984),(269,287220225030882997497292275718),(270,1135033558257049705),(271,9408902454111483854888),(272,9408884418820978376756),(273,65965089389670053909351535265074847765),(275,274853519207667371243443904518),(277,19275834343267866352692088810019954694),(281,702630269467148341),(282,144296672407940112621933042039261132537860),(283,15089999660526313381934),(284,20605488368690871163814799067119321108),(285,981871040161447976),(286,572008833413980207),(287,2576128482901764992557662467203076),(289,20605386956642853089921111219436224532),(290,1153027620231151761),(291,14832746653),(292,14610384314609596538926),(293,20771337532983820924986807285862031364),(294,454893802491289620),(296,122406174318798821029650438),(297,2576175536713475407967469808566316),(298,2555846079644937008645069045334041),(299,747944635131395088965091988934826821337091378287325945860),(300,819224),(301,85770229456924),(302,53332421566486),(303,14631444613),(304,1148504224964460608),(305,4612208491516010274876),(306,562985691240636436),(307,990472030819489647053821861906),(308,1148515222295814196),(309,105561438756928),(310,572025878931218477),(312,468430991934283783),(313,68723839295543),(316,8032148676692188641883245681147970),(317,2576175536713881132748802095431700),(319,69827377848407),(320,12550823988),(321,12013690932),(322,2535563672762327739613111715799068),(323,9408402462733289037865),(324,11601962822942363156291379953777414049456680124420),(326,38388006895664506824204313),(327,17614360195764928077464282705336410133),(328,32439150026772),(335,846777896022474804),(336,9002857885867223318580),(338,9002839868169239298100),(340,69827377741886),(341,252566065176379990021716885508),(349,12886417461),(360,544965795038568453),(381,106115557081140),(383,69826370822199),(386,4058752127205888040982),(387,9002853371271070253108),(396,103915527053364),(398,51682885181459),(400,9408771827179080302737),(415,140200686117036),(416,68726725247027),(417,106115556941876),(419,68726725247036),(424,3837386693622905667631),(425,4612235521357964099629),(429,463904850170945558),(430,2150098843603384418175927833501702),(432,138003474841748),(434,311992928795593608199726792726),(441,4095636590559383044100),(451,4612230984222426505241),(459,463918594066161671),(462,1010196854899879903752933097489),(463,1468220762757849094),(464,1468229558850871302),(468,20771337609743961784390301034488209425),(470,990907380098187316),(472,139103723774005),(474,14610384320109235150894),(476,36876517584274087544807477),(477,15089828501747556081668),(482,1010196854899879905402200621122),(483,1148557009576755388),(485,15053020595190753755202),(490,833201118925619224),(491,4612140932571314167849),(496,35737819275286),(499,262463238002880242658658426902),(503,68726724976693),(507,35062686146509020449841169),(508,138554371768461),(513,69827377635407),(519,4612208491515674730556),(520,68177841971287),(543,1751949738842415122),(547,563016478237302829),(560,37782953708066727316832262),(561,1801492083522560018),(562,2007092),(563,140203236368577),(571,9002839868169843277876),(594,140204712501300),(597,8194380714003321626260839476830244),(600,391843406902665233),(606,119990389124779569299734578),(610,828760199649271860),(616,4280108551390592573478),(626,68723839320093),(635,14631444600),(636,572017630178107414),(640,4612230989720119058468),(642,140750441873565),(645,35062759942494163139207209),(648,1148557008100360244),(658,88514981232656),(664,391843405828792327),(666,572025880273846332),(670,1148513574035103796),(678,8781695128562264572077),(680,391843407506776071),(686,67294743390343628106073905321132367893),(687,1648386740299874350),(695,140204712976436),(696,633902372972501819284898897945),(697,103366442246196),(718,70126220505419381507285014),(728,70126220505428727356121113),(731,4280113054993776779309),(738,131400163369022),(741,68177841881175),(749,14499438108649850052614),(751,15089733919008555704326),(762,391847256132911129),(763,468430992873889839),(765,16980123805),(770,19949194611138482535448580),(771,1148555359436914878),(779,68723839180841),(808,4095636594410358423596),(810,1751958533056086060),(811,1823994134176776196),(812,1842008532686258180),(814,19948751844240868136501252),(815,1010191112170172821290177101890),(816,3252489),(819,3350793),(820,32038969482773467121262614),(823,3350799),(833,3252517),(840,3350823),(841,1769972931565568044),(842,3837386691972967055367),(843,1783483730447679532),(844,14352044320389790793794),(845,1819512527466643500),(846,1842030525603495980),(853,14794766178158820032578),(855,140200686092433),(866,70126220505415531538866201),(867,3318085),(870,3252551),(871,3318087),(873,14942340130748496445506),(875,14610298737421724516418),(878,1837518131762454546),(892,137453853434013),(895,38387305779781415947411478),(897,563007134804615245),(909,391851654649405462),(919,572025878663061551),(928,17614238573116594006839822205619388460),(933,1148544913472233662),(939,3984965149811403989012),(945,68725986926609),(953,17114833101),(959,85767678763029),(966,14647012062339038109700),(971,68177841807427),(990,47832446869511),(995,67),(1002,468430992672546863),(1018,2555846072995808093765112258986025),(1020,544968543952085012),(1022,77379812726483349178138648),(1024,2576175541246984021427135044763676),(1026,563017030409134125),(1032,138553766912117),(1039,391835709247488007),(1052,119989097627480888392753170),(1062,1012666085185398941849200246788),(1064,906210194384828244073138995238),(1070,463924093772251215),(1079,572025879938170940),(1082,12953575596),(1085,9408695258289840373905),(1086,522446696249237523),(1087,68725987065885),(1089,68723839180817),(1096,4686035998007800373303),(1097,1153060608666992819),(1098,262470492037476332793191841836),(1101,4686036011199792324653),(1103,77077581316609641717039261),(1110,544965795038658580),(1115,9297717507335720771609),(1116,69825498669118),(1123,752682354924100121502851170309),(1131,68725986951197),(1132,30239321432071),(1133,572025877991931983),(1135,522450545815232548),(1139,34088551882790),(1143,68723839320117),(1144,1148553160883396798),(1146,4685909891719534927897),(1150,1787965337157812228),(1152,22541666271249),(1153,38387896237738956042018860),(1155,4280086022948169146423),(1158,4612235521360111845453),(1159,68723839205405),(1168,11601962840638541921971008097147377341580806832169),(1169,30240126844950),(1174,29138735923205),(1175,990895282853224595),(1179,1148553160883421371),(1182,572010485164728400),(1189,7674638264415596716168),(1193,19949194611137382822494212),(1197,572025880273715260),(1209,544992186539229222),(1211,69823350890544),(1220,69827377872990),(1226,138546250604604),(1230,34088551653395),(1235,307041168527758110209454997532),(1236,1148524020469465245),(1237,69825498669085),(1239,468430992672825423),(1242,463906499438460975),(1245,3837386693623241170985),(1246,14942159953224739758086),(1248,69822679752751),(1251,7674638256169058181253),(1252,1153061709319823517),(1253,1148524020469465248),(1267,35738154803217),(1278,32039854998555396720312336),(1285,544994935452770340),(1286,563017030878896181),(1292,299612320325443395514253123604),(1293,4280113054993441464356),(1302,141295700901952),(1304,468430992873545735),(1307,75324599894032),(1309,31434395847454166983286789),(1311,572024229395554366),(1317,454896551404675113),(1319,68725987041367),(1320,391858252256043033),(1321,5839020087),(1323,29139004497942),(1327,1148545463832297679),(1330,69825498636355),(1337,1044925280349356118),(1338,129757943210148),(1345,549505679489425461),(1355,140754602811564),(1358,8523538499),(1367,2576128490155799620174094440783916),(1369,727940178971584252433408524294),(1370,119860593524760),(1377,1153061699789250623),(1379,22541666254865),(1383,572025879535558743),(1389,544996034964398118),(1392,4464566959640202780692),(1396,454892702778163205),(1399,47833453633555),(1400,33539064520742),(1401,391843405828882440),(1402,342311506509103110),(1405,47832447107091),(1406,423386197419933721),(1413,252559716987521837668862312452),(1414,1035953266741813302),(1416,262463237744553761983627837444),(1422,262474421489161483201370275844),(1425,572013781216305199),(1428,119687567288493311217205314),(1432,391847256133115929),(1434,572025878663061566),(1435,51682885427219),(1438,4095641094161963606038),(1441,1153061709118496958),(1449,35737685041172),(1452,5922750837791199965689772211765252),(1455,572024229798355023),(1457,29139809804293),(1459,138546250604636),(1460,468400752277233669),(1461,63778855731250),(1462,140203236311206),(1473,9408974493560760926310),(1481,98530332310453589293457414),(1483,14905446628856175190060),(1489,69825095983126),(1504,4280113056093489889316),(1508,13745371881479),(1516,454899300049502253),(1528,47832447000596),(1533,2150175607069896720337864199553028),(1535,463922444504784918),(1536,172884213794315999365151217887529065201710),(1545,3837386691973973352455),(1561,1098999269451997332),(1567,15503843494),(1580,14905446628855638204445),(1581,936844940499099784),(1585,47831507476487),(1613,423386197420032007),(1625,15504023716),(1633,122406949266710146742165525),(1639,21442154643463),(1640,2068969201561778894187169428160516),(1649,3800421122591875735577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2725868 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1e34072cccf1245 0x1141998697046a 0x52c03c80c7019e 0x4f437c877e808b) (w 0x177c1e5818f07be 0x17c4249849d11ce 0x8f419a80d10bd2 0x52c03c804501b2)) (q (w 0x8ea022c8230f96 0x11440b407980e6 0x10c3e54045810e 0x10e0228817005a) (w 0xd5416c812d078d 0x20940ae85dd064e 0x10c411881b069a 0x10e3e3881d008a))) (q (q (w 0x172a022c6411391 0x75a068c02d0262 0x33c06389230452 0x2864085c0ef1662) (w 0x5ac01680430f2e 0x1e5c0f44043805a 0x15b403f411b805a 0x81c3fc407f94be)) (q (w 0x1f82096c02d115a 0x29ca05cc0b90bf6 0xb9c5ec88df02c2 0x1dfc05c882504c2) (w 0x77c02185d3025a 0xb413a81410762 0xb40a083b10f96 0x12405f84588173)))) (q (q (q (w 0x248c3f7825b1616 0x46c06780cd018e 0x203c0f28a1901de 0x504068885b0bce) (w 0x2e40b5802d1046 0x8fa021c02d0086 0x9d401685d302ce 0x10cc0b940498f8e)) (q (w 0x20640b08cb28173 0x2fe0168ae1115a 0x1f8405f85fb0efd 0x207402180490762) (w 0x1f2c01681410762 0x12601681410762 0x209405f80450efd 0x1241d887cb0762))) (q (q (w 0x11601681410086 0x23d40b383730069 0x174c13a855101de 0x5ac016849b063a) (w 0x11401688230086 0x248c0dc8af2806b 0x208a024c02d01de 0x11401a802d0b96)) (q (w 0x584659883c806b 0xb42e988df1496 0xb64516836c817f 0x1d1412d8157017e) (w 0x12c40da8a57064e 0x50402180ef1662 0x1fbc01a802d1046 0xd6016816b008a))))) (q (q (q (q (w 0xca406382e703e9 0x2cc407e80bf1246 0x2d8c427880f01de 0x6941a784aa817f) (w 0x21f432b868f01a6 0x3441e81690a1e 0x174c6318b63017e 0x213c40781410086)) (q (w 0xd401680451046 0x39c1688b10806b 0x295c148812d01d6 0x10e3e3802d019a) (w 0x1fe411c82430511 0x10c3e382750ba6 0xa2c0114043805a 0x5b40b78043051e))) (q (q (w 0x142425d8695028a 0xb413a80a50f8e 0x8c00688188047 0xd43e58087103a) (w 0x2072011c02d004e 0x26bc0c340438822 0xb6c14740458976 0x9d44da87c705ce)) (q (w 0x804194828e817f 0x2fc1ac835511be 0x26d43e385d3002a 0x252a00ac02d04ea) (w 0x540b540bf83f2 0x8c01a802d0086 0x10e0a1802c8047 0x2545598557073d)))) (q (q (q (w 0x1a4c344869b0d9e 0x3fc01e897281a3 0xfe0688a31007e 0x40c01d80e904a1) (w 0x8c021403b81fa 0x10e066809e8047 0x8c42780ab0fb1 0x33c05e87d8813f)) (q (w 0x213c4078043013e 0xd40118823041e 0x10c00a87d88087 0x10e01a8023109e) (w 0x1f6204fc9c70001 0x208c02180bd99c6 0x8c41880350046 0x33645b88228087))) (q (q (w 0x7640bf889f1395 0x79c161822b0982 0x1f542ed86b50672 0x2cc40bc82710156) (w 0x213c40785d304ea 0x1e0c3f781531046 0x137c42d821d019a 0xd402187d9005a)) (q (w 0xec34d40ab8046 0x1e441e87450bee 0x8740568b53001a 0x4d43c181b709be) (w 0xb4427880f1046 0x157c01b403b90b6 0x176c34487130342 0x12ec0e185f7135e)))))) (q (q (q (q (q (w 0x5401d800d107a 0x874427880f0156 0xd4011804309be 0xde0118831005a) (w 0x5541378183013d 0xd405e80368077 0x248a011c0231046 0x8d40ea878d007a)) (q (w 0x1fe412485d303fe 0x99c25e4035805a 0x1c4c01a800315d2 0x7fc124869303e2) (w 0x1fe413a81250ba6 0x207401685eb01b2 0xe3e580230f8e 0x207411a80eb01c9))) (q (q (w 0x17ac06c828d1136 0x8c00180cf005a 0x7fc10440038f96 0x22201ac02d0ba6) (w 0x24340af81ad015e 0x126c3978acf0552 0x174c0018a6504fe 0xe01680230bd6)) (q (w 0xd340a787c700a9 0xe01680230006 0x4a40804037810e 0x28402e88ef05a2) (w 0xd640b082410402 0xd3401685010576 0xdc3e5802305d6 0x1f1c40d881d03be)))) (q (q (q (w 0x2864529810a806f 0x10e3e8803d805a 0x82a044c2330059 0x1f141a281b700fe) (w 0xf404481df0fb6 0x8c00180370086 0x10e06381be807b 0x286452982d10652)) (q (w 0xd340a788ef05d6 0x1cfa044c02d088e 0x18403c80ed1792 0x1dec42481b70022) (w 0xd340a780c10ffe 0xb422382eb06b2 0x22411940618112 0x8c0168037007a))) (q (q (w 0x12d4211821e813f 0xe2c1b086070926 0xd6412088ef064e 0x6dc00740ab85d6) (w 0x1f6c04f80ab00fe 0x11cc29b806103be 0x7fc0e483ef0186 0xc9c11280890016)) (q (w 0x23bc0a78359088e 0xdc01e834d05d6 0xb401185d30006 0x1f1c046802c8007) (w 0xee21b803a806f 0x1f9400b873d0ef2 0x1a5a01ec00d002f 0x2943e3828f006e))))) (q (q (q (q (w 0xb4146889b04ea 0x76c53a4037903a 0xde01b808680c3 0x1f3c25d8215007d) (w 0x3440e84df161a 0xb42e9812503fe 0x8c00185eb006e 0xf2c29c8126807f)) (q (w 0x69c34e81911172 0x1f3c25d8215012a 0xb45af84df161a 0x11e40d740898bd6) (w 0x1f3c13680890392 0xfc063800d0f8e 0x2d7c01b881d0ba6 0x8c00185eb005a))) (q (q (w 0x1fcc02a4037810e 0xfe016834d029e 0x142425d89af035d 0x58429b80611032) (w 0x64c1f780c708f2 0x1fcc2e981ff0392 0x14240224061805a 0x1a4c36786890022)) (q (w 0x89401f80610d36 0x53c1ac8447002a 0xdc1a682eb11de 0xde01680030046) (w 0xf2c124847512b5 0xd406785df11fa 0xc74154890d0162 0x9fc397849b00aa)))) (q (q (q (w 0x17ac1078a6516be 0x1ada01ac02d0ba6 0x7bc088833911fa 0x11601685d30a5a) (w 0x126423c81f717e1 0x294c02280a703a2 0x35c12e81791662 0x6740cf82750ba6)) (q (w 0xd401680ef1246 0x15623c83c4808b 0x18624c82170969 0xa4c22885a91565) (w 0x1b7c214801d096a 0x1a6434881950776 0x40c23c847500aa 0x1842e980fd01da))) (q (q (w 0xd041494089805a 0x174c031801d0256 0xe7432e401d805a 0x26c00ec01d0776) (w 0x12cc25b849508a2 0x7fc01a80610112 0x3f407480ed0206 0xf2031c02d0ba6)) (q (w 0xb40608055032a 0x109407b82928113 0x126442e84b50b56 0x72046c02d0ba6) (w 0x22425984b7092a 0x23402280630a12 0x40c07e80ed01d2 0x2f2200ec123005a))))))) (q (q (q (q (q (q (w 0x18e06785df0776 0x1d8c03180550cbd 0x169c609810080c7 0x2c742ef884d0776) (w 0x33c23c847500aa 0xf2044c061018e 0x12dc24a89fd0e06 0x18403180890966)) (q (w 0x18600e802d0182 0x7406080630079 0x7601680610a12 0x126425a84250079) (w 0x3040308509003a 0xdc01187c7005a 0xdc02287d30006 0x4200ec0230006))) (q (q (w 0x53c00a80890a12 0x16b2008c02d069a 0x17bc008837b06fa 0x2c13b81ff0392) (w 0xd642238015044a 0xd3417588ef029e 0xc01b8035003a 0xe011802d0ba6)) (q (w 0x28643e6400b902e 0x8a46684011805a 0x294c59880ef1246 0x4406780c70f9a) (w 0x95a008c00b0006 0x2c8c44d833301ae 0x294c59880ef02f2 0x17ac01685d304ea)))) (q (q (q (w 0x9543fc40158f9a 0xa1200ec02d0246 0x1bec19c84810782 0x742ed85df0d6a) (w 0x67c0ce81d100ea 0x5e41c380d71246 0x9d45298b3101de 0x543e6802d0ba6)) (q (w 0xc011800b0022 0xe82008c0031056 0x10ec5d1845301da 0x10a00ac3c9093e) (w 0x99419480d717b2 0x1f3413a8b3101de 0x174c3fb800d104e 0xb41a6814f05d6))) (q (q (w 0x2c01180030022 0x2e11182488007 0x292a008c03f102d 0x9d40b380a90496) (w 0x2a00ec02d0ba6 0x209c5638109051a 0x17ac541801d002e 0xb444d8213070e)) (q (w 0x4cc28788368017 0x2e016800d0016 0x8c00180110f96 0x174c17581c08023) (w 0x7640f8123005a 0x28341f6855d0421 0x17ac2e982eb10de 0x83409d4037805a))))) (q (q (q (q (w 0x143c0ba87570a72 0xb42e981ff0246 0x1cbc01a827a807b 0x74129803d00b2) (w 0x174c024812303fe 0x23f200ec02d04fe 0x64c09d86970332 0x209c0b4817504da)) (q (w 0xb413f8037001a 0x5201ec0c7019e 0x243413c81ad0d9a 0x2b3c24d803502be) (w 0xb42f585d30e5e 0xdc005803c802b 0x2a7413f801d002a 0x2e00180230022))) (q (q (w 0xd640f984470fe9 0xb40c982eb11de 0x3440c808702d2 0x2c0018023103a) (w 0xf5c1f6818c8023 0xb42e9850f0272 0x1fec019401585d6 0x5400682eb005a)) (q (w 0x7600880030046 0x174c1eb84790319 0x1f6a019c02d0a1e 0x20cc01982f504aa) (w 0xf5c50d818c8067 0xb428781690ba6 0xbd412a8286806b 0xc0118033006a)))) (q (q (q (w 0xce00e80110016 0x318c47e8425009d 0x2b1c49680c700c6 0x1fec060801700ce) (w 0x740068033104e 0xb400880030046 0x1df40da85048023 0x53c42981130c8a)) (q (w 0x8c00885271056 0x1d64001c00b0006 0x46001875a8017 0x11cc16c8153125d) (w 0x6449e80010436 0x1d4c32886570806 0x226c64d80cb020a 0x1d4413a8891166e))) (q (q (w 0x2b3c31885550242 0x126c08687490e5e 0x1d542e985eb0022 0x137c0bf802d0ec2) (w 0xc00583b10ece 0x1d4c5ec80048033 0xb400187610eaa 0x17f43fe400584ea)) (q (w 0x7641a284671686 0x1d6c3a880050c8a 0x1d9c00c876904b2 0x5fc00584df0762) (w 0xee404040058006 0x17ac06f84bb0ea2 0x1d5424d817d04b2 0xc002875f0ec2)))))) (q (q (q (q (q (w 0xb42e9800b0022 0x63c038811c8033 0x86c0798161016a 0x1d4c15d82eb0a02) (w 0x32412c817f0ec2 0x443a8827102fa 0xb400f85d30016 0x1600180050ebe)) (q (w 0x140ec889f1351 0x5f43a880c90e92 0x4400c8769001a 0xb4005800302fe) (w 0x167451d80f4800b 0xdaa00cc49b166a 0x1da41a286450126 0x9343af85170032))) (q (q (w 0x6d413a85510a16 0xb6417b87530ea2 0x174c2878035002a 0x44001817d0ec2) (w 0x96401680050016 0x21400740038006 0x3bc37f400580ae 0x4644887528017)) (q (w 0x1600183430009 0xc84026808f01f1 0x1405c84a90122 0xd140708157036e) (w 0x36c15240058006 0x78c08340158506 0x28fc03d83568033 0x173c3e3832f06a6)))) (q (q (q (w 0xc00c401d8bd6 0x1f1c09f812e8033 0x197200fc0ef0b9e 0x14c432b869b1106) (w 0x6c13983e1018a 0x52011c0fd0202 0x8145c940158006 0x23f421e8afb15de)) (q (w 0xb607787c70d9a 0x7a019c0ef0201 0x2b0c57e401f84fe 0xd60cb835b060a) (w 0x1f9c3bd80050e7d 0x220c44a40059092 0xc0a8810e806f 0x1ac0378000807b))) (q (q (w 0x10e00182a0807f 0xa7a022c0030549 0xc07040498006 0x13e00180e2809b) (w 0x5c202cc0030505 0xc23240618006 0x1ae001828080c7 0xf52037c0030229)) (q (w 0xc18c40758006 0x20600182fa80f7 0x1292042c00308ed 0xc4d340898006) (w 0x23e0018952811b 0x1a048c0030c09 0xc26240078006 0x25600182688127))))) (q (q (q (q (w 0x144204dc0030759 0xc29e409f8006 0x29e0018572814b 0x2d62054c00301b9) (w 0xc40040ab8006 0x2be0018180815b 0x15ba058c0030685 0xc18340b58006)) (q (w 0xa60018028817b 0x5ea060c00303c5 0xc0bb40c38006 0xc60018030818f) (w 0x882064c00302b1 0xc0c540cd8006 0xe001814c819f 0x231a035c06b03f9))) (q (q (w 0x3ac3c6869f0232 0xb741f386970caa 0xd544e0881d0406 0x1aaa068c32f12ee) (w 0x1a7c33786590042 0x1c21f86dd08c6 0x12ec1134021801a 0x32c03e8021120e)) (q (w 0x2342f98af105fe 0x270445c80eb0406 0x3443348355133a 0xcbc2e8801d06ae) (w 0x1f2c4108819103a 0x343ac87c7000e 0xda200ec8170fc2 0x86058815310ea)))) (q (q (q (w 0x322046c0c1023d 0x32e03781d90c8e 0x82024c0c30091 0x122010c0c703b2) (w 0x62024c001009e 0x12200cc0c10042 0x6ac0464021814e 0x224c021404980da)) (q (w 0x32c43a80c70a96 0x1bc2ee80c10c8e 0x164455785c48087 0x76429b853902fe) (w 0x26ac211860b038e 0x1dd446b847d00fa 0x1fcc41180190bd6 0x205c00385d1103a))) (q (q (w 0x3400e87591032 0x1d6440b80070086 0x20843e5800d003a 0x1d9c0138764803b) (w 0x24a037c01d009f 0x77c05980cf00d6 0x74008806e80d7 0x1044005826a8023)) (q (w 0x1043f6400b8f8e 0x2a020c0ef0936 0x740088041003e 0x66c0c884b28017) (w 0x12ec15489890656 0x1f5a008c49b0a12 0x1be005804182d6 0x1f3c00888051205)))))))) (q (q (q (q (q (q (q (w 0x17ac24d87c70f8a 0x1bc00e800b001a 0x1fba005c00b0fae 0x28a008c7ed004e) (w 0x2b1c32c84bb15ea 0x27f41e581ad00ce 0xc7463184b502be 0x2140c440678936)) (q (w 0x10c018885680df 0x215c0e988468063 0x9c09f88448087 0x10e02780ef0086) (w 0x3bc02185170b39 0xc4020804f0936 0x1d22018c01d0016 0x1f1c3b2801900ca))) (q (q (w 0x14c00c87808087 0xc400e8043003e 0x1943b740438016 0x1e0203ec0190f8e) (w 0x10c00c807d00a6 0x10e018801d0016 0x1f611887c71241 0x236c55a84391865)) (q (w 0x11cc23a807d07fa 0x134056890d00ae 0x8c43a481530162 0x173c15480651312) (w 0x126c3b2875d0ec2 0x18c00e800b069a 0x1f1c02180310bd6 0x12c43a14057801a)))) (q (q (q (w 0x2c40a9892f0076 0x7c0298781039e 0xc400e800b00ae 0x143c033401f8086) (w 0x2b423a800d0f9e 0x1cbc154887f121a 0x173c54e827f159e 0x10c2f5834d0936)) (q (w 0x2c018801f0ea2 0x2e00f87d7003a 0x3441d81471079 0x742e5882e803f) (w 0x2cf405d40318016 0x3bc19784f90e36 0x2c3f1875b104e 0xc43e6800d003a))) (q (q (w 0x63c0d940438016 0x1424019805d011a 0x2c3ad80ef104e 0x3002019c00d003a) (w 0x209c4ad853508fe 0x74005882b0fee 0x1240104053801a 0xbfc19a805305b2)) (q (w 0x77c2d886c50b3a 0x643bb80331052 0xc407780430182 0x2c417801d0eb6) (w 0x59450d81c68033 0x143c2ea86970dae 0x236400d802c8067 0x1284019802d81de))))) (q (q (q (q (w 0x1b142ce82ff066a 0x20ac3fb85170b62 0x3bc0188ba30bd6 0x1d6c0e98829104e) (w 0x64006800b003a 0x2c3e6800b105e 0x3403780448017 0x195433f80608033)) (q (w 0x8143b18036803b 0x6dc11d843d0e7a 0x1de402e8531011e 0xf8408082730036) (w 0x20fc07d8a4f01fa 0x20dc07780271022 0x209c005800d1032 0x1f3c00f8259001a))) (q (q (w 0x7e00687c71076 0xc6005885115b5 0x1d62019c00b1049 0x129c04f4043809e) (w 0x22454b81bb001e 0x2094022c7730c82 0xe2024c8230016 0x10f43a285ad07ee)) (q (w 0x264047807904fa 0x2c42d8117036e 0x46400981be8073 0x3f401c8783018a) (w 0x40419480ef0036 0x9742fb89af0cd2 0x104401385d10976 0x172c0778509072e)))) (q (q (q (w 0x7c3e380490082 0x2c06a40138086 0x2c02288588073 0x1ce2009c01310ae) (w 0xe403c86931106 0x2c41281b7103a 0x142425d89af0bee 0x1f1c07d877504e6)) (q (w 0x7c3e580130baa 0x1da201cc821102e 0x8dc4f340498016 0x13e23a8055112a) (w 0x13c25980090e81 0x9cc2fb89af0ec6 0x2628485d50976 0x1d840db80790e56))) (q (q (w 0x4c3e3875b0092 0x1d22027c039003e 0x1d6c2ea805381f6 0x7c00987c7009e) (w 0x1541da404f8ea2 0x2403486670cc2 0x23c13e843d16d6 0x3f42fb81010036)) (q (w 0x3bc2ea84bb135e 0x522004c509072e 0x6c5cb801d0d8e 0x9cc2fa85f70202) (w 0x6dc03c873b1106 0x3bc2ea88331056 0x14243e381170012 0x3ec004401d8016)))))) (q (q (q (q (q (w 0x16dc1ae40098baa 0x3f44ca835104e6 0x180c25d82f1121e 0x243bb85090baa) (w 0x1f1c0778397003a 0x1c640d080308013 0x293c1e586d30d22 0x1f1c03c87310ec6)) (q (w 0x70c25d89af0fa6 0x175407d876f0bee 0x1dbc0db85090f8e 0x1f6c2ea87c701f6) (w 0x243e6800b0012 0xe400f8013009e 0x7624c887e8013 0x2252018c0090ec9))) (q (q (w 0x13e19682ef0ec6 0xda02ac49917fd 0xcb42ea804f04c6 0xde07783a900aa) (w 0x2e404180bf0149 0xdc3a18a3702a2 0x20bc5278273036e 0x212c009801f0f8e)) (q (w 0x243eb803110b2 0x184a018c00b0072 0xbc42ea805f0a76 0xde2ea840f08fa) (w 0x1394196847d05e2 0x1e04417801d149e 0x4c00f87c70062 0xe400487d71096)))) (q (q (q (w 0x56c028808e8013 0x40400d805d0f7a 0x1e1402680bd01fa 0x2c0778063030a) (w 0x7644186968027 0x214c0ef80230025 0x2c013885b01de 0x1f6c42480330092)) (q (w 0x4e00587c70012 0x2db461f82470135 0x6a403d8002803f 0x164221801f0396) (w 0x87a001c219009a 0x2f4054815b07f2 0x4061839104be 0x18c10c800300e2))) (q (q (w 0x6dc000c00d009a 0x243a4875f004e 0x8e004875e8007 0x110c00a81cd003d) (w 0x18c03582190116 0xc011801f8016 0x3ec3ad40038e92 0x9c3b380031022)) (q (w 0x4c3ac87c7001a 0x2d4000801e8007 0x7e3ba8001836e 0x7c07d80451045) (w 0x20642e880091036 0x4c3e38817001a 0x25c00e873e803f 0xf8400d80790f7a))))) (q (q (q (q (w 0x1dec0db810104e6 0x7607781411082 0x11640c7839916d9 0x3bc09b849315fa) (w 0x74018c1df0047 0xaac528401d8f8e 0x1ef458582b50b56 0x4041f0801b018a)) (q (w 0x1f1c077801d01fa 0x1dbc07d87cc803b 0x743e880410002 0x9c40887c70012) (w 0x340018013003e 0x3c0ad854c8007 0x1fc49b802f09ee 0x12cc193849311e2))) (q (q (w 0x43c0847d09ca 0x158402288570bce 0x2164004884503be 0xc417800b0006) (w 0x1c4060804a8003 0x61403180c1002a 0xe00580010fe2 0x1b5c01286830155)) (q (w 0x1d8c02a8bf10036 0x2fea004c4bb01de 0x21fc00d80c50e06 0xf43b880fd11ae) (w 0x243998073086e 0x1f9c04e825d04e2 0x1f9403a80ef0062 0x3e00680010fd2)))) (q (q (q (w 0x282c5e08afb08c1 0x7840b0818f01fa 0x1ccc03981ed0142 0x27412e82710012) (w 0x1d4c07780310fce 0x1fa4008817f001e 0x1f1c00087c50fca 0x3401388110006)) (q (w 0x1b4067833e8013 0x5fc06680210192 0x3e0ec86450182 0x400180870012) (w 0x3c3f640098016 0x2600180010012 0x2400780010fc5 0x1f540e240018006))) (q (q (w 0x40058197056e 0xfc02c80188007 0x544004c03d138e 0x1cac007c095086e) (w 0x1d843ac850f01e2 0x1d543b2875303ba 0x4026825900c6 0x1dc22880028027)) (q (w 0x5600084bb1376 0x1d4a00cc32d09c9 0x9642ea801300a6 0x1d6c02480430eaa) (w 0x1340a9805a8027 0x1d2c3af401d8162 0x1d842598493002a 0x1d641a6875d0a1e))))))) (q (q (q (q (q (w 0x56006800108fa 0x20423381b110f5 0x10dc12280290306 0x1d2400a872b04de) (w 0x1d943228345003a 0x1d6c02480430026 0x1a5a009c7510002 0x9cc1f0802d0c2e)) (q (w 0x34000800701de 0x2c4057803a802b 0x12c43a380150fe2 0x1c429802710b6) (w 0x216400680010016 0x7e0058013030a 0x8646b87031651 0x216c062883910fe))) (q (q (w 0x214c287802701fa 0x1c077883f1026 0x2164006800b0002 0x2c009801f0f0a) (w 0x7c00587da803f 0x2e0a00fc00b1066 0xe640c78197002a 0x10f457780b716d6)) (q (w 0x318c00d808f04fa 0x1c077881101fa 0x2200ac00d0002 0x1ccc2928095086e) (w 0x13408b806303ba 0x134400140098002 0x15c418284e7002e 0x145c002819702c6)))) (q (q (q (w 0x204425880ef0a0e 0x340008007004e 0x7400440038016 0x9c3e384b1002a) (w 0x340008117000e 0x93c5b48090800b 0x260008ac71202 0x318c004800f0e61)) (q (w 0x143c00e81dd0f8a 0x45c02680050f9e 0x400387c700c6 0x213c62c4005801a) (w 0x5463189bd01f6 0x1c077881101fa 0x82004c00d0002 0x1dc4016887f0a1e))) (q (q (w 0x1c00887e50fd2 0x202008c00d0002 0x56357815518b6 0x1d1421b810100ba) (w 0x400384b101de 0x15541824017801a 0x9bc01185950ef6 0x1cb4001850f086e)) (q (w 0x191425880ef0ef2 0x43e380070022 0xbe41b24003801a 0x27f41f283470682) (w 0x235c43f8b670802 0x4400b800308fa 0x3bc258825d0012 0x1c01388110f8e))))) (q (q (q (w 0x2c009801f000a 0xaa001c00d0002 0x21fc3818401092a 0x1043b7850f11ae) (w 0x1400187d30f9e 0x7c00987c7000e 0x2001c00d0002 0x3c39d40059202)) (q (w 0x3bc1a681dd000a 0x1600087cd102e 0x134002801d0fc5 0x330c07e400580c6) (w 0x2600080ef18b2 0x1f8c41486450069 0x143bb8009008e 0x20ac40b80ef0a1e))) (q (q (w 0x1f1c00187cd104e 0x340008013003e 0x400680068007 0x1d0c02e803c800b) (w 0x407784b10202 0xda003c1b709ee 0x6417884b30932 0x293c003878108fa)) (q (w 0x212c3e3804510ae 0x4c00f80051076 0x10dc00a4007801a 0x12c4080874300ba) (w 0x4c00f87ed01de 0x4c00280070002 0xc41780030fae 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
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
  intro h16 h28 h36 h42 h56 h59 h64 h79 h81 h91 h100 h106 h108 h120 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u107 := (R u108 (R u106 (R u100 Z2251 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2260 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2263 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2264 100) 106) 108)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2725868 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4090,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1077 21),(R u37 Z1960 37),(R u121 Z3150 121)⟩,⟨Z286,(R u121 Z1268 121),(R Z2351 u42 42),Z3489⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),Z1527,Z2644,Z3756⟩,⟨Z927,(R u101 (R u65 Z1698 65) 101),(R u120 Z2897 120),(R Z3958 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4130 u107 107) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1129,Z2009,Z3208⟩,⟨(R (R Z378 u16 16) u136 136),Z1336,Z2399,Z3546⟩,⟨Z705,Z1547,(R u100 Z2689 100),Z3867⟩,⟨Z957,(R Z1788 u36 36),(R u57 Z2923 57),Z4028⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4148,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1182,(R u121 (R u106 Z2096 106) 121),(R u120 Z3292 120)⟩,⟨Z455,Z1447,Z2541,Z3632⟩,⟨(R u79 Z768 79),(R u79 Z1587 79),(R Z2777 u56 56),Z3913⟩,⟨Z1008,(R u37 Z1873 37),(R u121 Z2939 121),Z4048⟩⟩,⟨⟨Z149,Z1220,(R u37 Z2284 37),Z3353⟩,⟨(R u106 Z504 106),Z1506,Z2600,Z3690⟩,⟨Z883,Z1643,(R u120 Z2837 120),(R Z3934 u76 76)⟩,⟨Z1040,(R u37 Z1906 37),(R u121 (R u106 Z2980 106) 121),(R Z4069 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4094,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1083 21),(R u37 Z1971 37),Z3178⟩,⟨(R Z298 u69 69),Z1296,(R u106 Z2372 106),Z3500⟩,⟨(R (R Z640 u5 5) u15 15),Z1533,Z2649,Z3811⟩,⟨(R Z932 u81 81),(R (R Z1734 u36 36) u42 42),(R u120 Z2901 120),Z3989⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4134 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1140 21),(R (R Z2034 u36 36) u56 56),Z3227⟩,⟨Z395,Z1340,(R u79 Z2428 79),Z3557⟩,⟨Z718,Z1554,(R u37 (R u21 Z2716 21) 37),Z3872⟩,⟨Z969,Z1810,(R u57 Z2927 57),Z4033⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4153,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1193,(R u108 (R u106 Z2156 106) 108),(R (R Z3313 u112 112) u124 124)⟩,⟨Z465,(R u21 Z1458 21),(R Z2563 u178 178),Z3641⟩,⟨(R u79 Z773 79),(R u79 Z1599 79),(R u120 Z2793 120),(R Z3918 u76 76)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1879 37),(R u121 Z2943 121),(R Z4052 u91 91)⟩⟩,⟨⟨(R Z164 u36 36),(R u120 Z1224 120),(R Z2299 u173 173),Z3373⟩,⟨Z516,Z1512,Z2610,Z3696⟩,⟨Z898,Z1653,(R u120 Z2841 120),(R Z3939 u76 76)⟩,⟨(R u21 Z1048 21),(R u37 Z1910 37),Z3105,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4100,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1104 85),(R u101 Z1985 101),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u79 Z335 79),(R (R Z1311 u28 28) u154 154),(R Z2379 u112 112),Z3506⟩,⟨(R u79 Z648 79),Z1539,(R u120 Z2674 120),Z3818⟩,⟨Z941,(R u106 (R u100 Z1753 100) 106),(R u120 Z2908 120),(R Z4018 u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4139 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1144 21),(R u120 (R u100 Z2049 100) 120),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z404,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2457 u16 16) u44 44) u176 176),Z3602⟩,⟨Z722,Z1562,(R u101 (R u85 Z2742 85) 101),(R Z3902 u91 91)⟩,⟨(R (R Z986 u81 81) u91 91),(R u100 Z1851 100),(R u121 Z2931 121),Z4037⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4159,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1204 u56 56),Z2188,Z3321⟩,⟨Z476,(R u85 Z1475 85),Z2586,Z3651⟩,⟨(R u79 Z805 79),(R (R (R Z1627 u16 16) u28 28) u160 160),Z2799,(R (R Z3924 u76 76) u91 91)⟩,⟨Z1026,(R u101 Z1892 101),(R u57 Z2948 57),(R Z4058 u91 91)⟩⟩,⟨⟨(R u100 Z183 100),Z1229,Z2325,Z3412⟩,⟨Z528,Z1516,(R Z2617 u179 179),Z3704⟩,⟨Z904,Z1657,Z2851,Z3946⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1933 101),(R u57 Z3117 57),Z4078⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4125 u107 107),Z35,Z35⟩,(R u85 Z1109 85),(R u101 Z1995 101),Z3204⟩,⟨(R u79 Z346 79),Z1322,Z2387,Z3522⟩,⟨Z690,Z1543,(R u120 Z2680 120),Z3824⟩,⟨Z946,Z1765,(R u57 Z2915 57),(R Z4024 u107 107)⟩⟩,⟨⟨⟨Z88,Z4143,Z88,Z88⟩,(R u85 Z1166 85),Z2064,Z3260⟩,⟨(R u1 Z415 1),Z1431,Z2488,Z3610⟩,⟨(R u79 Z762 79),(R Z1577 u15 15),Z2770,(R Z3908 u107 107)⟩,⟨Z992,(R u108 (R u100 Z1859 100) 108),(R u121 Z2935 121),Z4043⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4166 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1215 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3327⟩,⟨(R u106 Z492 106),Z1500,Z2591,Z3666⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2824,(R (R Z3930 u76 76) u107 107)⟩,⟨Z1036,(R u101 Z1898 101),(R u57 Z2955 57),(R Z4063 u91 91)⟩⟩,⟨⟨Z262,(R u57 Z1245 57),Z2343,Z3427⟩,⟨(R (R (R Z562 u76 76) u91 91) u107 107),Z1520,Z2640,Z3747⟩,⟨Z922,(R u37 (R u1 Z1672 1) 37),(R u120 Z2888 120),Z3953⟩,⟨(R u85 Z1068 85),(R u101 Z1941 101),(R u121 Z3137 121),(R Z4086 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4091,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1078 21),(R u37 Z1961 37),Z3158⟩,⟨Z287,(R u121 Z1271 121),(R Z2354 u42 42),Z3491⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),Z1529,Z2645,Z3767⟩,⟨Z928,(R u101 (R u65 Z1703 65) 101),(R u120 Z2898 120),Z3959⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4131 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1130 21),Z2011,Z3209⟩,⟨(R (R Z379 u16 16) u136 136),Z1337,(R Z2406 u15 15),Z3548⟩,⟨Z706,Z1550,(R u120 (R u100 Z2692 100) 120),Z3868⟩,⟨Z959,(R u100 Z1797 100),(R u57 Z2924 57),Z4029⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4149,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1187,(R u121 (R u106 Z2100 106) 121),Z3294⟩,⟨Z459,(R u21 Z1449 21),Z2548,Z3633⟩,⟨(R u79 Z769 79),Z1588,(R u120 Z2790 120),(R Z3915 u124 124)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1874 37),(R u121 Z2940 121),Z4049⟩⟩,⟨⟨Z152,(R u120 Z1221 120),(R u37 Z2287 37),Z3355⟩,⟨(R u106 Z505 106),Z1507,Z2601,Z3691⟩,⟨Z894,Z1645,(R u120 Z2838 120),(R Z3935 u76 76)⟩,⟨Z1041,(R u37 Z1907 37),(R u121 Z2981 121),(R Z4070 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4097 u124 124),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1085 21),(R u37 Z1972 37),(R (R Z3179 u64 64) u190 190)⟩,⟨(R (R Z326 u5 5) u15 15),Z1305,(R u106 Z2373 106),Z3501⟩,⟨(R (R Z644 u5 5) u15 15),Z1536,Z2651,Z3813⟩,⟨(R Z933 u81 81),(R u106 (R u100 Z1749 100) 106),(R u120 Z2902 120),(R Z3997 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4135 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1141 21),(R u120 (R u100 Z2043 100) 120),Z3231⟩,⟨Z400,Z1352,(R (R Z2429 u107 107) u112 112),Z3560⟩,⟨Z719,Z1557,(R u37 (R u21 Z2719 21) 37),(R Z3895 u76 76)⟩,⟨Z972,(R Z1817 u107 107),(R u57 Z2928 57),(R Z4034 u91 91)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4156 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1194,(R u106 Z2161 106),Z3317⟩,⟨Z470,(R u21 Z1461 21),(R Z2565 u178 178),Z3644⟩,⟨(R u79 Z774 79),(R Z1601 u91 91),(R u120 Z2794 120),(R Z3920 u76 76)⟩,⟨Z1017,(R u37 (R Z1888 u5 5) 37),(R u121 Z2944 121),(R (R Z4055 u91 91) u107 107)⟩⟩,⟨⟨(R u100 Z174 100),(R u120 Z1226 120),(R u101 Z2304 101),Z3376⟩,⟨Z520,Z1513,Z2613,Z3697⟩,⟨Z899,Z1654,(R u120 Z2842 120),Z3943⟩,⟨(R u21 Z1050 21),(R u37 Z1911 37),(R u57 Z3106 57),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4101,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1106 85),(R u101 Z1986 101),(R (R Z3184 u64 64) u190 190)⟩,⟨Z336,(R (R Z1312 u28 28) u154 154),Z2382,Z3517⟩,⟨(R u79 Z660 79),Z1540,(R u100 Z2676 100),Z3820⟩,⟨Z943,(R u100 Z1754 100),(R u120 Z2909 120),Z4019⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4140 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1154 u151 151),(R u100 Z2050 100),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z405,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3603⟩,⟨Z723,Z1566,(R u101 (R u85 Z2745 85) 101),Z3903⟩,⟨(R (R Z988 u81 81) u91 91),(R u108 (R u100 Z1853 100) 108),(R u121 Z2932 121),(R Z4040 u107 107)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4160,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1205 u56 56),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3322⟩,⟨(R Z481 u42 42),(R u85 Z1478 85),Z2588,Z3661⟩,⟨(R u79 Z806 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2804,(R Z3925 u76 76)⟩,⟨Z1029,(R u101 Z1894 101),(R u57 Z2950 57),(R Z4059 u91 91)⟩⟩,⟨⟨(R u100 Z186 100),Z1235,Z2329,Z3417⟩,⟨Z532,Z1517,(R (R Z2618 u59 59) u179 179),Z3706⟩,⟨Z906,Z1658,Z2852,Z3948⟩,⟨(R u85 Z1060 85),(R u101 Z1934 101),(R u57 Z3118 57),(R Z4083 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4126 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1110 85),(R u101 Z1996 101),Z3205⟩,⟨Z353,Z1328,Z2388,Z3524⟩,⟨(R (R Z693 u16 16) u142 142),Z1544,(R u100 Z2683 100),Z3825⟩,⟨Z953,Z1782,(R u57 Z2916 57),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4145 u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1168 85),(R u57 Z2076 57),Z3261⟩,⟨(R u1 Z417 1),(R (R (R Z1443 u76 76) u91 91) u124 124),(R u57 Z2490 57),Z3611⟩,⟨(R u79 Z763 79),(R Z1579 u15 15),Z2771,(R Z3909 u112 112)⟩,⟨Z995,(R u108 (R u100 Z1861 100) 108),(R u121 Z2936 121),Z4044⟩⟩,⟨⟨⟨Z139,Z4167,Z139,Z139⟩,Z1216,Z2276,Z3328⟩,⟨(R u106 Z495 106),Z1501,Z2592,Z3668⟩,⟨(R u21 (R u1 Z842 1) 21),Z1634,Z2826,(R (R Z3931 u76 76) u112 112)⟩,⟨Z1037,(R u101 Z1901 101),(R u121 Z2977 121),(R Z4064 u91 91)⟩⟩,⟨⟨(R Z270 u5 5),(R u57 Z1248 57),Z2344,Z3445⟩,⟨Z567,Z1521,Z2641,Z3749⟩,⟨Z923,(R u37 (R u1 Z1677 1) 37),(R u120 Z2889 120),Z3954⟩,⟨(R u85 Z1073 85),Z1957,(R u121 Z3138 121),Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4092,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1080 21),(R u37 Z1969 37),Z3166⟩,⟨Z288,(R u121 Z1280 121),(R u106 Z2361 106),Z3495⟩,⟨Z618,Z1530,Z2646,Z3769⟩,⟨Z929,(R u101 (R u65 Z1704 65) 101),(R u120 Z2899 120),Z3960⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4132 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1131 21),Z2020,Z3210⟩,⟨Z391,Z1338,(R Z2408 u15 15),Z3550⟩,⟨Z708,Z1551,Z2700,Z3870⟩,⟨Z962,(R u100 Z1798 100),(R u57 Z2925 57),(R Z4031 u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4151 u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1188,(R u108 (R u106 Z2144 106) 108),(R u120 Z3299 120)⟩,⟨Z460,(R u21 Z1452 21),Z2553,Z3635⟩,⟨(R u79 Z771 79),(R u79 Z1589 79),(R u120 Z2791 120),Z3916⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1875 37),(R u121 Z2941 121),(R Z4050 u91 91)⟩⟩,⟨⟨Z155,Z1222,(R u37 Z2290 37),Z3357⟩,⟨Z512,Z1510,Z2604,Z3692⟩,⟨Z896,Z1647,(R u120 Z2839 120),(R (R Z3937 u76 76) u124 124)⟩,⟨(R u21 Z1044 21),(R u37 Z1908 37),(R u121 (R u106 Z2982 106) 121),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4098 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1102 u150 150),(R u37 Z1974 37),(R (R Z3180 u64 64) u190 190)⟩,⟨(R u79 Z331 79),(R (R Z1309 u28 28) u154 154),(R u106 Z2374 106),Z3503⟩,⟨(R u79 Z645 79),Z1537,Z2656,Z3816⟩,⟨(R Z934 u81 81),(R u100 Z1750 100),(R u120 Z2906 120),Z4001⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4136 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1142 21),(R u100 Z2044 100),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z402,Z1353,Z2437,Z3598⟩,⟨Z720,Z1558,(R u37 (R u21 Z2720 21) 37),Z3896⟩,⟨Z981,(R u108 (R u100 Z1846 100) 108),(R (R (R u57 Z2929 57) u59 59) u185 185),Z4035⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4157 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1196,(R u106 Z2168 106),Z3318⟩,⟨Z471,(R u21 Z1462 21),(R Z2566 u178 178),Z3645⟩,⟨(R u79 Z775 79),Z1606,(R u120 Z2795 120),(R Z3922 u76 76)⟩,⟨Z1018,(R u101 Z1889 101),(R u121 Z2945 121),(R (R Z4056 u91 91) u112 112)⟩⟩,⟨⟨(R u100 Z177 100),(R u120 Z1227 120),(R u101 Z2310 101),Z3380⟩,⟨Z521,Z1514,(R (R Z2615 u59 59) u179 179),Z3701⟩,⟨Z901,Z1655,Z2849,Z3944⟩,⟨(R u21 Z1052 21),(R u37 Z1913 37),(R u57 Z3111 57),(R Z4076 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4102,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1107 85),(R u101 Z1987 101),Z3199⟩,⟨(R u79 Z343 79),(R (R Z1314 u28 28) u154 154),Z2383,Z3519⟩,⟨(R Z669 u69 69),Z1541,Z2677,Z3821⟩,⟨Z944,(R u106 Z1755 106),(R u120 Z2910 120),Z4020⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4141,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1156 85),(R u120 Z2053 120),Z3258⟩,⟨Z406,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3608⟩,⟨(R u79 Z752 79),Z1571,(R u101 (R u85 Z2746 85) 101),Z3904⟩,⟨Z989,(R u108 (R u100 Z1855 100) 108),(R u121 Z2933 121),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4161,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1206 u56 56),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3323⟩,⟨(R Z484 u42 42),(R u85 Z1482 85),Z2589,Z3663⟩,⟨(R u79 Z811 79),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),Z2806,(R Z3926 u76 76)⟩,⟨Z1030,(R u101 Z1895 101),(R u57 Z2951 57),(R Z4060 u91 91)⟩⟩,⟨⟨Z247,(R u57 Z1239 57),Z2332,Z3424⟩,⟨(R Z533 u15 15),Z1518,(R (R Z2619 u59 59) u179 179),Z3742⟩,⟨Z908,Z1659,Z2858,(R Z3951 u107 107)⟩,⟨(R u85 Z1064 85),(R u101 Z1937 101),Z3129,(R Z4084 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4127 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1111 85),(R u101 Z1997 101),Z3206⟩,⟨Z372,Z1331,Z2390,Z3525⟩,⟨(R (R Z695 u16 16) u142 142),Z1545,(R u120 (R u100 Z2685 100) 120),Z3854⟩,⟨Z954,Z1785,(R u57 Z2917 57),Z4026⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4146,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1170 85),(R u57 Z2080 57),Z3262⟩,⟨(R u65 Z434 65),(R (R (R Z1444 u76 76) u91 91) u124 124),Z2511,Z3612⟩,⟨(R u79 Z766 79),(R u79 Z1582 79),Z2772,Z3910⟩,⟨Z999,(R u108 (R u100 Z1862 100) 108),(R u121 Z2937 121),Z4045⟩⟩,⟨⟨Z141,(R u120 Z1217 120),(R u37 Z2278 37),Z3351⟩,⟨Z502,Z1503,Z2593,Z3670⟩,⟨(R u21 (R u1 Z847 1) 21),Z1639,(R Z2829 u56 56),(R Z3932 u76 76)⟩,⟨Z1038,(R u101 (R Z1904 u69 69) 101),(R u121 (R u106 Z2978 106) 121),Z4065⟩⟩,⟨⟨(R Z272 u5 5),(R u57 Z1251 57),Z2345,Z3446⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),Z1524,Z2642,Z3750⟩,⟨Z924,(R u37 (R u1 Z1678 1) 37),(R u120 Z2893 120),Z3955⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1958,(R u121 Z3143 121),Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4093,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1081 21),(R u37 Z1970 37),Z3175⟩,⟨(R Z296 u69 69),Z1288,(R u106 Z2362 106),Z3498⟩,⟨Z625,Z1532,Z2647,Z3810⟩,⟨(R Z930 u81 81),Z1712,(R u120 Z2900 120),(R Z3985 u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4133 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1133 21),Z2026,Z3211⟩,⟨Z392,Z1339,(R u79 Z2424 79),Z3551⟩,⟨Z714,Z1553,(R u37 (R u21 Z2710 21) 37),Z3871⟩,⟨Z968,(R u100 Z1801 100),(R u57 Z2926 57),Z4032⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4152,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1190,(R u108 (R u106 Z2154 106) 108),(R u120 Z3305 120)⟩,⟨Z462,(R u21 Z1456 21),(R Z2562 u178 178),Z3639⟩,⟨(R u79 Z772 79),(R u79 Z1595 79),(R u120 Z2792 120),Z3917⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1876 37),(R u121 Z2942 121),(R Z4051 u91 91)⟩⟩,⟨⟨Z158,(R u120 Z1223 120),(R u37 Z2291 37),Z3359⟩,⟨Z515,Z1511,Z2606,Z3694⟩,⟨Z897,Z1650,(R u120 Z2840 120),(R Z3938 u76 76)⟩,⟨(R u21 Z1046 21),(R u37 Z1909 37),(R u121 Z3036 121),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4099,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1103 85),(R Z1983 u167 167),(R (R Z3181 u64 64) u190 190)⟩,⟨(R u79 Z334 79),(R (R Z1310 u28 28) u154 154),Z2375,Z3505⟩,⟨(R u79 Z647 79),Z1538,Z2662,Z3817⟩,⟨Z936,(R u106 (R u100 Z1752 100) 106),(R u120 Z2907 120),Z4017⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4138 u112 112) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1143 21),(R u120 Z2047 120),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z403,Z1358,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3599⟩,⟨Z721,Z1560,(R u101 (R u85 Z2736 85) 101),Z3901⟩,⟨(R (R Z983 u81 81) u91 91),(R u108 (R u100 Z1849 100) 108),(R u121 Z2930 121),Z4036⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4158,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1199,Z2181,Z3319⟩,⟨Z473,(R Z1470 u157 157),(R Z2567 u178 178),Z3649⟩,⟨(R u79 Z776 79),Z1608,Z2797,(R Z3923 u76 76)⟩,⟨Z1022,(R u101 Z1890 101),(R u57 Z2947 57),(R Z4057 u91 91)⟩⟩,⟨⟨(R u100 Z180 100),(R u120 Z1228 120),(R u101 Z2317 101),Z3390⟩,⟨Z522,Z1515,(R (R Z2616 u59 59) u179 179),Z3703⟩,⟨Z903,Z1656,Z2850,(R Z3945 u91 91)⟩,⟨(R u21 Z1057 21),(R u37 Z1914 37),(R u57 Z3112 57),Z4077⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R (R Z4124 u107 107) u112 112),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1108 85),(R u101 Z1988 101),Z3200⟩,⟨(R u79 Z344 79),Z1319,Z2385,Z3521⟩,⟨Z671,Z1542,(R u120 (R u100 Z2679 100) 120),Z3823⟩,⟨Z945,(R u106 Z1758 106),(R u120 Z2911 120),Z4021⟩⟩,⟨⟨⟨Z87,Z4142,Z87,Z87⟩,(R u85 Z1157 85),(R u120 (R u100 Z2056 100) 120),Z3259⟩,⟨(R u1 Z408 1),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3609⟩,⟨(R u79 Z754 79),(R Z1574 u15 15),Z2753,Z3905⟩,⟨Z990,(R u108 (R u100 Z1858 100) 108),(R u121 Z2934 121),Z4042⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4165 u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1214,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3325⟩,⟨Z491,Z1496,Z2590,Z3665⟩,⟨Z817,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2823,(R Z3927 u76 76)⟩,⟨Z1032,(R u101 Z1896 101),(R u57 Z2953 57),(R (R Z4062 u91 91) u124 124)⟩⟩,⟨⟨Z261,(R u57 Z1242 57),Z2333,Z3425⟩,⟨(R Z538 u15 15),Z1519,Z2630,Z3746⟩,⟨Z920,(R u37 (R u1 Z1666 1) 37),(R u120 Z2887 120),(R Z3952 u112 112)⟩,⟨(R u85 Z1066 85),(R u101 Z1939 101),(R u121 Z3132 121),(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4128 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1112 85),(R u101 Z1998 101),Z3207⟩,⟨(R (R Z375 u16 16) u136 136),Z1335,Z2394,Z3545⟩,⟨Z702,Z1546,(R u120 Z2686 120),Z3866⟩,⟨Z956,(R Z1787 u36 36),(R u57 Z2918 57),Z4027⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4147,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1180,(R Z2086 u42 42),Z3263⟩,⟨(R u65 Z437 65),(R (R (R Z1445 u76 76) u91 91) u124 124),(R u121 Z2516 121),Z3613⟩,⟨(R u79 Z767 79),Z1583,(R Z2776 u56 56),Z3911⟩,⟨Z1001,(R u100 Z1867 100),(R u121 Z2938 121),(R Z4047 u124 124)⟩⟩,⟨⟨Z146,(R u120 Z1218 120),(R u37 Z2281 37),Z3352⟩,⟨(R u106 Z503 106),Z1504,Z2594,Z3689⟩,⟨(R u21 (R u1 Z849 1) 21),Z1641,(R Z2830 u56 56),(R Z3933 u76 76)⟩,⟨Z1039,Z1905,(R u121 Z2979 121),Z4066⟩⟩,⟨⟨Z284,Z1256,Z2349,Z3488⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1525,Z2643,Z3752⟩,⟨Z925,(R u101 (R u65 Z1692 65) 101),(R u120 Z2896 120),Z3956⟩,⟨Z1076,(R u37 Z1959 37),(R u121 Z3144 121),Z4089⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
