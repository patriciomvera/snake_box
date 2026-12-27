import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2749861 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 57349) (lf 57349)) (lf 127005338443943) (lf 35738289143840) (lf 1859683)) (node (node (lf 92919001325701) (lf 3260783) (lf 92919001325701) (lf 92919001325701)) (lf 3288719399) (lf 44535120437257) (lf 128108608430249)) (node (node (lf 10182981046451145162756) (lf 123156577386536) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 103916265447589) (lf 114912858284177) (lf 1859763)) (node (lf 18143888220177) (lf 16845873339) (lf 136903762026697) (lf 139654621561024))) (node (node (node (lf 11074117765) (lf 3309887) (lf 11074117765) (lf 11074117765)) (lf 216195324652584968) (lf 55530236715013) (lf 130307497435301)) (node (node (lf 1216014781417381894) (lf 126453501706256) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 16040583343) (lf 745549) (lf 15906676909)) (node (node (lf 118207768879239) (lf 116560447045686) (lf 118207768879239) (lf 118207768879239)) (lf 105015777091751) (lf 5839151123) (lf 16577781975)) (node (lf 123705863938201) (lf 4362575901) (lf 549490837693284378) (lf 3178765))) (node (node (node (lf 10134610055) (lf 3244363) (lf 10134610055) (lf 10134610055)) (lf 128104447385737) (lf 1026932878649892996) (lf 468430992672604198)) (node (node (lf 7674638247921714299016) (lf 139648178307096) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751766697) (lf 13758931085) (lf 131407143362735)) (node (node (lf 119307280507017) (lf 123158724870216) (lf 119307280507017) (lf 119307280507017)) (lf 106115288719529) (lf 1098997070630109380) (lf 17114816731)) (node (lf 10773132750418941878276) (lf 1564735) (lf 123709890863261) (lf 3244315))) (node (node (node (lf 22541666230281) (lf 3293535) (lf 22541666230281) (lf 22541666230281)) (lf 3288703013) (lf 127008023060679) (lf 66527500754985)) (node (node (lf 3556974611) (lf 1490998) (lf 3556974611) (lf 3556974611)) (lf 11289668611578937106450) (lf 14966972615) (lf 811059)) (node (node (lf 119859250946194) (lf 126458870415456) (lf 119859250946194) (lf 119859250946194)) (lf 7084382990303170461848) (lf 9076770979996205891734) (lf 69826371108926)) (node (lf 1026919682631049348) (lf 140200686117047) (lf 123710025162959) (lf 3211559)))) (node (node (node (node (lf 1204357) (lf 3309875) (lf 1204357) (lf 1204357)) (lf 127005875364007) (lf 106115557105825) (lf 15436906723)) (node (node (lf 110511187435657) (lf 3252619) (lf 110511187435657) (lf 110511187435657)) (lf 3154436111) (lf 468418346611163144) (lf 136904835899593)) (node (node (lf 47830433718291) (lf 100067638165556) (lf 47830433718291) (lf 47830433718291)) (lf 1098979476296319140) (lf 14027432137) (lf 16712114389)) (node (lf 53328528777233) (lf 16845856923) (lf 123709622395033) (lf 3219847))) (node (node (node (lf 1105927) (lf 3195205) (lf 1105927) (lf 1105927)) (lf 468400752277372936) (lf 11953940561512800755716) (lf 9003056068993060733092)) (node (node (lf 113811198713999) (lf 1245208) (lf 113811198713999) (lf 113811198713999)) (lf 35737416622097) (lf 1794253) (lf 69826438291535)) (node (node (lf 819738705199775878) (lf 126456051843126) (lf 819738705199775878) (lf 819738705199775878)) (lf 100617327796375) (lf 14295916691) (lf 16712114393)) (node (lf 106113677861009) (lf 95507501207548606221221916) (lf 14832853147) (lf 3178773))) (node (node (node (lf 13355901063) (lf 3178833) (lf 13355901063) (lf 13355901063)) (lf 8560118005452542083208) (lf 56630151028807) (lf 131407143297191)) (node (node (lf 1204243) (lf 100066027552796) (lf 1204243) (lf 1204243)) (lf 12953460909) (lf 6376005711) (lf 1958121)) (node (node (lf 828750302635278472) (lf 139651399532616) (lf 828750302635278472) (lf 828750302635278472)) (lf 136901614297257) (lf 52232641470487) (lf 8255283261)) (node (lf 95119098552453) (lf 69823350956087) (lf 1826911) (lf 3178785))) (node (node (node (lf 79790579942186610048679940) (lf 3195235) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3020201997) (lf 118211393151111) (lf 57731139051561)) (node (node (lf 5704687635) (lf 1753174) (lf 5704687635) (lf 5704687635)) (lf 12550856883) (lf 14966972559) (lf 2056437)) (node (node (lf 4093911069) (lf 139653278580836) (lf 4093911069) (lf 4093911069)) (lf 9150449853405299277976) (lf 119311441764553) (lf 17114587327)) (node (lf 56628003282983) (lf 864796144299327662) (lf 1008928926708973774) (lf 3162411)))) (node (node (node (node (lf 73733) (lf 3244349) (lf 73733) (lf 73733)) (lf 1035923583082487942) (lf 12953460897) (lf 55531981545509)) (node (node (lf 7379454317793297612932) (lf 85771570872336) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 4058562945784431820814) (lf 119310502125705) (lf 16712016041)) (node (node (lf 47832446984211) (lf 117659824472116) (lf 47832446984211) (lf 47832446984211)) (lf 34638307680279) (lf 123709085524113) (lf 16443416757)) (node (lf 53330676293657) (lf 4362575931) (lf 8265118743802991411352) (lf 3293443))) (node (node (node (lf 4764852231) (lf 3162439) (lf 4764852231) (lf 4764852231)) (lf 92919941079177) (lf 125908377215173) (lf 61029942616135)) (node (node (lf 44533509398537) (lf 105563317338136) (lf 44533509398537) (lf 44533509398537)) (lf 11215841098488869093392) (lf 5436448837) (lf 1648386740299874350)) (node (node (lf 2214797335) (lf 117660629778496) (lf 2214797335) (lf 2214797335)) (lf 9076653869361651925142) (lf 981902380739747986) (lf 9187586568371679461560)) (node (lf 1008911880453030032) (lf 106115557138605) (lf 14698569883) (lf 3293461))) (node (node (node (lf 22541129293831) (lf 3293521) (lf 22541129293831) (lf 22541129293831)) (lf 483373) (lf 56630687948871) (lf 9076843046387410583718)) (node (node (lf 1812127763) (lf 117658213859356) (lf 1812127763) (lf 1812127763)) (lf 11879653521) (lf 5302181903) (lf 1941681)) (node (node (lf 7969822190145161576584) (lf 136353669906516) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184565) (lf 47834259308566) (lf 8188166204)) (node (lf 125905424130181) (lf 11732417495893935570990) (lf 69825498701911) (lf 3293473))) (node (node (node (lf 92918464454791) (lf 3342697) (lf 92918464454791) (lf 92918464454791)) (lf 12685025453) (lf 1035941177416278150) (lf 136904835916005)) (node (node (lf 3556974597) (lf 2031736) (lf 3556974597) (lf 3556974597)) (lf 1482805) (lf 53331750412305) (lf 2056439)) (node (lf 103914654638221) (lf 8254890043) (lf 136904298930391) (lf 17114800321)) (node (lf 30239724199943) (lf 1144019321196298414) (lf 53332689952801) (lf 3309867)))) (node (node (node (node (lf 565253) (lf 3162431) (lf 565253) (lf 565253)) (lf 22542605918217) (lf 55530505183301) (lf 486445941139456036)) (node (node (lf 95118293082253) (lf 109960827043856) (lf 95118293082253) (lf 95118293082253)) (lf 12819226791) (lf 8560262138234951729288) (lf 7315693645)) (node (node (lf 10256777044238822162438) (lf 136351522422836) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 34088551858198) (lf 5839167571) (lf 16712130743)) (node (lf 10625756967207516209176) (lf 35738221977629) (lf 1794139) (lf 3178761))) (node (node (node (lf 9597689991) (lf 3293511) (lf 9597689991) (lf 9597689991)) (lf 128104984289447) (lf 117111747289221) (lf 56631493189671)) (node (node (lf 2951695233922430500872) (lf 123155503644696) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 11879702697) (lf 14027432133) (lf 17114718415)) (node (node (lf 17593863946248) (lf 136352327729216) (lf 17593863946248) (lf 17593863946248)) (lf 106115288719541) (lf 121510599237829) (lf 1007675)) (node (lf 29139809902597) (lf 864795044787683500) (lf 123709890977949) (lf 3227927))) (node (node (node (lf 40134925950983) (lf 3162463) (lf 40134925950983) (lf 40134925950983)) (lf 1532077) (lf 12027736550504854511622) (lf 66527500755045)) (node (node (lf 14161207443) (lf 136349911810076) (lf 14161207443) (lf 14161207443)) (lf 3959857203) (lf 4058707078566841466894) (lf 1007715)) (node (node (lf 1270064574820999186) (lf 126458199326806) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 106115288604825) (lf 122609976533143) (lf 69826438225983)) (node (lf 125906229436549) (lf 11732696719070832541742) (lf 12913153249393756520526) (lf 3260709))) (node (node (node (lf 110512261111943) (lf 3342701) (lf 110512261111943) (lf 110512261111943)) (lf 15906218149) (lf 57729259987013) (lf 15638257865)) (node (node (lf 5704491013) (lf 105564391079976) (lf 5704491013) (lf 5704491013)) (lf 32988906012708) (lf 53331750363153) (lf 2056419)) (node (lf 990895282853224602) (lf 3959840795) (lf 136903762043033) (lf 2040033)) (node (lf 10847144907794660253702) (lf 35738356162593) (lf 53332622835744) (lf 3244337))))) (node (node (node (node (node (lf 155655) (lf 3195187) (lf 155655) (lf 155655)) (lf 100616656707719) (lf 35738289045536) (lf 6913040483)) (node (node (lf 110511187370117) (lf 3285391) (lf 110511187370117) (lf 110511187370117)) (lf 4228259887) (lf 468418346611163204) (lf 16712016101)) (node (node (lf 10182981059645553131524) (lf 125355600674856) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 846777897163571364) (lf 15101206735) (lf 1728691)) (node (lf 35736342732825) (lf 12819325083) (lf 119311307448473) (lf 3162371))) (node (node (node (lf 13221601413) (lf 3326271) (lf 13221601413) (lf 13221601413)) (lf 468400752277372964) (lf 55531042086981) (lf 9003074085041039229124)) (node (node (lf 1216014783430647814) (lf 136349106503696) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1450033) (lf 745551) (lf 130307497500845)) (node (node (lf 118209782161559) (lf 117659958689846) (lf 118209782161559) (lf 118209782161559)) (lf 101717107859607) (lf 12470404365078758055954) (lf 16577781943)) (node (lf 106113677893777) (lf 4094074925) (lf 14967087323) (lf 3244301))) (node (node (node (lf 11208351879) (lf 3260747) (lf 11208351879) (lf 11208351879)) (lf 6789194545579406164104) (lf 1026937276964839556) (lf 495453140528185382)) (node (node (lf 7674638256168252850316) (lf 1277980) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318390276241) (lf 15906480269) (lf 1144045712428351662)) (node (node (lf 119309428007063) (lf 125357748158536) (lf 119309428007063) (lf 119309428007063)) (lf 106115288719513) (lf 1098999269653364932) (lf 17114816699)) (node (lf 10773348923201055662084) (lf 35738356244535) (lf 121510330736797) (lf 3277083))) (node (node (node (lf 40133852274697) (lf 3318163) (lf 40133852274697) (lf 40133852274697)) (lf 4094042157) (lf 118210990497927) (lf 57731273269289)) (node (node (lf 5704458259) (lf 1572928) (lf 5704458259) (lf 5704458259)) (lf 12282405043) (lf 16040714439) (lf 679987)) (node (node (lf 1286173) (lf 136354475212896) (lf 1286173) (lf 1286173)) (lf 9150449853405433594024) (lf 9076798002144061472918) (lf 572024230268092478)) (node (lf 1368103) (lf 140200686117039) (lf 140202833862871) (lf 3227943)))) (node (node (node (node (lf 1204359) (lf 3326259) (lf 1204359) (lf 1204359)) (lf 127005338427527) (lf 12953559201) (lf 1876069)) (node (node (lf 110512261177481) (lf 3187075) (lf 110512261177481) (lf 110512261177481)) (lf 7449468967) (lf 468418346611146760) (lf 136904835899561)) (node (node (lf 30238247673863) (lf 105565196386356) (lf 30238247673863) (lf 30238247673863)) (lf 1098981675319574692) (lf 114912724066449) (lf 16712114357)) (node (lf 53330676293661) (lf 9224227824150620029082) (lf 136904298930329) (lf 3227907))) (node (node (node (lf 1543577607) (lf 3227973) (lf 1543577607) (lf 1543577607)) (lf 468400752277356552) (lf 11953940565911115702276) (lf 9003074083391570215076)) (node (node (lf 113261375774854) (lf 92369177608216) (lf 113261375774854) (lf 113261375774854)) (lf 35737416605737) (lf 1794255) (lf 69826438291503)) (node (node (lf 963853893275631750) (lf 139650191573046) (lf 963853893275631750) (lf 963853893275631750)) (lf 105015642742935) (lf 14698602707) (lf 16712114361)) (node (lf 123705863905425) (lf 106115557187765) (lf 14967070931) (lf 3195157))) (node (node (node (lf 13356032135) (lf 3211601) (lf 13356032135) (lf 13356032135)) (lf 8560118009301034123400) (lf 56630687899719) (lf 9076870068535266394310)) (node (node (lf 188435) (lf 105563585773596) (lf 188435) (lf 188435)) (lf 11879686289) (lf 7449747535) (lf 1958097)) (node (node (lf 972865490711134344) (lf 117661971955796) (lf 972865490711134344) (lf 972865490711134344)) (lf 136901614297241) (lf 52232641372183) (lf 999532)) (node (lf 125905692598437) (lf 69823350956079) (lf 53332690034775) (lf 3211553))) (node (node (node (lf 79791760533807327459983364) (lf 3228003) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315234853) (lf 127007486173319) (lf 66527500509225)) (node (node (lf 1946361861) (lf 1835104) (lf 1946361861) (lf 1946361861)) (lf 12282388627) (lf 8781650092566125265038) (lf 2007267)) (node (node (lf 4093878285) (lf 136354877866086) (lf 4093878285) (lf 4093878285)) (lf 1531963) (lf 136903762043093) (lf 140204578824383)) (node (lf 30239321546759) (lf 1144019871287689398) (lf 1144037465621479630) (lf 3195179)))) (node (node (node (node (lf 2483101701) (lf 3277117) (lf 2483101701) (lf 2483101701)) (lf 1035927981531652230) (lf 7121298999747529801888) (lf 59930430971973)) (node (node (lf 9887797121270329483268) (lf 1179664) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879702695) (lf 8560262142083443769540) (lf 15638012073)) (node (node (lf 47832446984199) (lf 123157382692916) (lf 47832446984199) (lf 47832446984199)) (lf 30239992635415) (lf 14027399313) (lf 17114800375)) (node (lf 53330676293649) (lf 4094124085) (lf 9150593986187843240088) (lf 3318163))) (node (node (node (lf 2617434119) (lf 3211591) (lf 2617434119) (lf 2617434119)) (lf 128104447402149) (lf 117111478853765) (lf 57731273252903)) (node (node (lf 44533509529617) (lf 109961363914776) (lf 44533509529617) (lf 44533509529617)) (lf 11215908654132681342992) (lf 7315529805) (lf 17114718439)) (node (node (lf 1677910025) (lf 123158187999296) (lf 1677910025) (lf 1677910025)) (lf 9076626847213796245654) (lf 1744981) (lf 2056315)) (node (lf 1351717) (lf 106115557138589) (lf 16846119067) (lf 3326229))) (node (node (node (lf 40133315338247) (lf 3342673) (lf 40133315338247) (lf 40133315338247)) (lf 483375) (lf 56630687883271) (lf 9076870068535266164902)) (node (node (lf 3422740499) (lf 123155772080156) (lf 3422740499) (lf 3422740499)) (lf 12953460881) (lf 7449862223) (lf 1908945)) (node (node (lf 972878685320454280) (lf 139652204838996) (lf 972878685320454280) (lf 972878685320454280)) (lf 101716973658265) (lf 51682885550102) (lf 884796)) (node (lf 99517413499013) (lf 11732696719620923932726) (lf 69825498701903) (lf 3178789))) (node (node (node (lf 110510650499207) (lf 3178861) (lf 110510650499207) (lf 110510650499207)) (lf 15906250925) (lf 1035945575865442438) (lf 128108608659657)) (node (node (lf 5704458245) (lf 2080894) (lf 5704458245) (lf 5704458245)) (lf 4094074931) (lf 53331750395977) (lf 2023651)) (node (lf 121508719763613) (lf 4228341811) (lf 123709622509721) (lf 2089185)) (node (lf 56628540203047) (lf 1581121) (lf 6510329936) (lf 3326251)))) (node (node (node (node (lf 4630814725) (lf 3211583) (lf 4630814725) (lf 4630814725)) (lf 57727112241189) (lf 42336097181701) (lf 468429893160960036)) (node (node (lf 112710479126669) (lf 117657408552976) (lf 112710479126669) (lf 112710479126669)) (lf 11745419407) (lf 8560262142083443769480) (lf 7315693613)) (node (node (lf 100615582834835) (lf 139650057355316) (lf 100615582834835) (lf 100615582834835)) (lf 30239925518358) (lf 6107603027) (lf 17114783975)) (node (lf 10625756967207516209168) (lf 4362575925) (lf 6376087635) (lf 3211529))) (node (node (node (lf 10134560903) (lf 3342663) (lf 10134560903) (lf 10134560903)) (lf 101716705222821) (lf 125907840311429) (lf 61029808136231)) (node (node (lf 2951695242168969052172) (lf 125354526933016) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 106114751783057) (lf 14832771277) (lf 17114718383)) (node (node (lf 88520954929289) (lf 139650862661696) (lf 88520954929289) (lf 88520954929289)) (lf 101717107974313) (lf 9003002018649834406084) (lf 8523833435)) (node (lf 55528894308389) (lf 864795044787683484) (lf 121510733455517) (lf 3277079))) (node (node (node (lf 40133315338245) (lf 3211615) (lf 40133315338245) (lf 40133315338245)) (lf 1532079) (lf 118211393167559) (lf 57731273498697)) (node (node (lf 14161240211) (lf 139648446742556) (lf 14161240211) (lf 14161240211)) (lf 3557187603) (lf 14027448519) (lf 1007699)) (node (node (lf 102814874558611) (lf 136353804124246) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184553) (lf 9076798002144061571270) (lf 69827176546398)) (node (lf 810742502202318980) (lf 106115691405495) (lf 12913288357932669026382) (lf 3309861))) (node (node (node (lf 84122371432581) (lf 3162479) (lf 84122371432581) (lf 84122371432581)) (lf 15906349229) (lf 40136939708425) (lf 15638257833)) (node (node (lf 5704687645) (lf 109962437656616) (lf 5704687645) (lf 5704687645)) (lf 103916265447603) (lf 12396576851988690042896) (lf 2056403)) (node (lf 990895282651873420) (lf 4501284810151336230938) (lf 123709622493385) (lf 2040001)) (node (lf 10847144912193109417990) (lf 35738221944865) (lf 6510215200) (lf 3260721))))) (node (node (node (node (node (lf 141838207991812) (lf 3227955) (lf 141838207991812) (lf 141838207991812)) (lf 127005875314855) (lf 35738154827808) (lf 194620404039779)) (node (node (lf 110512261111941) (lf 3309935) (lf 110512261111941) (lf 110512261111941)) (lf 7449485359) (lf 360328107062231048) (lf 15638241481)) (node (node (lf 1237015) (lf 126455112319016) (lf 1237015) (lf 1237015)) (lf 9002857885867424759972) (lf 123709085573265) (lf 9224480056518695862450)) (node (lf 53328528777241) (lf 16845889723) (lf 136903762026649) (lf 3187075))) (node (node (node (lf 13221798021) (lf 3350935) (lf 13221798021) (lf 13221798021)) (lf 3837138962656239321096) (lf 55531042021381) (lf 9003074085041039229092)) (node (node (lf 96216999387271) (lf 139647641436176) (lf 96216999387271) (lf 96216999387271)) (lf 35737416622121) (lf 181425459019852) (lf 130307430383788)) (node (node (lf 118209782145171) (lf 123157516910646) (lf 118209782145171) (lf 118209782145171)) (lf 135802102669463) (lf 14430150867) (lf 16577650871)) (node (lf 123705863938193) (lf 4094074909) (lf 14832853203) (lf 3162383))) (node (node (node (lf 13355835527) (lf 3293515) (lf 13355835527) (lf 13355835527)) (lf 8560118009301034123428) (lf 1630279) (lf 128108608413863)) (node (node (lf 7674638256168252850312) (lf 92369446043676) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686313) (lf 1695823) (lf 1958125)) (node (node (lf 119307817394313) (lf 126457259802696) (lf 119307817394313) (lf 119307817394313)) (lf 136902151184567) (lf 1098999269854716100) (lf 16846119099)) (node (lf 10773348927599370608644) (lf 69823350956091) (lf 1008927827197329612) (lf 3293467))) (node (node (node (lf 40134926016521) (lf 3342687) (lf 40134926016521) (lf 40134926016521)) (lf 7315267629) (lf 127007083520135) (lf 66527500738633)) (node (node (lf 3557007379) (lf 1638472) (lf 3557007379) (lf 3557007379)) (lf 12550840499) (lf 13893165199) (lf 67076786634802)) (node (node (lf 33537319477275) (lf 139653010145376) (lf 33537319477275) (lf 33537319477275)) (lf 9150449853405433594008) (lf 9076798001593970114710) (lf 17114718431)) (node (lf 30239724216359) (lf 140200551866551) (lf 140202699612375) (lf 3309863)))) (node (node (node (node (lf 9798992004) (lf 3178813) (lf 9798992004) (lf 9798992004)) (lf 127005875298439) (lf 12953526449) (lf 59930162520133)) (node (node (lf 110512261243017) (lf 3219847) (lf 110512261243017) (lf 110512261243017)) (lf 4228243471) (lf 114912455614661) (lf 128108474212521)) (node (node (lf 47830433718279) (lf 109963242962996) (lf 47830433718279) (lf 47830433718279)) (lf 1098981675520925860) (lf 14027432081) (lf 16443547861)) (node (lf 35736342700049) (lf 1548349) (lf 136903761928345) (lf 3252619))) (node (node (node (lf 2617319431) (lf 3293509) (lf 2617319431) (lf 2617319431)) (lf 97318121824421) (lf 117111747322053) (lf 9003074085041038983332)) (node (node (lf 1187857) (lf 98966247473176) (lf 1187857) (lf 1187857)) (lf 26941055115281) (lf 14631420108) (lf 1648386740300070990)) (node (node (lf 963870385950048390) (lf 109964048269376) (lf 963870385950048390) (lf 963870385950048390)) (lf 7010591510958326464662) (lf 14430134419) (lf 16712016089)) (node (lf 123708011454617) (lf 106115557187741) (lf 16846151899) (lf 3227925))) (node (node (node (lf 1122313) (lf 3244369) (lf 1122313) (lf 1122313)) (lf 8560118009301034107016) (lf 47833655336967) (lf 9076870068535266394278)) (node (node (lf 417811) (lf 109961632350236) (lf 417811) (lf 417811)) (lf 106114751733905) (lf 6375989319) (lf 1958065)) (node (node (lf 972878685320454294) (lf 123159530176596) (lf 972878685320454294) (lf 972878685320454294)) (lf 106115288703145) (lf 51682885648454) (lf 8188166204)) (node (lf 99517145063557) (lf 69823216705591) (lf 69825498701915) (lf 3244321))) (node (node (node (lf 79791760605864921497911300) (lf 3309923) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315365933) (lf 127008023044231) (lf 13282128667113555558440)) (node (node (lf 3557007385) (lf 1867876) (lf 3557007385) (lf 3557007385)) (lf 12550824083) (lf 1712209) (lf 2007251)) (node (node (lf 270233571774644236) (lf 139653412798566) (lf 270233571774644236) (lf 270233571774644236)) (lf 4228358203) (lf 119311441764505) (lf 9408965512754617893054)) (node (lf 56628540153895) (lf 1144019871287689390) (lf 1144036915530088654) (lf 3244331)))) (node (node (node (node (lf 4630585349) (lf 3309885) (lf 4630585349) (lf 4630585349)) (lf 1384489) (lf 1613893) (lf 59930162274341)) (node (node (lf 9887797121271134789636) (lf 100065222246416) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12819243183) (lf 7969930299079227113608) (lf 136904835670185)) (node (node (lf 10256632912558071889926) (lf 125356405981236) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 34638307581975) (lf 15101206673) (lf 16712130791)) (node (lf 10625612834976674545680) (lf 4094124061) (lf 9150593986187843141784) (lf 3326211))) (node (node (node (lf 4764917767) (lf 3227975) (lf 4764917767) (lf 4764917767)) (lf 101716705222823) (lf 125907571875973) (lf 61029808365639)) (node (node (lf 1771031555610981269512) (lf 116558433779736) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 106114751783081) (lf 7315497029) (lf 16040911055)) (node (node (lf 18143619768329) (lf 125357211287616) (lf 18143619768329) (lf 18143619768329)) (lf 9076653869361651826838) (lf 5704925252) (lf 1040507)) (node (lf 29140078370853) (lf 106115557073053) (lf 9224371956933029675162) (lf 3162391))) (node (node (node (lf 22541666164743) (lf 3227987) (lf 22541666164743) (lf 22541666164743)) (lf 163831125229612) (lf 12027664488512367419398) (lf 9076870067985174806694)) (node (node (lf 10403111059) (lf 125354795368476) (lf 10403111059) (lf 10403111059)) (lf 1466419) (lf 6375989263) (lf 1712305)) (node (node (lf 1269787) (lf 123159664394326) (lf 1269787) (lf 1269787)) (lf 136901614280873) (lf 119311441748167) (lf 2089087)) (node (lf 125906229502117) (lf 11732696719620923932718) (lf 69825364451415) (lf 3195173))) (node (node (node (lf 92919001325703) (lf 3244397) (lf 92919001325703) (lf 92919001325703)) (lf 12684992677) (lf 1646665) (lf 128108608659625)) (node (node (lf 5704687641) (lf 98967321215016) (lf 5704687641) (lf 5704687641)) (lf 3557187621) (lf 44535388905489) (lf 2023635)) (node (lf 846764701413228684) (lf 4228341787) (lf 136903762043081) (lf 2089153)) (node (lf 56628540137479) (lf 35738356260913) (lf 53332622835744) (lf 3178801)))) (node (node (node (node (lf 11074084997) (lf 3244351) (lf 11074084997) (lf 11074084997)) (lf 26940786647049) (lf 55531042054213) (lf 486445941139210276)) (node (node (lf 918828891648401540) (lf 123154966773776) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452263) (lf 8560262142083443753096) (lf 1639370194458083372)) (node (node (lf 118207768879251) (lf 105565330604086) (lf 118207768879251) (lf 118207768879251)) (lf 34088551759894) (lf 5704933395) (lf 17114783959)) (node (lf 88521223381137) (lf 35738221912093) (lf 8255168603) (lf 3227913))) (node (node (node (lf 11208302727) (lf 3162443) (lf 11208302727) (lf 11208302727)) (lf 97318121808009) (lf 125908377182341) (lf 495453140528414790)) (node (node (lf 6493974569610265067656) (lf 126454038577176) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12953460911) (lf 14832738501) (lf 140203773452495)) (node (node (lf 101715631349911) (lf 116561655005256) (lf 101715631349911) (lf 101715631349911)) (lf 101717107974297) (lf 990910679573217476) (lf 8523833403)) (node (lf 55528088969221) (lf 864795044787617948) (lf 123709890928845) (lf 3293463))) (node (node (node (lf 22541666164741) (lf 3244383) (lf 22541666164741) (lf 22541666164741)) (lf 12483674284) (lf 127007486189767) (lf 57731273498665)) (node (node (lf 945853788618670227) (lf 1376296) (lf 945853788618670227) (lf 945853788618670227)) (lf 3959873587) (lf 14966989007) (lf 1007667)) (node (node (lf 120407060603027) (lf 139652339056726) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184537) (lf 8191327264458147414166) (lf 69827176546366)) (node (lf 1026919682631073957) (lf 140200686117051) (lf 12913288357382577635406) (lf 3326245))) (node (node (node (lf 92918464454789) (lf 3211631) (lf 92918464454789) (lf 92918464454789)) (lf 15906218125) (lf 44535120453641) (lf 136904835915977)) (node (node (lf 5704687621) (lf 116559507521576) (lf 5704687621) (lf 5704687621)) (lf 101716973740197) (lf 12396644407632502292496) (lf 2056371)) (node (lf 990895282853224588) (lf 12819341499) (lf 136904298930389) (lf 16711950529)) (node (lf 100617059377319) (lf 292768064666468384) (lf 15101206689) (lf 3309873))))) (node (node (node (node (node (lf 1106053) (lf 3277107) (lf 1106053) (lf 1106053)) (lf 127004935774343) (lf 12953575585) (lf 15504023779)) (node (node (lf 92919001391241) (lf 3342703) (lf 92919001391241) (lf 92919001391241)) (lf 4228243495) (lf 468414498119122952) (lf 15638241449)) (node (node (lf 30238247673875) (lf 139649252048936) (lf 30238247673875) (lf 30238247673875)) (lf 1098981675520925874) (lf 14027448465) (lf 16712114405)) (node (lf 35736342732817) (lf 12550824091) (lf 136904298930377) (lf 3195139))) (node (node (node (lf 882795696314450053) (lf 3178821) (lf 882795696314450053) (lf 882795696314450053)) (lf 468396903785332744) (lf 11953868503918762827780) (lf 8707908163813707907236)) (node (node (lf 113809185431687) (lf 85772107743256) (lf 113809185431687) (lf 113809185431687)) (lf 26941189333009) (lf 1695949) (lf 1957999)) (node (node (lf 118209782145159) (lf 125356540198966) (lf 118209782145159) (lf 118209782145159)) (lf 105015642841255) (lf 14698586323) (lf 2039929)) (node (lf 123708011454621) (lf 4094009373) (lf 16846135515) (lf 3211535))) (node (node (node (lf 11208417415) (lf 3342667) (lf 11208417415) (lf 11208417415)) (lf 8560081976655523119240) (lf 47834058006599) (lf 127008828350631)) (node (node (lf 7674638256168252833928) (lf 98966515908636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766673) (lf 5436465223) (lf 16040960177)) (node (node (lf 119309428007049) (lf 136352864600136) (lf 119309428007049) (lf 119309428007049)) (lf 101717107875993) (lf 1761367) (lf 139654822838458)) (node (lf 99517413531813) (lf 35738356211759) (lf 1008927827197264028) (lf 3326235))) (node (node (node (lf 40134926082057) (lf 3162467) (lf 40134926082057) (lf 40134926082057)) (lf 4094009381) (lf 127008023109831) (lf 66527500738601)) (node (node (lf 5704491027) (lf 1736788) (lf 5704491027) (lf 5704491027)) (lf 12148170899) (lf 16040845519) (lf 2023669)) (node (node (lf 4093878299) (lf 126459138850916) (lf 4093878299) (lf 4093878299)) (lf 9150449853405433495704) (lf 123709622509781) (lf 17114718399)) (node (lf 25841275035655) (lf 140200551833775) (lf 140202699579599) (lf 3326247)))) (node (node (node (node (lf 1089541) (lf 3195197) (lf 1089541) (lf 1089541)) (lf 819750800968704134) (lf 12953526433) (lf 59930162520101)) (node (node (lf 7379454313395251101828) (lf 83572547584016) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449600047) (lf 119310502125765) (lf 16712016073)) (node (node (lf 47832447000599) (lf 116560312827956) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 15101206729) (lf 16443547829)) (node (lf 53328528744465) (lf 35738222026805) (lf 9150593986187843240136) (lf 3260675))) (node (node (node (lf 4764803079) (lf 3342661) (lf 4764803079) (lf 4764803079)) (lf 101716168335525) (lf 125907840344261) (lf 1892455)) (node (node (lf 26940249612297) (lf 100065759117336) (lf 26940249612297) (lf 26940249612297)) (lf 35737416572945) (lf 1679437) (lf 1648378493358686254)) (node (node (lf 1253401) (lf 116561118134336) (lf 1253401) (lf 1253401)) (lf 9076653869361651925158) (lf 14698569875) (lf 16711884985)) (node (lf 1008911880453062800) (lf 103916399665309) (lf 14967070875) (lf 3277077))) (node (node (node (lf 13745036271623) (lf 3260753) (lf 13745036271623) (lf 13745036271623)) (lf 385069) (lf 56629748359175) (lf 8781695141208057757862)) (node (node (lf 679955) (lf 116558702215196) (lf 679955) (lf 679955)) (lf 12953460905) (lf 7449731143) (lf 1941713)) (node (node (lf 972878684850667656) (lf 126458065109076) (lf 972878684850667656) (lf 972878684850667656)) (lf 106115288703129) (lf 51682885648406) (lf 999484)) (node (lf 125906229469349) (lf 69823216672815) (lf 53332690001999) (lf 3277089))) (node (node (node (lf 84122371432583) (lf 3342691) (lf 84122371432583) (lf 84122371432583)) (lf 11879686309) (lf 963883583378350214) (lf 15638257893)) (node (node (lf 5704491033) (lf 1884262) (lf 5704491033) (lf 5704491033)) (lf 837769598330101906) (lf 53331750412361) (lf 2007219)) (node (node (lf 121508719730843) (lf 139654620758136) (lf 121508719730843) (lf 121508719730843)) (lf 4094124083) (lf 123709622509769) (lf 2089209)) (node (lf 56627600613383) (lf 1144019871287656622) (lf 1843297) (lf 3260715)))) (node (node (node (node (lf 303109) (lf 3326269) (lf 303109) (lf 303109)) (lf 26940786663461) (lf 46734412161093) (lf 486445941139456068)) (node (node (lf 86321394720901) (lf 105562780467216) (lf 86321394720901) (lf 86321394720901)) (lf 11879702671) (lf 8560226109437932765320) (lf 1941613)) (node (node (lf 10256777027746147745798) (lf 126455917625396) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 34088551858214) (lf 1728595) (lf 16712130775)) (node (lf 10625756950164750401552) (lf 35738221977645) (lf 9150593986187708924056) (lf 3350935))) (node (node (node (lf 4765048839) (lf 3260743) (lf 4765048839) (lf 4765048839)) (lf 97318121824393) (lf 125908377247941) (lf 61029808365607)) (node (node (lf 2951623176328392572936) (lf 117657945423896) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 97318524493969) (lf 5167947789) (lf 16040911023)) (node (node (lf 2214797321) (lf 126456722931776) (lf 2214797321) (lf 2214797321)) (lf 9076653868811560468630) (lf 121510599237843) (lf 1007707)) (node (lf 55528357437477) (lf 103915996946589) (lf 123709890978005) (lf 3211543))) (node (node (node (lf 40133852209159) (lf 3277139) (lf 40133852209159) (lf 40133852209159)) (lf 1433773) (lf 12027736546106405347334) (lf 1908841)) (node (node (lf 12013723795) (lf 126454307012636) (lf 12013723795) (lf 12013723795)) (lf 3691421747) (lf 7449731087) (lf 1071986469257216176)) (node (node (lf 1270046982634954770) (lf 125358687682646) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 136901614280857) (lf 119311441649815) (lf 69827243532351)) (node (lf 125905692565637) (lf 11732696719620923899950) (lf 69825364418639) (lf 3227941))) (node (node (node (lf 110511187370119) (lf 3309933) (lf 110511187370119) (lf 110511187370119)) (lf 11611185293) (lf 44535120453701) (lf 16712016103)) (node (node (lf 3557007365) (lf 100066832859176) (lf 3557007365) (lf 3557007365)) (lf 4094074917) (lf 53331750395921) (lf 2023603)) (node (lf 990879889489084556) (lf 8254906427) (lf 119311441666201) (lf 17114603713)) (node (lf 10846928735012546469894) (lf 35738356260897) (lf 6510329888) (lf 3211569)))) (node (node (node (node (lf 13221568645) (lf 3277119) (lf 13221568645) (lf 13221568645)) (lf 57727112224777) (lf 46734143692805) (lf 130307497681061)) (node (node (lf 918828892453732493) (lf 125353990062096) (lf 918828892453732493) (lf 918828892453732493)) (lf 12819226767) (lf 647245) (lf 15906676941)) (node (node (lf 100615582834823) (lf 109963377180726) (lf 100615582834823) (lf 100615582834823)) (lf 101717107957927) (lf 6107619411) (lf 17114783927)) (node (lf 106113677893785) (lf 4362575917) (lf 6376087579) (lf 3293449))) (node (node (node (lf 13355786375) (lf 3195211) (lf 13355786375) (lf 13355786375)) (lf 101716168319113) (lf 954875284611965060) (lf 495453140528414758)) (node (node (lf 7674566190327676371080) (lf 136349643374616) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702673) (lf 15906480325) (lf 140203773452463)) (node (node (lf 101715094462601) (lf 117661166649416) (lf 101715094462601) (lf 101715094462601)) (lf 136901614297269) (lf 1098999269854716114) (lf 8255135803)) (node (lf 55528894341157) (lf 864795044384964764) (lf 123709890928797) (lf 3326231))) (node (node (node (lf 40133852209157) (lf 3277151) (lf 40133852209157) (lf 40133852209157)) (lf 1417261) (lf 113812943986823) (lf 66527500755017)) (node (node (lf 1946361875) (lf 1474612) (lf 1946361875) (lf 1946361875)) (lf 3691405331) (lf 14027448463) (lf 811091)) (node (node (lf 119859250954395) (lf 125359358771296) (lf 119859250954395) (lf 119859250954395)) (lf 136901614182553) (lf 9076798002144061571222) (lf 69827176415294)) (node (lf 1026915284316102788) (lf 106115691372719) (lf 123710025195735) (lf 3162407))) (node (node (node (lf 110510650499205) (lf 3244399) (lf 110510650499205) (lf 110510650499205)) (lf 1433647) (lf 57729796874309) (lf 136904835915945)) (node (node (lf 10182836931263069306884) (lf 117659019165736) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 103915996995749) (lf 14027448521) (lf 1859795)) (node (lf 1318945) (lf 12685107355) (lf 123709622493337) (lf 1843393)) (node (lf 96218610196615) (lf 35738289143856) (lf 8302034753247350751392) (lf 3326257))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15324b8c44b0a99 0xcd24b9c4510b9e 0xc32196c32d0dee 0xedc181c3030dde) (w 0xb8c198430d83a6 0x25d60e68302866b 0x153a4bbc7350ebd 0x9dc0ba49798a32)) (q (w 0x1b6c29a497b84ea 0xf8c12e497d8e96 0x1b6c3af43dd87ba 0x1dc041800c87c7) (w 0x2606260809c92ff 0xecc4c1c34f060d 0x1c742f3855a930b 0x1904370831a930f))) (q (q (w 0x262e22585529313 0x189e31386eb0c59 0x9541e781e5062d 0x1e343e987ed0386) (w 0x143c1878b0f0a 0x1bdc380864c8c5b 0x5f41bf8160931b 0x1b7418c498f82ee)) (q (w 0x264e371854e9323 0x14f62a286ed0a79 0x157a2a2c2d70631 0x1c8423849958e3a) (w 0xc1a4cbc55d0abe 0x158a4ccc30b047e 0x116c2aec55d0dea 0xc9418345638bc2)))) (q (q (q (w 0x10cc2a043258dce 0xd4c1a788f89337 0x267e301863c933b 0x26862c2858d1279) (w 0x26844a3858312a1 0x22cc2c088b49343 0x20fa4d0c9a1117e 0x6b447549a3911a)) (q (w 0x269e36f861a934b 0x26a64968583125d 0x26ae47c83471239 0x26ac1a1835911ed) (w 0x22ac1a088b09357 0x15824d5c9ab115e 0x1b6c3ad49ad88c2 0x22c24d8c54d135f))) (q (q (w 0x26ce4ce88ab069a 0x26d649685891265 0x26de4a4858912c9 0x26e6472858911d5) (w 0x1d7a4ddc7110a7d 0x19644af49bd8792 0x27060cf88c2937f 0x1edc08a49c391c6)) (q (w 0x271e0e3825c938b 0x45a4e4c6f7060d 0xb0412e49cb8f6e 0x273e1ac88dc939b) (w 0xa261468289062d 0x1ef24e8c42d0a79 0xd6447a47938f26 0x21123dec99d1216))))) (q (q (q (q (w 0x95425287f110c6 0x274e35d825c933b 0xc1a4eac2030665 0x135c4d849d785ce) (w 0x1a5439844d789a2 0x2766231800c9363 0x1fca4edc1c70605 0x15823f9c2550f2e)) (q (w 0x149429f49dd8dda 0x278638f833093bf 0x24424f1c6e10c35 0x1ee24f2c8ff06a6) (w 0x1bbc19947b99112 0x16ec2e184ac93cf 0x23d41a3890893d3 0xd4c19e88f693d7))) (q (q (w 0x12e424d49eb93d6 0x1e5c3df49ed8932 0x27be137825c8f7f 0x27c621685c30a79) (w 0x242a4f9c3e504b9 0x9324fac913035a 0x67c49949f7859e 0x68447549f98342)) (q (w 0x27f60d0814a93f7 0xcca4ffc73b0ebd 0xcca500c6f50e06 0x1fc412a4a038e3e) (w 0x1a04103824a8fe3 0x281e27186c2940b 0x168c504c4bd0959 0x14bc0ae85b49417)))) (q (q (q (w 0xb040e3824c941b 0x48408e800c941f 0x284e0cf81529423 0xcca50aca1111d1) (w 0x46c0064a178e4a 0xb3c1254a19823e 0x28644954a1b8d26 0x83c12d82ee943b)) (q (w 0x1d1a177c35b06a2 0xe943a74a1f8b4e 0x288e4f4853e9443 0xef424e801d0615) (w 0x34216853d0976 0x1c0c2938529095a 0x289e2d38704944b 0x10b400684ad05ce))) (q (q (w 0x28942a0853f0866 0x28a64f884ac944b 0x1b5a515ca230a4e 0x2240a54a2d8d4a) (w 0x28c63bd8930945f 0x282e2a08a0b0a7d 0x1d3a519c76f12a5 0xcfc4574a358e6a)) (q (w 0xd5c4844a37915a 0x100a51bca370696 0xf2418b4a398792 0x28f63bd892e9477) (w 0x28fe14c82930825 0x28d2520ca0b132d 0x10c43144a438736 0x291e3a28704948b)))))) (q (q (q (q (q (w 0x292621685090939 0x95c12d8a2b1449 0xd441aa833f041e 0x289638485810e62) (w 0x292e29285a70a7d 0xd8417780d71481 0xbbe2928709063e 0x83c3b8825b0e8d)) (q (w 0x268c43e477186c2 0x288a520c6af094a 0x2936025846f0a4a 0x174451d86dd1379) (w 0x2946444878a949f 0x2102529c1bb0445 0x2946252800514a2 0x271252ac6970e99))) (q (q (w 0x1e2600287870f12 0x1c1419883850e8d 0x271c18449c585d6 0x296616b82f894af) (w 0x186252dc8891081 0xb8c1844a5d8db2 0x29862e8854c94bf 0xc5a531c2e504b9)) (q (w 0x6ec30d4a6585ae 0x1e563cb879494cf 0x9323cbc2e701b9 0xd540e786250da2) (w 0x1c141c0830494d3 0x934162825d05ca 0x14d436f861694d7 0x29be171830694db)))) (q (q (q (w 0xe341cd88ad146e 0xba43824a71861e 0x29d6174825c94e7 0x299253bc5190a99) (w 0x6442fb4a798792 0x29f638588de94f7 0x29fe49a841d1259 0x83a540c69f0c45)) (q (w 0x97211ac293046a 0xe6c2024a838e86 0x17440878552950b 0x2a260828138950f) (w 0x14d2545c669044d 0x13b42fd4a8d883a 0x2a4639a874a951f 0x1894549c6970e95))) (q (q (w 0x2a5e1cd874e952b 0x1e343f6c7ed04a9 0x1254cc0050f16 0x188a3c5c78d0f16) (w 0x19a4243478d8e0e 0x10544be4a9b80ce 0x2a7631286290d2e 0x121a54fc33f11bd)) (q (w 0x19c3348aa1883a 0x2a9628c8a609547 0x76425cc4b9087d 0x1d2c34b86250dae) (w 0x2aa65498622954f 0x1cd41b08aa70e6a 0x12e21b0c3f30a66 0x2a9e31286d7004a))))) (q (q (q (q (w 0x12b4555c52b148d 0x2ab6350869f04ba 0xc7c5568aa70c45 0xd8629983610412) (w 0x9bc557c02503b5 0x83c3128623067e 0x1c541b082930da2 0x107448a43618e56)) (q (w 0x245454d8ab1921a 0x2a5c22288f5121a 0x2ad62228a9a9567 0x23da55bc7f3110d) (w 0x28ec4934ab99476 0x247a55ccab9156a 0x14d43718ab91476 0x21f444687869573))) (q (q (w 0x42c2e986af000a 0x26f618e89bd0eba 0x2aee493841d123d 0x3cc55d83c91379) (w 0x83c13f8ab901c6 0x18bc1b08ab3067e 0x1924322804b03c6 0x119c23087350c8e)) (q (w 0x18a455843619152 0xc5c3718535082a 0xd5411789090792 0x1cac54b8361040a) (w 0x1cd4323864503c6 0x12d43a5436188c2 0x26f654786d68e57 0x64420182a31526)))) (q (q (q (w 0x29d41984ab38e6a 0x2a4c3c64ab98412 0x2af620a86470c8a 0x1c2c19a85570e61) (w 0xf2455e8ab11576 0x1c5454b8ab30782 0x118439a86490c8a 0x2ae41938aac9567)) (q (w 0x1e32193c6a10412 0x83a553c707154e 0x18945538293045a 0x1914025874b0d2e) (w 0x118439a86470c92 0x2712553c7070a66 0x94006843f0952 0xc9c4e2c78d0c4a))) (q (q (w 0x1cc42ab8555154e 0x191402587150e0e 0x14cc23384610c8e 0xe1412e43278eaa) (w 0x7741718705066a 0xb8c18241dd84de 0x2ab60338228954f 0x243448a88f50cd2)) (q (w 0xa8c1388aa701ea 0xba41c28704957b 0x2ae6104825d1572 0x15544de81dd157a) (w 0x78c38a87290aae 0x118432386490c8a 0x77610482050322 0x243448a8ab511e9))))))) (q (q (q (q (q (q (w 0x2a5c19384611566 0x1b8c29a47298e6a 0x81448483c9062e 0x2a5c55981e30e52) (w 0x8dc53547298e6a 0xb9c0064237845a 0x29ae1838975122b 0x64410082371379)) (q (w 0x83c14989bc846f 0x1cc42aa81dd046e 0x12c38a87290e16 0x64432386490c8a) (w 0x80412e41dd864e 0xc9e1db83af046f 0x22a41b08a9303b9 0x1c1c4e241dd8e6a))) (q (q (w 0x1c1c39885570aaa 0x15561e0875c86c3 0x1ca6212841f1285 0x10fa4dec1d5154d) (w 0x18a400f89c5897e 0x1c2c0e78a690c4a 0x83c19f83609567 0x12a4382874704b6)) (q (w 0x3421f852d05ce 0x12c3c68625004a 0xcfc52f43618e0e 0x2af63bd88e294bf) (w 0x1dbc1b041dd83ba 0xd863838625039e 0x1c1455fc7330e95 0x764006852d05ce)))) (q (q (q (w 0x2b0634b87070096 0x2294561c4f90bf5 0x24ec4a480c10322 0xa4c3bd876f0d9e) (w 0x8c52f820f0536 0x18a425f843f003e 0x12c1b08ab31582 0x1dec49d43618e0e)) (q (w 0x2ace3b7891a8d9f 0x1c540ee836101ea 0x14cc45486470c8a 0x3d4454436188c2) (w 0x2b1637083169583 0x121a563c6d90c2d 0x21042524ac980ce 0x2b2e1d5825c9083))) (q (q (w 0x2b361db83af04b9 0x232a567c35514d6 0x1dbc46d4ad1959a 0x295a56acacd15a7) (w 0x29aa52bc6fd0702 0x12c100835515aa 0x1b6c3a74ad58e16 0x241a56cc53515af)) (q (w 0x1dbc4a489691546 0x3bc230844515aa 0xd8456081dd1566 0x9641f441dd9152) (w 0x2a8e13a830686c3 0x232a56ac33f0669 0x1d7a56dc191030a 0x1e0c0024add8dba))))) (q (q (q (q (w 0x1e1608587838f0a 0xcfc56fcacd060d 0x6142fb4ae185c6 0x2b96087855095c7) (w 0x237a573c1050aa5 0x2bae3858ae981ea 0x2b92576ca4f1565 0xf0456a4aef8a32)) (q (w 0x3bc46d4af1820a 0x246c495820915c2 0x2bac2228aef0ede 0x3d428c844514c2) (w 0x2bce2e485f695d7 0x83a570c20915c1 0x42c09c4acf959e 0x22a457588e895eb))) (q (q (w 0xba41c541dd83ba 0x1abc1e28ab695d7 0x2bde3ad875f051e 0x2a2a57cc2d70635) (w 0x2bc41f14a8b8376 0x2bc62e88a610aa6 0x289257dc04d0271 0x1914025871508ba)) (q (w 0x16043984a258c8e 0x150c00f800c95fb 0xc24126870305ce 0x2bfe53581c704e2) (w 0x734580c5290019 0x2bfc53183090e0a 0x129c2558acf0b8e 0x295c2b5858108de)))) (q (q (q (w 0x8041aa8a6b0e62 0x191c3228715040a 0xc6a531c04b0e16 0x1d1a567c5510dc6) (w 0x11bc2558aff8ede 0x10f43144b038096 0x2c1e0068a2d160b 0xc0458187050a52)) (q (w 0x1924322871505f6 0x96c12b870b0c8e 0x11bc26d84a70526 0x2c1a17dc04b144a) (w 0x129c1848b0385ce 0x2c1e385846f09b6 0x34584c1d91459 0x129c38285291617))) (q (q (w 0xbfc385846f09b6 0xa4c51282fb160e 0x1914324864704ae 0x154217dc7150096) (w 0x2bfc17d42ff8dc6 0x289423784ab04b6 0xd441de42fb8096 0x15ac2928a230e62)) (q (w 0x191438a82fb08ce 0xbee12d82570e16 0x169c38282e70251 0x15042af84bd095a) (w 0x15ac2928a0b0a7e 0x1c2c323871508ce 0x2c2a505c2090096 0x1c2c183830305ce)))))) (q (q (q (q (q (w 0x2c0e17e8b0295ff 0x14a42a086210dad 0xc2c584800d03be 0x191457f872f1606) (w 0x298c38586470c92 0xbec14982570bde 0x282c23784db094e 0x24c217dc04b144a)) (q (w 0x101449d4621880a 0x289603381389417 0xa8c3108af11415 0x340ec86a50dae) (w 0x2b6c3b687050a52 0x9741d5838106fa 0x129c26d84e115c2 0x15ac2c0838d08de))) (q (q (w 0x297c398830704ea 0xbec107833f05c6 0x17bc38a844514c6 0x191c32486450096) (w 0x239a17dc70b1152 0xbee17d81dd83ba 0x1c243bd8a231195 0x292c3b846219442)) (q (w 0xbbe1ad82ef0e0a 0x2a5c292856b0c41 0xd6e0ee84670e6a 0xd6c5438a791461) (w 0xd6e22281e31152 0x12c23785811455 0xd6c47046218e12 0x1dc604c80c286b7)))) (q (q (q (w 0x2932505c6dd0e9d 0x188631084610ad6 0x28ae1ad876f1255 0x2b3a310c7090c41) (w 0x1dbc4ae8a4b821e 0x78c222862108ce 0x22a4515835b03ba 0x28ac1ad8ad29457)) (q (w 0x30a1adc8a901da 0x10f429e4a2b8596 0xc8c579855e949b 0x1c542b585250e62) (w 0xd6c0ee87090c8a 0x298e55e88a90322 0x2af41cd87330e9d 0x5ee0bd88c2959f))) (q (q (w 0x2b86472806711b9 0x10141518a550dad 0x23cc39a81910736 0x191432488a909b6) (w 0x2bc60338a8a94ab 0x1c1252ac76f14a9 0x17da581c52905d6 0x295446f4b078ba2)) (q (w 0x242a52acabd05f6 0x81447c4aed95da 0x2bcc4cb4b09923a 0x11bc2b585250646) (w 0x28d455949978096 0xbbc4854b0b8742 0x231c0c289971616 0x15ac3988a630c42))))) (q (q (q (q (w 0x22a4323846f0a4a 0x77452a870905f6 0xbbe38a804b0c8a 0x2442463c5d11565) (w 0x78c1ad89091496 0x118417d88a9088a 0x231c2fb435b85de 0x22a4488890b0322)) (q (w 0xd6c1a2846105f6 0x1c5417785810e62 0xbee0ee87090c8a 0xd1617d80ed1151) (w 0x1c1428b8a6115a5 0x18841a28acf11a2 0xc7c2308647088a 0x16043988a5506b6))) (q (q (w 0x1c24322871505de 0x2fa0eec2fb03ba 0x56c1f642ef80f6 0xd16082814885f7) (w 0xd6e2c287090e61 0xe6c310ca3511e5 0x238a463cabd0c8f 0x2adc35749979486)) (q (w 0x298e265828f14ab 0x157a567c35f06b5 0xe1c3824ad38a4a 0x163439843878712) (w 0x12944d1885a8713 0x2f2585c5dd1347 0x25c1774b0d8536 0xdfe1bf83b885df)))) (q (q (q (w 0x15421dcc08d02a5 0xabc2024b0f820a 0x2c4e1d288ca9623 0x231a58ac6db0a99) (w 0x1c2c39848c78ede 0x2c6646f8b1786ae 0x77432287150af2 0x2bb44884b1b918e)) (q (w 0x78c51b835706ba 0x2c6c46381dd025e 0x11145528ab286bb 0x7741ae835b121e) (w 0x2c6c48887150c8a 0x298436748c7918e 0x2b2a367c4450a32 0x1b3c518490f8762))) (q (q (w 0x9d41de46cf9636 0x28f43b786ce9223 0x1c54322835d06b6 0x293c51946cf83ba) (w 0x28c60f182091242 0x233c0c58b071465 0x252c3678a31159a 0x231c1ae835b1636)) (q (w 0x1b3e0ee87150c8a 0x83c0e9829315fd 0xc1c17382e3001a 0x28c63858a6b0606) (w 0x1dbc4748aa511e5 0x136c51886cf088a 0x2c5c2c6846f094e 0xd7446381dd1636)))))))) (q (q (q (q (q (q (q (w 0x1c5402586450c92 0xeec12c83be83bb 0xeee2c58b1686bb 0xefe0ee877912c9) (w 0xefa322c5250a81 0x1c2457e43bf8ede 0x1c242b587308d9f 0x28c614d80aa918f)) (q (w 0x18f2347c68f0e61 0x1942519c5510dbe 0x28de38a86710c0e 0x28f61ed83df04b9) (w 0x293e00480070255 0x156a535c6bf04b9 0x177c2ad4ab38bc2 0x14b42b04acb8a56))) (q (q (w 0x32576c725024a 0xed412e4afd824a 0x223441443ad875a 0xcca414c84b076b) (w 0x267257fc0490096 0x190258dc6a90d56 0x143c24e4b1d8dbe 0x2c86303864c963f)) (q (w 0x542591c67d0e61 0x741844b25807a 0x47c1084b2782a6 0x2ca619783310526) (w 0x1952595c08302a5 0x25da596c6a7088a 0x1c1c3984b2f8782 0xc1c1be89109663)))) (q (q (q (w 0x82419749118612 0x2cd658e85509667 0xcba59bc4450c81 0x2b4a59cc71f07c2) (w 0x741814b3b8ace 0x19ac3308944967b 0x2d062b98150967f 0x27ba5a1c44b0aa1)) (q (w 0xfc32849ef852a 0x1bac3808304968b 0x2d263598654968f 0x2d2e37587010611) (w 0x125a6c7110c89 0x1c8432847958f2a 0x2d46303866f169f 0xcca5a9c0650915))) (q (q (w 0x112c3214b55841a 0x2d661be83ec96af 0xef24f9c3e713e5 0x7641844b5b84b6) (w 0xa741974b5d8e1e 0xcd414c833296bf 0x180c31f4b6185c6 0x2cce3918b3296c7)) (q (w 0x2d625b2c7230669 0xc225acc33516c2 0x1c0964aa39546 0xe043824b678012) (w 0x2dae4f9833496d3 0x19025b6c02102f9 0x2dc62258b6f8c06 0x2d661718b59060d))))) (q (q (q (q (w 0xcd25b5c71f16d5 0x77a5b9c3e10e3e 0x2dd618485410862 0x188a5bbc047065d) (w 0x192a5bcc69f085e 0x7c2a04b7b8c0e 0x2dfe39a875c96fb 0x235a5c0c3a11191)) (q (w 0xe844664b838742 0x129452d882a970b 0xb9c0964a5b8852 0x9dc0ef4b8785c6) (w 0x8c4c04b898042 0x10e0218a309303 0x2b522b1c56f0ac5 0x1c2c52f4a318e32))) (q (q (w 0x231e38b88c695ab 0x2d325b9c33916e5 0x1bdc1924b4d8ada 0x2e2e1a78a12864b) (w 0x283a502c0791409 0x1c345224a0f869a 0x29be19f8a6e948b 0x2c12177c19d05dd)) (q (w 0x1c442a04b058e1a 0x2dc632d8b70971b 0x135a52bc6e914ad 0x1c8c55c44d78bae) (w 0x29a63858a689573 0x123c8c7910009 0x1e3c00247878f0e 0x1e3e3f48254800b)))) (q (q (q (w 0x9523f4c7eb04a9 0x201417042558fde 0x1fbe40382e08fd7 0xb82401c80305c1) (w 0x200417048059012 0xb8640582e09003 0x1292403c83d0949 0x210c2524809907e)) (q (w 0x20f642284a49017 0x148a252c8470949 0x215c291483f90aa 0x210e43586048a47) (w 0x1812422c86f0c09 0x21b4302484790d2 0x1816433860490ab 0x1e9240cc88b1031))) (q (q (w 0x222c3da47a59116 0x1f7e44587de8f6b 0x2162418c88b1061 0x222c43d48579116) (w 0x1e3e445878e90b3 0x201a400c88b1001 0x222c30248079116 0x1eae44687aa8c0b)) (q (w 0x203a3eac88d0fa9 0x22343c3480f911a 0x1fa644687e88f0f 0x2022401c88d1005) (w 0x22344234809911a 0x1e76444879c908f 0x1f5a3d6c8890f59 0x22243f147d79112)))))) (q (q (q (q (q (w 0x20ae444882a8fc7 0x1faa41ac8891069 0x222441f47eb9112 0x210e4448842907f) (w 0x22023ecc8830fb1 0x220c3fd48679106 0x20de44188368ff7 0x12427c883109d)) (q (w 0x220c12a40059106 0x202e441880a84ab 0x1ec23cfc8630f3d 0x218c3e247b190c6) (w 0x1f4643187d08f8b 0x20e2416c8631059 0x218c428483990c6 0x2186431886090a3))) (q (q (w 0x20f23c8c8630f21 0x2094411483d90c6 0x1f7641287dc9047 0x1f9a3e3c8250f8d) (w 0x20943d947e7904a 0x205e41288168f67 0xb823ffc8250ffd 0x1c2c53742e1904a)) (q (w 0x218e3458a68904b 0x1bfc3a986970c55 0xbe2434c70d0a82 0x32435c1bb13c6) (w 0x199c4a1486d8866 0x10c424e486f8cd6 0x2206287887b8d0a 0x814441c7230ca1)))) (q (q (q (w 0x222e488832e9113 0x189417286a10779 0x1c3c5a583030612 0xc1a446c687039e) (w 0x1bf43a18aa3077a 0x73c173830893c7 0x29be4f989e094d3 0x126a5c7c3990809)) (q (w 0x26725c8c50f0d26 0x186c1328b93896a 0x11343c54b958c32 0x153c2a98521172f) (w 0x25a420e89489733 0x2e7608f800c9737 0x25a25cfc1cd0611 0x23925d0c9490cca))) (q (q (w 0x247a5d1c8ed0cca 0x278a5d2c9270cca 0xf944f749e38dd2 0x26341258249065e) (w 0x81438f86b30cf6 0xa5414f80bc974f 0xc0c5c4817c9753 0x186436c874a9757)) (q (w 0x147428d8a50975b 0xc0c0d9861a975f 0x15925d8c5350dbe 0x7bc54c4bb38b92) (w 0x78c1114bb583d2 0xb8c553832f0366 0x2ee61728306976f 0xaee16382bb04b9))))) (q (q (q (q (w 0x2e24115804d018d 0x1e2a5ddc2150366 0xf042094bbd820e 0x27fe2e689fe977f) (w 0x2d8a068c0d102b1 0xc541144bc183da 0xb7454c4bc38272 0x7ac0718a98978b)) (q (w 0x8ac11481b7037a 0x2f2615d8894978f 0xaee2068bb90575 0x4645dcc0050f75) (w 0x38c5e6c0331797 0x2f3e09c822901e6 0x2f4644a81a31191 0x2ede3928339176d))) (q (q (w 0x1e525e9c1310631 0x4e407980e30216 0x17402a879497ab 0x2f660718bd517af) (w 0x1e5416e81070631 0x6dc0f581e50fe6 0x2f6e1158229037a 0x41c5eec2df0631)) (q (w 0x2f7c5eb8bda97bf 0x2f6e0f287ec97af 0x17da5f0c33911c1 0x7ec1114be38b9a) (w 0xf4c12983d697cb 0x23841f088f287a7 0x2f9e19c8aa687af 0x1b925f4c6e30631)))) (q (q (q (w 0x143d74beb8c1a 0x2fbe13781de97db 0x8a406f80eb1799 0xce41834bcd8272) (w 0x7b43204bf185c6 0x2fd622d898697e7 0x122a5fbc6dd062d 0xc6a5fcc067083a)) (q (w 0x7ac5e24bfb83d6 0x2f7c18e831901e6 0x2ffe0c288c297fb 0x1fc2568501018d) (w 0xce41984c01812e 0x68e0d188929807 0xc6c5dec10b1779 0x301416f8102980b))) (q (q (w 0x301e3d68227037a 0xea2604c1270019 0x30363c78c0b901a 0x38c3c5437186e2) (w 0xc6c3f681eb01e6 0x3032607c6dd0e72 0x2ff4607874f06da 0x85c60387ec97fb)) (q (w 0x1b6439c8619043a 0xf5412a881e980f 0x1d2a608c36d181f 0x11021b8c75306e2) (w 0x14fa609c4c10046 0x1cdc5854c158ad2 0x1d7260bca350e9e 0x20f458587f106da))))))) (q (q (q (q (q (q (w 0x306e39c874e9833 0x1e443ed4c1d872a 0x1db2610c1c5183f 0x1c444cd4c238e3a) (w 0x309e0938afc984b 0x30a614182850eb9 0x30ae14182850ec1 0x212a616c6dd17a5)) (q (w 0xb8c1b34c2f9012 0x89a618c3030616 0x30ce02a81390066 0x13ea61ac0ef1185) (w 0x4c418e4c37985e 0x30ee28d8a8c9873 0x30a261ec1b3044d 0x2fde141828117ee))) (q (q (w 0xacc61fc78f0fe9 0x310e1e683169883 0x311639084610ab5 0x310a623c45b0959) (w 0x15a42af4c4385ba 0x1b843204c498a4a 0xacc3ff84a49897 0x1d2c61482630d32)) (q (w 0x1cd451a85cd0ba6 0xecc5f084128fff 0x2ffc4718c4d87ae 0xc72627c19102fe) (w 0x2ff4628c2830502 0xdc25fec2650262 0x1d2c1318c2d0506 0x1ffc6278bfd0ea6)))) (q (q (q (w 0x6440c282a305e2 0xdbc3724bfd831e 0x31041b78bd2985b 0xc5a629c2651822) (w 0x301c10b8c558506 0x1d2c5d682630dba 0x314c3a74c078ea6 0x314e1328c410e72)) (q (w 0x6f41d4878b1021 0x42c36e82270e9e 0x2f7c18e8317026a 0x4d612982830502) (w 0x313c603826518a6 0x6440c78bfd0ffe 0x2ff615182f1030a 0x30a43ff83911339))) (q (q (w 0x17ec2648a3504c6 0x1cd43a586990b9a 0x183c32086ae980f 0x30cc01980351832) (w 0x18409c80e30232 0x28d41318c29180e 0x20f4442880b0f76 0x1cd43a586990b9a)) (q (w 0x12945ec85fb0992 0x1a642e685fb0992 0x40a62bc7350e96 0x464000899d072a) (w 0x201c40587a90f76 0x301c03081390196 0x17342fd84c905e2 0x1a6451a82631852))))) (q (q (q (q (w 0x301e62b87350e96 0x31663aa83f30f01 0xb7435786030dc9 0x20f4442899d1832) (w 0x4e4065880b0a46 0x301c62c87ff00c2 0x30a4131869918ae 0x1cd451a85cd0e96)) (q (w 0x1ffe2fd84c90bde 0x1a6428d8a8d09f5 0x215c428874b0bba 0x31043fa87fd0e72) (w 0x1d4a405c4c90566 0x306634d8c0784c6 0x204c20e884f09f5 0x3bc28d83a90a6a))) (q (q (w 0x17ec2648b0b182e 0x1a642118a6c909f 0x202c129884e98af 0x202e62b85fb1832) (w 0x1fc420e885109f5 0x305c28d83910a6a 0x306a427c4c91616 0x213c2fd4c598722)) (q (w 0x315c60c880b054a 0x2f2c18986e49017 0x18543068c33044e 0xdc439b851b0a6a) (w 0x3cc07780e31616 0x18415782a70272 0x132460c8c571016 0x2f0422c480b8bf6)))) (q (q (q (w 0x421081191536 0x4e4065884f8206 0x1ac434c84fb00ce 0x20c442c88510e96) (w 0x1ce460e87ab0f6a 0x31043fb87f50ffa 0x17ec2648c190566 0x247c62489208f57)) (q (w 0x212c40186e48f6b 0x2f2c01a8a9b09f6 0x32c0de86150c1e 0x200e1788139044e) (w 0x203c3c380df0751 0x17402a84fb1096 0x116454d4c5b80ce 0x1e54426883b09f6))) (q (q (w 0x18540858bc10f16 0x89c4018107037a 0x166c3a58c5b0272 0xbc45858c170e6e) (w 0x1d2a401c5fb0992 0x2b1e34c84b1158e 0x94c14282811005 0x2b1c60c82f10f56)) (q (w 0x213a3d5cbfd0bf6 0x32c39b874f0742 0x1ac40338139133a 0x20e4428888709f6) (w 0x1fc43f987b10f26 0x31642fd8ac70992 0x200e41484fa8f27 0xbc43d582a50f25)))))) (q (q (q (q (q (w 0x1b923c9cbfd1832 0x2fb4081460f8c1e 0x25b43908c488f57 0x312447248299292) (w 0x20a647388290e3a 0x180c372859b1615 0x1ce43a7836f1052 0x183a414c1050b92)) (q (w 0x1e2c0858c330fde 0x305c3a583a901d6 0x20342ee87370b36 0x1e3c12a87ed10c2) (w 0x32c17888290fe2 0xabc27c82a70272 0x202c563879300c2 0x2ff42fd84c90ffe))) (q (q (w 0x3102307cc1905e2 0x28d44bb8c2b06da 0x1ffe0d98c308f27 0x202e60c8c5306e1) (w 0x6144058c190269 0x1e4c627818f0322 0x183c2fb8191031e 0x4d615182f11832)) (q (w 0x2d8a307c0350c81 0x18623c9c2850502 0x134c31e480b8c06 0x1e52427c4cd1053) (w 0x8740de81390196 0x183e019860e843b 0x2fb60bf8c4d17fd 0x109a3fcc78b0ff1)))) (q (q (q (w 0xf0418b4bfd8962 0x19e42308b4e9833 0x30ae4a4896d169f 0x185a619c37707a9) (w 0xce44714c538c06 0x316e1718725065e 0x1d7a60ac5251829 0x305262ec3c50e7a)) (q (w 0x11843254c158e22 0x3186359867918bf 0x150a631c6030c1d 0x144c24b4c658a4a) (w 0x31a61c6840098cf 0x1222635c3c30fd9 0x1a6c30e4c6d80ce 0x17e4265875a8c3b))) (q (q (w 0x98c3a64c6f8ba6 0x201c3d44c718d36 0x31d61e2840098e7 0x1222601c2e31805) (w 0x32c3d54c7789de 0x31ee012800c98f3 0x31f64728c1511cd 0x31fe4908c15123d)) (q (w 0x31c2640c06718f9 0x2bd252ec69b14ba 0x4d44764c7180aa 0x320e00b8226826b) (w 0x1db2603c265180d 0x1741154c858d66 0x15a44d6405d837a 0xcc63c4c878a4a))))) (q (q (q (q (w 0x2522644c2290272 0x322260ac953182a 0x300a640c05d1902 0x6cc1154c8b8e4a) (w 0x1c743598652991b 0x32462e48976991f 0x8aa640c2f11901 0xaf412e47ff8ffe)) (q (w 0x324e38888e6857b 0x1d7a64ac19111c5 0x6f46444c978782 0x4d46404c998456) (w 0x14fc2b488e49937 0x1ffa64ec8e70a4a 0x5b23ffc215025e 0x12943d1859f0126))) (q (q (w 0x13bc27c878b0f2a 0xcc06581b709e6 0x8ac11485fb0bee 0x24e033813900ba) (w 0x327403387ff071a 0x253a2cfc1351936 0xa1c5b18c15190a 0x212c3f4828f0796)) (q (w 0x2b1c2e484c909f6 0x100c2fd85f70782 0xe4464c806700c2 0x24bc20283a1073e) (w 0x167c37386e90e22 0x1e2a2cfc13505e2 0x1c743da4c1581be 0x1e1c2e681071256)))) (q (q (q (w 0x1ed608285c91012 0x18427d8c151099 0x17ec2fb84c900aa 0x31fc60a8bda9933) (w 0x8ac1148033036e 0x2b1c60e8c990272 0x30565f885fb00ba 0x15a451a87751291)) (q (w 0x30541c685250a7e 0x8a41d38bda982b 0x213427d8061182e 0x132463880df0f16) (w 0x31fe60e85fb0bee 0x2f3260acc1511cd 0x20cc243845903da 0x13bc6328787082a))) (q (q (w 0x8a42fd80cb0066 0x3054033813900ba 0x326609a859f1902 0xc2c37b87030abd) (w 0x17dc08281b30b92 0x24c1c681390456 0x11d464c859700ce 0x17bc0978c81182a)) (q (w 0x24e649859f026a 0x13ec071878b1099 0x305a2cbc05500c2 0x29b22cfc7ff071a) (w 0x1d2a3ffc4b10966 0x210429a859d0c2a 0x38c019878b175e 0x165c09c822b0452))))))))) (q (q (q (q (q (q (q (q (w 0x17dc3ff84c901e6 0x28c05a484d8bf6 0x24c09a884c94db 0x14d40198bae909b) (w 0x1ffc27781390452 0x19c20e80f30916 0x4d4049884d182b 0x1cfc608874e8127)) (q (w 0x20ec40487e917ae 0x122c27784591066 0xdc430a8699090e 0x6140f681e503d6) (w 0x8ac0db82290322 0xb4c44a473f80ce 0x316e1eb8c5b109b 0xbc439f8bff189a))) (q (q (w 0x78c0c7819102fe 0x2ada640c0670452 0xa3c31d86af06da 0x17c4277875b0ebe) (w 0x1d2c30a84870916 0x8a46408a350e6a 0x3206033822b036e 0x31f264cc87f0d5d)) (q (w 0x4d40498c951902 0x326e30a875298fb 0x2f1a64ec5d30ebd 0x1b8c098831906da) (w 0xdc430a853515b2 0x8ac0db822903ca 0x64462d8c4e86e3 0x2f845d84bc7831e)))) (q (q (q (w 0x1cd43a58c4f8c2a 0xdc45ff83b3178e 0x4dc115822903c6 0x32540c8818505e2) (w 0x24e09a809318fa 0x88c0d98c931861 0xe341cf87e9050e 0x4bc202840318b2)) (q (w 0x212c09a88e3042a 0x17dc2648ac709f6 0x46262dc0610bf6 0x2f0c14387ed0f72) (w 0x8a4019840318b2 0x167a5e1c1390196 0x6dc5e1892f0e22 0x2b1c2fb84c90456))) (q (q (w 0x19c62d459f8bf6 0x200a2cfc1350b3e 0x1772401cbfd0962 0x2f0e51a874f0e6e) (w 0x94c1b68bdf03f5 0x1a6c30183a90f0e 0x1741118bad0c36 0x2f446264bfd901e)) (q (w 0x173418e88c91792 0x2fc23dac8090f6a 0xdb43da4bc99926 0x6dc10c83a906d6) (w 0xfcc02e82f117fa 0x1ed6407806100aa 0x30ac33c8461191d 0x180447289290eba))))) (q (q (q (q (w 0x7a414581e50e92 0x2eb430d81e3050e 0x2f8c40447498446 0x17ec2648c7f07a6) (w 0x2f8c40343d38bee 0x2dbc1e982910d5a 0xe9c3f487490432 0xe345e487b5183a)) (q (w 0x216405084551786 0x1e943ef883110ae 0x13ec42588491032 0x17402a80611006) (w 0x2b1c1f985f70992 0xbc464440a18bf6 0x13ec0f28a6c87a7 0x1e9c3db884b0232))) (q (q (w 0xf4c60b816b0f0e 0x4e411480330196 0x17dc264805d0142 0x1d72050c5fb158e) (w 0x7945e643d38e7a 0x1e441148c1d0fe2 0x322401980cb036e 0x19c09c822b0452)) (q (w 0xbc402e859f0142 0x2fd425640a1826a 0x1d26300861a8b3f 0x1e962a084bd0b8d) (w 0x79405180950169 0x8ac11480ef036e 0x13ec3d387a100c2 0x38c42987870f06)))) (q (q (q (w 0x1860798bd918e2 0x13240308597179d 0x3cc2fd85f70ffe 0x1860508135182a) (w 0x182050c2bf04b9 0x324c5db4597992a 0x2fb41eb83b3109a 0x23ca3d0c18f17fe)) (q (w 0x1dd446d47b58eea 0x23942b4859e8fbf 0x16ec2e188f30a4a 0x1e8439f88e71186) (w 0x2f1a2cfc18505e2 0x4dc1b8822903c6 0x61404982f10b3e 0x4d42cb80610322))) (q (q (w 0x12b405380c48b3f 0xc2c173800d00e6 0xaec2898c011776 0x16ec2e188e51126) (w 0x1552053c8c30e22 0x5fc05342bb8d4e 0x28d2053c18f030a 0x313c1154555871a)) (q (w 0xbc4473813706e2 0x1cd43a58191030a 0x32042aa80a70aaa 0x24c03085970b3e) (w 0x25f2030c8ed026a 0x1a72049c4b10966 0x9b4053c83d10ee 0xdc625980a6826b)))))) (q (q (q (q (q (w 0x23b22cbc8870d5d 0xe7c54c459f8cce 0x1e86259899c8e7f 0x1932030c59f00c1) (w 0x31d2401c6790d66 0xaac3f848498722 0xf2c201484d854a 0x1adc104864c90af)) (q (w 0x23c403088e894db 0x2ede40f83d880c3 0x1acc2b286ff0c95 0x100a5ddc67908c2) (w 0x1a643a54bc3878e 0xa94155899d178f 0x1cd42e985cd0806 0x1db25e4cc590792))) (q (q (w 0x2a8c5ba4bcd8df2 0x2dd6612871105ce 0x26725e7c5250ac9 0x59c2d04bd198ba) (w 0x2f6628d853482cf 0x186a5f6c421090d 0xecc5f84bfd8c06 0x89a600c71117ff)) (q (w 0x133c3204c1583da 0x7b4301865d1782 0x30ae28b8534982f 0x31162b485251889) (w 0x1572626c1290ac9 0x12b2627c105088a 0x118424d4c5b8d6a 0x31f641c87f098eb)))) (q (q (q (w 0x31fe27f85090959 0x1102570c21515c1 0x320629f8541097a 0x1240948c898012) (w 0x14942b5855f0ab6 0x25da647c7170e16 0x2a2419a4c938792 0x1adc3294c9f867e)) (q (w 0xf0463488249943 0x2b844708717193e 0x1054243482580c2 0x18760db861c993f) (w 0x238a651c1e70451 0x28242a04825904a 0xc3c6474a098a7e 0xe843a74c8f825e))) (q (q (w 0x174c2e6883c994b 0x1d7a654c75f194f 0x2f261e487351792 0x2f5c638821d044d) (w 0x2f0e1528bc2843b 0x2f5e2e985cd1081 0x17342e9821d0949 0x32ae5de8138843b)) (q (w 0x1d82656c4ef0bf1 0x323c4734caf8d4e 0x1fc2647c82500c2 0x38c07987910c3a) (w 0xf0c30ec41d0cd2 0x1872658cc71078e 0x23ca30ecbc318b2 0x13cc2fd4bc38ede))))) (q (q (q (q (w 0x19a43af821d1967 0x32d636e8a3a843b 0x8766588bc3043a 0x239410e81eb0c39) (w 0x323c471806111da 0x876579882515c2 0x17ea30ec4e30ed9 0xb2415e482589ee)) (q (w 0x1843bd821c857b 0x4142228564843b 0x159437f86508593 0x323e1c68ad895c3) (w 0x1dec64a4cb19762 0x87610e8061196f 0x23b43b78bc911e5 0x329639a8ca49793))) (q (q (w 0xcfc4718bc911c1 0xafe15f80c29793 0x30925e4cbc900c1 0x1cdc3a54cb98a4a) (w 0x27b422184989977 0x192c14e820e997b 0x144c24d4cbf8ca2 0x7c2494cc180e6)) (q (w 0x110c2494cc38936 0x331e1c68752998b 0x1a3a664c1ed0445 0x15d438b870b1792) (w 0x157210ec061043a 0x325e4c463024e 0x1cd43ad4ccb8a5a 0x1843bd821c999b)))) (q (q (q (w 0x5f2030c061196e 0x184474421d8136 0x120c26685f880c3 0x184c29a4cb789de) (w 0x334623e8138999f 0x20a2669c7930805 0x1a6430b4cd58892 0x180c66a4cd78832)) (q (w 0x213e42785f899b3 0x21da66dc03708a9 0x337634e8429105a 0x25f266fc26d0032) (w 0xc5a670c6990846 0xc6a671c3c703e6 0x1e445de8ce583ea 0x18f2673c7f10fda))) (q (q (w 0x213c674c4cb098e 0x33ae43e86b0909f 0x1d4a676c1fd065d 0x17942ad4cef8d2e) (w 0x70613581c099e3 0x1932630c71d18c1 0x1d5432583bf877e 0xe6c3a64cf38e26)) (q (w 0x16f42db84ac99eb 0x1e3c439869c99ef 0x63c27c85f899f3 0x33f60c585f699f7) (w 0xfba67fc3c90801 0x11ca1f5c3eb04b6 0x1c242a043ef89c2 0x2d563918b549a03))))))) (q (q (q (q (q (q (w 0x11c2681c1230299 0x157c2b085e1007e 0x2d1601e8b449a0b 0x12c14e86490421) (w 0x341e03d8152853b 0x1582684c6770e61 0x11c2685c1231402 0x15842af8d0d89c2)) (q (w 0x2412687c7170a5a 0x54a47dc8fb0cbe 0x18a2688c14d0076 0x209c2144d139696) (w 0x2a8c0ef4d158f06 0x150a68cc3091a2f 0x1c441834d1b8a4e 0x2c7658e89709a3b))) (q (q (w 0xf04082832d03c6 0x112c32f89771316 0x1a840ea86249a3f 0x192c0ee864c9a43) (w 0x349630386249a47 0x1e32639c4ef18e5 0x2d7a693c6710c0e 0x14942b04b5f8542)) (q (w 0x34ae1068a369a53 0xb8c38c8b771461 0x2dde02382109463 0x1c5433886071a45) (w 0x42408687949a5b 0x135e26b84d89a5f 0x136634485750e61 0x186a591c5751645)))) (q (q (q (w 0x159c4ef4d31883a 0x34d614982109a67 0x34a24dec3b71379 0x172c2fb4d37824e) (w 0xe7c60384049a73 0x2f7c0f98bc49a77 0x1c125e2c31d0632 0x34fe3838d3d8c0e)) (q (w 0xc0c18382e718f5 0x350e2bf89ba9a83 0x32126a2c4330a79 0x11743254c858e36) (w 0x352638d86bd1a8f 0x352e1a981cf0605 0x29a26a6c72118bd 0x1c842b04a698e1e))) (q (q (w 0x354613c81da9a9f 0x26b26a9c08d029d 0xd3418149ad8e42 0x10c42a04d55839e) (w 0x11842878cc29aaf 0x33166618cc49ab3 0x15824d8c35f1361 0xc1a6adc55f09c2)) (q (w 0x12f42a04d5d86ae 0x1e9429f4d5f8a7e 0x261e23389868f4b 0x35726b0c2af0805) (w 0x1a9c31e4d5d8e16 0x359616b86e49ac7 0x157a6b3c5bd0a79 0x15726b4c55b0092))))) (q (q (q (q (w 0x14ac2564d6b88d2 0x27b42b0855d09ba 0x11c38b85750936 0x11c2b049ed807a) (w 0x35be3598cf29adb 0x26c26b8c5d11925 0x6cc43449b18b1a 0xd641254d7385f2)) (q (w 0x1c346ab4d7580ea 0x52c207814e9aaf 0x35e627f849c9aef 0x5fc2fb4d7b8886) (w 0x35fe0c184009afb 0x3726c0c4310a79 0x360e08e82e70a5a 0x93412482b90425))) (q (q (w 0x361e294853e9b0b 0x355a6b5c1211ad5 0x181c3144d898a52 0x3636026814a9b17) (w 0xf241ff4d8f820a 0x1c8423086529b23 0x36561e483189b27 0x1cc26cbc52b1ad1)) (q (w 0x14b44d64d998cfe 0x32fc4f686509b37 0x27b633e84610e2e 0x26c0634d9d8c0e) (w 0x1eb44084d9f8a1a 0x368e04b81749b43 0x13fc34284310925 0x6cc3134da588b6)))) (q (q (q (w 0x36a622e849a9b4f 0x157403b84dd0929 0x11c42ad4dab8242 0x357c2e384ab0b46) (w 0x36062c18d809b5b 0x2cc24efc56d13bd 0x14ac2af4daf8696 0x18a46a886229b63)) (q (w 0x5426a8c6ed0dfe 0x1a843134db380ee 0x36de14586b09b6b 0xc226dcc2050665) (w 0xfc6854dbb8e22 0x17aa685c725007a 0x1c945694dbd8952 0x36fe362862495a7))) (q (q (w 0x3706171870f0611 0x76a6e1c7e303f5 0x57406e4dc584ee 0x1a843124dc78a5e) (w 0x372e19d83069b93 0x373619d81cf1b81 0x12526e7c39b0801 0x264c18d407f80fe)) (q (w 0x157c2368cca9ba3 0x2a62665c7210aba 0x338c18d83c30196 0x15e46d74dd3862e) (w 0xc126eac7250d06 0x27326ebc1cf05ca 0xae412549cd856a 0x1c8c1974dd98402)))))) (q (q (q (q (q (w 0x377628c85509bb7 0x1274271803f08e5 0x1c6c3254ddf8926 0x193c390846e9bc3) (w 0x1c846434de38c9a 0x29ce3918a72990f 0x3796359871b0ca5 0x379e1e683cf1339)) (q (w 0x37a612682930491 0x18f4320828b03ed 0x37b630388889bd7 0x224a52fc70914bd) (w 0x6444544def8326 0x3a407e87949be3 0x37d629487969be7 0x264e08789930631))) (q (q (w 0x33c638e852b19e1 0x1d3a6fbc7351441 0x160c0a94df98746 0x163a6fec08d1bf7) (w 0x37fe0a4814d0112 0x380609185730ab9 0x70a6f6c6751bd9 0x1e443eb811317f6)) (q (w 0x1d4a701c7f10fda 0xe8c17c8e0584d6 0xc6c01b85509c0f 0x131c22b4e098226) (w 0x383628c8b429c17 0xc1a707c3df19d9 0x2e7a708c7110aaa 0x49c4ea4b9f8e22)))) (q (q (q (w 0x384e5518b6a93ab 0x380265cc5691971 0xe842004e158bc6 0x3540954e178306) (w 0x38662c18c248257 0x2d42590c2091641 0x26bc2a74e1b88c2 0x38763038c60935f)) (q (w 0x355a70fc7030611 0x317a710c5250ad2 0x12d42414c5f8c0e 0x38960e382449c47) (w 0x389e3b686fb0ac9 0x38a61ad86f71b75 0x38ae39a85d10eb5 0x32c2716c69d0e99))) (q (q (w 0x3282717c41d0cca 0x6b46fe4ca18402 0x2dd62948b749bfb 0xd3438783ab1bad) (w 0x38c623b85f29baf 0x1934719c4e308dd 0x47c03a81489c6b 0x38e609885529c6f)) (q (w 0x38ee38684310a85 0x2c3a71ace351111 0x19dc1ad4b0f888a 0xd24398435b8e2a) (w 0x16241dc4e3d8e32 0x524046858e8773 0x1c646d74e3f829a 0x3906046814a9b5f))))) (q (q (q (q (w 0x29ea721c73b0dc9 0x1b6c5304e458ba2 0x2c82723cc6f098e 0x19dc6b74b218e46) (w 0x366e08e8d9a9adf 0xcb2724c5771359 0x28c2203c151080e 0x160c6c44a31867e)) (q (w 0x277e38889de9c97 0x22026cdc5771b35 0x19645b748818af6 0x318e32c8c6296df) (w 0x2c8a691c7151a45 0x1c3c4de4b238e2a 0x34fe38a8d3e937b 0x275269bc7251a6d))) (q (q (w 0x19ec6ec49d58e4a 0x36962b48da49bb3 0x3282714c3571c51 0xd1c71b4ca18cf6) (w 0x2eee38e8bba9c6f 0x3222726c6591015 0x2c6874c898e22 0x2fe63348bf89a1f)) (q (w 0x297256fc71115bd 0x1bcc3294a5d84c2 0x19745e0464f8c9e 0x2f062948c888ca7) (w 0x3226330866712cd 0x23ea533c60314cd 0x183c54c48fb967e 0xbe4141836d0196)))) (q (q (q (w 0xb5c532831b0446 0x98c17c4e4f83da 0x7b416b8e4f0446 0x1e4e3c982229c9f) (w 0x197411380111c9d 0x6ec727c60303da 0x394e43f86b09ca3 0xc443ca88450dc9)) (q (w 0x25dc226844b0222 0x107420f854d0a9e 0xc4628c85350a32 0x39560f78055044d) (w 0x25e272bc1ed0635 0x214443b4e59821e 0x397628c8a8c9cb7 0x397e29081090aa1))) (q (q (w 0x1fe41584e618896 0xdb41b783169cc7 0x2b16562863e9ccb 0x32733c2850506) (w 0x112c31e4e6980ea 0x1c12736c6031cd7 0xd4c1834e6f8e3e 0x39ce084854e9ce3)) (q (w 0x42473ac45114a1 0x176a73bc9790a9a 0x14fa73cc80910b6 0x14d2247c543091e) (w 0xb7c18d4e7b9a2a 0x1cac29a4e7d8222 0x1d3c00c873e9cff 0x1ea407f473f8a6a)))))))) (q (q (q (q (q (q (q (w 0xd4c71f4e818f06 0x29dc26484889d07 0x9840e24e85888e 0x3a263e981c49d0f) (w 0x3cc07a80e31841 0x19c114822704c2 0x3a2e08e814c9843 0x36ea746c10f1ba1)) (q (w 0x54a68bc7111a2e 0x36b2747c57f035a 0x2d9c121890f0402 0x54c29f814f0812) (w 0x1bdc04080070e22 0x73418183b305c6 0xd3c5cf87031c32 0x73420583029b5b))) (q (q (w 0x6242fd4e91869e 0xb8c5b34e9389f2 0x15b47488149173e 0x36b61a780811b5a) (w 0x23ca748c2cf0485 0x188274ac8e90ba2 0x23ca74bc38d0eea 0x15b43ba8e9512ee)) (q (w 0xd3c16784130782 0x15b43ba8e951afa 0x3a542fb4e999d2e 0x3a760ff82429d37) (w 0x3274cce9911d5 0x54a6bacdad1aea 0x2f02204c409047a 0x73c1258d75011a)))) (q (q (q (w 0x10261a78e990812 0x1d44e68e9d04b9 0xec41d582e7001a 0xd3c38883030612) (w 0x102c0a94d759b5a 0xd3c6ba82310817 0x2d345c34e9d9d32 0x11c74e83071a82)) (q (w 0xd3c3888231029e 0x286a5c3cd751d32 0x1504006844100ea 0xc1c38182e71abe) (w 0x3a646d6834f0e22 0x36b65c38d75039e 0x36b420482410815 0x3a641a78d75170e))) (q (q (w 0x224c0c488c28483 0x1c6c53586548813 0x4440898e808817 0x166c2914b87821e) (w 0x35d61718dca8a47 0x45a6d6c39f0e9d 0x372e18c83170066 0x3a66023804b0ab9)) (q (w 0x3a7601d803f0ab9 0x2b2e39084611595 0x1d6a03fc43300fd 0x1d7274fc73b0baa) (w 0x20ec22b4ea19322 0x17542eb899c9d47 0x3a9e33284829d4b 0x3aa637586ff0a85))))) (q (q (q (q (w 0x38f22f4c5a30bd1 0x1f940fc4e3d8d16 0x19644944eab8f22 0x168c2f54ead924e) (w 0x317e3398c5e9d5f 0x1932758c98d0665 0x3ace30382050cea 0x9e613c826f0dad)) (q (w 0x70a75ac7830f31 0x1f8c0fb4c1f983e 0x1c544b64eb78fda 0x131c5284eb98e26) (w 0x10141e1884c9d77 0x2cf448a4ebd8802 0x1b8431f4915860a 0xf3c5324ebf8636))) (q (q (w 0x4942af4ec183e6 0x912761c52d0e4a 0x193a762c24b003a 0xcf45b04ec7846e) (w 0x2b4e0918ad29d93 0x307e17c8017183d 0x2caa0ebc1d70c4d 0x111c2a64ecb869e)) (q (w 0x37cc4224ecd8bae 0x2eda767c44b089a 0x6fc17c4bb784aa 0x2a9e19d8aa69da3) (w 0x1c84103846d0ca1 0x3b562bb8a2e9da7 0x210276bc0cb1d01 0x1aba76cc5cf0b96)))) (q (q (q (w 0xcf45ae4edb850a 0x3b7e4f9876c9dbb 0x294213ec27d013d 0x3e40738ee1882e) (w 0x111c28c8ee38a6a 0x1c8c6dc4ee5889a 0x10cc2c1853c9b73 0x2e7e19d8b9e9dcf)) (q (w 0x3ba616b810f0631 0x3aca775c6771a45 0x3a544bb4eb38e46 0x3bbe01f846e9ddb) (w 0x8aa778c66f0c99 0x1c0c5c64ef38376 0x1c4468883071a82 0x1934025864a9deb))) (q (q (w 0x210441a84569def 0x3bee09183329df3 0xc4277ec637062d 0x2992188c7350ba2) (w 0x1c1c26c4eff83da 0x7b474644d98e2e 0x3c0e0f682289e03 0xcc2782c3930fe1)) (q (w 0xc725bbc32f16ee 0x386468b4f078eb2 0x37f66fe82409a2f 0x3a8a70cc4450c9d) (w 0x11145734f098f2a 0x1b8c5724ae7866e 0x2abc3114f0b8636 0x4442a74aaf8c4a)))))) (q (q (q (q (q (w 0x2c960238b249e1b 0x53a681c3431a05 0x2b7418b4f0f823a 0x43c5f48ae49e23) (w 0x3c561e3899c9e27 0xc7278bc2e3065d 0x3c6e5b78f198a96 0x3c76133826d0c31)) (q (w 0x2ed278fc0890935 0x100a790c2d905b6 0x312c51d4f238322 0x15dc78f4f2583da) (w 0x272e3c389ca9e3f 0x112c58e4f2785be 0x3ad675a806a963b 0x2cd622981131669))) (q (q (w 0xc5a794c2670809 0x3c02625c1ed1896 0xc12780c1ed1e36 0x3c4278dc6e70dee) (w 0x19c1154f2b8b92 0x3cbe07487889e5b 0xf247928f191e21 0x12c6b64f1983da)) (q (w 0x3cc602584709adb 0x8b611c822d0c4d 0x39aa11cc7350e99 0x17ca799c9710dbe) (w 0x146429a4f358ba2 0x3ce603781509e6f 0x11c279dc1bb05f1 0x3846734045808a)))) (q (q (q (w 0x174468f4f3d81e2 0x186c0e086169a3f 0x3d060708a509e7f 0x31027a1c2d905f1) (w 0x1aa43ad4c439886 0x20bc2154f458ba6 0x318c3c84f478f2a 0x3d2e52e8a989e93)) (q (w 0x112c28f85d50a99 0x30be61784fc9e9b 0x3d3e0de84250c35 0x7bc7a8c45316dd) (w 0x17c02b87f89ea7 0xa2c3f947f98562 0x3d5e033848a9eab 0x1e2a288c5110bfd))) (q (q (w 0x26727acc7ed03d6 0x4c44bc4f5b8e7a 0x1ce41c9874c9ebb 0x3d8619d83349ebf) (w 0x373a7b1c04908dd 0xb47854f658322 0x1f827b3c10f005e 0xf042004f698fd2)) (q (w 0x3da67b481f89ed7 0x3db61e583c50fe1 0x14f27b7c5191cfd 0x1c8459d4f71803e) (w 0x3dd60f1831c9ee7 0x39f27bbc6d90c7d 0x7b458e4f7983da 0x1b4e36980c49ef7))))) (q (q (q (q (w 0x12927bec5cb1339 0x44c3c54f7f8b96 0xffc10b8a649f03 0x3e160fa8b349f07) (w 0x3e1e143828f0c7d 0x354a5dccbb91b95 0x67c0a64d538aee 0x269e20e89a69f13)) (q (w 0x35827c5c7030ac9 0x3f43c54d618326 0x3e3e01b82289f1b 0x3b5a7c8c457005e) (w 0x25e42a68f93806a 0x32c6ee4f958a32 0x1ecc41a80ff1f22 0x8aa7cbc4a51082))) (q (q (w 0x5a41ff4f998036 0x13342a84f9b8806 0x3e7e0f587869f3b 0xa1c1b682670fe1) (w 0x1014114822b0f22 0x4c4099810d0806 0x4dc79481c49f43 0x1542794c2290446)) (q (w 0x34bc3ca8fa388a6 0x12942148bd89f4b 0xac6ee4fa7905e 0x3ea60f784530452) (w 0x20141b9836f07fd 0x3eb621185349f57 0x1544266859d1082 0x3cc28c8fa112f2)))) (q (q (q (w 0x1e2c7d586e501c6 0x38c07985190f22 0x16827d7c6031f52 0x31643f8437986f2) (w 0x1e4415282ab1f63 0x3d4c7d9c0e301e6 0x3cc3c88fb09f6b 0x10a429a4fb181c6)) (q (w 0x39dc22888289f6f 0x20a628c8fa5094a 0x153473bc4cf1999 0x143c2c94fb98bae) (w 0x3eba7ddc499092e 0x3e3a7dacfb505e2 0x34bc3ca855100aa 0x15442668f909f1f))) (q (q (w 0x20ec7d0851912f2 0x38c07985191f1e 0xf4a7dec519151a 0x3db42eb8fbf9db6) (w 0x3efc3f64fc18fda 0x3eb42524fbf90fe 0x21f47d688089f87 0x3f0c3f983d30d5e)) (q (w 0xaac0868fb09f87 0x1cdc3a74fc5854a 0x3f1c7e18e789f8f 0x15409c83f907f6) (w 0x25e42a884cd1e12 0x3cc28c8c571f8a 0x3ef415282ab01c6 0x1e5442984fc9f87))))))) (q (q (q (q (q (q (w 0x1ffc54d844d088e 0x3cc7e18bf9083a 0x3ed47de82af01c6 0x3d4c7d98fae9537) (w 0x3b643ff85fa97f3 0x644086878b0bee 0x1540338f089f5f 0x25e42a881390b9e)) (q (w 0x2fe40c885191f5e 0x38c07982f11536 0x129461d84569537 0x2a6c46e4bf99076) (w 0x3ebe3ca8bf89537 0x29427d9c69b0e99 0x394a7dac1ed1cfa 0x194c3c583c70792))) (q (q (w 0x3c22729cf531e02 0x38c07984cd1cba 0xc741fc82289f7b 0x3ef463881eb00aa) (w 0x133407980e31ca6 0x43c4bc851915ca 0x3f0e1e38bc49ca7 0x2a6e54d8e5311b9)) (q (w 0xde636e83791009 0x236c4648b731195 0x1cdc1bc86e49ca7 0x3d3c7d687911052) (w 0x42417885190c06 0x25b21bcc979021a 0x23845b98c030e46 0x333447183d71f8b)))) (q (q (q (w 0x8ac14081fa9f93 0x17042564fcb844e 0x133c7e445b98b72 0xde40798c571f5e) (w 0x15340828109021a 0xde654d851912f2 0xcbc46d83b30649 0xc9619c8b39065a)) (q (w 0x1b94402836f1f8d 0x38c41487910b3a 0x180c7a98f4f1f5a 0x17061bc82f10a32) (w 0x15441eb81051f89 0x3f1601b82269053 0x3f2608680550aa2 0x15443f081331f95))) (q (q (w 0x14647e48fbd0f0e 0x302a7e6c0e301e6 0x1d44372836f1002 0x167429a86150c22) (w 0x302e54d88e29003 0x146429a86151521 0x13344144fcf9f9a 0x200462b8fcf1cf2)) (q (w 0x3bc0718fcd036e 0xea2414c51905e2 0x205c3a9874b0e72 0x173c29a84a50c2a) (w 0x302c62b88011052 0x3bc0718fcd036e 0xbc428c83790b82 0x206c1ea43799536))))) (q (q (q (q (w 0xa3c3ac82dd0b83 0x3c04329831b0f0e 0x43c4bc81ed1ea6 0x1702400c0e301e6) (w 0xa0c7d687e91d4a 0xc7416e8229036e 0x7ac70480551f92 0x146457288011f7a)) (q (w 0x2a6c1bc810f12f2 0x944402437991ba 0x1ce43a645c1838a 0x8a412781fa9003) (w 0x20a67e58e87038a 0x1e4462e884d1f41 0xff254dc109021a 0x944127826707b2))) (q (q (w 0x3ec21ecce87038a 0x89c11581e90556 0x20a44718a9b07b2 0x1e443f0881b0fb6) (w 0x3cc09881330f0e 0x424087837905e2 0x24921fec979021a 0x104c47987770672)) (q (w 0x394c1eb83b31537 0x6cc5f083029817 0x2dc0d18a9a97c3 0x8ac14082a30146) (w 0xf5c1d98be1044e 0x12dc2fa8a911ca6 0x39ec29a84b1096a 0x1f6c414844b08a2)))) (q (q (q (w 0x1e1c3c887a70fc2 0x3bc07981310266 0x42408683fd07e6 0x25e42a68105021e) (w 0x2de1bc82f10a32 0x345463684c90949 0xff62a581091a5e 0xdbc1e986370dc9)) (q (w 0x2a6e1f98c0a8c6f 0xf1439e86370801 0x3e84743884d044e 0x13f231bc5db11c6) (w 0x238c1ec822b055e 0x345425185d518da 0x1e2c2a583fd1db2 0x1e443ed884b1036))) (q (q (w 0xbc4087810d0f0e 0x216c098863687b3 0x1f843c887db1052 0x43c08681330f0e) (w 0x128425885fb05e2 0x146429a83d9093e 0x38c07980b706f2 0x23aa1ecc1330262)) (q (w 0x99c3a841a7834e 0x8ac0e284fd84d6 0x394c0d38a9b0546 0x14d41fe859d0baa) (w 0x41417885191db2 0x69e1f9810d021e 0x176c54884b50a69 0xff6250849f0a32)))))) (q (q (q (q (q (w 0x14d431bc4b10bf5 0x1f6c1ec81a707fa 0x1e1c3c8878b10b6 0x3bc05b83790a32) (w 0x4c408680e301e6 0x3a1c7e441a78266 0xf663ee8f8f0f2a 0x89c39e863b0eb9)) (q (w 0x1f6c743884d07f2 0x99c3ab83fe87fb 0x3eac31c81c50dca 0x1f6c1fe82290456) (w 0xff626687911e12 0x3a1c1fc87d71f7d 0x3f247c88261054a 0x133409c83fd08a6))) (q (q (w 0xff61ec883b0aa2 0xf4c20086351859 0xaac4268f6d0e7a 0x1d5c31c86e487a7) (w 0xf4c2018f291f56 0x4dc3c88f090fb6 0x1d721e9c3fd00aa 0x1f6c41443fd8792)) (q (w 0x1d5e3c387910fc2 0x3e9c033844b089a 0xf4a425c5db0942 0x13342ea84a5082e) (w 0x3cc07183d90aa2 0x1544266884b0a32 0x3cc07183d910ca 0x105c78443d38a32)))) (q (q (q (w 0x3c6418e81eb094a 0x154426685d50792 0x13f4115484b8a32 0x79416e87f1109a) (w 0x21143c88c210dca 0x3e9c033844b089a 0x212c2ed84a10b3a 0x154426688e307a6)) (q (w 0x69c1ec8865016e 0xbc41bc80f301c6 0x8aa1e9c5190a6a 0x1ce41d4826704c6) (w 0xbc473f875309fb 0x126254dc535096a 0x3e425f0c04d0d0a 0x1f642298fc91d0e))) (q (q (w 0x20ec40688130f06 0x3a1c113480d87b2 0x3c243ed81ed1e06 0x203454d48138f22) (w 0x129420b892d17c2 0x133422280ef126a 0x38c0d383d90aa2 0x1054178837901e6)) (q (w 0x2dc2e585190a6a 0x151c1e985ef0b26 0x2a6e09785330e4e 0x17ec03384b10851) (w 0xf4c54d81910272 0x38c0d383d9105e 0x14d4178837901e6 0x2a442ed43d38a32))))) (q (q (q (q (w 0x133421484a1096a 0xf64432882f0aa2 0x2a6e28c853505e2 0x2e25f0c5d50949) (w 0x1fc4156822b04d2 0x176c2ce86e505ba 0x20a40f280a317c2 0x1f2c3f087db0336)) (q (w 0x1e1c3c88c210f4e 0x11dc2268139108a 0x2a6c033844b082e 0x154426680ef0a6a) (w 0x3cc07183d910ca 0x28e1f9851905e2 0x2e61138e870451 0x1d2c3a9813709f9))) (q (q (w 0x203425884b50bf6 0xf6441785510852 0x1292134c3f305e2 0x14d413484fd882e) (w 0xf641e980a30b96 0x38c0d38551099a 0x146405b80ef01e6 0x3452051c37905e2)) (q (w 0x237205bc01508f6 0x11347db40a38146 0x146476c882b0f16 0xea412783d4834f) (w 0x1e1c3c8881b102a 0x1c8c38f896c84d3 0x28c57443798666 0xf4e3c888048147)))) (q (q (q (w 0x175c39a8f6f0949 0x6442fd43d98baa 0x203633c8fba8f4f 0x88a54dc39f1f65) (w 0x28c4544c0b836e 0x30b619e8b6a9843 0x394e33c850f0925 0x2aec4948f018b12)) (q (w 0x3e3e1db8baa9e53 0x21143e987e71051 0x32bc3274fa18c0a 0x280e19e8a02995f) (w 0x1c3c19e82e31c25 0x242c49a893b123a 0x3eae0e282229c27 0x2942400c3911001))) (q (q (w 0x246a528c41f088e 0x7a44ce491b8eee 0x370c3f64fad88a2 0x302e60587ec9b87) (w 0x19427ccc0151f31 0x28f41984fb1841a 0x320e0088c829f67 0x8aa7dbc0f90f11)) (q (w 0x280a7ddc011002e 0x1dcc4604fbd85c6 0x19e46f24fbf9172 0x3f363f08fca9f93) (w 0x1fb27e7c0350f11 0x25dc60e83a7051e 0x1fb27e8ca35199a 0x1e2c7e84fd3854e)))))))))) (q (q (q (q (q (w 0x153400c80351dae 0x14644bc80cb0a6a 0x3f47974fd18146 0x3f5639d84a49e5f) (w 0x390a7ebc2650455 0x107420b8a511d9e 0x1d5a7ecc0e90a32 0x1aba3abc019083a)) (q (w 0xc5c3b181ed099e 0x94c1e682dd0e7a 0x11ec2258fca8ec7 0x2ee05d8eb49f97) (w 0x6d43164fdb8456 0x3cba316c1bb05ae 0x14647eec54d006a 0xf3c3f64fdf92f2))) (q (q (w 0x18b417c89770746 0x37cc3c588870ec6 0x3f7c16b811101fa 0x25e42a680351fa2) (w 0x3eda3b1c0a30a32 0x6429a4fb78196 0x1d7a7efcf951fa3 0x37827f0c73d06da)) (q (w 0x378633786b30c0e 0xcda7f1c83d10a9 0xd0c0a64fe58e3e 0x24ac4db81ad1fcf) (w 0x26de460893b12ca 0x3fa61a185890299 0x24d2156c2ad1fa5 0x89a7e9c95f0eee)))) (q (q (q (w 0x1fb415682811d6a 0xe4c7a14feb8f16 0x112c23d87569e87 0x1ce41ca87508eaf) (w 0x24dc4da8e529fdb 0x26d649988b1125a 0x244c5588f01122d 0x3ca44924917882a)) (q (w 0x3c0620a891716e6 0x3c044568b73115d 0x8a2780c415136a 0x3fac11140bb8176) (w 0x3fbe1d18f29976a 0xd47f8c0cb0f11 0x3f444bc85190a9a 0x7ea7f9c5190146))) (q (q (w 0x111c22584a50fce 0x3fd65ed822283f7 0x88a6e9c1ed1ba5 0x21347fa4ff783ca) (w 0xb5c17c8397071e 0x1cdc27e85349ff3 0x146416b8ecf0dca 0x1e5428c8a8d088e)) (q (w 0x13f6088811301fa 0xffc1bb83c70fd9 0x65c42a82af0dca 0xe6c0da8ebd1ba6) (w 0x65e3e682d71ff2 0x25439c8bdb0175 0x215424f84d10dca 0x20ec3c88f091c16))))) (q (q (w 0x2f6e3c587a30f2a 0x14d46e9c4b50ea5 0xa0c3f64ffb9cf6 0x146417b8ffa9ffb) (w 0x3fac7948bda9fff 0x3ffc17c83930746 0x146416b81970332 0x3ec3c587cd0f22)) (q (w 0x13447f58fda832f 0x382c04a83930332 0xbe47fc8e071e12 0x65c0dd8e4f19c2) (w 0x1e8c3e680fb09fa 0x1e543c587911076 0x44405182d701fa 0x958226)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(33,13825794191),(34,1035941177416278159),(46,3837377657284981891077),(48,8412530502476195242009),(63,65289853509024612403519621),(73,5704917069),(74,228689857253915203864554766275758587715607),(80,102266461061265),(81,6198651001501764984857),(83,4021840617514677665836),(91,30225949715258441121996806),(92,722988418703555085364703068164),(93,9500652770468108066127486679072313332726499426308),(104,1270064574820999191),(149,963855542610223238),(154,4021840617514677665853),(179,4501428942383385911325),(189,990895282450432028),(209,106113677893648),(211,2028481149447986738332078453178372),(224,10773389459995748507652),(235,8707908163811694452869),(238,1121523314164293729),(253,1825632288867770111421064421892102),(270,8117490733720645378193),(278,8707894634869595381927),(282,833265998501306502),(283,1040433780048076967),(284,8523710524),(288,8265100717857529208985),(298,220455974060076),(308,20936639163825941913905646681003704324),(316,1071984268623061157),(318,1067465272343003277),(324,30239925592079),(334,131404995559591),(342,1783457341564592145),(349,131404458352762),(350,12953534641),(351,7674633752568625479820),(356,9076798001593969074199),(368,15089697890763104739346),(375,7674552683927042113669),(381,76773873955536453938405523),(383,47833453846550),(385,103366442524836),(390,828761848849604741),(392,4685909891720541708343),(402,477902285892912061374786420764),(403,8523247041900530950301),(406,855785096552431766),(410,9076653869361651949718),(418,828750302635163671),(429,1121523315103957145),(430,105565801316508),(432,864796144030826669),(440,4021840617514879008812),(444,55617340012335922936791142),(447,864795044384964763),(451,9076897086833086128283),(452,75264709168100797142466713),(470,106115557081245),(474,3219781),(476,8301940157860812161177),(477,9187586561774139646105),(479,616568497283720817802066059390),(489,17531416866987303042596868),(491,106115690905654),(492,1837538473331581013),(494,140200686117036),(497,69825297276990),(501,139650863194294),(503,1035950524204638342),(510,572024230267854903),(515,534848434431306753740759023752),(516,85771571437601),(517,77077544414117043620905126),(583,9003002017000365564103),(594,224306412503116),(604,954878033391034500),(619,38387453479846891496267846),(620,1121522215726686392),(648,68010268698602296885641361),(657,14757823148216879308818),(670,120960776315076),(674,34088551882774),(682,1548415),(686,999917878962077846),(689,1013428127551529110),(715,1837529677708247086),(719,125352446599209),(732,123709890871453),(736,8194816467083355486296141260275716),(756,1008928926910300366),(770,213861857525859),(775,468430992672219143),(782,77078245480477032680317118),(784,2080828),(787,1062977070777794724),(790,2576009637333004807194080471728132),(795,53331481894944),(802,1098997070764351684),(803,17046183989),(807,1071984270166769830),(809,495452590638030889),(839,9187586568370605596856),(871,9187586561773334503608),(873,8596975459853730431112),(916,1026930671908069381),(917,8187912261),(927,302083062284858391898418724870),(932,1022374296796299300),(939,141571921717750138777988509213857457258502),(945,415986241059241028724246356009),(952,62870636653085369849487502),(961,213856219611140),(962,14351814601070975533060),(963,216055242866692),(964,1992356458997280194564),(965,218254266122244),(966,9187541525778134745284),(967,213858904293420),(968,222652312633348),(969,31435871794148946349441060),(970,224851335888900),(971,945855437886111891),(974,3252489),(975,3318025),(976,32946549363266367393218604),(978,73752740119740881854677148),(979,53331683188761),(981,3099287206958198734852),(982,3252501),(984,3318037),(985,3350805),(986,1581182),(988,3252503),(990,833250047998459944),(991,3350807),(994,3318043),(995,3350811),(1000,3318049),(1002,3219749),(1003,3252517),(1004,3285285),(1006,3350821),(1007,106113342095388),(1009,3252519),(1011,3350823),(1012,216057927548972),(1013,14646976032994075500562),(1014,217707194990636),(1015,14757656497436332810258),(1016,222105241501740),(1017,224854020571180),(1020,1480737233094692327419541605974025),(1021,3285297),(1023,468429892288651341),(1024,7248289851),(1025,9408947490108965724326),(1026,14905230450026009223186),(1027,213861052039244),(1028,216060075294796),(1029,486445941273698340),(1030,5030609574689117785028225318191240),(1031,3219773),(1033,1159774876231794246943745608293071878906494980),(1035,3350845),(1036,3187007),(1041,3350847),(1042,53331481591825),(1044,400220582430492951235215441899464352120836),(1045,3252549),(1046,3318085),(1048,3187015),(1050,3252551),(1051,3285319),(1052,3318087),(1054,222657145061452),(1055,14647120165776485146642),(1056,217709342736460),(1057,218259904036963),(1058,224307217989731),(1059,216060880781411),(1060,69823350923296),(1061,37269707990831382095103903609872653905238503342084),(1062,1819489987478298665),(1063,3837386691975785865248),(1064,3318097),(1066,222108194734179),(1067,571992890025566240),(1068,3187055),(1072,3318111),(1073,9187509997278986576008),(1075,3285359),(1076,8449581680389629706300),(1077,3837377668281373466665),(1078,959377234770149510),(1079,1026930674324283433),(1085,8449581680390435315848),(1088,1031448024021803144),(1089,8560329705973257527462),(1092,8560329705973257527465),(1093,4990076935272710757444749647724700),(1094,8449473578054647619740),(1123,1121523864994226360),(1149,1035937876733272169),(1159,106115557138606),(1160,73751559406505380170580124),(1162,73751411801025942693945478),(1163,4624879668295444913013645585719348),(1165,1013416031111069748),(1208,463922444504809545),(1209,463924093772251215),(1210,846777897163497605),(1211,8523595838),(1212,51682885672982),(1213,779213455983091866),(1214,7248453700),(1215,110511187443849),(1216,108313439240333),(1217,9002880406064584867993),(1218,9002880402216092672153),(1219,9408879927867479834831),(1220,3837386676579804168214),(1221,463922444504735766),(1222,1071984270166614182),(1223,8117549265122436989068),(1224,67624126308374),(1225,423386197889835033),(1226,9408839395470833500310),(1227,12885942325),(1228,9002857884217955917961),(1229,9002984002601856082053),(1230,3320765255823988736044),(1231,495453140528439366),(1232,977347095474798616),(1233,192970331111500),(1234,106113677860960),(1235,3837377677628765970468),(1236,8006751703236677795904),(1237,833201119059836952),(1238,8523368657784919367830),(1239,572017632124526614),(1240,9187586568369598701721),(1241,833265441161150488),(1242,490283500006180849937463902232),(1243,628918879324220619968555171864),(1244,119307280056392),(1245,990910679573217461),(1246,8449437548707872874653),(1247,8412724170455587283040),(1248,106113677860892),(1249,88520954216476),(1250,1067469673342738564),(1251,837769048171552933),(1252,1112523260997075125),(1253,3172948079714691497988),(1254,106115355779241),(1255,106115288473640),(1256,990910679573176521),(1257,140203773083820),(1258,7932928714643804070023),(1259,1098981675520925843),(1260,968384434159108228),(1261,846777897163530409),(1262,9076901584935490994326),(1263,990910129817165977),(1264,9408695262688423854230),(1265,9408969986663807099036),(1266,7896039713597162946600),(1267,9076901567341157204118),(1268,121510330744989),(1269,833250047327371304),(1270,75264155684704446714396840),(1271,105015844151461),(1272,972894631259349149),(1273,140200551833772),(1274,6641553030194527731764),(1275,8560158546095726952584),(1276,725165861937872960),(1277,88521223381088),(1278,8302007697010741919880),(1279,69825498669118),(1280,950360688727212182),(1281,77075773324012987813666966),(1282,8523301086745796616327),(1283,1144045712428294318),(1284,9002993011450579665102),(1285,491571),(1286,9224371956933029240979),(1287,8560158544446727987336),(1288,118207768879236),(1289,7969862735736215904392),(1290,84122774044758),(1291,7932928714643804045462),(1292,100615582834820),(1293,7416460413525734768776),(1294,9371635123209427206198),(1295,139654822863034),(1296,8187715613),(1297,9002984002601856123037),(1298,328785314934104086),(1299,74357940935342691024781490),(1300,8043753310768690962589),(1301,7674624745369370738828),(1302,71939646583255715068379308),(1303,7969898751338826875025),(1304,1121500773102297223),(1305,4058752127208035762198),(1306,1040444),(1307,1121523316177813670),(1308,571992890495336480),(1309,571992890495352870),(1310,106115691372716),(1311,7121289990348647751840),(1312,4095636601008770613294),(1313,8523358261),(1314,8560320698775009566884),(1315,74357940935341590908985522),(1316,8560262144832491298952),(1317,391851654179504153),(1318,1031445275444158597),(1319,117657945956485),(1320,1825632291587963895034968969199622),(1321,3837377660034230853670),(1322,4095636594410358423596),(1323,9261116806498985820329),(1324,32989040255012),(1325,30226466255621554296102916),(1326,57181383041069),(1327,1121513417486016676),(1328,572010484829143110),(1329,4095636596059961507884),(1330,34088551882790),(1331,3837386693623106936873),(1332,1031425481885687955),(1333,1148549312122667180),(1334,9076843046387410460847),(1335,9408668240540568223894),(1336,75264635106360935441735704),(1337,75566866777478066511241399),(1338,100617327853740),(1339,51682885673030),(1340,571992890495377446),(1341,53332622712857),(1342,16712114228),(1343,8412616123095850721344),(1344,9003056068993060806852),(1345,140204578291884),(1346,35737685065760),(1347,4685909891719534927897),(1348,83015275585544),(1349,3726571094801937383432),(1350,55531042127945),(1351,14026547232),(1352,1040492),(1353,1941626),(1354,9003056068993060470906),(1355,8187813941),(1356,2140029502323630850052),(1357,67076987822125),(1358,9003056068993060470869),(1359,136901614297140),(1360,3837377677628094857224),(1361,1098979476296319149),(1362,572010484829167686),(1363,9002857885317668872356),(1364,9003056068993060733050),(1365,74357940935341591244529842),(1366,3837251556495415623705),(1367,604186074354943536044875022504),(1368,8412616116498780954676),(1369,74357239914028594649227462),(1370,7342259045035504115737),(1371,201764276387884),(1372,4949479939901214698630587385962646),(1373,8412616117598292582454),(1374,2039872),(1375,2056300),(1376,10201243701),(1377,53331213156369),(1378,4058752127206357917734),(1379,57181383303245),(1380,3837251568591855493145),(1381,8523409192380991725769),(1382,103915996954781),(1383,9187586561773334241433),(1384,7084401004151520624668),(1385,8191327264458348617881),(1386,136901480063140),(1387,679996),(1388,5704810556),(1389,864776896871931929),(1390,69825297104947),(1391,7859141737249454276765),(1392,609136625549340423124380074134),(1393,53332622417945),(1394,391858252256043033),(1395,609126650398519927660924878935),(1396,12080291865),(1397,9224227824150620070042),(1398,972895730301067411),(1399,391859901523484697),(1400,3726571094801937383449),(1401,14966071328),(1402,247715573369208839),(1403,38387896237737305700835372),(1404,30240126844950),(1405,75318694191126),(1406,968374535333134468),(1407,9076694401758298259591),(1408,117112149426308),(1409,75566940623001156706558099),(1410,8560320698775009263749),(1411,69825498636320),(1412,8523260544995784310824),(1413,4649007398023202455628),(1414,53199193175658590463164552),(1415,109411541114962),(1416,292766963879641105),(1417,864776894657568821),(1418,67626274054214),(1419,9187586561773535666329),(1420,9187586561773535436852),(1421,38387490413869084560539692),(1422,3837386689776091471910),(1423,8560302678878136598664),(1424,8781695141208258961583),(1425,9187577554024458166456),(1426,7969822193993922060423),(1427,604180027954741832651149353093),(1428,4990042272347147856988088550359193),(1429,7969898764533436194949),(1430,9076838540034976899143),(1431,12818833502),(1432,9187586561774408368312),(1433,8523251547150365376687),(1434,3837386685925653004295),(1435,896273507364388902),(1436,9408708773487305965734),(1437,9076811516241478590614),(1438,846777897163235461),(1439,1035937873579024425),(1440,68010010282024888819695752),(1441,463918595878494230),(1442,9076843046387410083975),(1443,1022420481855627428),(1444,9408947490108965699750),(1445,124806919266468),(1446,968391031027835033),(1447,1040455773166575782),(1448,1040457422433992870),(1449,3837283095438514528273),(1450,8523224525002509566087),(1451,4058752127208035786790),(1452,628947897897755379609068019862),(1453,864795044049420444),(1454,1031425481885761669),(1455,9076874545743393079471),(1456,9076626847213997645974),(1457,495453140528439334),(1458,8523251547150365401238),(1459,117659959222405),(1460,74357940935336641697374386),(1461,9408668240540769550486),(1462,8117414159882596360325),(1463,544992186539229222),(1464,463926292795432998),(1465,1148524020133961878),(1466,65289853477490068022427795),(1467,609136019573626447386241253544),(1468,9003056068993060806857),(1469,9076870068535266418886),(1470,9002984002601855557765),(1471,8523726910),(1472,819740898450972726),(1473,1035913683047817277),(1474,900805692213436477),(1475,3209981195394148917252),(1476,125355601207437),(1477,7969862734086948462728),(1478,972894631594852533),(1479,292763116058705949),(1480,8302007721203017785480),(1481,32946549349750620708782124),(1482,2109620692289712716710386317246500),(1483,14647106647829904506884),(1484,14647138180724011745284),(1485,9371972920119111884869),(1486,824242854582960260),(1487,7859137233649826865285),(1488,9371972920119112179817),(1489,125357748330601),(1490,8412616117600708796470),(1491,9408879910273145970824),(1492,7047444454062500708488),(1493,564567155771016743521914978461),(1494,59380608049188),(1495,3136320334185749331972),(1496,56826302738915410263580740),(1497,9076766473646993752159),(1498,31131979875570177766735876),(1499,4648863265240792809516),(1500,212944427136656475319624056836),(1501,9408879931166014644374),(1502,1787959290313760772),(1503,7121289990348714803263),(1504,8412688192242479177875),(1505,2039934),(1506,255034388472332383618454306820),(1507,8188108877),(1508,8191327264457543311495),(1509,3173083187703512612868),(1510,9408947493957323702462),(1511,9076798001594171441302),(1512,314465183056012789434441646124),(1513,279253416822448153),(1514,15089819488501457166344),(1515,1783495277937418316),(1516,6107603012),(1518,34088551628819),(1519,34088551653395),(1520,15053115173532311601228),(1521,69825498669088),(1522,5963285945831363328468749115490310),(1523,9002880406064719110308),(1524,45633893752854),(1525,4501496501875354673202),(1526,3837377671030823256069),(1527,1026918033095172228),(1528,1098984424568447157),(1529,3837386691973973729321),(1530,9408812373322977894601),(1531,69822679752751),(1532,1010189903391895629105350631430),(1533,247725470047715335),(1534,468430992873914404),(1535,1098984424232886429),(1536,959372835784401053),(1537,9076667383459068944534),(1538,14646962519995230396420),(1539,401453),(1540,968374535333232772),(1541,980479946911834696137732071462),(1542,19345063877848428137775132),(1543,4648867771589467684908),(1544,4648867771589669011500),(1545,125357748953229),(1546,3837386668332527419400),(1547,463926292258414633),(1548,105007051849766),(1549,491579),(1550,483357),(1551,247606143699950350403966746630),(1552,6198790622437203173461),(1553,9408965508355497582782),(1554,7969952822025367494789),(1555,118209782145156),(1556,69827176046639),(1557,14160666692),(1558,9408663735841026416790),(1559,3542180230654153293840),(1560,614092011044941609281114112152),(1561,11732696752056584101934),(1562,10469679129),(1563,3320778767723590647824),(1564,279253416017141785),(1565,55531444805705),(1566,743151115872550920),(1567,167679415926828),(1568,2361444477154332344336),(1569,314456114820962973672685223952),(1570,1040453574143418569),(1571,981902929958609095),(1572,9076798001594171465878),(1573,3837386676580274069545),(1574,4990022472863264961743147158880390),(1575,999917878961037335),(1576,30239858483222),(1577,486445941273698372),(1578,247725470584791078),(1579,57181383336013),(1580,532539),(1581,131407143452876),(1582,69825297129531),(1583,9076870067985376272585),(1584,1148544913740849353),(1585,544992186538844167),(1586,1098999269787607236),(1587,8560194582591139094664),(1588,103908211408928),(1589,14610114074992051601452),(1590,3837283095438648746009),(1591,572024229395554336),(1592,247720521641435143),(1593,10219933115482406223945),(1594,70126220906306276918108296),(1595,3837359659931050491912),(1596,3099287206958534279172),(1597,108312969494662),(1598,179774043832364),(1599,14631444681),(1600,73752887684684622807498884),(1601,57177356419077),(1602,1148555359436914878),(1603,1040449725718405270),(1604,1035953266741813289),(1605,7932969250889076744342),(1606,743151116342337544),(1607,12684271684),(1608,14966317118),(1609,69825297129527),(1610,105559626096665),(1611,105011884277854),(1612,1783486482179801134),(1613,55529968205861),(1614,572024229395554366),(1615,887266306096152584),(1616,1108012515215138985),(1617,3837138965954975301639),(1618,8523358237),(1619,1824027674583752780),(1620,14942434723934132338750),(1621,14646962510098753191940),(1622,436900846203641888),(1623,70126220825214540153864254),(1624,6789217027839052390468),(1625,53331481927712),(1626,572024777003687974),(1627,3837359659931050475552),(1628,968391031363379333),(1629,884827),(1630,574473094970082794893887996036),(1631,609136625549358428175966994566),(1632,8560262138234951311495),(1633,8560262142083443769477),(1634,574473094970082798742581878982),(1635,1548396),(1636,3837386668332997222436),(1637,8523395679932774531204),(1638,8523726942),(1639,490950090522533970),(1640,2988701341748555882518),(1641,31435871794158843363450912),(1642,3837386691975651647561),(1643,468429893161033801),(1644,3837386693624919089225),(1645,12027664488512367419431),(1646,32946918275626545650696196),(1647,4021840609817693560893),(1648,6778691661),(1649,463906499438460975),(1650,463901001544548359),(1651,2089231806845254059076751080964100),(1652,468430992672694351),(1653,1765480330611507246),(1654,74355948497810652570968233),(1655,1941564),(1656,1148538315999994054),(1657,9408961004756541432034),(1658,67077457584181),(1659,123709890928846),(1660,4021840609816753848364),(1661,436900845800595473),(1662,53332622712861),(1663,571992890830938144),(1664,1121515068766961860),(1665,7969961819877565268121),(1666,4990042282926429514369593045598345),(1667,7969822190145161535621),(1668,9187586568371612352696),(1669,65289927187904617560219783),(1670,1035950523265114246),(1671,75264118746180302954217619),(1672,972878685320454279),(1673,73753035317174660045906084),(1674,30225949719762040749342724),(1675,4624916815565338378304592417194137),(1676,73752887540551840397852804),(1677,1098999270056042692),(1678,959370087072440498),(1679,455617247499285297356117565513),(1680,9003056068993060610221),(1681,9187550532977523703905),(1682,9003074085041173471396),(1683,1121526065091354820),(1684,9076770979996407218326),(1685,9187519006128649724039),(1686,1121527164602982497),(1687,1842020078028251140),(1688,3837377684775725768740),(1689,1099002018902237397),(1690,1035925232349929606),(1691,7969961830873688367239),(1692,53332421566496),(1693,4362444832),(1694,75566940623003906559590578),(1695,9224493560170953719986),(1696,9002898420463295701126),(1697,8302025742199402438809),(1698,990910679573143685),(1699,74357719601440902302261449),(1700,9408884439714182586569),(1701,1031427680908943513),(1702,8781695141208057897161),(1703,8523368657784919343254),(1704,70126147096801536703266948),(1705,7933005276386621071510),(1706,1031430430157873321),(1707,1031443076219551945),(1708,70126220946839223790018693),(1709,9076770979996205965462),(1710,1121499673456427161),(1711,1098997070630109389),(1712,436884902143926289),(1713,1076417492459208774),(1714,549493036112338997),(1715,1013428677710028996),(1716,9076798002144061571207),(1717,8191327264457945718919),(1718,9076770979996205637767),(1719,140204444541154),(1720,572010484829003831),(1721,69218973125751839574630450),(1722,1098981675453817001),(1723,972883632652992648),(1724,8560262141533687939208),(1725,4706083593994918282795631124742276),(1726,10805321822),(1727,292768064666312729),(1728,1031445275242733721),(1729,968373436022988947),(1730,574473698252265855907775185030),(1731,1098999269854716051),(1732,1031443076219478163),(1733,9003056070092773687460),(1734,972865490711134217),(1735,972865490710093833),(1736,571992890830938160),(1737,8781695141207319584934),(1738,571992890495352854),(1739,9076798003793396162695),(1740,75264709168100248393285801),(1741,1040449724912705683),(1742,75264155698215245596508328),(1743,7563957791726800871560),(1744,2597141),(1745,6936696433977169420421),(1746,1031442526463713481),(1747,1062977070777794597),(1748,70126220906302428560302216),(1749,534855084371945943980223701127),(1750,8187813933),(1751,9187523509729485054105),(1752,9076798003793396162710),(1753,65289410679057909309161607),(1754,1044961020786090148),(1755,1648386740299874343),(1756,8523224525002509721750),(1757,959367887847833764),(1758,1144037465621381325),(1759,9003087595839921340580),(1760,1031425482020004004),(1761,30829748465705265861550086),(1762,810740302977540228),(1763,986386185466331283),(1764,9003056068993060544676),(1765,84023517582450822507331602),(1766,125906363785385),(1767,35738289086496),(1768,423386197419933718),(1769,5167947836),(1770,1121522215726538905),(1771,1031430430090764457),(1772,1040432680737775752),(1773,8523251547150365376678),(1774,47834460635158),(1775,591805464962424588981524570308),(1776,140203236565190),(1777,589329584920792348176835461254),(1778,1148545463832068262),(1779,38386715538020300621275180),(1780,8560118008751278293128),(1781,727940178971584252433408524294),(1782,1040457421293019305),(1783,79171347292193),(1784,83569393803297),(1785,224855832567814),(1786,959366236768223379),(1787,8523259933),(1788,8187715629),(1789,7859218300091178885256),(1790,64382716354892530093203609),(1791,5030592243528567713122289458528401),(1792,8302034750497363517593),(1793,16617114660564635238629881849370001412),(1794,4026900517),(1795,3557179437),(1796,391858251249369095),(1797,12027736547755672788998),(1798,463918596079820822),(1799,74356059178275094828277929),(1800,959367887847833727),(1801,475415222032777015772987179060),(1802,9408852905718818726041),(1803,35738288889881),(1804,1071984270166507591),(1805,1040457422434017446),(1806,1148544913942175945),(1807,1098994319904645284),(1808,125908511531209),(1809,4021858626415561875526),(1810,70124486754715918436475046),(1811,631423777755100336306609701014),(1812,9187523500931043066009),(1813,69826371133527),(1814,13429779179795774930988),(1815,6789217037184901226569),(1816,436900845800972357),(1817,1076477972109123718),(1818,40878466961410820634091620507504132230),(1819,824251651280019591),(1820,423386198426525721),(1821,1031445275242807497),(1822,9187577552925013500073),(1823,5030592243528567713127237730640022),(1824,7969898756287098986646),(1825,572011034853392434),(1826,572010484829003801),(1827,4685909891720273322016),(1828,8523364151435908554902),(1829,1031441426146336915),(1830,544994935452770340),(1831,3800484172986658922532),(1832,463926290647785513),(1833,8523409190730717511876),(1834,3837386660635610390535),(1835,463901001544704022),(1836,423386199433338905),(1837,2990417),(1838,55531176370249),(1839,47833453633555),(1840,463918595274121235),(1841,121332028120386467543837097988),(1842,33539064520742),(1843,3837386668333064380454),(1844,761192459464155268),(1845,4058752127208774099017),(1846,4058752127208975425609),(1847,77078245471472032650027186),(1848,9002857884217955917977),(1849,423386199231766547),(1850,255042852133805447216663412740),(1851,69825297244231),(1852,4649011904371877331020),(1853,247613700556351207093460582404),(1854,47832447107091),(1855,67075914219597),(1856,1918587497650707283972),(1857,5030592243528567699616438848528534),(1858,3837314627233714348040),(1859,10773348927599706152964),(1860,14315123789751604518916),(1861,7969961814928219381907),(1862,423386197419933721),(1863,8301994206005149507720),(1864,7121271967703197057160),(1865,53331213131793),(1866,139652338819167),(1867,1581245),(1868,999917878961823879),(1869,139652338819104),(1870,999917878961578119),(1871,69826371084375),(1872,572017629976780822),(1873,15053002574194771812358),(1874,38386900045993434027507756),(1875,4464566973385440542788),(1876,124809335447748),(1877,30829305680793252013326340),(1878,8486529194685113376822),(1879,1144037465621504206),(1880,609138438975003848568770707606),(1881,1071983720276615337),(1882,21761550277852453192908804),(1883,17531416839961858464342022),(1884,136905774579814),(1885,27203819656181702929203204),(1886,14905261978522136944672),(1887,4058752127205888016406),(1888,572013781216305199),(1889,999917878961954963),(1890,8560118009301034123397),(1891,71939646596761015184359593),(1892,9076622342514455814294),(1893,65289410719601851297374341),(1894,572004986935435337),(1895,30226798337552225583816757),(1896,454896551270432813),(1897,8560329705974398263431),(1898,7933005263191407771793),(1899,1918587497651042828292),(1900,1783478785128718412),(1901,1648378493358686257),(1902,8449433044008532385925),(1903,77078245480485829779841196),(1904,222854899623056136557652131844),(1905,27203967257159742351712262),(1906,3320805793169444233245),(1907,990909029500002437),(1908,391847256133115929),(1909,1121527164602957921),(1910,1144031961619898430),(1911,963883583378350217),(1912,9076870067985376362662),(1913,3837377660034230853640),(1914,65289853418943272866545817),(1915,9076870068535266394247),(1916,30830929165428868883472390),(1917,74356870835014338048475289),(1918,4095641109555126394930),(1919,463904850171043881),(1920,23295224899442457445257082081251963003765472526360),(1921,3837386668332997222408),(1922,1819487788119474220),(1923,4685972946511357853718),(1924,30830486416546749686530052),(1925,3210048751038498021398),(1926,423386199232012307),(1927,7969961814927749570696),(1928,572008833883758630),(1929,391851654649405465),(1930,222852783929048802568889098284),(1931,9076653869361651949734),(1932,38387232159450402621153321),(1933,1112492474403037348),(1934,468429893160902701),(1935,70125630574459423940616337),(1936,31131795439656287464644612),(1937,436884902143983641),(1938,38387232159441056772317225),(1939,25993934493259411985842180),(1940,141574579910033237399801658761354114285572),(1941,1004372540053184550),(1942,3837251556495415607321),(1943,3136189716049170718726),(1944,1035941177416278183),(1945,4058752127208505663561),(1946,69825498636368),(1947,5839167556),(1948,65288783381669163635449991),(1949,454896551270432809),(1950,255033179546553315131432206361),(1951,722988418740655753939327975428),(1952,27203708975707365537005572),(1953,3959857188),(1954,572024229798355023),(1955,30226244885681618611650564),(1956,122408203811973330150506500),(1957,257522055688347380787703758852),(1958,572013783632502857),(1959,3837377684775725506565),(1960,4464575992130506637319),(1961,4464575992130506661895),(1962,1842033274382549031),(1963,3837283095438514528281),(1964,143617668984422448746939432964),(1965,38387933077173461364097068),(1966,423386199433158681),(1967,7248240693),(1968,9076653868811761819798),(1969,963883583378350231),(1970,436884902144024601),(1971,391843405828792327),(1972,30829748429675369062522886),(1973,105007723020320),(1974,1819524072808636460),(1975,67076048461901),(1976,990910679572619397),(1977,8523409194030192042134),(1978,91813382119446),(1979,554003234286264358),(1980,463918594066292755),(1981,31435871762645741338026025),(1982,240189082819664412155060797484),(1983,15052980065543490486348),(1984,14647106637931078631428),(1985,19647332235249081842475045),(1986,468430991934283783),(1987,468430992672546863),(1988,7969862735736215904406),(1989,9076798001593164652694),(1990,1787975784867184646),(1991,564567155623429275735309942941),(1992,807168341448865030987638505513),(1993,2619671861042153185284),(1994,28412966877247168575635460),(1995,77831357261185869416809557770142315871913926390382596),(1996,468412297619251205),(1997,35738289045533),(1998,427889798859579414),(1999,14499388562457818710020),(2000,17282032998601409581726821136954605572),(2001,463918595878076423),(2002,123616465476733266517180420),(2003,123314123332355772111192068),(2004,31435871731119442756968455),(2005,5922721126019523290836145675747332),(2006,2089311044680134223620899460161575),(2007,2069055869152957731257123457777668),(2008,74357498236005667501957255),(2009,74356059178275094828253334),(2010,2089311044680208033113542966165508),(2011,3136189702855031185414),(2012,69824827506767),(2013,57177826205701),(2014,9408663735840623763606),(2015,83571340214296),(2016,549962109153704292830125639209693422665772),(2017,2089249138005693364918512594763780),(2018,3837242545447534395399),(2019,745532),(2020,1148544912062988454),(2021,48851238431118070454551571324933013510),(2022,970576426634427123838486642694),(2023,2619680866042317520900),(2024,5704925189),(2025,1148543256016715840),(2026,1837538475210555468),(2027,4021858607171692167176),(2028,2576081446922965011248275169624070),(2030,232759024658543927256024285207),(2031,28412966877263662860697624),(2032,69825297096763),(2033,3763586205431351590988),(2034,9408695262138332397718),(2035,7969862735186661417110),(2036,68009493813735866452091030),(2037,141569428867573553478963633728785825710084),(2038,7248240669),(2039,1159778958623053162673934205555263562645028868),(2040,243207575561093124),(2041,50779349004306307181355062),(2042,980479945325401194999694303268),(2043,3837170491702525632548),(2044,1000375239235944641954280972324),(2045,247613700556333186097881333764),(2046,1783460090947706924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749861,get4 s2749861 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749861 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b920cbc34f11bd 0x1d420ccc31706ee 0x88c39b861502ce 0x153478481ed1f6a) (w 0x7947f687ec86ef 0x8ac11481b70c2a 0x245c1a7814889a3 0x203445e44fd934a)) (q (w 0x134402684fd1166 0x1c9c1bb8451136a 0x111408285470a66 0x44c088878b0a9a) (w 0x105462b860b12f2 0xdde28c8f950a6a 0x399418b837502d9 0x3ad405782ad05ba))) (q (q (w 0x12dc784881303da 0x2be3c58d15093e 0x14647e3873702cd 0x7b41d38faa82cf) (w 0x2bc24f8f911ff6 0x14d40b38ee51a2a 0x14642a680951f2a 0x1e443ed87951076)) (q (w 0x25e408980a30222 0xf0c60540af9fe6 0xddc7cd8315078e 0x4440898e5d0f16) (w 0x1d2a0b6cf9512f2 0xdde18b83758dba 0x3fac0f282830c2a 0x301c156884d1882)))) (q (q (q (w 0x397429a8c1d02da 0x3e543c58791015e 0x25408981110146 0x3fcc4bc85190a9a) (w 0x14d204ac5191fa2 0x2be28c854d1c62 0x3f468a84b10be5 0x153401a85350196)) (q (w 0x25405789790a32 0x640c58f94815f 0x5b628c85350bee 0x12de01a80191fe1) (w 0x204c2fa81891d69 0x38c468a849f0962 0x6401a8f95096e 0x25e406585350a9a))) (q (q (w 0x2bc04a80a30a32 0x12de28c8fde815f 0x1e443c58ff90f11 0x25e428c854d006a) (w 0x13f67e488ee89a3 0x1e8e1118e650559 0x78c47984fd11c9 0x382c2fa81950f46)) (q (w 0x3f3c16b8e4f05f2 0x20ec22280fb0ec6 0x13443c587cd1be6 0x25e401a80fd01d2) (w 0x25454681bb0a9a 0x134605785190146 0x17ca27ec34f0605 0x59c75d45f59c16))))) (q (q (q (q (w 0x14d425b85f3084a 0x32c2a6803519c2 0x254051851912f2 0x10a204ac4d1015e) (w 0x113452840af8912 0x3a544b24167882e 0x1d8e0178fc489a3 0x1544019802b044d)) (q (w 0xbec06e47638ec6 0x1e8e0108dc485f7 0x3ca2406cfd312d1 0x4442a8481385b2) (w 0x190c14786b0922f 0x3b3c42a81ed1dfe 0x12842ce8fa70dca 0x221c28c82d70946))) (q (q (w 0x1644268ca2936b 0x2f6e52d883d133a 0x8a443982a50f1d 0x154401580330d3a) (w 0x15425edcbdb099a 0x12d468a87891f96 0x1f8417986dd0ea2 0x146417a87630f0e)) (q (w 0x146429a80e901fa 0x302e25a869c85e7 0xe6c7038ca38ea6 0x16743724dc590f2) (w 0x15440b38ecf1c63 0x146407480fd0f12 0x181c3598ef082cf 0xbdc3a94e4f8e36)))) (q (q (q (w 0xe4c7f78f089d6b 0x1e247fd855105ee 0x20bc0b38429093e 0xbcc07480fd1be6) (w 0x12d45ed41678a32 0x146462c8fc70ea6 0x2f6e34e875285e7 0x1224214882d10ee)) (q (w 0x133426485510056 0xbdc0da80fd1cf2 0x3f1c6e985190ec6 0x59c3b182f7146a) (w 0x3aee05180950a32 0x172c3a984b5014d 0x6d417b8ebb0b9e 0x28c04a81670ec6))) (q (q (w 0x4542a841678a32 0x1425287bb099a 0x3a407e85191be6 0x113402c8486800b) (w 0x14640b38534822b 0x1b9434d881282cf 0x154478486031c9a 0x1e2454684a30b3a)) (q (w 0x1d8c07e80e9000a 0x14640b381bb18ae 0x190a0b3c0950146 0x1e444da47bb83da) (w 0x37cc1ec80fd01d2 0x204e28c82d71c12 0xe4c1568ff70fe1 0x381c3a9819505ee)))))) (q (q (q (q (q (w 0x176c25884b50bf6 0xab643282d7094a 0xb5c17c81b517b5 0xa0c11149b5893e) (w 0xe8c3f881e514ca 0x1b9439c89b505ee 0x133426987bb108a 0x14d46e28813055a)) (q (w 0x1e2c43c83d90f92 0x3a46f987830f22 0x3f407d80950146 0x59c28c82d71c12) (w 0x294c1418a64855b 0xe8c3c887f103ca 0x6ec17c80e90726 0xb5c07e8e09055a))) (q (q (w 0x20a20b3c51902ce 0xab62a88b4308f6 0x1f6a2e0c7db0b81 0x2e42148813905a) (w 0x154401580330912 0x20a600084cd0992 0x16405c80330aa1 0x20f452d87db089a)) (q (w 0xab24dac0011052 0xab606587db0fca 0x14643c487570aa1 0x2f6e68a87578032) (w 0x26d441e82ad0ead 0xab628c8019082e 0x188a6e2c01914b6 0x4445ee4e4d8cde)))) (q (q (q (w 0x6c00a822697bb 0x2e275dce7d0f2a 0x3b960f58ecf805e 0x44c0f58ecf0aa1) (w 0x115a767c7d50f0e 0x3aec4188ef183da 0x10a43ee88271dca 0x1e52772c4a11f4e)) (q (w 0x2f74425831d03d6 0xaac7e0484b8792 0x1e2c3c88f9b054a 0x21f44258113170e) (w 0x2f7428c80191d9e 0x212e29a8f190792 0x1b92726c6071c99 0xb740cc4f2985ba))) (q (q (w 0x30ce61986e48333 0x1ac4370828f062d 0x3e560f687bb0c82 0x1e540c586370949) (w 0x2f7231bc0191d02 0x1e540f280cd1866 0x30ce41180191d76 0x129476c8843136a)) (q (w 0x3aee2e585d10b9e 0x2e1c6198ea30aa1 0x1b7436c81691c12 0x12d47b787530bf6) (w 0x59c28c84b1082e 0x85404a85d10b9e 0x25428c8ebb0032 0x2f92751c21502ce))))) (q (q (q (q (w 0xea41278c0704ce 0x20cc41d880f0fce 0x203e76b855108ae 0x2f963d787d90389) (w 0xc3b180ff04ce 0x17ec39c8169101e 0x12c425a8f6f0ea6 0x146475182ad1b8a)) (q (w 0x172c2e781670146 0x203e00c8215012a 0x14d2751c26b0389 0x1fba407c519101e) (w 0x1b9407f869d1fda 0x98430287b110f2 0x1f4c3ed87dd0fb2 0x154401980b90452))) (q (q (w 0x1d8c001844d00b2 0x18142e086e48fdf 0x1fbc2148827105a 0x17063b180030032) (w 0x20a42e0859d1b89 0x59c04a80a30a32 0x11ec7d045c1842a 0x32c06685510dca)) (q (w 0x59c05185190eae 0x1b923abc019042a 0x10a406688270c0a 0x37142ce87571cf6) (w 0x28c0b380950a32 0x18162e08019042a 0x17043028ff11f39 0x8540518019012a)))) (q (q (q (w 0xac05c45c18a32 0x3e442a880330c0b 0x15423abc7631d0e 0x20dc3ab8ff108ae) (w 0x176c42d885f0faa 0x128420b84b51522 0x28c28c85c1093e 0x6410a8167012a)) (q (w 0xce41a788ae8b83 0x39ee48783030fdf 0x286275dc80f0b81 0xb8c19e8e1316ba) (w 0x14d2709c91d1162 0x3b9275dc5191d76 0x44c4da8551089a 0x8540b380950a32))) (q (q (w 0x3f1c136869c9f3b 0x26940a44fa18e96 0x16747d04fab869e 0x21e42528215012a) (w 0x237a7d0cf9d0f2a 0x13447188a91f56 0x154468a81051d0a 0x39c7d084cd1052)) (q (w 0x25405181670a32 0x6475d880f042a 0x9441b68e2c9f43 0x210c411887507aa) (w 0x39e42ce86e5108a 0x2a441368de69c5b 0x79471685d5146a 0x3a040668e7d17ba))))))) (q (q (q (q (q (q (w 0x2e1c2a884cd1f3a 0x59c04a85191f42 0x3aec40782150146 0x1d5c6194e2d8032) (w 0x21943ea8847106e 0x642ed885b10be 0x128420b84b51522 0x25428c8e2d093e)) (q (w 0x3aec407821502ce 0x203e72789608eaf 0x1d5e28c87570a69 0x3ca2716ce4f1179) (w 0xe9c34e4ebb8e72 0x183c36c874b0e9e 0x201c3ca8b4310e6 0x1d4a794c4a514b6))) (q (q (w 0x12c425a85fb02d2 0x172c2e780e71e52 0x14d400c8215012a 0x32c07f4f298a32) (w 0x129452d87b31686 0x384c49a4f9d8032 0x3ea43ec8e869c27 0x3fc74087af0ec6)) (q (w 0x85405181670a32 0x6cc15182228f5f 0xc923ecc3030826 0x1f6449581e305c6) (w 0x384c1eb87ef0eea 0xe343d78f7911be 0x12d42fd875302fe 0x647948f9d0962)))) (q (q (q (w 0x59c05185190a6a 0x172c2e885cf0eae 0x3f1a192c215012a 0x28c3f787d9071a) (w 0x1f664d283d7042a 0x39e43ec81ef17b5 0x8540518167012a 0x146429a80f901ce)) (q (w 0x7bc30285508fb3 0x18163ea878708a6 0x12843ec87751181 0x181442d80950bb6) (w 0x59c05180e701f2 0x1542302c519042a 0x127c26688291fe2 0x1d5c30288e28fb3))) (q (q (w 0x3e429a87d9064a 0x854051809502ce 0x8540b388df0a32 0x1cd47b78dc48c0b) (w 0x14d430285d50bae 0x59c04a80a30a32 0x2ffc46d4605842a 0x2ffc46947ef9256)) (q (w 0x1c3c3f78777124a 0x242a3f7c80d1c26 0x1fbe3f789131236 0x3dbc406cdc50a69) (w 0x1fbc2ea85d70e6a 0x59c05185190c0a 0x18161928215012a 0x3e523f7c1051685))))) (q (q (q (q (w 0x176a414c7bb09a6 0x20a4266844b1dca 0x3b3c43e885b064a 0x14d404a879507b2) (w 0x2cd410a81671906 0x18143ab81ed1cfa 0x1dd44b243258a32 0x1d5e38789848c0b)) (q (w 0x20c4414c1e91f21 0x15443cd87990fd2 0x88c1158ff100d6 0x20a4114491b8ec6) (w 0xc065806b0aa2 0x1e3c3cf87b101fe 0x7143e987db1062 0x64c1cf83fb1236))) (q (q (w 0x12d42fd87530316 0x28c6e282ad0962 0x2542e585cf02ce 0x64192821518b2) (w 0xbca156c5190a6a 0x62c1d086371a76 0x173c051816701ce 0x85419280950b96)) (q (w 0xbce28c85350032 0x18da3cfcf790f5d 0x18de5ee831d03d6 0xe7c1158ea30ea5) (w 0x26743eb884d08f6 0x173c76c883d14b6 0x1d4a414cc590b96 0x12c425a85fb07ee)))) (q (q (q (w 0x154431b83c71052 0x6415682f3170e 0x14642e785cb0a6a 0x8540518167012a) (w 0x26d45ed42ad864a 0x14d47e38753096a 0x146407380f90742 0x8540518167012a)) (q (w 0x7a411142f3864a 0x1d4c1cf87e9038a 0x218425a87d5109a 0x17042ed8e7910b6) (w 0x31641568167012a 0x85419285350032 0xcf418346378a32 0x257c492870f05c6))) (q (q (w 0x1d8c5f280fe9053 0xa9411148318006 0x18e43ee87f31d46 0x15445a186e51f4e) (w 0x32ec06580cd1b5a 0x18dc3d784a10b3a 0xab40b380950b82 0x14d400c8c5905e6)) (q (w 0x1f6428c8215064a 0x28c28c85350032 0xbce10a8167012a 0x17062a884cd1cf1) (w 0x3a8c7cd83150445 0x1e442a887d3109a 0x176c70484cd0f06 0x1d3c3a9885b0dba)))))) (q (q (q (q (q (w 0x30741d08ecf1f8e 0x25428c80e701f2 0xab4192821502ce 0x38c42ed463785e6) (w 0x9543f6885f1086 0x3a040668e7d03ca 0x2e1c2a884cd1062 0x1d4c25a8e788f5f)) (q (w 0xab43d7839f1f8e 0x1544266879f18b2 0x59c29a8019170e 0xc9417980a30c6e) (w 0xab610a80950a32 0x28c0b385191019 0x3dbc04a85d70baa 0x212c10a82ad0e6a))) (q (q (w 0x59c04a8519055a 0x1fc2156c325042a 0xa9c61b42f3878e 0x8a40158550864b) (w 0x17ec1928f910c6f 0x26743a981e702d2 0x3d4c3b181b70c2a 0x172c76c88350f16)) (q (w 0x1b92192cc1d0b9e 0x1854306876307a6 0x22a23cfc59d1976 0x1ebe4718303069e) (w 0x242448589f51fd1 0x3c0423787af115a 0x6cc30a8753071a 0x26dc0148f530ec6)))) (q (q (q (w 0x154447581051fe2 0x1e7c73c84c5099a 0x28c0b38547064a 0x39c3058215012a) (w 0xab45468c5701f2 0xc9660e85190a6a 0xf6454882e117d5 0x14d460e83250e6a)) (q (w 0x8540b380950a32 0xea2170c0e7055a 0x1e4c4ce43259e3a 0x185434d87939f5a) (w 0x1b9439c83250ea6 0x3342a88ef90c06 0x205c07f80030196 0x108c76c84a50f5a))) (q (q (w 0x172c29a8425083a 0x28c0b385190b9e 0xb841568215012a 0x13343c98ef88f3f) (w 0x1a6c3b18ed70aa2 0x1d3c3a987390c2a 0x28c0b380951f8e 0x10945468c57042a)) (q (w 0x1e4e15685190a6a 0x3a02192c7390649 0x18343b186e5019a 0x1ebe2ce8cbb0c2a) (w 0x185440a83250e95 0x3fc3b187b10c22 0x13342a880cb1fe2 0x28c3c987af1cf2))))) (q (q (q (q (w 0xb8410a809502ce 0x14d42128c570f3e 0x1b92192c2ad0a32 0x1ecc30680ff019a) (w 0xc9439a83d91522 0x25428c8535084a 0xab410a80a302ce 0x32c2e042e185c2)) (q (w 0xa2c1438b7e864b 0x1e7e3bf88e28b83 0x8a41478d6100d5 0x1fcc00181e916c6) (w 0x21341cf80ff1f2e 0x10943c9879d0f5a 0x129441e8a8d18b2 0x173c2e585351db2))) (q (q (w 0x28c0b380950a32 0x1f6610a82ad18ae 0x213426681e70c6d 0x1ea43d888070f1e) (w 0x2a4231bc0ff1d02 0x334192873517d6 0x10941cf87af0c6e 0x146429a8c590f26)) (q (w 0x315c0b380950146 0xc963ec8215055a 0xedc5668b5f1dbd 0xcf418483030dd2) (w 0x2494469871f05c6 0x18de45c891312ca 0x1fb23c9c32505c1 0x1e2c7cd8223050e)))) (q (q (q (w 0x185434d87631fd6 0x14d43a980e701f2 0x1e4c1d08c1d151a 0xb8415680a30a32) (w 0xdb43a842e1842a 0x208c61983d50c1a 0x3be45fc859d0baa 0x39f45ee81e503da)) (q (w 0x14d45468c570006 0x133428c82ad05c2 0x8a23c9c215012a 0xb7418e81b71ffa) (w 0x38240f58763005e 0x1e4c07f8e810f5a 0x14d42128b870aa2 0x85405181670a32))) (q (q (w 0x39e20b3c2ad05c2 0x3fac7fa44259bce 0x183434d8ebb0f27 0x1e2c3c947af8f16) (w 0x1b641d387508f27 0x1ebc7f686190f26 0x32ec42047518ec6 0x1d443c58c570c2a)) (q (w 0x2a3429a80e701f2 0x146410a80a302ce 0xdda3c9c2e1055a 0x5a40b580bb0506) (w 0x1e4c26484d50ea6 0x2543c587ed03ca 0x18543088ebb036e 0x2a3407380f90ea2)))))))) (q (q (q (q (q (q (q (w 0x146429a82150146 0x25615682e102ce 0x185404a83751c11 0x14d407380f90ea2) (w 0x28c28c8167151a 0x25615682e1042a 0x3e41d08c9b0ea1 0x2a3429a832501ce)) (q (w 0xb8410a80a30a32 0x39ea04ac095055a 0x1dd449b40a3839a 0x1334269899e8177) (w 0x146429a84231cf2 0xab63bb88e282cf 0xf4c3f2825303ed 0x267c31f84530f22))) (q (q (w 0x3d441e941f78c06 0x7dc35882530516 0x3cc0668fa5110e 0x180c04a85190dca) (w 0xb863ba88e283ef 0x114c3c5432591e6 0x21042a880f901ce 0x22a21bbc51918ae)) (q (w 0x25446e44d595d2 0x1d4616b8e088c23 0x2c3c0a747939be6 0x1ebe2c4808d1722) (w 0x73c343870f1a25 0x14d420a88ed0fb3 0x20560fe890e901b 0x205e34381cb1b91)))) (q (q (q (w 0x36d2406c5191019 0xc2a418c6870396 0x189c3808697198e 0xd3446f484b8c52) (w 0x242e37389c890bf 0x1bf417289d30ed9 0x1e4e28c87929237 0x100c3c5811318a1)) (q (w 0x1fc24c2c3c717ba 0x9741b589b59a76 0xc1c374876d0d76 0x1fca35dc90b1236) (w 0x1e2c1318e0905ba 0xf045ee84030802 0x129441e89850d76 0x172425885f11db2))) (q (q (w 0x146429a85cb0b9e 0x144c349849c8d77 0x2a3444788b30116 0x1e9c2fd88bb0326) (w 0x296a4dbc535082a 0x1a9c4e4c94516c6 0x15443b6849d08ee 0x78c10282310466)) (q (w 0x27cc19781050dd2 0x23841718b6b1aea 0x26dc27684b10d76 0xc0c3ec890b038e) (w 0x10542e585cf0b92 0x308428c85350032 0x14cc39385470b26 0x34bc57d46bb8bde))))) (q (q (q (q (w 0x2aec4578693093a 0xf0c4da49f5882a 0x20f400c89850802 0x2ba628c85350962) (w 0x1a9c3648ddf1391 0x295c2a8876d08ee 0x78c0fe8205020a 0x10542a3832f0662)) (q (w 0x1c7c17184b109da 0x129457489f51ed6 0x13b425885f11db2 0x1f6435d89b7071a) (w 0x172c2e785c909aa 0x146429a8019082a 0x1c9c2a385931842 0x154235dc5ef0a66))) (q (q (w 0x182c0718d2f034e 0x6428c89f5115e 0x14cc39385470b26 0x12942f884ed0bde) (w 0x69e2e785cb0962 0x26144dacc591369 0x3b6441e81a7130b 0x172c2e784b10be2)) (q (w 0x69e28c85350032 0x73c343870f1095 0x105419d81a7136e 0x164c61085190a6a) (w 0x17bc29987270a8e 0x23da0d3c6bb09aa 0x26144704593930a 0x183c6f546bb8032)))) (q (q (q (w 0x23bc22286030aa2 0x2343498ba7092e 0x23744068a8d11ca 0x20f43f186bb061e) (w 0x13b425885f11db2 0x10542e585cf012a 0x1aee0d385190a6a 0x2036043869318cd)) (q (w 0x212e20a88951576 0x3e744dbc69b0ea5 0xf0c1fb81f90fe2 0xc5ee8e7d078e) (w 0x20f43d687e301fe 0x642e585cf1db2 0x20344a149c98316 0x10542118417113e))) (q (q (w 0x227e04b8026901b 0x37bc0068087039a 0x2724461884b1c6e 0x3b643d680ff0192) (w 0x4142a88445101a 0x64c46e87d91d06 0x1aec2fd817f0316 0x2542a3853305e2)) (q (w 0x146429a8019082a 0x69c09785ef0e4e 0x18540e146bb864a 0x3b6417c8e070fae) (w 0x1d4c3a784b50dba 0x1002406c8f50736 0x212e4da84050506 0x261448489b58736)))))) (q (q (q (q (q (w 0x27d628c85350032 0x17c441e89b511bd 0x14d42e585cf0962 0x1e4c4e449b58a32) (w 0x173c25288e114af 0x4bc28c85350b96 0x2c3e1cd875295d3 0xfdc4c84b359212)) (q (w 0x2e1c5afcf6f0ea6 0x146429a84b50032 0x12d459a8bdb961e 0x62c28c853515d2) (w 0x147d188ee95d3 0x37fc25a8ba7020a 0x237c6f78b0f010e 0x17ec0bf8ae9061e))) (q (q (w 0x14cc35d880d136a 0x642e580950a8e 0x17bc39385190a6a 0x1aee19281a7025e) (w 0x3b6441e89c90b25 0x164e00c85cb0b9e 0x62c1fb8b871321 0x12d47b785fb0ea6)) (q (w 0xcf44f585930962 0x14d400c82f106a6 0x1a722c9c12f0a32 0x1b7470382f90c2a) (w 0x27ac59a839b0e9e 0x21dc4fa8a57068e 0x173c76c84a5107a 0x20341a3812f0b96)))) (q (q (q (w 0x146429a80190b26 0x2f6a4dac095064a 0x12d42fd8b350316 0x20341a389b50962) (w 0x2540d386bb0b26 0xc9428c85350032 0x164e3ec8926834f 0x146429a84b516bd)) (q (w 0x1f6636e82f88d77 0x203619e833b1841 0x69e2a381a71d29 0x23844dacae51151) (w 0x14640d38e79099a 0x1cfc7e18f089393 0x316429a8f6708f6 0x27d628c85511b5a))) (q (q (w 0xdc5e28faf11d9 0x27d409c83f7063a 0x2e1c2a888a901c6 0xe8418181cf11c2) (w 0xc943a78dad071a 0x146429a801905e2 0x27242ce84a31842 0x182c3d78aba9393)) (q (w 0x25447b89250b26 0x295e28c8535082a 0x3a141dc80871131 0x5fc0348e830292) (w 0x1e6442581870c22 0x44c1d087830f22 0x154408280cb170e 0x1c9c2a38533099a))))) (q (q (q (q (w 0x14d400c82f1012a 0xc72425c12f0a32 0x1ea401b878f078e 0x2112574c0ff1d02) (w 0xf1c30686390fe6 0x3345ee8e7d0dca 0x2e1c2a88ae9108b 0x32ec7e38dad0742)) (q (w 0x295c4258e790b3a 0xbc40d3832518b2 0x4bc28c85350032 0x21844c2484b9392) (w 0x2e1c2ed86bb10ba 0x127c00c87530742 0x146429a84b50942 0x105417885930d77))) (q (q (w 0x164e28c85350846 0xbc42c986bb11ed 0x69c19280951096 0x146426689b48b27) (w 0x21d47d7869c9097 0xc7401b878b178a 0x2ba44fa813907ee 0xe845c38551108a)) (q (w 0x167465d8fc71b5a 0x69c470884b1cf2 0x146429a801905e2 0x1842422c32518b2) (w 0x164e2c9884506a6 0xe3418587010c51 0x23dc0e7870f0d1a 0x1aec493891f0ea6)))) (q (q (q (w 0x164c2118417096a 0xbc40d38325012a 0x164e28c8535082a 0x24a2422c6751b15) (w 0x134c313863d0cea 0x185473c8927099a 0x1b7436c82f90366 0xe6c34b874f1f8e)) (q (w 0x25447b8909166a 0x164c29a8415034e 0x307a425c519064a 0xe6c70382f90c2a) (w 0x3a43a882d7161e 0x237c42ec5190a6a 0xc942c980951096 0x2cd458786ba9097))) (q (q (w 0x14d40d3884b096a 0x164e28c83250b26 0xffa35dc5891c81 0x212e17c8c1f04c2) (w 0x26161c783970fe1 0x1224214816711dd 0x34bc0998db9105e 0x13342648551020a)) (q (w 0x14d400c81a71cf2 0x164c40682e30a32 0x25a43b9895e82cf 0x37347df81670846) (w 0x146429a81a71842 0xe8446241678b26 0x3408f8a6e936b 0x18dc06481cd038e))))))) (q (q (q (q (q (q (w 0x258422983770f16 0xc3c4a0808d174e 0x4bc40682e305e2 0x21043b98519151a) (w 0x69c2e484cd0a96 0x59c30885350032 0x25121bbc5930a32 0x78c5b789610f5e)) (q (w 0x15440828db91406 0x184417181a706ee 0x203428c8a8d02ce 0x1ebc4a443778b26) (w 0x1464546837712ca 0x18442c9880d034e 0x18446e688ed02ce 0x6841dc43778b26))) (q (q (w 0x1c3c481894311aa 0xe341d08829060e 0x108c20b84b50ea6 0x69c04a816706ee) (w 0x14641928535061e 0x59e2c9880d05c6 0x4e41fb83fb0521 0x1ab401b802f0062)) (q (w 0x43443f87ed0aa2 0x183437283d30fd6 0x14d400c8c5903ee 0x36b43a782f10a32) (w 0xc3c7df88ed01c6 0x1d3c1c683070e1e 0x23b2018c2e3101a 0x6841dc88e51c5e)))) (q (q (q (w 0xc430888c311d6 0xe341d083070e1e 0x128c2ce8cbb0e9e 0x69c171880d02ce) (w 0x1354018c3250b26 0x7de43c869c82cf 0x18541bbc7d90e9d 0x1676587839b07a7)) (q (w 0x1ebc558463791ea 0x167430585191226 0x237a2cec637068e 0x20b405746378062) (w 0x70c2a887db0056 0x381c17c84cd0992 0x3f1c00286dd1cf2 0x2c3c1cd84b50e9e))) (q (q (w 0x59c097859d0c6e 0x146429a80190062 0xc3c0d38325012a 0x36dc5b740058b26) (w 0x11342a84031933e 0x59e07a88ba815f 0x230a057c113015d 0x67444941a793f6)) (q (w 0xe4420045939186 0x1c3c0e788448b3b 0x1ab64de8f8e8c6f 0xedc56889f319d9) (w 0x276a3d7c71f05c6 0x20a61f389f3159a 0x53a422c2031405 0x4e2489c08d0b12))))) (q (q (q (q (w 0xb1412e49bd809e 0x1f4c0e149c98572 0x6b40d088ca93b7 0x1c3c0e78aa693eb) (w 0x280e3018dea93f7 0x238a52bc10512f1 0x3d743c44aa796e6 0x15342fb8019006a)) (q (w 0x14644bc80cb0a6a 0x39644544789800a 0x1e2600287891563 0x38fa501c7e11405) (w 0x151c29985f702fe 0x25e408285ef0e4e 0x1e24308835915a3 0x13ea574c8e3000a))) (q (q (w 0x12c4263847710a6 0x14d40b681931be6 0x153401a85f70be6 0x3d820b6c9790a32) (w 0x4bc0b644779052 0x5b63c48ae9000a 0x238446f8105154d 0x14558800512f2)) (q (w 0x14cc3bb8e3e8f13 0x238c4d287270a8e 0x2543de8979020a 0x140b687890c22) (w 0x230c38f84768f13 0x11de4bc810511c2 0x308423b80ef1fe1 0x14d400c854d006a)))) (q (q (q (w 0x237c00289790a32 0x214e39b85a088ef 0x11dc46f880d11c1 0x3eda23bc0051562) (w 0xa0418b4aa7825e 0x1fb455383c71f36 0x1cdc5288d150d36 0x1d4c3a784b50dba)) (q (w 0x12dc07c83a10f16 0x4bc29a8c590196 0x25e428c854d006a 0x21161718844896f) (w 0x143c484b708ed 0x5b60b688ea88ef 0x25442e812f1e5d 0xe5c76844b7806a))) (q (q (w 0x5b6156816c8f13 0xab601a80f51e5d 0x11dc4bc85190a9a 0x21760028ab1000a) (w 0x25e428c84b70a99 0x217423b800502da 0x19ec444400591e6 0x36e20b6cdb90e02)) (q (w 0xa1c0fc447785c6 0x217673e8bdd096f 0x22a42e881310bed 0x294600285d112f2) (w 0x23aa553cd2f07b1 0x238c5288ab18efe 0x142e88ab094a3 0x1a344e6824c95d3)))))) (q (q (q (q (q (w 0x238a59ac1cf1bae 0x2b444d24ae995d2 0x294404a87bd0c22 0x8f42094ad195d2) (w 0x4140a485550606 0x144bb89790782 0x2543de8ae915a2 0x90a11ec61114a2)) (q (w 0x238a3dec1ff00ea 0x3b2211ec8df047a 0x1f9c2cb4a518e46 0xa2c01b81f983f2) (w 0x1544750831d0c76 0x141e485d70a32 0x442434597812a 0x107c77047e7883e))) (q (q (w 0x18ec14581f895a3 0xf243b08f11099e 0x14642a68035012a 0x1e520fcc00512f2) (w 0x2012574c0e301e6 0x2a4430686e5019a 0x1cd400c8a5b18b2 0x5c0e04805907a)) (q (w 0x22f4301861b0c2e 0xaec32741c19176 0x1c8c1028681065e 0x2394574845311de) (w 0x15441ec8735088a 0xaee00288e10a32 0x203415d844d15d1 0xf6445488e105c6)))) (q (q (q (w 0x146400285510c22 0x1457483d88577 0x185e15d88af021a 0x20140e0c7dd0381) (w 0x175404a851907b2 0x1cd411e8f6f0bae 0x3cc5534b5f800a 0x37340028b5f154f)) (q (w 0x203415d810508ee 0x7025afc6110c2e 0x25445d83d9083a 0x145af8aa7000a) (w 0xaec08284771b9a 0x7063088617101a 0x8f42cb810f1151 0x107434e41c18382))) (q (q (w 0x14644028dad1522 0x1cd47b7883d10ee 0x175c2ea85190a6a 0x239215dc005047a) (w 0x3e40d38e830772 0xd4c39385470a66 0x1f9c7718b868773 0x257a1ecc1130a32)) (q (w 0x239230bc9431226 0x73c5a586290d1a 0x105421186170e1e 0xee43ca84a50a6a) (w 0x44c08283530a32 0xf245ee86110ba2 0x8f42cb854b07b2 0x17542eb81c10576))))) (q (q (q (q (w 0xa3c35741c1800a 0xf2c065873e8577 0xd462e873512ee 0x8f44bc85190a9a) (w 0x70646f81c1000a 0x1e7a11ec26b05f1 0x141dcca350736 0x142e888eb0382)) (q (w 0xf647ee897887b3 0x165e0e0851901ea 0x38fa308c6bb11c9 0x184449981a706b2) (w 0x184629988a9034e 0x10a425286031c85 0x17cc26384b11c16 0x25e47ec81050c22))) (q (q (w 0x20ec1ec8a7703f2 0x3ec07e8793105e 0x1c9c2a380f50a6a 0x1428c875105ae) (w 0x25446e85970382 0x256171888a800b 0x22fa0e0c77911e1 0x7020fcc8d901de)) (q (w 0x174447583d9800a 0x97406a838a8b2f 0x25d437481c7001a 0x80c5668d750606) (w 0x20a47b0832f03fa 0x1846171896f0e3e 0x53230bc0050ef2 0x237a35dc1a10b16)))) (q (q (q (w 0xf9c268473f8c2e 0xc1c56681fd065e 0xb8c30887190e16 0x142a3873f11be) (w 0x90c13889f289a3 0x230239fc71f065e 0x2d6450e88db01de 0x7343b787e7861e)) (q (w 0x23c438c870b15aa 0x134446f83f3000a 0x1447844d18b2e 0x201661a88a88b2f) (w 0x1d543858a5716b1 0x22e2406c3f30e32 0x165a445c8d301de 0x203646f84d1101a))) (q (q (w 0x185c4608a7b12c9 0x2d8419783e7143a 0xc1c0e68acd03fa 0x184438c870b15aa) (w 0x185e171830f000a 0x182438280d90019 0x27cc518832f040a 0x7343f389e316d6)) (q (w 0x1c643858ad51546 0xb8c6e6861711e2 0x203446f83f3000a 0xecc47144d189a2) (w 0x185e171870b060e 0xeec119877d0129 0x201456a870b0e32 0x1744478861711d6))))))))) (q (q (q (q (q (q (q (q (w 0x2a8c7d98b58812b 0x1c2c52b823385c6 0x1d5404a88f10e32 0xeee1368c0c812b) (w 0x25446f4617851e 0x28640fe80a2812b 0x7e45b98b3901de 0x25bc308893911b2)) (q (w 0x24ea051c2e3061e 0x7e60b183b30f5e 0x2dac0778a191161 0x243a308c93b1196) (w 0x7340fc86111c1e 0x1c2c56a83071546 0x237c17180a30e32 0x25600284d1012a))) (q (q (w 0x3b12051c6cd0c9d 0x92a0fcc6910572 0xcec48c44d19dde 0x25600280950692) (w 0x1932308c5d112f1 0x134243477d8d6e 0x2b9466885fa8f5f 0x2b0a3f3c10f0322)) (q (w 0x12cc241480d8326 0x25455d8cb09227 0x1a446f449198c16 0x239418888ea943b) (w 0x246648c83d91463 0x246472e876f1291 0x20473449198b2e 0xc2456682e7143a)))) (q (q (q (w 0x189250ec70b0606 0x352c5a5838d19de 0x1c2c493868b039e 0x2a9e3b7896894af) (w 0x1de45188a1d039e 0x24642cb809514ae 0x9ec3bd83bc943b 0x2d2c184862505ca)) (q (w 0x73c345870b1a96 0x2a9a52bc9271463 0x250c3bc895f0622 0x27143124a319462) (w 0x28745188a56938b 0x246604a85971232 0x3b6250ecacd0605 0x129c6bd4a318f16))) (q (q (w 0x92c025847314af 0x2b340e682b9197a 0x2a9e0468e710612 0x26c4561c6f70611) (w 0x180c4774b5f8e16 0x17f424e84150c36 0x3ae22fec7150b1a 0x186c301896114c2)) (q (w 0x17f436a849d082a 0x17f638a858d0a32 0x235449a8ca512d1 0x54420887130bfa) (w 0x11cc02580490496 0x73465e844514ae 0x218c5538b5f0366 0x163437986f70e2a))))) (q (q (q (q (w 0x246434a89b1011a 0x165c38585470a66 0x1d74353864c8823 0x1a5657484a48bfb) (w 0x366236ac0371e11 0x1de42c848638e2a 0x324c3bd88b09233 0x25445785970ba2)) (q (w 0x26c61ec84111172 0x165c4d8876f1181 0x1dec48e44118822 0x271a4d8c9251c8a) (w 0x271e183830305ca 0x11940514a57959a 0x23aa051c207140a 0x2544d8810f0c22))) (q (q (w 0x2f0c20883d90b2e 0x17444bb40958b2e 0x25604a88de87b3 0x165a208c28b0eb9) (w 0x25646f809506aa 0x184634f842f0c4d 0x263427189c909a1 0x8146dc816d05d2)) (q (w 0x13462eb8c9282db 0x126424e84db08e5 0x2726353864e9363 0x1b52502c3c90a89) (w 0x15444bc831b099a 0x17d453b46d58a32 0x2bfc00645f59db2 0x2d7e1e18f14954f)))) (q (q (q (w 0x2a925b9c2930425 0x139424a4aa58896 0x2cc63458b30974f 0x30425dfc38d177d) (w 0x2f6e18d8bc5850e 0x2f960268445092d 0x92a5f5c7e31db1 0x222610288890922)) (q (w 0x2a625fcc4531ce9 0x11144e44bff83ea 0xba4535898c9393 0xf0c1794a6b9bb6) (w 0x30863be825c85e7 0x22a2619c0fb11b5 0x1de44754c3586be 0x33462c388e498cf))) (q (q (w 0x122a316c1b90c59 0xa8c1154ced89e6 0x35d601081749a27 0x32fa5a9c4f916a5) (w 0x1ad43274d7b9c66 0x366604181489b17 0x36d621a81d90c51 0x23726dbc0470ca1)) (q (w 0x193a6dcc8ed0cce 0x43c4704dc588ba 0x362e22e8d8a9b93 0x3ac2051c0a30019) (w 0x1ad46a34ddf8e46 0x37a627f84ac9a8f 0x1aa405c65d1015 0x60c469406b8326)))))) (q (q (q (q (q (w 0x382e0f189c89bd7 0x3492707ca6d04b9 0x13c42fc4d258cde 0x38c641e8f6c9c27) (w 0x542719c0550271 0x38fe5958e379432 0x14c2720c1b505f1 0x29cc1c580db0b62)) (q (w 0x16411440db85d2 0x29ce037800c8b63 0x2b2a13ec4c304f9 0xb8c5cf44c38ade) (w 0x2e7e3908c5e9597 0x3b72569c56d15a5 0xcec23b4c5f85c6 0x270e0b189c288ef))) (q (q (w 0x362a308c6850c21 0x19745334d8b8cf2 0xd3e1a78dfc94cf 0x36d26fec56d1e1d) (w 0x1c8c5364db58e1e 0x351e33c8d4694db 0x3b7a721c6611e05 0x1c845704e458e3e)) (q (w 0x2cd61a68b3495c3 0x246a247c711091d 0xcec414491b8dee 0x2b0e3738ac29053) (w 0x399a444c6811111 0xc42e4e6783e6 0x5b633d816c90bb 0x9a20fdc44d03f5)))) (q (q (q (w 0x196c736426986da 0x2de01780b69cd3 0x12b2695caff1a55 0x117c24b4e6d885e) (w 0x1c641a587309ce3 0x5b42718f629ceb 0x126a0b6ceb31bda 0x6444534e8380ee)) (q (w 0xf424b4e858316 0x2bee57d84969d0f 0x52a751c18b19fd 0x1af46794eb180f6) (w 0x5da679c6070ce2 0x19644824ecf8b5e 0x22f2482cc891206 0x12b2768c8ab0cc2))) (q (q (w 0x123425c4edd9a8e 0x29841568978891b 0xcc2156c5190ba2 0x2aba25cc6f30e02) (w 0x3b7e3038d2504ea 0x3b864b4865912d9 0x1d824dfc9bf12c1 0x1c0435383370782)) (q (w 0x111408286510c9e 0x17443918a610a9e 0x18c6318854c9dc7 0x4e42e78f671e11) (w 0x64472c810f15ca 0x3b9628c80e301e6 0x3b9425886591a29 0x1f9c09c85fb005e))))) (q (q (q (q (w 0x38c0c8810f15ca 0x146429a8019000a 0x22ec32c88bc8fcf 0x3c0632c88d49dcb) (w 0x3c0e33286591289 0x3c0c4a1865f12cd 0x37647778ec69e1f 0x115a763c25b0d6e)) (q (w 0x111464f4f119072 0x3c5616a8336993f 0x2912784c4cf1e11 0x972339c6070ce6) (w 0x1c8c71a4f1d852a 0x26345734e35840a 0x1d6c1e086a70c9e 0x174477186db07c6))) (q (q (w 0x1cec2d04ae78e46 0x376a771c5d50a3e 0x1a9c1e086550e02 0x154c4d783e3088a) (w 0x3c4a794c7230a9e 0x43c75086a71c32 0x3aaa70cc10f1eea 0x382c4d74ea18a42)) (q (w 0x3a82705ca871ba2 0x264c6e8854f079e 0x43c7054993821e 0x19f43674e0b8ba2) (w 0x3a8601b85528d9f 0x17f2797c1130636 0x17f637886f90e66 0x12b2378c2af0455)))) (q (q (q (w 0x133c64c4f51886e 0x2e662a989af1732 0x122a64cc7871f99 0x209c2154f5d826e) (w 0x3d9e25884869ec7 0xf8a719c10d1c65 0x2e644d7854f051e 0x6ec0da8e029733)) (q (w 0x374475089929c07 0xf144264993821e 0x380a1e2c4050802 0x28342564e0385ae) (w 0x8c00f80be9d43 0x147c2a74f6b8882 0x4027c7c5d51ef3 0x3c327cac7830f52))) (q (q (w 0x14842a74f0d8a42 0x29927cbcf951fe2 0x15327cec3cf03ca 0x8c4c74b2d965a) (w 0xf8c59687609f43 0x44e0898bfa965b 0x3cea5fdc35f10c5 0x1bdc68b4fa385ae)) (q (w 0xb5c72b4d178dea 0x3e9e72888ec9caf 0x153276fc66f1dbd 0x13e44a24fa98dbe) (w 0x13e44724fab9142 0x71c1824fad9126 0x9641f84faf869a 0x95c1b043f184ae))))))) (q (q (q (q (q (q (w 0x3ed61408c4086c3 0x19a40de84210c35 0x3efe28f89709f6f 0x3f060f6844b1495) (w 0x4e27e1c51712e1 0xf343f84fc5821e 0x3eb67d685f89f97 0x3f3646b81851179)) (q (w 0x230a7e7c2a50805 0x1943784fd18316 0x3a0e2c18e828de3 0x3f3a7e9c603109d) (w 0x6244474fcf8796 0x3c347ca488f914e 0x160c044849c9fb3 0x3f762c18d569fb7))) (q (q (w 0x391e2e88e470bf1 0xe761ce82ab0809 0xf8c15dc2bb0eb5 0xd477c43e38db6) (w 0x2bea3adc54d0a9e 0x239257dc4450a96 0x28640a74fdf8cd6 0x90612088de9fd3)) (q (w 0x33aa7c0c1111f01 0x39a45b888090516 0x120c00a842a99d7 0xf0c3f44feb8912) (w 0x1e1c29089169fdb 0x122400a80690f36 0x1a62258f850906 0x1e523cdc6f90ca9)))) (q (q (q (w 0x1f9248bc0f101c2 0x10c424b47e59072 0x19644764fef8d1a 0x3fd632f88e49fe7) (w 0x3fde49a86651259 0x3fe649b865f1259 0x25227fdc5270959 0x22ca7fec96d0cbe)) (q (w 0x6447ffc8bd0cbe 0x12e41178336a003 0x23ba117c7010de6 0x112c56444b99f82) (w 0x400e697882e9593 0x401624e803f0925 0x2d0a803c03d066d 0x17c5f64be997d2))) (q (q (w 0x402600c848697db 0x402e08684530aa5 0x1442739c5211ce5 0xc543214511834a) (w 0x1b64735500d9466 0x28cc3ac85529cd7 0x121a807c10f1e26 0x216c3c3841b00be)) (q (w 0x147c26985db1cf2 0x3e145728a330aa6 0x216e730844b021e 0x3c5a73cc3c91c31) (w 0x3c5e102833b0e46 0x2502808c0cb1f29 0x30fc15850139f82 0x19c0c88138987f))))) (q (q (q (q (w 0x62c0c98890a02b 0x1cf41e6875ea02f 0xadc5868242a033 0x67404b81cd143a) (w 0x392215bc353010e 0x277473a4b0d8246 0x31fa4eec7250af2 0x3cc41964e4999e2)) (q (w 0x4076041814ea037 0x341280fc6610c79 0x1ad45bd4d058a5a 0x4086376855a96f7) (w 0x88a661ccc30019 0x7947ac50238026 0x33a42648fa89eb3 0x40960c985f89f53))) (q (q (w 0x1ad42ab8aff08dd 0x2bfe32686510666 0x3840788f591809 0x7cc5b14c0585ae) (w 0x192c025820e96c7 0xb2424450278c9a 0x63444950298272 0xcda815c8e3031b)) (q (w 0x116c2ad502d8096 0x2a2c140822aa05f 0x2aba818c1bb00ce 0x40ba819c62504ee) (w 0x156a817c5e10ade 0x1b9c81050358dfe 0xe841d38c10a043 0x15842d585eaa06f)))) (q (q (q (w 0x27242a645ab8aba 0x4409c45eb999a 0x7d42298a4a9393 0xaac1cf84049497) (w 0x1fb281dc1912073 0x192a81ecd3b18b2 0x40fe38a86070ce2 0x2394820c0891125)) (q (w 0x12c727504382a6 0xe8c72050459bc2 0x3e5e7ec8f969c83 0x3f660ec8b4b1609) (w 0x4e4016802f0c81 0x1c446994c6398c6 0x314662884029a67 0x4e416e802d1531))) (q (q (w 0x314418c831d1392 0x1c0c2ad402d97be 0x1449850478dee 0x412e1c68306a093) (w 0x279a826c6710c51 0xe6c17c41dd83ba 0x3a461a68e9093cf 0x330a827c06111fd)) (q (w 0x1c846cd85771ada 0x31f422a4cc388c2 0x20cc0cc87e898fb 0x88a0ccc455175e) (w 0x41460db880b04ca 0x21f418d82dd0fd1 0x140cc86b10c1e 0x17664d185d88333)))))) (q (q (q (q (q (w 0x48c5698d0d0ac1 0x268e2b685250e4a 0xb5c07480fd1771 0x3436266899c9773) (w 0x11c27c6c0e91f19 0x336c31e505389b6 0x16fc29e463d8c7e 0x415634b8a9099b7)) (q (w 0x1e42699c5bf1a65 0x340282bc0e301e6 0x20d431e4d018ad6 0x416e33e8cbea0b3) (w 0x416a737c2e31cdd 0x15fc66d505b8e2a 0x150e388854299b7 0x35a282ec5e11ad1))) (q (q (w 0x1b6c2a8505f8bbe 0x346e3888d1aa0c3 0x1e1a422c11f1089 0x3e1c669506381c2) (w 0x282c79d4cd38c06 0x2c460c98b10a0cb 0x2fae42e8beb1e19 0x1b3a4d3c9a70a69)) (q (w 0x119c5bd46cf8e2a 0x41a6012853ca0cf 0x2f2835c4311aa1 0x2a0226fc0c709be) (w 0x41ac6ab506d8d06 0x41be63f849ca0d7 0x3402838c5cf0aa5 0x29d47d94d018a4a)))) (q (q (q (w 0x2d465a8896c94eb 0x15842d184e11ea1 0x41ce39085251996 0x17ca83ac0671829) (w 0xcc09c45dd8bba 0x19c814507780ae 0x36de6db8cbea0f3 0x2ace39084671565)) (q (w 0x41ee13682650809 0x220a57ac05715e9 0x3540ba507d8c0e 0x42062d48160a0ff) (w 0x3d627bfcf7f0bed 0x38407890838726 0xb5c18d8a591c82 0x421e16b89e6a10b))) (q (q (w 0x1fdc08689bd0561 0xa0c3f887e90f22 0x3cb2844c4050802 0x132427d4f2d8cd6) (w 0x17fa845c5fb0bee 0xdfc0be508d8af6 0x2f6c18c417782ee 0x2f6e258842a86ff)) (q (w 0x4132847c5df1b61 0x2c5a826c7070c0e 0xb3c1224b178af2 0x11847295091869a) (w 0x424e2dd853e9ca7 0x1a246ab86ff0c51 0x423284ac5810862 0x1c446c3508d8b7e))))) (q (q (q (q (w 0x3ae41df903ea12f 0x7c58043bf8c0e 0x336c68881530a7e 0x17ea75cc1a10b7e) (w 0x4742b050998126 0x129c25585c68ac3 0x359e21b8d66a137 0xbba84ec4e505dd)) (q (w 0x14060418501174e 0x34da5d3c57917f5 0xb747ac4bfb88da 0xf341e78c0c9a6f) (w 0x348c3758730a13f 0x16cc3a350a18e2a 0x17ca2d9c3870e0a 0xbb406e50a389e2))) (q (q (w 0x41cc06b870481bb 0x149429f85410b4e 0x35e30387210e1a 0x3932833c72120cd) (w 0x2406b50738d3e 0x33c46cb847081af 0x17c02b878aa14b 0x42a63868440a14f)) (q (w 0x42ae292856d0ab5 0x42b66f0904508dd 0x1b8c28e8f590635 0x427e1e4909ea15f) (w 0x1c5c2b585250ab5 0x42ce3508e4ca163 0x42d629e90a90a7d 0x296a672c60f19c9)))) (q (q (q (w 0xff285bc5350032 0x31ec24c50b99322 0x36f62538dbca177 0x14d285ec0170389) (w 0x19bc83350bf882e 0xaee15d875ea0cf 0x1162860c1910809 0x430e241848b005e)) (q (w 0x43162e984ef0be5 0xdb43a586171999 0x185e39a8977146a 0x33fa6a7c46d1a9d) (w 0x4941994cff8322 0x3fba863c72505d6 0x31a864c07908be 0x157a865c1a905a6))) (q (q (w 0x16f425650cd8e42 0x43460c28616a19f 0x4342869cf870eb9 0xf42868c5f70322) (w 0xa3c7f0899d073e 0x208439a875f199a 0x98c20150d5907a 0x43665eb85f6a1af)) (q (w 0x263a86dc3ad0825 0x98c01650dd8012 0x6960d285fe805b 0x40f24e9c9d31c89) (w 0x438666990df8f16 0x42ea831c0f120c5 0x42ee2bb8d9b08c2 0x3c727d4c4c71f51)))))))) (q (q (q (q (q (q (q (w 0x2b5278ec37d04e2 0x3b446850e3839a 0x136c51650e5916e 0xae46508ec7094e) (w 0x231c691870115be 0x1c541aa86cf0d22 0x5600a84268d9f 0x109e23784e10c39)) (q (w 0x187639184651f61 0x291a513c52f144d 0x28b6256825d0a5e 0xb8c18383230f2d) (w 0x2c8415083368647 0x11ba523c7230412 0x138c5bcc4ad16f2 0x2c38786071106))) (q (q (w 0xc1a763c52f0a5a 0xc86171837d0642 0x189425f8edd087d 0x36c5b283010c52) (w 0x2438786070e46 0x36429685290df6 0x3b1c32640d98a5e 0x181c39180d90642)) (q (w 0x4945bc40d98e1e 0x220c326833709c6 0x1c141c287450016 0x1c8c30382e301b2) (w 0xe1c1c083230e1e 0x181c39180d90e0a 0x97206cc70f05c6 0x1c3c30382091a42)))) (q (q (q (w 0x9ec18540db81b2 0x9ee38781d50c4a 0x1c8c06c80db1842 0x2da206cc2e30c0e) (w 0x12ac185825d0a62 0x36d4312846f0d42 0x34387800703b2 0x19343258b21041a)) (q (w 0x36417186070e46 0xb8c303827a81b7 0x10fc362862284f7 0xe1438285310952) (w 0x8344418049066e 0xb8c30387230c3a 0x3406d80d90e1e 0xc8613d825d01b2))) (q (q (w 0x181c19081d91b7d 0x11ba190c0db0e1e 0x220c024800d1b6a 0xc8410486c1148e) (w 0x36c06c82e30c0e 0xc863878d2081b7 0x149c7a88a810959 0x12419b83850e0a)) (q (w 0x1c3c171864908de 0x181c536832104ba 0xc8e35a872301b6 0x321bec1d90019) (w 0x836106837d160a 0x181c06c83230ca2 0x1932191c72301b6 0x36c06c8607041a))))) (q (q (q (q (w 0x36d400640db8e46 0x181c06d83230c3a 0x19ac24340db81b2 0x11b47d8420d80ce) (w 0x10ec62d43238e46 0xdf43144381801a 0x9ec12e8aab0702 0x1c8c328864b0412)) (q (w 0xc8c06c870f05c6 0x383a1bec60701b6 0x18a421d84ad1556 0x1c8c13d800d03b2) (w 0xc8c06c870f05c6 0x36c1be84670c0e 0x76421d862a81b3 0x19bc06c40db8e1e))) (q (q (w 0x243c0ea8be681b3 0x2d5213dc70f147a 0x29bc5ac437d824e 0x302a1c0c2e31546) (w 0x3d44311438590f2 0x149c2a0443b8e1a 0x14be28d8852897f 0x4072298c2e913dd)) (q (w 0x10c4859461d8b06 0xa0c3d0462b8e1a 0x316420284010ea6 0xdb41dd46c19a76) (w 0x115c3f284b68777 0x3ac719878a8f43 0x2234193864c8fcb 0x181c0e78ac31a96)))) (q (q (q (w 0xefa193c67b06a6 0x1c3469e43bf8ce2 0x220e69988de90a7 0xc6a446c06111b9) (w 0x1db225bc319096e 0x291e39986d91ac6 0x2a0676d8bf7156d 0x1e44548841b1225)) (q (w 0x106e3558b1b0fe2 0xe7c1ff82650e99 0xb7477e8eba84cb 0x2fa42ea841b0a92) (w 0x3e14225897717ba 0x25c428f841a8a93 0x15241e687591e1a 0x388a20dc44b1f0a))) (q (q (w 0x33322a4ca910966 0x2ade4bb8913851e 0xc72590c3c91f35 0x1c5c58b4b55821e) (w 0xefe31783be962f 0x260a5acc71113ad 0xec47d749838e22 0x277609189dc96d3)) (q (w 0x417a5bcc66f16f5 0x1c1c8364b7b8a56 0x1586296856097cf 0x4252610c56f1ca5) (w 0x15fc4fe4d218e12 0x9ee1ef827a93fb 0x2b22550c6651541 0xdc3d04ac98cc6)))))) (q (q (q (q (q (w 0x34ce32e90508f43 0x41c2203c343080d 0x198c83a4d3d888e 0x269e20e89a69a97) (w 0x2bfa628c3c718a1 0x19646314aff8e46 0x2fc14b80aa98c7 0x3fcc47740ab818e)) (q (w 0x28f44e68e24817f 0xa5e1028f1707b6 0xf6e48f865f1251 0x2c3c1bb86971b4d) (w 0x5da6b1c39b082a 0x8dc84841779302 0x181c19081cf1bae 0x41478a86e4846f))) (q (q (w 0x1cd45bf8ddd0782 0x3dbc7f149818a32 0x175c74f87351302 0x39324c0c5190a9a) (w 0x10bc8394da78d2e 0x32ec66f8bd89c1f 0x409a66fc4a11f8e 0x388e36b864d0526)) (q (w 0x23ca6e3c2eb1b8d 0x3ee485b4e258ee6 0x19844774e539ede 0x3332763c8dd1d3f) (w 0x184c5ec46318c62 0x1465d8cdf1db7 0x42dc6678a909dbb 0x3b747dc87351ede)))) (q (q (q (w 0x333e23a80050a32 0x1be454182930c99 0x333c7124efd8e36 0x13ae28184ea999f) (w 0x3c56466865f11ad 0x1b927c2c1571dc5 0x73c4e24f9b9fc6 0x2716303870f0c6e)) (q (w 0x3ee42ea8df30949 0x195c28c85eb1ede 0x81c01486dd000a 0xd1c07a88c09f5f) (w 0x5b62a3892b02da 0x1c8c22286a71301 0x182c3178ded1d66 0x37b62ea883c9303))) (q (q (w 0x1b9442a8ecd0bd6 0x260448f87351ede 0x195c28c816d1f5e 0x81c305862f000a) (w 0x17ac7dc8dec82db 0x1cd47b786e510aa 0x18bc00286570a32 0x5b416b82070c16)) (q (w 0x1dcc4798ccf0ee6 0x195c29989c511be 0x5b60038ccf000a 0x23746678fdf0009) (w 0x364486416d82da 0x36447a45eb923e 0x17ae2f5866b11ee 0x21564438be10575))))) (q (q (q (q (w 0x333c002816d1745 0x23d65d1800482db 0x37e434e48f7999e 0x1cd46f988791522) (w 0x151c71a88e0921b 0x5b466780050cae 0x19ac46e88f70c0e 0x239428c80af000a)) (q (w 0x1dfc49640af999e 0x3ee47b786949303 0x14644a48cdf0e6a 0x2bc47b860b0ee6) (w 0x2ba442a4be1999e 0x3dbc28c8fb90c5e 0x14d266fc0af0e6a 0x38d44958ae508f2))) (q (q (w 0x2f843358cdf120e 0x1432b85190a8e 0x181c0b68773199e 0x1b1c126490791ee) (w 0x27141938625003e 0x181c3878637039e 0x18de48688de864f 0x1b1e39a8f6f06a6)) (q (w 0x14cc36383270c6d 0x3dbc002860b0cae 0x3c4e246c78e6a 0x290c5ee88ad0f2a) (w 0x1b1c45883c910aa 0x18bc00286570a66 0x1cd47b785191f72 0x1b1e002866b11ba)))) (q (q (q (w 0x22bc48489eb064d 0x1b1c48685eb1c6a 0x182c32b85330a8e 0x3dbc002866b0c0e) (w 0x8dc31b43278e6a 0x1cd47b7860b0cae 0x2bc4838005064e 0x3894667816d11ee)) (q (w 0x2394002866b11ba 0x3f5442a40af999e 0x197c05788ee82db 0x2be66788e5000a) (w 0xe8c11c826b14b1 0x419c2618e6c846f 0x95c5ad43279842 0x12948538bd48987))) (q (q (w 0x2ba22f5c5d317ae 0xcba31bcbd500ae 0x24c2363c339147a 0x215649c892f015e) (w 0x298a456cc550445 0x25dc66685f31636 0xdbc1b6831891ef 0x2554809896086df)) (q (w 0x10f4680904d1a42 0x11ac5bc490783b2 0x1c543038be7095a 0x73c2468e229213) (w 0x181c390864b03b2 0x1c3c3378e4d1a4a 0x1b5631986d4891b 0xafa486c35510c5))))))) (q (q (q (w 0x133473b42bf8a2a 0x27160b48a348a2b 0x132e26584c91999 0x1c04174881704b9) (w 0x1ae0c8806a902f 0x27ae143828f0c85 0x298e2448bdb090d 0x42b25adc6691de5)) (q (w 0x20c0a54bdb99e6 0x19840f6898897c3 0x375c4e6824497cf 0x26ba1a6c34d039e) (w 0x222457f49cd8c76 0x42fc5f54889840a 0x2f746ee86330f42 0x1428c81111cfa))) (q (q (w 0x1e865278d188c67 0xe2638a867d0711 0xa7614e8e870421 0x2c9a57fc67908e5) (w 0x3c7a5f5cb7d0e06 0x16dc6a14c2188c2 0x31fc24a4c558a4e 0x2df400e8e1e999f)) (q (w 0x1bb470f4cdf8e22 0x4842bb8db299e7 0x285e1718a169a03 0x2dfc1c88c9d1501) (w 0x28e413183c90e6a 0x540c19119fe 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66527433515093),(10,11953868503918762827785),(22,160950945708053964401347338262),(24,906210194384796718875747663942),(33,13825794191),(34,1035941177416278159),(46,3837377657284981891077),(48,8412530502476195242009),(52,2109625640724954896890133483814928),(53,653661659850430338636724617220),(63,65289853509024612403519621),(73,5704917069),(74,761165517469425716),(80,102266461061265),(81,70126220838735237459624068),(83,4021840617514677665836),(85,62871743399174749788635270),(87,123703179010133),(91,3689691127350883926025),(92,722988418703555085364703068164),(93,140203168415808),(95,126459139006569),(104,1270064574820999191),(107,69823915677937673894011027),(108,127008962437301),(109,8707894651364148945029),(110,945858736420995219),(137,391843407506776071),(138,3837314620635906121735),(149,963855542610223238),(154,4021840617514677665853),(179,1026904284635766837),(182,15053115177380602298444),(187,544753163966543808248602140816),(189,990895282450432028),(198,79169199546393),(203,106115288473652),(204,6328060360181115262208229231664379880652867770237225066086404),(209,106113677893648),(210,68010268698602297355378833),(211,88520954478620),(224,1843320),(235,8707908163811694452869),(238,5050929131863824086133699901571169),(251,1837528578062385196),(252,9187307307257403064453),(253,222855504012178968679329153063),(262,4464440867097980248089),(270,8117490733720645378193),(278,8707894634869595381927),(279,8375677594009993519254),(281,76775866442592694123798678),(282,833265998501306502),(283,69822679785517),(284,8523710524),(286,490925348289396781),(288,8265100717856723771444),(298,220455974060076),(306,67074571878445),(308,2555742085427971398002517810921476),(316,1071984268623061157),(317,1031430430359216309),(318,130302598054029),(324,30239925592079),(331,70126220802706441380470953),(334,4848070368971887026478075889385639),(342,4685909891720541552693),(347,6678482549341814923397),(349,13503588686185123004494),(350,12953534641),(351,8301823051074750234764),(356,9076798001593969074199),(368,2089024),(375,7674552683927042113669),(377,1819489987813892140),(381,5152252032179510946872818614321299),(383,47833453846550),(385,103366442524836),(390,828761848849604741),(392,4685909891720541708343),(400,1044961022799421613),(401,8560329705974398378119),(402,1032256),(403,1040457423105220809),(406,855785096552431766),(410,9076653869361651949718),(418,828750302635163671),(422,8560320680630919962790),(423,7859218305040390627481),(429,1121523315103957145),(430,105565801316508),(432,105565935550637),(439,33539064520726),(440,4021840617514879008812),(442,884787),(443,4026966052),(444,55617340012335922936791142),(446,8523364137141049639047),(447,38083524775852071021019158),(448,74357940782199960312914070),(450,1837528578062327852),(451,9076897086833086128283),(452,9187577554023518503065),(462,292758717542432797),(470,106115557081245),(474,3219781),(476,15100534837),(477,32945590051500394952376348),(479,1121527164602982526),(482,14905541204448148529184),(489,490947889351589941),(491,106115690905654),(492,69825498636350),(493,8486403093895547002934),(494,140200686117036),(497,13503588675189469765710),(501,139650863194294),(503,1035950524204638342),(504,139650796011693),(510,572024230267854903),(515,65289115526652428863848584),(516,85771571437601),(517,77077544414117043620905126),(520,572024227046481959),(525,314470321507367581710836752428),(530,237713202851774116047855476780),(531,631424986976031819071848169606),(541,71335183677961896652873934),(571,1040432131384615062),(582,589330793846625478553500041397),(583,8117526774615044055221),(594,224306412503116),(603,88859811125191751070040070),(604,8485894127209840713753),(607,1098998720098902212),(609,105565801275548),(613,8523489359),(616,572004986733994039),(618,12080840789),(619,38387453479846891496267846),(620,1121522215726686392),(623,7637744768020833730696),(629,8781663611061588770958),(638,869298094323564697),(640,534852666298923245296348700805),(648,68010268698602296885616785),(650,8523472967),(657,14757823148216879308818),(663,51683154108442),(664,860288146155643045),(670,120960776315076),(673,990909030104334517),(674,34088551882774),(676,572014332448677958),(682,1548415),(686,999917878962077846),(688,9076770979995400216723),(689,1013428127551529110),(713,88520953921552),(715,136346421878869),(718,35738289135648),(719,125352446599209),(725,628947897159993720095716720790),(728,3837251556495415623687),(729,76775866442615785679896731),(732,123709890871453),(736,8523210791),(748,3542202753600629358668),(750,105785658232685275244003406),(756,1008928926910300366),(757,172879561212337398790811218663500194979858),(762,8032641370782863016205591272554502),(766,9261310487120478986302),(770,123158255353952),(775,468430992672219143),(776,125907840344228),(779,572008834017951772),(782,7859218300090709098629),(784,2080828),(787,1062977070777794724),(789,1040457422299799725),(790,314454301432251563378183651334),(792,4685945929314257789010),(793,299610809168303998961507958803),(795,15089819498398605377561),(798,807170154911494033511581073480),(802,1098997070764351684),(803,17046183989),(807,1071984270166769830),(809,495452590638030889),(825,1040457422299799716),(839,9187586568370605596856),(842,3320796782122099744774),(854,544749234625593171526932496541),(861,9187491959789122166934),(864,3320778767722852352032),(867,74356059173770395689255078),(871,41377049154288390422383836565551161441),(873,8596975459853730431112),(874,142933051185431416751246910027424254279684),(888,3837251565841264443409),(916,1026930671908069381),(917,8187912261),(927,5172482445883365844188034225176712),(932,1022374296796299300),(936,391858251249393671),(939,8449478080004806123673),(941,252568181091784311385539313736),(945,3837314625581896466439),(952,62870636653085369849487502),(958,9076843046387410395302),(961,213856219611140),(962,14351814601070975533060),(963,216055242866692),(964,454899300049502253),(965,218254266122244),(966,9187541525778134745284),(967,213858904293420),(968,222652312633348),(969,1842020082055045173),(970,224851335888900),(971,945855437886111891),(973,9261373541367915528358),(974,3252489),(975,1843264),(976,4949472508633242283299669640675479),(977,98967322140813),(978,73752740119740881854677148),(979,53331683188761),(981,3099287206958198734852),(982,3252501),(983,617050328453922884),(984,3318037),(985,3350805),(986,1581182),(988,3252503),(989,4058752127206894788649),(990,55617081744409742328144007),(991,3350807),(994,3318043),(995,3350811),(1000,3318049),(1002,3219749),(1003,3252517),(1004,67623992074276),(1006,3350821),(1007,106113342095388),(1009,3252519),(1010,119989097514885949906165778),(1011,36573585103552733375815705),(1012,216057927548972),(1013,14646976032994075500562),(1014,217707194990636),(1015,680100174420918345),(1016,222105241501740),(1017,224854020571180),(1020,1480737233094692327419541605974025),(1021,3285297),(1023,468429892288651341),(1024,7248289851),(1025,9408947490108965724326),(1026,10470228053),(1027,213861052039244),(1028,216060075294796),(1029,486445391383175204),(1030,53331213426705),(1031,9408870925062982385760),(1033,2662693),(1034,7121294493398921978023),(1035,9003042532902256885929),(1036,3187007),(1041,3350847),(1042,53331481591825),(1044,9408699765738161119389),(1045,3252549),(1046,3318085),(1048,125907236135081),(1050,3252551),(1051,3285319),(1052,3318087),(1054,222657145061452),(1055,14647120165776485146642),(1056,217709342736460),(1057,218259904036963),(1058,9408663735840825090183),(1059,216060880781411),(1060,69823350923296),(1061,2028401911310838193864330094723078),(1062,1819489987478298665),(1063,3837386691975785865248),(1064,3318097),(1065,75566940564456010818404530),(1066,9150598488138068787264),(1067,571992890025566240),(1068,3187055),(1069,311992325771687482215172071449),(1070,10847144930335655264275),(1071,106115288604724),(1072,3318111),(1073,9187577554024525136041),(1075,3285359),(1076,8449581680389629706300),(1077,3837377668281373466665),(1078,959377234770149510),(1079,1026930674324283433),(1085,8449581680390435315848),(1088,1031448024021803144),(1089,1013428127953821748),(1092,4706091024657652907960252706980009),(1093,1008892088639291477),(1094,8412530541509596594201),(1095,5756068777312087449624),(1103,7231862353554427674757),(1110,31434100677034289236590628),(1123,1121523864994226360),(1146,1026930674324136021),(1147,38386973864502624046759980),(1149,1035937876733272169),(1154,1035953269896061033),(1155,41376866595266262354723307043678396441),(1156,9187519006129992007815),(1157,135802304004277),(1158,9187577554024525111465),(1159,106115557138606),(1160,73751559406505380170580124),(1161,69825297113135),(1162,73751411801025942693945478),(1163,224853684854790),(1164,9187455947488468992152),(1165,9408839381174900383916),(1208,463922444504809545),(1209,463924093772251215),(1210,846777897163497605),(1211,8523595838),(1212,51682885672982),(1213,779213455983091866),(1214,7248453700),(1215,110511187443849),(1216,123708480487488),(1217,7859182273494592667801),(1218,1819489987679658030),(1219,9408879927867479834831),(1220,3837386676579804168214),(1221,463922444504735766),(1222,1071984270166614182),(1223,8117549265122436989068),(1224,67624126308374),(1225,314467601055266492132563820548),(1226,9408839395470833500310),(1227,12885942325),(1228,9002857884217955917961),(1229,9002984002601856082053),(1230,3320765255823988736044),(1231,495453140528439366),(1232,977347095474798616),(1233,69521167687169556727668870),(1234,106113677860960),(1235,468429892288585764),(1236,8006751703236677795904),(1237,833201119059836952),(1238,8523368657784919367830),(1239,572017632124526614),(1240,574473699433001609407595872390),(1241,833265441161150488),(1242,756690503667785768),(1243,6778486829),(1244,119307280056392),(1245,990910679573217461),(1246,144128933447737351),(1247,8486529217774857560160),(1248,106113677860892),(1249,88521223381056),(1250,8523096093),(1251,9002857885867424727209),(1252,17593863946245),(1253,3172948079714691497988),(1254,38387195225429858958237718),(1255,106115288473640),(1256,990910679573176521),(1257,9408965499556988379308),(1258,7932928714643804070023),(1259,1098981675520925843),(1260,968384434159108228),(1261,14315123785353289572356),(1262,9187523502031695700121),(1263,990910129817165977),(1264,9408695262688423854230),(1265,9408969986663807099036),(1266,7896039713597162946600),(1267,35737685082148),(1268,121510330744989),(1269,468430990793498671),(1270,75264155684704446714396840),(1271,105015844151461),(1272,972894631259349149),(1273,140200551833772),(1274,1013398437112578076),(1275,8560158546095726952584),(1276,725165861937872960),(1277,1031427681043259561),(1278,8301994186211859808392),(1279,69825498669118),(1280,950360688727212182),(1281,970576426671532297112518983686),(1282,571992890495377430),(1283,1144045712428294318),(1284,9002993011450579665102),(1285,491571),(1286,9224371956933029240979),(1287,8560158544446727987336),(1288,118207768879236),(1289,7969862735736215904392),(1290,84122774044758),(1291,7932928714644005372054),(1292,100615582834820),(1293,7416460413525734768776),(1294,828761848916770973),(1295,139654822863034),(1296,8187715613),(1297,9002984002601856123037),(1298,328785314934104086),(1299,74357940935342691024519315),(1300,8043753310768690962589),(1301,7674624745369370738828),(1302,4990076945549391975482283491950739),(1303,7969898751338826875025),(1304,29319956398883712532529156),(1305,4058752127208035762198),(1306,1040444),(1307,1121523316177813670),(1308,571992890495336480),(1309,571992890495352870),(1310,106115691372716),(1311,7121289990348647751840),(1312,4095636601008770613294),(1313,8523358261),(1314,8560320698775009566884),(1315,631423777164660360175984369734),(1316,8560262144832491298952),(1317,463918594066161671),(1318,1031445275444158597),(1319,117657945956485),(1320,8523220020303169265814),(1321,3837377660034230853670),(1322,4095636594410358423596),(1323,9002839869819178000541),(1324,32989040255012),(1325,30226466255621554296102916),(1326,57181383041069),(1327,1121513417486016676),(1328,572010484829143110),(1329,802216581217963555740656402436),(1330,34088551882790),(1331,463926291520200745),(1332,1031425481885687955),(1333,631419546256333135841051639974),(1334,1044962122311065775),(1335,9408668240540568223894),(1336,75264635106360935441735704),(1337,689131017068421252),(1338,74356059178275094559817878),(1339,51682885673030),(1340,571992890495377446),(1341,53332622712857),(1342,16712114228),(1343,8412616123095850721344),(1344,4685932415214894374937),(1345,140204578291884),(1346,35737685065760),(1347,4685909891719534927897),(1348,83015275585544),(1349,3726571094801937383432),(1350,55531042127945),(1351,14026547232),(1352,1040492),(1353,1941626),(1354,9003056068993060470906),(1355,8187813941),(1356,2140029502323630850052),(1357,67076987822125),(1358,9003056068993060470869),(1359,136901614297140),(1360,4464566976134219612168),(1361,1098979476296319149),(1362,4685936918815998386249),(1363,74356280539203979342659716),(1364,9003056068993060733050),(1365,74357940935341591244529842),(1366,3837251556495415623705),(1367,604186074354943536044875022504),(1368,1581152),(1369,8523409190731657134287),(1370,7342259045035504115737),(1371,8523595823),(1372,4949479939901214698630587385962646),(1373,8412616117598292582454),(1374,2039872),(1375,2056300),(1376,10201243701),(1377,135802035544228),(1378,4058752127206357917734),(1379,57181383303245),(1380,3800421132488487018521),(1381,959367338091946117),(1382,103915996954781),(1383,9187586561773334241433),(1384,27203967239142594794635270),(1385,999917329071923353),(1386,136901480063140),(1387,679996),(1388,5704810556),(1389,864776896871931929),(1390,69825297104947),(1391,7859141737249454276765),(1392,70126220933327874010955926),(1393,53332622417945),(1394,391858252256043033),(1395,70126220757660545743331415),(1396,224855832338438),(1397,9224227824150620070042),(1398,972895730301067411),(1399,391859901523484697),(1400,3726571094801937383449),(1401,14966071328),(1402,328793011515498503),(1403,38387896237737305700835372),(1404,30240126844950),(1405,4706034071859284243751928628248601),(1406,968374535333134468),(1407,8597146621932096512134),(1408,117112149426308),(1409,75566940623001156706558099),(1410,8560320698775009263749),(1411,69825498636320),(1412,8523260544995784310824),(1413,4649007398023202455628),(1414,8523364151435908800665),(1415,7248289845),(1416,436884902009708561),(1417,864776894657568821),(1418,67626274054214),(1419,1121523864993964185),(1420,9187586561773535436852),(1421,38387490413869084560539692),(1422,3837386689776091471910),(1423,8560302678878136598664),(1424,571992890495336477),(1425,9187577554024458166456),(1426,7969822193993922060423),(1427,604180027954741832651149353093),(1428,4990042272347147856988088550359193),(1429,7969898764533436194949),(1430,609136323133165828765366542398),(1431,12818833502),(1432,9187586560124268249257),(1433,8523251547150365376687),(1434,8449514115399096279176),(1435,896273507364388902),(1436,9408708773487305965734),(1437,9076811516241478590614),(1438,846777897163235461),(1439,1035937873579024425),(1440,68010010282024888819695752),(1441,463918595878494230),(1442,9076843046387410083975),(1443,1022420481855627428),(1444,9408947490108965699750),(1445,124806919266468),(1446,968391031027835033),(1447,1040455773166575782),(1448,76775239122697494245392486),(1449,3837359656632179826705),(1450,391847256132993049),(1451,4058752127208035786790),(1452,959370087072440467),(1453,3726571094802407170056),(1454,1031425481885761669),(1455,27203708975713965157310508),(1456,9076626847213997645974),(1457,4058752127208975163439),(1458,8523251547150365401238),(1459,117659959222405),(1460,9002880402216092803241),(1461,9408668240540769550486),(1462,8117414159882596360325),(1463,544992186539229222),(1464,463926292795432998),(1465,1035927981732978822),(1466,65289853477490068022427795),(1467,609136019573626447386241253544),(1468,1108012517295775942),(1469,9076811514592278274183),(1470,9002984002601855557765),(1471,8523726910),(1472,819740898450972726),(1473,1035913683047817277),(1474,900805692213436477),(1475,3209981195394148917252),(1476,125355601207437),(1477,7969862734086948462728),(1478,972894631594852533),(1479,292763116058705949),(1480,8302007721203017785480),(1481,32946549349750620708782124),(1482,2109620692289712716710386317246500),(1483,14647106647829904506884),(1484,38387158331941711673212932),(1485,9371972920119111884869),(1486,824242854582960260),(1487,1071983720276877513),(1488,9371972920119112179817),(1489,125357748330601),(1490,8412616117600708796470),(1491,9187577554024457904281),(1492,7047444454062500708488),(1493,564567155771016743521914978461),(1494,59380608049188),(1495,3136320334185749331972),(1496,56826302738915410263580740),(1497,9076766473646993752159),(1498,31131979875570177766735876),(1499,4648863265240792809516),(1500,25995041347460474903658502),(1501,9408879931166014644374),(1502,1787959290313760772),(1503,7121271971551084273725),(1504,8412688192242479177875),(1505,2039934),(1506,4648867771589668995111),(1507,8188108877),(1508,8191327264457543311495),(1509,3173083187703512612868),(1510,9408947493957323702462),(1511,9076798001594171441302),(1512,314465183056012789434441646124),(1513,279253416822448153),(1514,15089819488501457166344),(1515,1783495277937418316),(1516,6107603012),(1517,9408961000908049268936),(1518,47832917008403),(1519,34088551653395),(1520,7969898751338826875013),(1521,69825498669088),(1522,8560226109437797523465),(1523,4464575975085928947734),(1524,3800421132488084480022),(1525,4949442797770067979259518156611717),(1526,3837377671030823395333),(1527,1026918033095172228),(1528,1098984424568447157),(1529,3837386691973973729321),(1530,9408812373322977894601),(1531,69822679752751),(1532,31133160660864922755940356),(1533,8523368657785120546951),(1534,468430992873914404),(1535,255033179546521786635035754500),(1536,959372835784401053),(1537,9076667383459068944534),(1538,119988027666791615414214681),(1539,401453),(1540,968374535333232772),(1541,1639370194458026028),(1542,19345063877848428137775132),(1543,4648867771589467684908),(1544,4648867771589669011500),(1545,125357748953229),(1546,3837386668332527419400),(1547,463926292258414633),(1548,105007051849766),(1549,491579),(1550,483357),(1551,247606143699950350403966746630),(1552,70126220901798828529885329),(1553,9408965508355497582782),(1554,7969952822025367494789),(1555,118209782145156),(1556,69827176046639),(1557,14160666692),(1558,9408663735841026416790),(1559,3542180230654153293840),(1560,614092011044941609281114112152),(1561,1144000075715485749),(1562,136901614182424),(1563,3320778767723590647824),(1564,279253416017141785),(1565,55531444805705),(1566,743151115872550920),(1567,2140043014223769698320),(1568,2361444477154332344336),(1569,314456114820962973672685223952),(1570,1040453574143418569),(1571,981902929958609095),(1572,9076798001594171465878),(1573,3837386676580274069545),(1574,4990022472863264961743147158880390),(1575,999917878961037335),(1576,292764215503224854),(1577,486445941273698372),(1578,1013430326977274009),(1579,57181383336013),(1580,532539),(1581,131407143452876),(1582,69825297129531),(1583,1031424932129742981),(1584,1148544913740849353),(1585,36573806527539157284364295),(1586,1098999269787607236),(1587,2039904),(1588,103908211408928),(1589,14610114074992051601452),(1590,3837283095438648746009),(1591,572024229395554336),(1592,247720521641435143),(1593,10219933115482406223945),(1594,70126220906306276918108296),(1595,3837359659931050491912),(1596,3099287206958534279172),(1597,108312969494662),(1598,212949263467218826628199448582),(1599,14631444681),(1600,73752887684684622807498884),(1601,57177356419077),(1602,1148555359436914878),(1603,1040449725718405270),(1604,1035953266741813289),(1605,7932969250889076744342),(1606,743151116342337544),(1607,12684271684),(1608,14966317118),(1609,69825297129527),(1610,105559626096665),(1611,105011884277854),(1612,2109623154869799301617614323761156),(1613,55529968205861),(1614,572024229395554366),(1615,896324634721984520),(1616,1108012515215138985),(1617,1639365244575252524),(1618,8523358237),(1619,1824027674583752780),(1620,14942434723934132338750),(1621,14646962510098753191940),(1622,436900846203641888),(1623,70126220825214540153864254),(1624,6789217027839052390468),(1625,53331481927712),(1626,572024777003687974),(1627,3837359659931050475552),(1628,968391031363379333),(1629,884827),(1630,574473094970082794893887996036),(1631,609136625549358428175966994566),(1632,8560262138234951311495),(1633,574474001627545014367587459225),(1634,574473094970082798742581878982),(1635,1548396),(1636,3837386668332997222436),(1637,8523395679932774531204),(1638,8523726942),(1639,8043753304171084284040),(1640,136904298930248),(1641,3837386693622905561120),(1642,3837386691975651647561),(1643,468429893161033801),(1644,3837386693624919089225),(1645,1013427027301343385),(1646,32946918275626545650696196),(1647,7969952807730373795973),(1648,6778691661),(1649,463906499438460975),(1650,3837386691972967055367),(1651,2089231806845254059076751080964100),(1652,468430992672694351),(1653,311992023466418580665611681865),(1654,3837359658831538847752),(1655,1941564),(1656,1148538315999994054),(1657,116010826244260),(1658,67077457584181),(1659,123709890928846),(1660,4021840609816753848364),(1661,436900845800595473),(1662,53332622712861),(1664,7933005276386017091719),(1665,7969961819877565268121),(1666,4990042282926429514364092131991689),(1667,7969822190145161535621),(1668,9187586568371612352696),(1669,65289927187904617560219783),(1670,28715308972093318854197292),(1671,75264118746180302954217619),(1672,972878685320454279),(1673,797194311400980488),(1674,30225949719762040749342724),(1675,611611296037914189755713912985),(1677,990912328840544437),(1678,959370087072440498),(1679,455617247499285297356117565513),(1681,9187550532977523703905),(1682,1099008066954502308),(1683,1121526065091354820),(1684,9076770979996407218326),(1685,616568497025452864129841119367),(1686,1121527164602982497),(1687,1842020078028251140),(1688,3837377684775725768740),(1689,463926289976598566),(1690,1035925232349929606),(1691,16624611785777595736539140),(1692,53332421566496),(1693,4362444832),(1694,436896997912944662),(1695,9224493560170953719986),(1696,9002898420463295701126),(1698,990910679573143685),(1699,1108012517094449353),(1700,9408884439714182586569),(1701,3800358072196287201305),(1702,8781695141208057897161),(1703,8523368657784918950023),(1704,70126147096801536703266948),(1705,7933005276386621071510),(1706,1031430430157873321),(1707,1031443076219551945),(1708,70126220946839223790018693),(1709,9076770979996205965462),(1710,1121499673456427161),(1711,1098997070630109389),(1712,436884902143926289),(1713,1044961012262379573),(1714,549493036112338997),(1715,1031448024223228109),(1716,9076798002144061571207),(1717,8191327264457945718919),(1718,9076770979996205637767),(1719,140204444541154),(1720,572010484829003831),(1721,69218973125751839574630450),(1722,6936718953624775114885),(1723,972883632652992648),(1724,8560262141533687939208),(1725,40878608940755437874414784485063458950),(1726,10805321822),(1727,292768064666312729),(1728,1031445275242733721),(1729,968373436022988947),(1730,574473698252265855907775185030),(1731,1098999269854716051),(1732,1031443076219478163),(1733,127007486189734),(1734,972865490711134217),(1735,972865490710093833),(1736,571992890830938160),(1737,8781695141207319584934),(1738,571992890495352854),(1739,9076798003793396162695),(1740,7416419867933875028101),(1741,1040449724912705683),(1742,75264155698215245596508328),(1743,7563957791726800871560),(1744,2597141),(1745,6936696433977169420421),(1746,1031442526463713481),(1747,1099005318040944749),(1748,70126220906302428560302216),(1749,534855084371945943980223701127),(1750,8187813933),(1751,9187523509729485054105),(1752,9076798003793396162710),(1754,8560320698774204096645),(1755,609136625549358428175966994583),(1756,125355600846953),(1757,959367887847833764),(1758,139653010940109),(1759,9003087595839921340580),(1760,1031425482020004004),(1761,30829748465705265861550086),(1762,8781695141206782714022),(1763,986388934245400723),(1764,100061396803607),(1765,84023517582450822507331602),(1766,125906363785385),(1767,35738289086496),(1768,423386197419933718),(1769,5167947836),(1770,1121522215726538905),(1771,1031430430090764457),(1772,1040432680737775752),(1773,8523251547150365376678),(1774,47834460635158),(1775,71939646596753318401589398),(1776,140203236565190),(1777,589329584920792348176835461254),(1778,1148545463832068262),(1779,38386715538020300621275180),(1780,119860794851529),(1781,8264843959344669401113),(1783,79171347292193),(1784,83569393803297),(1786,959366236768223379),(1787,8523259933),(1788,8187715629),(1789,7859218300091178885256),(1790,7933059319581075726472),(1791,5030592243528567713122289458528401),(1792,8302034750497363517593),(1793,1764713253186938012756388855562244),(1794,4026900517),(1795,3557179437),(1796,391858251249369095),(1797,70126220505421030774726681),(1798,463918596079820822),(1799,1099005318041018569),(1800,959367887847833727),(1801,436900846203306001),(1802,9408852905718818726041),(1803,35738288889881),(1804,70126220505415531538866201),(1805,1040457422434017446),(1806,1148544913942175945),(1807,1098994319904645284),(1808,125908511531209),(1810,1843326),(1811,631423777755100336306609701014),(1812,9187523500931043066009),(1813,69826371133527),(1814,9408870893176205656088),(1815,6789217037184901226569),(1816,38386715538020300755558444),(1817,391835709717291015),(1819,65288783485255803556921476),(1820,423386198426525721),(1821,1031445275242807497),(1822,9187577552925013500073),(1823,65289410679070554162667656),(1824,29140413947945),(1825,4464575966839121977352),(1826,9408965508355497320620),(1827,572010484829118496),(1828,9408812373322910736582),(1829,1031441426146336915),(1830,1099008066954502340),(1831,140203236565158),(1832,463926290647785513),(1833,314473645905739022557040492616),(1834,3837386660635610390535),(1835,463901001746030614),(1836,423386199433338905),(1837,2990417),(1838,55531176370249),(1839,47833453633555),(1840,463918595274121235),(1841,121332028120386467543837097988),(1842,33539064520742),(1843,468430989786751023),(1844,495452590638293065),(1845,4538394495273078022217),(1847,77078245471472032650027189),(1848,70125372315538792245166215),(1849,51682885181459),(1850,9187577554574280941721),(1852,70126220505415531740192793),(1853,7121258459652958896152),(1854,47832447107091),(1855,67075914219597),(1856,1918587497650707283972),(1857,70125556787483129102409863),(1858,702645111263600673),(1860,14315123789751604518916),(1861,7969961814928219381907),(1862,423386197419933721),(1863,8301994206005149507720),(1864,7121258456904314945672),(1865,53331213131793),(1866,139652338819167),(1867,1581245),(1868,999917878961823879),(1869,139652338819104),(1870,999917878961578119),(1871,126451958226985),(1872,75566055071188231870718099),(1873,4685909879624235933725),(1874,38386900045993434027507756),(1875,4464566973385440542788),(1876,124809335447748),(1877,30829305680793252013326340),(1878,8486529194685113376822),(1879,1144037465621504206),(1880,7969714099905612619909),(1882,7248191525),(1883,17531416839961858464342022),(1884,73752777004220178805006489),(1885,53881573171255),(1886,14905261978522136944672),(1887,4058752127205888016406),(1888,572013781216305199),(1889,999917878961954963),(1890,8560118009301034123397),(1891,126455112474729),(1892,9076622342514455814294),(1893,65289410719601851297374341),(1895,8228238769199743475852),(1896,8486258962214796730392),(1897,8560329705974398263431),(1898,7933005263191407771793),(1899,1918587497651042828292),(1900,1783478785128718412),(1901,490950090522583125),(1902,544985588530061384),(1903,73753182900152591254454440),(1904,9371981942711529709673),(1905,69825095983130),(1906,8486529178192438960152),(1907,990909029500002437),(1908,391847256133115929),(1909,1121527164602957921),(1910,1144031961619898430),(1911,963883583378350217),(1912,807160482324201356930176049158),(1914,65289853418943272866545817),(1915,9076870068535266394247),(1916,30830929165428868883472390),(1917,74356870835014338048475289),(1918,77078282337941882249027756),(1919,463904850171043881),(1920,8412417925680926089244),(1921,1035937873579024485),(1922,1819487788119474220),(1923,4685972946511357853718),(1924,33551454954395203388096516),(1925,3210048751038498021398),(1926,51682885427219),(1927,1035953272043544681),(1928,14942322109752514502662),(1929,391851654649405465),(1930,8486403079601895841820),(1931,1040435979809628329),(1932,38387232159450402621153321),(1933,1112492474403037348),(1934,12819341489),(1936,31131795439656287464644612),(1937,436884902143983641),(1938,38387232159441056772317225),(1939,25993934493259411985842180),(1940,571983915489803958286568579094),(1941,1004372540053184550),(1942,4464440855001540362265),(1943,423386197420032007),(1944,1035941177416278183),(1945,4058752127208505663561),(1946,69825498636368),(1947,5839167556),(1948,65288783381669163635449991),(1949,454896551270432809),(1950,255033179546553315131432206361),(1951,722988418740655753939327975428),(1952,27203708975707365537005572),(1953,3959857188),(1954,572024229798355023),(1955,30226244885681618611650564),(1956,122408203811973330150506500),(1957,257522055688347380787703758852),(1958,572013783632502857),(1959,3837377684775725506565),(1960,1031444175731146949),(1961,4464575992130506661895),(1962,1842033274382549031),(1963,3837283095438514528281),(1964,17531453724441157293981700),(1965,38387933077173461364097068),(1966,3837283095438514462745),(1967,7248240693),(1968,9076653868811761819798),(1969,14315123807345938309124),(1970,436884902144024601),(1971,3837287601237500936200),(1972,30829748429675369062522886),(1973,564563529583925776382690467982),(1974,1819524072808636460),(1975,67076048461901),(1976,990910679572619397),(1977,8523409194030192042134),(1978,91813382119446),(1979,554003234286264358),(1980,51683154124822),(1981,31435871762645741338026025),(1982,240189082819664412155060797484),(1983,15052980061144839979040),(1984,1787976884513071108),(1985,19647332235249081842475045),(1986,85233956165701477781962770),(1987,468430992672546863),(1988,7969862735736215904406),(1989,9076798001593164652694),(1990,218258762801158),(1991,69825095983126),(1992,807168341448865030987638505513),(1993,2619671861042153185284),(1994,3099179118368118587396),(1995,28412966872730374540148740),(1996,468412297619251205),(1997,302088200883787143912926838834),(1998,571987392802971689),(1999,14499388562457818710020),(2000,66498963746517840032841861),(2001,454896551404675113),(2002,123616465476733266517180420),(2003,1026877343580725289),(2004,468430991934496847),(2005,8486403073003550941265),(2006,900799096821628960),(2009,74356059178275094828253334),(2010,2361444477154198085648),(2011,454917443333464069),(2012,69824827506767),(2013,57177826205701),(2014,9408663735840623763606),(2015,463922444773285961),(2016,3800421132487614603289),(2017,950316152532951113),(2018,391843406298685448),(2019,745532),(2020,1148544912062988454),(2021,14905541203348301398060),(2022,8486204919017993150497),(2023,571992889958408224),(2024,85768417058849),(2025,3837386693625053306912),(2027,4021858607171692167176),(2028,8560320691626237665413),(2029,70125556787483128968192145),(2030,1031441426750709913),(2032,69825297096763),(2034,9408695262138332397718),(2035,7969862735186661417110),(2036,7969822202789545181316),(2037,802216581217963559589350285382),(2038,14499433610549794291756),(2039,69218862422772157221511304),(2040,243207575561093124),(2042,109959283810407),(2043,8412616123098266935360),(2044,8486403099393105141824),(2045,117112150016204),(2046,9371981927318366920809),(2047,8486403077402872586264),(2048,569512869970610849605818523681),(2049,1463717709329129476),(2050,8560262142083443753095),(2051,74355948493304302285168775),(2052,468414498118631429),(2053,463922444504342535),(2054,33249297426088228964261943),(2055,38387232159450402956697625),(2056,3099179118368454131716),(2058,3578997148809330630678),(2059,702640713217089569),(2060,69825297080375),(2061,569514685130579030131716055190),(2063,4464607518428148318249),(2064,1103503968993730758),(2065,3837138962656239099909),(2066,436900846270685201),(2067,609138438975003871658447847592),(2068,40878264097695863098152565067800059912),(2069,105562780213273),(2070,74356280566225577106915463),(2071,9076811512392852299977),(2072,31435797881075160882421785),(2073,604186074354943536044874989709),(2074,9076820523440800456902),(2075,567488191758975005),(2076,35737148137504),(2077,436884901003075609),(2078,217707664752672),(2079,1121527164602982598),(2080,110511187370000),(2081,7969822190145160937488),(2082,140203236565127),(2083,999917878962077875),(2084,7896071221203576725568),(2085,1098979476296319037),(2087,68916667739741308687400985),(2089,1035942826683719814),(2090,1941631),(2091,222656809082886),(2092,982957640490018032547256713288),(2093,616563963369035775440288284806),(2094,74357239914028594649227399),(2096,67625804152854),(2097,216057591832582),(2098,55529364168745),(2099,127008962699471),(2100,990910679572848773),(2101,574473397201542202149601345668),(2103,8560271153680745005192),(2107,328784215422476295),(2108,40878264097695863098152565068404097049),(2109,59927746158624),(2110,8560329707622524969126),(2111,6936696433976968110220),(2112,121508518387858),(2113,151045309478389147428267900932),(2114,2029380561430705807382),(2115,35737819324452),(2116,14456672959355533238530143528209760260),(2117,12396648908482947579920),(2118,68010268667072701447536797),(2119,9076811514592278274198),(2121,9002997515050207035549),(2123,990910679572979859),(2124,53332018831392),(2125,123160135065756),(2126,62871780468309880617443461),(2127,38385719337267581029810204),(2128,75264413966151873512013921),(2129,53332622827537),(2130,5172623584951930333818784113606856),(2131,1787969185918369801),(2132,9039863975001919627396),(2133,9076798001594171441305),(2134,9408879935014238273736),(2135,210474894029341685010047090692),(2136,1121518367436087494),(2138,66498890031626630177816708),(2139,30226466287150050625290312),(2140,4685968426419525967894),(2141,574474001627504458328219648134),(2142,1315106070263595045),(2143,46734747738185),(2144,436884902009765913),(2145,807168341448901064183173947460),(2146,69825498570825),(2147,968375087236694163),(2148,69218862422775455957721223),(2149,7674714813513627435144),(2150,8523395679932775022742),(2151,1013431426824708302),(2152,572010485298659353),(2153,38387896273771601955930159),(2154,38386863166017186210226230),(2155,292768064733552672),(2156,1783495277937262624),(2157,58337681387912967446855837),(2158,8117549265122436939909),(2159,2398283912758494806020),(2160,257522661737749228338769084420),(2161,1121496924677283973),(2162,963856092365504565)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749861 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2eba629c65918a5 0x1e841c04baf9e9e 0x1b7c66b8bae8f43 0x1b7c5464baf8cd2) (w 0x19dc65f4cff99ae 0x379c3df8dca9a33 0x1b8c28d851d094a 0x28d40b286169a43)) (q (w 0x5962e88ee30bee 0x221a6a1c5d1156d 0xc40534db39eaa 0x1222442c83d110a) (w 0x21fc40490a71ece 0x31da6f6c6b110fa 0xbfc18c4447888e 0x10e621c853c85ff))) (q (q (w 0x1fc2050c2cb0141 0x1c1c71e4c77a0ae 0x129c25585c49be7 0x354400e8a449c47) (w 0x1fcc1c24e358dfe 0x38f631b84a4870b 0x21e4252869d1975 0x39de83d82389cdb)) (q (w 0x1cd454883bb0e9d 0x3ace3868d249d0f 0x28aa636c66b18d9 0x1bbc40b4a2b8132) (w 0x1a8e351843a902f 0x17ea766cfa90949 0xa1432146c18d82 0x190e4f584030502)))) (q (q (q (w 0x3b8e2f984b30e95 0x3bce289808b1fdd 0x2e1a78fc7f31cd9 0x19027aacddd0316) (w 0x145c36f831b0592 0xf1c3c742c98dc6 0x3ebe34f86d69ecf 0x19847928c4f0639)) (q (w 0x3532627c3c903da 0xf41094d4da06a 0x3f5661d8e6c9f63 0x3a320d2c5bf0349) (w 0x112783c10f1e0e 0x1d141c5404589ca 0x317c50c83349fbf 0x22b60f288ac9fc7))) (q (q (w 0x1acc303866f204d 0x243c46f4fef8e36 0x375e6eb88de9fe7 0xf240f68cb50eb9) (w 0x2dec82e84ac996b 0x404e64187aa96f7 0x4076303866f0641 0x1cf416e83cd06f5)) (q (w 0x11842b78d4ca09b 0xcf41c04d4d8e42 0xd8a828c6ed0dea 0x41760a5814d010e) (w 0x4045ee83c718d5 0x70c3ed87d70f62 0x3cbc7cb47b1802e 0xecc4858c0297bb))))) (q (q (q (q (w 0x3e0c52c4c6b8672 0x353e0908d4e9f07 0x2faa4f1c9e311bd 0x4ee38881410276) (w 0x36ea5f5c2df1a6d 0x1d6a69bc2e3067a 0x2a1a3adc5d11f72 0x3a543b04f978c76)) (q (w 0xefa7dcc3c10eaa 0x13dc34e43bf8d66 0x1e3c43c87c9032a 0xa64109505f8fe6) (w 0x41c658d8a54a0db 0x42c3168133044d 0x299472b83cd020e 0x3b8c6f3507383da))) (q (q (w 0x41d639a823712ee 0x1aac0f98e670521 0xa42848c3cf0512 0xa2435581f317ee) (w 0x28344ec4289879e 0x306a148c7410bca 0x6ec8424a0d8726 0x425625a8cdca10b)) (q (w 0xddc3a990b38c2a 0x1b6c07e85351c0e 0x1db2873c2d70e9e 0xa1c5ff479b8f36) (w 0x2ffe16b85450636 0x43a638e85e51b61 0x124a4e8c5bd13a1 0x350432250eb88be)))) (q (q (q (w 0x426484550ed8e22 0x43c608e8d52a1df 0x237a1a6c8150699 0xf424a48158672) (w 0xce450b50f38096 0x43de05788e6a1eb 0x2bc4a950f991d2 0x2bc46750fb92ba)) (q (w 0x95c35250fd91a2 0x2bb48478c468d4b 0x43fe392856f024a 0x253a4e8c57b13a1) (w 0x2952880c959015e 0x42040be51038a2a 0x300446f510582ea 0x31963868c649803))) (q (q (w 0x27ea883c81b07a1 0x41645eb434d869a 0x2f1c1d383951636 0x255c3018659146a) (w 0x17342e8873512b2 0x25d400650598ba6 0xb8c4ea8c8b024a 0x2c6c3ae51098672)) (q (w 0x2f1c1d383950782 0x23bc4768a352212 0xa5c1a690590aaa 0x173439a83390d26) (w 0x13ec72d869c852f 0xe345f8434d8966 0x2374030874f0e1e 0x2b8c2e8829709f7)))))) (q (q (q (q (q (w 0xa5e39a88df11ca 0x13ee2e8873509f5 0x49450784910ac9 0x3451e8ec30a5a) (w 0x27541d989752212 0xce474a88c30e4a 0x13ec34985c905c6 0xa5c868875511ca)) (q (w 0x3b8c47b429791be 0x28d41d3839502ca 0x366c10844918e6a 0x23de0068d5309f7) (w 0x2f248798dbd0885 0xccc764857711ee 0x275617187250246 0x16aa507c1d309f9))) (q (q (w 0x23dc4ea846309fe 0x48c1998ec90aee 0x3f9a47bc2e30e4a 0x283c47b49d582fe) (w 0x29d4487827b1306 0x1c940918ec91806 0x23de3aa82e30672 0x23dc74a89d50bed)) (q (w 0x243e3aa88df1152 0x37fc2048b2f18d5 0x5fc3aa8e950672 0x25dc5df8a3493ab) (w 0x160c4ea85f6941f 0x23dc3aa8e95121e 0x23943bd88df1152 0x1d5474d490f8efe)))) (q (q (q (w 0x29d647b817f13ab 0x275420982d30811 0x286427e81d3147a 0x58c30b41d38672) (w 0x3a5453a855503a6 0xa5c45488f7121e 0x237c472877f07e6 0x13ec00641d38eaa)) (q (w 0x1dfc0e988ea852f 0x1fa488341d38f6a 0x17446a189770673 0x23de07a88ae89f7) (w 0xf12487c0f11e81 0x22221e2cfcf130a 0x29b41a486cd102e 0x279a40bc6070ce2))) (q (q (w 0x6cc06c88df05aa 0x261638a8d2a9113 0x239c67e853902f5 0x5ee09280d51d2a) (w 0x5ec19883c11ec9 0x944448985001a 0x1e343128edf2066 0x1c1c38a86c50e5e)) (q (w 0x181c69188171ade 0x36446f80f50ce2 0x14e671588e882f7 0x1cbe47385851151) (w 0x1b143c6841515b1 0xe6c30386711a46 0x5ec39780d911be 0x3b484988d082f7))))) (q (q (q (q (w 0x1cbe4a5843b0a4e 0x34fc2af85ad0e8d 0x309c63d82eb0a5a 0x23cc715872f0646) (w 0x9412c88a901ea 0x1b143c68625155e 0x1ad40bd8df31b5e 0x237c38387151ade)) (q (w 0x181c69186a701b2 0x1dec47188e10ce2 0x1d0435184ac82f7 0x15e473a45ad9506) (w 0x1c1e2be88ea8d47 0x16963a285a51a7d 0x2eb20bdc17b18cd 0xe7c3f9472f8376))) (q (q (w 0x1d1e1f38b328e8b 0x23ca3c6c06111bd 0x239a40bc6eb1ade 0x1adc367488981ea) (w 0x261667e88c88d9f 0x3262352c6a50dad 0x19c3348a8b20ee 0x27560dd80e101e2)) (q (w 0x1e821e2c83d0789 0x351c4f447a185c6 0x29b64cd8d450dfe 0x1a8c09181dd13b9) (w 0xd2c63386770e2a 0x1e320eec8e911c2 0x2a5c46f46a381ea 0x1c2c538874e93bb)))) (q (q (q (w 0x23840bd86a313ba 0x1cd455e88dd18ce 0x438c1be800c93bb 0xd2410290c705c6) (w 0x23a44ee84d511c2 0x6444ea41dd83ba 0x18bc03088df11da 0x23746338abd02f6)) (q (w 0x239a26ac8e51152 0x19dc1a488e9118e 0x239a1a4c1dd11c2 0xd2426a834b06b6) (w 0x2af20eec8e103ba 0x71c36743499486 0x16443d08a5f15be 0x1dec63385ef02f6))) (q (q (w 0x238419f873105c6 0xd2e33b87150e16 0xd6c4738e5d11d9 0x238419f81dd02f6) (w 0xd6e472834911be 0xe040828d3d15ed 0x174431788d51536 0xd6c1a58cfd0e6a)) (q (w 0x237c385833f11ca 0x7742a385d10692 0x2384633817b0e2a 0x17da0bdcabd0ef6) (w 0x2c8c1c48e951be2 0x1dbc4708c67067e 0x237a0bdc17b157a 0x5ee0bd81dd8692))))))) (q (q (q (q (q (q (w 0x77219fcc271359 0x1dbc479817b0e16 0x1c2c38a8d0882f7 0xf4365849a83bb) (w 0x5ec1878a3720b6 0x1c2c48643498c0e 0x52c7588a728697 0xe262e58f7886b7)) (q (w 0x1c24292856b0a75 0x12b44f4843889ab 0x1b2e1e1859c8873 0x181c69681cf1b7d) (w 0x1e866b888b08d9f 0x22e43b7877b11e6 0x231c43188b70afa 0x22d4384867f02f6))) (q (q (w 0x15f456788e68afb 0x15f633f8715186a 0x1c261cd8a351785 0x218e1a588df1262) (w 0x218c3b78e2b11e5 0x1dec33f90a10d4e 0x2f0a431c35f18ce 0x23942be817b0622)) (q (w 0x23a463388630b1a 0x218e0198bb88afb 0x24361e48a0514f2 0x26b60bd8d711785) (w 0x15f445b877b1162 0x2c5c454457d98ce 0x27762be867f13ab 0x156c51bc5c90ec1)))) (q (q (q (w 0x218c18b4a5f8792 0x2b82431c2d70632 0x281453c810503c6 0x205e40b8ba694e3) (w 0x1c5432681e31475 0x19fc5d386eb05ae 0x332a539c17b102e 0x3b14006811d146e)) (q (w 0x1a9c3668a5f0c92 0x3b4c40b83c914e6 0x15e45d386eb0dda 0x277446f88a906be) (w 0x15f433f817b0e2a 0x2fac18e435f957a 0xe6c7c1457d8632 0x1b3687688de8c93))) (q (q (w 0xbe440bc3a32105 0x28de5d888de93bb 0x297e07480fd102d 0x237a539c5272125) (w 0x192446e4a759aba 0xf245e14aaf91be 0x319a567cabd02f6 0x26b64748abd135a)) (q (w 0x2abc4d6867713a9 0x5ec1af8abd159e 0x26b67058bc286bf 0x19f41af89d582f6) (w 0x383c35b8a2c955f 0x416c17384e3203a 0x5ec1878715001a 0x19f43038db50e16))))) (q (q (q (q (w 0x28b42328348945b 0x2abc47f80611a5a 0x237c33e834b06be 0x29ec47c434998ce) (w 0x1cc41a8835f00c2 0x36742a3870b0cfa 0x27b437f855b0b92 0x11841a5817b061e)) (q (w 0x237c1a48c670e2a 0xd4608788e88693 0x27b64998ca511a5 0x2552516c4bb1bd1) (w 0x138c7758a7b95ca 0x145c37f852508de 0xd7c0bd84451376 0x26ec37f8d1888df))) (q (q (w 0xd2c0bd830f0e2a 0x1d946de446f88de 0x26b482747658882 0x23ac1af834b02f6) (w 0x1d943274aaf8cee 0x14948588d6d09aa 0x11bc0038715155e 0x1c2c29f44d58cee)) (q (w 0x1ad47a889088ecb 0x40fc3b285271213 0x14f226ac46f09aa 0x2b9482747659ea2) (w 0x11ac293876514f6 0x1354222846f08da 0xd7c0bd834b0a2e 0x24c2235c70b0a7e)))) (q (q (q (w 0x387a237c73507fa 0x23e226ac9bb20d2 0xe844684765936a 0x1de423549b59262) (w 0x2552235c34911be 0x77446f4a7ba09e 0x97417e85a483bb 0x1adc3628d250876)) (q (w 0x407430386770e16 0x10ec69689ec8877 0x16963b788f32136 0x382c03087651469) (w 0x1dbc47985a513da 0x1dec3bc81dd0cee 0x237c1a5835f08d6 0x172485841dd82f6))) (q (q (w 0x29ec25684670bee 0x5ec1af81911c16 0x23cc33b834b11c6 0x1dec3bc88eb0ede) (w 0x14a450f8d3e8b4b 0x409c006825b05ce 0x241c25686b51dee 0x5ec18787151202)) (q (w 0x96e303867706be 0x96c69686b50875 0x19dc3b787310b4a 0x1de41a5870b0e2a) (w 0x11ac0ee85bb0b86 0x18448141dd91be 0x36dc2ae425b92be 0x27fc2f587608877)))))) (q (q (q (q (q (w 0x6441e48a25020e 0x11342ea869488d7 0x2bbc64984d1178e 0x25044af894d1266) (w 0x237c53d87351c16 0x10ee81a843a89a3 0x10ea2d2c4d30bb1 0x107418785c9156a)) (q (w 0x253448089331926 0x5ec1af87151282 0x13442a3825b111a 0x1dec3bc81dd0692) (w 0x23cc1a5835f0cee 0x96e0bd88df0ede 0x238c46e846b11cd 0x10fc25788e50877))) (q (q (w 0x1b146938d2503b2 0xd7c3bd8d2d0d4e 0x1dbc479817b0696 0x96c3bc88eb0e16) (w 0x7760ee88df0692 0x246212dc3fd02f5 0xd260ee835f025e 0x2d5212dc73504b5)) (q (w 0x96c353864d03c6 0x25546b788f30792 0x1c541a485871266 0x181c0ee835f02f6) (w 0x15c4475425b8ce2 0x96e12d834983ba 0x2f7c63880f31531 0xd2e1e488491f9e)))) (q (q (q (w 0xf243538f750c9d 0x1cd457783fd088a 0x43c33e876f11e6 0x16441af895502f6) (w 0x7741af812f1266 0x33440ee446b8692 0x15c60f18de489a3 0x23b44748e5d09a1)) (q (w 0x239c1a4825b08d6 0x96e3bd81dd0e0e 0x7741af872d13a9 0xe1c7ef434984b6) (w 0x2b3412e852705ca 0x34b46bd86b71212 0x15ac8278607203a 0xd7c0bd830f0e2a))) (q (q (w 0x96c0ee88df0e16 0x12bc21d43878cee 0x419c0bd877b095a 0x1c2c1728aab0d4e) (w 0x4bc1a483870b22 0x11d42f781dd06be 0x1adc46f901d04ba 0x1c54303825b1a5a)) (q (w 0x17dc2e98e3c8877 0x6441e48ce113fe 0x18448188f911fa 0xd7c12d88df0876) (w 0xd241c3817b0ef6 0x275a1c3cbc308ea 0x7e401f800d18d2 0x1c2c1008ca11bb2))))) (q (q (q (q (w 0x64446f83550e2a 0x5ec55e83c906be 0x96c1c3876f11e6 0x237c1aa870b14ae) (w 0x1c2c36741f9870e 0xe1e33f88df04b6 0x5ec187876f07d5 0x5ea0fcc1f90ef6)) (q (w 0x28921f5c35f1f8a 0x96c3bd81f915b6 0x10ee0bd835f021e 0x18bc42e90a707d5) (w 0x5ec1af825b15b6 0x21043f181f90ef6 0x10ec69e8d391966 0x7e456d817b021e))) (q (q (w 0xfae12d835f0ef6 0x1a9c5ed846f11e5 0x5ec1f5904f1a5a 0x11d412d88df06be) (w 0x1cd41fe43eb8ef6 0x10ec1df88f28877 0x96c69686a702f6 0xfac2a38061077f)) (q (w 0x18612d88df06be 0x18446580ef125d 0x15ac1af877b03f2 0xd7a030c1dd07d6) (w 0x23f40fc88c501de 0x7741f5856b00c2 0x271c13f87f080c3 0xe441cf85f7194e)))) (q (q (q (w 0x232c51a8ce1071a 0x23521f5cadb01de 0xfae1f58935194a 0x10ee4978ca5119d) (w 0x382c4688ca51261 0x23cc1f5843b0ad6 0x1c2c0bd83870ede 0xd7c3bd81f903ba)) (q (w 0x19fc46f835504b6 0x275c051406180c2 0x23cc51a838d12ea 0xefc82783550ede) (w 0xd7c12d88df0e16 0x23940ee85750cfa 0x24c2051c0610692 0x24b433b8575135a))) (q (q (w 0xd7c0bd877b0146 0x186030825b03ba 0x28e16b89dd0635 0x15120bdc77b1259) (w 0x1c2447141dd977a 0x1fb2030c77b00c2 0xc6c0f281f9980a 0x3d8a12dc2d7021e)) (q (w 0x8f43a64349900e 0x390412d423d8746 0x39040fc425b85ae 0xd5446f435f85ae) (w 0xe1e2df8d8686ab 0x26c21dfc3c31ecd 0xecc46f43eb8866 0x10ee7a8853a8767)))))))) (q (q (q (q (q (q (q (w 0x11ae38b8525205d 0x11be0ea83b10609 0x2102268cef511bd 0x38243c58c1f0d32) (w 0x1b6c39b80e501ee 0xe94703874f0ea6 0x173c2f9458785ae 0x1d3c2638b148b23)) (q (w 0x2f122ecc3a50b0e 0x184c85b45eb9c0e 0x19c628c8f6f0e96 0x19c436e86d50635) (w 0x3cdc3198ddd0032 0x15b40a64633800a 0xc1e18388de8ce3 0x19de0f981f518ed))) (q (q (w 0x180c0b2851f1ac9 0x1a6c52a899d09f6 0x38ac39a8a911dc6 0x59651a8fe11a86) (w 0x3f840b28df720bd 0x9b479a85f71a86 0x185a0b2ca351522 0x5960b284fb8922)) (q (w 0x237a30bc6791b25 0x379c86a467d9366 0x174c2f9467f92ee 0x116c6d546958996) (w 0x1d3c09a8a908d6f 0x174c2e687350a92 0x1b1673b8f6c826b 0x32b2367c3c92171)))) (q (q (q (w 0x179485246d58b9e 0xb9c46f47078956 0x8f6371823c85cf 0x239a384c50705dd) (w 0x197c807470b800a 0x9843ec47158896 0xe5c83d840519ea 0x1d360908c868e5b)) (q (w 0x237a1dbc3b711bd 0xd5c46f41c7838e 0xc1618288de86af 0x237a184c30911bd) (w 0xcd446f430d861a 0xeae1d588de866b 0x237a1d8c3b111bd 0xc0c46f430b8616))) (q (q (w 0x1d964ba88de8607 0x237a388c71111bd 0xd4c46f470f8e1e 0x7360e688de86a7) (w 0x237a3ecc99911bd 0xcf446f433b8676 0xb8e17188de867b 0x237a17ec2fd11bd)) (q (w 0xebc46f42e585ca 0x73e0e788de875f 0x237a0eac1d511bd 0xbc41b441d983b2) (w 0xd96178836486d3 0x76a1b1c2f106c5 0xbc40f041db85e2 0xd76178835c83c3))))) (q (q (q (q (w 0x237a180c30111bd 0x2e2c46f488d9376 0x23f656688de91f3 0x237a480cad511bd) (w 0x2e3446f4903967a 0x24265a688de920f 0x237a48ccaa311bd 0x2dac46f49119222)) (q (w 0x26665b088de92eb 0x237a4d6cb2711bd 0x2d1c46f49b196ba 0x26ee5a588de9367) (w 0x237a4e3ca6911bd 0x322c46f49d59806 0x27b661888de93bb 0x237a50fcbc111bd))) (q (q (w 0x309446f4a5796ea 0x29ee56f88de94d3 0x237a54ccbab11bd 0x360c46f4aa39a82) (w 0x2ad670888de955f 0x237a566cdbb11bd 0x37d446f47978f2e 0x2b561788d50959f)) (q (w 0x237a56fccb911bd 0x370446f4ae19b9a 0x277e4ef88de962b 0x237a247c48f11bd) (w 0x38bc46f4b239c52 0xd3e1a788de964f 0x237a599cecb11bd 0x245446f4acb9596)))) (q (q (q (w 0x2cf678d88de922b 0x237a5a3cec911bd 0x3d8446f4b4b98be 0x2d5661688de969b) (w 0x237a5aecfbd11bd 0x2d9446f42338466 0x246e48d88de96c3 0x237a3abc75711bd)) (q (w 0x11dc46f4b35966a 0x294652888de88ef 0x237a5b2ce7b11bd 0x1ab446f49fb93f6) (w 0x20a641488de8d5b 0x237a485c90b11bd 0x2b0c46f4a1d943a 0x275e4eb88de9587))) (q (q (w 0x237a5b5cdb511bd 0x2da446f49839306 0x2dd668b88de96d3 0x237a5c5cf1711bd) (w 0x412c46f42b7856e 0x2e9e7ec88de971b 0x237a5d5ce9111bd 0x2c5c46f44fd89fa)) (q (w 0x2ec668e88de962f 0x237a5dcd09711bd 0x150c46f4bc19cde 0x211642288de8a87) (w 0x1e8a5accb5911bd 0x346c46f47a385e2 0x36606c88de978f 0x237a13dc27b11bd)))))) (q (q (q (q (q (w 0x36c46f43818702 0x5de178817681b7 0x237a190c32111bd 0x1b1c46f4bc998aa) (w 0x123624688de8d8f 0x38d250bca1711bd 0x33cc46f4bdb85e2 0x2fc666f88de97d7)) (q (w 0x237a601cfe311bd 0x414446f4c059a6e 0x30b6178905c984b 0x41aa09dc13b11bd) (w 0x407446f42f185e2 0x30d687a88de9863 0x237a62accb111bd 0x11bc46f44d589aa))) (q (q (w 0x237e6aa88de88df 0x1cd43ae85a512ed 0x132c28a84888b4b 0x31ae4e2813898bf) (w 0x17ca316c3cd0c59 0x161e2c385cf0bb2 0x17663a182e50e09 0x31d25c5c8291715)) (q (w 0xebc1854c758ade 0x16a40af4c8785ca 0x1494386843a82bf 0x26ec314443b8ace) (w 0x32662bf8eb89917 0x1d125e7c71d179d 0x16c43c847458722 0x15a45fa4ca19eb2)))) (q (q (q (w 0xcf419a4cb18a4a 0x15bc55988ee9973 0x21b429e4ab38a4a 0x149429f86e716f6) (w 0x16d2436c56f13a2 0x12b42ef8db101aa 0x1b9c374902f10da 0x14942b789d10a7e)) (q (w 0x22a407688c281ab 0x1b9e1c686208b6b 0x16d48238b910fb2 0x311c65885e12042) (w 0x158c08e856f0b7e 0x3542de85b7095a 0x295c3bf83668fb3 0x11ac08e85b50fb2))) (q (q (w 0x158c2b785bf21fe 0x3542de85b7095a 0x23b432988dc88d7 0x4a401d8b9111c2) (w 0x116c2b18da508d6 0x149481787250ade 0x266c00645b59566 0x16de22d90210a4a)) (q (w 0x1a9c27580410251 0x17842b1846b0b6a 0x1494817872508b6 0x1046b585b68083) (w 0x33dc235856f0bc2 0x2fb434e404181aa 0x1fc465d88730f22 0xb742a48b1b0f1e))))) (q (q (q (q (w 0xc7418c863b03ea 0x197c5ef8b7f0d56 0x4a67838ebe81ab 0x27a0fac3530605) (w 0x6a41d8827d01b6 0x13f401389bb033e 0x7645998083086a 0xe941bb4027832e)) (q (w 0x36e6f38b7e813f 0x2a442e6826d1636 0x3643c6427d946a 0x157409e830888d7) (w 0x2092275d021208e 0x33944e541898312 0x158e371851d0636 0x3f5a2dad0fd11b1))) (q (q (w 0x1a1431145b7836a 0x17da217c42f0d3e 0x15411545bd994e 0x1a340e7862680ab) (w 0x128466e8cba8fb3 0x21b6342906e8943 0x320246cc2d50611 0xefc4ed499b8a52)) (q (w 0x3f44318a5913a3 0xe6c6b18ad893b7 0x2dee1fd82229567 0xa3e145828f14c9) (w 0xc7401a82df022d 0x7b43308c4b1476 0xf243f68a550f72 0x25fc2c1887a9723)))) (q (q (q (w 0x36042938a2d1c96 0x63c2fd487b9fba 0x2592448c8a71122 0x3b445c497f946a) (w 0x223c2fd4a2d91a6 0x28b4448887b01da 0x124c276850f0a26 0x124e342887b0862)) (q (w 0x171c448c5271aad 0x151c84d84731c1e 0x124e2f784930e1a 0x21ec2498e2121c9) (w 0x124c43d8a2c8927 0x33466c4800c8927 0x10c40428bdb1aad 0x124c4408cd117b7))) (q (q (w 0x383c23944938d0a 0x22042e34cdd894e 0xbc437f8079085e 0x124c00384bf1aae) (w 0x14f434284310e1a 0x35e425642f18862 0x2b54006842f00f2 0x29346c386ff0a4e)) (q (w 0x1a14218870d0a76 0x3427f90c88927 0x10c429484ad15aa 0x13fc87544bf8d0a) (w 0x12fc6ab453b895a 0xbc424985c30b76 0x22045ed886c9103 0x10c417884930b76))))))) (q (q (q (q (q (q (w 0x142480242f18d0a 0x1bfc53444938a76 0x124c668450996d6 0x1a1417885090862) (w 0x37241a8892285e3 0xbc644882f08927 0x17ec454818f1125 0x1426276851310f6)) (q (w 0x23ca29dc39b06ed 0x1424475486d9522 0x23aa284c2f10af6 0x39c2440c2f10af6) (w 0x2936006889180f2 0x1dd472283651b09 0x1ae4448849709c2 0x1036206832e95ab))) (q (q (w 0x125c01e803b066d 0x3346024902c97b7 0x337e35081d50c4d 0x974006820b0ef9) (w 0x2a1c4e689928417 0x264e2e8810f1d1a 0x3b0467349cd81e2 0xb5c078899312b2)) (q (w 0x3d14771867e99cb 0x22dc45e85d10a3e 0x3d0c37280cf19ca 0xb5c17c8735046e) (w 0x15a443d82150fb2 0x1804726888105e2 0x189c0d9870d0c46 0x1f66342843120aa)))) (q (q (q (w 0x3cd478c8fa902c9 0x22ac45e8ed10ba2 0x7b47844165916e 0x2a1c4c98f2f135e) (w 0x264e2e8810f1d1a 0x23fc4ac866120e5 0x59407880e11326 0xbc42b4847505ae)) (q (w 0x41543868e4d1102 0x59643d87d90862 0x7b41138be50c81 0x23fc4ac86611327) (w 0x19840f6812891ff 0x35c427d4129821e 0x59447f84fb8ba2 0x189c30081b30fb2))) (q (q (w 0x1c3482a86231c9a 0xbc42b486850862 0x23ba0b2c8810a12 0x142434284311326) (w 0x2aa23eccec711ba 0x1c343ec86d90c02 0x1fa23ecc6850862 0x1dd443e88b11002)) (q (w 0x8a473382610d62 0x11142288497009a 0x3b440f68bf30c7e 0x22ae45588c1117a) (w 0x23fe08783750635 0x23fc46e81ed11dd 0x180434b88ab0d2e 0x1f640d98a450c4e))))) (q (q (q (q (w 0x1424342887b0862 0x246c38247d982ca 0x12b44f387330b46 0x23fc1ba874b1162) (w 0x38ec0f182990eea 0x3fbc38d8e4f1ff6 0x6cc47986971a92 0x19cc7078e4d0c56)) (q (w 0x10c438687d90c0e 0x21ec18781650d0a 0x22ae3798bcc8fb3 0xbc42b487d911d1) (w 0x6cc84381ce8fb3 0xbc42b488e89327 0x43c81581389553 0x3bcc0268bcd9152))) (q (q (w 0x22ac1f78775092e 0x2aa4178856910f6 0x14243ec88910c0e 0x2f9635c84310d0a) (w 0x21ec026808b1799 0x10c43ec883107ba 0x1b441234bcd9552 0x22445f2906d179a)) (q (w 0x181c3ec830f0a12 0x1b4634284310c4e 0xc621a8c3511151 0xdd43a988c3206e) (w 0x23fc0f98ea90b76 0x12b41a888a911de 0x184431386970da2 0x2aa430381650d0a)))) (q (q (q (w 0x10c443d82f10ad2 0x18464c982e086a3 0x6cc17c89930bd5 0xd422f5c1cf05ae) (w 0x23ca1a8c7d90c22 0x12fa1a8c35102ca 0x17ac57c44bf8a4e 0x29140e781651dd2)) (q (w 0x43c1a887d90d0a 0x1dd445845279552 0x23cc29389930bd7 0x5943ec8351148a) (w 0x2baa0b2c68510f6 0x16a43ba89d306ba 0x27cc3a085bb0b46 0xd76677862686a3))) (q (q (w 0x14e2293c87b1151 0x2a4434b86d70d4e 0x15a434288f3059e 0x1dd4440850905e2) (w 0x14ee29d891c8a73 0x8b6116823b065d 0x132461b804f1461 0x17ec09c89c90bee)) (q (w 0x439456d838901c2 0x1ae425684af0b86 0x8b411786d7020a 0x1e0429d89f306a2) (w 0x189c37987010366 0x21ec38684750c46 0x14242bd85690d0a 0x149c218883102ca)))))) (q (q (q (q (q (w 0xbc42c085391102 0x16ec1cd88ca809f 0xbe40768a4d095a 0x1c34581870505aa) (w 0x6cc29d8abf0c3e 0x1a7c0e881650a6e 0x149c29c804f0d2e 0x10c434282f10a12)) (q (w 0x8b438f886c845b 0x1a5c29c81650a76 0x17da116c1b3009e 0x22c72285c92056) (w 0xd442568ad50d72 0x17da117c6f90b02 0x15a41178e95192a 0x8bc587891c845f))) (q (q (w 0x1a7c1168673148a 0x149c29c804f0d2e 0x1a1443d84311062 0x594440850905e2) (w 0x2a445878324809f 0x1a1421886270d2e 0x1e0451e840c845b 0x1b5c37987011a6a)) (q (w 0x117427190550c46 0x7424b80070e1a 0x1424342843103b6 0x8b44798581009e) (w 0x2ae2117c2f10af6 0x1c8c429831f0652 0x169c872860715ce 0x8bc25689e908e6)))) (q (q (q (w 0x21ec29b888111e6 0x10c400e849719ba 0xbc42b485090d0a 0x13c11681db000e) (w 0x293c198422f8e1a 0x1dd43b683690dfa 0xd4425684e309c2 0x337411789f30e3e)) (q (w 0x76c003801d092e 0x15a434284310e1a 0xbc42c0887b0a12 0x2dda0edc04f045a) (w 0x8be3ba876706d2 0x103c01d907f0019 0x426c7dc8b77066e 0x281c3618781092e))) (q (q (w 0x1bcc380822f11e6 0x9d414e86230d4e 0x18ac35081d704f2 0x10c438681db04ae) (w 0x14242bd85690d0a 0xbc42c0887b1102 0x2384027822d0f46 0x1744868404f82ca)) (q (w 0x21ec49188af1256 0xbc40b288810ad2 0x74c3c041d7809e 0x15ec2c0847503ae) (w 0x2f020ebc04f05e2 0xbc429b870d157e 0x76e34b81d7009e 0x76c30f8cc713d9))))) (q (q (q (q (w 0x13c570858103a6 0x11d4386887b05e2 0x2bec52341db8d2e 0x23142fb86610b92) (w 0x8b64538adb1706 0x1ae42fb85c91155 0x170c2dd84ad1be2 0x1d2c47183a1045a)) (q (w 0x2bec442422d8ea6 0x34ec42784b30b96 0x37c433085fb0bee 0x1d5446e88a911de) (w 0x188c11688e30c02 0x27cc38688e903b6 0x1c7c218868519be 0x21ec570856901b2))) (q (q (w 0x2204027847503a6 0x2384178850903ae 0x594470404f82ca 0x75e6688bda82cb) (w 0x21b20edc4090bed 0x125c1f784e31c8a 0x1a846a38007003a 0x1bec7fd84bf0d2e)) (q (w 0x2914311842f0dea 0x10c43868ea91c76 0x142417885690d0a 0x76a116c165009e) (w 0x1cc04e81b1131e 0x117c4f984971d2a 0x14a47fd800d03ae 0x2f1c2178b6b0dea)))) (q (q (q (w 0x21ec3868ea91c76 0x13c44085090af6 0x74c218868519be 0x59411682e308ea) (w 0x23c4027c2f10ad2 0x1f92039c2f10b02 0x17444d7409d81be 0x6c62bd851082cb)) (q (w 0x42320ebc5d10921 0x13c47d41db8a1e 0x1b14200404f920a 0x153c08783d0845b) (w 0x29040b6851f1046 0x8be27c902482db 0x1e3c653891313fd 0x43144398877014e))) (q (q (w 0x170c10e423b8d3a 0xdb4136823a843b 0x25dc3a78a911dc6 0x3f1c4ce423b8e6a) (w 0xa761308a5884f3 0x218a178c4c91cd9 0x13cc241431f81ea 0x435c2004329882e)) (q (w 0x1e447828e8086a3 0x14740b48011026e 0x13cc73f8cb30916 0x113c13680a7082e) (w 0x174c3a781351522 0xda639a865f0b9a 0xfbe61482811eed 0x1592206c6ab16fd))))))))) (q (q (q (q (q (q (q (q (w 0x103e392852d024a 0xdbc18e81f11819 0xcc2a241f18216 0x381c4ed436f94ca) (w 0x7da217c39b05ae 0x42fc58781c30fba 0x182c3a786db06ee 0x381a0fbc0fd0736)) (q (w 0x1d3c0fb84318dba 0x10546d341f78736 0x12c40798a5a88e7 0xf4c56c44918a6a) (w 0x18f21e9c39b161e 0x20cc43e84978d62 0x138e0d98bfc897f 0x400984591541))) (q (q (w 0x20243ee88331e7e 0x1b7c698851b094a 0x122c2638aa088b3 0x25e42e78632898f) (w 0x19ac2d84509970e 0x2a6054825c8a23 0x15143f083c71fd9 0xb5c00180cb096e)) (q (w 0x156c0a18564896f 0xf3c2088a648287 0x30bc4158fea8823 0x175c26b45279082) (w 0x353226bc4cb0d52 0x199445945378cf2 0x27ec46e45399176 0x440178e808a77)))) (q (q (q (w 0x1e12017c48b0906 0x8dc7e5457b820e 0xd644fb4581879e 0x1d14614885686b3) (w 0x2f8c41e84a5045a 0x8b639a8193104a 0x34a22d3c5d32145 0x29a40068a1108c6)) (q (w 0xd3c43d8b7514ae 0xd3e292856d032e 0x32045be89a502a5 0x14942b68711032e) (w 0x2aba1a7c8e9069e 0x341d983ab02be 0x24244ef87111546 0x168c2e3415f832e))) (q (q (w 0x53c7c481ad1d3a 0x15b40cb81211a22 0xeae4ef8909097a 0xeac0af843d069d) (w 0x23721a7c8e91212 0x131c5d745b1849a 0x19ac5cd89690a6a 0x18463738902898f)) (q (w 0x6b42b981530eee 0x187e474819711d6 0x65c0d68e8b0019 0xecc18146238ae6) (w 0x187c31188ea8c57 0x28d4302461f91d2 0x188e73f8f1e8c0b 0x199446e88df12bd))))) (q (q (q (q (w 0x2c9c4af46338cd6 0x1bac38083068c7b 0x18161c686048ce7 0xc0c20981b31a25) (w 0x1d446e866b0c0a 0x25040cb8149009a 0x1c3c31e460592c6 0x65c68086048c7b)) (q (w 0x2372302c1210ef6 0x107427146c3859e 0x375c172895f060a 0x15943b483f089c7) (w 0x2cf45d587030096 0x138c12e81c716d2 0x250409080750c7a 0x258c18781971a02))) (q (q (w 0x18f418343f18ef6 0x23740f6831705aa 0x65c680894107e2 0xfc63bd89630782) (w 0xf45a286c90ca9 0x4840cb81490ce6 0xfc44b0846d0e42 0x65c68089410c66)) (q (w 0x2534302877b12c6 0x11b4339865487e3 0x305446e44e38e42 0x237232ac04d00ea) (w 0x19540a44673839e 0xb5418246558366 0x23740f6863d062e 0x138c4b086550f7a)))) (q (q (q (w 0xfc451f82a1052a 0x18cc30283c10242 0x258c0cb8d011282 0x522150c94d0ef6) (w 0xa844928c35007a 0x187c4d281970242 0x25fa150c8e9069e 0xa841c683b107ba)) (q (w 0x187c47489a50c0a 0x2cc45242a18efe 0x1bc2fb85f3141e 0x22921a7c2a3032e) (w 0x283c059800d00f6 0xf7615185f70be6 0xf721f8cbf102bd 0xd3e0cb8e8b069e))) (q (q (w 0x321eec19707e1 0xd3c2e48e9d0c22 0x236a1a7c1971d16 0x28d44a488a51d26) (w 0x1ec1c683b307e3 0x3102271c1971206 0x236c7f98c1d04fe 0x25a43878757060e)) (q (w 0x25241738b27180e 0x65c1f9800d12a6 0x1fd442c86ae8c0b 0x1d7411382b303da) (w 0x104c18183c10366 0x301c51a90c5071a 0x2fdc39a82a307e6 0x23c056860511ca)))))) (q (q (q (q (q (w 0x15b4271804d032e 0xc1a271c8dd069e 0x242c2b286ed0e06 0x28d4507838d0b92) (w 0x1bdc7c54611832e 0x236c2f987570b92 0x229474984f9098e 0xfc30889531292)) (q (w 0x504271802900de 0x2374026834f0ada 0x3a4c472434f8546 0x131e0d489c11126) (w 0x9f21a7c775069e 0x23bc84c85f7183a 0x366c2d3817f1382 0x23cc473800d1d16))) (q (q (w 0x1dd42bb81971126 0x15dc03b808907ba 0xa84474834f0106 0x346cd88ee84fb) (w 0xf76041834f80ee 0x1ce41358fbb1eb1 0x13f41c6874f0ea6 0x9e2271c1b30192)) (q (w 0x1ce413584c90966 0x1d3c3a985f70bf6 0x1ec1c683b30812 0x3213cc1971206) (w 0x8a40f2827909c6 0x9e646e804d0456 0x17243908beb0ac9 0x4842fd85f71f56)))) (q (q (q (w 0x13f2271c03f00de 0x102427145a78766 0xf740cb827900de 0x8ac0d985a71c86) (w 0x23a413e804d11ba 0x57c21f42798542 0x3494314869f003e 0x1c3c3038721168a)) (q (w 0x9f632b886f167e 0xc221eecd9b0019 0x34387843f85ce 0x20c03b83dd120a) (w 0x9f646e819704fa 0x7446e8661069d 0x16cc557434f84fa 0x343ba82e70a5a))) (q (q (w 0x1c3c3038721168a 0x741a7886f167e 0x23a413c865704fa 0x74c48f427991ba) (w 0x1c3c183427d8cd6 0x2c9c51a8927071a 0x24843ba82e71256 0x247c0cb815f001a)) (q (w 0x225474988c882bf 0x57c00e807b0b4e 0x1a64520415f923e 0x1d745488c2911da) (w 0x1cd450785cd0ba6 0x2d940d982250c0a 0xb1c13e8197025e 0x260c04780ad0352))))) (q (q (q (q (w 0x9ec1d8862f1206 0xf840f182110782 0x285c4ee8a3d07be 0x65c0af82e30246) (w 0x249a047c04d11ba 0x2eca0afc91f164e 0x1d5c2f9890b0e06 0x13e40cb8e931192)) (q (w 0x3a4c1d988c8844b 0x248444a815f044a 0xf401f8a17123e 0x23c09083ab00de) (w 0xf7c14b408f832e 0x23840918a1713ba 0x9e4047808300ee 0x23e15088e9032e))) (q (q (w 0x12520afc47503a5 0x4742bb84eb18f6 0x11142fd84ed0242 0x41447781ed1312) (w 0x9c4828b3302fe 0x57c470857711ba 0x2bcc15088e9011e 0xa842bb8b3302fe)) (q (w 0x9e4748a1111d2 0x1c8465f90bb1375 0x484013867908c2 0x23a4047815f032e) (w 0x23a40cb8577029e 0x1a546904027811e 0x6a43ba83f082bf 0x1b3447c8153071a)))) (q (q (q (w 0x239c0cb856d0756 0x78c0f68b50844b 0xb541c6831b146a 0x23b40ec89b109fa) (w 0x65c593800d0eea 0x4842ab88e511ba 0x5240a98105023a 0x9e62638225032e)) (q (w 0x239413ecb2711d9 0x48c4ee827b052f 0x9c112827911c2 0xa844748197011e) (w 0x23e51e89dc804f 0x2cd40e689d91979 0x15dc046869306b2 0x2522112c19721e2))) (q (q (w 0x2b5c4b48953151a 0xe341814279946a 0x65c1ac868704f2 0x9043ba88e9044a) (w 0xb1e15085ef004e 0x65c472827d11cd 0x89416381cf069f 0x9c47485ef0482)) (q (w 0x8941a741cf8542 0x65c4e385ef0482 0x73c0408075001a 0x9e15088e9004e) (w 0x23c20e7c123168d 0xb941c54027804e 0x9e3bd8026844b 0x8820d4c1a91e71))))))) (q (q (q (q (q (q (w 0x2c2c2fb4241802e 0x1bf418342a19966 0x2cc446e42c78dd2 0xd6687b88f0869f) (w 0x25a44a18311124d 0x151c776438b92be 0xaf420983c111d6 0x163c4c188f305ca)) (q (w 0x65c3ba85470757 0x23d447343df804e 0x344eb870f11e2 0x9c1ef84d11a22) (w 0xf7e27e801d032e 0x1dec1ef83ab02a5 0x1dd40cb80270a8e 0x151c74d88ea8757))) (q (q (w 0x9c3ba83ab02fe 0xf7e0bf8b068757 0x25dc1e08413004e 0x151c74a8197059e) (w 0xb3e3ba88eb004e 0x1d5c5f78b671b31 0xaf416982e50812 0xaf60138547032e)) (q (w 0x2c1c15e8c970825 0x1cd40cb80271afa 0x23ac74a84fd059e 0x9c2a387750756) (w 0x23c2013c77511e6 0x1dec23a802703a6 0x23c2013c77f0756 0x10244754197815e)))) (q (q (q (w 0x9e74b8026857b 0x12167c6610009 0x23721d5c96f1ffa 0x1a4446e407580ea) (w 0x18408e8d0e87c3 0xe943a943f18af2 0x2254749891e898f 0x3e2420389251192)) (q (w 0x27640a881ad0352 0x340908d6d1a52 0x1c9447041a99bfa 0x92446e41a98352) (w 0x101e50d88dc8493 0x3c2a268c121029d 0x192c326844503c6 0x11142b844e3821e))) (q (q (w 0xf04789831d09d7 0x1acc08784e31156 0x48c5aa44fd8e36 0x15c62698a548aaf) (w 0x1b7456e85a787fa 0x181600b90108b67 0x187e2a2861186de 0xb8c19781fd11f9)) (q (w 0x1ec05e46338676 0x46c14d800d012e 0x18cc594832f023e 0x23f44f989750c7b) (w 0xcf438f82e3076e 0x23942bb90428c97 0x2fc0028b2711d2 0x2ec438788e711da))))) (q (q (q (q (w 0xcf4171864b060e 0x27cc31e464b9126 0x29d448c838111fa 0x224c32588f114fa) (w 0x1c7c171833d1186 0x5fc0c581931be2 0x41fc882463d87e6 0x192e12c83b70132)) (q (w 0x25447481231681 0x2b3432b88eb11ce 0xb8c16181c7049a 0x256043833d02fe) (w 0x23b44dc8e5d11cd 0x345a58d071596 0x155c422817f11d2 0x18f404a89750236))) (q (q (w 0x3204ac8a9067a 0xaf2126c8c3056e 0x48c19586330b6a 0x7d40a489010e7e) (w 0xb8c0e68acb0102 0x7d619e871f02fe 0x29f438885b50b1d 0xe040a6808d1052)) (q (w 0x1c7c5a6833d0292 0xadc2b982bc856f 0x46c5a6814d1052 0x5fc1f981f5001a) (w 0x7d6422833d0e3e 0x2540fa81871125 0xd6447440959152 0x38542bf858b03eb)))) (q (q (q (w 0x2d74108804b164a 0xade19e871f168e 0x162c32e859711cd 0x2d2c68388ed0afe) (w 0x47c08d88e9001a 0x23bc44982b70246 0x18f40bf818711d6 0x25446e88a9067a)) (q (w 0x2d0c28c88e68587 0xd66475857f1372 0x224c02682af0451 0x78c1ac8d0702a6) (w 0x23b44f9865d065e 0x23a40068b4b061a 0x414091811f0236 0x23ac47788c3056e))) (q (q (w 0x237419e871f05c6 0x18f445480950586 0x1dcc475409582fe 0x25604a8191056f) (w 0xb0e46181831151 0x48c186cdf111d5 0x165e3b9830c86b3 0x5d464283e52101)) (q (w 0x2a647118b890bd2 0x23f453d8a1d058e 0xcf408d87471716 0x3640bf82e30b2e) (w 0xd663b98359012a 0x1dcc2dacfd111d5 0x37ac45c435986b2 0x37bc47545e99d0a)))))) (q (q (q (q (q (w 0x171425d87710c67 0x25ec71185a90086 0x29ec50e86ad13de 0x11dc0bf82e30b6a) (w 0xcf45b08b5d14a2 0xd642cb8b5504b2 0x7d204ac773012a 0xd662bf858b0ae6)) (q (w 0x340c3807b1125 0x34440a9811b1186 0xcf41ac817f029a 0x15cc2bf81f486b3) (w 0xcf40bf86bb029a 0x4ec87c41f586b2 0x48c3bc88f11432 0x43e20fac33d03ea))) (q (q (w 0x54c2bf81490246 0x23c419e817f03ea 0x5fc0fa81530b16 0x383447241f5867a) (w 0x16142c688ef11ce 0x23a408288f100c2 0x2ad447343598246 0x9346dc800508ef)) (q (w 0x23cc47588e90316 0x2d2c3198d0706b2 0x48c08f811b001a 0xcf404a817f05c6) (w 0x61c469424d83ea 0x2d1c50e9017113a 0x52403d801d1586 0x9340fa833d02fe)))) (q (q (q (w 0x29f438c8232830f 0x12ee0fa88ea86b3 0xfe411545859fa2 0x23a446e804f07b2) (w 0x226a027c04d010e 0x13c45088991a3e 0x160c2b681490326 0x6cc479817f029a)) (q (w 0xb8c53d8a51180a 0xcf404a824d0b0a 0x9341ac88f10976 0x32027c095067a) (w 0x1c945a3833505f6 0x524171806f1bfe 0x18cc19e8359184a 0x2540bf8585009e))) (q (q (w 0x61c12681f507e6 0x61e14d82be809f 0x9941b586ab18ed 0x26641e083ed16fe) (w 0xdf409388ef066a 0x1cd41f982e30052 0x14dc47241f591e6 0x84406c8db9155a)) (q (w 0x78c05788e911ba 0x342968796849b 0x23a450b824d0eca 0x368c006424d815e) (w 0xfb41c1824d024a 0x23a40c6817f07e6 0x18841fd838d015e 0x25dc2e48b7f0d4e))))) (q (q (q (q (w 0x23cc02788a90782 0x240c05e424d812a 0xa54092800d012e 0xe341268999053e) (w 0x7d40c6817f0c42 0x13c45480af11d2 0x2dec51a424d812a 0xc0c46e8db90366)) (q (w 0x25c0c388fd0eca 0x4940f1800d1362 0x7d41268335065e 0x5fc17180af11d2) (w 0x23cc02788a9031a 0x23cc1718477012a 0x15544854187812a 0xc3404a88f3030e))) (q (q (w 0x13c1864187809e 0x7d40c381c083eb 0x7d602788a8830f 0x61e02781870585) (w 0x93634c872b18a5 0x237409b8c8d13d9 0x36e406c88ee852b 0x23c419d88dd0cc2)) (q (w 0x8aa15fc187153e 0x16945ec81370c2a 0x28d454883f707f6 0xa5209bc0af19c2) (w 0xfcc51a838d07f6 0xbee1fb8a34852b 0x4dc476870f0529 0xafc6f8833b11ba)))) (q (q (q (w 0x2a7c478809511e6 0x7d4027830d030e 0x3cb40d989ec826f 0x28d4472838d07f6) (w 0xbec4bb85c90362 0x4dc47385bf0e22 0xc3419d88dd07e6 0x7d4479818d0586)) (q (w 0x61c54f88f1012a 0x104473404f809e 0x4de03988e4812b 0xc2a0c3c7a7115d) (w 0x23720c6cad9071a 0x4fc09d41b18d26 0x4fe2bb86b68277 0x11ba0fac71d0e0d))) (q (q (w 0x1c4426a42958e1e 0xb0e03d889e857f 0x1b1a17dc6692061 0xcf4601433585c6) (w 0xdae3878c8a86b3 0x2d8a237c39b1719 0x198c7bd44778d56 0xfbe14283ee8977)) (q (w 0x3e8226ac7110615 0x196401845378012 0x16160ce835a8063 0x380a26bc45109ad) (w 0x197c20d458b8372 0x165e3018c628837 0x2372160c2c111b9 0x72446e42c5858a)))))))) (q (q (q (q (q (q (q (w 0x71e0e388dc8393 0x237215ac2b511b9 0x1a2c46e42cd859a 0x16d634388dc8b53) (w 0x23722e2c67511b9 0x19ec46e46218d1a 0x19a634088dc8cab 0x23721a0c34111b9)) (q (w 0xb4446e467590be 0xae615c88dc85a3 0x2372043c08711b9 0x23446e408b8116) (w 0x20604088dc811b 0x237203ec07d11b9 0x1e446e407180e2 0x7360e688dc80f3))) (q (q (w 0x23721a3c34711b9 0x7f446e433b8676 0x7fe0ff88dc83fb 0x2372100c20111b9) (w 0x81446e4207840e 0x72e0e588dc840b 0x23720e8c1d111b9 0x8c446e4085810a)) (q (w 0x8fe11f88dc8463 0x2372101c20311b9 0xd5446e435386a6 0x91612288dc86ab) (w 0x2372121c24311b9 0x91c46e424b8496 0x83e10a820e848f 0x77a108c2150421)))) (q (q (q (w 0x8541b341df842a 0x24610a809086cf 0x100210ac21506c5 0x2e42016c403005a) (w 0x9ec4ea436385ba 0xe8c2db823884f7 0x19ee34b83748b6f 0x1a0638786730c51)) (q (w 0x1262343c6c30495 0x434a345c577011a 0x21ec497468d8d56 0x23ca348c935125a) (w 0x28f486d46938e3e 0x7cc31f4695833e 0x13e424441f3851e 0x18fe65382ba851f))) (q (q (w 0x2ec2356c299041d 0x1a0235bc2e3067a 0x31cc01746bb8b6a 0x6f406783a101fe) (w 0x269c61d8a8d15b2 0x2b62067cce1083a 0x1b1620e89a705ee 0x2d6c7a180331e95)) (q (w 0x19c0dd8af105f6 0x89c52e8fb48067 0x38486f42fb8456 0x30fa363ce3301e2) (w 0xa2c2d946c99852 0x16ce18c831d05ba 0x17ec2648fc70d81 0x32ec5488b0a8da3))))) (q (q (q (q (w 0x1be62cb90e08ddb 0x221a382c6d10bed 0x33ac018851f1f4a 0x5b2383ce610896) (w 0x2a1c7719019099e 0x35c41ec8d431c56 0x16ca267c7350ba2 0x1cd41e483fd1536)) (q (w 0x112c0788eaa8b67 0x431c0064719806e 0x7600e823f0e7f 0x8fe1a380810e7d) (w 0x922343c3410d0d 0x31d239fc347011a 0x72451e47478a1e 0x7261a082491bb6))) (q (q (w 0x1d5e39283471df5 0x1d96030877b126d 0x9723b3c2c50b61 0x2323b6c2c50572) (w 0x1dc60a6814b042a 0xfae003858307d5 0x126e04681b10935 0x1dde10283411671)) (q (w 0x1a7e34f84370c4d 0xe606380390185 0x43c572863915f1 0x20474740c38dbe) (w 0x18e608d8fe6818f 0x3e240a9801f1431 0x15fc1a181ad19b6 0xf043808b2c8f0b)))) (q (q (q (w 0x3ca4082832d0666 0x323cbc723040a 0x70a3d1ce3700ea 0x1f543f48f43002e) (w 0x1f560cf8d028f7b 0x406a3ecc07509a1 0x1c942928d291ab6 0x1fd64f48d448fc3)) (q (w 0x1fd467885bb0521 0x27e40bc42919962 0x4192411c38d0736 0xf9c10848298736) (w 0x366c17590c713c2 0x20c0468077001a 0x372418c123029e 0x3a6410840dd82b6))) (q (q (w 0x21403c800c82b7 0x170c21b853c9067 0x1f8609187e0886f 0x3182422c3c11909) (w 0x308a42bcb0d0dfe 0x2fcc35386e11832 0x53a370c1ed0f76 0x130406048598102)) (q (w 0xb44125849d0086 0x10e28584a70362 0x2c12260c2d10b61 0x7462e2860703a2) (w 0x134242fc43d0c89 0x42a2268c3431a16 0x3abc29f853d1ee2 0x273c3ec453d9b7a)))))) (q (q (q (q (q (w 0x21de36185b08fb3 0x722440c2050d0d 0xad40f0825d05d2 0x81412582490582) (w 0xfac7f441c98cd2 0x81450041e18362 0xb061a38123161a 0x3da21f5c43d1211)) (q (w 0x3cac62748858516 0x22762708f309123 0xc0a44fc6731645 0x14b44ec48a5839a) (w 0x234e00f8644918b 0x8ca46ec205047d 0xc2246fc711067a 0xd4c50f82e70ce6))) (q (q (w 0xa6410848f58e22 0xbac09290c70662 0xa6603989408423 0x9222d4c5a9113d) (w 0x92a44fc5b116e6 0x14c619683330a62 0xba419681fd04b9 0x782174ca6f13e6)) (q (w 0x19cc58a41e1811a 0x81432a824a91f3 0x23fe3338a5291f7 0x13362a884cd0a9d) (w 0x3912481c82b0855 0x30f431449059506 0x393c303866f03c6 0x78c0f6880e8c53)))) (q (q (q (w 0x8142e2907c901f 0x14c629882489227 0x258e1978f1d0489 0x103203ec07d0981) (w 0x3984853440d8796 0x33347c38d0c92f3 0x180c58d875d133e 0x6fc30c475d8e6a)) (q (w 0x174480546198d36 0x26fc32f829892f7 0x7f419a429992c2 0x1a1a19ac3b11fe6) (w 0xec603c81b10406 0xf412e81c70b61 0x2274761497f83fe 0x51411f800d15da))) (q (q (w 0x1df20a2c0750102 0x2b1211fc6550402 0x19cc313477d83da 0x36cc01846278b6a) (w 0x912018cb6f133e 0x31c3d1489d92fe 0x15fc0d686390686 0x72c3508eb2818f)) (q (w 0x1a86040800c835b 0x25fe17587a380ea 0x285a4c1c11b0701 0x262619d8203024e) (w 0xf4c49f81f712ad 0x4124497498f800a 0x248400289229327 0x10be1e9842e9333))))) (q (q (q (q (w 0x16c24cfc1c71439 0x16d433982d1010e 0x249a4d7c927112a 0x1c120fbc1f707a6) (w 0x287446a49b98736 0x155c0e7853b038e 0x155e38e8353135e 0x20342ab841d18a9)) (q (w 0x67471b455786a6 0x163c4cc89b5010e 0x239440685571136 0x1b441c683a1114a) (w 0x1c9c4dc83530bee 0x2c9c4d74557800a 0x7de0fb891e8b1f 0x302c0e187d710e9))) (q (q (w 0xf4c07e837715b2 0xba412f839b161e 0x7dc4c783470246 0x18f42c788e48387) (w 0x155c0c981c306a6 0x7de1a388f88387 0x7dc2abc6571565 0x70e0e18f0f07b6)) (q (w 0x10ba0fbcb2711c9 0x70e00281c3025e 0xdac1818415191d 0x23b41b5c5b50ce6) (w 0x1054313458f86a6 0x7dc2c746278d2e 0x2c9c4ab41f786a6 0x70e0e181f68b1f)))) (q (q (q (w 0x3c3c559835306d5 0x26e20e1c1c30cae 0x18f60e181f7861a 0x2f6465d8627124d) (w 0x42640028b0b1876 0x21d62fd85f70992 0x21d419d853b04f9 0x17dc368838d0eaa)) (q (w 0x13c457427d91ca 0x9f613e88758322 0x213c20a86010d01 0x189c45d4681996e) (w 0x2c2c61d8bd91976 0x3f541504627800a 0x426400286270c6e 0x17ec2fb84c91a76))) (q (q (w 0x3cc37c90948543 0x2c2c5ec8cbb01c6 0xa844a288b30c4f 0x34ec2fd85f70992) (w 0x9f418680052132 0x9f60e1863d0eaa 0x23e2150c5571e1d 0x18de78785578676)) (q (w 0xdd40c6847f0699 0xaa4140831705aa 0x39b43f983c70806 0x426469d85fb0992) (w 0x40040c6cc590bee 0x19cc387863707b6 0x9f47878f030542 0x33644ce41c38386))))))) (q (q (q (q (q (w 0x3f1c1e189d10bee 0xe6c6e7872d1966 0x421c00b82d719c6 0x1a842d8427d8cbe) (w 0x287464382b9113a 0xd4c387843f0b6a 0x70c47342818ce6 0x20247e987bc8387)) (q (w 0x3f1c14182b10fee 0xe6c7b28a850e5a 0x70c47142a18322 0xaa619d836a8387) (w 0xbcc4e88f4917fd 0xe6c39684010786 0x70c475434da10e 0x11c47508c4c8387))) (q (q (w 0x12ac25487410a56 0x19dc18e436b8e3a 0x1dcc0e143db8262 0x12a605788e88387) (w 0x249a0e1c7750385 0x6c4295c3d31566 0x20c231bc1c3123a 0x70c2bb8637068e)) (q (w 0x18f62b0800c8c6f 0x19de0978547085d 0x2ffc08289c30ee1 0x381c1c980e901fa) (w 0x1c9c33b893721ce 0xb5c187857708ea 0x1a8607d88c28cef 0x18de31b81c30cee)))) (q (q (q (w 0x18dc47581f711c5 0x1ce454b41f78ee6 0x43042008283176e 0x18de1cd81910e5a) (w 0x23a20fbc1f711cd 0x221c24b4677800a 0x25cc25a8a5a892f 0x146476e8f37161e)) (q (w 0x196423a80fd11d2 0xf4c55989668fef 0x6c433b88eb0fee 0x38fa3fbc1f70386) (w 0x16240d0808d068e 0x7dc25487f68b13 0x1a6458741f791c6 0x7de0fb88e68fef))) (q (q (w 0x421c16b8e070f61 0x22760e6800c8f63 0xd4c090811d113e 0xd4c4b9c14f12cf) (w 0x189a4c7c08d0aee 0x17dc26480931a76 0x263c45781870322 0x61e0028475124a)) (q (w 0x189e19d85771061 0x165c07980e321bd 0xaa445488ed19a6 0x71c3b342a9809e) (w 0x61c31382a88ecf 0x7dc0e187550362 0x263a0c3c8e311de 0xaa60d888a9061e))))) (w 0x2c2c5ec80190941 0x17dc84c8d3b0992 0x1d5415481910f4e 0x154c00508ea)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,66527433515093),(10,11953868503918762827785),(14,64986515060305552884154408),(19,12953264180),(22,2398355982997856133142),(23,257515709381282297887949258770),(24,2555883222985489329609869976092716),(25,2109620684732561118406169568886788),(28,7674638256168252833927),(32,123709488275657),(33,65289558329584886253420584),(34,126457260597391),(39,100609676443681),(42,3837138962656105013255),(46,3837377657284981891077),(48,2040039),(52,2109625640724954896890133483814928),(53,653661659850430338636724617220),(56,79723788034088),(57,15369674953),(58,84121834545192),(60,110510113611816),(62,8560118002702353473576),(63,65289853509024612403519621),(64,84121834528808),(66,110510113595432),(67,84122371432488),(69,110510650499112),(70,110511187370024),(71,7932969247040047595572),(72,7379382251952721133609),(73,5704917069),(74,123709488177236),(78,14647106630235101306905),(79,3557064733),(80,12483698833),(81,16624685559240341772713988),(83,4021840617514677665836),(84,932347388990988431),(85,62871743399174749788635270),(87,123703179010133),(91,3689691127350883926025),(92,722988418703555085364703068164),(93,140203168415808),(95,126459139006569),(97,3800475183379724541977),(99,8301994206005082398760),(103,2109620691987296771851842283184152),(104,1270064574820999191),(106,2576165632285802564832705764335638),(107,69823915677937673894011027),(108,127008962437172),(109,38387453461827544915828780),(110,945858736622321811),(137,391843407506776071),(138,3837314620635906121735),(148,38387859348748908074704921),(149,963855542610223238),(154,38387232145945103310594118),(155,15369674824),(157,7859002109165579575348),(159,7933032307332046069895),(161,74357129229057803179991193),(162,569517405213601089508321861672),(173,69521425955105633276846121),(175,2576106206026424949662243428335640),(178,572017632325853206),(179,1026904284635766837),(182,1416248422427171174350860178514279040777830425),(187,544753163966507772854311977013),(189,136902620020800),(195,347126234108028178579007506808163495493672),(196,53331481567249),(198,40544780446612567971987058151743979552),(203,136354542051413),(204,6328060360181115262208229231664379880652867770237225066086404),(209,106113677893648),(210,68010268680586249578455185),(211,88520954478620),(212,35893517131683446139917663330385297462),(214,1040457422299570216),(216,15638011944),(224,1843320),(225,9408875422067821846568),(227,95118829191208),(228,4685801179857093708947682840977448),(229,125905692565544),(230,90718635196456),(231,9076766458802043297844),(232,1040457422299242536),(233,869295341517209652),(234,125905692565556),(235,4685909891719132250141),(236,125905155432500),(237,8302034749398053027997),(238,14646994047942407692292),(239,1026915284114505769),(240,4665489063622246049469377786617896),(248,1298227737636726419469286296985607),(249,3837386691972967079983),(250,9408875425917187055816),(251,77077507457575198520680488),(252,17531453764976303055118361),(253,222855504012178968679329153063),(254,100617059360808),(255,96218475716648),(256,127005338427432),(257,100616522227752),(258,127005875298344),(259,127004801294376),(261,609136625549358421578225959044),(262,4464440867097980248089),(263,819750800901324841),(264,609136020495963651069638131753),(266,9150449853405432553513),(270,7859236316688711655569),(274,9224227824150619832372),(278,572010484225024017),(279,436900845800923153),(280,91820295004200),(281,76775866442592694123544628),(282,833265998501306502),(283,69822679785517),(284,8523710524),(285,572012134767771721),(286,67075779764269),(287,1108012517094187048),(288,216195324652355589),(289,6789194543930004275240),(290,8560118009300832780328),(291,8560081975006121230376),(292,8560118003803140194344),(293,8560118009300832550952),(294,549505681905721421),(298,220455974060076),(301,3209994707843976339481),(306,67074571878445),(308,2555742085427971398002517810921476),(316,1144039663906390076),(317,9076829514694921470004),(318,2454426607009089552687981612302368),(320,1031410636598706216),(324,572013781216280623),(327,3837359656632313847816),(328,77077101647232625978974365),(330,8449478081654073696308),(331,8412616118700220260404),(332,8486511197329034125408),(334,270246217769164845),(336,2109625643747121835944220213583888),(340,23295247223335331140362762015574007683581408084008),(342,4685909891720541552693),(346,106114751782952),(347,2089056),(348,11879702568),(349,13503588686185123004494),(350,123155772473377),(351,8117540287062052216884),(352,8523364146486898270248),(353,7231862353554964619397),(354,11879686184),(355,138001327259700),(356,609133602643964089856338354214),(358,106114751537192),(359,544992185599828009),(360,11879456808),(368,2089024),(369,12282388532),(370,12550823988),(371,12013690932),(372,9408668240540165390376),(375,7674552683927042113669),(376,15052993576341969928236),(377,1819489987813892140),(381,257522055909748839321293684744),(382,101716839407668),(383,391851654649405462),(384,103916265316404),(385,103366442385460),(386,9002857885867223318580),(387,1098981675520901172),(388,1098979476094877748),(389,1098981675118133300),(390,123155503390753),(392,4685909891720541708343),(399,387356301359243317),(400,1044961022799355956),(401,8560329705974398378119),(402,1032256),(403,1040457423105220809),(404,3837359663229853835334),(406,855785096552431766),(410,9076667382909312073768),(412,2361467000100808409132),(413,101717106917416),(414,101717107744820),(415,69823436044574059461533828),(416,106115288719400),(418,828750302635163671),(419,101717107744808),(420,30226466282644251840389124),(421,314462462050477852448094683161),(422,2454426597337018858932851395674116),(423,9187586560124268249128),(424,35738289020960),(425,101715093651496),(426,136901613223976),(427,136901614051380),(428,9076829513045654052916),(429,7969714099905612628113),(430,1044961020786016316),(431,2140070039669958844441),(432,105565935550637),(433,1416262035217067225583749366279567945563971608),(434,9150449853405433364533),(435,9150449853405433364521),(436,2576165632286798846660666022502446),(437,347126234067475740888566110143266027667590),(439,34088551882759),(440,4021840617514879008812),(442,884787),(443,4026966052),(444,55617340012335922936791142),(446,8523364137141049639047),(447,38083524775852071021019158),(448,74357940782199960312660020),(450,4021840605968463151148),(451,9003024536647970824339),(452,53332421566486),(453,628942456993733378521336307797),(462,292758717542432797),(469,76775940166527386445865045),(470,106115557081245),(471,103916399468596),(472,905329640255578152),(473,106115556941876),(474,3219781),(475,103915459944500),(476,15100534837),(477,32945590051500394952376348),(479,1751935993403334700),(482,314463973687462303788863660064),(489,55531041988661),(491,106115690905654),(492,69825498636350),(493,255041340054112651657076809753),(494,8523364146484884848772),(495,88519209656407),(496,16712015912),(497,13503588675189469765710),(501,8449577176787116400692),(503,572014334193311791),(504,1121514518138265747),(510,572024230267854903),(515,7416460413525533196328),(516,85771571437601),(517,77077544414117043620905126),(518,69825901109295),(519,999917328065290387),(520,572024226576769071),(525,314473344080171035315707240492),(530,237713202851774116047855476780),(531,631424986976031819071848169606),(535,25995041360971273785901080),(536,8254824493),(539,1031443076219510941),(540,8043753310768690602117),(541,69219305198682468769243342),(543,1098979475155214388),(547,3837359664329499680776),(556,11053765909917265863006104869530280946202715783208),(565,69822218027972258880102425),(567,1098979476094066749),(569,1099005318040232005),(571,4685941425715099918383),(582,589330793846625478553500041268),(583,8117526774615044055092),(584,247615211824333216371779895321),(585,117659958190103),(587,67797240162553825734348855743223496750),(589,7969930299079226761256),(594,224306412503116),(596,123709420413013),(603,30830006724629745713348627),(604,8485894127209840713753),(605,3800452665382795665449),(607,7951016556957226502676187510800430),(608,8560118002702353498152),(609,105565801275548),(611,7248191517),(613,8523489359),(614,47834259382294),(615,4685932415216370769945),(616,7969961819877565210759),(618,959370086669647924),(619,69825901289551),(620,1121522215726686392),(623,7637744768020833730696),(625,609138438975003871652071530521),(629,1148545463831027751),(637,572010484828921908),(638,77077581330136376671658009),(640,534852666298923245296348700805),(644,164712784304815400009048508664720407101444),(648,4464440855001540378631),(650,8523472967),(657,14757823148216879308818),(659,17281992423875962987930555386316767248),(661,8560108952067020079157),(663,51683154108442),(664,609136623815170812868958421032),(667,8117549285463603519621),(668,8412616101108034379800),(669,1031427681042202664),(670,5152286703870708534383358827364489),(673,990909030104334388),(674,34088551882774),(676,572014332448677958),(682,1548415),(683,125906362728488),(686,999917878962077846),(688,9076770979995400216723),(689,17282053276055325211179728296827092996),(696,4095636603756207259692),(701,1751930493294796804),(702,2287643987311497232388),(704,1819524072674353205),(706,7969700589106730516625),(707,3579060193707361107997),(708,8301940157310250983464),(709,215419098289421144135301373970),(711,564565342234429589979579097140),(712,53332153073743),(713,88520953921552),(715,4464575992126815543303),(718,35738289135648),(719,125352446599209),(722,4685905389770248912958),(723,2576168107864461350941290377101356),(724,9187509990130280988712),(725,628947897159993720095716720790),(726,631425288691045456954275774638),(728,8560118009300698333224),(729,4685932417413917630486),(730,15638241320),(731,4685941398223551012872),(732,123709890871453),(734,1824027674583597088),(736,8523210791),(738,128108608659496),(748,77078097897519442973646900),(750,105785658232685275244003406),(756,1008892088639037473),(757,140197933613080),(762,8032641370782863016205591272554502),(766,9261310487120478986302),(770,3099219652964190969862),(775,468430992672219143),(776,207992666979528472166406488087),(779,1071983719337238694),(780,468429893160837165),(782,7859218300090709098629),(783,25389729855899471700000792),(784,128108474212392),(785,302087595867438983389668294700),(787,77076954005708445678207016),(788,631423173033967626705810300936),(789,869295894159401012),(790,314455812589526081664652034054),(792,4685945929314257789010),(793,123154966519841),(795,4649016391476414160921),(796,7969862735186661417107),(798,74356907868122318575288452),(799,1002842053219675251196144762956),(801,3837386676580475330592),(802,1098997070764351684),(803,17046183989),(804,292768064330965033),(805,6383294111765681545268),(807,1071984270166769830),(809,495452590638030889),(810,15638257704),(820,128108608430120),(824,7933059319581545537686),(825,125905154768936),(826,106115287646248),(827,117655865196629),(829,1941555),(830,833201118925619224),(831,38386863166017186210226220),(832,38552256807084458136975837354820698144),(835,8560158545545769582632),(837,70125630542932577147363368),(838,4686022491058282971183),(839,9187586568370605596856),(840,7084238830028674629696),(841,16577388670),(842,477900472504160119234267160729),(847,1044961021927202980),(848,10469679157),(849,8412152194060115058713),(850,71939646583255715068379311),(854,860287595594170409),(859,959370087005102132),(861,1031448572635545640),(864,3579073717151432409120),(865,12953460776),(866,468429892288585781),(867,26296534892063838561370137),(868,38387896039554180803002384),(869,35738087776288),(870,65289927318511757613383732),(871,572017630178107414),(872,436901395019825184),(873,8596975459853730431112),(874,436896997912944672),(880,5172633486054134205238603736866857),(883,2080957),(886,486440992330334284),(888,3837251565841264443409),(892,2454429084703589870525956644552708),(898,53330676514848),(899,20937795360220643530174656215439843332),(900,7637659195779623010437),(901,116556353568855),(903,16443547700),(904,16443416628),(906,38387859348748909282779161),(908,1764750396223819852622602906574866),(916,1026930671908069381),(917,8187912261),(918,35737685041184),(919,486445941139087401),(927,70125113953016125653721128),(930,224854490456110),(931,8560329705424642711688),(932,1022374296796299300),(934,8523364153085175996551),(936,391858251249393671),(939,7932924208294592192552),(941,314467601165960484968708276296),(942,314468205850280762412575965228),(945,3837314625581896466439),(946,16710942784),(947,8560118007649551155240),(950,12483698728),(952,5030572432558192354520198617940021),(955,9408879915220948369448),(958,4058752127206357917737),(961,213856219611140),(962,8301994206005082431641),(963,216055242866692),(964,454899300049502253),(965,218254266122244),(966,8412152194057900466201),(967,213858904293420),(968,222652312633348),(969,1842020082055045173),(970,224851335888900),(971,69822255308792517060386856),(973,631423777755140872551546732710),(974,3252489),(975,1843264),(976,58034047723711092918509592),(977,84122438541352),(978,73752740119740881854677148),(979,53331683188761),(981,3099287206958198734852),(982,3252501),(983,617050328453922884),(984,2028456387321843234926471734853656),(985,3350805),(986,1581182),(988,3252503),(989,4058752127206894788649),(990,14499591231038590124072),(991,3350807),(994,3318043),(995,3350811),(1000,3318049),(1002,7969961819877565243545),(1003,3252517),(1004,7969961819875551797288),(1006,3350821),(1007,106113342095388),(1008,4665489063924477499872734055162009),(1009,3252519),(1010,119989097514885949906165778),(1011,36573585103552733375815705),(1012,216057927548972),(1013,14646976032994075500562),(1014,217707194990636),(1015,680100174420918345),(1016,222105241501740),(1017,224854020571180),(1018,7969952819826344042629),(1019,55530505117749),(1020,1480737233094692327419541605974025),(1021,3285297),(1023,468429892288651341),(1024,7248289851),(1025,9408947490108965724326),(1026,10470228053),(1027,213861052039244),(1028,216060075294796),(1029,486445391383175204),(1030,53331213426705),(1031,77077470618077465642606631),(1033,2662693),(1034,106115288719412),(1035,18438148129684525821345796),(1036,3187007),(1041,66496713050082211105579061),(1042,53331481591825),(1044,55529699713065),(1045,3252549),(1046,3318085),(1049,110510717607976),(1050,3252551),(1051,3285319),(1052,3318087),(1054,222657145061452),(1055,14647120165776485146642),(1056,217709342736460),(1057,218259904036963),(1058,1148555359436914751),(1059,216060880781411),(1060,69823350923296),(1061,2028401911310838193864330094723078),(1062,1819489987478298665),(1063,3837386691975785865248),(1064,3318097),(1065,75566940564456010818404530),(1066,9150598488138068787264),(1067,9408879927316784275609),(1068,7969822186296669413416),(1069,311992325771687482215172071449),(1070,10847144930335655264275),(1071,9003042551046614982789),(1072,3318111),(1073,3173222820734921252888),(1075,3285359),(1076,8449581680389629706300),(1077,3837377668281373466665),(1078,2080876),(1079,1026930674324283433),(1082,5608247083309310836769),(1083,8560158546095391178792),(1085,125908377215129),(1088,8560329687830308651048),(1089,1013428127953821748),(1090,33551454891329966674599942),(1092,14227513369),(1093,1008892088639291477),(1094,990910679573217332),(1095,5756068777312087449624),(1096,35893516918730857462395918892006711334),(1102,743174211857973288),(1103,574473698252265853157117050920),(1106,846777893941313576),(1109,1148548762098712766),(1110,3837170492802037260324),(1122,968389931851899012),(1123,1121523864994226360),(1129,9002984003701568512133),(1132,1098979475154436147),(1134,69823399006939383589814312),(1135,76775866302980553905979444),(1146,65289853472969423682175016),(1147,819738700769837109),(1148,1031425482018947112),(1149,8523224525002375233576),(1150,103915527053364),(1151,4464566958540355608614),(1152,136901479923764),(1153,14647165200672710238212),(1154,9408911456361258533036),(1155,972894631594852404),(1156,968391031027605556),(1157,135802304004148),(1158,38386567995586860485615640),(1159,3320765255823653019654),(1160,73751559406505379969073204),(1161,1040457421293019176),(1162,73751411801016595033145396),(1163,224853684854790),(1164,1098979476094951476),(1165,9408839381174766108724),(1201,4990047223805073543605530114949160),(1203,4706088545451736921545129555558440),(1208,463922444504809545),(1209,38552277366826483721718036069551079464),(1210,9408668240540165390388),(1211,8523595838),(1212,14647178713120658104329),(1213,4685936918815997894663),(1214,7248453700),(1215,824257148368265256),(1216,123708480487488),(1217,609140250887782074881512988724),(1218,6715317457704769298486),(1219,9408879927867479834831),(1220,968374534258720808),(1221,463922444504735766),(1222,1071984270166614182),(1224,67624126308374),(1225,7896161332229927927872),(1226,9408839395470833500310),(1227,12885942325),(1228,7896161326732369788982),(1229,73752887684684622135976068),(1230,3320765255823988736044),(1231,6789185540578569781288),(1232,977347095474798616),(1233,69521167687169556727668870),(1234,106113677860960),(1235,468429892288585764),(1236,8006751703236677795904),(1237,833201119059836952),(1238,604180027954728311956192665652),(1240,1031425481684066356),(1241,1022420481855488052),(1243,6778486829),(1245,124806919127092),(1246,144128933447737351),(1247,8486529217774857560160),(1248,106113677860892),(1249,88521223381056),(1250,8523096093),(1252,17593863946245),(1253,3172948079714691497988),(1254,38386973832958183658029081),(1255,106115288473640),(1256,247607655226182268162763169796),(1257,9408965499556988379308),(1259,1098981675520647220),(1260,968384434159108228),(1263,990910129816936500),(1265,9408969986663806894132),(1266,7896039713597162946600),(1267,35737685082148),(1268,121510330744989),(1269,468430990793498671),(1272,972894631259349149),(1273,140200551833772),(1274,1013398437112578076),(1278,8301994186211859808392),(1279,69825498669118),(1281,970576426671532297112518983686),(1282,571992890495377430),(1284,9002993011450579665102),(1285,491571),(1286,483381),(1287,7121271971551084798046),(1288,118207768879236),(1289,7969862735736215904392),(1290,84122774044758),(1292,100615582834820),(1294,828757999954927668),(1295,8412688192242478899252),(1296,8187715613),(1297,9002984002601856123037),(1298,328785314934104086),(1299,74357940935342691024519315),(1300,8043753310768690962589),(1301,7674624745370176069774),(1302,1008892088639291445),(1303,7969898751338826875025),(1305,4058752127208035762198),(1306,1040444),(1307,56826302392136588614729780),(1308,571992890495336480),(1309,571992890495352870),(1310,106115691372716),(1312,4095636601008770613294),(1313,8523358261),(1315,631423777164660360175984369734),(1316,8560262144832491298952),(1317,463918594066161671),(1319,117657945956485),(1322,4095636594410358423596),(1324,32989040255012),(1325,30226466255621554296102916),(1327,3136221242348020244519),(1328,572010484829143110),(1329,802216581217963555740656402436),(1330,34088551882790),(1331,463926291520200745),(1333,631419546256333135841051639974),(1334,609140252326772244314829594757),(1335,9408668240540568223894),(1336,4706091023448653364388929567383605),(1337,1098998720098902173),(1338,1121499673254895668),(1339,51682885673030),(1340,571992890495377446),(1341,7859141735599918260276),(1342,16712114228),(1343,8412616123095850721344),(1344,4685932415214894374937),(1345,140204578291884),(1346,35737685065760),(1348,83015275585544),(1349,3726571094801937383432),(1350,55531042127945),(1351,14026547232),(1352,1040492),(1353,1941626),(1354,9003056068993060470906),(1355,8187813941),(1357,67076987822125),(1358,9003056068993060470869),(1359,136901614297140),(1361,9002898420463295316020),(1362,4685936918815998386249),(1363,74356280539203979342659716),(1365,74357940935341591244529842),(1366,3837251556495415623705),(1367,968358592548855860),(1368,1581152),(1369,1044961013336121397),(1371,8523595823),(1373,8412616117598292582454),(1374,2039872),(1375,2056300),(1376,10201243701),(1377,135802035404852),(1379,57181383303245),(1380,3800421132488487018521),(1383,959351393092788276),(1384,27203967239142594794635270),(1385,999917329071923353),(1387,679996),(1388,5704810556),(1391,968391031362986036),(1393,53332622417945),(1394,391858252256043033),(1395,70126220757660545743331415),(1396,224855832338438),(1398,972895730301067411),(1399,391859901523484697),(1401,14966071328),(1402,328793011515498503),(1403,38387896237737305700835372),(1404,30240126844950),(1406,968374535333134468),(1407,8597146621932096512134),(1408,117112149426308),(1409,75566940623001156706558099),(1410,8560320698775009263749),(1411,69825498636320),(1412,8523260544995784310824),(1413,4649007398023202455628),(1415,7248289845),(1416,436884902009708561),(1417,864776894657568821),(1419,1121523864993734708),(1420,9187586561773535436852),(1422,3837386689776091471910),(1423,8560302678878136598664),(1424,571992890495336477),(1426,7969822193993922060423),(1427,6788946810211068878900),(1429,7969898764533436194949),(1431,12818833502),(1435,896273507364388902),(1437,9076811516241478590614),(1439,1035937873579024425),(1441,463918595878494230),(1443,9076622339214444511284),(1444,9408947490108965699750),(1445,1031424930250530868),(1447,1040455773166575782),(1449,3837359656632179826705),(1451,4058752127208035786790),(1452,959370087072161844),(1453,3726571094802407170056),(1455,27203708975713965157310508),(1459,117659959222405),(1461,8560320698774203703348),(1462,8117414159882596360325),(1463,544992186539229222),(1464,463926292795432998),(1468,1108012517295775942),(1471,8523726910),(1472,819740898450972726),(1473,1035913683047817277),(1474,900805692213436477),(1475,3209981195394148917252),(1479,292763116058705949),(1480,1416262035217067225583749476978046786330763288),(1481,32946549349750620708782124),(1482,2109620692289712716710386317246500),(1483,14647106647829904506884),(1484,38387158331941711673212932),(1486,824242854582960260),(1487,1071983720276877513),(1488,9371972920119112179817),(1489,125357748330601),(1490,8412616117600708796470),(1491,8560320691626237272116),(1492,7047444454062500708488),(1494,59380608049188),(1498,31131979875570177766735876),(1499,4648863265240792809516),(1500,990910679572701236),(1501,9408879931166014644374),(1502,1787959290313760772),(1503,7121271971551084273725),(1505,2039934),(1506,4648867771589668995111),(1508,1013430326977044532),(1509,3173083187703512612868),(1511,9408839394920943370390),(1512,314465183056012789434441646124),(1513,279253416822448153),(1514,15089819488501457166344),(1515,1783495277937418316),(1516,6107603012),(1518,232759024621528839717965201412),(1519,34088551653395),(1520,7969898751338826875013),(1521,69825498669088),(1523,4464575975085928947734),(1524,3800421132488084480022),(1525,116010826104884),(1526,3837377671030823395333),(1528,7969952807727420973108),(1529,3837386691973973729321),(1530,9408812373322977894601),(1531,69822679752751),(1532,31133160660864922755940356),(1533,8523368657785120546951),(1534,468430992873914404),(1535,255033179546553311831286497284),(1536,959372835784204340),(1538,959367336950964276),(1539,401453),(1540,968374535333232772),(1541,1639370194458026028),(1542,19345063877848428137775132),(1543,4648867771589467684908),(1544,4648867771589669011500),(1545,125357748953229),(1547,463926292258414633),(1549,491579),(1550,483357),(1551,247606143699950350403966746630),(1552,70126220901798828529885329),(1555,118209782145156),(1556,69827176046639),(1557,14160666692),(1558,5030572429837740226422768489603125),(1560,127008962355252),(1561,1144000075715485749),(1563,3320778767723590647824),(1564,279253416017141785),(1565,55531444805705),(1568,2361444477154332344336),(1569,314456114820962973672685223952),(1570,1040453574143418569),(1571,981902929958609095),(1572,9076798001594171465878),(1573,3837386676580274069545),(1575,4503229787092090940668270696914985),(1576,292764215503224854),(1579,57181383336013),(1580,532539),(1581,131407143452876),(1582,69825297129531),(1583,572014332582895624),(1584,1148544913740849353),(1586,1031445275377049796),(1587,2039904),(1588,103908211408928),(1589,571973097272557576),(1590,4464472393944773500953),(1591,572024229395554336),(1592,247720521641435143),(1596,3099287206958534279172),(1597,108312969494662),(1598,212949263467218826628199448582),(1599,14631444681),(1600,73752887684684622807498884),(1601,57177356419077),(1602,1148555359436914878),(1603,1098981124422737972),(1604,1035953266741813289),(1608,14966317118),(1609,69825297129527),(1610,105559626096665),(1612,9003024534996757225625),(1613,55529968205861),(1614,572024229395554366),(1615,896324634721984520),(1616,67294276837966923028887300281303449604),(1617,1639365244575252524),(1618,8523358237),(1619,1824027674583752780),(1620,14942434723934132338750),(1621,14646962510098753191940),(1622,436900846203641888),(1623,70126220825214540153864254),(1625,53331481927712),(1626,4685968447310448222249),(1628,9076653868809882615860),(1629,884827),(1630,574473094970082794893887996036),(1632,8560262138234951311495),(1633,574474001627545014367587459225),(1634,574473094970082798742581878982),(1636,3837386668332997222436),(1637,8523395679932774531204),(1638,8523726942),(1639,8043753304171084284040),(1641,3837386693622905561120),(1642,3837386691975651647561),(1643,468429893161033801),(1645,1013427027301343385),(1648,6778691661),(1649,463906499438460975),(1652,468430992672694351),(1653,311992023466418580665611681865),(1654,3837359658831538847752),(1660,4021840609816753848364),(1661,436900845800595473),(1662,53332622712861),(1663,468429892288618569),(1666,4990042282926429514364092131991689),(1667,7969822190145161535621),(1672,972878685320454279),(1674,30225949719762040749342724),(1679,455617247499285297356117565513),(1687,1842020078028251140),(1689,463926289976598566),(1692,53332421566496),(1693,4362444832),(1694,436896997912944662),(1697,69825498636335),(1699,1108012517094449353),(1701,3800358072196287201305),(1703,8523368657784918974599),(1708,70126220946839223790018693),(1709,9076770979996205965462),(1711,1098997070630109389),(1712,436884902143926289),(1715,1031448024223228109),(1716,9076798002144061571207),(1720,572010484829003831),(1721,69218973125751839574630450),(1722,6936718953624775114885),(1723,972883632652992648),(1727,292768064666312729),(1733,127007486189734),(1734,972865490711134217),(1735,972865490710093833),(1736,571992890830938160),(1738,571992890495352854),(1739,9076798003793396162695),(1741,1040449724912705683),(1743,7563957791726800871560),(1744,2597141),(1748,70126220906302428560302216),(1750,8187813933),(1758,139653010940109),(1761,30829748465705265861550086),(1762,8781695141206782714022),(1763,986388934245400723),(1764,100061396803607),(1765,84023517582450822507331602),(1768,423386197419933718),(1769,5167947836),(1770,1121522215726538905),(1773,8523251547150365376678),(1774,47834460635158),(1775,71939646596753318401589398),(1776,140203236565190),(1777,589329584920792348176835461254),(1782,20937592538597162213973322437239185426),(1783,79171347292193),(1787,8523259933),(1788,8187715629),(1789,7859218300091178885256),(1792,8302034750497363517593),(1794,4026900517),(1795,3557179437),(1796,391858251249369095),(1799,1099005318041018569),(1801,436900846203306001),(1803,35738288889881),(1804,70126220505415531538866201),(1805,1040457422434017446),(1806,1148544913942175945),(1808,125908511531209),(1810,1843326),(1811,631423777755100336306609701014),(1813,69826371133527),(1814,9408870893176205656088),(1816,38386715538020300755558444),(1817,391835709717291015),(1820,423386198426525721),(1822,222854899623069649558040739865),(1824,29140413947945),(1825,4464575966839121977352),(1827,572010484829118496),(1828,9408812373322910736582),(1830,1099008066954502340),(1831,140203236565158),(1832,463926290647785513),(1833,314473645905739022557040492616),(1834,3837386660635610390535),(1835,463901001746030614),(1836,423386199433338905),(1839,47833453633555),(1840,463918595274121235),(1841,121332028120386467543837097988),(1842,33539064520742),(1843,468430989786751023),(1844,495452590638293065),(1845,4538394495273078022217),(1846,1837523628783665196),(1849,51682885181459),(1852,70126220505415531740192793),(1854,47832447107091),(1855,67075914219597),(1857,70125556787483129102409863),(1859,4685761259736484134940),(1860,14315123789751604518916),(1862,423386197419933721),(1865,53331213131793),(1866,139652338819167),(1871,126451958226985),(1872,75566055071188231870718099),(1873,4685909879624235933725),(1874,38386900045993434027507756),(1875,4464566973385440542788),(1876,124809335447748),(1878,8486529194685113376822),(1879,1144037465621504206),(1881,1062976521022120100),(1882,7248191525),(1883,17531416839961858464342022),(1885,53881573171255),(1886,14905261978522136944672),(1889,999917878961954963),(1894,123314270987379752888311884),(1895,8228238769199743475852),(1898,7933005263191407771793),(1899,1918587497651042828292),(1900,1783478785128718412),(1901,490950090522583125),(1902,544985588530061384),(1904,9371981942711529709673),(1905,67076719624269),(1906,8486529178192438960152),(1907,990909029500002437),(1908,391847256133115929),(1911,963883583378350217),(1912,807160482324201356930176049158),(1915,9076870068535266394247),(1916,30830929165428868883472390),(1918,77078282337941882249027756),(1919,463904850171043881),(1920,8412417925680926089244),(1923,4685972942113311342617),(1926,51682885427219),(1928,14942322109752514502662),(1929,391851654649405465),(1930,8486403079601895841820),(1932,38387232159450402621153321),(1934,12819341489),(1936,31131795439656287464644612),(1937,436884902143983641),(1938,38387232159441056772317225),(1939,25993934493259411985842180),(1943,423386197420032007),(1944,1035941177416278183),(1945,4058752127208505663561),(1946,69825498636368),(1947,5839167556),(1949,454896551270432809),(1950,255033179546553315131432206361),(1953,3959857188),(1954,572024229798355023),(1955,30226244885681618611650564),(1958,572013783632502857),(1959,3837377684775725506565),(1960,1031444175731146949),(1961,4464575992130506661895),(1962,1967609158813304191036120960868356),(1963,3837283095438514528281),(1964,17531453724441157293981700),(1965,38387933077173461364097068),(1966,3837283095438514462745),(1967,7248240693),(1970,436884902144024601),(1972,30829748429675369062522886),(1973,564563529583925776382690467982),(1974,1819524072808636460),(1975,67076048461901),(1976,990910679572619397),(1977,8523409194030192042134),(1982,240189082819664412155060797484),(1983,15052980061144839979040),(1984,1787976884513071108),(1986,85233956165701477781962770),(1990,218258762801158),(1991,69825095983126),(1992,807168341448865030987638505513),(1993,2619671861042153185284),(1994,3099179118368118587396),(1995,314470321470447071964445335577),(1996,468412297619251205),(1997,302088200883787143912926838834),(1998,571987392802971689),(1999,14499388562457818710020),(2001,454896551404675113),(2002,123616465476733266517180420),(2003,1026877343580725289),(2004,468430991934496847),(2006,900799096821628960),(2007,8781695140107338227888),(2008,1035927981531652233),(2009,74356059178275094828253334),(2011,454917443333464069),(2013,57177826205701),(2015,463922444773285961),(2016,3800421132487614603289),(2017,950316152532951113),(2019,745532),(2020,1148544912062988454),(2022,8486204919017993150497),(2023,571992889958408224),(2024,85768417058849),(2029,70125556787483128968192145),(2034,9408695262138332397718),(2036,7969822202789545181316),(2037,802216581217963559589350285382),(2040,243207575561093124),(2042,109959283810407),(2043,8412616123098266935360),(2044,8486403099393105141824),(2045,117112150016204),(2046,9371981927318366920809),(2047,8486403077402872586264),(2049,1463717709329129476),(2051,74355948493304302285168775),(2052,468414498118631429),(2054,33249297426088228964261943),(2057,257516917532217056534802350086),(2058,3578997148809330630678),(2060,69825297080375),(2063,4464607518428148318249),(2065,3837138962656239099909),(2068,40878264097695863098152565067800059912),(2075,567488191758975005),(2076,35737148137504),(2077,436884901003075609),(2078,217707664752672),(2080,110511187370000),(2081,7969822190145160937488),(2082,140203236565127),(2086,571990141984759834),(2089,1035942826683719814),(2090,1941631),(2091,222656809082886),(2096,67625804152854),(2097,216057591832582),(2098,55529364168745),(2099,127008962699471),(2102,1035932929870848134),(2104,314470320990746151607964385324),(2106,38386973864502624180953141),(2107,328784215422476295),(2108,40878264097695863098152565068404097049),(2112,121508518387858),(2114,3726490030008644608022),(2115,35737819324452),(2116,14456672959355533238530143528209760260),(2117,12396648908482947579920),(2119,9076811514592278274198),(2120,4685941425712012869679),(2122,4021840607618468773892),(2124,53332018831392),(2125,123160135065756),(2126,62871780468309880617443461),(2127,38385719337267581029810204),(2131,1787969185918369801),(2133,9076798001594171441305),(2134,9408879935014238273736),(2135,210474894029341685010047090692),(2137,4021714505177957179396),(2138,66498890031626630177816708),(2141,574474001627504458328219648134),(2142,1315106070263595045),(2143,46734747738185),(2144,436884902009765913),(2145,807168341448901064183173947460),(2146,69825498570825),(2147,968375087236694163),(2149,7674714813513627435144),(2150,8523395679932775022742),(2151,1013431426824708302),(2152,572010485298659353),(2156,1783495277937262624),(2158,8117549265122436939909),(2163,382845554772074549),(2164,1148538315999994006),(2167,12396648913430749904912),(2171,123709286195287),(2173,9371959417022582866041),(2174,8301998720048258031644),(2176,8486515701484524347494),(2177,38387490409355038364647468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749861 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22942ae88c51329 0x2342bb835312ce 0x1fcc41a84968943 0x22f43018cd3207a) (w 0x1324368838d0942 0x17dc2fd8d3b0b92 0x1d5462c800508ea 0x54224bc30f0362)) (q (w 0x2342bb835312ce 0x125c0bf830d02a3 0x125e154830f0362 0x3cc07186f911dd) (w 0x23ac15484970322 0x61e0c381f70386 0x19f4046857712e5 0x238a154c1b11162))) (q (q (w 0xc2a0c3c677030e 0x1a5c38786250e02 0x61e3b98186892f 0x14ec4b181fd11f9) (w 0xcec17186210ce6 0xd4c31389728943 0x63229dc08d0aee 0x1284418c8af061a)) (q (w 0x3b9432c86730e1e 0x195c29d88b9117a 0x7dc0e1871d030e 0x10c623849a8a77) (w 0x259c87481af0a26 0x15dc1a9862702a2 0x1b4467e4043811a 0x17a445381518742)))) (q (q (q (w 0x195c29d80431172 0x10e0fb81c3030e 0x10c45886270551 0x23aa021c1f70386) (w 0x2fc339870f031a 0x1bb2154c12f061a 0x1e9c2648b0b1db6 0x33844df81910bee)) (q (w 0x1d5447082a90c16 0x128405f453b8a8e 0x7dc0c3871d0a76 0x235a29dc0430386) (w 0x2384154865901de 0xaa42ab80be8553 0x7dc0c380430a76 0x2562021c77311c6))) (q (q (w 0xd72154c9610fce 0x255a1aecad9082a 0x20c445c453b8cb2 0x182c339870f0502) (w 0x3cdc00c85088c4f 0x14ec4ac47e79dba 0x14ee4df8ead0fce 0x3b742fb84c90921)) (q (w 0x248c0c887a70a32 0x6440c64491924a 0x2ba443285da9063 0x2bbc76e845308a2) (w 0xaa441889551cb2 0x19cc38786270922 0x11d43aa853b0c16 0x267c4ba42a982c6))))) (q (q (q (q (w 0x114619d871f168e 0x73450e82b90b61 0x114408f811b001a 0x4aa228c33b011a) (w 0x274c19782250406 0xc0c0e389f305d2 0x1724368838d058e 0x12844df84510bee)) (q (w 0x1c7c171833b009e 0x195c0fb81c30552 0xd72095c043030e 0x1db41728305071a) (w 0x19cc04683530b62 0x63445742258e1e 0x20c4445418d9172 0x8942f4818d0922))) (q (q (w 0x11d430586730e1e 0x62c382418d8cae 0x26fc29d82258742 0x2e0a0c6c475031a) (w 0x17dc36883a11e02 0x6340278557137e 0x61c0fb81c30256 0x10c25488e30086)) (q (w 0x62c69c404391ce 0xcac78e82428257 0x924025889e830f 0xb3404585b08097) (w 0x6361c684968117 0x14c2021c7750085 0x814091834711ba 0x70e2e286070646)))) (q (q (q (w 0x19a4345843507b9 0x7de70d820708c2 0x92c13789f314d5 0x19a404683470e7e) (w 0x19545594207840a 0x1d5a154c04304df 0x2b62163c205131a 0xb1c45442cd9576)) (q (w 0xaa41cd842f059a 0x151c02186550d66 0x330a154c8e301ea 0x19542bb82c79c92) (w 0x1bfc23086b30c2e 0x439c47b42e998c2 0x185c10284750736 0x10c15482e90d66))) (q (q (w 0xcae07a88b0860b 0x10c15482e9060a 0x1e8c3b688fa8553 0x377c6ed811b07ca) (w 0x1954102898d068e 0x199400243058d66 0xc1445b88b302ce 0x10c07a826f059a)) (q (w 0x381c4e842cd8736 0x146470486651096 0x439c07480fd000a 0xb3421782d7210e) (w 0xb36154839b01ea 0x14ac10383d302cd 0xe6c873865504de 0x59e02182cd08ea)))))) (q (q (q (q (q (w 0x44470387951cd9 0x14d46ee841f082e 0x2c2426282d70ea2 0x378472790ad088a) (w 0x14644968665126a 0x81c19541119262 0x59c4c98111123a 0x17d2103c0430552)) (q (w 0x20ec438866d0846 0x1d4429a87931f1a 0x14640888475040e 0x59c49989931262) (w 0x1dcc021862f0552 0x1c3c54e41118eea 0xc220b3c6070ce6 0x8fc12e820785ca))) (q (q (w 0x181c61886730e1e 0xbcc058840284df 0x13c4252883d17aa 0x59a058c4f70322) (w 0xd4c14b41678b8a 0x13bc017429782ce 0x2b6428e84590742 0x199420e8cff151a)) (q (w 0x2112154c8b31176 0xb1415c8f231506 0x32ec34b86d70546 0x13b42e484c91616) (w 0x6443d385f72132 0xb1632a86b30eaa 0x151c31782970551 0xba4454429782ce)))) (q (q (q (w 0x238c2a382c5052e 0x92a14bc0430222 0xaa632a82b90402 0xc0a14bc29711d5) (w 0x376c4f981c712c6 0x1c6c171833b040a 0x1422166c6690573 0x1f9a174cb870712)) (q (w 0x163c49f432b844a 0x107e5d2899887cb 0x19344f986eb1231 0xb8c19d82051bb6) (w 0x44438d8167083e 0x108e02186550d66 0x10c21182cd11c1 0x17ea166c2970222))) (q (q (w 0x1423f84791eaa 0x184c1d087528847 0x1ca4211894305d2 0x22da174c0051e6e) (w 0xba416283e513ca 0xcac474416782ce 0x444166816708ea 0x4464718043052e)) (q (w 0x181c06c84e31249 0x1dd408888ea82cf 0xefc3d441118ee6 0xa5e00b81010c3e) (w 0x1ec40df82c5896e 0x1f8c42e878a837f 0x78c1a28af8859b 0x44608888e685d3))))) (q (q (q (q (w 0x6fe2c381bf210d 0x144215cc6550571 0x1114370432b83de 0x1c742af855d0df6) (w 0x1fb21a2ce57020a 0xf96074878b141a 0x2382211c5d904b9 0x2db4185442f809e)) (q (w 0x24604880aa88a3 0x1b92055c2e51555 0x2e2229c2df0a3a 0x320c2bd81330fa6) (w 0x14847718bf888b3 0x153c2a9800f0db6 0x3e0828a190712 0x3e0423cd0230451))) (q (q (w 0x14443c1447f862a 0x42545db8873050e 0x316458781b51816 0x2b5c29a837707a6) (w 0x12461cd80fd01d2 0x239224bce1d124d 0x12860bf86331daa 0x12a67039095161d)) (q (w 0x124608887550921 0x125e48f84971251 0x198445e83591911 0x21bc42b88ba86b3) (w 0x199c38e835901b2 0xe7c4db43598222 0x4c24090b2896f 0x88c1148bd91976)))) (q (q (q (w 0x2edc26482871616 0x17ec69d90990bee 0x1d5462c88e1009e 0x13de24885470222) (w 0x125c1ac846b11dd 0x13dc330866b0cce 0x124408883c10a8e 0x23bc06c88ec86b3)) (q (w 0x125e74f811088d7 0x19dc330866708d5 0x1244088835911c2 0x258406c895e86b3) (w 0x23aa235c6610cce 0x9c457435986b2 0x48c65c4491923a 0xd661ac82e089ef))) (q (q (w 0x2c3c56c8e410709 0xe161cd82d707a6 0x3812284c3bf1d11 0x88c0098509073e) (w 0x2b62284ce4303da 0xbc42fd452b9946 0x14ac1fb90990bee 0xf0c1df87f310e6)) (q (w 0x393c47642f1878e 0x9ac11181e311de 0x1424178839f0ea6 0xd641e183c7070a) (w 0x3d3c0cc45098222 0x305c3018b6f1a66 0x1aa0ccc1ed0ca6 0x185407f822b0006))))))) (q (q (q (q (q (q (w 0x2b643a98fbb0316 0xe3d48799080a 0x18347cc845301fd 0x26743768bd90e6e) (w 0xfdc2fb85fb0992 0xefc3d480030742 0x315c06783c70786 0xe142a38509096e)) (q (w 0x4441ac83c3078e 0x182c1cf82f08007 0x151c001878d2182 0xd641e183c7070a) (w 0x185c47240038222 0xc6c0f188ef0d66 0x1ecc86080ff0196 0x6425a8429105e))) (q (q (w 0x2b643a9818b0dba 0xbc41cf8d3b1b5a 0xc330866b0cce 0xf1c1e18111070a) (w 0x1ae33b800386b2 0x78c4ac8e4f12ad 0x3fc065831b099a 0x296c214882f0f66)) (q (w 0x1b7436d8019096a 0x2b647e387530316 0xe7c69d8dad2182 0x1984335866705e2) (w 0xf1c001838500d6 0xe1ac81110786 0x3f401580f51395 0xbdc873406b81d2)))) (q (q (q (w 0x1ac11482210cd6 0x3a47208f5915f2 0x1ae07e82d7141a 0x1e3c3ee90bd1159) (w 0x1b7439c887310f2 0x422a178c74f0a56 0x1e0c650909900a2 0x20441d480e702d2)) (q (w 0x1f4c3ed87d710a2 0x2f141118229038a 0x303a028c2f106da 0x1b7439c8615115a) (w 0xbc63a78ad90ea6 0xefe16f80cb0635 0xfde1d48da101fd 0x1bb4585861517b1))) (q (q (w 0x5a42fb85fb0992 0x2f1411183bf07ee 0x315c3c682f106da 0x3eec03580510c16) (w 0x1940ca85fa80a3 0x10a407382f18902 0xed43c387d120ae 0x7ac1ea881b1042)) (q (w 0x12d413582230456 0x9447dd8ad90ea6 0x24c2ee426b849e 0xbc41fbc429093e) (w 0x38c1da87d110c2 0xf54134881b1042 0x8ac65d897d03d6 0x99c1d3826d0446))))) (q (q (q (q (w 0x93c1288fbb04d6 0x6dc34d8bac84cf 0x146035805104ce 0x2b643a980192129) (w 0x5a405a90ee836f 0x214440883a902d6 0x87c0e287db0fae 0x272a05ac6670cd6)) (q (w 0xdd20b4c02b0266 0x42bc18d8535212a 0x2d411083bf02d2 0x1ac5e28c0f051a) (w 0x19ac33381b706da 0x3e460640b580a2 0x794008824081f3 0x6dc1b680b501f2))) (q (q (w 0x144333866b00d6 0x209c40c83d48023 0x2b643a984b50852 0x444333866b0eaa) (w 0xed443083f680d7 0x25f41ea881b1042 0x1d54035826d1976 0x444333866b0a8e)) (q (w 0x2b62035c24f04a2 0x644be40b58032 0x4403580b504da 0x4443aa854700a2) (w 0x23ba008c00306b2 0x24c2f985c9190a 0xdd439981131a2a 0x2f1484a8e7d0e96)))) (q (q (q (w 0x19841e08755036e 0x6400286670cd6 0x44a028c1111e6e 0x15447b784570dba) (w 0x20dc7c08429099a 0x206c40f881d076a 0x144128824f07aa 0x198433586670032)) (q (w 0x23a400285191e6e 0x4443aa80030022 0xe3b988eb06b2 0x100c1ff839b085d) (w 0x1dd447180030023 0x390c0158ed680a3 0x33c472406b9f76 0x1a5c24680f991da))) (q (q (w 0x32145dd87330e96 0x41403588ef0d66 0xc3c7918fbb0afa 0x4441ff83a10736) (w 0x389a0b4c0510006 0xc743538445020a 0x1c740f6877d1896 0x269c407895e82d7)) (q (w 0x6cc18541b78446 0x1bf46308941036e 0x1acc64288ab0dd2 0xe340b4816b12c2) (w 0xc08883ff0736 0xefc6e5416980a2 0x26743df837503ca 0x33c27784a5014e)))))) (q (q (q (q (q (w 0x4140aa84a10a5e 0x17cc04d857d02ea 0x5fc0028fd11f76 0xffc1c8839b071a) (w 0x100c186812f0c66 0x12b44758155895e 0x5a42e485e70bca 0x5a602881110006)) (q (w 0x299450680e91eb1 0xb820dbc0fd02d7 0xf5c471416982d2 0x164568421f8eaa) (w 0xc008821e8443 0x4114356401182d2 0x2eec07c821f9c9e 0x62c187806b11de))) (q (q (w 0x100c1ff8f230736 0x3e608280030222 0x179c2f281550959 0x3eec2be80f90b92) (w 0x44001811102d2 0x185405b40f991d6 0x1b741ba8e7f0a6a 0xc5c11182c901ce)) (q (w 0x390c0f68c4b00d6 0x1eda035ce430266 0x1b8c6e583171f3e 0x1dd453f85350196) (w 0x23bc10f8bbb0f1a 0xc3c38e800500d6 0x41408880031f76 0x6dc7dd857d0ed2)))) (q (q (q (w 0x4408881690006 0x1447488eb01f2 0xc1cf83fe8023 0x3902008c2e10022) (w 0x9b43a5406b85ae 0x321405d40b78e9e 0x463b9801081cf 0x2ea07cc1111d3e)) (q (w 0x33e20aac1110cc2 0x1b8c0b4c3751cfe 0x83c18b827f0dba 0xc3c727904503c6) (w 0x9062cf8110836f 0x78c732839f036d 0xffc24b82411c9e 0x44400886670006))) (q (q (w 0x297c52c41b780a2 0x440018a650436 0x24b210dc0510222 0x93e70e82418eea) (w 0x1e34133c0271175 0x19ac2a3824f126a 0xc5a127c1110cce 0x1c3c0f18e4d0cf6)) (q (w 0x3cdc20a88ed1c9e 0x3e410d824f11d2 0xc02888eb036e 0x1dcc08880110cce) (w 0x422c2778e6c8007 0x14ac1fd90990bf6 0x1e3c3f9885110e6 0x23ac008cc590fe2))))) (q (q (q (q (w 0xabc30582a50556 0x14617080030222 0x2134428842f2115 0x31641e98ce1019e) (w 0xabc00286a30022 0x23ac07cc2ab054a 0xb8402880030222 0xa94155801080a3)) (q (w 0x5544b081b7855e 0x44402886610cce 0xe1460740518006 0x3f4506816b0506) (w 0x6644774155980e 0x182c67086a3019e 0x1415782a50022 0x4440018155180e))) (q (q (w 0xb740b4416b8eaa 0x306a0b4c6dd0dc6 0x5a418b8c0f1822 0x5a660381ed1cce) (w 0x6647a785631519 0x182c67086030f1a 0x23bc0f68e6702d2 0xc3aa815502d6)) (q (w 0x14447580050222 0x182c07c4051892e 0xabc15282ab0022 0x12b42768fae8023) (w 0x3e62e485e50be6 0x444001801105c1 0x3fc065857c8023 0xfe40c583fb016a)))) (q (q (q (w 0x214435180cf2116 0x1fc43058ce10f5a 0xa940db8c590fda 0x2d66038005055e) (w 0x3e434b8abf01cd 0x19bc833821f091a 0x144359862f0546 0x55405a88e9061e)) (q (w 0x44400180110eaa 0x99c49a40cf800a 0xc5c1418c4081cf 0x2d4c10b86e31cca) (w 0x10744d38a8d15b2 0x15dc37f82c681f3 0x19e430b8c6108c2 0x1dd435988b1125a))) (q (q (w 0x33c3c680e701f2 0x55460380b511d2 0xc08887550022 0x46475800500a2) (w 0x6da028c5131841 0x44400180110cce 0x239c3b988eb05c2 0xf1c1e1835e8007)) (q (w 0x33e15286c68023 0xe2441e85cf1c25 0xf1c17987ed08fe 0x2c446b088250722) (w 0x39e0c99039055e 0x33e0c880cf2181 0x2f3a07cc61f210d 0x3fe222847d1512)))))))) (q (q (q (q (q (q (q (w 0x1f82088c0630ff1 0x23820aac56d068e 0xa0c659899d0786 0x1cb42008fc711ca) (w 0x37ba0b4c39b150a 0x13140b48fd105de 0x414c08e8471001a 0x42ac2af8d69008a)) (q (w 0xc292871d0ada 0x22f4186827c808b 0x5ae02288af1166 0x340b988d302a5) (w 0x23d425e85c70d9a 0x277c1a981f51ad2 0x149438e856d1212 0x5ac45481998e22))) (q (q (w 0x5ae47188eb0006 0x13bc81480e10221 0x1e4457a89448223 0x3c417980e1069a) (w 0x6447b2872d0c6e 0x7d60b588eb0eaa 0x86e79880470ac9 0x91e33985b5048d)) (q (w 0x16640388b0b1f59 0x1a7c3b684ad048e 0x19cc2da8681190e 0x239432f87110eaa) (w 0x3fc018424f8006 0x213c62c85fb1a76 0x64400187550c06 0x86c12742678cbe)))) (q (q (q (w 0x151c25685bb06d6 0x16d434f85250e3a 0x91a10dc6730006 0x11a42b280470076) (w 0x31e407f90088077 0x1c7429981392052 0x1352127c0030a4a 0x246c06080c502e2)) (q (w 0x41b414d850704ae 0x18c12388930426 0x86c01d824f009a 0x23b43398c870eda) (w 0x32cc32f8af504ce 0x149438e88e51186 0x5440018711025e 0xee47088ef0322))) (q (q (w 0x30647581f502d6 0x9120a8cad31151 0x9740e5862504e6 0xd94006885305da) (w 0x15b423686bf0ed6 0x78c4ca85650c9a 0x1c9c2a28a65020a 0x1c340e885250e3a)) (q (w 0x5ae1e086070006 0x2be41e081e30f35 0x119c2b281050a8a 0xc292871d0d7a) (w 0x30606088e282e3 0x15a414889f1188d 0x1d3c52388ee8427 0xe947e884010782))))) (q (q (q (q (w 0x381c60e8bfe8437 0x24dc16b80f701ca 0x23ac461821b123a 0x41422282130437) (w 0x3042b48c490ab6 0x1dd400185250e3a 0x78c4558de2848f 0x41418c8af90782)) (q (w 0x1c742b68d4f0abe 0xb5c0018c450a4a 0xf1c088425782e2 0x3d9420281690e5a) (w 0x238c47281910736 0x1c7447082571152 0x1dd432a86b30a4a 0x91c4758003188a))) (q (q (w 0x421c11282c4848f 0x2ef457c42579162 0xb9c51387a484cf 0x18244ec8213091e) (w 0x9a60398adf0ab6 0x1c44292871d0ad2 0xc12380c104d7 0x6bc0a940c18eea)) (q (w 0x31ec539808100fa 0x357c47a84ad001a 0x353c4848353130e 0x195438885250ada) (w 0x8fc541407d8eea 0x9ce3598c851156 0xedc26a86fd1909 0x22a2146c1c706c2)))) (q (q (q (w 0xb160018c4500fa 0x97464380dd1139 0x398c2b2827f08da 0x100c1a88bdf020a) (w 0x1c7413983c1005a 0xa3400187110a4a 0x230c127805f00c6 0x2394186822515ea)) (q (w 0x1dd447082c511c6 0x91c0608c4500fa 0x3fe202fc8eb0006 0x2fa03ec05f03ea) (w 0xc02f807d00e6 0x1dd47fc407d8eea 0x9ac0cc8fff0076 0xc02f829900fa))) (q (q (w 0x3b478088d68077 0x1cc2ad8ee50426 0xc292871d0ad2 0x340e88ba280fb) (w 0x15b46a7855f023a 0xc62285250e3a 0x2a1413082568183 0x18da0ccc8af210e)) (q (w 0x19944e841f58eaa 0x9847b280f111ca 0x6640fa9087150a 0x18bc29980c1061a) (w 0xec0018c450eea 0x16b464240c180be 0x181c833816b0402 0x24b433289351c9e)))))) (q (q (q (q (q (w 0x17c32b80c1123a 0xc01d8c450eea 0x80421140c191d6 0x5ae72786071862) (w 0xc29287111746 0xec62280c10e3a 0xa8201dc00300be 0x4444778b0b045e)) (q (w 0x149438e87550a8e 0x101420082830006 0x32cc1cd8fc70e5a 0x23940018ad31152) (w 0xec0018ad3061a 0x9440538f5e80bf 0x23ac02f82e08183 0xaf45478a2c80bf))) (q (q (w 0x10cc042849d0a26 0x156c761800d0426 0x17c0d885691ad2 0xc56985250e3a) (w 0x3d94471405f8076 0x22ac1e088a911d6 0x19543ba82050c9a 0x2b4c38e805f0d66)) (q (w 0x3fe202fc03b0006 0x1f43ba8fff0c6e 0xc56987550532 0x1f602f803b061e) (w 0x22ac1e08f6511d5 0x393c3268ff70a72 0x1acc3ba8c45040a 0x1c7402f865700fa)))) (q (q (q (w 0x17e001803b15a6 0xe0418481cd184d 0x1dd419d82e30e22 0x1c74001803b00be) (w 0x1c3442f403b8ee6 0x46008864880bf 0x2822022c045126d 0x5c464286e90e82)) (q (w 0xd142a283c1008a 0x41401d866b11c2 0x15b4292871d0abe 0x38b2022c7750006) (w 0x22ec1df81e303da 0x421c1128fa3052e 0x1ac00185330736 0xec02288af0bd6))) (q (q (w 0x250c4148240808b 0x35a408e800d00be 0x114459856d0abe 0xec00185250e3a) (w 0x21040198902808b 0x3f1c07084ef041a 0x3c483c80ff1966 0x1c741cd8191144a)) (q (w 0x19ac00185250a66 0x24b2019c8e30076 0xec019891f0022 0x86a008c0450eea) (w 0x41422282130eea 0x1cc624855b1912 0x1c740088569188a 0x46001803b0a4a))))) (q (q (q (q (w 0x4456980331151 0xce3ba88e50006 0x11646a88291195 0x3b445888291175) (w 0x156c1098775008a 0x2b4c019856900e6 0xec292871d0022 0x3d1a008c8eb0006)) (q (w 0x41c127820d01d6 0x28946598c7101fe 0x1494299871d20f2 0x1e3430580670006) (w 0x4272019c03b0a8e 0x120c44a8a2309da 0x2034464811d001a 0x157c6b48445082a))) (q (q (w 0x15b48558909044a 0x1c4429288af0922 0x119c4f488c2808b 0x2f9c47188ef044a) (w 0x277c2af8445020a 0x149438e856d2156 0x22a401d80110006 0x44001871d008a)) (q (w 0x22a2022c03b0cd6 0x44022807d804e 0x41e3d9882e808b 0x3fc0008a630206) (w 0x41e4512824f0196 0x247443a80ff844a 0xc29285330e3a 0x1e343058067025e)))) (q (q (q (w 0x44601d866b0a8e 0x19ac0888c950065 0x4402287750076 0x3114134403391ca) (w 0x1c44292871d0ad2 0x1140a88032808b 0x3fa088c0030022 0x1494299871d009e)) (q (w 0x182c033866b0006 0x238c01d85470f1a 0x11401981110eea 0x11447280110006) (w 0x1dcc47580110006 0x554102832c8023 0x3192019c3470246 0x10e4508403b9ea2))) (q (q (w 0x164c44988c3185a 0x17243938225045e 0x15b400885e50bce 0x442f188eb0006) (w 0x9f40cc404591c6 0x11445888b9061a 0x442f188e10a66 0x32b40b440458006)) (q (w 0x4bc23a830d11d6 0x178c2e4804511c6 0x14fa022c7750022 0xccc45486ef0ada) (w 0x12b42e185250e3a 0xc00885e70bca 0x268a07fc1270406 0x3f442004111860a))))))) (q (q (q (q (q (q (w 0xcc08883c101fe 0x238c454839b068e 0xce02284750006 0x116471830d0bed) (w 0x442e4812f0bc6 0x442f188eb0066 0x15b46af40338eea 0x11207fc7110a4a)) (q (w 0xcc07f85e30b92 0x442f385e5095a 0x442f188eb0006 0x2bcc00840338eea) (w 0x170c01d88ec808b 0x238c1cd8fd120ca 0xcc0228775095a 0xc00885e70bca))) (q (q (w 0x44407f88a88223 0x179c2f284ad0006 0x437404840ff8022 0xb4c04d85c30072) (w 0x325444988c30a1a 0x4bc256817f030a 0xc07f8cfb0bee 0x442f285e70b92)) (q (w 0x178c475803308ea 0x23452440338022 0xe6c58940398362 0x26e01988e48123) (w 0x142c24a85590295 0x10b44f884090112 0x12b4001856d0136 0x5fc00885e70bca)))) (q (q (q (w 0x27c204dc0451152 0x61447288c30ad2 0x1142f385e5095a 0xcc00880030136) (w 0x4600885e311d6 0xce5488df9014d 0x1e8c2448445081d 0x444794045809a)) (q (w 0xd1c09181488137 0x4462c988e101ff 0x4440a8c0871125 0x13e40b18547121a) (w 0x25c86541118bf6 0x164c0a488931422 0x238c4e7815102c6 0x17ec27c84ed0222))) (q (q (w 0x1b22088c09b1152 0x239a0a8c849045a 0x44647288890222 0xca0aacdf71185) (w 0x17342e987350d8a 0x239c08886a08067 0x238404380fe8223 0x5fc2a3890d1126)) (q (w 0x26c2f7830d0326 0x11407f41698222 0x5fc2e485f111c2 0x238c3618a0e808b) (w 0x26c0bf89ab008a 0x105c41c90c2808b 0xcc362858106d2 0x17c443183cf218a))))) (q (q (q (q (w 0x1f442c040ff8a8e 0x17cc27c8863032a 0x26c0b1854701fe 0x22a40b48111008a) (w 0x16c2022c0f511ca 0x11447340ff8396 0x5540088c32808b 0xc7a022c0450223)) (q (w 0x11447341718792 0x23bc39081c2808b 0x239432f88e11746 0x66607a88a9008a) (w 0xc7a0b4c0f502d1 0x8fc1d684130782 0x67c4e786c30c0e 0x24ec4608ba10e42))) (q (q (w 0x70e00885471ffa 0x104a0e5c16911c5 0x22a40fac19f139e 0x28d418f838d0782) (w 0x151c0e181cb0d86 0x3d40b48199008a 0x5a63618412808b 0x11647380450221)) (q (w 0x44658882f70de1 0x122c244844f15a1 0x6660748149009a 0x173427985f10789) (w 0x120c11084888387 0x8365688c2a8397 0x72c222844f0286 0x17242e681c30332)))) (q (q (q (w 0x3e320a1d0c501d2 0x210442681998656 0x3e343e04213907a 0x16841fc81570656) (w 0x84c28d873b13fe 0x17dc62e85f309e6 0x164c07490c50286 0x6ec4d341438222)) (q (w 0x11408888928427 0x89c0d982c28223 0x11ec0148037001a 0x145c29a841515a2) (w 0x72c2228565081e 0x1c942e485cd0386 0x6d45e841c38246 0x144402c81e70456))) (q (q (w 0x20f4420884d1f1a 0x6d411541e798ba 0x2f6457b83f90902 0x13cc0f3873b13fe) (w 0x43140e185f70be6 0x1140a1811101d2 0x48c392809b02c6 0x1b6480f411191c2)) (q (w 0x50e7a286a90892 0x16602c81ef044d 0x94412982b30331 0x113c10685648333) (w 0xfbc15941c3888a 0x3e34195805904c2 0x329c5eb84f90ffa 0x17340e183290396)))))) (q (q (q (q (q (w 0x16607481430b92 0x66422789eb07a1 0x20643fd8f8d13fe 0x1f243e787cd1012) (w 0x13e427981950f96 0x50c02c85f30bee 0x1c9404d8163008a 0x4444708123025e)) (q (w 0xa9c7ad8f9a80b3 0x89c11481b505ea 0x11ec3e48037032a 0x42fc29a880715a2) (w 0x72c22285650a2e 0x172410990c50bf6 0x13cc01941438b9a 0x1c9404d81630286))) (q (q (w 0x4444708123025e 0x8ec02280e900b2 0x2b0404d80450426 0x2be2019c6a111ca) (w 0x4d41f28817006a 0x3f451a82370476 0x26c7ce821301d2 0x239c4728033008a)) (q (w 0x16609188a88067 0x3a62e986a90ec1 0x28a2088c28514a9 0x14942b48bf50522) (w 0x6662e286248287 0x1c5c030800b0421 0x70e04681528017 0x72e224844f121d)))) (q (q (q (w 0x311a0f3d0a71955 0x178421d41ef9b8e 0x204508420d8bbe 0x1fb2109c153029a) (w 0x2ef410dc3930746 0x12ac22d8cce8443 0x8ae3fa80850866 0x2142d88c7b163d)) (q (w 0x3fa042c1b1001a 0x116c24d40ff8c42 0x3312117c57709fe 0x19e42538b7909fe) (w 0x7a41f78228848f 0x1784867820c849f 0x340908d5a841b 0x94e1cc8ea284a3))) (q (q (w 0x16c212bcabd11e1 0x95a134c2451f62 0x3d44a942578c8e 0x23c43b7825684d7) (w 0x25dc55b833884af 0x20cc0e442738baa 0x7263bb82eb0682 0x666303870d0331)) (q (w 0x181c10285c50c99 0xa160c789bc84fb 0x1e5a146c6631639 0x25fc2984291868e) (w 0x1c8c32a82050666 0xf4c2544297868e 0xa8607e839b15b2 0x1fc84d8aff1fb5))))) (q (q (q (q (w 0x144c2c18ee70866 0xace35e8dc480ff 0x161208dc11b0f45 0x14dc3868a19070e) (w 0x129c25584e91ed6 0x336c2bf81a50342 0x6ac0438152834b 0x6ae75a8bac810f)) (q (w 0x17440b28f971ba1 0x129215ec93b02cb 0x1cc4b442c39966 0x34bc16142c59292) (w 0x34e480a80f10daa 0xa2c32042c38322 0xb263b788f0858f 0xbb618c838916bd))) (q (q (w 0x33aa177c99b0019 0x22ea17ac5cb0b9e 0x99a17bc8b300e6 0x2bd4133c7ed1ed2) (w 0xca61b78f68863f 0x15140ac8bbd0f81 0x40641e6837b0b9a 0x3b452c80170e7a)) (q (w 0x329a0acc2d701c2 0x1c8c13e432b8a92 0x33ec2e4902884fb 0x1fb460781dc868b) (w 0x77616b8a0d1c0e 0x18b21a6c5cf1bd9 0x2be418c80a303d6 0xb5c07880e10262)))) (q (q (q (w 0x7ae0fe832e8147 0xd244208b97090d 0x4cc8018a628693 0x25dc2b88b7e8267) (w 0x13d424243518672 0x96a0cdc72b0336 0x381c3ae425b941a 0x3e941a486e3141a)) (q (w 0x210425280f112f2 0x197c26b8f4d0a92 0xd2612b8e610896 0xd160c784f90689) (w 0x95c4a680451295 0xd7e04d825686b3 0x26c474436591d2 0xc8c380837c86d3))) (q (q (w 0xd043438245003a 0x7610286550d86 0x444ac436b91c6 0x3d41ac436d92da) (w 0xdee0788b9886b3 0xaec35785cd01b5 0x36e39a8cb318de 0x20fc29184a307c5)) (q (w 0x210c37280e106fb 0x28d41c9821b04aa 0x8dc16b87bd10fa 0x21f21c2c7350822) (w 0x8dc06d8af520c6 0xaea1d4c7350822 0x15242448ca70996 0xe162998384876b))))))))) (q (q (q (q (q (q (q (q (w 0x15c01b88870769 0xf342c08f690fe6 0xea4098854515f2 0x104411b83850cca) (w 0x11d41ac873504ae 0xc7e078831e806f 0x8e201bc03711d5 0xaea1acc3a30d36)) (q (w 0x238215dc87f17ae 0xdac4744037806e 0xde01b8a4311de 0xdc47080a30751) (w 0x170411440a391d6 0xd421b5c7351852 0xdac2db8a43141a 0xdae12b866b00ce))) (q (q (w 0xee401b80a3061e 0x1f4402b819a806f 0x41dc38c85d7084a 0x2be41bd85810f22) (w 0x104407880e11f1e 0x3b411b810f1dd2 0xdc4708735139a 0x23bc2e887968147)) (q (w 0x1954573419b91d6 0xc3c49b89331612 0xdec1a0819a86f7 0x3aa2051c0a3006e) (w 0x66e326864f193e 0xdaa051c79f0145 0x290c01b80a304b6 0x24ec0088930806f)))) (q (q (q (w 0x18e03183448147 0xc7a12dc03706c9 0x9847b283c3078e 0x6441cd90872182) (w 0x25540088964863f 0xd1601b83248683 0x18da1b5ca0d176d 0xd1401b88eb063e)) (q (w 0x1dcc01b88f2863f 0x3894475431f863e 0xc7c1a282c306f7 0x56201bc03704b6) (w 0xb5c79e41598726 0x424411b8a0d04b7 0xb0e12b865f05ae 0x1e444bb844f0655))) (q (q (w 0xc7e32f87f10672 0x13cc659872b1eb9 0x27ac2e681ca8657 0xcac3558b7f199a) (w 0x72e12b865f0e6a 0x283418f87351bf1 0x95c07080f10396 0x1dfc47580370586)) (q (w 0xd94521836511c6 0x197c00283488397 0x15c53142c384ae 0x1f4c3ed8783105a) (w 0x147c66a8dec863f 0x2b944c58a3313d6 0x197c0878ee90186 0x30e12b8e610896))))) (q (q (q (q (w 0x147c26982c71bd9 0x262c5a18a330dbe 0x95c730844b0cbe 0x4cc8318a02858f) (w 0x3c406182c7021a 0x197c002844b0586 0x30e01b81cb04ae 0x4ca195c5230dc9)) (q (w 0xb0c16380f10e0e 0x146368fa90962 0x30c0e5844b1592 0x22a412b80370cbe) (w 0x145420c863e806f 0x13e439a828f0916 0x72e191800c8187 0xa761cb829d1b21))) (q (q (w 0xf347a186110631 0x5c430242c385ae 0x28146528a5906de 0x3eca0b8c39b0792) (w 0xb1e392812505d6 0x2d0a18cc6030c31 0x18141bb432395ae 0xc8c12b865f000a)) (q (w 0x13cc6e98482868b 0x1cd411e8a608693 0x65403280c2847b 0x1fc43e5887d01b6) (w 0x3d0c6fb8f9d0fd2 0x30e12b866b0376 0x95c61485c111fd 0x1940ca40db8e6a)))) (q (q (q (w 0x29543f484470f96 0x17447158a0d0bee 0x95c3358d431bee 0x350c50687f086ef) (w 0x194127899c870b 0x19ac2a485270182 0x3d0c3ae40c184ae 0x20f41c280c10376)) (q (w 0x147a684d70a92 0x30622582570cd6 0x33e47f58cbb1d99 0x20bc2258257000a) (w 0xe9417843858fe6 0x13cc1a484830912 0x19ac3f887d1070a 0x149a178c44b04ae))) (q (q (w 0xc642db823d00ca 0x3d3426b85490182 0x112c12b866b000a 0xa944f583fe8183) (w 0x1d3c3588e6a847b 0xe143f9849f110e 0x30412b866b141a 0x3cec2108f208633)) (q (w 0xc6618c8a6716e2 0xca61e4832914f1 0x29c40f185c9195d 0x96a1c2c3c914f2) (w 0xb5c6718397071e 0x9841e1825a872f 0xe5c202840114b2 0xe5e16b8ce30322)))))) (q (q (q (q (q (w 0x18044778b4f11d1 0x2be40f1837d0dca 0x9543f6810b10fa 0xb5c07082670fd2) (w 0x1cd42088159046e 0xdc07a80f111ca 0x238c00e88e084cf 0x7613388ef11d2)) (q (w 0x174428a8e391c8d 0x99c506816c84cf 0x350c71589771dc6 0x290c39a801d0ba2) (w 0x24fc0088948803b 0x236c00888d082db 0x95c00e836886fb 0x72603981c88747))) (q (q (w 0x3c457c828703b9 0x2382143cee9021e 0x239447988e30392 0x741d188ef050e) (w 0xc4a941c9806e 0x7407a81c9050f 0x38484441c984ae 0x3d941cd80f10786)) (q (w 0xa0c1b581910e5a 0x6447b290c10e5a 0x741d181c90736 0xb5c144825a803b) (w 0x7720acc159046e 0xb14770860303e6 0x3c447480111c42 0x95c0ac816d0c5e)))) (q (q (q (w 0x776001826a8393 0x56612b81590392 0x27fc25286990355 0x180c34683390fe6) (w 0x3d143178ead124e 0x7ba0e4c73504ae 0x27c40068aed024a 0xec447485690456)) (q (w 0x28340e441ef91c6 0x230c0f7892706b2 0x23940ac80ed00e6 0xda44448037003a) (w 0x290c31b40ed84ae 0x3b600e80ed072e 0x3c43c5821b1469 0x25ec6a185d11ce6))) (q (q (w 0x173c7d485f882b3 0x7be03988ec8393 0x33a42c841f391ca 0x245c69782848457) (w 0x96e4128f7f01e2 0x172c61b8ac703e5 0x72412d85f70bf6 0x95c07a8159050e)) (q (w 0x5640f982868393 0x95c0e4865901ea 0x6ac34c8bf88393 0x38407881f30062) (w 0x37e2018c257141a 0x8ac01841ab8862 0x6ac0f986590c06 0xa1c0e481310712))))) (q (q (q (q (w 0xdc12b80f502b2 0x23aa00ec01d01da 0x3b600e80318f3e 0x3e3c2a6810d08ad) (w 0x43625185d50a3e 0x740768a4306f5 0x3b602088e8803b 0x2392098c00311e5)) (q (w 0x3b6444803701da 0xce43f886991951 0x6ec06d872f1e86 0x95c2cf873511da) (w 0x7241ac88ec8393 0x726521807311d6 0x3c484282211f45 0x7ce0398f9d11da))) (q (q (w 0x27fc5c941c98392 0xce47a28a671016 0x36c1ac8f4306a2 0x2222110c7350376) (w 0x2394076801d0392 0x1a643ae40ed806e 0x1cbc7a1835104e6 0x199c41480db06b2)) (q (w 0x24d20e4c2570376 0x72452180730efe 0x8dc1e681f88393 0x7260e48ee91f3a) (w 0x23940e490f704ad 0x72601b801d01da 0xd443f68f530f15 0x6ec06d83591e86)))) (q (q (q (w 0x290c4a6807312be 0x38407880f504ae 0x290441a810c81b7 0x5641338ee30576) (w 0x1cd46a18e2b0ba2 0x25340f980da81c3 0x250206dc0f501c2 0x3b40e480db01c2)) (q (w 0xda406dc01d006e 0x20a43cf40e184ae 0x95c057828703de 0x7406d80e111ca) (w 0x33c4af40ed806e 0x7441480730736 0x1dd447180ed01c2 0x95a00ec0db11e6))) (q (q (w 0x7447240cf83ba 0x7606d80cf006e 0x14bc0ca84f120e1 0x329c2fb85f3199a) (w 0xde3c787c90fe2 0x18c200ec01d1151 0x36e00280cf8a32 0x3a82070c5cb0be5)) (q (w 0x1e8c50940ed8b72 0x1d1a078c14d023a 0xd7a07ac655011a 0x15dc0e1410d9486) (w 0x14542658ea682b3 0x744e780f08387 0x7260488a3481e3 0x238a0eec3b911d5))))))) (q (q (q (q (q (q (w 0x23ca0f7c01d018e 0x38920f9c01d060a 0x5f20eec8eb03ba 0x53400e41f99826) (w 0x48c46e814e829b 0x96e470822b868e 0x8ae2b68bfb0455 0x7ce52181f311c1)) (q (w 0x77400e812f037d 0x7cc299862f037f 0xbe2133c25706d2 0x9ae00e812f0c0a) (w 0x9ce2b685252199 0xa2c3b085c91d2a 0xdbc135838f0652 0x414129829d1476))) (q (q (w 0x18bc0ee801d0a8a 0xf243aa82d70a66 0x2f720f9c26703e6 0xbe400b801d025e) (w 0x7cc471401785ae 0x13e402d848a84a7 0x99e3da825280b7 0x17dc0ca84f91e69)) (q (w 0x1fc43e8801d025e 0x174480c82371a86 0x26a43b8892c850b 0x270c6e88105050a) (w 0x350c11b88cb1ed2 0x14cc00e87270b0e 0x406416b8f2f061e 0xa1612b81dd0ba2)))) (q (q (q (w 0x27041e0838d02d1 0x17442c38977002e 0xa140b4c01d139e 0x77413381f30a66) (w 0x1e5c48e42858c5e 0x26ac0ee82670ba2 0x7409781f3050a 0xa7614288e08513)) (q (w 0xa7414b811b11f5 0x7cc14289ab0d86 0xa16144801d025e 0x20450a867111d1) (w 0xa2600e89cf050a 0x273c14482e90495 0x94c3618655003a 0x94e00e82531382))) (q (q (w 0x94a144c19f01e1 0x94e13387351442 0x8ae498822b1239 0x96a133c28511d1) (w 0x8ac133856d0fb2 0x740f9828504a6 0x24bc188892c83e7 0x2a341c5422b9ae2)) (q (w 0x24ec4a485191566 0xc2f7822b12a6 0x7744748257061e 0x24ea115c65503e6) (w 0xb5c00189530542 0x3dbc3ad425384ae 0x24bc49885191dba 0x95c12987351486))))) (q (q (q (q (w 0x18bc0ee822b08ea 0x95c04d822b83e6 0x11841c288e284a7 0x7cc11580450cd2) (w 0x8ae129825703ba 0x94e0f9813104ad 0x5a480c910314ed 0x8dc0ee85d11c56)) (q (w 0x23a412dc7350822 0x99e129862f0456 0x1a2c65e802510ed 0x7dc046866908c2) (w 0x273c13380450aee 0x7cc0ee801d0456 0x290c48e402584ae 0x1744012801d0522))) (q (q (w 0x8ae474825303ba 0x9f434386b51ddd 0x195c1028ba11226 0x94c046868684a7) (w 0x24ac00282050cae 0x7cc001895312ba 0x74115802504ae 0x247c305823a84a7)) (q (w 0x95c0128797083e 0x174400e822b139e 0x99e0f981dd04a6 0x19a400e808d1101) (w 0x9f4156892084fb 0x940f981dd04ce 0x8ae47482530456 0x8ac02282c111c1)))) (q (q (q (w 0x95c0ee81f3004a 0x6fc49b4025803a 0x172c3fb883c837f 0x3e400b82f30b9e) (w 0x4bc3d887890736 0x238c2c382d7003a 0x23a43da81dd0a66 0x6fe01281be81f3)) (q (w 0x740a9811b0299 0x326c3d782428237 0x121a0f9c2f90366 0x39420a8c1f00a6) (w 0x9447740539ae6 0x94e17a898a8457 0x183c13582d91d6d 0x2dc466b828b04a6))) (q (q (w 0x239430186191cd2 0x94e112839b0a66 0xac53181070201 0xd14080c0cb0002) (w 0x74097844b0646 0xe6c299825311ca 0x8ac12b8ff5044a 0x1fba083c0f911c6)) (q (w 0xf040f9832d0dc6 0x5fc54284010546 0x78c47083470236 0x742bf839b16e2) (w 0xdcc02941f38896 0x23b44618893176e 0x68439684010c86 0xd1c043811b02fe)))))) (q (q (q (q (q (w 0xe6c22581f311c2 0x14e472801d0afe 0x23ac02987731ff9 0x94471822b020e) (w 0x2382029c0f904ae 0xe6c360408781f2 0x17e4278859281f3 0x89469c80f90b9e)) (q (w 0xd1c2c1811b02fe 0x14c471837b003a 0x14e47487b5010e 0x3d1433f87c51f09) (w 0x3c3400b90190b02 0x1cd43af81bf046e 0x265c02940878ba2 0x2ac40b488e081f3))) (q (q (w 0x3e6029853301f2 0x95c083cd1f11c9 0x7ba0dfc01d068e 0x8ac0df88eb1486) (w 0x46a0dfc0f900a6 0x741a3858307be 0x23ac2c481c88237 0x3e402981bf0236)) (q (w 0x7f41d6411b803a 0x6fe1a381f5065a 0x741a381070455 0x160c0f0410784ae) (w 0x46c06388eb020e 0x3e41a38053004a 0x254a029c8e9003a 0x10c47940c78756)))) (q (q (q (w 0x3e612b802500a6 0x2482083ca43126d 0x3b8c08380db010e 0x14c01285d11442) (w 0x21e07c873504ae 0x21c083d0f711d5 0x24a2043c25700a6 0x21c07c802504b6)) (q (w 0x95c06d81688237 0x33c4cc41698ba2 0x174408d81691242 0x3e4043805304ae) (w 0x30ca043c0871562 0x1b0c0fe80ff0d2a 0x3b84559893b0d0e 0x31c002808d0cae))) (q (q (w 0x14c021872712a6 0x21c1a38257004a 0xab44a74043803a 0x24bc0678992818f) (w 0x31c54b85d104ae 0x21c1878053004a 0x95c08380430e6a 0x31c0ee40cf80a6)) (q (w 0x21c1878053004a 0x6fc46740c78086 0xf641e08df7001e 0x21c2e886c300a6) (w 0x33c0638043003a 0x10c12b85d101b6 0x14c12b8107018e 0x95c04d800f91d2))))) (q (q (q (q (w 0x4bc0b888e08087 0x151c02188e3003a 0x3c44614043801e 0x3c00e85771382) (w 0x3c144801c80a7 0x14c022856d1186 0x7400782571bee 0x95c007809b0086)) (q (w 0x21e2b988ea80a7 0x26944e78213001d 0x3c00e8087003a 0x53a021c04300a6) (w 0xd1c029c577011a 0x7402180c78246 0x5147f440cf801e 0x1142b6814d10b2))) (q (q (w 0x48c1a38257004a 0x116007801d0086 0x37419881fd07d9 0x1c94175852d218e) (w 0x9468287a281b7 0x7402181230e4a 0xd1c0a74025801e 0x3c00e80430246)) (q (w 0x33c02288ea8087 0x374012804281bb 0x33c0228087019e 0x3aba007c00f003a) (w 0x10cc773849509ba 0x224a012c461188a 0x43447140439622 0x346cd8210808b)))) (q (q (q (w 0x1c94007801d0106 0x126421a88ec810f 0x20e04183dc819f 0x1dc0228d770039) (w 0x1de00e85770242 0x1d642f98093006d 0xd43e187bb02ae 0x6d4316825511ce)) (q (w 0x7b477f8227079a 0xfcc00e812f1cae 0x3634007824f008a 0x4145f0800d0192) (w 0x58c0cf88e11cae 0x21ec0078577008a 0x1a844734035803a 0xd600e887b006a))) (q (q (w 0x238401bcfa7001d 0x95c2a38369006a 0xd6475807711de 0x139c09f8b9f0885) (w 0x1d3466585ab1b7a 0x1c842bb80070242 0x6ec3a4400788c2 0x2be40f188ed0ca2)) (q (w 0x16ac20a8435020a 0x3c33c82470932 0x3401284610e42 0x15dc00380831b36) (w 0x238400e82570022 0x96022877f006a 0x134430e80870351 0xd0c18785770a4a)))))))) (q (q (q (q (q (w 0xd600e8123008a 0x1142bb87d502a9 0xdf203bc025003a 0x151c03b895301f6) (w 0x15dc3ea82570022 0x9401a801d008a 0x95c0078e9f004b 0x3404180ce806b)) (q (w 0xd46cd8461000e 0x195c00e85770022 0x95c00780250cce 0x95a012c0450efe) (w 0x33e201ac0250066 0x2a44026841519da 0x414386814b0c8a 0x283472b8e51006e))) (q (q (w 0x37dc4e088e511de 0x1ac0128045003a 0x114558800f1f3a 0x11401a8ab0806f) (w 0x1dc2b6803680ef 0x95c2a38369003a 0x14f40a5403791c2 0x14943908d5b04e6)) (q (w 0x30c47640778ada 0x270403b8a1100be 0x3c0978df711ca 0x1141f982570022) (w 0x742b6862f004a 0xdc2a383690bde 0xde12b800f00d6 0xdc03bcab10089)))) (q (q (q (w 0xd64708077006a 0x3abc85a8f71029d 0x14945698d5b1b7a 0x48c39283430ada) (w 0x4400e85ef0066 0xd4012804504ae 0xce022877f11d6 0xcc335802511c9)) (q (w 0x238a012c257001e 0x24c2019c8e91ae2 0x9400e812f02e2 0xce0128032806b) (w 0x12cc7c884b50915 0x85c10c8551161e 0x395c57c8ad705da 0x5c30288390b9e))) (q (q (w 0xe6c4f3822505e6 0x1ac00e812f0c92 0x238c00782d70226 0x5e299803306ca) (w 0xb6c21087631f29 0x6ec79d886b0dc6 0xce007801d025e 0xda200bc01711c1)) (q (w 0x235201ac257006a 0x3400f8cdb10d2 0x3940d38d1102a6 0x29640d9858b0192) (w 0xe6c41483c70786 0x23ac2bf800f0c92 0x85401a88e3003a 0x5c12b800f0e4e))))) (q (q (q (q (w 0x4bc161401791c2 0xdbc135401f803a 0x23a201ac2d70a8a 0x145483a4037804a) (w 0x320c18a83890aa6 0x7c78687ed0f16 0x3e746fb83d90ba2 0x3c16b811300d6)) (q (w 0x11643d88e4803f 0x20e4768077803a 0x2394477871b1005 0x186c300808791e6) (w 0x3e04532801903c6 0x22b410d837f1822 0x20c0dd8e511f46 0x7c007806b05ae))) (q (q (w 0x20e29983f3006e 0x647dd805b1881 0xe4c10d837f1f02 0x16e007806b05ae) (w 0x16c01a8a0d181d 0xd600f800f00d6 0x65465986d51efd 0xa0c3e4822900ca)) (q (w 0x29940dc87950f06 0xd40f288ad1cfa 0xb5c089801d025e 0x22b402d4035801e) (w 0xb5c00781bb1f46 0xd242a585f280b7 0x21e457c869d0966 0x3dc50687951eb2)))) (q (q (q (w 0xd41d284c701ca 0x44c035808300b6 0xdc00f800f05ae 0x23b200fc53307e6) (w 0x2ac201ac8e510f6 0x25a200bc017003e 0xdda00fc94910f6 0x7409780c11bf2)) (q (w 0x238202dc735001e 0x39041784017802e 0xa341458a0d0dc6 0x5c385803680d7) (w 0x14043fa401784ae 0x2240a58a190866 0x3d42044c5830107 0x692049c70d14e6))) (w 0x10a060c5bf0a0a 0x10e00788eb0736 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,17114497145),(2,66527433515093),(3,76775312950215533927800967),(5,9187446923794593243177),(7,434216),(8,17114521721),(10,11953868503918762827785),(11,12214665269),(14,1245237),(15,9371905340286178197576),(18,1761333),(19,12953264180),(22,2398355982997856133142),(23,257515709381282297887949258770),(24,786496),(25,257522056758416177896041652252),(26,117108256833608),(27,704565),(28,7969952819276588195880),(29,8449599697538193727694),(32,123709488275657),(33,123154966519861),(34,125908376821832),(37,574473698805677192465142054952),(39,100609676443681),(40,8560329699926144655505),(41,7933005276385547305000),(42,3837138962656105013255),(44,118209782145048),(45,4685909891719736328245),(46,3837377657284981891077),(47,1031443076353794181),(48,2040039),(49,609131486839312320218980884497),(52,2109625640724954896890133483814928),(53,1237831571470938584804206482515381151062106136),(56,79723788034088),(57,15369674953),(58,84121834545192),(59,125908376158261),(60,110510113611816),(62,12952436760),(63,4543789653937504505964140147294341),(64,84121834528808),(65,534854479687594122094490886289),(66,557138307089100190409538191400),(67,1017904783707390024),(68,64382716309843338069221521),(69,70125113998062017532010536),(70,110511187370024),(71,7932969247040047595572),(72,105563585749045),(73,8449581680390301065373),(74,123709488177236),(77,14429438073),(78,14647106630235101306905),(79,3557064733),(80,12483698833),(81,864760405808562240),(83,4021840617514677665836),(84,932347388990988431),(85,74357940935341591244529716),(87,123703179010133),(88,1967616586453945731687391428812817),(90,2454429082889610845306300372754473),(91,999469),(92,722988418703555085364703068164),(93,140203168415808),(95,126459139006569),(96,557137400616168469765238759569),(99,968384433085423656),(104,1270064574820999191),(106,2576165632285802564832705764335638),(107,69823915677937673894011027),(108,127008962437172),(109,5152264411579645568767187490070568),(112,53332421566544),(115,31435650370179563595833361),(116,572013784035090494),(118,75566165760659873382768787),(122,8523409190180961329192),(128,2109618212177766551954836911480839),(136,4095636594410358448172),(138,3837314620635906121735),(148,38387859348748908074704921),(149,436899197473005597),(152,14228111481),(153,2109618213084866758569319096049668),(154,38387232145945103310594118),(155,15369674824),(157,7859002109165579575348),(161,1148536116775297181),(168,2576168106352676887119549243392032),(172,7933005276386017091624),(173,69521425955105633276846121),(175,2576106206026424949662243428335640),(178,38387195238940656766492694),(179,40878588658345834333469803795362250777),(181,631423777976501805285156225064),(182,900789202827526216),(187,544753163966507772854311977013),(189,136902620020800),(195,472950223541218124266982146088),(196,53331481567249),(198,8560320664683168636980),(203,136354542051413),(204,8707903660213207859240),(205,40878588658345834001378909356737241096),(209,106113677893648),(213,434221),(214,1040457422299570216),(216,15638011944),(219,3689785710639371919401),(224,1843320),(225,4686017985807777341508),(227,95118829191208),(229,70126220951342271513641092),(230,90718635196456),(231,9076766458802043297844),(232,1040457422299242536),(233,869295341517209652),(234,125905692565556),(235,4685909891719132250141),(236,125905155432500),(237,8302034749398053027997),(239,1026915284114505769),(243,119988581069102280553414660),(245,74355948497810652570968104),(248,1298227737636726419469286296985607),(251,8523427204579470811176),(252,68916889186254535148175517),(253,222855504012178968679329153063),(255,96218475716648),(256,127005338427432),(257,100616522227752),(258,127005875298344),(259,1098981125764972596),(261,609136625549358421578225959044),(262,8449622218285310992597),(263,819750800901324841),(270,7859236316688711655569),(271,9408879935012694573097),(272,38387121451951717477687337),(274,6510092317),(278,572010484225024017),(279,968387732828266536),(280,91820295004200),(281,76775866442592694123544628),(282,833265998501306502),(284,8523710524),(285,572012134767771721),(286,31435871654547254780747817),(287,1108012517094187048),(288,140201154904128),(289,6789194543930004275240),(290,8560118009300832780328),(292,8560118003803140194344),(293,8560118009300832550952),(294,549505681905721421),(295,4685941425711475925000),(296,609131789255712106652380577924),(299,983093),(306,67074571878445),(308,574473698252265859756737200168),(311,9076838541685451817000),(313,8523395679382884524182),(316,1144039663906390076),(317,9076829514694921470004),(320,1031410636598706216),(323,116556689252436),(327,3837359656632313847816),(330,8449478081654073696308),(332,8486511197329034125408),(340,1040432680737505320),(345,9408884439712907468966),(346,106114751782952),(347,2089056),(348,1148544910853832744),(350,5152207439436028788983519636561942),(351,8117540287062052216884),(354,1144031411797000264),(355,7932969247590541787283),(356,2089080),(358,119989651124386389173518340),(359,544992185599828009),(360,11879456808),(368,2089024),(369,12282388532),(370,12550823988),(371,12013690932),(375,73752887684684622135869572),(376,1148624506789749666460688184010290165950259224),(377,1819489987813892140),(378,311992023466450110261653766217),(379,959350290225102872),(381,257522055909748839321293684744),(382,101716839407668),(383,391851654649405462),(384,103916265316404),(385,103366442385460),(387,1098981675520901172),(388,1098979476094877748),(389,1098981675118133300),(390,123155503390753),(392,4685909891720541708343),(396,255041944922859834693151719465),(399,5943003535624355665485093599854596),(400,1044961022799355956),(401,463918595274407958),(402,1032256),(403,1040457423105220809),(405,990388907281792193805437779986),(410,9076667382909312073768),(413,101717106917416),(414,101717107744820),(415,69823436044574059461533828),(416,1008875593884500054),(420,3837359658831538864188),(421,314462462050477852448094683161),(422,1405098050160273728765800054509012618500579346),(423,9187586560124268249128),(425,101715093651496),(426,136901613223976),(427,136901614051380),(429,7969714099905612628113),(430,1044961018637885500),(432,105565935550637),(433,1416262035217067225583749366279567945563971608),(435,9150449853405433364521),(436,8456708182),(438,1035897191648772182),(440,4021840617514879008812),(442,884787),(444,55617340012335922936791142),(445,1032288),(446,702630819223224348),(448,74357940782199960312660020),(451,9003024536647970824339),(452,53332421566486),(462,292758717542432797),(471,103916399468596),(473,106115556941876),(477,32945590051500394952376348),(492,69825498636350),(493,255041340054112651657076809753),(496,16712015912),(501,8449577176787116400692),(504,1121514518138265747),(510,572024230267854903),(515,7416460413525533196328),(517,77077544414117043620905126),(518,69825901109295),(525,314473344080171035315707240492),(531,631424986976031819071848169606),(539,1031443076219510941),(543,1098979475155214388),(552,604181237028121879175312220212),(556,257521753346225520739598147607),(565,67706597951743497194602537),(567,1098979476094066749),(569,1099005318040232005),(571,4685941425715099918383),(572,468400752277372933),(582,589330793846625478553500041268),(583,8117526774615044055092),(584,819690320177823768),(585,117659958190103),(589,7969930299079226761256),(594,224306412503116),(604,8485894127209840713753),(605,3800452665382795665449),(607,7951016556957226502676187510800430),(608,8560118002702353498152),(609,105565801275548),(611,7248191517),(614,47834259382294),(615,4685932415216370769945),(618,959370086669647924),(619,69825901289551),(620,1121522215726686392),(623,7637744768020833730696),(625,609138438975003871652071530521),(629,1148545463831027751),(635,9076766462650870865972),(637,572010484828921908),(638,77077581330136376671658009),(650,8523472967),(673,990909030104334388),(676,572014332448677958),(682,1548415),(683,125906362728488),(686,999917878962077846),(688,9076770979995400216723),(696,4095636603756207259692),(702,2287643987311497232388),(713,88520953921552),(715,4464575992126815543303),(718,35738289135648),(722,4685905389770248912958),(723,2576168107864461350941290377101356),(724,9187509990130280988712),(728,8560118009300698333224),(729,4685932417413917630486),(730,15638241320),(734,1824027674583597088),(766,9261310487120478986302),(775,468430992672219143),(785,302087595867438983389668294700),(788,631423173033967626705810300936),(789,869295894159401012),(793,123154966519841),(796,7969862735186661417107),(798,74356907868122318575288452),(805,6383294111765681545268),(807,1071984270166769830),(810,15638257704),(825,125905154768936),(826,106115287646248),(830,833201118925619224),(839,9187586568370605596856),(840,7084238830028674629696),(841,16577388670),(847,1044961021927202980),(850,71939646583255715068379311),(859,959370087005102132),(861,1031448572635545640),(865,12953460776),(868,38387896039554180803002384),(869,35738087776288),(870,65289927318511757613383732),(871,572017630178107414),(873,8596975459853730431112),(874,436896997912944672),(883,2080957),(888,3837251565841264443409),(892,2454429084703589870525956644552708),(900,7637659195779623010437),(903,16443547700),(904,16443416628),(906,38387859348748909282779161),(917,8187912261),(930,224854490456110),(946,16710942784),(947,8560118007649551155240),(950,12483698728),(962,8301994206005082431641),(963,216055242866692),(965,218254266122244),(966,8412152194057900466201),(968,222652312633348),(970,224851335888900),(974,3252489),(975,1843264),(976,58034047723711092918509592),(978,73752740119740881854677148),(979,53331683188761),(981,3099287206958198734852),(982,3252501),(986,1581182),(988,3252503),(991,3350807),(995,3350811),(1003,3252517),(1007,106113342095388),(1010,119989097514885949906165778),(1012,216057927548972),(1013,14646976032994075500562),(1014,217707194990636),(1016,222105241501740),(1017,224854020571180),(1023,468429892288651341),(1024,7248289851),(1026,10470228053),(1028,216060075294796),(1030,53331213426705),(1033,2662693),(1034,106115288719412),(1041,66496713050082211105579061),(1042,53331481591825),(1044,55529699713065),(1045,3252549),(1049,110510717607976),(1050,3252551),(1054,222657145061452),(1056,217709342736460),(1059,216060880781411),(1060,69823350923296),(1063,3837386691975785865248),(1066,9150598488138068787264),(1069,311992325771687482215172071449),(1075,3285359),(1078,2080876),(1079,1026930674324283433),(1085,125908377215129),(1089,1013428127953821748),(1090,33551454891329966674599942),(1094,990910679573217332),(1095,5756068777312087449624),(1096,35893516918730857462395918892006711334),(1103,574473698252265853157117050920),(1106,846777893941313576),(1123,1121523864994226360),(1132,1098979475154436147),(1135,76775866302980553905979444),(1146,65289853472969423682175016),(1148,1031425482018947112),(1149,8523224525002375233576),(1150,103915527053364),(1152,136901479923764),(1154,9408911456361258533036),(1155,972894631594852404),(1156,968391031027605556),(1157,135802304004148),(1160,73751559406505379969073204),(1162,73751411801016595033145396),(1164,1098979476094951476),(1208,463922444504809545),(1211,8523595838),(1216,123708480487488),(1217,609140250887782074881512988724),(1218,6715317457704769298486),(1220,968374534258720808),(1221,463922444504735766),(1224,67624126308374),(1225,7896161332229927927872),(1228,7896161326732369788982),(1230,3320765255823988736044),(1232,977347095474798616),(1236,8006751703236677795904),(1238,604180027954728311956192665652),(1240,1031425481684066356),(1241,1022420481855488052),(1245,124806919127092),(1248,106113677860892),(1250,8523096093),(1252,17593863946245),(1259,1098981675520647220),(1263,990910129816936500),(1265,9408969986663806894132),(1268,121510330744989),(1269,468430990793498671),(1272,972894631259349149),(1273,140200551833772),(1274,1013398437112578076),(1278,8301994186211859808392),(1279,69825498669118),(1285,491571),(1286,483381),(1292,100615582834820),(1295,8412688192242478899252),(1296,8187715613),(1298,328785314934104086),(1301,7674624745370176069774),(1303,7969898751338826875025),(1306,1040444),(1307,56826302392136588614729780),(1308,571992890495336480),(1309,571992890495352870),(1310,106115691372716),(1313,8523358261),(1317,463918594066161671),(1319,117657945956485),(1322,4095636594410358423596),(1331,463926291520200745),(1334,609140252326772244314829594757),(1335,9408668240540568223894),(1337,1098998720098902173),(1338,1121499673254895668),(1341,7859141735599918260276),(1342,16712114228),(1344,4685932415214894374937),(1349,3726571094801937383432),(1350,55531042127945),(1352,1040492),(1353,1941626),(1354,9003056068993060470906),(1357,67076987822125),(1359,136901614297140),(1361,9002898420463295316020),(1362,4685936918815998386249),(1363,74356280539203979342659716),(1366,3837251556495415623705),(1367,968358592548855860),(1373,8412616117598292582454),(1374,2039872),(1377,135802035404852),(1379,57181383303245),(1380,3800421132488487018521),(1383,959351393092788276),(1393,53332622417945),(1398,972895730301067411),(1402,328793011515498503),(1406,968374535333134468),(1408,117112149426308),(1409,75566940623001156706558099),(1410,8560320698775009263749),(1411,69825498636320),(1419,1121523864993734708),(1420,9187586561773535436852),(1424,571992890495336477),(1426,7969822193993922060423),(1427,6788946810211068878900),(1429,7969898764533436194949),(1431,12818833502),(1435,896273507364388902),(1437,9076811516241478590614),(1439,1035937873579024425),(1444,9408947490108965699750),(1445,1031424930250530868),(1449,3837359656632179826705),(1451,4058752127208035786790),(1452,959370087072161844),(1453,3726571094802407170056),(1459,117659959222405),(1461,8560320698774203703348),(1468,1108012517295775942),(1471,8523726910),(1472,819740898450972726),(1473,1035913683047817277),(1474,900805692213436477),(1475,3209981195394148917252),(1479,292763116058705949),(1480,1416262035217067225583749476978046786330763288),(1482,2109620692289712716710386317246500),(1486,824242854582960260),(1489,125357748330601),(1491,8560320691626237272116),(1492,7047444454062500708488),(1498,31131979875570177766735876),(1500,990910679572701236),(1503,7121271971551084273725),(1505,2039934),(1508,1013430326977044532),(1509,3173083187703512612868),(1513,279253416822448153),(1515,1783495277937418316),(1519,34088551653395),(1521,69825498669088),(1524,3800421132488084480022),(1525,116010826104884),(1526,3837377671030823395333),(1528,7969952807727420973108),(1529,3837386691973973729321),(1531,69822679752751),(1534,468430992873914404),(1536,959372835784204340),(1538,959367336950964276),(1540,968374535333232772),(1542,19345063877848428137775132),(1555,118209782145156),(1560,127008962355252),(1563,3320778767723590647824),(1564,279253416017141785),(1565,55531444805705),(1568,2361444477154332344336),(1569,314456114820962973672685223952),(1570,1040453574143418569),(1573,3837386676580274069545),(1575,4503229787092090940668270696914985),(1576,292764215503224854),(1580,532539),(1581,131407143452876),(1583,572014332582895624),(1587,2039904),(1588,103908211408928),(1589,571973097272557576),(1590,4464472393944773500953),(1591,572024229395554336),(1592,247720521641435143),(1597,108312969494662),(1598,212949263467218826628199448582),(1599,14631444681),(1600,73752887684684622807498884),(1602,1148555359436914878),(1603,1098981124422737972),(1608,14966317118),(1609,69825297129527),(1612,9003024534996757225625),(1614,572024229395554366),(1618,8523358237),(1625,53331481927712),(1626,4685968447310448222249),(1629,884827),(1632,8560262138234951311495),(1636,3837386668332997222436),(1641,3837386693622905561120),(1643,468429893161033801),(1645,1013427027301343385),(1648,6778691661),(1653,311992023466418580665611681865),(1660,4021840609816753848364),(1663,468429892288618569),(1667,7969822190145161535621),(1672,972878685320454279),(1689,463926289976598566),(1692,53332421566496),(1693,4362444832),(1694,436896997912944662),(1697,69825498636335),(1699,1108012517094449353),(1701,3800358072196287201305),(1703,8523368657784918974599),(1708,70126220946839223790018693),(1709,9076770979996205965462),(1712,436884902143926289),(1715,1031448024223228109),(1720,572010484829003831),(1722,6936718953624775114885),(1727,292768064666312729),(1733,127007486189734),(1735,972865490710093833),(1738,571992890495352854),(1739,9076798003793396162695),(1741,1040449724912705683),(1743,7563957791726800871560),(1748,70126220906302428560302216),(1750,8187813933),(1761,30829748465705265861550086),(1764,100061396803607),(1770,1121522215726538905),(1773,8523251547150365376678),(1776,140203236565190),(1782,20937592538597162213973322437239185426),(1787,8523259933),(1789,7859218300091178885256),(1792,8302034750497363517593),(1796,391858251249369095),(1799,1099005318041018569),(1803,35738288889881),(1804,70126220505415531538866201),(1810,1843326),(1813,69826371133527),(1816,38386715538020300755558444),(1817,391835709717291015),(1822,222854899623069649558040739865),(1825,4464575966839121977352),(1830,1099008066954502340),(1831,140203236565158),(1833,314473645905739022557040492616),(1834,3837386660635610390535),(1839,47833453633555),(1840,463918595274121235),(1842,33539064520742),(1843,468430989786751023),(1849,51682885181459),(1852,70126220505415531740192793),(1854,47832447107091),(1855,67075914219597),(1857,70125556787483129102409863),(1859,4685761259736484134940),(1862,423386197419933721),(1865,53331213131793),(1871,126451958226985),(1874,38386900045993434027507756),(1881,1062976521022120100),(1885,53881573171255),(1886,14905261978522136944672),(1895,8228238769199743475852),(1900,1783478785128718412),(1902,544985588530061384),(1904,9371981942711529709673),(1907,990909029500002437),(1912,807160482324201356930176049158),(1915,9076870068535266394247),(1916,30830929165428868883472390),(1918,77078282337941882249027756),(1923,4685972942113311342617),(1928,14942322109752514502662),(1929,391851654649405465),(1930,8486403079601895841820),(1932,38387232159450402621153321),(1937,436884902143983641),(1938,38387232159441056772317225),(1939,25993934493259411985842180),(1945,4058752127208505663561),(1947,5839167556),(1949,454896551270432809),(1953,3959857188),(1954,572024229798355023),(1960,1031444175731146949),(1961,4464575992130506661895),(1963,3837283095438514528281),(1964,17531453724441157293981700),(1974,1819524072808636460),(1977,8523409194030192042134),(1982,240189082819664412155060797484),(1993,2619671861042153185284),(2011,454917443333464069),(2013,57177826205701),(2015,463922444773285961),(2016,3800421132487614603289),(2017,950316152532951113),(2019,745532),(2020,1148544912062988454),(2022,8486204919017993150497),(2023,571992889958408224),(2034,9408695262138332397718),(2040,243207575561093124),(2044,8486403099393105141824),(2045,117112150016204),(2051,74355948493304302285168775),(2054,33249297426088228964261943),(2057,257516917532217056534802350086),(2075,567488191758975005),(2076,35737148137504),(2077,436884901003075609),(2078,217707664752672),(2080,110511187370000),(2081,7969822190145160937488),(2082,140203236565127),(2086,571990141984759834),(2090,1941631),(2091,222656809082886),(2096,67625804152854),(2098,55529364168745),(2099,127008962699471),(2107,328784215422476295),(2112,121508518387858),(2119,9076811514592278274198),(2122,4021840607618468773892),(2124,53332018831392),(2127,38385719337267581029810204),(2134,9408879935014238273736),(2141,574474001627504458328219648134),(2146,69825498570825),(2152,572010485298659353),(2156,1783495277937262624),(2173,9371959417022582866041),(2174,8301998720048258031644),(2176,8486515701484524347494)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749861 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaac7dd81011fe1 0x112c191823d0632 0xe6c0028017061e 0x3c01b801d025e) (w 0x28ac48240c384ae 0x141c10484e109ca 0x1acc8568e4f1bc2 0x9447988ef0193)) (q (w 0x30c00e887b033a 0x5c521860b00ee 0x2244a140c38086 0x67400b800f1052) (w 0xcc4764089803a 0xe6c00280c30112 0x230c0218257006e 0xc645bc88a08087))) (q (q (w 0xffc15782a51132 0xf412f83370782 0x1c0c4fe8177007e 0x286400680c10dea) (w 0x29cc21e8f510a7e 0x68466d85bf070e 0xdc00783f3002e 0x21ec021857f0736)) (q (w 0x23b4461870d003a 0x27f201fc00f1052 0x3437a8703200e 0x10f41c3853f1432) (w 0x7466d857f0e1a 0x16c01b40438b7e 0x18a422580ba80b7 0x13e403284150912)))) (q (q (q (w 0x22601b800f16a6 0x23cc0448775112d 0x1c3401f807700b6 0x16c479408991d6) (w 0x25c40358f328183 0xdc007801d025e 0x30406480ba80d7 0x740ce8017004a)) (q (w 0xc92035c60b00d6 0x22403b806b0ba2 0x21ec475803f006e 0x2cac006406b803a) (w 0xd0c2c186391a22 0x2522044c19f00ef 0x2243ba89430442 0x5c187801d11c6))) (q (q (w 0xa9c0fd40bb801e 0x3845ad8a8b051e 0x2d4c27c80650832 0x5c1878897126a) (w 0x16c3da800f006e 0x20a032c03f0176 0x20e0ce892d1352 0x25248328bbf07b1)) (q (w 0xb4c04487751286 0x5c00780830686 0x67412b8037000a 0x137c4f44083803a) (w 0x22604c82cb02fa 0x28f205dc03f11c5 0xbec209804d0112 0x6ec0198f43071a))))) (q (q (q (q (w 0x14169877512d2 0x3c12b8037007e 0x741a1819d015a 0x20c05d805b002e) (w 0x1ac475803f00ca 0x23344e0807680cb 0x194465801d002e 0x16c3ef406b807e)) (q (w 0x194475806b1196 0x16bc2f6405b807e 0x76c3918d470ee6 0x186c41189370c02) (w 0x24b40dd906514ce 0x3c00280250d22 0x10542df89f50bde 0x5c00e878519b6))) (q (q (w 0x95c01b803f00b6 0x24ec64885fe804b 0x24c1e087730a06 0x336c4fa857f0086) (w 0x5c00e87850b7e 0x7e2021c03f00b6 0x1449a8033071a 0x10c01b825708ea)) (q (w 0x336c2df8785004a 0x7402d89f5002e 0x89400bc8c3007e 0x7c3ba8690804b) (w 0x741d28df720ca 0xdc00b800f000a 0x7e475802504ae 0x1e5479d842b0229)))) (q (q (q (w 0x20ac07b80e505b2 0xa942528841133a 0x2e3c659839d0daa 0x1409583990316) (w 0xdc4758017001e 0x1902012c01f04ae 0xce22582f103d2 0x7c0978eb3126e)) (q (w 0x131c34b8a0d0356 0x27c0d98a210db2 0x744759065126a 0x3c00b81630122) (w 0xca01fc025006e 0x3c01b801d025e 0x25a4759896c8067 0x1a5c6fb803f0eea))) (q (q (w 0xcc04f81b3098e 0x6ac5068a210db2 0x3c00b83a520ca 0x7e475801f004a) (w 0x1dcc00b8df711e5 0xdc00288e7003e 0x19ac01a401784ae 0x95c00e8667003f)) (q (w 0x410a00ec017001e 0x7447340258b26 0x3f484a886c8067 0xdc0198f370356) (w 0x3c00b86670cd6 0x3e12b801d0006 0x5e1e481ed1121 0xd4c47a8ac304a1)))))) (q (q (q (q (q (w 0x14942b6887b0ce6 0x18f200ec00f07d6 0xce3908d4f08ce 0xd6392812311bd) (w 0x1edc15584790f0d 0xb7406981171722 0x1aac51d831d089e 0x32d435481ed1e4a)) (q (w 0x16a201bc3c90cd6 0x3c055403f801e 0x1aec7a8825d0087 0x181c6189067047e) (w 0x16e007870f0e42 0x403473083891bd9 0x197c2258f13078e 0x5aa032c10f1a7a))) (q (q (w 0x1c6c38781d11602 0x4ca035c00f208a 0x2b2422581390032 0x10fc006407780ce) (w 0x9142d8803d0107 0x1c3c2da86c3174e 0x26c461340898ce6 0x1352048c27b102a)) (q (w 0x1c9413d4093801e 0x3c1aa834e813f 0x23e2055c56b0e2e 0x168c6cb40ad86aa) (w 0x2b0c21f84ad001a 0x742b689df07d6 0x16d434f88a906a6 0x23a400786730e1e)))) (q (q (q (w 0xa0419083bc803b 0xc24172800f0b6a 0x1c3c1a989bb0606 0x1e8400780bb8ce6) (w 0x11c0a740c1803a 0x9c400680750486 0x241c17283bd087a 0x2fac1848c99087e)) (q (w 0x1c3c1a9857f0606 0x972061c00f0ce6 0x2954453827f190e 0x1a5c11c88010742) (w 0x175c45e8199035a 0x2dfc13289770836 0x1cd4387860b05ee 0x22c400783c90ce6))) (q (q (w 0x30447580c3117e 0x26cc312401d803a 0x1f2060c38d0d2e 0x7600e807d801e) (w 0x30e3aa85ef0f01 0x313c4b088831705 0xf244bb8a350b92 0xcc7a840c9801e)) (q (w 0x14946a7800d01ae 0x3c1f589090ada 0x33c06488f0819f 0x30c00e88e90ada) (w 0xf3c74340c391c6 0x33e00784fa8193 0x88c16a81b309a9 0x44452a81e51476))))) (q (q (q (q (w 0x28d4132838d0722 0xf2439a8b7f1e32 0x182c00f80d3801e 0x359c5e484ad098a) (w 0x33c475800f0afe 0x7406188e311e2 0x350c743401d9152 0x7e00783d903ae)) (q (w 0x22200ec07d0039 0x9c05d4089801e 0x1d141a440bb801e 0x1ac443e88871012) (w 0x173c2e58c4b078e 0x7b425d844b16ae 0x2a4c36b40c38cd6 0x136c21387331dfa))) (q (q (w 0x411410f871b0d66 0x19bc61890ad1bc2 0x23bc479800f019f 0x151c43d830f0186) (w 0x40dc1dd40d786d2 0x21f440483490e96 0x2fcc4f586d90d62 0x2d5c2e785cb1896)) (q (w 0x19ac0f684bb0896 0x33c49b40dd801e 0xc3c06b893b01ba 0xda42a3887b004e) (w 0x7405d8045001e 0x2ee3b9893a808b 0x7600e804506f5 0x11600781d91609)))) (q (q (q (w 0x76454801d11e1 0x994116859d0d91 0x1cd41e48f230322 0x20a067c01d11c6) (w 0x2e9c122826903fe 0x16d406786750d86 0x3c339830f0e1e 0x18bc39a8f450107)) (q (w 0x19d431540cf91d6 0x31bc49b8fcd01af 0x4bc02d80831502 0x33c39a801d0ce6) (w 0x16c4b04083801e 0x662041c0cf0106 0x20c4ac80dda0aa 0x20e0078673019e))) (q (q (w 0x99464e81511e45 0x33e39a83c90322 0x35a041c08306d1 0x59426740d7801e) (w 0x2102070c8eb021e 0x4e44e48057059a 0x1940c88cb30daa 0xd3202bc10f0712)) (q (w 0x2fa44c5900d13d6 0x3fe449b844b1cc2 0x43c1c4893b00d6 0x15e070805708ea) (w 0x9140f188d90635 0x19cc38785b50d86 0x3960078675021e 0x74041813700ae))))))) (q (q (q (q (q (q (w 0xa6442d896080af 0x2594039894100d6 0x20c00e80e100ae 0x1ae5c28d7e80af) (w 0x5b444183c9119a 0x26040078073127e 0x220c474408380e6 0x32ec2d240e1801e)) (q (w 0x111431285490d2e 0x159c59d855d0de6 0x35408280e111a2 0xf2464982650b92) (w 0x17bc339870f0e6a 0x38600785b50106 0xa2c18b82d509a9 0x28d41c6839114aa))) (q (q (w 0xf24132867301c2 0x324c39a83fd09a6 0x2952070c00f06d2 0x1a5c12e880104fe) (w 0x321c4ac8199035a 0x3c339870f1106 0x234402d8f1481e3 0x134c070865f01e2)) (q (w 0xf2464983fd04ca 0x20c23a83690e6a 0x35fc1e4836880b7 0x15c471805b0742) (w 0x16e02b877f003a 0xc7416e844d1109 0xff46ca82ff04ca 0x43c39a87150792)))) (q (q (q (w 0x24da041c1371c4a 0x3c339871501ba 0x4dc07280830176 0x23c402b801d00b6) (w 0x16e007843e80af 0x3f3c424851518f9 0x2cfc0b689451e4a 0x167462f8a548107)) (q (w 0x79418a836d16fe 0x19c09c845903da 0x2cfc63890390106 0x169c6494083801e) (w 0x2ee39a8fcf1092 0x11640f18e4f11e5 0x5b433580670272 0x20c31790390176))) (q (q (w 0x20e007860b00e6 0xfe41fd8a0b062d 0x2ee03381ed1c86 0x258406ec88311ad) (w 0x64447280bb12b2 0x2ab205dc00f0306 0xe441fd8a5503ca 0x28d41fe8c5f04ca)) (q (w 0x19c1b487350792 0x2ec31788e50cd6 0x24fa041c08300e6 0x3c46689411106) (w 0x7404180568177 0x397c2668ef08107 0x20d43c585211cfa 0x19c3f680e1821e))))) (q (q (q (q (w 0x1b2c4e48e332072 0x396087813918a2 0x259438d86b302cd 0x3c6712800f0cde) (w 0x64425c866f1cf2 0x74041813701ca 0x211c195408380ae 0x25dc357887d10ce)) (q (w 0x39639a8c5f16fe 0xc4c0f681e506da 0x4e40658459062a 0x3de00780670cd6) (w 0x390c12782611885 0x19c33581ed1a96 0x3dc0c788ef01f3 0x3ee3058533026e))) (q (q (w 0x1cac05c88130855 0x3e40598f570036 0x19ac0f68d4b1c86 0x6e007873500ce) (w 0x23ac00d80dd12b1 0x14cc09b80f701f6 0x6e1b4800f0c16 0x2ce49b877f12c1)) (q (w 0x3e4051877f0681 0x6c0c281810166 0x4dc299860b01ee 0xc4c07283688037) (w 0x32c22c81e5062a 0x19ac299860b0272 0x6c317813700ce 0x57410540b3801e)))) (q (q (q (w 0x27a401d81790086 0x114618870f0766 0x1c8483386070cde 0x5fc47188c3001e) (w 0x614018403b91d2 0x6e00d80b30076 0x159c59d908f0419 0x15c00d801c8077)) (q (w 0x43c635401b8106 0x19bc0648e188087 0x1cac7ab4045801e 0x2a4405b80a70966) (w 0x23ba059c66b0e6a 0x4dc0338043008a 0x6c04180570252 0x9041624043803a))) (q (q (w 0x23ca022c60b00e6 0x29cc62d84e30e36 0x19bc303870f086e 0x1f7c46540c9801e) (w 0x6142ca88ef0192 0x11d42a3812f0bde 0x11403381391f82 0x43c02b80830086)) (q (w 0x23ba064c01d0036 0x3240228fc101e2 0x7400d808300ae 0x3c809401b8086) (w 0x198c22c831c803b 0x10e00783c903da 0x28d200dc01b11e1 0x3c01a40459702)))))) (q (q (q (q (q (w 0x6c47040359152 0x3c2aa86b680af 0x29bc4c18b9c8107 0x75404188f30e3e) (w 0x9c6028b4b067a 0x22a400782e30e1e 0x2ca064c0570107 0x19c62f90d10b9a)) (q (w 0x155a059c00f0cd6 0x408c40dd801e 0x32c3d687b90206 0x3f3c42481390fda) (w 0x3c033804f2072 0x58c29988e30003 0x3c09b80dd1802 0x32400d805706d2))) (q (q (w 0x6000837c81cb 0x41dc227831f0171 0x407588ef1796 0x19c02781390196) (w 0x26c46044001801e 0x205414a808f058e 0x3c17188d11196 0x28c04f88e8811f)) (q (w 0x61451280b3020a 0x309a04fc00f0c16 0x1c942b3803b00be 0xec04889328077) (w 0x23a400782e30e4a 0x4dc000808f013e 0x364299860b01ca 0x6c064805701ba)))) (q (q (q (w 0x8944664001801e 0x13c03b88ee8037 0x3f0c2a0403b801e 0x2b2463684150be2) (w 0x300449b80770896 0x364299870f0c16 0x32cc76c405f801e 0x230c5718185013a)) (q (w 0x4bc2f7859500be 0x4dc01d84750a8e 0x15c06c80dd0002 0x3c30585330192) (w 0x409b803b0062 0x37406c85330c16 0x600780c900ae 0x3740008073167d))) (q (q (w 0x23c4007805701b2 0x3c58b88a88003 0x23a400086830063 0x239402188ee8077) (w 0x1cc030860b11c2 0x2021c0010156 0x23a402180579786 0x2af4000403b8076)) (q (w 0x35c4633403b8076 0x238402b803b0002 0x100481d8f6c8087 0x1aac41e84a50e8a) (w 0x38ac7a28d391966 0x22c202fc7350322 0x401f83550112 0x174425d403f801e))))) (q (q (q (q (w 0x1cc0bd803f00ae 0x402187650076 0x1dbc15e8936807f 0x10c03083550112) (w 0x401d803f021e 0x12e40bd4057801e 0x4030807300ae 0xee01d803f0086)) (q (w 0xec01fcc670001 0x10e041803b91c2 0x15e00780ad0001 0x23a409b805f11e5) (w 0x1a0c46380570086 0x401d8a9f0ede 0x403088ef001e 0xfc000877b11c6))) (q (q (w 0xee0c68a908003 0xc460803f86ba 0x41a988bf116a 0x10e00785b50ce6) (w 0x227c66081af1649 0x7dc046804b0492 0x3c14085b50ce6 0x81c3b640578aee)) (q (w 0x19cc38780750b62 0x227a039c00f0b6a 0xd7203bc00d0102 0x20e4a988db0742) (w 0x2b0c137807300ed 0x16d4339870f087e 0x3041ae4073801e 0x1cc45a88c11522)))) (q (q (q (w 0x16d433980010e1e 0x228a039c00f0086 0x1d42d882d1101a 0x15c4a3826f00ee) (w 0xc38e88bf087e 0x1c3c2da804300e6 0x19cc1f985ef0002 0xfa021c00f11d2)) (q (w 0x1c006403f801e 0x1a143038d9b16d6 0xfc1b44073801e 0x1984664403f8d0a) (w 0x24f401b894e8113 0x3d145c8408f92a6 0x1cd465a840d1b5a 0x15f2048c36918b2))) (q (q (w 0x3eec1cf81351f26 0x251451a83c91926 0x23c05a809106da 0x4112860b167e) (w 0x4154246408f801e 0x439a83fd0d4e 0x14740174091801e 0x45c3df883a805f)) (q (w 0x18d416f860f08aa 0x3c9451d831d0d52 0xf240f68cb5006e 0x27600188f0806f) (w 0xfc0d9808911dd 0x1cc473860b036e 0x238400080030bde 0x23c0488368807f)))))))) (q (q (q (q (q (q (q (w 0x2384000803f0006 0x22a4474804311e2 0x3c0138056807f 0x3c33e85ef1152) (w 0x1cd401d874e8087 0x130444b403b801e 0x232c03b8e9300ea 0x9c140843f125a)) (q (w 0x19cc561826f0e1e 0x245202bc00f0b6a 0x16c4122838d007a 0x15c45886c3146a) (w 0x19f42da86730e1e 0x230201ec043001e 0x10e00780a3004e 0xc021803d11d1))) (q (q (w 0x62467c403d8002 0x39947338c0d1882 0xec13681b30446 0x1d3c33081ed1522) (w 0x182c0138073126e 0x434280030bde 0x10c454800f0e6a 0x238a02bc0010006)) (q (w 0xba039c00f004e 0x105c2798e7f138a 0x2dc2e680a72132 0x19ac11d90c51522) (w 0x182c497892d005f 0x22600780010e6a 0x9c45a802f1165 0x430587350112)))) (q (q (q (w 0xc0218057001e 0x3c248803d0002 0x22dc0138930805f 0xbe01f802f001e) (w 0xf645f80271271 0xbe007803f005e 0x20c2e88d711309 0xc33985b50502)) (q (w 0xfe007802f0002 0x1cd43358edd1ca5 0x35c449089990a32 0x10e2a380010c16) (w 0x26442668f1105e5 0x2e1c830839f1c12 0x643a5875306ea 0x10544b68e4d0d2e))) (q (q (w 0x89429a866b0cc2 0x254c4958519000a 0xc387803f0086 0xfe007802f0002) (w 0xfc4578d711181 0x23c401780010006 0x195c339803a807f 0xc49d85471326)) (q (w 0x10e0078001004e 0x14d45488473126d 0x264c38780430cc2 0x24bc28c80031276) (w 0x3c0008547004e 0xecc4478b068087 0x22c2d88079122a 0x1c3c339867d0d86))))) (q (q (q (q (w 0x22f202bc00f1162 0x198429a8a9108e6 0x195c28c870f00ae 0x230418888b3000a) (w 0x3c00088b50006 0xfc248802f0086 0x3c01f803d001e 0xf600088e6805f)) (q (w 0x2c482b87fd0561 0x2fdc131810b0bf6 0x28e45f1802d0802 0xdc2016c1910792) (w 0x31bc2fb85fb0b9a 0x39fc3718bd2807f 0xfc4ff8c9d014e 0x1d3c05b8a91213e))) (q (q (w 0xf430580ef0e6a 0x4c2017c00f005e 0x238401780438002 0x15e4d98a94805f) (w 0x64451a839f0695 0x3c38780568107 0xbe01788f080af 0x1bdc00786e714e9)) (q (w 0x1a242c6876f1632 0x226454800f005e 0x23cc1888d7102f5 0x23a4044803d0ede) (w 0x3c0178683162e 0x247c552892a8117 0x1dbc01e808b1252 0x2240308b1711d2)))) (q (q (q (w 0x22a4007802f0d06 0x3444683800c8113 0x20c479408b833a 0x28d41c680568107) (w 0xd543b788f30e6a 0x15e00786830ce6 0xf402b876f0105 0x15c55e802e80af)) (q (w 0x2892017c02f0112 0x38c079805f1796 0xbc47040578322 0x17e0078302805f) (w 0xc1a041c00f0611 0x3c40a4089801e 0x27e007830a811f 0x29f2053c00f05cd))) (q (q (w 0x3c38840ab801e 0x2c6007870e815b 0xbf2059c00f05c5 0x3c17240b5801e) (w 0x30600783ae8173 0x762064c00f0389 0x3c18040e5801e 0x3de007888c81e3)) (q (w 0x240207cc00f11f9 0x3c48440fb801e 0x3fe007891881fb 0x26b2080c00f1221) (w 0x3c4d84103801e 0x42e0078a36820f 0x1faa086c00f13c5 0x3c50f4111801e)))))) (q (q (q (q (q (w 0x45600787aa8227 0x29ea08bc00f0f19 0x3c5514119801e 0x4860078aae8237) (w 0x277a094c00f159d 0x3c247412b801e 0x4ce0078b4a8263 0x8ca09ac00f164d)) (q (w 0x3c4854137801e 0x5160078ac2827f 0x220a0a6c00f13ad 0x3c5dc414f801e) (w 0x556007909e82a3 0x2d620abc00f0a85 0x3c1c0415d801e 0x36600780d882cb))) (q (q (w 0x30120b3c00f17e1 0x3c3664169801e 0x5b600781d282d7 0xa5209dc00f0275) (w 0x3c19e4171801e 0x5e60078a9e82ef 0xafa0bdc00f06ad 0x3c1d9417f801e)) (q (w 0x6260078c868303 0xd520c5c00f03e1 0x3c339418d801e 0x9e0078026831f) (w 0x19d20cac00f06a5 0x3c13d4199801e 0x696007864a833f 0x13a0d3c00f0399)))) (q (q (q (w 0x3c19d404f801e 0x6ae00781c68353 0xa020d6c00f039d 0x3c35b41b5801e) (w 0x6e600788a4836f 0x1d9a0ddc00f1305 0x3c4c441bf801e 0x71e0078334838b)) (q (w 0x9ba0e4c00f08d5 0x3c22841cd801e 0x7460078458839f 0x13da0e9c00f0571) (w 0x2e4041400f801e 0x1dc03a85b10eda 0x18bc058819500b6 0x1de45485b5031e))) (q (q (w 0x26a017c02f11d5 0x23c40398573002e 0x9941b141d58ef2 0x32d435586a91476) (w 0x43ec42a87350792 0x7b43938003015e 0x75400080270382 0x1de01e8077005e)) (q (w 0x99437182dd0c45 0xf2451d840d0a2a 0x198439a81ed1e4a 0x1de03b88a883ab) (w 0x25b413482a31641 0x17c0e684c311ae 0x16d40ca81b5028a 0x15c20a2c027031e))))) (q (q (q (q (w 0x25dc5bf8391073e 0xc9c47741b5946a 0x8a46c7831c839b 0x2e0c15281e50342) (w 0xf2459f8a35036a 0x6d413f820e8343 0x2dfc353864d1dee 0x684303866f0e42)) (q (w 0x5142b983c9039a 0x1dc01780010006 0xbc01e80af06d2 0x2bc474802711c6) (w 0xba0a2c02f007a 0x22c20a2c1450382 0x230445b80910efe 0x18445f8773015e))) (q (q (w 0x1dc01e8145117a 0x74418e4077805e 0x63c2da803a828b 0x68404d88f08343) (w 0x23ba0e6c02f0ef2 0x182c473809103aa 0xbc0e081cd0002 0x3d641c88ebc8123)) (q (w 0x3cc071905703a2 0x19c81c813915ea 0xb5404140e38cd6 0x89c1fc81b3062e) (w 0x73603380b1155a 0x1de447880910135 0x19840a24091805e 0x3204dc3c903da)))) (q (q (q (w 0x17f46c5846501da 0x78c61c40ed8c9e 0x26c8808e0f01da 0x63c1a5818321fa) (w 0x182c342803b01ca 0x99435388e70162 0x2dfc64985c90e6a 0x400190fb0792)) (q (w 0x6d40f281cc8077 0xd9c071809b0cd6 0x2bc01d893f0342 0xc87d83c911ce) (w 0x4bc000860b0e4e 0x24403b83f3005e 0xbc3cf802f0382 0x3446ca402f91c2))) (q (q (w 0xb741c8904d0f8e 0x97201dc99d094a 0x29c00640778172 0x26e14389508123) (w 0xba051c0a31271 0x16c00640a781ba 0x1cd401f8a9081a3 0x22e40bb8164807f)) (q (w 0x2c43058059007e 0x13c81c872507e6 0x415a01fc0a7005e 0x3644b081c91caa) (w 0x16f206ec0a7005e 0x3cc06480dd2132 0x1fb43f887d7007e 0x182c81c88491f9e))))))) (q (q (q (q (q (q (w 0x29c017803d009e 0x5dc5538e00807f 0xbc39280b30266 0x3c0dd83c11922) (w 0xbc39280b102ee 0xfe01f83f31152 0x395402a83f50369 0x1f5c06487f120ae)) (q (w 0x182c3a780f30fda 0x3f3c42490390e6a 0xbc027803d007e 0x29c06c8e9f014e) (w 0xfe4788043005e 0xbc01f8dd51151 0x156083800c8087 0x1dbc47980570052))) (q (q (w 0x10c47588ef11ca 0xf418780d90166 0xfc0bc800b09b2 0xfc3bc80a7005e) (w 0x25b4167896e8017 0x26c053802f01b2 0x2c47440298002 0x2c1c0cb88ea8017)) (q (w 0xa201fc02f009e 0x401e803f013a 0x2c1c47540018016 0xbc000804f0ef2) (w 0x2f0c000400b8016 0x2e47180018016 0xb1c0cf812700a9 0xbc059808f02e2)))) (q (q (q (w 0x4474872511c6 0x5b449b4029805e 0xf400286610cd6 0x4053802f01b2) (w 0x2a000c02911e2 0x23c2000c0010ef6 0x23bc47188e1002e 0x5842aa81748017)) (q (w 0x31ec011813d0312 0xcc2338d5b0ac2 0x27a400587211a9e 0x3f429280ad14e6) (w 0xa609581950ada 0x447685b311c1 0x18bc139810511c6 0xa43d2800b0b46))) (q (q (w 0x2b4095856d032a 0x54a014c8a90a4a 0x59c0dc802f82e6 0x1494056822f1902) (w 0x409589e90ada 0xfe65288c2807b 0xcc0b58167005d 0x27a401e800b1a9e)) (q (w 0x2e095856d0a4a 0x2c017c03f11c5 0x2e47480291152 0x239a014c67900a1) (w 0x33c470400b8016 0x2c4718001022e 0x79c86c400b91d6 0xce06f8cb301d6))))) (q (q (q (q (w 0x22201ac7550069 0x6a42aa803d815a 0x40598035022e 0x69c041403591ce) (w 0x309c0b24043815a 0x2a028c1a90086 0x142005c8e9006a 0xd639280ad0166)) (q (w 0x562005c00b11d5 0x3274472822d0b26 0x65439a8225026a 0x41e488ed1152) (w 0x2a6c0af8a8c80a3 0xa44728cff0e6a 0x358401b889311de 0x23b447083c900a2))) (q (q (w 0xde00580011152 0x42ec3198c6900bd 0x2340038029032a 0x23b45d180bf0cce) (w 0xf2400086571152 0x1e47080370eaa 0xa661d8ce10b49 0x2382003c00711d5)) (q (w 0x23ac0008117005a 0x1e478800b000e 0xb60c88ce11c79 0x1e2a003c00711c5) (w 0x2dc0aa8bd70316 0x3bc39a8a3519c2 0x5545ef403781e6 0x1cd451a80b7006e)))) (q (q (q (w 0x2cbc198403781de 0x14639280b300b2 0x17c1c181ab04b9 0x1560dc800d0242) (w 0x31c02a838d04f1 0x714454800f035a 0x1c9429987550352 0x5dc45440558002)) (q (w 0x23b2028c05100af 0x1d143a7408f8002 0x199c3ff84a50e6a 0x1442e985fb011e) (w 0x1460278be31f9e 0x152053c04f0bed 0x4d461b405180a2 0x23b43d39099045a))) (q (q (w 0x13c5f180a70ba6 0x14408b81a90002 0x23ac00080070016 0x1e47488f111c6) (w 0x32005c199080d 0x2a028c15d0372 0xf2005c07903fe 0x6640598725038e)) (q (w 0x23940c28032807b 0x2c12e40339186 0x3404480b90356 0x6040a680d7034e) (w 0x92a005c0ad0332 0x68c03880a50da6 0x23945d180631126 0x3415a81ff0016)))))) (q (q (q (q (q (w 0x6ac0d380b904ba 0x6040a68089027e 0x2b40cc88c301ae 0x11da005c0010a4a) (w 0x20f43f888ef017e 0xe9c1ca8699188a 0x23b42e485cd0ba6 0xcc2fb8a351522)) (q (w 0x2384000818502c6 0x32005c03d0016 0x2c4734033834e 0x2e475800700fa) (w 0x1c01ec11700f9 0x18e08b88a880ab 0x23ac00080550015 0x15603e80068017))) (q (q (w 0xdc05b815512ed 0x23b40b187350e9e 0x401383f3100a 0xde0058055000e) (w 0x23b202ac16d11c1 0x66402a8001026a 0x23ac003800b006e 0x23ac000803c8017)) (q (w 0x23c4474800b000e 0x2e1f08030800f 0xf244ff80e90059 0x238c47388ef11ca) (w 0x231c0038061011e 0x63438b87310aea 0x1c00580ab07c2 0x4dc0d38afc8017)))) (q (q (q (w 0x63405581c501f6 0xe34085402d8e2e 0xb400588e08063 0x2e47480070eaa) (w 0x253420e80311469 0x15d44a0865b118e 0x1c5c0c683e10e62 0x25844af89550156)) (q (w 0x2c000800700c2 0x2c3bd80068017 0x4016c0630017 0x1a3c018c00702f6) (w 0x1c2ba87170156 0xf60918136806f 0xabc0c98a39123e 0x1563aa808b1132))) (q (q (w 0x1cd402a8b850e9d 0x22cc2bc817b07e2 0x2ac01b892d022e 0x400387170016) (w 0x22c6b08892806f 0xf2423a857907e2 0x2ac38b803d11c2 0x1c00588e30eaa)) (q (w 0x401b8031005a 0x2c08b807d005e 0x1e47488eb0002 0x5447fd845f0019) (w 0xe4773849b01ee 0x1dc08c400b8b06 0xb632a82a9037e 0xbe470804f160d))))) (q (q (q (q (w 0xc6595817302fd 0xba01bc0ff03bd 0xbe47180071ae2 0xbc00383f3003d) (w 0x7e6ba81de800f 0x2e52003c00711d5 0x6f402e86e50a3e 0x115a017c7910222)) (q (w 0x397c09c84cd00ce 0xe671981090a42 0x43c63889c901c1 0x12c08e8032807b) (w 0x6c4046805308c6 0x6542b9850f0936 0xa2c61c84028067 0x1cd41fe83c917ee))) (q (q (w 0x23a40a788c28097 0x1560038053994a 0xca02ec1951931 0x4d4472403381ea) (w 0xcc0ca808f11ce 0xa2019c007061e 0x1c9419888e50782 0x16447380b3018e)) (q (w 0x1c0ca85ef11c2 0x23a402a808f0066 0x4c0158f268067 0x79411482231476) (w 0x5c0da85b3054a 0x4e04786670792 0x6d42e4862f02b5 0x6b419983c112ee)))) (q (q (q (w 0x48c0bb8fcf001e 0x15cc059804f0e4a 0x15cc00988e1000e 0x22a44748033000e) (w 0x3c0e08006801f 0x1be2007c8a900e6 0x180c0798ebb07b6 0x338401d81b50a36)) (q (w 0x25dc2698e170096 0x2f7c39a826516fe 0x4e1e4800f011e 0x1b942ae8313166d) (w 0xec06a859b020a 0x3294206824d0176 0x134c2e485ef0c06 0x1cd41328b7f12ee))) (q (q (w 0x1042b3808f0792 0x1c007801311ce 0x2e0c0828f72802f 0x53c00b8a350b66) (w 0x25dc2e4801311ce 0x4e1e4808f000e 0x128c7e3839114a9 0x338402582650b4a)) (q (w 0x3c00385ef16fe 0x5e39a83c9011e 0x1040a7806b0175 0x1964332801711ce) (w 0x1c2f783c90026 0x1a009c00f011e 0x30402f4017812a 0x214006876d034e))))))))) (q (q (q (q (q (q (q (w 0xac09280da8057 0x1c2b787551186 0x3bc47081c50352 0x112015c3f3002e) (w 0xce0038921029e 0xfcc019803511cd 0x30ec0e18e308067 0x17bc48f8abb0052)) (q (w 0x338439a8a9b000e 0x70c4ce40358002 0xa420e8c3b0796 0x2a6c00385ef11ca) (w 0x13c4248ce10e6a 0xac0198029806a 0xae0078013011e 0x72a019c59720ad))) (q (q (w 0x118419f8aed0dfe 0xd62b786791ab2 0x1fc401a803311dd 0x238402788491f9e) (w 0x1cd454d8007002e 0x1c02988e6802f 0x3c01580170052 0x1a007c013011e)) (q (w 0x3c009c8e30efe 0xa8c47d400f91d2 0x13c09c8403009a 0xcbc1e08333020a) (w 0x2cc0d48723040a 0x1de400788f0802f 0x1de4003400f800e 0xae0ca88a88053)))) (q (q (q (w 0x239c019c0ad1931 0x3c00380af0056 0x22a201ac8a9007e 0xd6478803500e6) (w 0x3c1c2d9863b1e25 0x238401dc6cf0792 0x238c0078dc9011e 0x3c087803a8083)) (q (w 0x444372403b811e 0x3a943f6851f1ce6 0x93420684d7133a 0x5c42488ef0c06) (w 0xec1f98041009e 0x23c00787351536 0xd647880350026 0x199c64985d701a5))) (q (q (w 0x15c470800f011e 0xcc01f4045806a 0x239c02280071152 0xce0078007015e) (w 0x135c7528e73005d 0x23c3338603049a 0x1fc43f6800f0e6a 0x370c3f2801c805f)) (q (w 0x1fb441d802f0072 0x38cc00380af0fe6 0x2124007808f0cce 0x1cd454d804f1f9e) (w 0xfcc020803b011e 0x2ff2003c0350066 0x1e440de8227002a 0x3e3f987f1105e))))) (q (q (q (q (w 0x73c049827703bd 0x5600080ad02fa 0x1e47880070025 0x4e000801f013d) (w 0x7e00080370105 0x61a003c029000d 0x2346fd4029834e 0x44460402f832a)) (q (w 0xda2019c007116e 0x1c25f4035800e 0xe601a88f0806f 0x23ca01bc7e9006d) (w 0x117c08d403b800e 0x2c24d849d02e6 0x23453984ad09fe 0x6542c189f1005e))) (q (q (w 0x3df2005c1b1015a 0x213c41285f71a76 0x196430186cb19a6 0x26c00588a8805f) (w 0xe40478659000a 0x64c017400b800e 0x2e00588e4805f 0x13bc67582f51f7d)) (q (w 0x180c66b802f00d2 0x17201fc0070cb2 0xfc47588a9015a 0xe4002809b0016) (w 0x2e003808f0cb2 0x6542c1802f0049 0x89401f88a70036 0x960038e248037)))) (q (q (q (w 0x26c005801b11d6 0x23c32c8039000a 0x40f2005c8e1000e 0x194017806d0f3a) (w 0x64466981391392 0x1c32c8a4b021e 0x2c470800706f6 0x2e4788039011e)) (q (w 0x6e006810d1605 0x22a450c869302c9 0x6a405980ad0086 0xf9c0f5402f800e) (w 0xe638f81a90166 0x6e38f80ad0035 0x6c1018101065d 0x1c7c01c801b8232))) (q (q (w 0xfcc05680430076 0x6a4059862f0c12 0xda2005c0010016 0xc7708005800a) (w 0x1c317800b0136 0x10c00d400b8002 0x1c7c0d480b3015a 0x2c478401b8072)) (q (w 0x362c4f481308017 0x2c47740399f92 0x16c1188038807f 0x2b401688330a52) (w 0x230c0158003007e 0xfe11282b68057 0x66a015c03b0056 0x8040b788e51746)))))) (q (q (q (q (q (w 0x3407c81410252 0x20403a805105de 0x1954359802d009a 0x1c6c0018195015a) (w 0xac00588ef0002 0xfc45488c30076 0x44474400d8076 0x3a3427585528057)) (q (w 0x43c32a84fd0b92 0xd401d800b11de 0x3647888e1001a 0x1c4b6802f0005) (w 0x20401481b8805b 0xde46ed88a91432 0x6a4059802d040a 0x6c0014029800e))) (q (q (w 0x4003860912da 0xfcc0058029002e 0x74c4b54003801a 0x2c006800312de) (w 0x1dbc01d4003800e 0xec3ba88e30006 0x1c3b7809a8007 0x440a189468017)) (q (w 0xf1c1e18036801b 0x226c0ce8a2e802f 0x5c18e8d61020a 0x24fc30181ed1a66) (w 0x1a9200bc0030cce 0x1174741820f0526 0x5c1b686791b16 0x12b426284ff0d72)))) (q (q (q (w 0x24fc2c18a7313e2 0x3405680a312b6 0x3600380030002 0x164c2c190410295) (w 0x934007401782c6 0xc6c1e383c30dba 0x39c00b8105063a 0x7b473e8d3311c6)) (q (w 0x2394001865d1ea6 0x2c047800d11e2 0x238c0738002801f 0x410433c8da8802f) (w 0x29cc25684ff11de 0x23942c189f1015a 0x5e0018667002e 0x7c10782350d49))) (q (q (w 0xacc22e87011d06 0x31fc2568a6d1a8e 0x27c438d86b30cf2 0x26844a3896b14e6) (w 0x2b4006800f002e 0xc000800b011e 0xcc45f400d9152 0x5e11288c2801f)) (q (w 0xec00688eb11c6 0x1dbc470807d11d6 0x1fc0d7400d8076 0x2cac77381730037) (w 0x47c091893f0b06 0x5dc0db8165003e 0x1c7c05980ad004e 0xc2007c00f0006))))) (q (q (q (q (w 0x67405e40298b06 0x46414d80291132 0x230c00180ad003e 0x101411282a3055e) (w 0x840db838d009e 0x2cc0568177003e 0x6a016c00302d2 0x26a449681030052)) (q (w 0x3c2a388eb005a 0x7c09d811f036e 0x27cc197802702ca 0x1c7c00580ad01fe) (w 0x340bb80b30076 0xec3b788a90006 0x1fb2005c03b0ee6 0x1b2c628803d2072))) (q (q (w 0xc08b810f0322 0xec47082e10002 0xea006c8eb0016 0x645fe400f8592) (w 0x3c8c2ce8217176a 0x2cc0f18fe50782 0x42408281912072 0x40018667022e)) (q (w 0x4240c88e33003a 0xc08b88ed0cce 0x1bfc01c40198002 0x6e00388ef010e) (w 0x6400d81e30039 0x64471988ed0cce 0x45c084803b02c6 0x6e00080030016)))) (q (q (q (w 0x2674013cac70bf5 0x180c66986e50e72 0xa600186672072 0x199c01480271df1) (w 0x397c26688ed0006 0x272408a8521019a 0x644719801b1a72 0x40b1800b022e)) (q (w 0x3411288c30006 0x23ac006816d11c6 0x592005c8e5001e 0x1c4c056801f149e) (w 0x3600181790166 0x2e47380250015 0x1240c486ff0815 0x6940ef8c81008e))) (q (q (w 0x44c1ad8b67025a 0x3e0018001015a 0x11040118ecf1909 0x12b47fd81570e82) (w 0x2a200dc00113d2 0x141c26f80c50132 0x8e0508d9f0036 0x51c03d806f01a1)) (q (w 0x3fec0ab4027815a 0x314220850713d2 0xfa45d4829f012e 0x2840138d9f0046) (w 0x9e00080ad0312 0x321400d84e90e11 0x9643a1821d03be 0xc0a4802301e2))))))) (q (q (q (q (w 0x24400f401b8002 0xc0a3807b00de 0xe0c00490808047 0xd84009801503be) (w 0x52400d80b501e2 0x260008003015a 0x245b381a503bd 0x224c00780270046)) (q (w 0x230c47780e70b26 0xfcc05680c31152 0x89423a886f0022 0x400188eb0056) (w 0xec00588e1000e 0x2f2004c03b0592 0xa8c14d88930b26 0x4ec0108405065e))) (q (q (w 0x46423786f113e6 0x6cc13a8165003e 0x2b40b48177036e 0x13c38f80b307e6) (w 0xc0b1847510de 0x23ac00b88a90002 0xec00580090592 0x124c1868a248013)) (q (w 0x3e0088003025e 0x400184b9022d 0x2c478806111c2 0x2c01d800f11d6) (w 0x11145a4400f8012 0x2fb40f188ef0c02 0x45400e80191f6e 0x1c7c08b8e3311da)))) (q (q (w 0x4e4065847510de 0xc027800b00ce 0xec47582250002 0x23c2005c009001e) (w 0x151c09783f3001a 0x23ac0008003022e 0xec004800f0016 0x24170803a8013)) (q (w 0x14cc004c02511ce 0x25a433380048017 0x40018009000e 0x2c04e800712de) (w 0x3b0ede 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h15 h28 h44 h46 h58 h59 h62 h64 h79 h120 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749861 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,(R u1 Z3 1),(R u1 Z3 1)⟩,Z969,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2488⟩,⟨⟨Z181,Z3822,Z181,Z181⟩,(R u21 Z1130 21),Z1831,Z2683⟩,⟨⟨(R u10 Z481 10),Z4025,(R u10 Z481 10),(R u10 Z481 10)⟩,Z1325,Z2044,(R u121 Z2943 121)⟩,⟨Z788,(R u85 Z1482 85),Z2263,(R u128 (R Z3313 u126 126) 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3611,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1010 u28 28) u148 148),Z1728,Z2586⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z3911,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u85 Z1170 85),(R u37 Z1875 37),(R u120 Z2792 120)⟩,⟨⟨Z547,Z4054,Z547,Z547⟩,Z1372,(R u57 Z2080 57),(R u121 Z3039 121)⟩,⟨Z816,(R u62 Z1516 62),(R (R Z2299 u46 46) u173 173),Z3372⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3665,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1031,(R Z1761 u97 97),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z402,Z3939,Z402,Z402⟩,Z1219,(R u101 Z1938 101),Z2851⟩,⟨⟨Z600,Z4105,Z600,Z600⟩,Z1425,(R Z2167 u74 74),(R u121 Z3143 121)⟩,⟨(R Z904 u17 17),Z1553,Z2370,Z3445⟩⟩,⟨⟨⟨Z158,Z3755,Z158,Z158⟩,(R u21 Z1077 21),Z1799,Z2656⟩,⟨⟨(R u10 Z462 10),(R (R Z3965 u15 15) u79 79),(R u10 Z462 10),(R u10 Z462 10)⟩,(R Z1256 u17 17),(R u101 Z1995 101),(R u57 Z2927 57)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4134,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1441,Z2220,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z934 u81 81),Z1586,Z2413,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3560,(R u65 Z21 65),(R u65 Z21 65)⟩,Z980,Z1646,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨Z185,Z3854,Z185,Z185⟩,(R u21 Z1141 21),(R (R Z1843 u44 44) u164 164),Z2687⟩,⟨⟨Z516,Z4034,Z516,Z516⟩,(R Z1338 u74 74),(R u120 Z2049 120),(R u121 Z2975 121)⟩,⟨Z792,(R u85 Z1493 85),Z2267,Z3320⟩⟩,⟨⟨⟨Z88,Z3633,Z88,Z88⟩,(R (R Z1014 u28 28) u148 148),(R Z1735 u33 33),Z2591⟩,⟨⟨Z336,(R (R Z3919 u15 15) u79 79),Z336,Z336⟩,Z1190,(R u101 Z1891 101),Z2823⟩,⟨⟨(R Z559 u79 79),Z4058,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1381,(R u121 Z2100 121),(R u128 Z3090 128)⟩,⟨Z820,Z1521,(R u101 Z2311 101),Z3412⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3689,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1039,Z1771,Z2639⟩,⟨⟨Z406,Z3945,Z406,Z406⟩,(R u120 Z1223 120),(R u37 Z1960 37),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨(R Z612 u74 74),Z4113,(R Z612 u74 74),(R Z612 u74 74)⟩,Z1429,Z2183,(R u62 Z3167 62)⟩,⟨Z921,Z1560,Z2382,Z3469⟩⟩,⟨⟨⟨Z162,Z3767,Z162,Z162⟩,(R u21 Z1082 21),Z1809,Z2663⟩,⟨⟨(R u10 Z469 10),(R (R Z3971 u15 15) u79 79),(R u10 Z469 10),(R u10 Z469 10)⟩,(R u121 Z1274 121),(R u101 Z1999 101),(R u121 Z2931 121)⟩,⟨⟨(R u10 Z683 10),Z4147,(R u10 Z683 10),(R u10 Z683 10)⟩,Z1446,Z2251,(R u128 Z3247 128)⟩,⟨Z943,(R Z1600 u79 79),(R Z2430 u79 79),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3601,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R Z985 u81 81),(R u128 Z1652 128),Z2551⟩,⟨⟨Z191,Z3896,Z191,Z191⟩,(R Z1154 u151 151),Z1853,(R u120 Z2691 120)⟩,⟨⟨Z528,Z4040,Z528,Z528⟩,Z1353,Z2055,(R u121 Z2982 121)⟩,⟨Z796,(R u62 Z1504 62),Z2271,Z3325⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3642,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1018,Z1752,Z2600⟩,⟨⟨Z372,Z3925,Z372,Z372⟩,(R Z1205 u56 56),(R u37 Z1906 37),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨(R u10 Z566 10),Z4069,(R u10 Z566 10),(R u10 Z566 10)⟩,Z1390,(R Z2112 u97 97),Z3102⟩,⟨(R Z828 u79 79),Z1537,(R u101 Z2320 101),Z3418⟩⟩,⟨⟨⟨Z147,Z3694,Z147,Z147⟩,(R u21 Z1046 21),Z1782,Z2644⟩,⟨⟨(R u1 Z417 1),Z3951,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u120 Z1227 120),(R u37 Z1971 37),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z616,Z4121,Z616,Z616⟩,Z1433,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R u62 (R (R Z3183 u46 46) u58 58) 62) u190 190)⟩,⟨Z925,(R Z1574 u15 15),Z2388,Z3473⟩⟩,⟨⟨⟨Z173,Z3800,Z173,Z173⟩,(R u85 Z1104 85),(R Z1814 u97 97),Z2675⟩,⟨⟨(R u10 Z473 10),(R (R Z3978 u15 15) u79 79),(R u10 Z473 10),(R u10 Z473 10)⟩,Z1288,Z2020,(R u121 Z2935 121)⟩,⟨Z711,(R u21 Z1456 21),Z2255,(R u128 Z3297 128)⟩,⟨Z953,(R Z1605 u79 79),Z2444,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3606,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,Z992,Z1724,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z287,Z3906,Z287,Z287⟩,(R u85 Z1166 85),Z1868,(R u62 Z2770 62)⟩,⟨⟨(R Z538 u15 15),Z4047,(R Z538 u15 15),(R Z538 u15 15)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u57 Z2067 57),(R u121 Z3029 121)⟩,⟨(R Z800 u15 15),Z1512,Z2276,Z3351⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1022,Z1756,Z2610⟩,⟨⟨(R Z376 u136 136),Z3931,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u120 Z1215 120),(R u101 Z1932 101),(R u120 Z2840 120)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4076,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,Z1421,Z2154,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z897,(R Z1548 u126 126),Z2359,Z3425⟩⟩,⟨⟨⟨Z151,Z3750,Z151,Z151⟩,(R u85 Z1062 85),(R Z1791 u33 33),Z2649⟩,⟨⟨(R u65 Z447 65),Z3958,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1242 57),(R Z1983 u167 167),(R u57 Z2923 57)⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4126,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1437,Z2214,Z3231⟩,⟨Z929,(R Z1579 u15 15),(R Z2404 u15 15),Z3493⟩⟩,⟨⟨⟨Z177,Z3817,Z177,Z177⟩,(R u85 Z1109 85),Z1821,(R u120 Z2679 120)⟩,⟨⟨(R u10 Z477 10),Z4019,(R u10 Z477 10),(R u10 Z477 10)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2029,(R u121 Z2939 121)⟩,⟨(R Z720 u74 74),(R u21 Z1464 21),Z2259,(R u128 (R u120 Z3307 120) 128)⟩,⟨(R Z959 u17 17),Z1614,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3555,(R u1 Z9 1),(R u1 Z9 1)⟩,Z970,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2490 57)⟩,⟨⟨Z182,Z3823,Z182,Z182⟩,(R u21 Z1131 21),(R (R Z1839 u44 44) u164 164),(R u120 Z2684 120)⟩,⟨⟨(R u10 Z484 10),Z4026,(R u10 Z484 10),(R u10 Z484 10)⟩,(R Z1335 u74 74),(R u120 Z2045 120),(R u121 Z2944 121)⟩,⟨Z789,(R u85 Z1487 85),Z2264,Z3317⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3612,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1011 u28 28) u148 148),Z1729,Z2588⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3915,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1182,(R u37 Z1879 37),Z2798⟩,⟨⟨Z548,Z4055,Z548,Z548⟩,Z1375,(R Z2086 u33 33),(R u121 Z3040 121)⟩,⟨Z817,(R u62 Z1518 62),(R u101 Z2304 101),Z3375⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3666,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1036,(R Z1763 u97 97),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z403,(R (R Z3940 u15 15) u79 79),Z403,Z403⟩,Z1220,(R u101 Z1941 101),(R Z2858 u117 117)⟩,⟨⟨Z601,Z4106,Z601,Z601⟩,Z1426,(R Z2168 u74 74),(R u121 Z3144 121)⟩,⟨(R Z906 u17 17),Z1554,Z2373,Z3446⟩⟩,⟨⟨⟨Z159,Z3756,Z159,Z159⟩,(R u21 Z1078 21),Z1800,Z2657⟩,⟨⟨(R u10 Z463 10),(R (R Z3966 u15 15) u79 79),(R u10 Z463 10),(R u10 Z463 10)⟩,(R u121 Z1265 121),(R u101 Z1996 101),(R u57 Z2928 57)⟩,⟨⟨Z671,Z4138,Z671,Z671⟩,Z1442,Z2221,(R (R Z3237 u59 59) u191 191)⟩,⟨Z936,Z1588,Z2414,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3561,(R u65 Z25 65),(R u65 Z25 65)⟩,Z981,(R u128 Z1648 128),Z2541⟩,⟨⟨Z186,Z3866,Z186,Z186⟩,(R u21 Z1142 21),(R (R Z1844 u44 44) u164 164),Z2688⟩,⟨⟨Z520,Z4035,Z520,Z520⟩,(R Z1339 u74 74),Z2050,(R u121 Z2976 121)⟩,⟨Z793,Z1496,Z2268,Z3321⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3635,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1015 u28 28) u148 148),(R Z1737 u33 33),Z2592⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3922,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1193,(R u101 Z1895 101),Z2824⟩,⟨⟨(R Z560 u79 79),Z4064,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1384,(R u121 Z2102 121),(R u128 Z3091 128)⟩,⟨Z821,Z1527,(R u101 Z2313 101),Z3413⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3690,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1040,Z1773,Z2641⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3946,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,(R u120 Z1224 120),(R u37 Z1961 37),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R Z613 u74 74),Z4114,(R Z613 u74 74),(R Z613 u74 74)⟩,Z1430,Z2188,(R (R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨Z922,Z1562,Z2383,Z3470⟩⟩,⟨⟨⟨Z163,Z3769,Z163,Z163⟩,(R u21 Z1083 21),Z1810,Z2667⟩,⟨⟨(R u10 Z470 10),(R (R Z3972 u15 15) u79 79),(R u10 Z470 10),(R u10 Z470 10)⟩,(R u121 Z1277 121),Z2009,(R u121 Z2932 121)⟩,⟨⟨(R u10 Z688 10),Z4151,(R u10 Z688 10),(R u10 Z688 10)⟩,Z1447,Z2252,Z3252⟩,⟨Z944,(R Z1602 u79 79),(R Z2432 u79 79),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3602,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z988 u81 81),Z1653,Z2553⟩,⟨⟨(R Z270 u5 5),(R (R Z3897 u15 15) u79 79),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1156 85),Z1865,(R u120 Z2692 120)⟩,⟨⟨Z532,Z4041,Z532,Z532⟩,Z1355,(R u120 Z2056 120),(R u121 Z3026 121)⟩,⟨Z797,(R u62 Z1507 62),Z2272,Z3326⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3644,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1019,Z1753,Z2604⟩,⟨⟨Z373,Z3928,Z373,Z373⟩,(R Z1206 u56 56),(R u37 Z1908 37),(R u120 Z2837 120)⟩,⟨⟨(R u10 Z567 10),Z4070,(R u10 Z567 10),(R u10 Z567 10)⟩,Z1391,Z2117,Z3105⟩,⟨Z883,Z1538,(R u101 Z2322 101),Z3420⟩⟩,⟨⟨⟨Z148,Z3696,Z148,Z148⟩,(R u21 Z1050 21),Z1785,Z2645⟩,⟨⟨(R u1 Z420 1),Z3952,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u120 Z1228 120),(R u37 Z1972 37),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨(R Z617 u74 74),Z4123,(R Z617 u74 74),(R Z617 u74 74)⟩,Z1434,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨Z926,(R Z1576 u15 15),Z2390,Z3488⟩⟩,⟨⟨⟨Z174,Z3810,Z174,Z174⟩,(R u85 Z1106 85),(R Z1817 u97 97),Z2676⟩,⟨⟨(R u10 Z474 10),(R (R Z3980 u15 15) u79 79),(R u10 Z474 10),(R u10 Z474 10)⟩,(R u10 Z1294 10),Z2022,(R u121 Z2936 121)⟩,⟨Z713,(R u21 Z1458 21),Z2256,(R u128 (R u120 Z3298 120) 128)⟩,⟨Z954,Z1606,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3608,(R u1 Z45 1),(R u1 Z45 1)⟩,Z993,Z1725,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z288,Z3908,Z288,Z288⟩,(R u85 Z1167 85),Z1869,(R u62 Z2771 62)⟩,⟨⟨Z541,Z4049,Z541,Z541⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u57 Z2070 57),(R u121 Z3036 121)⟩,⟨(R Z801 u15 15),(R u62 Z1513 62),(R u37 Z2287 37),Z3352⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1026,Z1757,Z2613⟩,⟨⟨(R Z377 u136 136),Z3932,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1216,(R u101 Z1933 101),(R u120 Z2841 120)⟩,⟨⟨Z596,Z4078,Z596,Z596⟩,Z1422,Z2164,(R u57 Z3117 57)⟩,⟨Z898,(R Z1549 u126 126),Z2362,Z3427⟩⟩,⟨⟨⟨Z154,Z3752,Z154,Z154⟩,(R u85 Z1066 85),Z1796,Z2650⟩,⟨⟨(R u65 Z450 65),Z3960,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1245 57),(R u101 Z1985 101),(R u57 Z2924 57)⟩,⟨⟨Z650,Z4130,Z650,Z650⟩,Z1438,Z2217,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z930 u81 81),Z1580,(R Z2406 u15 15),Z3495⟩⟩,⟨⟨⟨Z178,Z3818,Z178,Z178⟩,(R u85 Z1111 85),Z1822,(R u120 Z2680 120)⟩,⟨⟨(R u10 Z478 10),Z4022,(R u10 Z478 10),(R u10 Z478 10)⟩,Z1315,(R Z2034 u56 56),(R u121 Z2940 121)⟩,⟨(R Z722 u74 74),(R Z1470 u157 157),Z2260,(R u128 (R u120 Z3308 120) 128)⟩,⟨(R Z962 u17 17),Z1620,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3557,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z971,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨Z183,Z3824,Z183,Z183⟩,(R u21 Z1133 21),(R (R Z1840 u44 44) u164 164),(R u120 Z2685 120)⟩,⟨⟨Z512,Z4027,Z512,Z512⟩,Z1336,Z2046,(R u121 Z2945 121)⟩,⟨Z790,(R u85 Z1488 85),Z2265,Z3318⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1012 u148 148),Z1732,Z2589⟩,⟨⟨Z332,Z3917,Z332,Z332⟩,Z1187,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2804 u117 117) u126 126)⟩,⟨⟨Z554,Z4056,Z554,Z554⟩,Z1377,(R u121 Z2093 121),(R u121 Z3041 121)⟩,⟨Z818,(R u62 Z1519 62),(R u101 Z2307 101),Z3382⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3668,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1037,Z1765,Z2630⟩,⟨⟨Z404,Z3943,Z404,Z404⟩,(R u120 Z1221 120),Z1958,(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z609,Z4107,Z609,Z609⟩,Z1427,(R Z2169 u74 74),(R u121 Z3150 121)⟩,⟨(R Z908 u17 17),Z1557,(R Z2376 u126 126),Z3447⟩⟩,⟨⟨⟨Z160,Z3757,Z160,Z160⟩,(R u21 Z1080 21),Z1801,Z2661⟩,⟨⟨(R u10 Z465 10),(R (R Z3969 u15 15) u79 79),(R u10 Z465 10),(R u10 Z465 10)⟩,(R u121 Z1268 121),(R u101 Z1997 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z674,Z4140,Z674,Z674⟩,Z1443,Z2222,(R u128 Z3245 128)⟩,⟨Z941,Z1592,Z2420,Z3505⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3598,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z982,(R u128 Z1650 128),Z2547⟩,⟨⟨Z187,Z3868,Z187,Z187⟩,(R u21 Z1143 21),Z1845,Z2689⟩,⟨⟨Z521,Z4038,Z521,Z521⟩,(R Z1340 u74 74),(R u120 Z2053 120),(R u121 Z2980 121)⟩,⟨Z794,Z1500,Z2269,Z3322⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1016,Z1749,Z2593⟩,⟨⟨Z353,Z3923,Z353,Z353⟩,Z1194,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2827 u53 53) u56 56)⟩,⟨⟨(R Z564 u79 79),Z4067,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1388,(R u121 Z2106 121),(R u128 Z3095 128)⟩,⟨Z822,Z1529,(R u101 Z2316 101),Z3415⟩⟩,⟨⟨⟨Z141,Z3691,Z141,Z141⟩,Z1041,Z1774,Z2642⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z3949,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,Z1225,(R u37 Z1969 37),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨(R Z614 u74 74),Z4115,(R Z614 u74 74),(R Z614 u74 74)⟩,Z1431,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z923,Z1566,Z2385,Z3471⟩⟩,⟨⟨⟨Z164,Z3773,Z164,Z164⟩,(R u21 Z1085 21),Z1811,(R Z2670 u56 56)⟩,⟨⟨(R u10 Z471 10),(R (R Z3973 u15 15) u79 79),(R u10 Z471 10),(R u10 Z471 10)⟩,(R u121 Z1280 121),Z2011,(R u121 Z2933 121)⟩,⟨⟨(R (R Z695 u46 46) u142 142),Z4153,(R (R Z695 u46 46) u142 142),(R (R Z695 u46 46) u142 142)⟩,(R u21 Z1449 21),Z2253,Z3263⟩,⟨Z945,(R Z1603 u79 79),(R Z2434 u79 79),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3603,(R u1 Z39 1),(R u1 Z39 1)⟩,Z989,Z1712,Z2560⟩,⟨⟨(R Z272 u5 5),Z3902,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1157 85),Z1866,Z2693⟩,⟨⟨(R Z533 u15 15),Z4042,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1358,(R u120 Z2057 120),(R u121 Z3027 121)⟩,⟨(R Z798 u15 15),(R u62 Z1510 62),Z2274,Z3327⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3645,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1020,Z1754,Z2606⟩,⟨⟨(R Z374 u136 136),Z3929,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1213,(R u37 Z1911 37),(R u120 Z2838 120)⟩,⟨⟨Z570,Z4071,Z570,Z570⟩,Z1392,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z894,Z1540,Z2325,Z3422⟩⟩,⟨⟨⟨Z149,Z3701,Z149,Z149⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1787 u33 33),Z2646⟩,⟨⟨(R u65 Z443 65),Z3953,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1235,(R u37 Z1973 37),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z618,Z4124,Z618,Z618⟩,Z1435,Z2198,Z3211⟩,⟨Z927,(R Z1577 u15 15),Z2394,Z3489⟩⟩,⟨⟨⟨Z175,Z3813,Z175,Z175⟩,(R u85 Z1107 85),Z1818,Z2677⟩,⟨⟨(R u10 Z475 10),Z4017,(R u10 Z475 10),(R u10 Z475 10)⟩,(R u10 Z1296 10),Z2024,(R u121 Z2937 121)⟩,⟨(R Z718 u74 74),(R u21 Z1461 21),Z2257,(R u128 (R u120 Z3299 120) 128)⟩,⟨Z956,Z1608,(R (R (R Z2457 u44 44) u46 46) u176 176),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3609,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1001,Z1726,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R Z296 u69 69),Z3909,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1168 85),Z1870,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z542,Z4050,Z542,Z542⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u57 Z2074 57),(R u121 Z3037 121)⟩,⟨Z814,Z1514,(R u37 Z2290 37),Z3353⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3661,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1027,Z1758,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z400,Z3933,Z400,Z400⟩,(R u120 Z1217 120),(R u101 Z1936 101),Z2849⟩,⟨⟨Z597,Z4103,Z597,Z597⟩,Z1423,(R Z2165 u74 74),(R u57 Z3118 57)⟩,⟨Z899,(R Z1550 u126 126),Z2366,Z3428⟩⟩,⟨⟨⟨Z155,Z3753,Z155,Z155⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1797,Z2651⟩,⟨⟨(R Z455 u74 74),(R (R Z3963 u15 15) u79 79),(R Z455 u74 74),(R Z455 u74 74)⟩,(R u57 Z1248 57),(R u101 Z1986 101),(R u57 Z2925 57)⟩,⟨⟨Z651,Z4132,Z651,Z651⟩,Z1439,Z2218,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z931 u81 81),Z1583,(R Z2408 u15 15),Z3496⟩⟩,⟨⟨⟨Z179,Z3820,Z179,Z179⟩,(R u85 Z1112 85),Z1825,Z2681⟩,⟨⟨(R u10 Z479 10),Z4023,(R u10 Z479 10),(R u10 Z479 10)⟩,Z1316,(R Z2035 u56 56),(R u121 Z2941 121)⟩,⟨(R Z723 u74 74),(R u85 Z1475 85),Z2261,(R u128 Z3309 128)⟩,⟨Z967,(R (R Z1627 u28 28) u160 160),(R u128 Z2481 128),Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3559,(R u65 Z19 65),(R u65 Z19 65)⟩,Z972,(R u128 Z1642 128),(R u121 Z2516 121)⟩,⟨⟨Z184,Z3825,Z184,Z184⟩,(R u21 Z1140 21),(R (R Z1842 u44 44) u164 164),(R u120 Z2686 120)⟩,⟨⟨Z515,Z4033,Z515,Z515⟩,(R Z1337 u74 74),(R u120 Z2047 120),(R u121 Z2974 121)⟩,⟨Z791,(R u85 Z1490 85),Z2266,Z3319⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3632,(R Z87 u74 74),(R Z87 u74 74)⟩,(R (R Z1013 u28 28) u148 148),(R Z1734 u33 33),Z2590⟩,⟨⟨Z333,Z3918,Z333,Z333⟩,Z1188,(R u101 Z1889 101),Z2806⟩,⟨⟨Z558,Z4057,Z558,Z558⟩,Z1378,(R u121 Z2096 121),Z3052⟩,⟨Z819,(R u62 Z1520 62),(R u101 Z2310 101),Z3384⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3670,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1038,Z1770,Z2636⟩,⟨⟨Z405,Z3944,Z405,Z405⟩,Z1222,(R u37 Z1959 37),(R u120 Z2889 120)⟩,⟨⟨Z611,Z4111,Z611,Z611⟩,Z1428,Z2170,(R (R Z3155 u117 117) u126 126)⟩,⟨Z920,Z1558,(R Z2379 u126 126),Z3449⟩⟩,⟨⟨⟨Z161,Z3765,Z161,Z161⟩,(R u21 Z1081 21),Z1808,Z2662⟩,⟨⟨(R u10 Z466 10),(R (R Z3970 u15 15) u79 79),(R u10 Z466 10),(R u10 Z466 10)⟩,(R u121 Z1271 121),(R u101 Z1998 101),(R u121 Z2930 121)⟩,⟨⟨(R u10 Z677 10),Z4141,(R u10 Z677 10),(R u10 Z677 10)⟩,Z1445,Z2250,(R u128 Z3246 128)⟩,⟨Z942,Z1597,Z2425,Z3506⟩⟩⟩,⟨⟨⟨⟨Z35,Z3599,Z35,Z35⟩,(R Z983 u81 81),(R u128 Z1651 128),Z2548⟩,⟨⟨Z190,Z3895,Z190,Z190⟩,(R u21 Z1144 21),Z1846,(R u120 Z2690 120)⟩,⟨⟨Z522,Z4039,Z522,Z522⟩,Z1341,(R u120 Z2054 120),(R u121 Z2981 121)⟩,⟨Z795,Z1501,Z2270,Z3323⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1017,Z1750,Z2594⟩,⟨⟨Z370,Z3924,Z370,Z370⟩,Z1199,Z1905,(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z565,Z4068,Z565,Z565⟩,Z1389,(R u121 Z2109 121),(R u128 Z3097 128)⟩,⟨(R Z827 u79 79),Z1532,(R u101 Z2317 101),Z3417⟩⟩,⟨⟨⟨Z146,Z3692,Z146,Z146⟩,(R u21 Z1044 21),Z1775,Z2643⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3950,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,(R u120 Z1226 120),(R u37 Z1970 37),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R Z615 u74 74),Z4117,(R Z615 u74 74),(R Z615 u74 74)⟩,Z1432,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨Z924,Z1571,Z2387,Z3472⟩⟩,⟨⟨⟨Z172,Z3774,Z172,Z172⟩,(R u85 Z1103 85),(R Z1813 u97 97),(R u120 Z2674 120)⟩,⟨⟨(R u10 Z472 10),(R (R Z3974 u15 15) u79 79),(R u10 Z472 10),(R u10 Z472 10)⟩,(R Z1282 u81 81),Z2016,(R u121 Z2934 121)⟩,⟨⟨Z707,Z4166,Z707,Z707⟩,(R u21 Z1452 21),Z2254,(R u128 (R u120 Z3295 120) 128)⟩,⟨Z946,(R Z1604 u79 79),Z2435,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3604,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,Z990,Z1723,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z284,Z3903,Z284,Z284⟩,(R u85 Z1158 85),Z1867,Z2753⟩,⟨⟨(R Z534 u15 15),Z4043,(R Z534 u15 15),(R Z534 u15 15)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2064,(R u121 Z3028 121)⟩,⟨(R Z799 u15 15),Z1511,Z2275,Z3328⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3647,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1021,Z1755,Z2607⟩,⟨⟨(R Z375 u136 136),Z3930,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1214,(R u37 Z1912 37),(R u120 Z2839 120)⟩,⟨⟨(R u10 Z576 10),Z4072,(R u10 Z576 10),(R u10 Z576 10)⟩,Z1393,Z2144,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z896,Z1543,Z2356,Z3424⟩⟩,⟨⟨⟨Z150,Z3703,Z150,Z150⟩,(R u85 Z1060 85),(R Z1788 u33 33),Z2647⟩,⟨⟨(R u65 Z446 65),Z3954,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 Z1239 57),(R u37 Z1974 37),(R u120 Z2908 120)⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4125,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1436,Z2205,Z3227⟩,⟨Z928,(R Z1578 u15 15),Z2399,Z3491⟩⟩,⟨⟨⟨Z176,Z3816,Z176,Z176⟩,(R u85 Z1108 85),Z1819,(R u120 Z2678 120)⟩,⟨⟨(R u10 Z476 10),Z4018,(R u10 Z476 10),(R u10 Z476 10)⟩,(R u10 Z1305 10),Z2026,(R u121 Z2938 121)⟩,⟨(R Z719 u74 74),(R u21 Z1462 21),Z2258,(R u128 Z3300 128)⟩,⟨(R Z957 u17 17),Z1609,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3610,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1005,Z1727,Z2574⟩,⟨⟨(R Z297 u69 69),Z3910,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1169 85),(R u37 Z1873 37),(R u120 Z2791 120)⟩,⟨⟨Z546,Z4053,Z546,Z546⟩,Z1369,(R u57 Z2076 57),(R u121 Z3038 121)⟩,⟨Z815,(R u62 Z1515 62),(R u37 Z2291 37),Z3357⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3663,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1029,(R Z1760 u97 97),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z401,Z3937,Z401,Z401⟩,(R u120 Z1218 120),(R u101 Z1937 101),Z2850⟩,⟨⟨Z599,Z4104,Z599,Z599⟩,Z1424,(R Z2166 u74 74),(R u57 Z3124 57)⟩,⟨Z901,(R Z1552 u126 126),Z2368,Z3430⟩⟩,⟨⟨⟨Z156,Z3754,Z156,Z156⟩,Z1076,Z1798,Z2655⟩,⟨⟨(R u10 Z460 10),(R (R Z3964 u15 15) u79 79),(R u10 Z460 10),(R u10 Z460 10)⟩,(R u57 Z1251 57),(R u101 Z1988 101),(R u57 Z2926 57)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4133,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1440,Z2219,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z932 u81 81),Z1584,Z2409,Z3498⟩⟩,⟨⟨⟨Z180,Z3821,Z180,Z180⟩,Z1129,Z1830,Z2682⟩,⟨⟨(R u10 Z480 10),Z4024,(R u10 Z480 10),(R u10 Z480 10)⟩,Z1319,(R u120 Z2043 120),(R u121 Z2942 121)⟩,⟨Z777,(R u85 Z1481 85),Z2262,(R u128 (R u120 Z3310 120) 128)⟩,⟨Z968,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2483,Z3551⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
