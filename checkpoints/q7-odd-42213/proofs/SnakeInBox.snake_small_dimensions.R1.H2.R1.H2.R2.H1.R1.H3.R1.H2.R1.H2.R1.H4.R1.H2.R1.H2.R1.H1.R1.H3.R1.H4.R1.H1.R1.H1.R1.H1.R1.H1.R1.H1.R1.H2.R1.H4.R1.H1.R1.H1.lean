import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244397) (lf 57349) (lf 57349)) (lf 7315234853) (lf 4058707078566841466894) (lf 17248919729)) (node (node (lf 11745239183) (lf 138551351017536) (lf 11745239183) (lf 11745239183)) (lf 3959840787) (lf 136903762043093) (lf 8523833403)) (node (lf 14429642887) (lf 11658630518499585720364) (lf 123710025162959) (lf 17248821441)) (node (lf 810742502202318980) (lf 106115624304816) (lf 495453140528185382) (lf 3326251))) (node (node (node (lf 9463472261) (lf 92368640737296) (lf 9463472261) (lf 9463472261)) (lf 4228259887) (lf 1513254010252525584) (lf 2056437)) (node (node (lf 1543675923) (lf 139652204838996) (lf 1543675923) (lf 1543675923)) (lf 29140413874196) (lf 14967087323) (lf 563017030879117372)) (node (lf 14496743560) (lf 12685058221) (lf 53332690051105) (lf 3293449)) (node (lf 127005338443943) (lf 125358017388676) (lf 15638257893) (lf 3244351))) (node (node (node (lf 4764917767) (lf 126455112319016) (lf 4764917767) (lf 4764917767)) (lf 16040583343) (lf 14698602707) (lf 16712114405)) (node (node (lf 46732801122323) (lf 136354877866086) (lf 46732801122323) (lf 46732801122323)) (lf 34088551759894) (lf 12839492374438441861196) (lf 572024230268092478)) (node (lf 120958896734348) (lf 11732696719620923899950) (lf 15436906723) (lf 3227927)) (node (lf 57727649128487) (lf 1695949) (lf 16980484325) (lf 3342663))) (node (node (node (lf 9731907719) (lf 1490998) (lf 9731907719) (lf 9731907719)) (lf 12953460911) (lf 9003002018649834291348) (lf 16577781975)) (node (lf 12147925125) (lf 12819341499) (lf 16980353237) (lf 17249067261)) (node (lf 29139809902597) (lf 17114325175) (lf 130307497435301) (lf 3195173)) (node (lf 1044931881915957384) (lf 14832738501) (lf 17114718439) (lf 3293533)))) (node (node (node (node (lf 1106053) (lf 3211631) (lf 1106053) (lf 1106053)) (lf 11879686309) (lf 14027448463) (lf 1071986469257216176)) (node (node (lf 13892968591) (lf 1835104) (lf 13892968591) (lf 13892968591)) (lf 12148170899) (lf 16711885015) (lf 16980598971)) (node (lf 118209782145171) (lf 106115557187765) (lf 15101321423) (lf 3195139)) (node (lf 30239724216359) (lf 140750441922736) (lf 9076870068535266394310) (lf 3162419))) (node (node (node (lf 11074117765) (lf 117657408552976) (lf 11074117765) (lf 11074117765)) (lf 7449468967) (lf 15101206733) (lf 2056439)) (node (node (lf 3422740499) (lf 136353804124246) (lf 3422740499) (lf 3422740499)) (lf 1098981675319574676) (lf 14698569883) (lf 9445872513900345131196)) (node (lf 1269907) (lf 1564735) (lf 53332622835744) (lf 3260685)) (node (lf 100617059360903) (lf 1468220762757849094) (lf 15638257833) (lf 3350935))) (node (node (node (lf 13355786375) (lf 100067638165556) (lf 13355786375) (lf 13355786375)) (lf 35737416622121) (lf 51132995625029) (lf 16980549845)) (node (node (lf 1220755) (lf 139654620758136) (lf 1220755) (lf 1220755)) (lf 1107989974220161190) (lf 15101305051) (lf 141304358985919)) (node (lf 104463940632718) (lf 140200686117051) (lf 59930162520133) (lf 3162395)) (node (lf 468400752277372964) (lf 1679437) (lf 16980484269) (lf 3260747))) (node (node (node (lf 11342585993) (lf 125356540198966) (lf 11342585993) (lf 11342585993)) (lf 106114751766673) (lf 51682885648406) (lf 141303956283609)) (node (lf 1237015) (lf 16845889723) (lf 53332690034775) (lf 141304358969569)) (node (lf 55528894275589) (lf 35738356260913) (lf 9003056068993060733092) (lf 3326245)) (node (lf 483375) (lf 15906480269) (lf 17114718383) (lf 3277151)))) (node (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (lf 12684992677) (lf 16040845519) (lf 1007715)) (node (node (lf 2951695233922430500872) (lf 2064508) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 837769598330101906) (lf 16711950553) (lf 2072701)) (node (lf 118209782145159) (lf 139100906021045) (lf 17114587355) (lf 3260675)) (node (lf 56628540153895) (lf 55531042021381) (lf 9076870068535266164902) (lf 3178813))) (node (node (node (lf 13221798021) (lf 139647641436176) (lf 13221798021) (lf 13221798021)) (lf 11879702695) (lf 5839167571) (lf 2056419)) (node (node (lf 12013707411) (lf 126458870415456) (lf 12013707411) (lf 12013707411)) (lf 1499191) (lf 53332555817045) (lf 9445872510601273245884)) (node (lf 14698373275) (lf 69823350956087) (lf 1153045214564942040) (lf 3244303)) (node (lf 819750800968704134) (lf 127007486173319) (lf 136904835899561) (lf 3260741))) (node (node (node (lf 13355901063) (lf 117659824472116) (lf 13355901063) (lf 13355901063)) (lf 26941055115281) (lf 50583239802900) (lf 16443416757)) (node (lf 14295408787) (lf 9076653868811560468630) (lf 123709890928845) (lf 140204578824383)) (node (lf 122058542596238) (lf 12953575599) (lf 57731139018789) (lf 3326235)) (node (lf 97318121824393) (lf 6241755205) (lf 130307497500845) (lf 3211601))) (node (node (node (lf 9731940485) (lf 139650191573046) (lf 9731940485) (lf 9731940485)) (lf 11879653521) (lf 122609976533143) (lf 1121531563521933528)) (node (lf 1252047976952643590) (lf 1548349) (lf 69825498701903) (lf 17249050873)) (node (lf 125905692598437) (lf 35738289143856) (lf 61029942616135) (lf 3260711)) (node (lf 1532079) (lf 6376005711) (lf 1144045712428351662) (lf 3162467)))) (node (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (lf 15906349229) (lf 1712209) (lf 811059)) (node (node (lf 936845489248256140) (lf 125358553464916) (lf 936845489248256140) (lf 936845489248256140)) (lf 29140480991253) (lf 6241869907) (lf 68726792364093)) (node (lf 10067542152) (lf 139101174472885) (lf 17114587343) (lf 3350935)) (node (lf 10847144907794660253702) (lf 117111747289221) (lf 57731273498665) (lf 3309885))) (node (node (node (lf 2617319431) (lf 1376296) (lf 2617319431) (lf 2617319431)) (lf 12819226791) (lf 5839151123) (lf 1859763)) (node (node (lf 12013756563) (lf 126459138850916) (lf 12013756563) (lf 12013756563)) (lf 34638307581975) (lf 68725987057749) (lf 69826438225983)) (node (lf 103364428988556) (lf 11732417495893935570990) (lf 1859683) (lf 3277077)) (node (lf 26940786663461) (lf 647245) (lf 68726792429645) (lf 3211591))) (node (node (node (lf 22541129293831) (lf 136351522422836) (lf 22541129293831) (lf 22541129293831)) (lf 106114751783081) (lf 8117540287063797563540) (lf 16712130743)) (node (lf 1745045) (lf 4228341811) (lf 15101305037) (lf 9445881521099197104318)) (node (lf 158336117375009) (lf 140200551866551) (lf 468429893160960036) (lf 3277089)) (node (lf 792726454291169416) (lf 6241755149) (lf 69826438291503) (lf 3342673))) (node (node (node (lf 918828891648401540) (lf 123158187999296) (lf 918828891648401540) (lf 918828891648401540)) (lf 3959857203) (lf 9076770979996205891734) (lf 8523849851)) (node (lf 1237127) (lf 35738221977645) (lf 12913288357382577635406) (lf 17249050817)) (node (lf 99517413499013) (lf 106115691421873) (lf 61029808136231) (lf 3195179)) (node (lf 4094042157) (lf 5302181903) (lf 17248936169) (lf 3342691))))) (node (node (node (node (node (lf 155653) (lf 3260781) (lf 155653) (lf 155653)) (lf 4094009357) (lf 14027448519) (lf 17248886961)) (node (node (lf 13892722831) (lf 139650862661696) (lf 13892722831) (lf 13892722831)) (lf 11289668611578937106450) (lf 14564384981) (lf 13946306041455445753914)) (node (lf 14429905047) (lf 11658900736126696767532) (lf 140202833862871) (lf 9482770506747171569856)) (node (lf 1026915284316102788) (lf 1153027620231151792) (lf 128108608413863) (lf 3178801))) (node (node (node (lf 10000343173) (lf 100065222246416) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 15101206735) (lf 2007267)) (node (node (lf 3422724115) (lf 123159664394326) (lf 3422724115) (lf 3422724115)) (lf 32988905898004) (lf 16846135515) (lf 68726725247036)) (node (lf 14496727176) (lf 139100905971885) (lf 53332689952801) (lf 3326217)) (node (lf 100616656707719) (lf 1630279) (lf 136904835916005) (lf 3277119))) (node (node (node (lf 4765048839) (lf 136350717116456) (lf 4765048839) (lf 4765048839)) (lf 16040452239) (lf 14430134419) (lf 16712114389)) (node (node (lf 46732801122309) (lf 138553901154406) (lf 46732801122309) (lf 46732801122309)) (lf 105015642841255) (lf 12839492372788973043788) (lf 69826371108926)) (node (lf 10403111055) (lf 11732696719070832541742) (lf 1876069) (lf 3277079)) (node (lf 26940786647049) (lf 1794253) (lf 15906676941) (lf 3162443))) (node (node (node (lf 11342520455) (lf 116560447045686) (lf 11342520455) (lf 11342520455)) (lf 11879702673) (lf 1761367) (lf 16577781943)) (node (lf 14295408773) (lf 16845873339) (lf 16980353229) (lf 141304359002337)) (node (lf 55528894308389) (lf 17114325167) (lf 9003074085041039229124) (lf 3227941)) (node (lf 1044931881915941000) (lf 15906480325) (lf 16040911055) (lf 3342685)))) (node (node (node (node (lf 1204357) (lf 3244399) (lf 1204357) (lf 1204357)) (lf 12685025453) (lf 14966972615) (lf 1153052362329948336)) (node (node (lf 927837190414786694) (lf 1867876) (lf 927837190414786694) (lf 927837190414786694)) (lf 12550856883) (lf 136904298930389) (lf 17114816731)) (node (lf 12282159239) (lf 12953559227) (lf 17114603743) (lf 3219847)) (node (lf 25841275035655) (lf 140750441906352) (lf 9076870068535266394278) (lf 3227955))) (node (node (node (lf 13221601413) (lf 125353990062096) (lf 13221601413) (lf 13221601413)) (lf 4228243471) (lf 14027432081) (lf 2023651)) (node (node (lf 3025491222364862709779) (lf 138552827412566) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1098977826827436180) (lf 16846119067) (lf 9445872513900345000124)) (node (lf 1532059) (lf 35738356244535) (lf 53332488618016) (lf 3326221)) (node (lf 127005875364007) (lf 1468229558850871302) (lf 136904835915945) (lf 3178821))) (node (node (node (lf 11208351879) (lf 105565196386356) (lf 11208351879) (lf 11208351879)) (lf 26941189333009) (lf 46734814781461) (lf 16980549813)) (node (node (lf 12147925139) (lf 139654889193596) (lf 12147925139) (lf 12147925139)) (lf 1107989974220161174) (lf 139103053766869) (lf 141304358953199)) (node (lf 122056126677134) (lf 106115691372719) (lf 59930162520101) (lf 3195163)) (node (lf 468396903785332744) (lf 5436448837) (lf 15906480301) (lf 3293515))) (node (node (node (lf 756683911430455428) (lf 126456051843126) (lf 756683911430455428) (lf 756683911430455428)) (lf 12953460909) (lf 47834259308566) (lf 9445854497302812360920)) (node (lf 47832446984211) (lf 12550824091) (lf 69825498701915) (lf 17249067233)) (node (lf 10773348923201055662084) (lf 35738356260897) (lf 9003074083391570215076) (lf 3162407)) (node (lf 163831125229612) (lf 8707854109071898083468) (lf 16040714415) (lf 3293535)))) (node (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (lf 11611185293) (lf 14966972559) (lf 1007699)) (node (node (lf 2951695242168969052172) (lf 2080894) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 1482805) (lf 1117015867454570708) (lf 68727732019293)) (node (lf 14563860629) (lf 16980091067) (lf 140202699579599) (lf 3293443)) (node (lf 56627600613383) (lf 1459212463857246212) (lf 9076870067985174806694) (lf 3195197))) (node (node (node (lf 7231862348606289805445) (lf 98967321215016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819243183) (lf 6107603027) (lf 2056403)) (node (node (lf 14161191059) (lf 136354475212896) (lf 14161191059) (lf 14161191059)) (lf 34638307680295) (lf 68725987057755) (lf 2089087)) (node (lf 10403094669) (lf 69823350956079) (lf 1153045214564942032) (lf 3326223)) (node (lf 1035923583082487942) (lf 127008023044231) (lf 16712016041) (lf 3293509))) (node (node (node (lf 13356032135) (lf 123157382692916) (lf 13356032135) (lf 13356032135)) (lf 35737416605713) (lf 46734747664404) (lf 17114800375)) (node (lf 117110136283283) (lf 4228358203) (lf 139103322218709) (lf 9445881521099734106334)) (node (lf 53330676293649) (lf 140200686117039) (lf 59930162274341) (lf 3178785)) (node (lf 97318121808009) (lf 7315497029) (lf 1135037413527748780) (lf 3244369))) (node (node (node (lf 11611021453) (lf 1572928) (lf 11611021453) (lf 11611021453)) (lf 12953460881) (lf 9076798002144061571270) (lf 1153058410315186392)) (node (lf 1237139) (lf 35738222026805) (lf 69825364451415) (lf 141304224751841)) (node (lf 99517145063557) (lf 35738289143840) (lf 57731273252903) (lf 3309863)) (node (lf 12483674284) (lf 7449747535) (lf 17248936173) (lf 3195235)))) (node (node (node (node (lf 2483200005) (lf 3277179) (lf 2483200005) (lf 2483200005)) (lf 15906218125) (lf 53331750412305) (lf 679987)) (node (node (lf 936845489248256136) (lf 126458065109076) (lf 936845489248256136) (lf 936845489248256136)) (lf 33538661720085) (lf 8255152219) (lf 68727664902236)) (node (lf 118757323341960) (lf 12953559213) (lf 9371954918371161194702) (lf 3178761)) (node (lf 10847144912193109417990) (lf 125907840311429) (lf 66527500754985) (lf 3326269))) (node (node (node (lf 4764803079) (lf 117659019165736) (lf 4764803079) (lf 4764803079)) (lf 11745419407) (lf 14430150867) (lf 1728691)) (node (node (lf 14161240211) (lf 136354743648356) (lf 14161240211) (lf 14161240211)) (lf 34088551858214) (lf 68725987057741) (lf 69827176546398)) (node (lf 120956615032972) (lf 96114251527134608856891438) (lf 6913040483) (lf 3293461)) (node (lf 22542605918217) (lf 745549) (lf 68726792429613) (lf 3227975))) (node (node (node (lf 22541129293829) (lf 138550545711156) (lf 22541129293829) (lf 22541129293829)) (lf 97318524493969) (lf 9003002018649834406036) (lf 17114783975)) (node (lf 12147925125) (lf 4228341787) (lf 16980386013) (lf 9445881518900173848766)) (node (lf 1351717) (lf 17114325179) (lf 486444291670442020) (lf 3293473)) (node (lf 1044931881915957412) (lf 14027432133) (lf 1648386740300070990) (lf 3178845))) (node (node (node (lf 1216014783430647814) (lf 125357211287616) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 3557187603) (lf 9076798002144061472918) (lf 8389615707)) (node (lf 1499287) (lf 68723839311925) (lf 123710025195735) (lf 141304224555201)) (node (lf 125906229502117) (lf 141300197744829) (lf 495453140528414790) (lf 3244331)) (node (lf 7315267629) (lf 7449862223) (lf 16040927409) (lf 3211625))))) (node (node (node (node (node (lf 155655) (lf 3309933) (lf 155655) (lf 155655)) (lf 7315365933) (lf 14966989007) (lf 1153052362330144976)) (node (node (lf 11745222791) (lf 1736788) (lf 11745222791) (lf 11745222791)) (lf 12282405043) (lf 136904298930391) (lf 17114833147)) (node (lf 12282159251) (lf 11658900734477227950124) (lf 15101321431) (lf 3162371)) (node (lf 1026919682631049348) (lf 140750441922748) (lf 127008828350631) (lf 3244337))) (node (node (node (lf 11074084997) (lf 1179664) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 123709085573265) (lf 2007251)) (node (node (lf 5570207763) (lf 125358687682646) (lf 5570207763) (lf 5570207763)) (lf 846776247694688404) (lf 16846151899) (lf 139104127525053)) (node (lf 155037179535378) (lf 16980091061) (lf 53332622934096) (lf 3178765)) (node (lf 127005875314855) (lf 56630687948871) (lf 128108608659625) (lf 3309887))) (node (node (node (lf 10134560903) (lf 138549740404776) (lf 10134560903) (lf 10134560903)) (lf 8781505959783715618958) (lf 981902380739747986) (lf 16712114357)) (node (node (lf 1243022085866012676) (lf 139653412798566) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 100617327796375) (lf 123709890978005) (lf 572024230268092478)) (node (lf 12819062927) (lf 106115691405495) (lf 57731139264581) (lf 3293463)) (node (lf 57727649128485) (lf 1794255) (lf 15906676909) (lf 3195211))) (node (node (node (lf 9731907717) (lf 117659958689846) (lf 9731907717) (lf 9731907717)) (lf 106114751766697) (lf 52232641372183) (lf 16577650871)) (node (lf 14295670933) (lf 12819325107) (lf 9298167940976811344076) (lf 141304359002305)) (node (lf 55528088969221) (lf 9371810785588751548590) (lf 9003074085041039229092) (lf 3260709)) (node (lf 385069) (lf 13758931085) (lf 16040911023) (lf 3211615)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (lf 11879686285) (lf 16040714439) (lf 1153052362061512880)) (node (node (lf 26940249612297) (lf 1884262) (lf 26940249612297) (lf 26940249612297)) (lf 12282388627) (lf 15101272277) (lf 17114816699)) (node (lf 14429642887) (lf 139101174472891) (lf 140202699612375) (lf 3227907)) (node (lf 56628003282983) (lf 1613893) (lf 8781695141208057757862) (lf 3309875))) (node (node (node (lf 11074183301) (lf 126453501706256) (lf 11074183301) (lf 11074183301)) (lf 7449600047) (lf 15101206673) (lf 2023635)) (node (node (lf 10134659219) (lf 139652339056726) (lf 10134659219) (lf 10134659219)) (lf 9002857884217955877012) (lf 9224371956933029675162) (lf 9445872513899808129212)) (node (lf 1794203) (lf 69823350956091) (lf 9445746397716005191888) (lf 3162383)) (node (lf 127005338427527) (lf 127008023109831) (lf 16712016101) (lf 3195205))) (node (node (node (lf 13355835527) (lf 1474612) (lf 13355835527) (lf 13355835527)) (lf 35737416622097) (lf 51132995510293) (lf 16443547861)) (node (lf 14295408787) (lf 1107986125593821334) (lf 14832853205) (lf 141304358756543)) (node (lf 122058542629014) (lf 12953575607) (lf 55531981545509) (lf 3244315)) (node (lf 468400752277372936) (lf 6241787981) (lf 139104127590605) (lf 3342667))) (node (node (node (lf 1155085) (lf 136351656640566) (lf 1155085) (lf 1155085)) (lf 11879686289) (lf 51682885550102) (lf 1153058410315284712)) (node (lf 47832446984199) (lf 16845856923) (lf 53332690001999) (lf 17249067201)) (node (lf 10773348927599370608644) (lf 35738356162593) (lf 9003074085041038983332) (lf 3211559)) (node (lf 1433773) (lf 1695823) (lf 140203773452495) (lf 3318163)))) (node (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (lf 15906218149) (lf 16040714383) (lf 1007667)) (node (node (lf 792713258540826760) (lf 117661971955796) (lf 792713258540826760) (lf 792713258540826760)) (lf 33538661834789) (lf 1794139) (lf 68727732019261)) (node (lf 14563860617) (lf 106115557138605) (lf 14967038159) (lf 3318163)) (node (lf 56628540203047) (lf 1459221259950268420) (lf 1908841) (lf 3244349))) (node (node (node (lf 1105927) (lf 100066832859176) (lf 1105927) (lf 1105927)) (lf 11879702671) (lf 5704933395) (lf 2056371)) (node (node (lf 12013723795) (lf 138553498501216) (lf 12013723795) (lf 12013723795)) (lf 34638307680279) (lf 68725718605909) (lf 69827243663455)) (node (lf 12684845205) (lf 69823216705591) (lf 1153045214564909264) (lf 3178773)) (node (lf 1035927981531652230) (lf 117661570228358) (lf 1117020816129425576) (lf 3342661))) (node (node (node (lf 7305658333200028598407) (lf 125356405981236) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416572945) (lf 50583239688212) (lf 16712130791)) (node (lf 1220741) (lf 4094124083) (lf 15101305045) (lf 9445881521099734106302)) (node (lf 158333969637392) (lf 17114341567) (lf 486445941139456068) (lf 3211553)) (node (lf 128104984289445) (lf 5167947789) (lf 1957999) (lf 3260753))) (node (node (node (lf 13758505101) (lf 116561118134336) (lf 13758505101) (lf 13758505101)) (lf 1466419) (lf 8191327264458147414166) (lf 1153058410180968664)) (node (lf 12282159251) (lf 68723839311931) (lf 69825364418639) (lf 141304224751809)) (node (lf 125906229469349) (lf 35738289045536) (lf 61029808365639) (lf 3326247)) (node (lf 1417261) (lf 6375989319) (lf 16040960209) (lf 3228003)))) (node (node (node (node (lf 4630683653) (lf 3309947) (lf 4630683653) (lf 4630683653)) (lf 1433647) (lf 53331750395921) (lf 67076786634802)) (node (node (lf 936845489248239752) (lf 136353669906516) (lf 936845489248239752) (lf 936845489248239752)) (lf 32988906012708) (lf 6376087635) (lf 68727664902204)) (node (lf 14496743572) (lf 139101174472877) (lf 1843297) (lf 3211529)) (node (lf 100617059377319) (lf 125908377182341) (lf 66527500738601) (lf 3162431))) (node (node (node (lf 4764852231) (lf 123156577386536) (lf 4764852231) (lf 4764852231)) (lf 16040452263) (lf 14698586323) (lf 9224480056518695862450)) (node (node (lf 7748434236364146507923) (lf 138553766936676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 34088551858198) (lf 68725718556749) (lf 69827176546366)) (node (lf 120958896783508) (lf 11732696719620923932726) (lf 194620404039779) (lf 3326229)) (node (lf 57727112241189) (lf 745551) (lf 1639370194458083372) (lf 3260743))) (node (node (node (lf 1188959098322862084) (lf 139650057355316) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11879702697) (lf 9002984002601856041108) (lf 17114783959)) (node (lf 14295408773) (lf 8254906427) (lf 139103053717709) (lf 9408965512754617893054)) (node (lf 29140078370853) (lf 12819292335) (lf 486445941139210276) (lf 3326241)) (node (lf 8560081976655523119240) (lf 14832771277) (lf 1648378493358686254) (lf 3244381))) (node (node (node (lf 9731956871) (lf 126456722931776) (lf 9731956871) (lf 9731956871)) (lf 3959873587) (lf 9076798001593970114710) (lf 8389615675)) (node (lf 1761431) (lf 68723839311917) (lf 140202833862875) (lf 17249018081)) (node (lf 125905692565637) (lf 141300197744817) (lf 495453140528414758) (lf 3260715)) (node (lf 4094009381) (lf 6375989263) (lf 17248936113) (lf 3178861))))) (node (node (node (node (node (lf 141838207991812) (lf 3342701) (lf 141838207991812) (lf 141838207991812)) (lf 7315234829) (lf 16040730831) (lf 1153052362330144944)) (node (node (lf 13892706439) (lf 1753174) (lf 13892706439) (lf 13892706439)) (lf 12550840499) (lf 15101272279) (lf 16980599003)) (node (lf 14429642899) (lf 11658900736126696718380) (lf 140202833862863) (lf 3187075)) (node (lf 1368103) (lf 1153027620231151792) (lf 131407143297191) (lf 3260721))) (node (node (node (lf 13221568645) (lf 116557896908816) (lf 13221568645) (lf 13221568645)) (lf 3154436111) (lf 14027448465) (lf 2007219)) (node (node (lf 1812127763) (lf 126458199326806) (lf 1812127763) (lf 1812127763)) (lf 1098981675319574692) (lf 14967070875) (lf 9445872513900345131228)) (node (lf 155037179789339) (lf 16980091053) (lf 53332622934048) (lf 3244301)) (node (lf 127004935774343) (lf 56630687883271) (lf 16712016103) (lf 3326271))) (node (node (node (lf 11208302727) (lf 139649252048936) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 1744981) (lf 16980549861)) (node (node (lf 1243039678052057092) (lf 138555109113976) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 855784546461073558) (lf 139103322218715) (lf 141304358985967)) (node (lf 14966546575) (lf 12953575611) (lf 57731139264549) (lf 3326231)) (node (lf 216195324652584968) (lf 14631420108) (lf 16980484301) (lf 3244363))) (node (node (node (lf 11342520453) (lf 123157516910646) (lf 11342520453) (lf 11342520453)) (lf 11879686313) (lf 51682885648454) (lf 2039929)) (node (lf 117110136283269) (lf 12819325083) (lf 1826911) (lf 17249067257)) (node (lf 55528894341157) (lf 1581121) (lf 8707908163813707907236) (lf 3309861)) (node (lf 483373) (lf 15906611405) (lf 17114718415) (lf 3244383)))) (node (node (node (node (lf 9798992004) (lf 3309935) (lf 9798992004) (lf 9798992004)) (lf 15906250925) (lf 13893165199) (lf 1153051262549885104)) (node (node (lf 2951623176328392572936) (lf 2031736) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 12550824083) (lf 16711885013) (lf 1144052860663316666)) (node (lf 14429905047) (lf 12685107381) (lf 14967070935) (lf 3252619)) (node (lf 30239321546759) (lf 55531042086981) (lf 9076843046387410583718) (lf 3326259))) (node (node (node (lf 13221666949) (lf 138548129792016) (lf 13221666949) (lf 13221666949)) (lf 4058562945784431820814) (lf 1728595) (lf 2023603)) (node (node (lf 10403094675) (lf 125359358771296) (lf 10403094675) (lf 10403094675)) (lf 1098981675319459988) (lf 1810525) (lf 9335178535360133824700)) (node (lf 12550627475) (lf 35738356211759) (lf 1013431976714764496) (lf 3211535)) (node (lf 127005875298439) (lf 118211393151111) (lf 15638241449) (lf 3227973))) (node (node (node (lf 11208417415) (lf 116560312827956) (lf 11208417415) (lf 11208417415)) (lf 35737416605737) (lf 50583239802948) (lf 16443547829)) (node (lf 12147925139) (lf 1107989974220062870) (lf 16980353243) (lf 140204578824415)) (node (lf 122058542629006) (lf 140200686117047) (lf 59930430971973) (lf 3277083)) (node (lf 468400752277356552) (lf 7315529805) (lf 139104127590573) (lf 3178833))) (node (node (node (lf 1207006484530044932) (lf 138550679928886) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 12953460905) (lf 122610110881991) (lf 1153058410315284696)) (node (lf 1252030384766599174) (lf 9224227824150620029082) (lf 69825498701911) (lf 141304358772929)) (node (lf 99517413531813) (lf 35738221944865) (lf 1892455) (lf 3227943)) (node (lf 1532077) (lf 5436465223) (lf 140203773452463) (lf 3342687)))) (node (node (node (node (lf 4630585349) (lf 3195259) (lf 4630585349) (lf 4630585349)) (lf 12684992653) (lf 8781650092566125265038) (lf 811091)) (node (node (lf 936828446616682632) (lf 123159530176596) (lf 936828446616682632) (lf 936828446616682632)) (lf 33538661834773) (lf 6376104027) (lf 68727731888189)) (node (lf 14563844233) (lf 12953559221) (lf 17114587351) (lf 3326211)) (node (lf 56628540137479) (lf 125908377247941) (lf 66527500755045) (lf 3277117))) (node (node (node (lf 1543577607) (lf 105564391079976) (lf 1543577607) (lf 1543577607)) (lf 16040468655) (lf 6107619411) (lf 1859795)) (node (node (lf 14161207443) (lf 139653010145376) (lf 14161207443) (lf 14161207443)) (lf 30239992635415) (lf 53332555767885) (lf 69827243532351)) (node (lf 12684845197) (lf 69823216672815) (lf 1153045214430691536) (lf 3227925)) (node (lf 1384489) (lf 126457663250566) (lf 1941613) (lf 3162439))) (node (node (node (lf 1122313) (lf 126455917625396) (lf 1122313) (lf 1122313)) (lf 11215908654132681342992) (lf 9003002018649834406084) (lf 16712130775)) (node (lf 1482901) (lf 8254890043) (lf 139103322218701) (lf 9445881521099733975230)) (node (lf 158336117121040) (lf 12819325111) (lf 486445941139456036) (lf 3244321)) (node (lf 128104447385737) (lf 7315628109) (lf 69826438291535) (lf 3293521))) (node (node (node (lf 11610988677) (lf 117660629778496) (lf 11610988677) (lf 11610988677)) (lf 3691421747) (lf 9076798002144061571222) (lf 2056315)) (node (lf 14429642899) (lf 68723570860085) (lf 12913288357932669026382) (lf 17249050849)) (node (lf 125905424130181) (lf 35738154827808) (lf 56631493189671) (lf 3162411)) (node (lf 3288703013) (lf 7449731143) (lf 16040960177) (lf 3309923)))) (node (node (node (node (lf 4630814725) (lf 3342715) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 1513262256791076940) (lf 2023669)) (node (node (lf 1204243) (lf 138552693194836) (lf 1204243) (lf 1204243)) (lf 32988906012692) (lf 8255168603) (lf 68727664771132)) (node (lf 118757323341960) (lf 16980123837) (lf 53332690051153) (lf 3227913)) (node (lf 96218610196615) (lf 116561924366468) (lf 13282196222757368004648) (lf 3211583))) (node (node (node (lf 2617434119) (lf 125355600674856) (lf 2617434119) (lf 2617434119)) (lf 12819226767) (lf 14295916691) (lf 16980582645)) (node (node (lf 1220629) (lf 139653278580836) (lf 1220629) (lf 1220629)) (lf 30239925518358) (lf 12839366271999406669900) (lf 69827176415294)) (node (lf 120958896783500) (lf 11732696719620923932718) (lf 15504023779) (lf 3211543)) (node (lf 26940786663433) (lf 181425459019852) (lf 1639378441399271468) (lf 3293511))) (node (node (node (lf 1188972292462395396) (lf 105565330604086) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 106114751783057) (lf 9003002017000365523092) (lf 17114783927)) (node (lf 14295670933) (lf 4501284810151336230938) (lf 14832804045) (lf 141304359002361)) (node (lf 55528357437477) (lf 140200551833775) (lf 128108474179749) (lf 3178789)) (node (lf 1044928033423917192) (lf 15906513101) (lf 1648386740299874350) (lf 3277149))) (node (node (node (lf 113809185431687) (lf 136352327729216) (lf 113809185431687) (lf 113809185431687)) (lf 3691405331) (lf 123709622509781) (lf 8523833435)) (node (lf 12282159239) (lf 68723570810925) (lf 15101321435) (lf 17249018049)) (node (lf 125906229436549) (lf 141300197728433) (lf 468430992672604198) (lf 3309867)) (node (lf 3020201997) (lf 7449731087) (lf 17248919785) (lf 3195245))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23361d284ed08cd 0xb1e163862f059d 0xa961528627055d 0xb3e07081790642) (w 0xa92467c2850595 0x1afa468c0e102e6 0x10c423448d38cf2 0x1a6c309844e91ab)) (q (w 0xd241a981f291af 0x236630986be8693 0x1ab246dc3e500f1 0xaa2356c6b10c42) (w 0x8f416846b1862e 0xc9c0f9835f0daa 0x15b246ec6ad0626 0xaea2b3c5670c46))) (q (q (w 0x5ac0f583370312 0x1c1c387875f0ef6 0x15b600387050e1a 0x162a46fc2430115) (w 0x1b4a470c62f0c72 0xe82471c62d0c66 0x115c22d85c1005e 0x10f432486870d4e)) (q (w 0x239e30a82bc91cb 0x11a2474c4ff078d 0x189422c48eb8c36 0x9dc15e445988c2) (w 0x192434286a688c3 0xa3c146836491db 0x23c6218845091df 0x23ce07e865d08ed)))) (q (q (q (w 0x23d606580db001d 0x23de07980f9001d 0x11d623a862d08f5 0x1dc223dc61f0551) (w 0x170442a4771901a 0x18a435348f990b6 0xd1c1a881f291f7 0x23f629d857a868f)) (q (w 0x23fe447848f1109 0x240644784911111 0x240e34286e50d55 0x119a482c0df08b5) (w 0x194c44949078862 0x17a412249098cde 0x19d430f86729217 0x243640c87c48ceb))) (q (q (w 0x1aaa401c80d1005 0x192c481490f8d0a 0x190c33549118632 0x24561b181f29227) (w 0x245e444848d1109 0x24664448487110d 0x246e32f83610595 0x19ba48ec6650595)) (q (w 0x141423b491f8c7e 0x248e30986ba9243 0x1a14354492588ce 0x24163288904924f) (w 0x1afa494c16f03e5 0x1b8c487492b8662 0x24b62cb88ae921f 0x3ba3a5c8190e95))))) (q (q (q (q (w 0x1cfc078492f8e7e 0x24ce13281f29263 0x89e11582270575 0xa8249ac26f0715) (w 0x37c426493784ee 0x227249dc8851273 0x1ab249ec85901be 0x1c543a2493f8b82)) (q (w 0x189c31a86a88e2b 0x1dfc3f687ca8e8b 0x7ca4a0c1eb077e 0x250e186831d0bd2) (w 0x223c44386570cdd 0x251e32c866e928b 0x223c4a4c6451099 0x253614482a89297))) (q (q (w 0xffc492494f81a6 0xc6435543ff87f2 0xe224a8c64b124b 0x1c643c0495386aa) (w 0x197c165478183d6 0x255e0d182c692ab 0xd540a84959869a 0x257630c855892b7)) (q (w 0x257e192864b0d55 0x1d02479c51711e5 0xa1415447419026 0x1d1e38c874692c3) (w 0x1ab24b1c20903e5 0x259e27189658b8e 0x25a64478489110d 0xb1a4b5c3250551)))) (q (q (q (w 0xd640f9496d833a 0x25c636f866c92df 0x114a4b9c5b70d59 0x141423a49758862) (w 0x25e633f86be92ef 0x25ee316863b0599 0x14b24bec6870959 0x197c166497f89ae)) (q (w 0x260e30d84529303 0x19ba3bfc77f03d5 0x136c4af49858ca6 0x262631386a6930f) (w 0x9bc1c448dd91ba 0x256e285895a9317 0x25aa4c6c8d908d1 0x3a4b5c2850c96))) (q (q (w 0xe2a4c7c0ff01ea 0x145c4494991863e 0x26560b182a29327 0xa7a4cbc6e71159) (w 0x174c304499984ee 0x2676066800e9337 0x19e44cb499f81ba 0x1bfc43b49978d3e)) (q (w 0x268e2db86089343 0x22824d2c6790d3d 0xcc41ba49a78dce 0x26ae19882ba9353) (w 0x3a4d6c6ff10e9 0x26c606a89af8192 0x48a4d9c2fb1349 0x129c28d49b581aa)))))) (q (q (q (q (q (w 0x5440a4840b094f 0x26e630a869e936f 0x119a4ddc3290575 0x1bc433549bd89de) (w 0xefc4868808937f 0x19aa4e1c5dd1383 0x185449549c58dce 0x272627789ab138f)) (q (w 0x1c324e5c6850da5 0x1c3bd89cd9026 0x2746347863c939f 0x274e188832303e5) (w 0xefc00389cd0f8d 0x27562db869c939b 0x24ba4ebc01f0395 0x1c2e00387090e16))) (q (q (w 0xa72497c6350db9 0x204c3e349d984ee 0x2776308855693b7 0x12b24efc4311379) (w 0xaea4f0c12d099e 0xc9c0f949e384ee 0x58c2ac49e58626 0x52c173836493cf)) (q (w 0x1c6438b436582a2 0x1c6605f84548e2f 0x15524f4c5b70d35 0x27a24f5c44f0c2e) (w 0x8440f949ed8cf2 0x233c15582a906ae 0xe342b149ef850a 0x33c4a649f1889e)))) (q (q (q (w 0x27ce33b86be929b 0x7ca4fac1630391 0xcc44f149f78516 0x27ee30a82ba93f3) (w 0x26aa4fec4b91349 0x280613b89ff830e 0xe12501c2fb0d3d 0x145c3694a05868a)) (q (w 0x100c2e583c6940f 0x1812504c60d0c0e 0x1b4a505c60d041e 0x19b433a862108de) (w 0x181450585d288df 0x283e34681f2941b 0xd1a508c50f08ed 0xe2c1c48a138636))) (q (q (w 0x285e20c852a942b 0x19b250cc6790d35 0x12e45014a1b8c8a 0x1c340034a1d8cf2) (w 0x186c228470d8e1e 0x287e32085628e1f 0x174a387c70f0541 0x2886303860d07be)) (q (w 0x15a42db838d11ad 0x4ac0a64a238aca 0x289e07482c0944b 0x1a6a514c7811021) (w 0x27dc1654a2b87a6 0xa141534a2d8356 0x28c6174863c945f 0x6ac0f98a2d0516))))) (q (q (q (q (w 0x28d6144800e9467 0x1af251bc1a103e5 0x1bfc42f4a398652 0x28f61c8888a9477) (w 0xe7a4e7c9cf03d5 0x1bfc4414a3f87c6 0x290e30a829e9483 0x7aa522c6e710b9)) (q (w 0x186415d477b8ef6 0x1144309869a948f 0x292e30a869a9493 0xefa526c6110aa9) (w 0xc240f947c78f8e 0xc8418781f28613 0xaa40b98a34949f 0x184c34f4a35855e))) (q (q (w 0x232a529c44f14a3 0x12b252ac6e70de2 0x295e3458511025a 0xa8252cc5c10ac9) (w 0x8441544a5b9306 0x2e605c829094bb 0x159252fc0710281 0x1bc43364a618b9e)) (q (w 0x299630a86be94c7 0x1c163838705000d 0x11b2383c2f10701 0x144436e4a6781d2) (w 0x139c2934a698d16 0x29b634286d494d7 0x28a2537c43108d5 0x1afc11685dd065a)))) (q (q (q (w 0x9dc15f4a718d76 0x29d61ce856894e7 0xa24007817f1335 0x29de32282a9054a) (w 0x4f253cc2fb13a9 0x1cc04c4a7b8252 0x29fe4dc829e94fb 0x2623a4c8150e91)) (q (w 0x1b243474a8184da 0x18cc51982cb03de 0x4a405e46c98c6a 0xa34541c0d11467) (w 0xd6c36e4a85887e 0x2a2605d8444950f 0x227c45589df1195 0x1884334863f0da6))) (q (q (w 0x19c431f88909517 0x2a362c186550912 0x22ac1d189df14a9 0x2a3e032809694ab) (w 0x18f252aca8d14a9 0x1bc452a4a8d888a 0x2a46074811894ab 0x295652a86f1113d)) (q (w 0x12241da840b1515 0x195452a86730cda 0x161c2c180530746 0x123c321867094ab) (w 0x2a4e24486709517 0x160c32a8a8b14a9 0x2a56270845a94ab 0xed254bc12d0279))))))) (q (q (q (q (q (q (w 0x2a6e3698a998816 0xafa54ec4890ce9 0x26c408e4a9f81d2 0x14c0c38a9f1543) (w 0x2a8254fc2770cd2 0x2a960298aa381fa 0x12e433c8a031475 0x295454f886310e2)) (q (w 0x12e434f4a038c86 0x3ec3348aa09477 0x2a32334c0531406 0x52c4db81290586) (w 0x18f2161c40f0d92 0xb9c05c868f1512 0xf1420789b70296 0xb0a05cc489076a))) (q (q (w 0x12241da83c50816 0x14c32a8a8b0ce2 0x1a4428e85850b06 0x19c2161c66914aa) (w 0x14740298a8b0172 0x2a4c1da40b98526 0xb0c05c840b00a6 0x1a442c285830caa)) (q (w 0x2a2a05cca550cd2 0x2742161c5830caa 0xbac31e46c98522 0xb9451842eb85da) (w 0x111436482eb029e 0xf1420780fb01e6 0xb0c3388489076a 0x16142c180530caa)))) (q (q (q (w 0x19a41498a550d22 0x11c454c42c38172 0x2e4161805305cb 0xb0e12a83768173) (w 0x13e41df890d0fc9 0x11c60388a8e85db 0x22a2c2c68d150d 0x24bc48d408b8476)) (q (w 0x2e637380b88cd3 0x2a92364c6450ce1 0x277c522490d8912 0x160c545884f0746) (w 0x2e448688510caa 0x10c44de8a408173 0xc54184484f8746 0x243442789a08613))) (q (q (w 0x160c54589ad0dce 0x27244d3484f8caa 0x293c0c381ab10c6 0x2a2c4868895109e) (w 0x213e32a85830172 0x6c40bc823114ed 0xaa41448285001e 0x21463228a35054a)) (q (w 0x224a497c4b9132d 0x213c373892f13be 0xf04201885105e2 0x243405c88f5076a) (w 0x161c2c180530746 0x283205cca550d22 0x12241da83c10806 0x195433686730c82))))) (q (q (q (q (w 0x1a442c3858300a6 0x244a05cc0b914aa 0x124433a4673891e 0x2a6a428c8b7109f) (w 0x2144336846f0c42 0x56c151446f80a6 0x160c32a846e90a3 0x1592237c0b90b0e)) (q (w 0xe3422c458387c6 0x244e201852e921b 0x11bc05c86fd116d 0x265e21d845c925f) (w 0x11be23786e7125d 0x155a497c0fb0595 0x181a4d0c2a10c32 0x19b24d3c60d07be))) (q (q (w 0x82415349ad8b5a 0x274610786a90c6a 0xe22501c17b068d 0x2240a74a3184c2) (w 0x2906040809a946b 0x19542d1853f0b1d 0x29560398140948b 0xe14105830b03e5)) (q (w 0x13ec2394a778712 0x4240074a878882 0xe2c10482a49513 0xd3c28186d6951b) (w 0xc6c0f94a8f8cca 0x9ac0f9430b8616 0x2a66135838a9527 0xa9a3d6c8190f59)))) (q (q (q (w 0x2a6e0f782870306 0x2a7e02880530599 0x2502550c2130281 0x15fa552c5d70bb2) (w 0x169c33a4aa78c2e 0x2aae29f858a9553 0xaaa556c0470241 0x2abe06d8123004a)) (q (w 0xc2a558c6fd0ce9 0x2ace1c4838b0696 0x9840f9830b1409 0xc22502cab304d6) (w 0xc5454c4ab384c2 0x2ad62db86a89533 0xe141c5826b068d 0x2ae62118534956f))) (q (q (w 0x14d255dc5050a69 0x14da55ec4230a02 0x3fc0d94abf89b2 0x2b0616482cb0462) (w 0x2b0e2ea83a30b25 0x2b1609080230239 0x2aa2563c0dd08b5 0x35c1524ac98dfa)) (q (w 0x2b362488ac89597 0xaa2567c2310711 0x2fc568c6ab0c6a 0x2b4e2278453095e) (w 0x56c31a8ab50ab9 0x2a4a56ac2af0552 0xe141c583450696 0x2a9e553846a9527)))))) (q (q (q (q (q (w 0xa9256bc12b05dd 0x2a3a011c023004a 0x4ac09e4a8f8dde 0x2b6e2cd888c95b3) (w 0x258a56ec5c10d51 0x1242c749638466 0xabc143896295bf 0x1172157c38b0552)) (q (w 0x18c436a4ae181be 0x28c61a48a3095c7 0x2b963118639054d 0xaaa573c5e10da5) (w 0x2b82574c6230c72 0x1b52575c6510876 0x2bb61a48389046e 0xb2238bc717000d))) (q (q (w 0xc22567c34b159e 0x2bbe1c583890696 0x25ba578c08102a1 0x5fc155496f86be) (w 0x8e41664af38c9e 0x15f257ac285119e 0x198c4674af78a76 0x297652e82aa95f3)) (q (w 0x54257dc5c10ad5 0x2bf61ae82c70476 0x233a57fc231058d 0x14ec2bf4b0192de) (w 0x27be57a89ee9607 0x1b5257ac65f1601 0xd1c1c44b01941e 0x2c1e2738530960b)))) (q (q (q (w 0x2c2618e830d03e5 0x2c2e584823714d9 0xe22586c53f0b11 0xb1a57fc34b15fe) (w 0x3ec08e4b0f869a 0x2c1e2578b069623 0x283a589c6790d79 0x2c5636d86d70bd2)) (q (w 0x2c5e369868b078d 0xe541df89db0f5d 0xa1407d891a93b7 0x161448a8b149633) (w 0x2a4a58dc65b0bc2 0x15aa559caef1566 0x2c763538aef8c62 0x283c0f9835b0dad))) (q (q (w 0xc641578384963f 0x1b6431486da855f 0xa410981828db3 0x237e20a88de8db7) (w 0x22a46dc02b11b5 0x196450d408b8096 0x2bae2418aea9643 0x11ea358c0d70d61)) (q (w 0x42c4ac447b8c5e 0x25663238a608217 0x29d2497c659125d 0x19445704a618c9a) (w 0x2b863238b1c94eb 0x28b24e8c32313a1 0x13d41ff4a2d8cc6 0xdfe1bf8b0a87ff))))) (q (q (q (q (w 0x2b4a46ec68511b9 0x192c56a4ad38c96 0x1c4e389800695ab 0x1a384c709000d) (w 0x1ddc0f540078e22 0x1dde3bc81ea8e23 0xa0a0f5c77d03d5 0x1e3414147798f16)) (q (w 0x1e263c482828efb 0xefa141c78f0505 0x1f141df478b8f86 0x1e3e3e483be8f1b) (w 0xefa3e1c7cb077d 0x1fd429e43bf8f9a 0x1f263fc853c8f8b 0x14f23e5c7f30a79))) (q (q (w 0x1fc429e47cd8fee 0x1fc640d86828a7b 0x1a0a3f9c81f0d05 0x207434147f5902e) (w 0x1e7640a879c8d07 0x1daa396c8150e59 0x20543db476b902a 0x1c4640a87108f6f)) (q (w 0x1e2a3c4c8150f11 0x205429e478b902a 0x1d8640c87608a7b 0x1ffa3c9c8190f25) (w 0x206438447f79032 0x1dde40c87768e13 0x1f2a3c6c8190f19 0x20643fa47cb9032)))) (q (q (q (w 0x1c7e409871e8feb 0x1d8a39bc8130e6d 0x204c3b747639026 0x1ebe40987ae8edf) (w 0x1de23ddc8130f75 0x204c3e247799026 0x1d9640687648f8b 0x1ca23d8c80d0f61)) (q (w 0x20343c34729901a 0x1ef640687bc8f0f 0x1a3eac80d0fa9 0x20340f54007901a) (w 0x1e3e406878e83d7 0x1cea390c7ed0e41 0x1fb43ad473b8fda 0x1ece3f687b28eb7))) (q (q (w 0x1f5a3dfc7ed0f7d 0x1fb43f047d78fda 0x1fae3f687ea8fc3 0x1f0a389c7ed0e25) (w 0x1ea43d347c38fda 0x1cce3d487328f4f 0x1d423b4c7a90ed1 0x1ea43ba47518f52)) (q (w 0x1c8e3d487228eeb 0x1e6a39ec7a90e79 0x1ea4395479b8f52 0x1d763d4875c8e57) (w 0x2742141c7a90505 0x28b416347a98c96 0x1fe61e188e48fdb 0x23721bcc37906fd)))))))) (q (q (q (q (q (q (q (w 0x58c4d0437f8cbe 0x1a8c2db856a8fff 0x204e0b1855c901b 0x20560b1895d0539) (w 0x273a40bc59d1115 0x60a40cc27b04f2 0x206e1558a5d004a 0x69440ec6630b1d)) (q (w 0x170c2148604903f 0x239610c86aa91bb 0x25760ef82090309 0x25024d0c96f12a9) (w 0x15640fd89d187a6 0x17843034a2d8aae 0xaaa58ec5a91617 0x2c8e325828502e6))) (q (q (w 0x141c592c4230a59 0x2ca621f800e964f 0x2c241bc83530711 0xb41534353870a) (w 0x2a6e54d828706f3 0xe143d4823303e6 0x502595c2af0716 0x1a6a596c2a50db6)) (q (w 0x2732597c5570c22 0x11f2598c4350866 0x260c14f4b3389ce 0x6340c989ce966b) (w 0x2ce634286d6966f 0x2cae18c864b1655 0xaa401682150305 0x1ab43558635054e)))) (q (q (q (w 0xa1c54d82a89677 0x9a412f81f29537 0x9a6194838084bf 0x25e259ec1910af9) (w 0x29c092497989d6 0x2cfe0c88af6814f 0x27825a0c28715ad 0x2786343850f0882)) (q (w 0x2d0e22181070179 0x2d1606781290512 0xaf25a3c3d308a9 0x152430e4b4984fe) (w 0x2d36258844e9697 0x2d3e25884eb0a4d 0x2ce25a8c19b0391 0x2d5632e8b538a2e))) (q (q (w 0x25ca5abc65d1671 0x7a41a04b59895e 0xd54438433d867a 0x12bc2934341869a) (w 0x2d7628683c696b7 0x1e5a5afc6890d55 0x2d8e1828b6183d6 0x1b9428b835516ad)) (q (w 0x2d9e104818296cb 0x2da629d81910afd 0x2dae28a850f078d 0x2ce25b6c18f057d) (w 0x12bc2284b6f8dca 0x2dce1aa838696e3 0xc025bac34d0701 0x7ac3d14b778f22))))) (q (q (q (q (w 0xb4c5bdc33f16f3 0x2dfe05f845a96fb 0xf945c0c02b0741 0x1944072814108be) (w 0x2e1613e861c9707 0x1a7a5c3c51508e9 0x4340074b898cfa 0x4445444107820e)) (q (w 0x88411186bc9513 0x88411186c29717 0x2e3e3728926971b 0x16fa5b9c6ed16e5) (w 0x7ec5c8c78b0ffa 0x87c4fd8b8a9727 0x1c443c149fb8442 0x742ae4b9584ae))) (q (q (w 0x10843c587ce972f 0x2e6e0fd85be9733 0x741c987170f69 0x2e7637089ca8727) (w 0x1b845cfc3611671 0x2e8e3708b569743 0x2e9616c87790ef5 0xd3c1c183151629)) (q (w 0x18642bf43838dda 0x88410f82c0974f 0x2eae11082ba9753 0x18725d6c7790c39) (w 0x7e43514baf8a76 0x16e41c789ea9763 0x2ece17a8b8893d7 0x220a2a5c54b0c39)))) (q (q (q (w 0x1042bf4bb58a2e 0x88c10f8af6976f 0x1b642f088c29773 0x2ef629d85569777) (w 0x114422a838f1661 0xfd41fd857a977f 0x192c18c89609783 0x2ede01f8bb69787)) (q (w 0xd8432e85170dad 0x220c42f8bc58d0a 0x145c4654bc79102 0x2f2e16e833e9793) (w 0x2e5a5e6c5e10c19 0xc645174b9782ca 0xeec2104a2f8c96 0xf5c2ae4bcf877a))) (q (q (w 0x18d43554bd187a2 0x1e044034bd3855a 0x1a0435f4bd59736 0x220a5ecc32d17af) (w 0x232a5edc6e10df2 0x2f6e5ed88810dda 0x2f4a5eec3d70aa9 0x178436c4bd38c96)) (q (w 0x2f8629d8bb697bf 0x2d4e32e86e116a5 0x13c429483f30d75 0x16ec0fc869c97c7) (w 0x2f9e196837297cb 0x1a722a5c6930a95 0x145c4384a4d949a 0x2fae2a58a4c97d3)))))) (q (q (q (q (q (w 0x2f925f6c031001d 0x60a5f2c5bb13ba 0x6c0e54bef8b92 0x2fce1e983be97e3) (w 0x1b725d8c1fb1761 0x2a430e4bf58bc2 0x1a1437086aa97ef 0xe1a5fdc64b17f3)) (q (w 0xca435f4bfd8dda 0x30060ad855c97ff 0x1af2601c4f10d7d 0x179c4e54c058d02) (w 0x30262e48926980f 0x262605c64b0646 0x28e2606c083084e 0x49416f4c0f8baa))) (q (q (w 0x304e270882e9823 0x235a60ac18705a1 0xe1a60bc3cb079e 0x1bb41aa8b1504d6) (w 0x1f0c40285bc9833 0x307640885dc9837 0x1a7a60fc2fd139d 0xbd45f34c218cf6)) (q (w 0x924127877e97cf 0x309619983749847 0x309e2f281ab0b15 0x302a614c32517f5) (w 0x9ac58a4c2b8dc2 0x1bb432f834f0706 0x30b61a183728707 0xdd2617c2f11349)))) (q (q (q (w 0xcac1b94c31865e 0x18c436e4c3385ea 0x302c4b786d6986b 0x250261bc6850dc2) (w 0x10cc2274c3997b2 0x1b0634086c09877 0x138c61ec4cf078d 0x310634486ae987f)) (q (w 0x2c524e3c9c70579 0x2c02621c6ed0692 0x1bb413582610692 0x311629d85589603) (w 0x194418b80e512c1 0x312640785dc988f 0xf1a625c3cf0d35 0xfdc2bf4c4d8d0e))) (q (q (w 0x64429d8599167e 0x11741f083a0989f 0x1a243544c5188b6 0x272c1208b1e98a7) (w 0x234a605cc0b16ae 0x17942c84c558662 0x274c2e486a898af 0x18c42c44c5983e6)) (q (w 0xd8c58a4c5b8da6 0x13c427587c298bb 0x30c61248c3098bf 0x318627884eb0f8d) (w 0x1b0a631c6151355 0x10cc5a64c658baa 0x319e28b88a0969b 0x120621d848108b5))))) (q (q (q (q (w 0x246a5b4c59916d1 0x1b7c4934c69821e 0x31b620e852a98d7 0x31be135826103e5) (w 0x11f2638c6350555 0x163a639c0e90746 0x21ba63ac47d0c6e 0x19ec34d4c778972)) (q (w 0x271e19889c698f3 0x163c2c4823d0361 0xde61bc82a898f7 0x2ad263eca2708e9) (w 0x110c0074ab585e2 0x320633c86ba98ff 0x2832641c28518d1 0x1d40a04a0d8bce))) (q (q (w 0x171c26e88ec990b 0x98c0408098990f 0x17a41b186d49913 0x39452782a89917) (w 0x1b6c31d82ac991b 0x271632989c48db7 0x1aa41bc8bef054d 0xdda5f7c6290c5e)) (q (w 0x153c2274c8f85fa 0x324e5dc83749923 0x14a264ac3e30741 0x1ecc4024bc19782) (w 0x7464bc5bd072a 0x30ea64cc451040a 0xe3c46b4c9b8a9e 0x65415d4c9d8b72)))) (q (q (q (w 0x65c15f4c9f865e 0xfcc1f7857a832f 0x94c1bb4bc19782 0x328e28684729943) (w 0x1acc2c4846f0b15 0xbec34e446f8ca6 0x329e20683b6994b 0x1344654c4c5078d)) (q (w 0xb9602882e49957 0x32b632b84890cdd 0x32be38887fd0b79 0x261248fc6f3123d) (w 0xc5454646e98dd2 0xaba4c2c6ef0692 0x197c53642af8c96 0x32c637b86a6951b))) (q (q (w 0x32ce32385c10d4d 0xd3457f8b090709 0x197c1a94cb581f6 0x11c0d94353869e) (w 0x32e6081811c996f 0x1bbc1a78aff14ed 0x196c2f08b0094ef 0x32ee02483b69603)) (q (w 0x248624380fd1241 0x159a56fc04715bd 0x1bc43374cbd8b86 0x33060818476997f) (w 0xd4a661c5c90d59 0x1b9453643538dca 0x32d637c8cb4998b 0x522663c0650245))))))) (q (q (q (q (q (q (w 0x1bd43374cc98102 0x18400746f58c7e 0x333606a81409997 0x32fa667c6e70ce9) (w 0x25ec23c4cbf8c7e 0x2bb4185497b8206 0x102c1db4aed8636 0x110c23c8cd188ee)) (q (w 0x1940074cd38cae 0x18407c812099ab 0x33662d6867499af 0x336e54c83490709) (w 0x3376018855f0305 0x48a66fc5ad1515 0x472670c11d008a 0x1bb44a94ce381fa))) (q (q (w 0x339e574856899cb 0x33a638287ab0729 0x60a675c8df0db9 0x272676c2ab14ba) (w 0xfdc1d54cef80e6 0x33ce37c838499e3 0xaa2675c63519d5 0x5ec2b24cf58ca2)) (q (w 0x19543364cf78b8a 0x19542d3866c99f3 0x162405c858a99f7 0x33f629f85648173) (w 0x46267fc6e71359 0x287a680c0d500ca 0x11e250fc5a30a7e 0x1bc44d64d038876)))) (q (q (q (w 0x194c3208cfe935b 0x168c29f80b899ff 0x168c3364d058caa 0xffc2004d078caa) (w 0x170447d89ac87ff 0x8dc18544018c82 0x28541aa83850db2 0x34263298b3891f7)) (q (w 0x2bca66eca5d19b9 0x44468140e181c2 0xbf45d8837695e7 0x125c24e84509a17) (w 0xe141738962893b 0x14fc31e4d0d8716 0x64415f4d0f8c82 0x344e03389b49a23))) (q (q (w 0xa94154828917d9 0x14b268bc45f1a2b 0x17a436c4d198dfa 0x1b6412181509a37) (w 0x241624689049a3b 0x14ca68fc1eb0fe1 0x196c5fa4d21885a 0x348e0ba82a497eb)) (q (w 0x2e12573c65b15cd 0x120c4794d2585ae 0x9dc30e48f38876 0x244e28089129a4f) (w 0x179c694c5070db1 0x2b763238adc9a57 0x1ab2696c66108f1 0x9bc4c84d2f863e))))) (q (q (q (q (w 0x34ce13789529a63 0x1b94323831f0d55 0x343668682a49a6b 0x34de2f385190db1) (w 0x34e632484e10d5d 0xdc269dc6851915 0x102c23c4d3d8662 0x1a408c4d3f88ee)) (q (w 0x342636f8d089a83 0x350e22d83e108b9 0x19aa6a2c25506e9 0x11626a3c6550b4e) (w 0x14423b4d4989a2 0xebc23a4d4b88e6 0x122433543af821a 0x3536378863f0cae))) (q (q (w 0x26fe31f8657137d 0x195c24286fd0cd5 0x353e21485368cd7 0x188c237c5e108dd) (w 0x27226a8c5a70cda 0x13bc62a49c98322 0x192406c8a949aa7 0x355621d8483152b)) (q (w 0xe1a6abc3470701 0x2e3e36c8b8f0bee 0x356631486331a95 0x183a6adc0f90231) (w 0x110c05e4d5d84de 0x357e07b80cb0512 0x78c0ef825d0369 0x14b6281852c9ac3)))) (q (q (q (w 0x314a6b1c43f08b5 0x142429a4c538b82 0x359e119860a9acb 0x25f26b4c53f0ad1) (w 0x1bec492497d89f6 0x3a402b811a924b 0x13f434584ac9ad7 0x115c31986a69adb)) (q (w 0x35be32483db07be 0x352a6b8c3310579 0x16ac3384d738882 0x35de17d829c9aeb) (w 0x120632180d90901 0x35e621580750139 0x2b726bdc325127d 0x1e526bec685064a))) (q (q (w 0x1b8469d4d7f8e6e 0x302e3708c0a9a77 0x16d26c0c0bf1331 0x35c09e4d83836e) (w 0x361e25c844e9b0b 0x28424d6c6411359 0x110423b4a118882 0x362e0a983769b13)) (q (w 0x24fa6c6c5c50acd 0x1b843534d8f8dee 0x364632386850b82 0xb32531c63f14c5) (w 0x19441554d93834a 0x1244bd4d9581be 0x2a2a4bdc665008e 0x196466f4d978cb2)))))) (q (q (q (q (q (w 0x2e8632f8ba099bf 0x18226ccc4af0d5d 0x193c1554d9b87b6 0x32c1554d9d850a) (w 0x301a6cfc64f02ea 0xb741b84c078a0e 0x368e3b7819a9b43 0x28326d2c1751b39)) (q (w 0x283637583c10846 0x283c527835b1681 0x9b41318b4183e6 0x11dc1d98c7e9b4f) (w 0x3a63fc66108ea 0x2844e74da981aa 0xaec64f82bf0656 0x5d414382a69b57))) (q (q (w 0x96612c8932854f 0x27942f2825d0c0d 0x9740f049338d5a 0x198c1644dad8342) (w 0x36c632d85889b5f 0x36ce1eb8497077d 0x36d62f0865b0b21 0x36de19a83371281)) (q (w 0x207a6dcc0310301 0x1be43564dbb8a7e 0x27946204dbd863e 0x30c38b4dbf83e6) (w 0x12e45294dc18182 0x131c220897c94a7 0x2a364b78a8c92fb 0x8646e1c2e103e5)))) (q (q (q (w 0x36ca6e2c6ab0d4e 0xa7c34e801b0e2e 0xb1a6e3c29d0d3e 0x372e0458dc981f6) (w 0x86014802103b1 0x328a40cc819053d 0x46a651c65d0882 0xbfc34f4dcd81f2)) (q (w 0x3746249811c9b9f 0x9dc13d801f0e15 0x374e226829f0546 0x32ba6ddc5a51b75) (w 0x1a741eb854b0402 0x2db40b54dd58d3e 0x1dec389876301da 0x127c3f94dd78efe))) (q (q (w 0x187414f88d51b82 0x1a8a6ecc4310aee 0x1dfc25e8ddb8402 0x3046e08713077e) (w 0x376414f829d0186 0x15dc30e849f07ea 0x376646a843114de 0x376417c82fb1a3d)) (q (w 0x10c42bb861d093e 0xa7268fc8d514de 0x2b3a6ecc2ff1bb6 0xe141858aed0c6a) (w 0x2b3e32f834f0dde 0x3b415f804308d5 0x37761f783aa95db 0x263619884ef1319))))) (q (q (q (q (w 0x23526efc7c30d05 0x10c430e4de189de 0x1ba624886e89bc7 0x2bd26f2c4af1349) (w 0x43c1664de794ba 0x6741ae82c69bd3 0x2aae0d58aaa9bd7 0x11a26cccd99089d)) (q (w 0x25ec0904ded9246 0x37be2e3892692f7 0x37c62f0865b14d9 0x32b26f9c72300b9) (w 0x1b9c3364cad8c8a 0x11f26fbc5b31beb 0x37ee36e8df98c66 0x1aea6fec3150691))) (q (q (w 0x23c26ffc67909de 0x16f434e4e018972 0x381632d86d69c07 0x381e07e8ac518fd) (w 0x382621d84d51209 0xc2262bc1a118ad 0x28c666d8a991462 0x162c66dc40d0769)) (q (w 0x3fc03181189c17 0x383e25c84509c1b 0x37424b9c2f112e5 0x1ec43cb4e1181d2) (w 0x19b23cbc303072a 0x123c33a4e138cb2 0x243605f890c9c2b 0x130a70bc4050a6d)))) (q (q (q (w 0x184c4de4e19879a 0x2aaa70dcbe307de 0xa2c56b4aab8cc6 0x387e20c85289c3b) (w 0x11ba6a8c6e71aa1 0xbc45ac446f8b4e 0x388e018839e9c43 0x38962e384290c1d)) (q (w 0x259a713c42d0a69 0x18fc6354e29863e 0x37c63708df098d7 0x38a26a8c65b1aa1) (w 0x1bac5934e298df2 0x2c0e2cb8b02964f 0x2e25f0c59717c1 0xf746b740b98caa))) (q (q (w 0x314e3238c529adf 0x2bca687c6551a1d 0x1bc42004af38cca 0x249632589248803) (w 0x36b26bec6e11af9 0xc5c6c24dad8b52 0xa9e32782a69b0b 0x1fe262bc5a918ad)) (q (w 0x165c5de47f98996 0x327625e8c9c9c57 0x30da669c00d19a5 0x19446464c378cbe) (w 0x2fbe30f8bee991b 0x28c259dc64b1675 0x194468b4a318dda 0x31663258c589a2f))))))))) (q (q (q (q (q (q (q (q (w 0x311259fc599167d 0x7dc5f24e2d8b32 0x24ce2d4893297cb 0x16362c6862b0b21) (w 0x27aa2c8c2891b3d 0x12f460b49eb897a 0x302e32e8c0a982f 0x367e2cd859d1171)) (q (w 0x20ae41585971059 0xefa717c163126d 0x279a718c4b1096e 0x136c6bd49e78a76) (w 0x3941928ad09c67 0x20e2568c64909c2 0x43c42f4e3595b6 0x38e62cb89e69c6f))) (q (q (w 0xb4c0508bb7139d 0x724150829d0442 0x64413b89e3057e 0x7240fc829c9c77) (w 0x38ee0c882771c76 0xa8271ecbb90391 0x72c13b8e3b0026 0x14ec0c885991c77)) (q (w 0x1872720c1631c7f 0x5a41504e438f92 0x391e37189ca9c8b 0x48a690c6eb1a41) (w 0x298a40dc62f1036 0x35c23d4e498b66 0xf8e1f186ac9c97 0x18bc53a8cdd1b29)))) (q (q (q (w 0x123c06f866f0c5a 0x36561f08e2299bb 0x170420085630aca 0x39362d98e128803) (w 0xaea5cfc65f173d 0x15f2727c2d305aa 0x88c1108a47948e 0xc42af83a09ca3)) (q (w 0x18c007455f9a86 0x1a143728e049a87 0x1a1432f863c9c0b 0x172419186ac9ca7) (w 0x140c2438e269cab 0x395e3728d2e9c4f 0x216c4378b191195 0x396e2ce88469cb3))) (q (q (w 0x39763c687e509ed 0x397e1df84b5089d 0xafa730c71719d2 0x113a731c0eb04fe) (w 0x307a515c4bd1456 0x1144227869f003a 0x1c1439a80c4983f 0x399e0fb816c9ccb)) (q (w 0x331a734c75f02d9 0x12340914cc781b6 0x1b2c363863c9cd7 0x1b2e2f786dc8d8f) (w 0x13bc5ffcbff0701 0x9bc6ab4e6d8cf2 0xc5c152816f1cdf 0x385e70b85309ce3))))) (q (q (q (q (w 0x3992739c6df1395 0x11f273ac0eb01da 0x14ca73bc65d0a06 0x1a7a73cc42909b2) (w 0xd8c51a4e7b85fa 0x8fc10b8dc2946b 0x5340a5813b027a 0xaec01f80f0842f)) (q (w 0x12423a423f857a 0x13cc35d4dc3808a 0x239c35e4e7d8cfe 0x3a063e083aa9cff) (w 0x3a0e27984f51281 0x117a742c6e3173d 0x149a743c6230c6e 0x22a2744c529079a))) (q (q (w 0x782454c48f0906 0x2252745c0630346 0x1bc47264e8d8912 0x1c4c3b981989d1f) (w 0x21a42cb886a9d23 0x3a563c787de9d27 0x94c4a04e979c32 0x22a474642539732)) (q (w 0x23841664e8d8cce 0x6942d2858a9d33 0x6740f94e9b8a7e 0x18a431a8689059a) (w 0x3a7e382871a9d3b 0x3a860b587130ecd 0x39ca751c0690241 0x18fc7474e738ca6)))) (q (q (q (w 0x3a9627a86c29d1f 0x18745df849b1bbd 0x1fc427786c2977f 0xcac61147f18c3a) (w 0xf8a6efc37306ee 0x58c15043e187c2 0x78401281da87c7 0x262631a89889d4f)) (q (w 0x502754c4870a6d 0x1632755c21b0432 0x370c08d4ead946e 0x40c1654eaf8202) (w 0x12fa758c63b0c5a 0x3a8225fc78b0fb6 0x3ace14e829f0036 0x2504589822913c5))) (q (q (w 0xbdc25e84b51b6e 0x59c14e4eb585fe 0x69c1d9858e9d6f 0x2847324eb98cc2) (w 0x13b427487c69d77 0x3afe11185dc9d7b 0xb1c4d0819d13ed 0x3b064b786dc93ef)) (q (w 0x3a6a6c9c6631b25 0x13bc4694e9b8cc6 0x3b1602483b49d87 0x29d2763c5a10b15) (w 0x33841548d150c76 0xeaa53ac65101be 0x164a68ac7c70f76 0x64415d4ec9876a)))))) (q (q (q (q (q (w 0x3b360c881cc9d97 0x2732765c2771d95 0x6444fa4ecf81da 0x39ae06e8e6a9da3) (w 0x3a02769c65b0da9 0x1e0460e4ed58e2e 0xb441d18a669daf 0x15946dc856294cf)) (q (w 0x3b6e21c861c9db3 0x46276ec7c50c39 0x3ac2344edf81aa 0x14402681509dc3) (w 0x13c02581509dc7 0x336066811c9dcb 0xd92556c04f1559 0x11aa773c051009a))) (q (q (w 0x299415d4ee98e16 0x3bb623282c09dd7 0x8142ab4eef9606 0x3f408c4ef183fa) (w 0x194c31f89709de7 0xbcc17c878092e3 0x3bde37886749deb 0x3b4277cc6270591)) (q (w 0x2e9c4d54ed18b32 0xbf44a04efb8322 0x1c244984efd85ea 0x73a77fc27f1263) (w 0x3a7c02e4f0182c2 0xe9c0768aa69d3f 0x19ec25a869a954f 0x6445d382ba9e07)))) (q (q (q (w 0x3c162738eea974f 0x32ee23c8cbb0235 0x3baa783c0c10e15 0x6441988efb1dda) (w 0x11c0e881b29ddb 0x3c2602983b683a3 0x1a72785c15b0539 0x58c14e4f0d8cf2)) (q (w 0x3c46218844e9e1f 0xa72789c0d90239 0x1341db4f1584ea 0x3c6613c829c9e2f) (w 0x3c6e27885d70d75 0x73a78ec5790395 0x2a0a78fc15f049e 0x2a0e21f828d020a))) (q (q (w 0x3c860b283910ab1 0x3c8e0c983a71605 0x1c32792c2d31625 0x1a6a793c77b031e) (w 0x1b62794c67b092e 0x1441da4f2b8652 0x3cbe1c689749e5b 0x1db2093c2db024d)) (q (w 0x1dfa16dc1990eee 0x3afa798c333065a 0x2f845374f339382 0x3b400a870c97c3) (w 0x3cd673181c9039a 0x360279bc4311455 0xfdc1df4d8185e2 0x1bec26d8d2e9e73))))) (q (q (q (q (w 0x3cf637789529e77 0x15f279fc0d71ba1 0x6447314f418c22 0x3d1606b8e109e87) (w 0x250276fc0671dbd 0x12ec6364f4789d2 0x3d26076870c98db 0x278a7a5c32b0ef5)) (q (w 0x8b42be4f4d8372 0x145c5fa4f4f844a 0x278c0dc829c9ea3 0x3d5613b83711ea7) (w 0x3d5e11f80070e85 0x38ea7acc28d1465 0x351271dc1630a76 0x61c4f14d4582a6))) (q (q (w 0x30c3864f5b8652 0xec02181cc9ebb 0x10475d4f5f8756 0x10c446a84671ec3) (w 0x3d7c0508a6e9ec7 0x1f1c39e87bb018a 0x5940e74f65877e 0x142c7424f678026)) (q (w 0x3da668a846a9d0b 0x11aa7b5c01f039d 0x1b8c59c4f6d87ea 0x3dc6674844e9edf) (w 0xefc1ca84971875 0xdc5374f738f6a 0x64e0c983a7039a 0x276c3d98f311d49)))) (q (q (q (w 0xb541b84f75872a 0x113a7bbc77d05b2 0x177a5eec38f17ba 0x6e457b8b0307ee) (w 0x201c4088b9b1c56 0xe5472f4f799772 0x126c30e4e5f8f6a 0x7240af8aa49ef7)) (q (w 0xfdc6404f7d95ee 0x3e0627a84671eff 0x13025f0c3a717c1 0x13023c7c78f0fbe) (w 0x37742334f83877a 0x34862858d209f0b 0x30127c3c3611be1 0x3cc427a8f899d7e))) (q (q (w 0x202c7c4877a9f17 0x2f7430886bc9017 0x3e2640883bf1d7e 0x202430c8bdd0f19) (w 0x301434085dd05be 0x3e243a88781024a 0x308625a8c20980b 0x39727c4c7e909ed)) (q (w 0x12c43e34c05980a 0x119c744852707de 0x1a727c6c4310a52 0xe3c2274f8f8b76) (w 0x64473189cc9f23 0x1bec35f88829f27 0x3e5e5fd88829f2b 0x21e442f8e851105))))))) (q (q (q (q (q (q (w 0x198c1a688ce9f33 0x3e6e461886f1102 0x72c0e7821f0335 0x3e7e26c83c69f3b) (w 0x1bbc1c24fa18992 0x3e9618b88cb1f47 0x3e9e164831708f5 0x1e2a7d2cfa51169)) (q (w 0x10c0e54fa987ea 0xc6437d8b3a9f57 0x38161aa8e049677 0x1df27d6c7db0981) (w 0x1aea7d7c16d03ce 0x38ca7d8c6af0cee 0x38ce45f88b70dee 0x3ece4348d7d10e1))) (q (q (w 0x1ff47dac67d1c05 0x12d43c589411f6f 0x3eee33e869c9f73 0x5b40e681e50335) (w 0x2dd27decf9d1cce 0x1dd47ce4b758632 0x3f0637788669f7f 0x3eb63c58fb91f59)) (q (w 0x1af27dac2f51f69 0x1a0c30e4fc38662 0xb040c78ed49f8b 0x11ac1fa83311dda) (w 0x38cc4654fc78862 0x21bc48888709f93 0xc5c1a78fa29f97 0x3e8e43488af117e)))) (q (q (q (w 0x3f360e58e670399 0x2e3a7e7cfb310dd 0x22f41aa864b0dca 0xcfa5c7c317117e) (w 0x5c6744fd1845a 0x3f562bc89f49fa7 0xb34331865f1189 0x214c742885c9faf)) (q (w 0xc0a7ecc84910b6 0x3f6e0fc8b6196c2 0x3f7615182050b7d 0x3f7e64083f71281) (w 0x1df27f0c3a51281 0xc6c58a4fe38e26 0x3cdc1df4fe59832 0x3f9e27984f50cf2))) (q (q (w 0xfec3b6857b1f39 0x73c10f89410eee 0x126c79c4fe98396 0x3ce679886bf0d86) (w 0x8b47ef4feb8e26 0x31227efcc8111a6 0x14ec624c3ab0f7e 0xccc38580a90c3a)) (q (w 0x10435f8e7d1256 0x126c43983bd08ce 0x3fb61c888d50862 0x22327c7c2fd1f1d) (w 0x3fbe14282cb0cc6 0x66c7f8c15f0391 0x2f643b98f391846 0xcc47f788609e73))))) (q (q (q (q (w 0xfdc1d28ea50652 0xf4407488730f1e 0x3fce46a843108ce 0x2a45d7cbaf0755) (w 0xefc3e387170f76 0x104640867907ee 0x3fd47f9884c9feb 0x119c22883d11fda)) (q (w 0x10c4229839111aa 0x1c5c7bc8f769fdb 0x14ec30e80a90e26 0xc1618283709eef) (w 0x66c0f481e5044a 0x3e7402e82550392 0x1e4c3ba87230a9a 0x2a43dc87c10c3a))) (q (q (w 0x1047bb8ed50756 0xc127bbc3d108ce 0x9f461181c902be 0x14ec0c8861d056a) (w 0x3ac3898ed50f32 0x119c02088731eee 0x10c41de849b096a 0x29b2182c39111aa)) (q (w 0x29b632d85ef06c6 0x3dde4308e851125 0x177c71581b915ed 0x2c6445b4f799726) (w 0x142c4e54ff390ce 0x1b8c446865b0bc2 0x3a7fbc8911126 0x21827fcc1af0196)))) (q (q (q (w 0xc845964ffb9632 0x224c4308af501ae 0xc862a184af01d2 0x17842858e79162d) (w 0x224c375888d0cb6 0xefc1f683a5162f 0xf4419080eb0e2e 0x235421884670082)) (q (w 0x2224182884d0722 0x10c422984511fda 0xc8659d8890860b 0x198c16683791ff1) (w 0x2cb21bcc28512c2 0x21347f6c0d7062e 0x114425783051ff3 0x1872182c4310a86))) (q (q (w 0x126c73e83ab0aea 0x1f742608ffd877a 0x2a43d587af0f6e 0x1041e88ce9072a) (w 0x1a146594fff88ce 0x3452801c6e32003 0x276c00b801f1e3a 0x401625a8c8107ee)) (q (w 0x23524b5c0d712d5 0x16327ffc4311ffe 0x3ff47f04c6598ca 0x1db43bd87790336) (w 0x33c43614fe18eee 0x1efc7f083311dda 0x21cc5ec824f1846 0x7c0e781cb043e)))))) (q (q (q (q (q (w 0xf447ff8003002e 0x235421884670082 0x119c02083d1200a 0x3962678c8d50862) (w 0x10467480eb1eee 0x3ac7ec8ff307a2 0x3f8602083d119d2 0x3f267e489811f9d)) (q (w 0x216c42e900310a9 0x187413a8fc89f9f 0x1d040774fc98936 0x3f3c4294fff8f8e) (w 0x15dc7df87c89f9f 0x1c540774fbf8396 0xe947ce87732007 0x10c47df8fc91ffe))) (q (q (w 0x72c0c3804101d2 0x18743df87cc9f7f 0x3f261de849b0756 0x3efc0c88ff71111) (w 0x5c00f81cb1f9e 0x12bc46a8fe10006 0x33c4218846707a2 0x35c1428de69f7f)) (q (w 0x21ec441885f0c9e 0x5b40e44de79096 0xdc41a181e5044a 0x187433e86971846) (w 0x1ecc3ce853d0ed2 0xe9405487ab0f6a 0xf444ed8ce9072a 0xbd47d6479d8082)))) (q (q (q (w 0x1dda7d6c4b51282 0x1db43fbc7f71f6a 0x93c7d683a51f3a 0x7c0e781cb043e) (w 0x1e747dac3d1002e 0x10407484311bce 0x275c674479d896a 0x22224ebcfd30322)) (q (w 0x275c68a83ed162e 0x3efc25a879d01d6 0x114422983d119e2 0x235421884670082) (w 0x15dc7e6479d860a 0x126c3da861d0ed2 0x33a44ed83950152 0x21ba58bc04107a2))) (q (q (w 0xe2c18c830915fe 0x1be449f4cf18e02 0x33c445788b50632 0x7c0e78247109a) (w 0x12bc0748b1719e3 0x10c423383a511aa 0x18742ba8e7c962f 0x3f4c4ed80a90936)) (q (w 0xf441d28b17002e 0x235421884670082 0x1dac3b48fbc962f 0x3ef61ca87ab0f6a) (w 0xf4425780e919e2 0xde44584cf18082 0x2494325831910ce 0x19dc42683671f36))))) (q (q (q (q (w 0x2a43d5853d0c3a 0x33c400b8fd3072a 0xf4425780e9162e 0x235421884670082) (w 0x34541fb8ea486f3 0x72c15c82b71f92 0x275c7e98ce9003e 0xde41e8804101d6)) (q (w 0xde646a843108ce 0x1d9c492c7b30729 0x24447bb88b6962f 0x33c62578e591fb2) (w 0x3dde18c86fb0715 0x3cf67bb8f3d1195 0x3cf445a8911116d 0x7c0e78247109a))) (q (q (w 0x33c40758fd319d2 0x1041e884af06f2 0xde646a843108ce 0x1eec00f8f1d0755) (w 0x32041fb87c713b6 0x235421884670082 0x25847e088709223 0x361418b864f1a1a)) (q (w 0x2122678cfa301ae 0x33c4429885d14ee 0xe2c6fe838894ef 0x2224678c8930dde) (w 0x73c1238d0d909a 0x29dc0758ce9003e 0xf4425780e91222 0x235421884670082)))) (q (q (q (w 0x29da488c379096a 0x276c07583f71902 0x12d448880171fa6 0x12bc074879d06f2) (w 0x104228845307a2 0xc1446a843108ce 0xde638b8fea860b 0x1e76440896b10bd)) (q (w 0xfdc294836d1d49 0x2f64124894107de 0xe940c689409223 0x368e6d1877a9bfb) (w 0x34541fb8ea50666 0x3c7c48881cd1bfa 0x72a78ec79d17b2 0xcd415c877f02be))) (q (q (w 0x38c41fb8ea5066e 0x3c7407587170e26 0x235421884670082 0x244278ec4b90962) (w 0x362c02e4911849e 0x38c46fe87231de2 0x12c429d83a51efa 0x1c8c3908f389b17)) (q (w 0x3a940a9833300ba 0x34541f783f70a52 0x1e745ec89111b16 0x235421884670082) (w 0x362e78e84b90962 0xcd415c8ff10ef5 0x14a4752808d066e 0x1c3471883ef07ee)))))))) (q (q (q (q (q (q (q (w 0x362c0758e9f0e2e 0x10c423380411e3a 0xe441e8884d11aa 0x34544078f78811b) (w 0x21c26c5c2490f86 0x1b844af4f1d92d6 0x3ce678e86851e3a 0xb5c6d04f3d9cb2)) (q (w 0xc947cb4da18d06 0x6e42ab4f799102 0x9f416f82bb0c22 0x3e5e611836d06de) (w 0x1dfc1b882d70c39 0x62415c82b70a9a 0x16fc7cb81cd039e 0x3e340a98e9f1e3e))) (q (q (w 0x201c3a680a71ef2 0x3ac38b870d0e26 0x1041e884af1e7a 0x12c446a843108ce) (w 0x213404683910972 0x1d1c00180ee811b 0x3a923a6ce3113b6 0x7c1fb81cb0572)) (q (w 0x275c7e98ce91a2a 0x1d324ebc04101d6 0x1ed23a6c4b107a2 0x37ce1ca8fbd1be6) (w 0x37cc79ec0171ed5 0x23341f7852902a6 0x275c02089110e9a 0x10c423383d10962)))) (q (q (q (w 0x1e74425491191aa 0xf444eb89111be7 0x10c423384b90962 0x30a4448491191aa) (w 0x12bc7cbc8931ed7 0x234488884d0972 0x3df40af8a2c811b 0x14ec2bc85d9154a)) (q (w 0x1b0c0c683389223 0x1874340891115ee 0x1e9c38b853b0152 0x1042188e311a2a) (w 0x12bc7f649118962 0x83c7d84f7d8a86 0xb2c1c087ed0c4e 0x215c75286630652))) (q (q (w 0x212448888cd07ee 0x12bc218846701d2 0x12e442d831f06ce 0x57c12881c8841f) (w 0xcd419b82b90ef6 0xfdc2948ea502aa 0x1c34718875707de 0x3df410780eb0e2e)) (q (w 0x235421884670082 0x17dc662420f86ce 0x1aac30f835516e6 0x1a143728e57063e) (w 0x83c7f6885b10ba 0xf4425785430722 0x33ca107c08d0972 0xfdc7cd8ea50652))))) (q (q (q (q (w 0xd9c07489db119a 0x3452488c46713ae 0xca436183f70af2 0x73c0e582470702) (w 0xc5c4888017003e 0x1fb2488c4670082 0x215c7d8834d0b9e 0x3a44ed88cd07ee)) (q (w 0x331642a864708ce 0x73c12386f91321 0xc7c6628017003e 0x275c488885b1092) (w 0xa14358491188ce 0x2f6c1c546b19f96 0x33a400f81cf048e 0x193c35880eb1fa6))) (q (q (w 0xf4425783171fda 0x235421884670082 0x34d2358c3670972 0x216c42e88550d0a) (w 0x23410789110d62 0xf44257843111aa 0x114c18284b90962 0x3ec2046c43108a2)) (q (w 0x3fb43ce420f87ee 0x1ac60d7858e860b 0x1e761a2834b03e5 0x1ab45e985b71801) (w 0x4c5f849118dee 0x4c00d81ce9323 0x93c5148ebe93af 0xfdc1148f6313ae)))) (q (q (q (w 0x3bb419886c31dd6 0x28a65ec843108ce 0x275c5e9d0031845 0x2fc638580410142) (w 0x2844398bd91452 0x10c42338041011a 0x18402a4c0191aa 0x1b8c4c34cc580fa)) (q (w 0x26024c3c68510ce 0x3c744c38cf3850a 0x21bc67988ca930f 0x15dc7908fac9a6b) (w 0x61c1428fd7074a 0x261c69a8861097a 0x72c124824f030e 0x3d8c009801b13ae))) (q (q (w 0x10c423388d501d2 0x34d6049805c930f 0x22dc71983251221 0x348441249119852) (w 0x95444988891a43 0x38ce2578f6313ae 0x30060468c0110e6 0xa947f68a030701)) (q (w 0x3d8c4eb8247062e 0x300404684af017e 0x1043854a038526 0x235421884671803) (w 0x219c37d82ae9caf 0x92c3bd4f1d9786 0x3dde7bb8dd08497 0x113c233801d1ec1)))))) (q (q (q (q (q (w 0x2347b0c43111aa 0x280e50182931efb 0x3e8e0ae82f90545 0xa8c0e7836914c9) (w 0x3ef600b801f0542 0xde2783c0c31e0d 0x114c7d183d11f7a 0x308c17c8d3c86f3)) (q (w 0x3ef638687130ef6 0x2f64050804117e1 0x3efe00e8ed497e3 0x2344258a2917e1) (w 0x235421884671406 0x5740fc82a29453 0xfdc33f83be97e3 0x21ea7e0c6c30d7e))) (q (q (w 0xfdc3c74fcb9b1e 0x3f3e35f86c30cfe 0x3f867e789251e61 0x58c0ae82f11f96) (w 0x395c13d82a1053e 0xf44257869108ce 0x3f2e218845108a6 0x24dc7f5c16319d1)) (q (w 0x2354233804101d6 0x10c4228845307a2 0xa840b18fe09fe3 0x21e47d1837904f6) (w 0x119c0208ff11f96 0x114c1e8869111aa 0x363a7e5c43108a2 0xa8c43c887b05e2)))) (q (q (q (w 0xc0b0839106f2 0x114422984af1f96 0x235421884670082 0x27e40c48fbc9f97) (w 0x119c020887317b2 0x30406188d50862 0x3f2c7838fbd9452 0x10c423380411452)) (q (w 0xfdc2ee4a2991aa 0xaec36281911f97 0x7a419a827d0d02 0x280e501884c8d8b) (w 0x3f760b18fdd0ffd 0x3fc649b81611fe1 0x1bec6c78a9310d1 0x58c7ffc2f11fef))) (q (q (w 0x395c13d82a1053e 0x400e2188451095e 0x5841c88fff0545 0x114425784532006) (w 0x38aa7ffcff10862 0x15c7ce81cf1736 0x400e403838f0232 0x113c4098e211029)) (q (w 0x1a4421881632006 0x32d44344e218df6 0xc7c26d8ff6a007 0x30c384876d1c42) (w 0x10405f8dc10182 0x2354074843108ce 0x24c74f4e219ffe 0x80c802c1cf1fef))))) (q (q (q (q (w 0xcd4360420383f2 0xfdc1fc82030606 0x1c343ca8ddd1daa 0x58c71f829d0d83) (w 0xa72803c2770d22 0x1dec03d815d0406 0x3b547658337066a 0x1ed41ca83b90796)) (q (w 0x30c38687311b82 0x15b2804c2770182 0x1b02805c27702ba 0xc0c0fc81c90322) (w 0x1b14805829d0d83 0x388413b8159200e 0x1f0440887570f2a 0x30c0608dc10e1a))) (q (q (w 0x10c423380411ffe 0x28a41b3869111aa 0x9ec72b4e219406 0x114c0b183910542) (w 0x32d44334fff8862 0x402a806cff1200f 0x124c08d500b82c6 0xc0c0fc81cf00ae)) (q (w 0x9dc362900b053a 0x1c344088795200e 0x2fc06180c11b82 0xd9c5018e21201a) (w 0x111c33386911452 0x119c02080e908c6 0x2202514c8d50862 0x114c1e884671fc2)))) (q (q (q (w 0x3f7a710c43108a2 0x38847f0c4b505ee 0x57472b827b053e 0xf44233816102c6) (w 0x3886218845108a6 0x220425a82ff1fbd 0xa8c13d827906f2 0x119c0208e210542)) (q (w 0x114422983d111aa 0x3f844484e218862 0xf44233827b053e 0x3f7e218845108a6) (w 0x3e742bc8c810605 0x1dec388876f0f22 0x73c13c821f17e2 0x5c15082a30396))) (q (q (w 0x2354233804102c2 0x3f7a7f0c43108a6 0x395c13d82a102ba 0x3c1c71083671fc2) (w 0x235421884670082 0x38847de8ff09c43 0x1dea7deca031452 0x3f7e46982ff066e)) (q (w 0x3ef41b381590d81 0x1b14805829d1fbe 0x1f0440887570f2a 0x3fc40618dc10e1a) (w 0x280c710827701d6 0x235423380411452 0x23347ce46c18862 0x1cfc3a1878d0ee2))))))) (q (q (q (q (q (q (w 0x37f43b78f9c9407 0x3ba514c1cb0ef6 0x113c5a684b71406 0x3d8c009801d0036) (w 0x28421884670082 0xfdc7994a0391aa 0xae40c884b70d86 0x275c0e5844f169a)) (q (w 0x3d8c009801d0036 0x119c46a808d1406 0x276a501c6c10862 0xb4c35f4e21919a) (w 0x12c468a4f338d02 0x3dd43cb4fbd896e 0x38847998fbd07ee 0x57472b827b053e))) (q (q (w 0x2354233804102c2 0x3ffc25b84b108a6 0x3dd621884510972 0x9ec1bc8fe11cad) (w 0x1042288f750542 0x3c1c46a843108ce 0x235421884670082 0xc0c0fc81c886f3)) (q (w 0x3f2a72bc3310572 0x3b2c4f186c30312 0x402c14e8fdf1cae 0x1c3440887950d8a) (w 0x3ac7f880c31b82 0x104501837904ee 0x1b0446a843108ce 0x178429f8db086f3)))) (q (q (q (w 0x3a1445f46c18b42 0xf1a362c869115e 0x395e2118a038852 0x3dd602081610e15) (w 0x300400b8bd3039d 0x1047ba82a104f2 0xf440b08fea97a7 0x3bc434c85be9eeb)) (q (w 0x1c5c4038ce90ffe 0x104228845307a2 0xa8c46a843108ce 0xc0a7e5c2a10c32) (w 0x1c445148791096a 0x72c0e78bf1043e 0xa8c13c8fcb002e 0xf445e98f750542))) (q (q (w 0x119c020845108a6 0x2bea7bac8d50862 0x14e41c686c50c8e 0x2244218849b0c3a) (w 0x2bee17d816302b6 0x13043ef87b10729 0xbec57d8fcb87a2 0x12d43cb4afb82c6)) (q (w 0x1f0c3e6479787a2 0x1eac1d2853c9fc3 0x1a5c30e839513b6 0x24a7f5c3d11f96) (w 0x24e0e6805d083e 0x173c45b8f951609 0x1b14323856b1206 0x24c12388911f32))))) (q (q (q (q (w 0x1f4c03d806f02b2 0x1cb4391872b0eba 0x15dc3d587b50f5e 0xb4c29c8fc9072a) (w 0x12d43cb861d03d2 0x10c47f583bd0936 0xbc41e8838d095e 0x56c0b1815d15f6)) (q (w 0xc13d82a1053e 0x10422884531eea 0x23446a843108ce 0x197c168453986f2) (w 0x12f425a87c68d8b 0x92e128824a8e57 0x21ea128c4db1111 0x1cb643488af159e))) (q (q (w 0x92c10f8e9f0395 0x3c623cbc70d0ef6 0xee47c147af85ee 0x2bee04782568fa7) (w 0x3fdc0e64f19883e 0x2cdc3cb81c89eeb 0x18742bb81c89f07 0xbfc18187f303f2)) (q (w 0x3e5638687951f06 0x205476a86990fa5 0x30c226881313ce 0x14e27e4cdc10fc6) (w 0x10c423380411e0e 0x2843854ff191aa 0x10c423380411fef 0x261c4264fff91aa)))) (q (q (q (w 0xde47ff801d089e 0x261e7f884310a72 0x3fe2803c1c315f5 0x12bc4398a770a86) (w 0xde47ff801d089e 0x235421880e90a72 0x1dea29cc9871fe2 0x29de0e489878312)) (q (w 0x114422983d119d1 0x36ae0c88daa9fe3 0x3dc61dc87d31ee1 0x3ffe24d82d70fe5) (w 0x24da806c1890391 0x3fc2807c0c302c2 0x404680784311c5e 0xbe41798c2314ed))) (q (q (w 0x3dc2809c277053a 0x24a7b8c7170fc6 0xf347ba409380de 0x89c049c09307b2) (w 0x1c3439387170fb2 0x24a80ac7090e3a 0x1c5c3ec901500f6 0x1c7438687310e4e)) (q (w 0x24e76a81910e12 0x2bea78cc06f1e31 0x1ec78c83d9079a 0x1f640498e510386) (w 0x1e1439887270e2e 0x1d5c0ac8ed50322 0x8ac03d40938e1a 0x3dd472890068387)))))) (q (q (q (q (q (w 0x113c67483cb07aa 0x5746d581590126 0x6443c2875704ee 0x3dc476a8ecb0386) (w 0x24e38687310862 0x70e0fc8e4f0f2d 0x64404981c9053a 0x10c413b8f711daa)) (q (w 0x40140df8afa8127 0x8ae0f48e4f03f3 0xfe4101806f0606 0x3b546ee8159071e) (w 0x38fc14e9013089e 0x9dc04981631f92 0x1c5c3e087130862 0x1e543c287570e4e))) (q (q (w 0xcbc3bd40938e1a 0x95430e837105ba 0x377c6d581570f9a 0x9dc80982fb02ba) (w 0x261c7ba47318eae 0xfe430e806f0cfa 0x3b546ee87cd0772 0x1c9c38b87c10e26)) (q (w 0xf4c35149878e1a 0x1cac730844f202b 0x8843bd50178e1a 0x6e433e89e32033) (w 0xe943e689870c3a 0x9dc0ae829b202e 0x406e389870d0862 0xbfc3cb8f83130d)))) (q (q (q (w 0x56480d829d05ee 0x1c4c21882770e62 0x40124c3c70d0eae 0xbdc0ac83f90f2e) (w 0x376476a8ddd00de 0x38fc64e829d2026 0x24c4c381631f92 0x1f0439387572022)) (q (w 0x403c38b870d0e26 0x24e07680eb04ee 0x22fc45c850b1635 0xadc117877a930f) (w 0x2cfa15ac27d056a 0xb7430e4fc98bbe 0x3ddc45a501b8576 0xaea7bbc87910a6))) (q (q (w 0x3d8c046501d9496 0x235421884670126 0x3434439501f8a72 0x113c4eb82471c66) (w 0x24c046901f003a 0x14e41bc88d508ce 0x400443d40938862 0x14f43f845399102)) (q (w 0x1eac3d882f306d6 0xfdc1ca829f0a52 0xc13d88cd07de 0x119c0208bd30e9a) (w 0x12dc25888d50862 0x3ac80847b1889a 0x119c46a87b10082 0x3c023d8c44d0862))))) (q (q (q (q (w 0x1f323f8cce91fa6 0xc0c16b861d1c42 0x1ed43d9815d0f36 0x9ec1ca829f0542) (w 0x87c5144bd38006 0x2fc415081cb04f2 0x3f4c3f88161201e 0x11343d88bd319d2)) (q (w 0x235421884670082 0xdc23d8c4b70962 0x404c0e6829b0572 0x3e340a9870b1d3e) (w 0x28406187130e1a 0x235421884670082 0xa747a6870a8fe3 0x3e3413c82f306da))) (q (q (w 0x30c389870d1846 0x10c423380410142 0x1ec422988d50fe2 0x55429447f18862) (w 0x278c03781bb0122 0x3ffc16e81e7053a 0x3fdc13b861d0fe6 0x23341f783f90f9a)) (q (w 0x1c343ab87270e26 0x6ee23380410142 0x1fcc7ff82dd1ea5 0x1f347fb82770c3a) (w 0x1fc471888cd0376 0x2840618dc10e26 0x12c425b87b108a6 0x235421884670082)))) (q (q (q (w 0x1ec6801887a8377 0xf1a3f8c31f15b9 0x5342678bd38a32 0xe1c637812b027a) (w 0x2fc645f887b063e 0x30c67483cb0a49 0x6ec228844f0142 0x235421884670082)) (q (w 0x397a0ddc3790126 0x30c6e083ef0796 0x12e4228844f0a4a 0x235423380410376) (w 0x216a0ddc0930862 0x343642e88551b22 0x12e425783791f2e 0x220a1bcc1bb0126))) (q (q (w 0x2f6c68689510a72 0xde40dd8f7c8a73 0x21745e188708377 0x1c5c4038fdc86f3) (w 0x12e45e1c39104f6 0x114422982a1096e 0x404c3854d0d82c6 0x119c02087130e1a)) (q (w 0x21c2710c8d50862 0x133c54b4e33940a 0x21cc4488e29078e 0xa7476a82f107da) (w 0x2fc60082771c7e 0x343406180c11c42 0x58c23388d50082 0x38860dd84310126)))))))))) (q (q (q (q (q (w 0x3e0c1df82f71841 0x14942dd83ef1bba 0x388425c8c9d165e 0x30c6e080c10f82) (w 0x235423380411a1a 0x6ec049843102c6 0xc1c1b785289a1b 0x66c15c80a705be)) (q (w 0x201c3a4876b0f36 0x2e6c5ea83ef0ffa 0x7ec10f80411726 0x72c30c86110a76) (w 0x6c7b38f21172e 0x12c425b8f630026 0x343404681bb0126 0x3d84218846711aa))) (q (q (w 0x3d820ddcd0d011a 0x23404981bb0972 0xde4465408d9a1a 0x36445d088688127) (w 0x1b1402581b28377 0x1b6431a85e90bc2 0x2b82183c65f0dae 0x170449f82f110a2)) (q (w 0x1b845cf886086f3 0x105436e46c589ce 0xc1c0a8476b82a2 0xf1a183c0fb06c2) (w 0x1b1444848518106 0x108c6264ae1811a 0x2b8657088929727 0x201427687e10fa5)))) (q (q (q (w 0x3e8c5e885bf1722 0x10c422887ff093a 0x2e7c43345bf82c6 0x313601d8faa9723) (w 0x11ac01f80370395 0xf443c74c4d989a 0x388622884531a1b 0x55a71fc0c313b5)) (q (w 0x3cc41b8837304aa 0x14ca72fc15d0536 0x222c1288cb31726 0xf2474fc8890dee) (w 0x139c74f4e3f9c7e 0x113c3c783c9011a 0x13d471084e71c7e 0x2b8404684ef09e6))) (q (q (w 0x3e42710c8910862 0x1c5c74fc3bf17a2 0x16fc62680c30182 0x13cc27a8e2102c6) (w 0x16fe046843115c2 0x21ba570c3790f61 0x38cc4414e21860e 0x38cc3628e209c67)) (q (w 0x21e2362c4e717b6 0x2b84710c6f70df2 0x108c6e5815095c3 0x14cc1a680fb085a) (w 0x220443788b50e02 0x114c257838d15c2 0x10a45c9442d88a2 0x1ec63d885331966))))) (q (q (q (q (w 0x22bc43c85c11b79 0x38fc22747b18f62 0x10c471087b1095e 0x2b863808a048f63) (w 0x1ec4440886f116a 0x13bc27984f5085a 0x10b627384310d8a 0x114c1508bd11785)) (q (w 0x1b123d8c16308a2 0x3a7a362c08d0b7e 0x370436284f309ea 0x10b40b18c4d0f62) (w 0x10b604684310b7e 0x22da2dfcb91116d 0x2b3c45a46c58df6 0x1ec6465888110de))) (q (q (w 0x21e2396c72d117d 0x220a5c8c6e50dc6 0x1c5a362cb910d8a 0xa841c88db304f6) (w 0x58c22884530ffe 0x2e4e1fa8ee89723 0xa845c8839104f6 0x2e460b1843108a6)) (q (w 0x2aa5e1c2791f05 0x13b44ed40ab81d6 0x12741e88fcb1b97 0x10c4807845108a6) (w 0x1fbc7b884f69c67 0x187472f849f1c7f 0x404c0ae8dab0f92 0x1d4c38687131b82)))) (q (q (q (w 0x2bb471980c10e0a 0x397e807843104ee 0x3a7e15f81911da9 0x3b2c2c0822d0bbd) (w 0xeec7b94ee98322 0xb743f94f01877a 0x278c2c087c90c3a 0x3c0471f42dd84ee)) (q (w 0x1fce21880c11b82 0x15b419a868105bd 0x15b613b815d0536 0x64476586b90b01) (w 0x79403d82028d73 0x1f2430e82d70606 0x15b414e82d78d72 0x13d409283bf0796))) (q (w 0x5643f9900909e6 0x1d4c6e0843104ee 0x1c3a787050f22 0xc0e06087090e5e) (w 0x3046e084311c7d 0xd73 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(16,792726454290980997),(17,103366240837765),(69,113260906021007),(70,50779349004306307181355049),(73,76773910655343426886090804),(83,155037179535383),(85,26297162090371741957390355),(92,9187550532977523703905),(102,118761551216787),(112,125906229543045),(131,14429642884),(133,106115154387079),(147,155037179830299),(201,31435871731119442756968455),(203,463901001544548359),(221,9408979010358151512118),(225,17281201308377944275131632634707361796),(232,1035925232752582793),(245,220455974060076),(252,1863592407040327320802473164888560019342452231946153017348),(257,141570758156406662778598415596082377572356),(263,5132053815797784654234914101256263),(267,999920073891299476),(275,30239925592079),(277,15266548998474361579289868424012430600009929339460535109861380),(287,10256777048639016419346),(293,1783457341564592145),(296,16980353120),(297,222853690697250030531020988462),(300,106115355779241),(303,106115355779217),(308,106115489988671),(321,15089697890763104739346),(338,103366241058964),(339,1031427681311695017),(343,1153060605781254292),(346,980481758603432138102689423374),(353,292766963879641105),(355,104465886920854),(359,12148121733),(363,50731766577876470563200531835224187526673286450728163582229827724237046448935292253552644),(365,30829748429675369062522886),(366,4549523543418440531103224419810784822532939814),(370,14966907031),(373,9076897086833086128283),(374,4649007398023202455628),(385,760195619444121268073757852546798207523023872702382391300),(386,68916889100670195013779510),(387,1153061707239055528),(388,106115557138606),(389,12953559214),(400,68917073743765065298149500),(414,1432213955031851062),(416,106115690905654),(419,12953575596),(420,140200686117036),(425,140204712665271),(434,76774980764688875326193806),(444,77380587539282838314983444),(447,77380661434354321914781846),(449,1148539963723669685),(457,3099395315889445421062),(471,999917878962151559),(479,224306412503116),(496,1153060606586691772),(497,454892702778335252),(511,38387453479846891496267846),(512,76473745668179870453874900),(534,3407751859117066763501077770182697),(556,990910679573102740),(560,34088551882774),(567,140204444541154),(568,114358941237381),(570,999917878962077846),(573,135802303979668),(576,136903963369685),(590,52232909922324),(595,9371954918370892693659),(607,3542193746401240399948),(662,77380661308244735987212496),(668,626473225859263247584059719732),(670,213861857525859),(677,37782953708079925550268453),(687,604185167070210948325298184340),(691,1062977070777794724),(694,172880058861447813125666549006369822916612),(705,73753035317191154129739940),(706,1148553160883421371),(710,1071984270166769830),(712,125906229469331),(735,77380587516765934992490550),(820,77078097870495644843958422),(821,1121530463204942039),(825,1153058410315186389),(826,140754200363224),(833,14905536733288342437946),(854,1153060608667254972),(856,74357498236005667501957255),(860,1405115744178719337263838561920305441057849348),(864,140203236565190),(866,1157564200911634496),(867,77682892848727232232439986),(868,1121531562716496053),(869,77078245480481981489201327),(876,1153061708313116862),(877,604183655728356383366185123981),(884,140204444647649),(890,1139547611432943809),(898,213856219611140),(899,106115624206397),(900,216055242866692),(901,243207025469734916),(902,218254266122244),(903,414377898519330836),(904,213858904293420),(905,222652312633348),(906,3318039),(907,224851335888900),(908,81919790981188),(911,3252489),(912,3318025),(913,3350793),(916,3285261),(917,1783494178157273166),(918,8412282806146628583478),(920,302344864238084695661921659899303082341692455551811588),(921,3350799),(923,3252501),(925,3318037),(926,3350805),(928,3252503),(930,1153060608666992819),(931,3350807),(932,3186971),(933,3219739),(934,2028481148843450010019422204518406),(936,3350811),(941,3318049),(942,3350817),(944,3219749),(945,3252517),(946,3285285),(948,3350821),(949,77078245480477032680243350),(951,3252519),(952,3285287),(954,3350823),(955,216057927548972),(956,14646976032994075500562),(957,217707194990636),(958,14905230450026009223186),(959,222105241501740),(960,224854020571180),(963,3285297),(964,14351828127814722674706),(965,213861052039244),(966,216060075294796),(967,4575224926977527496780),(969,3219773),(971,2109514214635295616627473402347524),(973,3350845),(974,106115691372716),(979,3350847),(980,1153060604975915181),(982,3219781),(983,68723436593188),(984,9297726534878826594358),(985,3318085),(987,3187015),(989,3252551),(990,3285319),(991,3318087),(993,222657145061452),(994,218259904036963),(995,217709342736460),(996,224307217989731),(997,216060880781411),(998,222108194734179),(1001,1567320846489067599),(1002,3285329),(1003,3318097),(1008,3318109),(1013,3318111),(1014,1040435979809554582),(1016,1153060609606852801),(1018,14499708363666732302394),(1019,118781573913557492344143916),(1020,1153060607526371541),(1023,3984965149811403989012),(1025,3285357),(1029,980486898272281048092235907116),(1030,604183958513249628683049336892),(1033,3984965149812410720297),(1034,3837377668281373466665),(1035,125352446599209),(1036,18135842856281024290144260),(1037,74660172399250796243648660),(1038,8560329705973257527462),(1039,8560329705973257527465),(1045,8486529173794392449040),(1063,140754200363233),(1064,119860458823823),(1108,119311306784854),(1126,463924093772251215),(1127,1107989974220185750),(1128,103366241099909),(1129,69827377741886),(1130,51682885672982),(1131,563009333223923780),(1132,69825297276990),(1133,108313439240333),(1134,9445804950009323200717),(1135,131401304367238),(1136,1071984270166614182),(1137,1153061708313116883),(1138,77380587633871627382128813),(1139,67624126308374),(1140,123710025089228),(1141,51682885394454),(1142,9445881522748330311893),(1143,9371810785588281720979),(1144,50583374045204),(1145,17114521813),(1146,12147925126),(1147,1237124),(1148,1067452076055625780),(1149,140754602934465),(1150,495453140528439366),(1151,14563606612),(1152,14563606624),(1153,9408979022452780179644),(1154,1013430876733325493),(1155,51682885673030),(1156,1153058410180837502),(1157,9408695258289840373902),(1158,990910679572062229),(1159,9408979022453115945148),(1160,626464157476869180407486873668),(1161,8302025743849005637831),(1162,140200551858348),(1163,14563410004),(1164,14563410006),(1165,140200014921878),(1166,968378385771675798),(1167,1139547611433017560),(1168,135255031472338),(1169,69826371108947),(1170,1824012829767278596),(1171,9445881522748867313852),(1172,837769048171552933),(1173,572024229194113079),(1174,8412724170455587283040),(1175,136901949841586),(1176,387322213545590788),(1177,9445872506202891190441),(1178,140750441906345),(1179,30240126828564),(1180,14295408692),(1181,9999908916),(1182,1116974629257904180),(1183,1153060608197492924),(1184,3320765255823988736044),(1185,1148557009240989885),(1186,1153055659521933398),(1187,1153058410180837559),(1188,16712114228),(1189,16442654772),(1190,134153036538003),(1191,1098995419684708499),(1192,9445872513898734166197),(1193,140754602696880),(1194,1148522370866495638),(1195,855784545856962695),(1196,9335097462319832473764),(1197,1148541612990840974),(1198,574473093641759578005508784260),(1199,1153060609606779061),(1200,1098981675453816980),(1201,105015844151461),(1202,1153060607593390268),(1203,140754468577468),(1204,14563606614),(1205,16980041909),(1206,855784546259771542),(1207,140200551833772),(1208,140204713124072),(1209,1153060607592603709),(1210,47834460618772),(1211,1013428677844189334),(1212,69825498669118),(1213,972895729294164103),(1214,1139534415481462938),(1215,77380587521269540660576461),(1216,1148518522240155798),(1217,46733808001044),(1218,9408852893623721042068),(1219,77379665184038361351635044),(1220,1153060608667254963),(1221,140750441922729),(1222,4685909891719199383574),(1223,12282159236),(1224,468396903785209861),(1225,14967038078),(1226,454896551270359060),(1227,9002984003701568995476),(1228,32989040254996),(1229,623993719446414914264226988204),(1230,117107988676740),(1231,14295408774),(1232,1148518522240204950),(1233,1071984268623085677),(1234,69827377725500),(1235,1153052362061488304),(1236,571992890495336480),(1237,571992890495352870),(1238,139104933036261),(1239,10000318596),(1240,1220742),(1241,572025878327337013),(1242,14496628869),(1243,76775054650753708889129102),(1244,68725651243059),(1245,105007051849766),(1246,572010484829143110),(1247,1139547610493419735),(1248,201766424133708),(1249,4095636601008770613294),(1250,1148554810553598168),(1251,572008834085085206),(1252,38387195238940657437827113),(1253,9445881522749001547998),(1254,3320765255821304053764),(1255,2140029502323630850052),(1256,32946549349750620708782124),(1257,139100905971886),(1258,130300517498940),(1259,468400752277233669),(1260,32989040255012),(1261,3689754181594427990020),(1262,554002134774620196),(1263,572010484829167686),(1264,16980336855),(1265,34088551882790),(1266,16980091054),(1267,3837386693623106936873),(1268,130300517498972),(1269,563007134804648013),(1270,130300651741276),(1271,9076897063191639670932),(1272,604186074354943536038968729682),(1273,137997232881726),(1274,3837377660034230853670),(1275,9408695262137929769110),(1276,571992890495377446),(1277,69822679752751),(1278,572025878663045180),(1279,752170961121763378),(1280,752170961121763381),(1281,123709689569486),(1282,17181450423),(1283,9445881521099734106327),(1284,77380034150470326601253037),(1285,1153052362061512877),(1286,9408974512256620175567),(1287,140204578291884),(1288,1108005919353659542),(1289,12953575613),(1290,17181450416),(1291,114905475416096),(1292,69827377856604),(1293,1153058410315186357),(1294,4686035998007666155573),(1295,1121526065091354820),(1296,77380550686333686760472748),(1297,604184865318429912086008791125),(1298,122058542899350),(1299,83017289097254),(1300,9500764294615695641006561732046626002703617163270),(1301,563017029335531597),(1302,2109620692289712716710386317246500),(1303,1139516820879220900),(1304,17114341557),(1305,945853788350218387),(1306,1148539964663128218),(1307,1040433780048076967),(1308,105011884277870),(1309,563017030140862524),(1310,125350030385157),(1311,130306356584580),(1312,936845491261546632),(1313,67623992074260),(1314,1121523316177813670),(1315,4058752127206357917734),(1316,563009333223923732),(1317,68726725247027),(1318,4612172464368527114300),(1319,12685058222),(1320,68725651431484),(1321,563003285440069692),(1322,990895283725566097),(1323,140202498285778),(1324,9335151507164830122148),(1325,382843355278901268),(1326,1098977826827509908),(1327,990895282047819909),(1328,8560320698775009263749),(1329,139104933036264),(1330,69825297104947),(1331,609126650398519927660924878935),(1332,1148553160883396798),(1333,122602056810528),(1334,1153061709319823535),(1335,47834460635158),(1336,38387896237737305700835372),(1337,30240126844950),(1338,118761551528117),(1339,980479945325401194999694303268),(1340,1067421839351357493),(1341,120958896734355),(1342,936845491127328910),(1343,563000534983155732),(1344,936843839980814476),(1345,14295687315),(1346,117110270509203),(1347,9076811514592278274246),(1348,118209782145156),(1349,136905708339413),(1350,9445881522748464226476),(1351,9408965501208202059959),(1352,9933226007),(1353,140750441906359),(1354,139102718173394),(1355,120960977436820),(1356,140750441849005),(1357,9003038032051945513128),(1358,140754200363223),(1359,1107994922022486151),(1360,990895283725705364),(1361,14497276038),(1362,38387490413869084560539692),(1363,3837386685925653004295),(1364,140754200355032),(1365,8781695141208258961583),(1366,14496882823),(1367,1098997068482363525),(1368,136904768757976),(1369,140750441865397),(1370,9445872513900344090685),(1371,17181450428),(1372,1153045214564909263),(1373,1153045214162247888),(1374,1153045214162247887),(1375,1153045214162190541),(1376,74357424264358147099336872),(1377,9076838540034976899143),(1378,14496743557),(1379,9003002018649834406021),(1380,136904701649112),(1381,12617949348),(1382,16711999713),(1383,140202833617079),(1384,140754468642997),(1385,77380587354613805667205188),(1386,633901771608996330661837840452),(1387,1126004373065261234),(1388,120958897053844),(1389,126451958226985),(1390,1153060609606852796),(1391,9076843046387410083975),(1392,15101075639),(1393,9445881518900173889726),(1394,124807187701924),(1395,1153061709118496990),(1396,124806717800596),(1397,118211795779765),(1398,391858251249369095),(1399,9261364533069014925476),(1400,999903582626168977),(1401,7969961830873688367239),(1402,1148518522441531542),(1403,495453140528439334),(1404,1040435979809628310),(1405,50512286591066231371096169223242743816),(1406,122058073038998),(1407,1153027619761283222),(1408,140203236270257),(1409,544992186539229222),(1410,140750441808044),(1411,1153045214161264733),(1412,139101174472878),(1413,9445881513402213130416),(1414,9076870068535266418886),(1415,106115154362518),(1416,14497013908),(1417,69827377872958),(1418,9445881518899099844780),(1419,1319609671501783044),(1420,17114259637),(1421,1153061707843354796),(1422,9445881513402145570985),(1423,9445881518899099713708),(1424,1153058409375260853),(1425,9334876759545986842757),(1426,9445746397716005191887),(1427,1148541614803321039),(1428,117112149426308),(1429,9445872501802294223016),(1430,8412706192895818137748),(1431,4612172464368527310884),(1432,3136320334185749331972),(1433,9076766473646993752159),(1434,382843355748802580),(1435,31131979875570177766735876),(1436,9445881522749001416894),(1437,76472970819353782246613160),(1438,4058752127208773836841),(1439,495452590638030889),(1440,140199880671404),(1441,968371786755506323),(1442,14429888659),(1443,490942942623146004),(1444,34088551628819),(1445,4501496501875354673202),(1446,53332421550148),(1447,572010485097603104),(1448,5963285945831363328468749115490310),(1449,140204712845502),(1450,1153061709319692478),(1451,9445881522747390746814),(1452,1153060605445120093),(1453,121502545199136),(1454,1148540514956067020),(1455,9445872510600199241915),(1456,4575080794195117850668),(1457,4575067281746565644332),(1458,140204712845505),(1459,1026918033095172228),(1460,463926291654434857),(1461,14967038156),(1462,247725470047715335),(1463,9408979023552426025150),(1464,121501739794452),(1465,140200686092464),(1466,1139516820879220912),(1467,14314961665113761153068),(1468,175375997321260),(1469,4648867771589467684908),(1470,4648867771589669011500),(1471,9003002018649834405909),(1472,125358017388685),(1473,8412706206641659805877),(1474,549493036112371767),(1475,972895730905170070),(1476,68725651243067),(1477,69827176046639),(1478,69825296998447),(1479,68916962941696832340721764),(1480,17282012703808779903450896921719373830),(1481,235234904626420712562334154756),(1482,2361444477154332344336),(1483,3984965149810598518789),(1484,405368501919383568),(1485,1639378441399271473),(1486,1148557009711120606),(1487,1153061709319749815),(1488,140204712902839),(1489,1148557008100319422),(1490,19042574141505591390339090),(1491,3837386676580274069545),(1492,30239858483222),(1493,247725470584791078),(1494,982961267046021349965711179794),(1495,807173781578177826368549961734),(1496,68725651152941),(1497,68725651284027),(1498,1004420927289540672),(1499,468430992672219143),(1500,468430992873758767),(1501,77380661429843023692267622),(1502,486445941273698340),(1503,11510708177673530382704159784512483238466725920772),(1504,3837386691975785865248),(1505,17282053164630142061751699875391651844),(1506,1153061709319692471),(1507,77379185420048368298098742),(1508,1135029716073300092),(1509,11732696752056584101934),(1510,9445881511203122577584),(1511,184724061036560),(1512,468429892825489444),(1513,140202699604172),(1514,37480722140567033904218156),(1515,69825297104955),(1516,69825297129531),(1517,141295700901952),(1518,3837377684775725842509),(1519,1153061707843354814),(1520,4464575992130507022343),(1521,572024229395554336),(1522,563007134804353069),(1523,572025876515348512),(1524,1004420926618452022),(1525,2535558722513438571090238933188645),(1526,108312969494662),(1527,77380587620352029118341288),(1528,42540427879309351946911205351509229632),(1529,1837528577391312965),(1530,1148555359436914878),(1531,549493036112076819),(1532,1148557009576755388),(1533,1148557007965880501),(1534,1148524020603781296),(1535,7121289985947379646558),(1536,319785261900906500),(1537,572024229395554366),(1538,5223173977608334417053136836360970976406827531616642388033554),(1539,9445881522749001441487),(1540,9445881522748866920621),(1541,1148557008100319413),(1542,113811265822860),(1543,131404458352762),(1544,698235057715145910666859528210),(1545,995412625301930000),(1546,9076653868811560337447),(1547,68725181653069),(1548,1148553159809441980),(1549,4021840617514677665836),(1550,1837529677708247086),(1551,20771662115917615945649282286008549382),(1552,68725584339004),(1553,1819489987478298665),(1554,571992890025566240),(1555,9076843046387410460847),(1556,140204712886453),(1557,140204712566957),(1558,787367948547166693104191651872),(1559,103912372674652),(1560,292764215503298592),(1561,562985691509088288),(1562,9408947493957323702462),(1563,1148557008100057269),(1564,314465183056012789434441646124),(1565,50583642480708),(1566,139103053660364),(1567,16980353230),(1568,9335151509363249086651),(1569,1148553159809441964),(1570,468430992873914404),(1571,117110941868213),(1572,4095636594411230838790),(1573,563017029805285453),(1574,3837314625581896466439),(1575,463926292258414633),(1576,73752887684684622807072900),(1577,1153060608197230779),(1578,572025878461554743),(1579,1108012515215138985),(1580,9445872513896452366510),(1581,633902378211985201893505482950),(1582,9445881518899099721900),(1583,1824027674583752780),(1584,1783495277937418316),(1585,572024777003687974),(1586,70126220825214540153864254),(1587,1004420928631717972),(1588,140202162446514),(1589,1148557009912430780),(1590,563003284902903825),(1591,12953534641),(1592,1130537659036631188),(1593,9076798001593969074199),(1594,609136625549340423124380074134),(1595,9297978721614351212598),(1596,68726725247067),(1597,609136625549358428175966994566),(1598,67103352950434537419497510),(1599,8523395679932774531204),(1600,69827377872990),(1601,140202162446517),(1602,990904630581035153),(1603,1153061709319676109),(1604,114360954527884),(1605,1153061709118619823),(1606,117110136520878),(1607,562985690770808864),(1608,4021863141561068068946),(1609,31435871794158843363450912),(1610,130307430326404),(1611,4021840609817492029444),(1612,269901155104287026273338302525),(1613,4021863141561068118101),(1614,68726255427661),(1615,463906499438460975),(1616,292766964148076561),(1617,1148538315999994054),(1618,563017030878896181),(1619,131407076188294),(1620,1013431426489106636),(1621,123709890928846),(1622,140754200223925),(1623,4021840609816753848364),(1624,9335178535360133865692),(1625,1153060609606852828),(1626,16980123831),(1627,1035923583082487945),(1628,118761685704852),(1629,609136020532996765652872249492),(1630,1044961021390258340),(1631,139104933036248),(1632,9076798002144061571255),(1633,1153060607593250989),(1634,891803995751981191),(1635,118759403692165),(1636,855780146803818641),(1637,80274080735364),(1638,120958896668805),(1639,140204444549336),(1640,609136020532996765652402487430),(1641,9187514495383337353363),(1642,80274080735366),(1643,14496702599),(1644,140754200338648),(1645,131406002446470),(1646,77380440032891391016607912),(1647,136904567333047),(1648,14496727175),(1649,14497276052),(1650,17114341552),(1651,73753035317174659844440212),(1652,3689691126247949647876),(1653,631423777164660390964994629766),(1654,73752887527039391577047172),(1655,936845491127328904),(1656,1013416031178588286),(1657,1148518522441482390),(1658,959370086871089300),(1659,9003056068993060610221),(1660,1153058410180968679),(1661,140754200461543),(1662,9003074085041173471396),(1663,17114800357),(1664,10067517573),(1665,9076770979996407218326),(1666,1121527164602982497),(1667,1153058410180960485),(1668,1148557009912316094),(1669,563000535318634528),(1670,4575224926977527496773),(1671,9224493560170953719986),(1672,463901001544704022),(1673,14496899205),(1674,3763541157889266212870),(1675,66498779337639292866560134),(1676,9187491980684071469264),(1677,1153061707239112879),(1678,9445881505702812704918),(1679,1405087158299679304490704158393970906173194246),(1680,140202833838096),(1681,1031427680908943508),(1682,441397847553171511),(1683,549493036112338997),(1684,9445881514501254799550),(1685,1153061707440578750),(1686,8523368657784919343254),(1687,1153060608667254977),(1688,140754468479145),(1689,140754602696873),(1690,5354754220278617142819318164144132),(1691,140754602811582),(1692,1139548160517644476),(1693,140204713099439),(1694,571992890830938160),(1695,9076770979996205965462),(1696,92918800089233),(1697,92918531563652),(1698,436884902143926289),(1699,1153058410180960472),(1700,8302007727800557535380),(1701,9076798002144061571207),(1702,139104932921559),(1703,1153045214430691533),(1704,17114800359),(1705,4686035998007800373303),(1706,16980304085),(1707,106115489988780),(1708,1130525566757953671),(1709,9933226119),(1710,9445795942808658911401),(1711,118209647952019),(1712,70126183859670450447646854),(1713,9003002018649833898131),(1714,1153045214162190543),(1715,9445804952206936891567),(1716,9003056070092773687460),(1717,118757188100105),(1718,9408852908469007302810),(1719,9445872495206566863053),(1720,571992890495352854),(1721,9076798003793396162695),(1722,9187586568371612352681),(1723,562985691106394148),(1724,112711754195080),(1725,1153060608197492917),(1726,140204712960181),(1727,2597141),(1728,103913848496181),(1729,1117020816129425449),(1730,120959232549018),(1731,563003285440184388),(1732,9076798003793396162710),(1733,11510708204897116981914436247542481110901239128070),(1734,1044961020786090148),(1735,1139536614907412668),(1736,140204712960220),(1737,1040432131183288470),(1738,121510263562405),(1739,136904768659639),(1740,626473226745202394264494555204),(1741,8781713156154913759408),(1742,1031424932129833108),(1743,1035953266741813289),(1744,122106156919098101251711024),(1745,30829748465705265861550086),(1746,1031424932129874068),(1747,140199880695953),(1748,10000416902),(1749,2089249138005804045391750877986820),(1750,127005338443912),(1751,1040435979809603750),(1752,9408911461862038323398),(1753,1837528577726980174),(1754,1148545463832068262),(1755,38386715538020300621275180),(1756,887308094182588581),(1757,1040457421293019305),(1758,139104060408001),(1759,9335151509363248971948),(1760,1842018980395655174),(1761,999917878961578119),(1762,77380587633871626241040558),(1763,2535603286540910613948541442342918),(1764,12752183462),(1765,247617327813488455542446268420),(1766,118757189025927),(1767,563017029805056045),(1768,9150593984538441072788),(1769,28110661563314022130049030),(1770,309521885084379590869811314725),(1771,16617114660564635238629881849370001412),(1772,563000534513369133),(1773,563000534983090213),(1774,1468229559052197894),(1775,14905261978522136944672),(1776,572010484829167638),(1777,549493036448129074),(1778,121504558719036),(1779,58033973932232846176862260),(1780,1108003718115508390),(1781,100617059377302),(1782,572017632124526614),(1783,9445881522748867059900),(1784,140204712976574),(1785,864759302471467060),(1786,1148554810687914216),(1787,1148554810687914153),(1788,9261373532570748764310),(1789,631423777755100336306609701014),(1790,2089311044680134223620899460161575),(1791,572025879535558743),(1792,563003285574426644),(1793,110016861820443817507520556),(1794,1148557008704356545),(1795,127008492945623),(1796,123709488275637),(1797,609136625549358436973200851078),(1798,100616656552071),(1799,563003285440184340),(1800,9150593984538441056279),(1801,1153058410180968631),(1802,140754200363221),(1803,1153045214430691535),(1804,12839492372788973043793),(1805,4685909891720273322016),(1806,1126004373065261239),(1807,114905475432480),(1808,141304223498304),(1809,116561924366501),(1810,9445872504003465158832),(1811,1153061707440644241),(1812,16980222145),(1813,544994935452770340),(1814,463926291520102436),(1815,454893802491289620),(1816,1837521980522930254),(1817,2515266407575862540776915798925332),(1818,126455112474729),(1819,968379483134885942),(1820,4464575992129231691817),(1821,31435871794153345201283110),(1822,31435871794148946349441060),(1824,463926290647785513),(1825,15053092659383337893938),(1826,454892702778163205),(1827,9408979023553500029150),(1828,139104933036201),(1829,16577429685),(1830,1153058410180567209),(1831,33539064520742),(1832,3837386668333064380454),(1833,77078356151936474907336882),(1834,1153060607593193645),(1835,15101280465),(1836,1134976383651856436),(1837,9371702663459204046949),(1838,4649011904371877331020),(1839,168797335985209355352089722343420944883753),(1840,2535548814157015163209898149330948),(1841,47832447107091),(1842,234198726703366148),(1843,10773348927599706152964),(1844,14315123789751604518916),(1845,123709353427077),(1846,58337607564880934265954391),(1847,106115489956009),(1848,106115020169364),(1849,1148557009912447198),(1850,3209981195393813356548),(1851,9408852905719624155286),(1852,140752589668557),(1853,563017029805154349),(1854,69826371084375),(1855,572017629976780822),(1856,1837524728295251974),(1857,38386900045993434027507756),(1858,140204712927415),(1859,1022438075987951764),(1860,53332622811168),(1861,1044935730676441223),(1862,136903760986196),(1863,139104932520105),(1864,30829305680793252013326340),(1865,8486529194685113376822),(1866,191870819483724),(1867,37480131907821365780660300),(1868,74357719601440899416244374),(1869,1071983720276615337),(1870,9335183005420361162902),(1871,1582203753194983695835123941425156),(1872,30224768984008543076139012),(1873,118758598426769),(1874,572017631654699070),(1875,1044931881915957381),(1876,1153045214430683344),(1877,130306893258900),(1878,71939646596761015184359593),(1879,999917878961668231),(1880,118211661512887),(1881,247606143699950350403966746630),(1882,314474552341826793549437788213),(1883,454896551270432813),(1884,8560329705974398263431),(1885,234199826416320516),(1886,1783478785128718412),(1887,1648378493358686257),(1888,77078245480485829779841196),(1889,572025878663061566),(1890,117661570228361),(1891,9076870067985376362662),(1892,609138438938087858917432672390),(1893,463904850171043881),(1894,3837386668332997222408),(1895,222855504085979446974875844612),(1896,3800484172986658979881),(1897,9445881521099197178046),(1898,3763487110841554223108),(1899,4095636594410358423596),(1900,604186074354943536044875022504),(1901,549493036447842323),(1902,14647264289761727758386),(1903,11342626949),(1904,423386199232012307),(1905,122059146903687),(1906,122058542735495),(1907,76774980796219570812993671),(1908,7423673907262282981572768793272361),(1909,572008833883758630),(1910,38387232159450402621153321),(1911,299612623073587295913683378214),(1912,468429893160902701),(1913,14429618312),(1914,1842007985816510510),(1915,139104932921560),(1916,1108020211259728038),(1917,38387232159441056772317225),(1918,37782252628212986168188974),(1919,3173087706696638316548),(1920,15052993576342641090564),(1921,68726725238869),(1922,1004372540053184550),(1923,3136189716049103593478),(1924,126457663250599),(1925,90713736257586),(1926,69827377856572),(1927,454896551270432809),(1928,50583374045252),(1929,14497259670),(1930,98410317652004),(1931,126457663250575),(1932,251452821192849715973377900993368749080881072063971332),(1933,572024229798355023),(1934,9334921795540850835510),(1935,3837377666631099293704),(1936,3837377684775725506565),(1937,4464575992130506661895),(1938,572025879535263803),(1939,143617668984422448746939432964),(1940,68726725271643),(1941,1153061708313116735),(1942,117661570228375),(1943,108307734503444),(1944,1819524072808636460),(1945,69825297096763),(1946,982955826473883111824445194263),(1947,563017029469773901),(1948,1139531664151527478),(1949,139104060448961),(1950,468412297619251205),(1951,9150593984538441326742),(1952,554003234286264358),(1953,463918594066292755),(1954,9150593984538441326615),(1955,240189082819664412155060797484),(1956,14647106637931078631428),(1957,14610114074992051601452),(1959,468430992672546863),(1960,1148555359436857534),(1962,2398355985748178935849),(1963,25994192765705135744663556),(1964,945856537129287827),(1965,105014568083509),(1966,14647097629632178044934),(1967,98531291680769657035685929),(1968,3468402264857574277141),(1970,1159777600484875878942155208648704576020717572),(1971,3837377657284981858309),(1972,252566972055261712116812529670),(1973,140202497974396),(1974,427889798859579414),(1975,9408979023552627589310),(1977,123314123377395616809844740),(1978,141570757892725433503970415326413419757572),(1979,337597330710413528356494141997988486578228),(1980,8117432183074916892736),(1981,441403896880578610),(1983,572025878461669447),(1984,572025877991931983),(1986,98531217857769513719308294),(1987,140204712976567),(1988,14757962765303624187982),(1989,67133437463520789185177407016944410668),(1990,14610258207224705490976),(1991,563017030409134125),(1992,454914145604223053),(1993,2089311044680208033113542966165508),(1994,167847792802907513046433987860251034981789222236491692641378942980),(1996,9334917261701163778102),(1997,76169005032684441536299062),(1998,727940178934492589958258294790),(1999,123709890969806),(2000,15101305038),(2002,76169447934717533352853600),(2003,58337681383412116867039380),(2004,1751952487889862727),(2006,20771215912812273885561248038315737132),(2007,8194816467083355486296141260275716),(2008,626471413061253009550160543838),(2009,9334872255943473397814),(2010,93545605664988381443473181798442994169172045189922821),(2011,117270416639039205540323372),(2012,2535548816574977482903601574953004),(2013,68726724984891),(2014,30831187487404843432730630),(2015,30830486412042050748956678),(2016,15053115172981817532478),(2017,572024230267854903),(2018,1000293637481139055464473378866),(2019,172880724286826282951558387770916390191108),(2020,906210193720700407676339077161),(2022,722988418703555085364703068164),(2023,314474250221092894978391728190),(2024,11732696745459514335290),(2025,3689691126247949672454),(2026,274854124593148583168899940393),(2027,6752310062980900307046),(2028,6641395388264651079732),(2029,4575080794195117875246),(2030,901257829137542566309928443924),(2031,980486899120903332527761449013),(2032,3763586205431351590988),(2033,17531416866987303042596868),(2034,9445881518899099869374),(2035,15053115190025522962517),(2036,9500853508487851755403542096947454462464077398022),(2037,136128899390811753019663568973790565515268),(2038,1026941674273022120),(2039,855784546662269030),(2040,30226281806164425760096260),(2041,1008905830789808182),(2042,21104029984378296954341960026960355332),(2043,243207025671061508),(2044,1026941674272915508),(2045,17114243126),(2046,6612379995671306050116424070217734),(2047,15053110685878018875453),(2048,1153061709319807196),(2050,141570757892725432899507505519098832404484),(2051,413796651754014567392019858821846929621004),(2053,2576009637333004807194080471728132),(2054,3837170491702525632548),(2055,382836208453361669),(2057,1000375239235944641954280972324),(2058,563000536124137532),(2059,2535548814157015163201102056308740),(2060,1783460090947706924),(2061,3615931166055800913958),(2062,4612172457768839995430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaf40c886b71c85 0x119416b47f3857e 0x4942b6829d0fe6 0x1f4c1e686b902b2) (w 0xc0c22784970982 0x1d4c6e087e31cbe 0x1c3a787050f22 0x38cc06087090e5e)) (q (w 0x9dc576900f011a 0xdc2092c42d0862 0x11ac16e82b90372 0xa6c6d583ab0bb6) (w 0x1f04389901302ba 0x13b427484ef1022 0x38cc060870d1b82 0x10c413b8aed201e))) (q (q (w 0xb762328e9e85af 0x1fc445f835517e1 0x3b4a181c0e910e6 0x230c1aa856d8bc2) (w 0x2f6c18188cb1102 0x9dc3e4861d0cee 0xb5c16e846b1dd2 0x13b42778ebd0792)) (q (w 0x37043868811024a 0x23471980bf0182 0x10c413b8aed201e 0x6fc78c4125885a) (w 0x107c101806f200a 0x6fe38287830e4a 0x196c35584db1161 0xb5e34286d70c3e)))) (q (q (q (w 0x58c0c4807b037d 0x5641c787090e5e 0x27d20dfc7050ea6 0x6fa0e1c1630386) (w 0x7e20dfc1c30fb2 0xfc41fe820300de 0x5640e18189037e 0x1c946e08163071e)) (q (w 0x30438287830ea6 0x2f4424b84c0837f 0x70c0df844e8387 0x37043f181630862) (w 0x3af47188f90837f 0x1c3480981bf09da 0xa740608dc10e26 0x2bb40928163126e))) (q (q (w 0x10c42168277201e 0x9ec6744125811a 0x13dc5528580837f 0x25043e287e5031a) (w 0xe520e1c7c70f1a 0x6342c041f98f6a 0x1e041ca87ab0a7a 0x18740e183fb03f2)) (q (w 0x57417b86971fd6 0x12e40df82a1053e 0x114c24e8451097a 0x201470141bf8862) (w 0xa540e1c3950f66 0xb76626815d0c2a 0xc0e1ca87b30f99 0x11ac1fd803f0b02))))) (q (q (q (q (w 0x1a5c7f589db0c3a 0x12e40df82dd053e 0x114c24e8451097a 0x28a47f441bf8862) (w 0x186413c82ff043e 0xa8415181cb039e 0x6fc0008161002e 0x1144229849d097a)) (q (w 0xf4c67441bf8862 0xa5c30a844d0d42 0x30c2188299189a 0x2e4c39542dd8182) (w 0x30c2188c4d0e1a 0xb74227842d8182 0xa660df84310532 0x1a8c16ec3d30b79))) (q (q (w 0x201c17d8dd90983 0x1ae624f861c8bb7 0x196c29f85e11d8d 0x197c1a786d68e5f) (w 0xbdc7ca8ed48f07 0x1c2c80b846b0536 0x176c1ca83b90776 0x30c6e087b51fce)) (q (w 0x113421882990182 0x196c4354791837e 0x21cc1a087830dae 0x1fce2de86a28fe3) (w 0x30c1ca87b3100a 0x313414d815d089a 0x313414d90150862 0x6fc218844d0f22)))) (q (q (q (w 0x11aa3c8c08d024a 0x1d0c514c3f501de 0x10c46e08007077e 0x3ee25c9c0c10186) (w 0x13da5f8c4bd0492 0x1f945f883711e62 0x125c25c87c30f1a 0x55c6164bf1897a)) (q (w 0x1dfc0f5875b0f46 0x16f43e28800985b 0x19f47dd861d1b57 0x160412a8249185a) (w 0x11ac01b803f039a 0x2fc41fa83fb09ea 0x2fc625e84b90862 0x1f9427b86791c05))) (q (q (w 0x12e43e1878d100a 0x1a72701c4bd092e 0x1e0a6d5c61d1b56 0x38ce43388790dda) (w 0x19dc71986eb0fe1 0xcf460847f19b56 0x224c2c087f09c67 0xfec27a846b007e)) (q (w 0x2e4c5f88e0307ea 0x12f4216815d0536 0x1e4422784b9092e 0x23427381bf0532) (w 0x2f0a0dfc431024a 0x14ec715861d0b76 0xef424f846b1daa 0x30c0608b930e16)))))) (q (q (q (q (q (w 0x58c4f58c4d1722 0x4940468431037e 0x11ac0758ce8837f 0xa7c25c84bd1fd6) (w 0x403c2288453093a 0xa66218827715da 0x3dd2216c1910b01 0x375c0c489e30442)) (q (w 0x1c9413b815d00de 0x1a5c14e47258e0a 0x1f2430e867d0e4a 0xfec3988159085a) (w 0x1cac1fa83f107fa 0x1c4c6e084b9097a 0x30438287530e1a 0x10c413b8aed0532))) (q (q (w 0x403c7804725a01e 0x9dc57682991b82 0x40343bf47318862 0x55414d82f70496) (w 0xf4c2958dd90d46 0x9dc1df84f70796 0x5743f947918fde 0x1fc61dc8277053a)) (q (w 0x6244f182210391 0x1fc414d82ff0efe 0x10b43e4861d0cfa 0x1cc43c883f507f6) (w 0x1d4c392844f0bb6 0x1c4c38688071fce 0xa640608dc10e0a 0x2bb48078125011a)))) (q (q (q (w 0xa660df843104ee 0x6244fa822113c5 0xbdc17f87130efe 0x58c49b829d0182) (w 0x9dc8078aed0532 0x4962188125037e 0x3eba0dfc7711f39 0x28bc42942998ece)) (q (w 0x176e45a886710f2 0xdc01f8b171f99 0x1c9600083f508d6 0x1e0a398c00113b6) (w 0x2174424884b0d0a 0x1fc600e89da8f23 0x21823f9c6310ac5 0x22444268a2f92d6))) (q (q (w 0x2e844244b91824a 0x2c644414bc390ba 0x212c372879097e3 0x1adc30e479190ba) (w 0x86465989869c07 0x192c34286ab0d4e 0x261c65988ae930f 0x158a4c3c6850dc2)) (q (w 0x14fc2e08e3f8b42 0x192c4c388bf118a 0x39741fa83fb085a 0x2d260758b48930f) (w 0x73c1278f8b1845 0x203c38b801f002e 0x13d439887c3077e 0x261c1988eed1692))))) (q (q (q (q (w 0x380c5a44e43871a 0x170443d4e0384fe 0x254632589510d4e 0x72c1d582b708d5) (w 0x187438b801f002e 0x13d421887cd1c06 0x7c00b81ca9cbf 0x254274fce630e2e)) (q (w 0x397c33b89519c42 0xefc3dc8e9f0322 0x10c439887c30f1a 0x2134721898709ea) (w 0xf441c684af093a 0x2244218845108a6 0x21743978856930f 0xabc4414e4390aa))) (q (q (w 0x26141c242af8d8a 0x64439788c29d8f 0xec7e64ee9830e 0x11aa78cc18f1e03) (w 0x1c24076818f1e02 0x4944264f018ec2 0x3d4e0c883aa9e9b 0x1eac78c8e9f0f6e)) (q (w 0xeec7b983950ed2 0x1b627b8c01d1ec7 0x15fc2ea86191376 0x33a24ddc191085a) (w 0x3dc423580a101da 0x49404684310776 0x3d4c2354f71803a 0x1ef400280eb1cc6)))) (q (q (q (w 0x13dc3f287e91e02 0x49404684311ee2 0x2846744f53803a 0xee41fa872508d6) (w 0x10c400e8f531ee3 0x2340928b91130e 0x12bc05f89109ea7 0x3d4c4c38431089e)) (q (w 0x3d3404681251722 0xcc45a48fc69223 0x3d4e00e8e751e9b 0x20244eb824f0eed) (w 0x63c0c485dd1cca 0xaf41608e7f04fa 0x55c1b94f7d8662 0x1a040f58b630eb2))) (q (q (w 0xadc40587c50c3a 0x72c124824f04aa 0x39d4009801b13ae 0xcc45a48eed1efa) (w 0x1d664c3843109ea 0x3c043f28f6309ed 0x2444448480b8862 0x2340928b910eb2)) (q (w 0x196c19288568eb3 0x217216bcb3905ae 0xca416b42af855e 0x74273880b1692) (w 0xb5e05f82af0d8a 0x398c0038f631f11 0x7416b8191074e 0x196c2f08e46800f))))))) (q (q (q (q (q (q (w 0x13dc1dd8ce885af 0x2840768f010fca 0x74218800708d6 0x1e00e84311ee2) (w 0x2e521d3c53f1c7d 0x1d8c5d4824b03ee 0x313478c8f5f04fa 0x3c043dc8fbf15da)) (q (w 0xeaa125c01d0862 0x380c3e6880b8f7e 0x10c41258911800a 0x261c003846509ea) (w 0x113c257853896c7 0x10c415780070d0a 0x2e444c380bf0eb2 0x6dc04681250d22))) (q (q (w 0x3ddc6c7888a800f 0x39d419289d7048e 0x111c23580e9109a 0x2fc3ac866708c6) (w 0x12bc0468125130e 0x6dc3488b91089e 0xacc73f42af8862 0x203c33b85dd0c3a)) (q (w 0x1ee43df89510f96 0x275c1d581cb1752 0x14e600080130036 0x1d8c5d481f70ef5) (w 0x313478c8f5f04fa 0x3c0476a87b915da 0x12bc00384f50a72 0xabc2328431089e)))) (q (q (q (w 0x1a445c889870eb2 0x24440db808d024a 0x1a445c8800709ea 0x6dc04682af0862) (w 0x1e0db8125109a 0x2d8c157ce7508d5 0x261c2188007003a 0x1a443ac81251722)) (q (w 0x3992003c1b7011a 0x398c55385399322 0x2344c380070322 0x6dc3488b91024a) (w 0x1d6613e901a800f 0x494488c01d1cc9 0x92c2354951836e 0x494218895101da))) (q (q (w 0x1c27686911722 0x215a125c1b7011a 0x2546425885d1c0a 0x1e9c5b1cbcb0c39) (w 0xeac3dc87c10f96 0x398c5a4846b0312 0x92c00280eb0146 0x13b43488b910862)) (q (w 0x6dc046800709de 0x398c5538e648497 0x2e4400e8191024a 0x92e12581b70d22) (w 0x3de45c78bdb1af5 0x26440624b8f8d22 0x2e3c4a84bcb9cc6 0x1cd45e58b8f8322))))) (q (q (q (q (w 0x113c25784b70f16 0x139c09284310496 0x13bc27686911722 0x6dc046800709d2) (w 0x38c45c78e9e8497 0x114c25784b70e62 0x494218824b08a2 0x13b43488b9109ce)) (q (w 0x23400384e909de 0xdb47af424b836e 0x11ac16083cb0a56 0x2444076818f0e62) (w 0x4942188f010f72 0x13a427686911722 0x1c12581b7011a 0x18725c7c01d089a))) (q (q (w 0xeaa3fac7cb0fea 0x11ac19587f50f72 0x1407580a31692 0x1a445c88431171e) (w 0x1c27484ef09da 0x1fd612581b7011a 0x1a0c1ba82b30c39 0x2f2c5c7cd251846)) (q (w 0x1f0c39e87cd1bbe 0x113c29084b71c62 0x13b409284310fea 0x1c277824b09d2) (w 0x6dc04686911722 0x377c5c78e9e8feb 0x38c43e187310f9a 0x11442298521096e)))) (q (q (q (w 0x2e4409284310fea 0x13a427784ed0d22 0x1c12581b7011a 0x12dc74f83be8497) (w 0x2a9c29c845108a6 0x13a412581911cc6 0x1a445c8800709da 0x6dc092808d0862)) (q (w 0x28c5b18b48800f 0x7474f87170312 0x1f14398824b8f4e 0x13bc27683bf1d7a) (w 0x3a0423547f589d2 0x18445768e750496 0x10c44488f370c2a 0x13bc2768007024a))) (q (q (w 0x1fd400e81b7011a 0x6dc092808d0862 0x2ec40fe8b508feb 0x1e4c3ba830103ca) (w 0x11ac1d587b90f82 0x1d940b647939d76 0x3140fe8b518e72 0x19f43c98005189a)) (q (w 0x1fc41e98f370d46 0x49421887f51722 0x6dc04684e909da 0x5b23c9c01d089a) (w 0xc5c60c47f58402 0x220446188cb0cb6 0x13bc3c98d8710b6 0x23427381250862)))))) (q (q (q (q (q (w 0x18723c9c007036e 0x1eac3d9853d0532 0x3134002801d072a 0xa6424f87f08533) (w 0x49404684310e4a 0x14f430e4299836e 0x39841ca80a30f56 0x23421887f1093e)) (q (w 0xa6400e81b71722 0x14f47fb8f6c8a7b 0x6dc00e808d0532 0xdc7e642998862) (w 0x3d7c29ec46b007e 0x11aa3d9cc4d1cce 0x1ecc7fb8b638756 0x1f943f487610f7a))) (q (q (w 0xeec1e98a1909ee 0x23421882990772 0x11340db8b91024a 0x2e3e3c98299803a) (w 0x1e2c3b283f50a79 0x406287350e72 0xfd468a453d800a 0x34967fb846b1833)) (q (w 0x1dcc3c687151451 0x4c00d8f9d0eda 0x28a629e8d250006 0x349607d866313dd) (w 0xa146f380e1131d 0x12f45144d7b90be 0x2e445c7844f092e 0x6dc04681250862)))) (q (q (q (w 0x1cc47b1846a971f 0x494046843101da 0x16f43504d8f836e 0x200419f81e705a6) (w 0x18743e487c50f4e 0x36da6efce5d093e 0x13cc4d28a19040a 0x398c5a481891bbe)) (q (w 0xfd46c78e650146 0x2342188e7508d6 0x2e3c3c981b7024a 0xc226c7c01d089a) (w 0xd5436c83850bde 0x1f147014ddf8dde 0x1cc41df87c70e2e 0x377c46584f309ea))) (q (q (w 0x216c44088c3116a 0x139c09284311b1e 0x1e4c00381b7011a 0x92a6c7c01d171e) (w 0x1d843e587bd0f66 0x13dc3f287e90fde 0x286444847b3803a 0xee41dd83d30f66)) (q (w 0x49404684311b1e 0x2e3c3c98007036e 0x1cbc45847b3889a 0x8dc1844d8f915e) (w 0x8de3778ec70712 0x230c45a8ddf1195 0x12f442d88811bbf 0x379e24b84e71cba))))) (q (q (q (q (w 0xacc4eb8ebf0d79 0x203c701861d1cca 0x2f2c3e187c5031e 0x19e425e872b0e7a) (w 0x125c09284311fce 0x1e3a159c1b7011a 0x234218844f092e 0x97c6ab4bcb836e)) (q (w 0x4ac014821300f2 0xc5c6c28141054a 0x22045e583c910b6 0x4940468de70566) (w 0x1e4c05f8007036e 0x2e3c3d9844f095e 0x33c46c740298862 0x61c4398e431126))) (q (q (w 0x39d44eb8991048e 0x11ac27a8793024a 0x6dc046802907ea 0x2e12014c431171e) (w 0x1bb418342138cfa 0x21ea12fc84b10ba 0x1d9473347939af6 0x399439c8c4d0326)) (q (w 0x6dc0928431018a 0x56c12381c88327 0x3e9a3b2c2a50702 0x1d944388187050a) (w 0x1d963c983411462 0x6dc3b2825f1091 0x1a8c17881931e86 0x361c00e87f107a6)))) (q (q (q (w 0x139c09284310972 0x13bc2768029017e 0x97e0db808d09d2 0x216c4408a311195) (w 0x49404684ef04be 0x217a12fc007036e 0x3fdc235476597e2 0x1c961dc83f50e4a)) (q (w 0x25821c1c38310cd 0x2e1643887b3862e 0x1b623d9c7b310cd 0x1ecc3778985046e) (w 0x1cb43c9864f170a 0xe2431a8ac0846f 0x1bbc32f834f0f06 0x214c424884b10ba))) (q (q (w 0xc5c55b472d846e 0x193c3d987938e02 0x213443987b39fda 0x3cdc3f8844f095e) (w 0x1cb427984f50cf2 0x23427381250862 0xa42b780bf036e 0x49429c425f84be)) (q (w 0x6447318aa7036e 0x1c448825f0052 0x1eec0c88e5e8053 0x3fcc429425f9d3e) (w 0x214c1c188b68a73 0x6dc04684e7024a 0xe0e0148e0110e6 0x217211bc0d7046d)))))))) (q (q (q (q (q (q (q (w 0xe0c11b8849159e 0x6dc04684e7024a 0x8de0148e0110e6 0xd540e782470701) (w 0x3fc4449801f062e 0x35c229811900ae 0xfd423580e901d6 0x114c09287311cba)) (q (w 0x380425e808d093a 0x21cc0db843108a2 0x4944268029046e 0x2f6c1c24237836e) (w 0x216c4658355062e 0x1c0db8125046e 0x35c3d9423790e6 0x33321c1c1b7095e))) (q (q (w 0x7cc0078381041a 0x4ac094804b0616 0xb1c0a681510476 0xe0c42480fb069a) (w 0x1cc412f4383895e 0x10c47f3872b0f86 0x23427a84f3024a 0x97e25e8679036e)) (q (w 0x10c447884530706 0x21cc01484e7024a 0x6dc046823709de 0xe0c4c38b908707) (w 0x234014823709de 0x3d7a014c1b7024a 0x1ddc3db8237831a 0x174235871d0e36)))) (q (q (q (w 0x31340e481cf1fee 0x11ac11b81cc8707 0x31400280a100ba 0x1edc38887210e76) (w 0xe0c0b6875f0ece 0x1a8c0a982fd06de 0x1fc41e583d30a56 0x23427484ed024a)) (q (w 0xa40db84b91766 0x8de2188d87003a 0x24421c1cf430325 0x1c865a482c1031e) (w 0x1a8a396c4e91b95 0xf2c1e9852b06d6 0x8dc73a87210e5a 0x10c425c8d87003a))) (q (q (w 0xa40db8125011a 0x5b40c681c8846f 0x308c35182fd0eee 0x1f943f583d30ec2) (w 0x23414c84f71cba 0x745d98237024a 0x10c40db8029089e 0x31345a880c48e43)) (q (w 0x9240e4472d800a 0x15dc3b487810fea 0x39ec235861d1ee6 0x127c79480a10146) (w 0xa6439081930776 0x2ecc11b8125011a 0x6dc014844f003a 0x113c00e87250862))))) (q (q (q (q (w 0x6dc092808d0862 0x11ac1fa8e5c8533 0x4942188ebb0e43 0x6dc0468497046e) (w 0x1fdc39f4725897a 0xfd4235876181de 0x275c124824f1f5a 0x12f429e87250006)) (q (w 0x2342188299092e 0x8dc01481b7024a 0x1f1435c84f68533 0x6240f5877b0fd2) (w 0x1cb473280a31cc6 0x7ae73a846b07ea 0x308435183d31cb9 0x2ecc11b81eb05fa))) (q (q (w 0x39d423583f50706 0xa64092844f003a 0x6dc04684310052 0x10c473a872083d7) (w 0x125c14c8237024a 0x7ac25e81b7011a 0x1a5c76e877a8707 0x1d6c61146b985ea)) (q (w 0x36ac1b9867d02ae 0x1ae615b82b90d72 0x6447d683f508d6 0x2644124824f04aa) (w 0x7ac25e838313ae 0xa40db808d0862 0x7220f5c299046e 0x3cc412a82fd1baa)))) (q (q (q (w 0x2c4c02e8333065a 0x18742bb85751f9a 0x64c75d80a308d6 0x28a427a87c30a7a) (w 0x49427986791e6e 0x3f9c39187690862 0x6dc014808d03d6 0x9241278fac8327)) (q (w 0x1fc4227819313ae 0x13d427982370862 0x7ac33c8f37011a 0x113a0c9c1b70052) (w 0x64c7a98eed0566 0x23421881eb09ea 0x64e01481b7024a 0x7ae34b83030c39))) (q (q (w 0x16040c6878103f1 0x11ac38580a903d6 0x1cc472e83f507f6 0x30b20f5c2fd05ea) (w 0x5b20fcc24904aa 0x368a11bc1c9162e 0x7e41b88237044a 0xdda11bcdab0cfa)) (q (w 0x18440e1429982ae 0xe520e1c2370af6 0xd0c11bc79f0f5a 0x79c0f2824f06e2) (w 0x11ac38580a90386 0x1cc472e83f507f6 0x1274229812503d6 0x114425e8e01011a)))))) (q (q (q (q (q (w 0x6dc01484310326 0x92412787608387 0x5c7da81cf08d6 0x1cc47008003003e) (w 0x127422884bd08a6 0x23409280290326 0x276a0f5c431036e 0x114c0f581c309ea)) (q (w 0x114425e808d093a 0x70e0db84310326 0x3fc20f5c32f0efd 0x11ac07581250e62) (w 0x114c12f8e5d07ea 0x114425e8e01093a 0x10c40db808d0326 0x95435c42b38386))) (q (q (w 0x73c0e58249049e 0x10b4159801f002e 0x39741fa83fb08d6 0x380424e845304be) (w 0x70c2188451097a 0x6dc04681930052 0x11443f8844e8053 0xa400388908327)) (q (w 0x73401b846a800f 0x70e77883008053 0x97e6fe8e3d1281 0x70c35185530b76) (w 0x345429d861d0cfa 0x1405080a308d6 0xefc39b879b018a 0x361c1c8838f1d7a)))) (q (q (q (w 0x49421884ed09d2 0xace00381b7011a 0x3452181cdfd1c79 0x3aec23583f504be) (w 0x19f42a985bb189a 0x234610869f0d46 0xe444f581b7024a 0x97e0038431089e)) (q (w 0x39921a1c67d0385 0x1524626861d0146 0xe0e24f8f290aa6 0x154c3cc83430d35) (w 0x314626873b0a9a 0xfd423580a11fee 0x49412f83831cba 0x27ac15981b7011a))) (q (q (w 0x1c218844f0722 0x314051861c8567 0x3f9c50c873d0a92 0x113c1c882b30cf2) (w 0x6dc092808d0862 0xace2188451000e 0xd0e4298fed10f1 0x2bea216c4971cb9)) (q (w 0x1e24037815903d2 0x152c39487870eae 0x73439a87390e6e 0xfc01b80c5189a) (w 0xff423580a11fee 0x16ec21683f507e2 0x1ddc3d08e328a7b 0x3e743b6876f0e96))))) (q (q (q (q (w 0x264430c853b043e 0x4c00d8f671e42 0x16ec29e80030002 0x125c2188a4d0d26) (w 0x1c25c84bd011a 0xacc22681b7024a 0x1ae605087208a7b 0x12f404684970862)) (q (w 0x1c8e0db82b30972 0x401c01f80370399 0xc040ac846b03d2 0xfd41f883fd00de) (w 0x1ca43c387990eae 0x1ce439d87370f16 0x1c8c0628e650e6a 0x1a645cb855d02be))) (q (q (w 0x23424b84310a7a 0x49400384b9097a 0x14f6159844d036e 0x1c8e11482251625) (w 0x1c9633c8b8b0392 0x11ac30e853b1a29 0x19e400280a10146 0x3c8429d8f9c8e53)) (q (w 0x31400080130036 0x1dd439e87290e5b 0x10c429e84f51fce 0x1c25e808d092e) (w 0x14f615981b7024a 0x187414083030efd 0x14ec2ab86930b76 0x1ca63498b4a8607)))) (q (q (q (w 0xe12398c71116ed 0x1d943808341062e 0x12bc25c8343109a 0x6dc09285430566) (w 0x154c1814739800e 0x2a40e1846b0d3a 0x1d8629d861d0502 0x2f9475f8f250efd)) (q (w 0x1534392819b0392 0x2a4394861d0d3a 0x143b08d1508d6 0x1d863e1880f0cf2) (w 0x187434e82d50505 0x1c5c626854d0aa6 0x3f9c3ba879b0ec2 0xe4439c84f50cf2))) (q (q (w 0x125c25e853d08a6 0x49404684310566 0x172141c007036e 0x2bdc0e6822d1a8a) (w 0x3d943c08005031a 0x1cdc61182fd018a 0x2ecc1c8825f0e3e 0x380475e83bf0f86)) (q (w 0x13b427484b91b0e 0x27ac092808d0862 0xa2159c1b7000e 0x1c4461183f50316) (w 0x399439a873b0f16 0x2d2c50c4029818a 0xa405186b90cf2 0x97c1c882fd0706))))))) (q (q (q (q (q (q (w 0x10c4478844f1766 0x1c4f58125011a 0x2cb20c5c2b3036e 0xbc40db884d01ae) (w 0x150c2ab86110d3a 0x2174375830684bf 0xdc419488611fde 0x187433e869703f2)) (q (w 0x23f412f815f0a9a 0x14e407480a90e52 0x10b41fa83fb08d6 0x23427381250862) (w 0x12bc15981b713d6 0x97e00382830316 0x1dea0fccfbb03f1 0x7e417a8697175a))) (q (q (w 0x7342a685530492 0xfc01b8c4d1e3e 0x39741fa846b0e16 0x494218839104be) (w 0x125c159800713d6 0x6dc04682830316 0xc0c2a5855483f3 0x125c35c425f8a76)) (q (w 0x1cdc3b7872c85ab 0x4c0df8742860f 0x6fe6268e6501de 0x152c0ab8ba506e5) (w 0xbd40e68a4d04aa 0xa401f803703d2 0x6fc00d815f1cca 0xfd41fd846b11fa)))) (q (q (q (w 0xb5418387570e56 0x49421881f908a6 0x125c159800713d6 0x6dc04682830316) (w 0x1f0c1818d14837f 0x3bf434e41f9800a 0x7e423580a90e52 0x3da20fcc6790e4a)) (q (w 0x1af414080a9154a 0x57c2a68f310c3a 0x1f0c33c843103f2 0x125c00389eb09ea) (w 0x7e600281b7011a 0x28c235825f1a29 0x140fc84530142 0x27ac27a87c30862))) (q (q (w 0x6fc0c58497000e 0x7e60db8283011a 0x187434e82f50ef1 0x1c34626854d0aa6) (w 0x7e418384530722 0x6fc27a86790f8e 0x234218818b092e 0xa0c00389eb024a)) (q (w 0xb4c35041bf836e 0x1e9c125833f0a92 0x3454740849f09e6 0x398c5a481890322) (w 0x113c22889eb000a 0xfd42188007037e 0x7320fcc1b7011a 0x9f4160815f2032))))) (q (q (q (q (w 0x2bb40c78c4d0076 0x7e40628e650e6e 0x113c1c88e7508d6 0x6dc092843108a2) (w 0x39720fcc007037e 0x64460c424b9b6e 0x140758e6308d6 0x1c0df89eb0862)) (q (w 0x97e0db808d092e 0x1ca410987970569 0xa0638685490b76 0x80c180806f0455) (w 0x1e543c287270d3a 0xa042ab86110e1a 0xff41fd846b02b2 0x1d5c39583f507e2))) (q (q (w 0x2342188c4d0e1a 0x49425c81bf13d6 0xe440fc825f036e 0x185434e4203800e) (w 0x5647ba82210576 0x70c1f883fd0312 0x1e54395877b00de 0x23438687270eae)) (q (w 0x6dc09284b913d6 0x57c1c881f904be 0x80c2a682130aa6 0x1be21881bf000e) (w 0x11ac16083f50495 0x57c03780ed031e 0x6fc4f584310406 0x7e424b84b9000e)))) (q (q (q (w 0x3012037c1b7011a 0x6dc04684310496 0x70e00381bf13d6 0x1d6c101c159011d) (w 0x95a115c77f172a 0x1d243c387530406 0x8ac16f80a70e9e 0xfc41fe846b0572)) (q (w 0x26440c481c307ea 0x399400980191ece 0x16ec34c86190a76 0x15742ac8c4d0d26) (w 0x23424b84b9024a 0x114c0fc825f036e 0x1c0df843100de 0x11ac7d487348033))) (q (q (w 0x6400d8e75018a 0x125c12f806f08a6 0x494046843103f2 0x1c0df89eb036e) (w 0x1be3cb8a768033 0x1c342a485bb0426 0x1be386806e814f 0x29a0c5c18b0031)) (q (w 0x1ba053c553189a 0x184434e82f505fa 0x8ba037cc4d0aae 0xff41fd8189065e) (w 0x1c4c395877b1846 0x3d3439041f98e1a 0x153410981f901da 0xe44053806f02be)))))) (q (q (q (q (q (w 0x1c0df89eb0862 0x23424b84b90032 0x1be0c5825f036e 0x1d543a58c110eed) (w 0x11ac15c837302ae 0x92412a81c307ea 0x14ec7328f671322 0x4942ac8c4d0c32)) (q (w 0x23424b84b90032 0x1bc229825f036e 0x16ec34981bf0862 0x29e0c58699000e) (w 0x6c2a5827d0051 0x27ac09285bb014e 0x6dc04684970032 0x1bc229818b04be))) (q (q (w 0x29e00381bf0862 0x2e5c17a82fd0051 0x1bc22980a7149a 0x10c40c5849704be) (w 0x27ac0db8125011a 0x2fba00cc019000e 0x2dbc3c883250dca 0x24c6f983411cb2)) (q (w 0xa66f984e709de 0x37cc3d88f1d0f21 0x107c69a81ce80df 0x57c7158a2d040e) (w 0x2bdc0c68dfd00f6 0x56430e86b50d02 0x1ccc3ae87cf0a76 0xefc3c58d150e3e)))) (q (q (q (w 0xa403784f30f8e 0x28c050846b07ea 0x10c40028451017e 0x6dc04684e7024a) (w 0xe3c1c880190a86 0xc641524029800e 0x1e44626876502b6 0x13bc75e8e590e1a)) (q (w 0x3c747cc406f89ce 0x1ee0378e591fb2 0x3c7443780fb1f35 0x192c6924093909a) (w 0x212c440885f10fa 0x1f1c3868f230126 0x1bc03d84f309ea 0x2341c8838f0052))) (q (q (w 0x6400381b7024a 0x113c2188451017e 0x3e4c5b140298862 0x1dfa037c00501d6) (w 0xb040af8f5f0442 0x3134791846b04fa 0x1c340768aed031e 0x3af43e187bb00de)) (q (w 0x3e92037c4ed09d2 0x1ee18b83850d8a 0x1ec049c95110b5 0xfd468a84f310e6) (w 0x2d2423581910652 0x10c400280eb1cc6 0x3f44777407b89ce 0x14ec59f81910eb2))))) (q (q (q (q (w 0x377c3628b2a814f 0x10c405388730126 0x62e2a184e7036e 0x1e7c0c5418d8f42) (w 0xfd47af82210eee 0x11ac13e82c102be 0x2bb40c78c4d1e46 0x6343dd870d01da)) (q (w 0xe3c1c8806f00f6 0xa40038431089e 0x6dc04681250032 0x57c19b8e828317) (w 0x63c626827d0582 0x1f1c38680ed15da 0x1ec0c584f309ea 0x113c1c8838f00de))) (q (q (w 0x49404684310052 0xa600c8007036e 0x13bc72c83050f21 0x22d203dc4af09ce) (w 0xb45b3418b8642 0x2cec43385db16ea 0x21cc426818b1e3a 0x234092807b0a86)) (q (w 0x640038543036e 0x3de2016c029095e 0x1e9c05380931fda 0x10c427684ef1c62) (w 0x642a184e7024a 0x6dc0468029095e 0x3e4a016c007005a 0x313c7918bdd1e42)))) (q (q (q (w 0x1ee00384310a76 0x12bc00c85430315 0x6dc01680070052 0x150c09283428127) (w 0xb40038029095e 0x150c0498b3b036e 0x6dc01484af000e 0x21cc0db8125109a)) (q (w 0x14ec6d0861c8053 0x11ac0518d8b1a2a 0xb63e18ff71222 0x1cdc01680050189) (w 0x113c1c8838f1d7a 0x1c092843108a2 0x13a427784ed0032 0xb601481b7011a))) (q (q (w 0xb42578f391785 0x6427381251cb2 0xb60db808d09de 0x113c1c8838f00dd) (w 0x6dc003808d0862 0xe440374093805a 0x1c0db808d0862 0x29e04984b7005a)) (q (w 0x1bc7b38b9b172d 0x1f0c40280a708a6 0x13a40168093096e 0x1c046843109da) (w 0x2242016c1b70032 0x4944268019145e 0x64448406f836e 0x1b846158b1a8127))))))))) (q (q (q (q (q (q (q (q (w 0x139c03d88b1014f 0x214c049806f011a 0xb445b81b7024a 0x3c8c7318e648317) (w 0x17b45ce418d8322 0x634458865b037f 0x214c61484e3078e 0x49445b818b092a)) (q (w 0x1bc016808d09ce 0x113c1c884510126 0x62e0038431036e 0x6442ea8f2b1ddd) (w 0x22320c6c4e7167e 0x139c371818d05ae 0x24c037808d1126 0x62e0db818b000e))) (q (q (w 0x22c445b84e7014d 0xd8c4e940a790a6 0x243c29985f50db2 0x1a1432586e30d4e) (w 0x49401680a71126 0x62c257849700f6 0x234273806f0126 0xb5c42b418d836e)) (q (w 0x1ec053818d10ba 0x494049818b092e 0xb40db808d09ce 0x3b3c7a6407b80de) (w 0x13cc0038391071e 0xcc45a4808d09ea 0x1bc0db802900f6 0x39d400d8bd08127)))) (q (q (q (w 0x113c2298f7d0f1e 0xcc47768b490126 0x1bc03d84f309ea 0x2342188029005a) (w 0x6400381b7024a 0x661b08dae800f 0x2bb2014c6ed11f5 0x139c014402d84ee)) (q (w 0xb46e0402990e6 0x9bc54c8b0480df 0xa4449407b8e02 0x16bc3278ce68053) (w 0x9941a4408d82ea 0x3632049c3850716 0x2032053c5af02e2 0x193c1528ae905e2))) (q (q (w 0xd844fb412582ea 0x1b5a0c6c0fb0317 0x3ec1b0891b0c6a 0x19c0f141c38cbe) (w 0x33ac0a841f9873e 0x3ec1b0891b1a82 0x13da101c65f1c1a 0xe02103c3b90776)) (q (w 0x962109c34704b2 0x1b944a98093061a 0x8ae00388388127 0xe2c1c2834504b1) (w 0x92e6458b1e845f 0x274c12bc3631a35 0x92c31782a904b3 0x97e32586851856))))) (q (q (q (q (w 0x18bc0b78d3b163d 0xa0632582a9054a 0x1ab430f85f51c8d 0xa0e29986850d56) (w 0x2ea2037c43100dd 0x2d241ba870d01da 0x342c3bf42b3865e 0x3c2c2b342b59766)) (q (w 0xb5634f85b70c2a 0x224216bc2b30569 0x7443082b3056a 0x148c75e87c31632) (w 0x23c427484ed0796 0x331a16fc431089e 0x3cc07c800f0926 0x1a8a181c8211ba2))) (q (q (w 0x187434183058b76 0x6642bb877f0fe2 0x398c197832b06d6 0x314002827f1692) (w 0x3af43e187370ede 0xc1e00e84e909da 0xca190c38f1115 0xc1c7fd434380e2)) (q (w 0x3744074846b0642 0x14ac0a98303011a 0x118c223829305be 0x113c1c680bf000e) (w 0x147433388f10862 0x154c0b542df8052 0xa746ec87630607 0x1a7c1e986151d7a)))) (q (q (q (w 0x211441982fb0d46 0xddc1108372868b 0x212443782fb056a 0xacc15a885a8693) (w 0x113c00e834900de 0x1f0c10188f10862 0xf2c2918ebd077e 0x2fc27484ed09ce)) (q (w 0x113c478801d068a 0x48a159c0070862 0x111c41180690926 0xc1c23542b5817e) (w 0xad403783079cea 0x14743338463077e 0x113c00e84e909da 0x1a8a15ac1530862))) (q (q (w 0x2124437834985f6 0x1a8c1b588e68707 0x216c73a842d9e6e 0x10c422783d3003a) (w 0x12541a48890892b 0xd1415a83d30706 0x80c218844f003a 0xb7c1a282b30a56)) (q (w 0x7405f84e7000e 0xa44788431089e 0xad618382d68567 0xb7e437812510d1) (w 0x10c422783d30859 0xd1630a829c860f 0x3efc197832b1a3d 0x10c42358461057e)))))) (q (q (q (q (q (w 0xad2216c2770182 0x13a42768ebd0f86 0x49445f42b5803a 0x2fc14982b5071e) (w 0x211c218844f071a 0x2fcc1a441259196 0x21c4092885d00de 0x23c400382b31196)) (q (w 0x13b42748431089e 0x3ec6e841258052 0x199c23184470567 0x23c415ac0bf0a3a) (w 0xfd41574125824a 0x10c4227801d0526 0xcbc16042af91e2 0x399439a80430e22))) (q (q (w 0x1e043e44495818a 0x187419785490aee 0x12540518b491cc6 0x3ca473d8e7508d6) (w 0x21841578e5d093e 0xa4c09280291766 0x23c4218844f003a 0x1fac16b42af9122)) (q (w 0x39d427b83070fce 0x113c1dd83b9003a 0xb7c44882d78862 0xe3c1c680bf0526) (w 0x20d216fc431089e 0xa4c16f884505ae 0x4940148007055e 0x16946b442af91e2)))) (q (q (q (w 0x15ec2d2886a85bf 0x21a41fa83fb0ace 0xa740ad85531cba 0x1a7c61086150c22) (w 0x21241c182fb0b6e 0xe340928007106a 0x10c401482af089e 0xa742a98eb2860f)) (q (w 0x9dc1a482fb1bb2 0x113c22880c1005a 0xc1c42684958862 0xc1e01482af000e) (w 0xf4c1c1834905ad 0x113c2288125060e 0x4962188029055e 0xa7475981f706e1))) (q (q (w 0xb5e2bb8198855f 0x119415e82bf065e 0xbcc17c877e860f 0x49609288908707) (w 0x148e0928b191125 0x154c29cc3450d3d 0x21341a482fb0a7b 0x139c101885c8a97)) (q (w 0x8ac47880bf0a46 0x2c5c0b54125824a 0x1a7c30a8dd9053a 0x4941a482fb07a6) (w 0x113c00e85230a96 0xa4003843111e2 0x17042b341259122 0xcac7e245238b5e))))) (q (q (q (q (w 0x28c5a4846b060e 0xc1e0628e75000a 0x2fc12fc6e104bd 0x114409284e71126) (w 0xd8c68e454b8862 0x196c1b186ca8ab3 0x176e03b800e8af7 0x4f4095812903e6)) (q (w 0x6fc1e345f58282 0x27942fa84e3099e 0x2f84435865b0af6 0x139c1c78b93006a) (w 0x6fe2748685017e 0x29c2b1862b0495 0x191c37085c10b5e 0x20d442481bf10d2))) (q (q (w 0xe3422884e7000e 0x6fe3428431089e 0x1cdc3b7806f060d 0x10c475e87c3077e) (w 0x1c19084e909da 0x1144227801d0d22 0x4942a581bf0862 0x3a4216424b8052)) (q (w 0x111c4198dd1005a 0x2fc333843108c6 0xc4c0f943218a3a 0x1b8456e80a70ab2) (w 0xb421680e90d0a 0x139c0038321109a 0x10c4228844f071a 0x4942a581bf09da)))) (q (q (q (w 0x662014c24b0052 0x1d641fa83fb11fa 0x127c3418e5d03d2 0xa0a0dfc7730c3a) (w 0xbc4370888904a2 0x1c0df854d053a 0x81c092869109ce 0xb4389806f0fde)) (q (w 0x1144060844f003a 0xa443082770862 0x1ed43f78207072a 0x113c00e884d00de) (w 0xa4218854b08a2 0x1ab2014c89310c2 0x27942e48967187a 0xd7c370896f0bce))) (q (q (w 0x4945d08028837f 0x147415941e989ce 0x92e094800e840f 0x3ec08c821700ce) (w 0x22dc26d82b39c1a 0x211c22880bf040e 0x111c092802903d2 0x1c333843108c6)) (q (w 0xc1c440402989ce 0x3c00888d1062e 0x21bc6e880f301f2 0x2fc3338463108a) (w 0x10c422380bf04be 0x12e428e84e7000e 0x1dd425b84970f86 0x13b40148e310e7a))))))) (q (q (q (q (q (q (w 0x8d40458020824b 0x1c41b18a35029e 0x23440198a4f026e 0x3e4007806702e6) (w 0x211406b8dd101e6 0x1b8412c8bfa8043 0x114c1c680210067 0x10c42318447024a)) (q (w 0x12bc27380070cce 0x8601484b90a3a 0x84158896b1cb1 0x3daa010c0290972) (w 0x125c2578e5d097a 0xf1a010c0210052 0x85c09686eb1cf2 0x3a41f684af09ce))) (q (q (w 0x35c6e883f514de 0x3a43338463088e 0xa401083f514de 0x193c0ba82de8043) (w 0x7a63778d32824b 0x252010c0211099 0x5040a189e504b6 0x2520a1c0710276)) (q (w 0x279414142078102 0x3fc4ab42358dc6 0x97413381f284b3 0xb7e25c88888507) (w 0xa2183c2591361 0x49c05542df85be 0x114c00f870d1692 0xb413b806f0542)))) (q (q (q (w 0x16fa055c7510862 0x49e45a84e70dc2 0x2f843708ae710d5 0xc8643786850376) (w 0xc821afc2031089 0x1f1c0558dc1056a 0x125c2768e31096e 0xa4257802105be)) (q (w 0xbcc5df42b589ce 0x21ac14f853b085b 0x1b843868ae704f6 0x1a1422981bb0722) (w 0x10b414f41bb90de 0xe4429d870d04f6 0x4ac0f9442d88a6 0x27940a0813d00e6))) (q (q (w 0x139c21881ba893f 0x24c42f82b5095e 0xb7c4378007106a 0x38c425b87c70156) (w 0x84014849709da 0xb7c25784e70642 0x38c425b87c70156 0xa424b802109da)) (q (w 0x9641468da88377 0x3ec1b0891b06be 0x6ec5d082b5908a 0x6ee00384e705be) (w 0x114a093c2df024e 0x13dc1e887ef1b82 0x1f72190c4971cba 0xc843e987e30156))))) (q (q (q (q (w 0x2ae218802d092e 0xa416f81bb024e 0x1d7c0b541278042 0x20d40f4885e8377) (w 0xc86567883685bf 0xc841b083070405 0x49c00384e705be 0x139c05f8202860f)) (q (w 0xa7c13a891a8407 0x11ac07488390406 0x1c2188e5d07ea 0x2184093851d092e) (w 0x8417d8029097a 0x3a1415a4203860e 0x139c00388610406 0x24c4374203824e))) (q (q (w 0x7a443942b590be 0xc1e115812703d3 0x3acc0ff81f70121 0x1c6c02f8d2117d6) (w 0x374c07580c30e0a 0xbec2358999053a 0xc1c1fa83f107fa 0x12bc00384bd1cba)) (q (w 0x49c28e8029092e 0x80c13b8431005a 0xb5c30e43078042 0xa418380aa85af) (w 0x8410181270a3a 0xd741ab81f28043 0x8601088928053 0x2ae2188f6108a1)))) (q (q (q (w 0x23c4093c0bf1ba1 0x199c101c463088e 0xc1e46a80e90a3a 0xd5e37085c906fd) (w 0x1c5c2a68fff0c39 0x114c00f8ff106bf 0x22421bfc9371332 0x8ac18384b90126)) (q (w 0x14445e940938042 0xa0c2f4860a860f 0x1aa41ee831113a6 0x192c34285c70d4e) (w 0x24e049887287fb 0xd7a1bfc27706fd 0x114c150829f1c8a 0xfbc3ec842086bf))) (q (q (w 0x2ac0a98dc10796 0x149c4788525089e 0x235421884670082 0x118c79f885a89ef) (w 0x30a4426454b81d2 0x12e4333851d0a96 0x8446a84f7095e 0x1aba2a5c4470126)) (q (w 0xc1c01945bf9d56 0xff637083fd0beb 0x24c27b84b91121 0xa2c60a46838042) (w 0x17a442081f315ee 0x25bc5468df10baa 0x1b848008357107e 0x235407488350cbe)))))) (q (q (q (q (q (w 0xd5e00384f7095e 0xd5c075812706fd 0x14743338463088e 0x235402084b901d2) (w 0x13dc2a5843108ce 0xd5e34180210126 0x119c349c0411e0d 0x3452350c4310d33)) (q (w 0x14a47c683ef085a 0x4004412888b02a6 0x1a842498ea30dc2 0x14743338463088e) (w 0x10c4233804101d2 0x2094034811a885b 0x1c347c681530926 0x3ac1bf80bf0186))) (q (q (w 0x199c2318447085a 0x12c425780e90a3a 0x235402084b70972 0x13dc2a5843108ce) (w 0xd5c34180210126 0x85e09482168127 0x199c23184471e7d 0x3c285821686af)) (q (w 0x3a408c806300ce 0xd5c11580d7095e 0x213405588d501d2 0x12bc1fe40ab8042) (w 0xdfe4d88dd086af 0x12d430e854d1fd5 0x114c233801f0d2e 0xff649b829f08a2)))) (q (q (q (w 0x7c34e85531fe1 0xa8c229861504f6 0xa62216c431053e 0x17c0ff81f70122) (w 0x2fac1f783f91d66 0x125414e8dd30e56 0x1c743aa8f0704ee 0x28406187090e1a)) (q (w 0x1c21882fb085a 0x24c44441ff8082 0xfe617c8eb68533 0x10b675982f30efd) (w 0x8d626d85590469 0x7cc1068f9f0281 0xc2c095812d070e 0x15640a686d9082a))) (q (q (w 0x1bbc285835512b6 0x235407481e9106e 0xa6405f8021000e 0xb7c0f48320841b) (w 0xd3c132838883d3 0x1c0f442658dde 0x9dc1fe41e98532 0x24c010843103d2)) (q (w 0x21120f4c20d0156 0xb7e41b883506a6 0x3a40c5826510e5 0x1c16f82b511aa) (w 0x7f41af8ea08317 0xa7c2288453003e 0xb446a80eb126e 0x8340f4818b04ee))))) (q (q (q (q (w 0x2ac01080070862 0x2440ab418b8532 0x1b8c285823482af 0x1784133860683d3) (w 0x7a4448420d8b52 0x10c423380e903fe 0x840c588d50532 0x207a010c0930156)) (q (w 0x24e6c986390b52 0x2ae1178aff1611 0x364a010c0211125 0x2b640f9418b850a) (w 0x8940cc41e993ca 0x8be7318b4903ff 0x2752109c12b0425 0x263c163423585e2))) (q (q (w 0x25844e9819d06ba 0xb5a132c64b1646 0xaf415f86b7066e 0x18742ba87cc8533) (w 0x3ccc7dd82d90e52 0x374215ac6790d76 0xa940b9807b11ee 0xc5c3338463088e)) (q (w 0x356a03dc22b01ae 0x3cc10b42d780c6 0x1ee03d8872842f 0x4640ce81a503a1) (w 0xd3407d8dc90702 0x1ee03d884c83a3 0x215447c85af0c0d 0x6643ba8c1c85b3)))) (q (q (q (w 0x15e4114804305bf 0x10c42358e7f0582 0x1c010833109ea 0x15e411482de8643) (w 0xcc43618eeb07ee 0x10c42338041000e 0x1df216fc02111aa 0x28642a4861d0146)) (q (w 0x7422689db1766 0x2b4a1a9c7c30cf2 0xdda1afc3250dee 0x4ac49443fd83ee) (w 0x2bf4527813d054a 0x13de2ec8fac892b 0x19e479b843106a5 0x140518bae86a7))) (q (q (w 0x6c62283aa8147 0x222c05180c50002 0x62a051c8611b4a 0x28c235418b81f6) (w 0x13d43c687b90cf2 0x406240a389e6 0xd4c05180a101de 0x13d4279822b0862)) (q (w 0x1d1c39e86791e6e 0x28e010807b1fce 0x22321a9c0fb0929 0xd4c430418b8316) (w 0x18c10b800e86a7 0x23c42578352892b 0x28e11584e70146 0x6741a9c0291b91)))))))) (q (q (q (q (w 0x224413288608a97 0x35c11580a304cb 0x12bc24a81188147 0x44218801d089e) (w 0x3a24ac0e91cea 0x222c2c8854d85ae 0xefc38b80110722 0x1254478845307a2)) (q (w 0x2d2411584e70862 0x1ec19080ed0662 0x8427984f50146 0x1cac60f40a381ae) (w 0x234c07783330e82 0x119c0208bd90cf2 0xc8601088d50862 0xc8224ac22d0bb9))) (q (q (w 0xd7c0c58891074a 0x1c2c00e8dd110c2 0x3a43338463088e 0x28421884670082) (w 0x3694430418b91aa 0x62c11543219116 0x3fd20c5c07b0146 0xc841c88265096a)) (q (w 0x114c1e8843108ce 0x2354218818b11e2 0x35c11580210146 0x99629d8bdc8317) (w 0x1ec05182df0315 0x2fc159407b909a 0x139c21884530147 0x2fc08c418b895e)))) (w 0x10c40c5844e8643 0xd7e7988b128317 0x1a0e35e8ebf06e1 0xc5c18b10c1))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,544992735355641897),(12,1148544910854865062),(16,567520080482197589),(17,103366240837765),(20,12819292332),(22,391858251249393671),(25,1148557008100360373),(55,15089828512194930057237),(61,544992735355641908),(69,113260906021007),(70,1031432078955454612),(73,1040440377856041110),(81,999920075837612053),(83,125907236135081),(85,9445872482560169549974),(92,9187550532977523703905),(102,118761551216787),(112,125906229543045),(131,14429642884),(133,106115154387079),(146,1040457421158785193),(147,9150593984538441072661),(161,626464157034160845534719443077),(171,713082479799745032160612024328),(197,6235427386712889262134),(198,140200014872745),(201,30226540096645993136242764),(203,463901001544548359),(221,14315123785353289572356),(223,1148557009240973495),(225,140754602934455),(232,869298094457823380),(244,1139531663682142356),(245,14905261980171605827628),(252,70125519875978382674305188),(255,10847144917140509089798),(257,9150593949346015404117),(259,792729751416569992),(262,9445881513402145546409),(263,5132053815797784654234914101256263),(265,869298093719625883),(267,122060555845779),(275,30239925592079),(277,756671264831758421),(279,88859811269309687924940806),(282,130304812490874),(283,1436703261813415940),(287,10256777048639016419346),(293,10402971780),(296,16980353120),(297,222853690697250030531020988462),(299,140754602934447),(300,104465886945415),(303,1148557008100040852),(306,3837386693624248025165),(308,106115489988671),(320,633902378470167537138789589140),(321,12483698857),(332,48851704946348715154568486831868002310),(338,103366241058964),(339,1031427681311695017),(343,2028401911310838193864330094723078),(345,999920075837612180),(346,67128589962671338353355842272172171323),(353,292766963879641105),(355,104465886920854),(359,12148121733),(362,574473396463276071850569334837),(363,11342610567),(364,633897237842002364171157274676),(365,30829748429675369062522886),(366,1639370194458026028),(367,36573843389496063555018807),(370,14966907031),(373,9076897086833086128283),(374,4649007398023202455628),(385,88255606532848564664836100),(386,563005484933021741),(387,17114587340),(388,106115557138606),(389,12953559214),(400,10067443733),(414,1432213955031851062),(416,106115690905654),(417,7231862348606625349765),(418,67623992074276),(419,12953575596),(420,563009333223759925),(425,12282331302),(427,1148557005348479069),(431,14905541237436853002284),(434,76774980764688875326193806),(444,77380587539282838314983444),(447,9150593984538441072774),(449,1819489987679658030),(457,3099395315889445421062),(467,1099008066954502340),(471,999917878962151559),(479,224306412503116),(496,1153060606586691772),(497,454892702778335252),(508,454899300049502253),(510,292766964148117536),(511,38387453479846891496267846),(512,76473745668179870453874900),(534,67128042189046841967775577988491526150),(556,990910679573102740),(560,34088551882774),(567,140204444541154),(568,114358941237381),(570,999917878962077846),(573,135802303979668),(576,136903963369685),(586,1648378493358686271),(590,52232909922324),(591,1139531663681945745),(595,9371954918370892693659),(607,3542193746401240399948),(608,110016861721360227189096492),(635,1416267479735282816041159164434929012382900268),(657,1139536612960837796),(662,77380661308244735987212496),(668,563000534983155748),(670,37782953708079374922121269),(677,100617059401897),(678,92918665855108),(684,1153061707238989974),(687,604185167070210948325298184340),(691,1062977070777794724),(694,1153061709118496958),(701,1148555359436914863),(705,73753035317191154129739940),(706,1148553160883421371),(710,1071984270166769830),(712,125906229469331),(735,76473782561661418051313812),(749,95117554851974),(762,1148557007966011573),(820,77078097870495644843958422),(821,1121530463204942039),(825,1153058410315186389),(826,140754200363224),(833,906210496653136089734894305340),(841,3136266277794537988117),(844,232759024658543927256024277013),(854,1153060608667254972),(856,74357498236005667501957255),(864,140203236565190),(867,77682892848727232232439986),(868,1121531562716496053),(876,1153061708313116862),(877,604183655728356383366185123981),(884,140204444647649),(890,1139547611432943809),(898,213856219611140),(899,106115624206397),(900,216055242866692),(901,243207025469734916),(902,218254266122244),(903,414377898519330836),(904,213858904293420),(905,222652312633348),(906,3318039),(907,224851335888900),(908,81919790981188),(913,69827377356839),(917,1783494178157273166),(919,140203236565158),(920,2361457992901419450412),(923,3252501),(925,3318037),(926,3350805),(928,3252503),(930,1153060608666992819),(931,3350807),(934,2028481148843450010019422204518406),(940,441397847418920998),(941,3318049),(945,3252517),(946,864790642713690166),(949,77078245480477032680243350),(951,3252519),(952,3285287),(954,3350823),(955,216057927548972),(957,217707194990636),(959,222105241501740),(960,224854020571180),(961,9445881521098123124919),(965,213861052039244),(966,216060075294796),(967,4575224926977527496780),(969,15101075637),(974,106115691372716),(980,1153060604975915181),(982,3219781),(983,68723436593188),(990,3285319),(991,3318087),(993,222657145061452),(995,217709342736460),(996,224307217989731),(997,216060880781411),(998,222108194734179),(1001,1567320846489067599),(1002,3285329),(1003,3318097),(1008,3318109),(1013,3318111),(1014,1040435979809554582),(1017,9261364533069216522436),(1020,1153060607526371541),(1023,3984965149811403989012),(1025,3285357),(1029,1824013929413140486),(1033,3984965149812410720297),(1034,3837377668281373466665),(1035,125352446599209),(1036,18135842856281024290144260),(1037,74660172399250796243648660),(1038,8560329705973257527462),(1039,8560329705973257527465),(1045,8486529173794392449040),(1063,140754200363233),(1064,119860458823823),(1108,119311306784854),(1126,463924093772251215),(1127,1107989974220185750),(1128,103366241099909),(1129,69827377741886),(1130,51682885672982),(1131,563009333223923780),(1132,69825297276990),(1133,108313439240333),(1134,9445804950009323200717),(1135,131401304367238),(1136,1071984270166614182),(1137,1153061708313116883),(1138,77380587633871627382128813),(1139,67624126308374),(1140,123710025089228),(1141,51682885394454),(1142,9445881522748330311893),(1143,9371810785588281720979),(1144,50583374045204),(1145,17114521813),(1146,12147925126),(1147,1237124),(1151,14563606612),(1152,14563606624),(1153,9408979022452780179644),(1154,1013430876733325493),(1155,51682885673030),(1156,1153058410180837502),(1157,9408695258289840373902),(1158,990910679572062229),(1161,8302025743849005637831),(1162,140200551858348),(1163,14563410004),(1164,14563410006),(1166,968378385771675798),(1167,1139547611433017560),(1168,135255031472338),(1169,69826371108947),(1170,1824012829767278596),(1171,9445881522748867313852),(1172,837769048171552933),(1173,572024229194113079),(1174,8412724170455587283040),(1175,136901949841586),(1176,387322213545590788),(1177,9445872506202891190441),(1178,140750441906345),(1179,30240126828564),(1180,14295408692),(1181,9999908916),(1182,1116974629257904180),(1183,1153060608197492924),(1184,3320765255823988736044),(1185,1148557009240989885),(1186,1153055659521933398),(1187,1153058410180837559),(1188,16712114228),(1189,16442654772),(1190,134153036538003),(1191,1098995419684708499),(1193,140754602696880),(1194,1148522370866495638),(1196,9335097462319832473764),(1198,574473093641759578005508784260),(1199,1153060609606779061),(1200,1098981675453816980),(1201,105015844151461),(1202,1153060607593390268),(1203,140754468577468),(1204,14563606614),(1205,16980041909),(1206,855784546259771542),(1207,140200551833772),(1208,140204713124072),(1209,1153060607592603709),(1210,47834460618772),(1211,1013428677844189334),(1212,69825498669118),(1213,972895729294164103),(1214,1139534415481462938),(1215,77380587521269540660576461),(1216,1148518522240155798),(1217,46733808001044),(1220,1153060608667254963),(1221,140750441922729),(1222,4685909891719199383574),(1223,12282159236),(1224,468396903785209861),(1225,14967038078),(1226,454896551270359060),(1227,9002984003701568995476),(1228,32989040254996),(1229,623993719446414914264226988204),(1230,117107988676740),(1231,14295408774),(1232,1148518522240204950),(1233,1071984268623085677),(1234,69827377725500),(1235,1153052362061488304),(1236,571992890495336480),(1237,571992890495352870),(1238,139104933036261),(1239,10000318596),(1240,1220742),(1241,572025878327337013),(1242,14496628869),(1243,76775054650753708889129102),(1244,68725651243059),(1245,633902377325937933076073472041),(1246,572010484829143110),(1247,1139547610493419735),(1248,201766424133708),(1249,4095636601008770613294),(1250,1148554810553598168),(1251,572008834085085206),(1252,38387195238940657437827113),(1253,9445881522749001547998),(1254,3320765255821304053764),(1255,2140029502323630850052),(1256,32946549349750620708782124),(1257,139100905971886),(1259,468400752277233669),(1260,32989040255012),(1261,3689754181594427990020),(1262,554002134774620196),(1263,572010484829167686),(1264,16980336855),(1265,34088551882790),(1266,16980091054),(1267,3837386693623106936873),(1268,130300517498972),(1269,563007134804648013),(1270,130300651741276),(1271,9076897063191639670932),(1272,604186074354943536038968729682),(1273,137997232881726),(1274,3837377660034230853670),(1276,571992890495377446),(1277,69822679752751),(1278,572025878663045180),(1279,752170961121763378),(1280,752170961121763381),(1281,123709689569486),(1282,17181450423),(1283,9445881521099734106327),(1284,77380034150470326601253037),(1285,1153052362061512877),(1286,9408974512256620175567),(1287,140204578291884),(1288,1108005919353659542),(1289,12953575613),(1290,17181450416),(1291,114905475416096),(1292,69827377856604),(1293,1153058410315186357),(1294,4686035998007666155573),(1295,1121526065091354820),(1296,77380550686333686760472748),(1297,604184865318429912086008791125),(1298,122058542899350),(1299,83017289097254),(1301,563017029335531597),(1304,17114341557),(1305,945853788350218387),(1307,1040433780048076967),(1308,105011884277870),(1309,563017030140862524),(1310,125350030385157),(1311,130306356584580),(1312,936845491261546632),(1313,67623992074260),(1314,1121523316177813670),(1315,4058752127206357917734),(1316,563009333223923732),(1317,68726725247027),(1319,12685058222),(1320,68725651431484),(1321,563003285440069692),(1322,990895283725566097),(1323,140202498285778),(1324,9335151507164830122148),(1325,382843355278901268),(1326,1098977826827509908),(1327,990895282047819909),(1328,8560320698775009263749),(1329,139104933036264),(1330,69825297104947),(1331,609126650398519927660924878935),(1332,1148553160883396798),(1333,122602056810528),(1334,1153061709319823535),(1335,47834460635158),(1336,38387896237737305700835372),(1337,30240126844950),(1338,118761551528117),(1340,1067421839351357493),(1341,120958896734355),(1342,936845491127328910),(1343,563000534983155732),(1344,936843839980814476),(1345,14295687315),(1346,117110270509203),(1347,9076811514592278274246),(1348,118209782145156),(1349,136905708339413),(1350,9445881522748464226476),(1351,9408965501208202059959),(1352,9933226007),(1353,140750441906359),(1354,139102718173394),(1355,120960977436820),(1357,9003038032051945513128),(1358,140754200363223),(1359,1107994922022486151),(1360,990895283725705364),(1361,14497276038),(1362,38387490413869084560539692),(1364,140754200355032),(1365,8781695141208258961583),(1366,14496882823),(1367,1098997068482363525),(1368,136904768757976),(1369,140750441865397),(1370,9445872513900344090685),(1371,17181450428),(1372,1153045214564909263),(1373,1153045214162247888),(1374,1153045214162247887),(1375,1153045214162190541),(1376,74357424264358147099336872),(1377,9076838540034976899143),(1378,14496743557),(1379,9003002018649834406021),(1380,136904701649112),(1381,12617949348),(1382,16711999713),(1384,140754468642997),(1386,633901771608996330661837840452),(1387,1126004373065261234),(1388,120958897053844),(1389,126451958226985),(1390,1153060609606852796),(1391,9076843046387410083975),(1392,15101075639),(1393,9445881518900173889726),(1394,124807187701924),(1395,1153061709118496990),(1396,124806717800596),(1397,118211795779765),(1398,391858251249369095),(1399,9261364533069014925476),(1400,999903582626168977),(1401,7969961830873688367239),(1402,1148518522441531542),(1404,1040435979809628310),(1406,122058073038998),(1408,140203236270257),(1409,544992186539229222),(1410,140750441808044),(1411,1153045214161264733),(1412,139101174472878),(1413,9445881513402213130416),(1414,9076870068535266418886),(1415,106115154362518),(1416,14497013908),(1417,69827377872958),(1418,9445881518899099844780),(1420,17114259637),(1421,1153061707843354796),(1422,9445881513402145570985),(1423,9445881518899099713708),(1424,1153058409375260853),(1426,9445746397716005191887),(1427,1148541614803321039),(1428,117112149426308),(1429,9445872501802294223016),(1431,4612172464368527310884),(1432,3136320334185749331972),(1433,9076766473646993752159),(1434,382843355748802580),(1435,31131979875570177766735876),(1436,9445881522749001416894),(1438,4058752127208773836841),(1439,495452590638030889),(1440,140199880671404),(1441,968371786755506323),(1442,14429888659),(1443,490942942623146004),(1444,47832917008403),(1446,53332421550148),(1447,572010485097603104),(1449,140204712845502),(1450,1153061709319692478),(1451,9445881522747390746814),(1452,1153060605445120093),(1453,121502545199136),(1454,1148540514956067020),(1455,9445872510600199241915),(1456,4575080794195117850668),(1458,140204712845505),(1459,1026918033095172228),(1460,463926291654434857),(1461,14967038156),(1462,247725470047715335),(1464,121501739794452),(1465,140200686092464),(1468,175375997321260),(1469,4648867771589467684908),(1470,4648867771589669011500),(1471,9003002018649834405909),(1472,125358017388685),(1473,8412706206641659805877),(1475,972895730905170070),(1476,68725651243067),(1477,69827176046639),(1478,69825296998447),(1482,2361444477154332344336),(1484,405368501919383568),(1486,1148557009711120606),(1487,1153061709319749815),(1489,1148557008100319422),(1491,3837386676580274069545),(1493,247725470584791078),(1496,68725651152941),(1497,68725651284027),(1498,1004420927289540672),(1499,468430992672219143),(1500,468430992873758767),(1501,77380661429843023692267622),(1502,486445941273698340),(1504,3837386691975785865248),(1506,1153061709319692471),(1507,77379185420048368298098742),(1508,1135029716073300092),(1510,9445881511203122577584),(1511,184724061036560),(1512,468429892825489444),(1514,37480722140567033904218156),(1515,69825297104955),(1516,69825297129531),(1517,141295700901952),(1519,1153061707843354814),(1521,572024229395554336),(1523,572025876515348512),(1524,1004420926618452022),(1526,108312969494662),(1527,77380587620352029118341288),(1530,1148555359436914878),(1531,549493036112076819),(1532,1148557009576755388),(1534,1148524020603781296),(1535,7121289985947379646558),(1536,319785261900906500),(1537,572024229395554366),(1539,9445881522749001441487),(1540,9445881522748866920621),(1541,1148557008100319413),(1542,113811265822860),(1543,131404458352762),(1545,995412625301930000),(1547,68725181653069),(1549,4021840617514677665836),(1552,68725584339004),(1553,1819489987478298665),(1554,571992890025566240),(1555,9076843046387410460847),(1557,140204712566957),(1559,103912372674652),(1560,292764215503298592),(1561,562985691509088288),(1562,9408947493957323702462),(1563,1148557008100057269),(1564,314465183056012789434441646124),(1565,50583642480708),(1567,16980353230),(1568,9335151509363249086651),(1569,1148553159809441964),(1571,117110941868213),(1572,4095636594411230838790),(1573,563017029805285453),(1574,3837314625581896466439),(1575,463926292258414633),(1576,73752887684684622807072900),(1577,1153060608197230779),(1578,572025878461554743),(1579,1108012515215138985),(1580,9445872513896452366510),(1581,633902378211985201893505482950),(1582,9445881518899099721900),(1583,1824027674583752780),(1584,1783495277937418316),(1585,572024777003687974),(1586,70126220825214540153864254),(1587,1004420928631717972),(1588,140202162446514),(1589,1148557009912430780),(1590,563003284902903825),(1591,12953534641),(1592,1130537659036631188),(1593,9076798001593969074199),(1594,609136625549340423124380074134),(1595,9297978721614351212598),(1596,68726725247067),(1597,609136625549358428175966994566),(1598,67103352950434537419497510),(1599,8523395679932774531204),(1600,69827377872990),(1601,140202162446517),(1602,990904630581035153),(1603,1153061709319676109),(1604,114360954527884),(1605,1153061709118619823),(1606,117110136520878),(1607,562985690770808864),(1608,4021863141561068068946),(1609,31435871794158843363450912),(1610,130307430326404),(1611,4021840609817492029444),(1612,269901155104287026273338302525),(1613,4021863141561068118101),(1614,68726255427661),(1615,463906499438460975),(1616,292766964148076561),(1617,1148538315999994054),(1618,563017030878896181),(1619,131407076188294),(1620,1013431426489106636),(1621,123709890928846),(1622,140754200223925),(1623,4021840609816753848364),(1624,9335178535360133865692),(1625,1153060609606852828),(1626,16980123831),(1627,1035923583082487945),(1628,118761685704852),(1629,609136020532996765652872249492),(1630,1044961021390258340),(1631,139104933036248),(1632,9076798002144061571255),(1633,1153060607593250989),(1634,891803995751981191),(1635,118759403692165),(1636,855780146803818641),(1637,80274080735364),(1639,140204444549336),(1640,609136020532996765652402487430),(1641,9187514495383337353363),(1642,80274080735366),(1643,14496702599),(1644,140754200338648),(1645,131406002446470),(1646,77380440032891391016607912),(1647,136904567333047),(1648,14496727175),(1649,14497276052),(1650,17114341552),(1652,3689691126247949647876),(1654,73752887527039391577047172),(1655,936845491127328904),(1657,1148518522441482390),(1658,959370086871089300),(1659,9003056068993060610221),(1660,1153058410180968679),(1661,140754200461543),(1662,9003074085041173471396),(1663,17114800357),(1664,10067517573),(1665,9076770979996407218326),(1666,1121527164602982497),(1667,1153058410180960485),(1668,1148557009912316094),(1669,563000535318634528),(1670,4575224926977527496773),(1671,9224493560170953719986),(1672,463901001544704022),(1673,14496899205),(1674,3763541157889266212870),(1675,66498779337639292866560134),(1676,9187491980684071469264),(1677,1153061707239112879),(1681,1031427680908943508),(1683,549493036112338997),(1684,9445881514501254799550),(1685,1153061707440578750),(1686,8523368657784919343254),(1687,1153060608667254977),(1688,140754468479145),(1689,140754602696873),(1691,140754602811582),(1692,1139548160517644476),(1693,140204713099439),(1694,571992890830938160),(1695,9076770979996205965462),(1696,92918800089233),(1697,92918531563652),(1698,436884902143926289),(1699,1153058410180960472),(1700,8302007727800557535380),(1701,9076798002144061571207),(1702,139104932921559),(1703,1153045214430691533),(1704,17114800359),(1705,4686035998007800373303),(1706,16980304085),(1707,106115489988780),(1708,1130525566757953671),(1710,9445795942808658911401),(1711,118209647952019),(1712,70126183859670450447646854),(1713,9003002018649833898131),(1714,1153045214162190543),(1715,9445804952206936891567),(1717,118757188100105),(1718,9408852908469007302810),(1719,9445872495206566863053),(1720,571992890495352854),(1721,9076798003793396162695),(1722,9187586568371612352681),(1723,562985691106394148),(1724,112711754195080),(1726,140204712960181),(1727,2597141),(1728,103913848496181),(1729,1117020816129425449),(1732,9076798003793396162710),(1736,140204712960220),(1737,1040432131183288470),(1738,121510263562405),(1739,136904768659639),(1740,626473226745202394264494555204),(1741,8781713156154913759408),(1742,1031424932129833108),(1743,1035953266741813289),(1747,140199880695953),(1750,127005338443912),(1751,1040435979809603750),(1752,9408911461862038323398),(1753,1837528577726980174),(1754,1148545463832068262),(1755,38386715538020300621275180),(1756,887308094182588581),(1757,1040457421293019305),(1758,139104060408001),(1759,9335151509363248971948),(1760,1842018980395655174),(1761,999917878961578119),(1762,77380587633871626241040558),(1763,2535603286540910613948541442342918),(1766,118757189025927),(1767,563017029805056045),(1768,9150593984538441072788),(1769,28110661563314022130049030),(1771,16617114660564635238629881849370001412),(1772,563000534513369133),(1773,563000534983090213),(1774,1468229559052197894),(1776,572010484829167638),(1777,549493036448129074),(1778,121504558719036),(1780,1108003718115508390),(1781,100617059377302),(1782,572017632124526614),(1783,9445881522748867059900),(1784,140204712976574),(1786,1148554810687914216),(1787,1148554810687914153),(1788,9261373532570748764310),(1789,631423777755100336306609701014),(1791,572025879535558743),(1792,563003285574426644),(1795,127008492945623),(1796,123709488275637),(1797,609136625549358436973200851078),(1798,100616656552071),(1799,563003285440184340),(1800,9150593984538441056279),(1801,1153058410180968631),(1802,140754200363221),(1803,1153045214430691535),(1804,12839492372788973043793),(1805,4685909891720273322016),(1806,1126004373065261239),(1807,114905475432480),(1808,141304223498304),(1809,116561924366501),(1810,9445872504003465158832),(1811,1153061707440644241),(1812,16980222145),(1813,544994935452770340),(1814,463926291520102436),(1815,454893802491289620),(1816,1837521980522930254),(1818,126455112474729),(1819,968379483134885942),(1820,4464575992129231691817),(1821,31435871794153345201283110),(1824,463926290647785513),(1826,454892702778163205),(1827,9408979023553500029150),(1828,139104933036201),(1829,16577429685),(1830,1153058410180567209),(1831,33539064520742),(1832,3837386668333064380454),(1833,77078356151936474907336882),(1834,1153060607593193645),(1835,15101280465),(1837,9371702663459204046949),(1840,2535548814157015163209898149330948),(1841,47832447107091),(1844,14315123789751604518916),(1845,123709353427077),(1846,58337607564880934265954391),(1847,106115489956009),(1848,106115020169364),(1849,1148557009912447198),(1850,3209981195393813356548),(1851,9408852905719624155286),(1852,140752589668557),(1853,563017029805154349),(1854,69826371084375),(1857,38386900045993434027507756),(1858,140204712927415),(1859,1022438075987951764),(1860,53332622811168),(1861,1044935730676441223),(1862,136903760986196),(1863,139104932520105),(1864,30829305680793252013326340),(1865,8486529194685113376822),(1866,191870819483724),(1867,37480131907821365780660300),(1868,74357719601440899416244374),(1869,1071983720276615337),(1870,9335183005420361162902),(1874,572017631654699070),(1875,1044931881915957381),(1876,1153045214430683344),(1877,130306893258900),(1878,71939646596761015184359593),(1879,999917878961668231),(1880,118211661512887),(1882,314474552341826793549437788213),(1884,8560329705974398263431),(1885,234199826416320516),(1886,1783478785128718412),(1888,77078245480485829779841196),(1889,572025878663061566),(1890,117661570228361),(1892,609138438938087858917432672390),(1893,463904850171043881),(1894,3837386668332997222408),(1896,3800484172986658979881),(1897,9445881521099197178046),(1898,3763487110841554223108),(1899,4095636594410358423596),(1900,604186074354943536044875022504),(1901,549493036447842323),(1903,11342626949),(1904,423386199232012307),(1905,122059146903687),(1906,122058542735495),(1907,76774980796219570812993671),(1908,77078319190838247581622311),(1909,572008833883758630),(1910,38387232159450402621153321),(1913,14429618312),(1914,1842007985816510510),(1915,139104932921560),(1916,1108020211259728038),(1917,38387232159441056772317225),(1919,3173087706696638316548),(1921,68726725238869),(1922,1004372540053184550),(1923,3136189716049103593478),(1924,126457663250599),(1925,90713736257586),(1926,69827377856572),(1927,454896551270432809),(1928,50583374045252),(1929,14497259670),(1930,98410317652004),(1931,126457663250575),(1933,572024229798355023),(1935,3837377666631099293704),(1936,3837377684775725506565),(1937,4464575992130506661895),(1939,143617668984422448746939432964),(1940,68726725271643),(1942,117661570228375),(1943,108307734503444),(1944,1819524072808636460),(1945,69825297096763),(1946,982955826473883111824445194263),(1947,563017029469773901),(1949,139104060448961),(1950,468412297619251205),(1952,554003234286264358),(1954,9150593984538441326615),(1955,240189082819664412155060797484),(1956,14647106637931078631428),(1957,14610114074992051601452),(1959,468430992672546863),(1960,1148555359436857534),(1962,2398355985748178935849),(1963,25994192765705135744663556),(1964,945856537129287827),(1965,105014568083509),(1966,14647097629632178044934),(1967,98531291680769657035685929),(1975,9408979023552627589310),(1981,441403896880578610),(1983,572025878461669447),(1984,572025877991931983),(1986,98531217857769513719308294),(1987,140204712976567),(1991,563017030409134125),(1999,123709890969806),(2000,15101305038),(2008,626471413061253009550160543838),(2009,9334872255943473397814),(2011,117270416639039205540323372),(2014,30831187487404843432730630),(2016,15053115172981817532478),(2017,572024230267854903),(2020,906210193720700407676339077161),(2023,314474250221092894978391728190),(2025,3689691126247949672454),(2026,274854124593148583168899940393),(2027,6752310062980900307046),(2029,4575080794195117875246),(2030,901257829137542566309928443924),(2031,980486899120903332527761449013),(2032,3763586205431351590988),(2033,17531416866987303042596868),(2034,9445881518899099869374),(2035,15053115190025522962517),(2040,30226281806164425760096260),(2043,243207025671061508),(2044,1026941674272915508),(2045,17114243126),(2046,6612379995671306050116424070217734),(2047,15053110685878018875453),(2053,2576009637333004807194080471728132),(2055,382836208453361669),(2062,4612172457768839995430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bdc350c4230a65 0x1c0c588388d6b 0xa451281f28317 0xd34380898a8d73) (w 0xa8c2a984f68d8b 0xbec35e86830d3a 0xd4c439832903ea 0x3c08582590346)) (q (w 0x19e415980d50192 0x1e3c1e8844d095e 0x202427784e700f6 0x62c27a83d10f1a) (w 0x21ca085c02109e6 0xbc417d80bf03a2 0x1ec01089a511e2 0x23c412880a28317))) (q (q (w 0x13bc273818b1122 0x3432051c10b0042 0x8427784f509e6 0x62e1378a148217) (w 0x28c43041d18e02 0x80400f83028147 0xace17d869d0546 0xd7401489e50b7d)) (q (w 0x18c4311863905a2 0x1c05188388607 0x30c386872a8147 0x13de229844f0182) (w 0x1e7c15a82b30671 0x1cac3c687c30ec6 0x19e479b844d096a 0x32041fb84f7045a)))) (q (q (q (w 0xace21884670082 0x3ccc06080c3139d 0xacc4d284511b9e 0x119c6408041045a) (w 0x10c433c88d311aa 0x28c03d8021000e 0x224405588728567 0x235434c84528157)) (q (w 0xad6051807b0862 0x1f0c077827b1ff9 0x3cc41d287150f7e 0x374c0d282f9111a) (w 0xf447e78329058e 0x119c02080e90a3a 0x1bec43945bf8862 0x3a42df88910156))) (q (q (w 0x28c03d802111aa 0x1fca055c2b50566 0x32cc2d785c10c8e 0x1b2e29488b08b7f) (w 0x1b967988aa50d85 0x1f0c37282f91ba5 0x9641bf46e587a2 0x111c2588fcf0652)) (q (w 0x1b921bfc66708c6 0x1b2a372c041074a 0xa7c163836b034a 0x1aec36186150652) (w 0x1b9468a83ef07ee 0xf442268bd906fe 0x34c21bfc04101d2 0x1b2e43988910df2))))) (q (q (q (q (w 0x10c446a846706fe 0xacc051807b0042 0x2ae43080ab056a 0x1144051869911a9) (w 0x20e403d80ab0862 0x15dc1d540a3800e 0x1dcc35b87bf0c3a 0x119414c82bf057a)) (q (w 0x55c1ba40ab89ea 0x55e19889fb044e 0x89e15782f90859 0x17c0ab819904ca) (w 0xf643ab871b0eda 0x1c143848713079a 0x13dc061878f0e1a 0x9dc19889f908a6))) (q (q (w 0x42c75a8dd284cb 0x3ac27a84f304ca 0x9dc01680ab08d6 0x10c403d80070042) (w 0x3ad46e3410b8146 0x1e2132c2770cf2 0x5041908d4100ce 0x21cc79d831f1d56)) (q (w 0x2fc3c783c91122 0x273214cc51d095e 0x114c15083d1003e 0x3ac08582650532) (w 0x13d4055846b01d2 0xb413b800709e6 0x28c03d80210862 0x74443940ab8a3a)))) (q (q (q (w 0x1dec19b8fc08217 0x7c0fe87170e1a 0xb7c08542659e66 0x2222055c0a30156) (w 0x42e055802109de 0xa8414f83d104c9 0x3ac093827708a6 0x42c48388d501d2)) (q (w 0x199c23184470156 0x1ec0108431005a 0x55c11340ab8146 0xf2c36582770662) (w 0xefc02f838f07aa 0x13bc27984f51fce 0x1bc2278021000e 0x1c6c38687570e26))) (q (q (w 0x30401680c30e0a 0x28c21880ab08a2 0xcd47ef400780f6 0xb7c36588d3134a) (w 0x304061870d000e 0x10c401680ab08a2 0x8ac051807b0042 0x866378386800f)) (q (w 0x163a02fc0fb13dd 0x223a03dc5ab1c16 0x3b140f040a3800e 0x42e0b889588157) (w 0xf1a0abc5e50b15 0x14241e342278992 0x9962f5860a8457 0xa664e986a504ba)))))) (q (q (q (q (q (w 0x39c2159c511078d 0x1bdc65942b581ae 0x17042d7856485bf 0xf361928aca86ff) (w 0x7ca1eac5cf03e5 0x274c1538ae512b2 0xa9e0ef81e30462 0x12441ecc5b31561)) (q (w 0x149a232c0a3085b 0x21cc6a0882502a6 0x13bc6f082b501d2 0x35c23288890972) (w 0x224c3298df6856b 0xad60518645056a 0x224227bc0671a85 0x28fc2b242b5856a))) (q (q (w 0x35c52782a48aef 0x28c72482b48bd7 0x1a64192847a8d33 0xa9a15ac0d7056a) (w 0x3b52153c4f702ea 0xc9456a44f78086 0x1a962d98ef68d33 0x28fa35bc6551ae9)) (q (w 0x1b2e2b48565005e 0x1b96315862f0556 0xaa415282871251 0x114a38fca4f0e3b) (w 0xe9423647218722 0xad615a884c8e4b 0x1c9e58282110715 0xc12394c95d03c1)))) (q (q (q (w 0x317458f430585fa 0x1cb669d89e48e57 0xa9a14cc4230531 0x7ca153c5910b5e) (w 0x35c34c4591850e 0x78411c86d88d33 0xc444e982830bd2 0x17a416c42818502)) (q (w 0x1a4418989e50506 0x131c26b83c685b3 0x1cce13b8d708627 0x238420682830155) (w 0x6946c980930516 0x1ce62ea858c8157 0xaba3a4c6fd0145 0xcc439980ed01d6))) (q (q (w 0x2cd23a5c27705f6 0x154c1a4474f803e 0x12e417d8a53053a 0xfd427b475184ee) (w 0x10c423588d5057e 0x1d4e50e889289ef 0x1b9c3a482b51112 0x6d23a4c8910146)) (q (w 0x287443841b58462 0x22cc380887e8eaf 0x1bfc43c475d800e 0x1d763a4875d0dfa) (w 0x1d7e25e84b51281 0x2df2134c2f104d1 0x1da615f8761844a 0x3a46f086ed1191))))) (q (q (q (q (w 0x1d74003874910fe 0x12e428e82028ef3 0x1c3ae8779118e 0x1bfc3a488728407) (w 0xd6c51242038406 0x1d767c285248e93 0x3b123bcc35d05a1 0x4b409d477d8846)) (q (w 0x224c1b0892e8f0b 0x24047268627143a 0x16cc33a82b5000e 0x1e1e43982030146) (w 0xad4444875110c1 0x194c3a588b68ea3 0x219c2d886410cda 0x19b23a5c1b7115e))) (q (q (w 0x16c632985b10c82 0x224a3abc75710d2 0x1d5c6a9888b0b62 0x80c05187510e96) (w 0x21cc3c38465056a 0x354444944659122 0x1ee32a807a8b63 0x62a3a5c2771bc5)) (q (w 0x11ba101c4650406 0xe8c39c44658c46 0x1d4637088c88e73 0x114a3abc6f910fd) (w 0x1e1e1508ff1003e 0x96612c837d1d15 0x7aa1bec5c903e5 0x18c41bf41eb8656)))) (q (q (q (w 0x3a7216fc64705be 0x170465882df02e2 0x55c0f947898c8e 0xb4431c828b0f1f) (w 0x2d823c8c6630052 0x3540a1479783fa 0x1a920a1c06911ee 0x28c10180071202)) (q (w 0x2f23ccc4ef0d4b 0x4a4724862d0c5e 0xc840338063001e 0x80c46a80e9017e) (w 0x21823ccc7990146 0x80c051879b9d1e 0x1c5c2778fc08f4f 0x1c844ba838f137a))) (q (q (w 0xcc413b84310f0e 0x1e9c6f080eb01da 0xad63cc82b50d4a 0x25c2352c9e50d55) (w 0xad444947178b66 0x80e05182030e2e 0x2ada15ac1612015 0x1341da4717863e)) (q (w 0x1c8638b8872809b 0x1e1e29d81630aad 0x1a1436a84111671 0x1e6666d8c7a8823) (w 0x1ffa390c6f10e41 0x10023d3c2a312e6 0x2b5c63744018c7e 0xc741f047b1870e))))))) (q (q (q (q (q (q (w 0x15940188db9073e 0x191c2e085a10ac6 0x1c8405140318a7e 0x1ea462981f28147) (w 0xc641c2838b0466 0xe16390888e8467 0x1be469882331655 0xe7a390c8590467)) (q (w 0x1f021f0c17f07c2 0x10c4228875d1b82 0x20e401888168ebb 0x20f42ce88ae8063) (w 0x1ece3238a588f53 0xa4c05184470061 0x17040c24031870a 0x17940ed8ea70c0e))) (q (q (w 0xc741868b09146e 0xc4149826f126a 0xc644680a30b2a 0x162a0c2ce5b117d) (w 0x167441947b78bde 0x1f1659587bb90aa 0x15942b183e11099 0x1f14323853f0b82)) (q (w 0xe140518595088e 0x179430343e18062 0x1eec58485c118de 0x16541f0830d0632) (w 0x34c401883850146 0x20e2018c6f9111a 0x166c051c6f91a62 0xc60188385000e)))) (q (q (q (w 0x2b74257863113e1 0xc6632385c1127e 0xe162288b590ffd 0x25d21f0c3470041) (w 0x1c2a8c9370aa2 0x181c2f28b088f77 0x1f3e6298c6e8f8b 0x832018c03110e5)) (q (w 0x28dc3db420d8b92 0x2b9a3dbc65b03e6 0xd6c0f947d9860e 0x1f9667c888e8fbb) (w 0x29023f3c5a7111d 0x1f9c3f247e984c6 0x1f9e3318e988fcb 0x1f963f286f1111d))) (q (q (w 0x223a3f7c2310c0d 0x7ca3f2c7e50c7e 0x18fc70947f19c3a 0x16643c347f58de2) (w 0x16dc445888d0f0f 0x21343f2889318d6 0x1ffe2cc8bbc8fef 0x32da1c2c4310709)) (q (w 0x24bc166811906ba 0x18d41c280bf01f6 0x18fc2ab85b70d52 0x223429d81630cb2) (w 0x1f943fa85951116 0xcc476543858de2 0x2234402c8610feb 0x1f940188385101b))))) (q (q (q (q (w 0x272401843858fee 0xe161c2884c8fef 0x279419385e91519 0x8f611e87ee901f) (w 0xc9c0148f15125d 0xe1444582f102c6 0x224c329872c8fdf 0x1f9401887ef101a)) (q (w 0x1721c2c84d070a 0xe14447405d82a6 0x3b641088564870b 0x191c314862b15ba) (w 0x26b42d686f10b82 0x322c4f24385870a 0x17043238685124e 0x3b6410485648e5b))) (q (q (w 0x1a1c26786ae8413 0x1fbe11886088fcb 0x223a419c1870e71 0x24521c2c839070a) (w 0x18fc67c483786b6 0x21c241fc5a70de2 0xa40a848458e5a 0x216607d811a9097)) (q (w 0x216e30485d51f61 0x2a3247cc5a119f9 0xa43f648fb8bde 0x243e20d852891fb) (w 0xe0a488c0fb0241 0x1a241ea49158e26 0x246e1838b9e87ab 0x1abc2e780290fe1)))) (q (q (q (w 0x173427186a68b9f 0x1fc615a829c8b9b 0x1ab2494c4910a6d 0xf564f286ab07aa) (w 0x2aaa3bcc1ab0ef1 0x1d41f549358bde 0x25460ae829c87d7 0x1de24abc0d514bd)) (q (w 0x12a422247798cc6 0x18d43bc40bb8176 0x2141218ec88953 0xa1407040858112) (w 0x38634b8ffe8113 0x279a121c6e3180d 0x1bac71346978b32 0x256637b8e248dc7))) (q (q (w 0x309a1bfc64706fd 0x191c2e6495b8cc6 0x257628b8c0a8b9b 0x33724c2c1fb17a9) (w 0x166c76649878c86 0x273632f8ec09317 0x203a4eac66118e9 0x191c1ea480f8dc2)) (q (w 0x279e2828e0687ab 0x1002372c61f0dc9 0x1b8439644018b5a 0x21611d80848e5b) (w 0x3f9211dc1951ca1 0x1411749f186aa 0xb6637082d8845f 0xa62055c5a90155)))))) (q (q (q (q (q (w 0x191c2e742998dee 0xc0e31583028b9f 0x25324fbcb311cc1 0x3252512c64b064a) (w 0x117c2b08d170012 0xaa431a86af0c76 0x394152864b09c2 0xec7e940e5864a)) (q (w 0x279e24389e68ac3 0x27c210bc0c9042d 0xc9416c49f18dda 0x173e4f285ce85b3) (w 0x1002514c3251c95 0x3162200c9ad0c56 0x12bc4af49ad86b6 0x224c36f868511e2))) (q (q (w 0xd8c4d648f1870a 0x25ac1c2495f8d0a 0x20fc3fb888c945b 0x15c12a81cc8fef) (w 0x3e466b8121104a 0x60c15580cb001e 0x18bc5f78323155e 0x16643fb8901197e)) (q (w 0x1004446888b0322 0x18fc22386f1107e 0x23c4516803110c2 0x1946654323870a) (w 0xc8e19188388fef 0x80a478c4030b11 0x1a241be4a2d8b2a 0xdf64f286ab0d5a)))) (q (q (q (w 0x18c4344810b03e5 0xe7c2b345cf8b9e 0x1e6e3cd8322945f 0x80c2a884011115) (w 0xc8c3cd8031088e 0x28a47244551909a 0x3642191c3230aa2 0x154643482430626)) (q (w 0xb423cdc3291d95 0x223a51ac6290c6a 0x279460443238646 0x1b843a4855903e6) (w 0x28fe31886ae8ab3 0x36ec055840d1e59 0x1fcc3574a419d36 0x1ae23f9c4af071a))) (q (q (w 0x1b62526c02915e2 0x26b46f84a59906e 0x297e370868514da 0x532177c13105dd) (w 0x5947164a77825a 0x17c1c24a998722 0x196431f8323017e 0xe442ca8698954f)) (q (w 0x28a475d8a631116 0x111c20086f10526 0x224c6f0886101da 0xc8c1c28aa71112) (w 0xc4454d4699911e 0x34ec62c43118c96 0xc4436f86530d0a 0x223c34c838519fe))))) (q (q (q (q (w 0x1a66032811a8623 0x18fc248881b123d 0xe141888323017e 0xc4644784470802) (w 0x224a1c2c6f11a8d 0xc440188a2d12e2 0x206e519800e8803 0x18b43178edf05ae)) (q (w 0x28b46f0866d01d2 0x18fc19180bf1112 0x1bc420080310622 0xc464478311085a) (w 0x27e2191c9d30e39 0x205c41c44019d22 0x25d43f984508cdb 0xc4400385950862))) (q (q (w 0x1fce1b58a428e3b 0x14a435d86c31e0e 0x26f402083ef07ee 0x247e21884ef08d2) (w 0x11a40208fbd0eb9 0x13bc4de891f0862 0x20cc361475d8862 0x20ce27789bd1dd6)) (q (w 0x26f47d883f714e1 0x19dc018843109de 0x191c6cc49718d5e 0xf6c1cf4a298b82) (w 0x290e1988832945b 0x298e188866d000d 0x16541048b0b1125 0x17043238311000e)))) (q (q (q (w 0x224c3708a630a7e 0x32cc3148156954f 0x113c4e984af047a 0x14fc2b1838d0632) (w 0x224a11ec5c10c8e 0x2a9c11e8aab8dc2 0xc4400385950862 0xc440038e3514c6)) (q (w 0x8444b88888954f 0x12bc47c856f03ea 0x14fc2b1838d089e 0x165453185c10c8e) (w 0xc445538431000e 0x3454192820e92e3 0x2d3425b84690082 0x12bc2b784ef137a))) (q (q (w 0x158c1c68431089e 0x298c2e086470a7e 0x222418880070b2a 0x165429f89711db2) (w 0x17043238311000e 0xb2a107caa714c6 0x38d24b8c62b0c72 0x83e1888007041e)) (q (w 0x14fc47c82111db1 0x191c2ca8e35154f 0x8f471a4ab18b82 0x83c37b83191562) (w 0x1c2ca843114c6 0x290c3ae420f8622 0x8f600385950862 0x1b846f8820d12dd)))))))) (q (q (q (q (q (q (q (w 0xa0c50487b6841b 0x2b9c1ad8db10a22 0x1a143708df10bc2 0x1c2ca88930ebb) (w 0x2c723dbc20f0622 0xd6c14181f30b92 0x224c3708df11a76 0xa0e3db862b041e)) (q (w 0x207c07483a314dd 0x1c2ca81a50f22 0x22fc2cb88c48f6f 0x298e2cb888c903f) (w 0x222c558c311000e 0x24b44584acb8506 0x15bc11e8888925b 0xb4419486c2959f))) (q (q (w 0x163c2c686390baa 0x26f423483a301d2 0x214c569c4ef0cc6 0x69400385950862) (w 0x36cc2ad4acf959e 0xefc308838f089e 0x1b0c75286bd0536 0x27ec1148d3d1cfa)) (q (w 0x2d240618dc11d22 0xcc44fc87bb005a 0x15bc218823d10ce 0x21245218852847b) (w 0x22bc52188688ab7 0x1654218855b047a 0x83c0db8acf000e 0x8f618880311596)))) (q (q (q (w 0x94449985c906a5 0x83c0d286f70a3a 0x17240f44353847a 0x3a441288933043a) (w 0xb45a480bf0186 0x218419889f90f76 0x15bc10781b70862 0xd4c11e86f70a3a)) (q (w 0x213418880311596 0x118c07d80aa83d3 0x7a4445423d841e 0x349a0f4c88b1562) (w 0x113c14e87c901c2 0x1edc438827700de 0x3862b7843112ea 0x290c4de8c0108d1))) (q (q (w 0x874200425189de 0x9444338dbf005a 0x304061844f095e 0x10c407089750f6e) (w 0x15bc2a181b70062 0xe3447c815b0216 0x1d7432385c10ac6 0x1c2ca820f0a7e)) (q (w 0x1edc2ad40e18622 0x10c43ae80e110ba 0x83c29f810b0062 0xc44003859503d2) (w 0x170426d893281c3 0x7a410780e10dee 0x12bc2a585ce81c3 0x42c2b1838d089e))))) (q (q (q (q (w 0x191c00385950862 0x946188820f0b82 0x28a21a9c0fb12e1 0xd7405389e5071a) (w 0x94431883530052 0x9460f4820f0862 0x21c4466806f1c61 0x113c2578d91118a)) (q (w 0x3840f4843112ea 0x304061891486a7 0x24dc0168c9f053a 0x10c4462887104ee) (w 0xbc44ec88448803 0x18ac20086e1124e 0xe34291856302b6 0x83c003859506a6))) (q (q (w 0x3840f485c10c8e 0xdfa1a9c3110062 0x18ac39644019e16 0x249c13b82f10802) (w 0xd4c45b88670dc2 0x7a42e0864704a2 0x285c3074251841e 0x249a1a9c377048e)) (q (w 0x94442e86e105b2 0x7a42e086470a86 0x1d342294251841e 0x11a40208f0708a2) (w 0x10c427789bd123e 0x148a16cc0310a86 0xbc41c682a302b6 0x83c218871d08a6)))) (q (q (q (w 0x119a200c5c10c8e 0xb6444445238ae2 0x8a4748454b8562 0xcc44fc86c30ae6) (w 0x26f416c89c70082 0x6dc003843109de 0xb661888031041e 0xb40ca8915055d)) (q (w 0x219c19889f904ee 0x30c2a582d91162 0x6dc21884010182 0x3840f48543041e) (w 0x386426803104a2 0xf1a0cac80f1189 0x94626384d70486 0x7a444984db1b21))) (q (q (w 0x3d45f642d981c2 0xb7c3c485bf1c1a 0x152e05f86f709b6 0xcc413b802d055d) (w 0xc64178854b10c2 0x10c416c84010182 0xc4400385950062 0x7a42a1820f036e)) (q (w 0xb642680e10dee 0xa02070c64b0645 0x54c273882b00d2 0x183420c852b0a4a) (w 0x2fc070825d0bd2 0x1b84496835708a2 0x16542188283103e 0x83c1888031000e)))))) (q (q (q (q (q (w 0x290c43041e9805a 0xc400385950862 0x7a411e88890622 0x24b47a28de08063) (w 0x111c23181e90062 0xb418880070cce 0xc6016820f054e 0x192c4e98b5f03e5)) (q (w 0x8f6531888a83d3 0x17946d68ec51d59 0x1df4306428183e2 0x9742f28dad1d5a) (w 0x39540f481f183e2 0x1654218846316e2 0x83c01680310dee 0x7c20f4c311000e))) (q (q (w 0x7a405f80e103da 0x1c2ca8463047a 0x1bdc016820f0622 0xa641e340e18062) (w 0x131c26b863115ba 0x3840ba82df06fe 0x83c01680310dee 0xc60b187a6805b)) (q (w 0x119a070c43f1465 0x1efc3e18ddd0932 0x7c627086aa83d3 0x7c20cdc0390335) (w 0x109429741f185e2 0xa0e26e83c6841f 0x138469742998996 0x1a1447288ec854f)))) (q (q (q (w 0x9841c342d98c92 0x1c2a16fc31f06fa 0x9246124311989a 0x11ac1fa8ed48633) (w 0xc8e30d827b11d6 0x26a1abc08302a1 0xdfe0418151080a 0x162a200c9850aad)) (q (w 0x18c433b8a35181e 0x198c3c885c90d5e 0x14fc0bb8a608a97 0x16344708a6682ef) (w 0x236435d83290baa 0x198c2778ad30c26 0x15c613c829e8ab7 0xca42c986391b5d))) (q (q (w 0x37b446c83a30baa 0x16fe331846908da 0xa8a38ec0d114f5 0x20ca1fec2f907fa) (w 0x11b2396c4ef11b2 0x1d3607682bf0086 0x1a9632484e10d49 0xf1a3aecec50b19)) (q (w 0xe5c2c7858b081a 0x1a24343845f146e 0x14fc32486290c66 0xe5c1e3458f8b4a) (w 0x156e0d2855a8efb 0x375a3bcc63b0ef1 0x1e2613b816302ba 0x1e463428a6d0d49))))) (q (q (q (q (w 0x138416c88fb0d49 0x203c4b347a78d0a 0x1eee28c8e728f6f 0x371428885190505) (w 0x1b846f88ae71916 0x25a141c65b0d0a 0xe861d0802b004e 0x31a415c43708d1)) (q (w 0xa72382c7050e6a 0x3b82419c7050036 0x10e423448458872 0x26f221cc7051fee) (w 0x236436181870e72 0x233619884ef1356 0x239619b818913c5 0x2162476cac308cd))) (q (q (w 0x23b43614859804e 0x1f404b48ed91b2 0x23ee0768b6c812f 0x14dc70b87f91405) (w 0x134e37b848d09a6 0xdf635584a906f9 0x1dc22f877903e5 0xf9422f402b8056)) (q (w 0x34e41d88633078e 0xc0c2ff85f90b26 0xac00781af0a96 0x4f4095812d06fa) (w 0xbc406c8a850282 0x245a015c6630c92 0x24341514077805a 0x1ea4181c163102a)))) (q (q (q (w 0x2dfa254c83d115e 0x56c35782a30c66 0x17042d088f9154e 0xae324802b0952) (w 0x74626870b0645 0x2054151861b04f6 0xaa191c1631e1e 0x118c055807709c2)) (q (w 0x1e743f6402b81f6 0xb448b811c80ef 0x219c39980e901b2 0x2662254c8b30056) (w 0x17e613b854b9066 0x1ab434485c907c1 0xbc427083e18d56 0x170447c45ff8c92))) (q (q (w 0xa74787815b115e 0x21e4698883d0bfe 0x219c13b84a91c42 0x22dc45986490056) (w 0x134c429402b89a6 0x123c1c2402b8056 0x2212015c6490056 0x16741914385805a)) (q (w 0xae01583848647 0x3c3a1c2c64711f1 0x261c33a44a984ee 0xa8c13d83928bff) (w 0xa642f386068727 0x1a266c885c10b5e 0x3442357c0811215 0x250c36c470b84ee))))))) (q (q (q (q (q (q (w 0xf1c14c85111206 0xd5469b8c870c92 0x1684553477990e6 0x18ec164479d8b82) (w 0x129c0a842c98c5a 0xdfe040837f0292 0x31641e3835b1a6d 0x129e24786f486b7)) (q (w 0x10142e4820b0c15 0x342469b82b28417 0x321c34286491b8a 0x1eea159c6531a76) (w 0xacc26583c70bce 0xd8c6e242b3990e 0x18b454a47a98d0a 0x1c32253c48f094e))) (q (q (w 0xcd43bd8b9500b6 0x398c47d88e503f6 0x16643c389e30396 0x58c13b81911da2) (w 0x1e1c55a8f0e80b7 0x123c2ff47bb84ee 0x117c1c688128bff 0x1aac35686330b6e)) (q (w 0x117c05f83788fdb 0x31bc13243798c92 0x272a132c30d1612 0x179c32f8a8d0416) (w 0xc3627e8ae68417 0x34da419c51904ad 0x2e0409d483d86aa 0x18b422f485388be)))) (q (q (q (w 0x242e24789469207 0x38ea486c4231ac9 0xe4c787491f8322 0x20cc3ee492d85e2) (w 0x1eec41c47dd9a6e 0x20ce44586850c92 0xf4c2db892d124d 0x58c7918e391c56)) (q (w 0x21a2496c839005a 0x1924419892d1236 0x7c47874833990e 0x1ea248dc6491082) (w 0x2b9c6f885190532 0x1ea634286491236 0x9dc3d487d91171 0x249a3d4cc870d0a))) (q (q (w 0x10f42db83c70416 0x9d430c8e530aae 0x210448d886b02c6 0x1a1432485411c6a) (w 0x19240f8420b990e 0x313438941f18d0a 0x9e413d801d1846 0x3c3c40a82a30c36)) (q (w 0x20d22a0c59d02c6 0x7c41b885411f0e 0x1ea41058df10652 0x21a20f8c7791066) (w 0x1ea40f888b90f4e 0x95c4d641f19066 0xc1c2ea820b8db2 0x1a1441c8b3f109a))))) (q (q (q (q (w 0x132c1ad4541990e 0x215c183803304ae 0xa0c1adcc870d0a 0xca141c6490a82) (w 0x34dc1e384cb0a22 0x321c141885512be 0x1a14183820a8507 0xa2c1ac82ee8417)) (q (w 0x31644e983c710c2 0x1a1410585e90bce 0x7c41418c87109a 0x165c48f883883e3) (w 0x1c147ed89d68417 0x13bc4728f33108a 0x3c3c449827711f6 0x1a4441c859d1c5e))) (q (q (w 0x22c2141c277005a 0xa4c10582830056 0x218465a88728507 0xa0e44581f10506) (w 0x2fc17884e10fd9 0x211c0c28e2f1e1e 0x3b5a0c2c2770c92 0x1b0c4de83f70452)) (q (w 0xcc44fc8bd911b2 0x82c1fc818509de 0x7421c418584ee 0x38e479184e10062) (w 0x165c44984ef1072 0xbc41914031805a 0x218407d84e106fa 0x6140188839111a)))) (q (q (q (w 0x222414181f10c92 0x2b4442640319116 0x313c2ef40318062 0x31220c2c809167e) (w 0x26f42bc822907ee 0x23643618a650576 0x13bc4c6833101da 0x82e4eb843883e3)) (q (w 0x23ec42283350fe1 0xa9c439428384ee 0x2f5c15a42a78b82 0x2114141829d11f6) (w 0xa9c018428384ee 0x1064123860a854f 0x54215ac52906ee 0xbbe204840511ee))) (q (q (w 0x98c41188f705a1 0xbbc30583d50462 0xca42ea82b502a6 0x13bc35f86bb1256) (w 0xde41ce877d1126 0x18a42e089891b22 0x32cc34386770c66 0x182a15ac93f05e2)) (q (w 0xad442642ef9c3e 0xc415384e115a2 0xa9e13181f28063 0xc42018c0311111) (w 0x186c13d88eb003a 0x20540b18f0f0546 0x211438242838506 0xc4607d8b0e856b)))))) (q (q (q (q (q (w 0x1082191c1af1b5d 0x3a247988e1b0fae 0x93c12a83730a52 0xdfa1bcc4ef06ee) (w 0x1be4439437d8fee 0x5021bfc51d0062 0x130a1eacb830db6 0xe4c40a44059d2a)) (q (w 0x4621c9c1631e1e 0x386c294440980c2 0x147455580308997 0x184594845e8a83) (w 0x1d4038809b0742 0x127c1318c890102 0x192441884e101b2 0x73c01c820a8aaf))) (q (q (w 0xe60b18fdd13ea 0x149c29281531731 0xdfc0168691080a 0x1a1e21383c68417) (w 0x54c41885570856 0x1dd40cd46db8a52 0x57c78f88110392 0x17764958a710bba)) (q (w 0x72405481651fc5 0x177429d85790c3a 0x1041b6836b0506 0xccc495846908ce) (w 0xda47ea81e882cb 0xccc2ce83790706 0xf520f4c5290a4e 0xa0e49d884d064a)))) (q (q (q (w 0x59429384af03d2 0x2f6433f89791cfa 0x119c23480411556 0x1924016820b086e) (w 0x16741bf851d0062 0x14ec53841659072 0x15540f4c15f0c22 0x82e1eb8bd107a2)) (q (w 0xf2c2aa81e90ab9 0x2aac1058525079e 0x20e42ce837f02ca 0x214a0b2c51d0062) (w 0x1b6c1e1843d025a 0x7a606c84e10c92 0x308c0f880390505 0x130c3ef87e11006))) (q (q (w 0xb43488525095e 0xee441c859d0c92 0x1b844498bd9077a 0xdfc0b2851d0062) (w 0xfcc49189bc8073 0x594449803907de 0xe628e80310dc2 0xe601c84ef0a81)) (q (w 0x222a0b2c4ef1555 0x13bc26540398072 0x1e74104885a8417 0x8262e085a10a7e) (w 0x3452141c4950d75 0xef623384690082 0xf2e28e86e10061 0x15d40e482950c39))))) (q (q (q (q (w 0xde444683690af2 0x25ac233884d0412 0x10dc24d89791cfa 0x82c0f88e9710c2) (w 0x12bc20c88391126 0x1a4429385291d12 0xf2c01c8649005a 0x13bc449420986fe)) (q (w 0x8261e5820906f3 0x3ec542802906f9 0x127c43081ed04c6 0x20940f884e101b2) (w 0x8240a984631126 0x147401886e106fe 0x7d433b8a708413 0x25ac3ce8ed91a72))) (q (q (w 0x192410581f110c2 0x15bc2e0859506fe 0x8244498e350a7e 0xe428e80310dc2) (w 0x109c3f283c68417 0x179476c8609064a 0x209424f81ed04c6 0x158c1cb820b02a6)) (q (w 0x138406c8e350a7e 0xdfc01c86490b82 0xc40b282090b2a 0x1be469880318a3a) (w 0x7dc19589ce8073 0xddc1b9801b0442 0x59613b8999053a 0xbc435586851125)))) (q (q (q (w 0x9dc3a6887302ca 0x149c25788450c92 0x8262fa884c82cb 0xe40b28893190e) (w 0x5965558527095e 0xb435582f10a95 0x82e34282770c92 0x54c0f484190aad)) (q (w 0x138410541e99106 0x594422803903d2 0x8220b2c2770e9a 0x5944498c8709c2) (w 0x7c443941659556 0x15620b2c03902ca 0x63441183070286 0x321c27082d903d3))) (q (q (w 0x1b8416c42098dc2 0x63643488bf031a 0x1f6c29d8bc10f15 0x2554449420b9c32) (w 0x2ee44c28e2a84c7 0xca41b98375052a 0x9d413c886104c6 0x126c234861d01d2)) (q (w 0x1a4429d820b086e 0x14a47448527005a 0x23140ca8bf88417 0x106c20240938126) (w 0x1b8464382d903d2 0x12bc324802d0d22 0x3a2429385291126 0xe8c0498860832b))))))))) (q (q (q (q (q (q (q (q (w 0x10dc234846701d2 0x12bc0c6820b032a 0x21cc01886490a4e 0x822049c03902ca) (w 0x24c0a988930c92 0xe40b288730062 0x6367fd884c8127 0x24e0b280931126)) (q (w 0x1f541c18ca1179d 0x1cfc3a187150eee 0x18742ba8a70832b 0x3bc05080a907fa) (w 0x119c1998041032a 0x19fc4bc8e7d08d2 0x21cc5ec8405086e 0x3a2429385290996))) (q (q (w 0x3bc072884c81df 0x59401c802d0d22 0x3646a040938126 0x54c43080fb104a) (w 0x594049887301df 0x3572049c0390062 0x16bc2e088730df2 0x36440f8889282cb)) (q (w 0x5960188165032b 0x14a42938419095e 0x304c138868883d3 0x7c44498aab1b22) (w 0x1a4401c887302a6 0x7a604981e90062 0x4f438e85db0425 0x36418f82d70282)))) (q (q (q (w 0x3ec6f585ce8413 0x12bc43085af0417 0x7a404980310a4e 0x21cc27082088127) (w 0xc40f4809301de 0x7a60758f488127 0x2b7425782f106a5 0x17043428d910dc2)) (q (w 0x84e19587768413 0x1a1437082570d49 0xe601c887284af 0x224c04984e704ad) (w 0x1dca049c09309de 0x82411e42578f7e 0x82601c80930b2a 0xdd41238e1f0c19))) (q (q (w 0x37c4573832909ce 0x165437082090bc2 0x82634280390126 0x98e1ef83db0ac5) (w 0x15bc40f81f11d25 0x12bc0b28860852b 0xde429485270832 0x8240498039052a)) (q (w 0x9dc466889282cb 0x8f443080930b2a 0xa5601c82090126 0x7c643581f11189) (w 0xbc4270858f1a71 0x9dc49b829d017e 0x24c2ca853f0216 0x23e40ad88610062))))) (q (q (q (q (w 0x192414a85c103e2 0x42e0b282090072 0x215c14ac3310e59 0x1654085884910ba) (w 0x59410480390126 0x82631584108217 0xa4c52f86e106b5 0x165414a889285b3)) (q (w 0x42c16c81f10126 0x42e430803902ca 0x6520b2c23d0125 0xe4049823d09c2) (w 0x42c01c803101de 0x224c370879081df 0x16544268277119a 0x3bc01c88610126))) (q (q (w 0x1384105403981ca 0xc401c81650b2a 0x156c44940e58126 0x39410680930b2a) (w 0x134c44480310072 0xe621e8a568063 0x16242c580530769 0x39605087048127)) (q (w 0x1d5a077ce15111d 0xc4077410b8de2 0x596018810b01df 0x222c41c87bb1099) (w 0x27243a84195911a 0x1bc445988431182 0x3be0b2803101de 0x21820b2c031111d)))) (q (q (q (w 0x3be07781651b2e 0x7c632986f510e5 0x222c41c805b1125 0x16d424781f1111a) (w 0x217a02dc84d01de 0x19242478947094e 0x3bc2da805b0de2 0x16d437882b280b7)) (q (w 0x13bc4f941f181de 0x222444981950662 0x16d4378864903e2 0x251c430805b01de) (w 0x16d43788649091e 0x223a02dc4d301de 0x1bc402d80310bfe 0x19ca02dc031111e))) (q (q (w 0x59432a86f10b4e 0xcd435f405b80b6 0xbcc14e40ef8d02 0x3a443b681690eee) (w 0xaf407683f90332 0x5a613b89e31692 0x256c2c48a0903e5 0x3b4c318868b0d1a)) (q (w 0xd3c37685e11602 0x11942d389c4832b 0x7c60a982c28333 0x2c32105c4e70d85) (w 0x624793420d8bc6 0x83e284820e852b 0x162c2c480530361 0xb0e26385308567)))))) (q (q (q (q (q (w 0x330a16cc05305a1 0x187c77c431d863a 0xd4e27e8782864b 0xf1a1adc65d1c8d) (w 0x3f409043798806 0xdfe55e831286fb 0x3aa21e5c4870df6 0x14c427d8e171406)) (q (w 0xf5670b8a0287a3 0x1bec24383cb07a1 0xb0e27d82c28797 0x36c201cc4cd0071) (w 0x22221efc5ed075a 0x1ce423341d183a2 0x93c64743ef9902 0xbf417a8e82880b))) (q (q (w 0x19742818f6e8823 0x12561a6891c88cb 0x14e36080530e5d 0x10e224dc2ff12a1) (w 0x12cc1df42b5856a 0x9361268b988873 0x129e432802d10c5 0x227a261c00710ed)) (q (w 0x168c2b444c7907e 0x134e1458c6e8997 0xb3411c8aad0365 0x10b44a386270596) (w 0x150632c84910dfa 0x56c30a8a790acd 0x152e17d82a3053e 0x15560168031112d)))) (q (q (q (w 0x1ee42abc7590eed 0x7222acc3a91662 0x156e0af87ff03f6 0x202415f827d0eed) (w 0x1c2ac85df176e 0x157617d89d88ab3 0xd6a1c2c5c10709 0x1b8456e435b8a06)) (q (w 0x30c7ab45798d0a 0x37ea2c7c2770182 0x54432e840f082a 0x16d60608f5c882b) (w 0x3042e7c43508a1 0x17761db847c8bb7 0x11422fac403076d 0x12cc63c465994a2))) (q (q (w 0x19fe26a84588ce7 0x14c2344c3dd0a61 0x43c4c0468d898a 0x1aae0878a4c8d4b) (w 0x1b6e24380fd12ed 0x4e237ac51708f9 0x84455046fb80e6 0x2a2a108ceab0ad6)) (q (w 0x119a389c6550b56 0x19fa21bc4371e52 0x13ec6a54467891a 0x1ce6309846a8cff) (w 0x46206fc0df19e9 0x3d3c649474381ae 0x26e478747518a76 0xb425c88ca8eaf))))) (q (q (q (q (w 0x17ce2f98a1e8eb3 0x11723b9c3ad0419 0x102c3be455f8abe 0x10ec63f84790942) (w 0x13e429244a18cc2 0x137c26683c689f3 0x13462688d4e8eeb 0x1de610281fb06ed)) (q (w 0xa523c1c53f1039 0xfc4210479185ee 0xaf2210c52b0a4e 0x1bf466c47698ed2) (w 0x1e9e27d8d888f3b 0x132a3d4c4231a31 0x1b22265c6410a7e 0x9c6b047b98912))) (q (q (w 0x1f56266845a8f77 0x1f6617d8a951195 0x119a1a1c39d0685 0x9c594446781b2) (w 0x119c670812308b6 0x1bac5e647db89aa 0x12e460b852a8fbf 0x1f9607b84788fc3)) (q (w 0x111c257893b08b5 0x1fc61cb8d488fdb 0x2482401c5f508e9 0x10ac64448318c76) (w 0x20d624486b69067 0x14c2420c10718fd 0x89e55e8e79044e 0x89c1e884fb1f3d)))) (q (q (q (w 0x13446544227957a 0xf4623f83d1157a 0x2e223fc3b315e5 0xbaa27dc65315c6) (w 0x9f414a40bb8176 0x211e28b89f09087 0x19c2424c3a318f9 0x19c632a80b90c46)) (q (w 0xc2a429c6ff1551 0x215650a8ab704c2 0x1a3a42bc6411a0d 0xbae175863d0956) (w 0x12ae1308b090f9d 0x18f2147c28f0179 0x2b40588477094a 0x128405a863c8163))) (q (q (w 0x2c422d845d0946 0x14fc330864d0876 0x2d633087728163 0x1df422ec5c3074d) (w 0x2e00580b08943 0x2c66518d73076d 0xed2251c6651981 0xafa252c6c100a6)) (q (w 0x1dce30d8435052a 0x36223e7c6ed15cd 0x216e32b848901fa 0x12aa0cbcbb7032d) (w 0xb1423e44ab8df2 0x12bc53542c58c76 0x233632e8b9c90bb 0x2d2475c5e70a26))))))) (q (q (q (q (q (q (w 0xa0c35f40b58b42 0x246e03080968507 0x182430786ed0be1 0x247632e8c428be3) (w 0xb3248fc3b31a59 0x248e332828d0212 0x11da493c0d90235 0x43448f44778cc2)) (q (w 0x24ae38084d0821b 0xdd23c2c4cd0f09 0x25a496cf31171a 0x197442340978856) (w 0x24ce3768bde908f 0x272a4a1c6e1190d 0x1a1436b8dc50482 0x25461988d448483))) (q (q (w 0x21324afc8a908b5 0x100c4cd496b81ae 0x97462b82810782 0x2403187288503) (w 0x33e450d862300f6 0x1ee2d584890caa 0x1ca614282e10551 0x2cc39480b715f1)) (q (w 0x2b457c40b38c9e 0x18f417182e912c2 0xa1429f86630166 0x33dc0f940b38c9e) (w 0x2cc327853f0356 0xa1405682cc816f 0xab2056c663016e 0x193c0bd85650432)))) (q (q (q (w 0x2cc05b80ad0f1e 0x2b6142853f0cc6 0x198c0d78a9f1039 0x2b400782850a7e) (w 0x193c67b40ad8112 0x198c1d986b08167 0x6be1cd856a816f 0x2b210cc64f02fe)) (q (w 0xd3c1c040ad8b42 0x19343be85628ad7 0xfec24b89c28c7b 0xdc435f86bd0446) (w 0x269433c8ca507ae 0xa2c4b146b185f6 0x8841e789408e53 0x2ecc1bb83730d46))) (q (q (w 0x95c0ff43cf9a16 0xf0c28d42578756 0x36541c2478f8782 0x293a40ec5c1074e) (w 0x1b94691858b0342 0x14fc32781750d96 0xf5c4e046e58b52 0x19e44d2869d0d06)) (q (w 0xfec33c869f092e 0x1022341cb1311a6 0x7fc15f440981f2 0x7ec34e41ff857a) (w 0x32024b0c2fd06e2 0x20f24b1c8d3045a 0x16940bb483d8dda 0x242e321890a82ef))))) (q (q (q (q (w 0x253a3dcc6570f71 0x143c42d494f8ca2 0xd2e1a5896c90b7 0x12521a9c68b06a5) (w 0x16841064495821e 0x19fe220867e841b 0x249a3f2c4430fc9 0x197c0ca4927891a)) (q (w 0x105628c8414832b 0x25ea1a1c0e30685 0x10c12b496d81fe 0x95e37c82648087) (w 0xb7a132c5990ab5 0x34fc65d42df8df2 0xbe01788588ab7 0x152a126c24d04a5))) (q (q (w 0x94e00385951e5e 0xe3422682d50691 0x16dc1d342d585f6 0x3c0c64c8c3a8a97) (w 0x10c41dd84b51842 0x162c11882b28777 0x1a2c18642b38c12 0x3e040c9430d8dd6)) (q (w 0x10447db48599e6e 0xd7c2ec878b154a 0x148c640435f8f86 0x197c4b78b148823) (w 0x3c0c64d83ba8a47 0x3cc24bbc007096a 0x19e43588ca50b76 0x64c6488a1892f7)))) (q (q (q (w 0x283c118858a9303 0x282a118c65b0c62 0x16542f0830d1cae 0x10a40fc49858dd6) (w 0x171405381710c1e 0x261471a823d04ce 0x105a053c6eb0b2a 0x1bac52c41718846)) (q (w 0x1c22380a70a16 0x111c053883683f3 0x13246b64417800e 0xf1c2f481f30262) (w 0x2c5431681f90bce 0x142c22380a7082e 0x14ca053c6eb000e 0x142c05386eb0852))) (q (q (w 0x1872053c0a709b2 0x5d42bb41319fc2 0x7e629f864f024a 0x1f0a20bc4631481) (w 0x105c43044d989e6 0xfbc7c084d8882f 0x19e479b861d0f9a 0x15bc00385950862)) (q (w 0x15de016889089b3 0x9dc0d3854309b2 0x18c0ee44d9882e 0x24dc441815b04de) (w 0x232c003859504a6 0x3a419041dd805a 0x1c24031876d03fe 0x13640ee80c30182)))))) (q (q (q (q (q (w 0x15bc053841704ee 0x21340d381b7006a 0x1c2ca844703f2 0x87477341dd8012) (w 0x25842ea8ed70b1a 0xac42b783311f86 0x13cc098827d0cf2 0xfbc7c08f3709ce)) (q (w 0x1c2ca84310cf2 0xb444888730ade 0x13663c9884c882f 0x13cc0988277082e) (w 0x15bc053859507de 0x3e0433c8f370a86 0x1c01688910862 0x11c0278320882f))) (q (q (w 0xadc0e34321882e 0x29bc00f80171846 0x34544fb88730f86 0x9f413f883909b2) (w 0x114425a813104ee 0xd42b7832112ea 0x3e0433c8f370a86 0x10c401681dd1122)) (q (w 0xade056884c83bb 0xd34191432190c2 0x9d4129887310c2 0x15bc22884b50262) (w 0x3e0433c8f370a86 0xc84218802d1122 0xa0c27983be84a7 0x94c6e082839022)))) (q (q (q (w 0x3cdc7c081dd0642 0xd42b784310cf2 0x29c449802d1122 0x19b405f82d683bb) (w 0x15145fb870c84a7 0x29bc1298975147a 0x13cc4458d150f8e 0x19e479b83ef1f02)) (q (w 0x19b44488893034e 0x10c4016803503ba 0x15bc05380070b2a 0x1c340548a6e83bb) (w 0x2182054c7c71a2a 0x118c07480ed0156 0xdbc0ac40ab8cda 0x20940368091011e))) (q (q (w 0x3c06a89570282 0x29bc01e803b042e 0x187417880a90156 0x28f42a785451e1a) (w 0x12bc445856f12ea 0x1f4420f89810eaa 0x19e479b89770f1a 0xb400388911f02)) (q (w 0x25ec439403b8862 0x400281d1018a 0x1cd43e1888b0cda 0xef4273803b0f16) (w 0x25dc33c8f370ade 0x10c401688911f02 0x29c0ee80071126 0x44007403d8a3a))))) (q (q (q (q (w 0x29bc75d8011842e 0xec01e8d151b82 0xef41df84af09ce 0x15bc28e89771302) (w 0x3e0433c8f3703ba 0x1c44880a71126 0x1ae201dc431005a 0x3ec4ad803d83ea)) (q (w 0x349c78688610b7a 0x18643fe80c5052e 0x1e2c39e84e712ea 0xa0c1de89db0262) (w 0xeec33c8f811e6e 0x1c2ca84311126 0x14fc2a1856f014e 0x600080050076))) (q (q (w 0x159401385f703c5 0x4940ba81f90dca 0x2a2036c53f0c9e 0x4c425784e70022) (w 0x3e0479b8981077a 0x444983bb0cf2 0x15bc0538431000e 0x224401d854303ba)) (q (w 0xf41af4001805a 0x1b1407d88731bd6 0x223420884e71c6a 0xeec7c086791e6e) (w 0x10c4053889314c6 0x1c000802d1122 0x1bc75a829e8023 0xee2188f8104ee)))) (q (q (q (w 0x23416b87bb001d 0xec426896b02ea 0x139c10b801110c2 0x260420883bf095e) (w 0x3cdc7c0888d0776 0x224c53188910cf2 0x29c0008e35047a 0x1c01684310b2a)) (q (w 0x3c3410089d88003 0x27f4444401185fe 0x1a5c458403b9126 0x125c34f403d915e) (w 0xb444c406f8cf6 0x4242ee408d914a 0x21da047c665001a 0x24643f88750002))) (q (q (w 0xa92053cbab0391 0x3ec2a040a981b6 0x222c25488610157 0x214c55b879d05e2) (w 0x49637e88390922 0xcc44d28b070d7d 0x19e424880ab10c2 0x49443982fb0dfa)) (q (w 0x33b2055c4911592 0x1e743178aaf12d6 0x2ac426894b0cde 0x224437e84910cce) (w 0x17fc4a28885005a 0x124433383d90dfa 0x213432286e91126 0x4960688d628157)))))))) (q (q (q (q (q (q (q (w 0x5fc0ba8a2d0565 0xe9c47c853f0cc2 0x19aa0acc64f0b42 0x15cc27b41d18b5a) (w 0x14143448aba83bb 0xb4018889a83f3 0x385c474853084a7 0x2304379848b09b6)) (q (w 0x229c016889b04a6 0x230424586f31ade 0x229c016889b04a6 0x122c26d86f30a6e) (w 0xb444d82531182 0x14043d44253914e 0xace2808b248507 0x136c21486b5078d))) (q (q (w 0x136c299825313c2 0x94e12985050dee 0x320216bc3f51efd 0x29da190c3f307e2) (w 0x13fc34643238a22 0x14c41ee853486bf 0x7e41bc8aba8777 0x4b426484ac83f3)) (q (w 0xfbe4d78dd087b3 0x2d2453785730085 0x10e00380eb1cc6 0x2ada1f9c3b518f5) (w 0xd3449744178dfe 0x1b9c2f084fa883f 0x1a2c28886d6892f 0x62e37f818a895b)))) (q (q (q (w 0x12d621e84c51209 0x370a262c62118e1 0x22f2264c1210a0a 0x1d1c11f44db8b42) (w 0x10cc21a83bf1b6e 0xfa42e944338c36 0x13bc4b1421b8436 0xd561aa893287d3)) (q (w 0xa9a1ccc39908b1 0x19040e8426d84da 0xa9e07e8d3e83a3 0x271227bc4b91e21) (w 0x3c0a27dc6410b5a 0x140640383bf0b7a 0x2072299c0731501 0x1bbc1a945418c8e))) (q (q (w 0x15162f0866886a7 0x14aa2b9c0d50d31 0x88c2c043cf879e 0x312c2924581843e) (w 0x1be401045bd8976 0xafc639857e8043 0x10be30d842f0c2e 0x12922bfc32f0e21)) (q (w 0x170c30445dd907a 0x26c03a88508bef 0x212477d409b813a 0x27619881910b36) (w 0x3c5a2ffc4d50a5d 0x263c4674609881e 0x62405340898112 0x19a62838ab8814f))))) (q (q (q (q (w 0x213212bc2570d51 0x141c350466b9462 0x1a266f888a68cdb 0xcc40c88c630d79) (w 0xc240bd82a48d1b 0x2ca184c351068e 0x25fa059c53f0b42 0x18b44f743518dee)) (q (w 0xcbc7a546998c4a 0x1d8c39d80c71692 0x1a8600d816b0ece 0x23da15ac74d0569) (w 0x133454b46b580e2 0x4dc664830a899b 0x2134056887a8d7f 0x1b1613f8842815b))) (q (q (w 0xef62778f810779 0x224a372c6ff10a9 0x380444846e99d86 0xb7422a46ef805a) (w 0x189c31087b08e77 0xf6627f83d88e9b 0x4446985bd1b6d 0xbdc5c444ff8cf2)) (q (w 0x1d9e1e98c968eab 0x376429c86a30aa6 0x29fc30980c3089e 0x1e2e13b84b91476) (w 0x115400f8553192d 0x10823c6c9371492 0x104c0a447938fc2 0x9ec76d47a9829a)))) (q (q (q (w 0x148e28185228f63 0x22821f3c3e70ba5 0x21322e9c8ad0002 0x11416347bb9566) (w 0x12bc50c47c7808e 0x229c000889a8f9b 0x201e16b8ed68fa3 0x964689898f07dd)) (q (w 0x124c00385951c6a 0xe0212cc447110e 0xbc41a6849509a6 0x224412c803b07df) (w 0xee50286ed196a 0x3ec47e826b0701 0x12e46178259869a 0x224450286ed1126))) (q (q (w 0x2b8401d8889196a 0xc6c12c403b8dca 0x134c07d807689a7 0x2214623884c80ef) (w 0x7dc0b18c1a89a7 0x15c0c381cd0396 0x12cc07d8119058e 0x3c3441c89a50976)) (q (w 0x38d426986791e36 0x32d44488893111a 0x2b84444803b00ee 0x1bb41bd80d9103b) (w 0xec44282f1140a 0x1ec479e8b369087 0x222c29d869713ea 0x18ac3328ed9110e)))))) (q (q (q (q (q (w 0x2b0430186010c3e 0xbdc17f824704d6 0x20e4149881d0702 0x1bb444980d90cf2) (w 0x38d426988431526 0x1dc65a8891111a 0x1de1a6803b110a 0x3641a687071039)) (q (w 0xa2c637803b110a 0x1bb41c4403b80ee 0xa2c637803b069e 0xd2c185403b80ee) (w 0xd34137838101f6 0x1e7c19c403b8076 0x3c3410082a280ef 0xc2c56c433985fe))) (q (q (w 0x2a2130c26118de 0x9a44d2417982f2 0x1554451434b91a6 0x1de3bb807689a7) (w 0xb0a2aacdff10ed 0xf1a300c6f3090a 0xbf43c046f38736 0xc0c25787568e0f)) (q (w 0x1ec656688888607 0x220a40ec2fb0605 0x221420f87530aaa 0x189c4308b21109a) (w 0x188c05c85d508de 0x190c44885a70f62 0x169c54e40b98c7e 0x163205cccfb0172)))) (q (q (q (w 0x21ca20fc5e3075a 0x22422aac0b90dfe 0x365a421c0b90de2 0x2212424c8610b4e) (w 0x1ec433c88491476 0x15562aa884305f6 0x191443080d700bd 0x224c32a8555109a)) (q (w 0x213a02fc0b90dce 0x1ada05cc5ab0dfa 0x34c15640d78c8a 0xbec4cc40d38512) (w 0x46c2b98cca8aab 0x20ae274882a9087 0xe661e387750731 0x5a2117c22f018d))) (q (q (w 0x3ae45514849843e 0x225474688350c46 0x213e2d586551516 0x213c37e8d53112d) (w 0x16ac32a8a8b00be 0x19d4500807a909f 0x16ac02f884f10ae 0x1794140407b8b62)) (q (w 0x1a4449d871f03da 0x35c74684630c8a 0x16ac32a807b109a 0x1ec42685ab00da) (w 0x1b62d586551516 0x1b60368713098d 0x2a2c036818b10e9 0x1d2a036c5ab0caa))))) (q (q (q (q (w 0x151c4ec407b8cf2 0x349a03dc2fb00f6 0x1ec2cf87fb0f96 0x6dc2b786670406) (w 0x224c33c843100be 0x240406b407b9aa2 0x228c43c807b109a 0x1b9403686670172)) (q (w 0x228c24886b680f7 0x1ec448863f005a 0x26942d8407b80da 0x1b425c82fb0173) (w 0x1b425c80b881af 0x25342a6406d80f6 0x1b4178896b11a2 0x1ec06b884d0c8a))) (q (q (w 0x163a036c6e510e6 0x27e4150807b807e 0x2e613b83310e66 0x1b406bc83f1121) (w 0x1b42d587b880db 0xcc410584728317 0xaf403d82ba8407 0x61c4ea407b84ee)) (q (w 0xa0639989f901d2 0x20d4311846f1125 0x19544ff858a8543 0x16ac41a862304ee) (w 0x31fa237c05f0542 0x3a9c00780f70416 0x17542fe82030b0e 0x3ae4150833108de)))) (q (q (q (w 0x20d433a86230c4a 0x19540c5884d0912 0x62e03685ab00be 0x522101c2f114a5) (w 0x1a400780af11be 0x28e40908ac5023a 0x224c33c80fd0baa 0x18fc4298d511102)) (q (w 0x19c441a86231d72 0x62c2d5806d0912 0x62c5668878815f 0x1b42448853015e) (w 0xaf436282c080db 0x62e2f68d28815f 0x2912105c6450cdd 0x3d52150cee31dca))) (q (q (w 0xbfc3c8446f85f6 0x151e07e8b86898f 0x131a2a6c6e510e5 0x1f52263c0c10186) (w 0xcc4237443d887a 0x2a2c1cf85f28b0f 0x34142d1865510ae 0x1644363458f8f62)) (q (w 0xba40a645918bde 0x7cc14380bb1a1e 0x11142c8878f0bca 0x19540c088571516) (w 0x14fc320851d00da 0xf0c3d88d050b46 0x1b4436782a085d3 0x18f42228d0f0d1e))))))) (q (q (q (q (q (w 0x7bc2e8817b0522 0x14fc02f82b105d2 0x343d88d050b46 0x361e183c101f2) (w 0x163c00685830995 0x17c15886550f32 0x14fc320869100da 0x363d88d050b46)) (q (w 0x341400680090f31 0xac432a853f0b46 0x222c3d8806d00be 0x9dc036883b1e1e) (w 0x362a682fb00be 0xca419884971125 0x169c2a687b100be 0x21344b486c883df))) (q (q (w 0x195433385a7001a 0xa464ee8ca4801b 0x343d88d510dd1 0x169c3dc800d83de) (w 0x3246f2813a8543 0x246c04c800f028e 0x15cc215807518fe 0x122442d80fd078e)) (q (w 0x11bc0c38821083e 0x54c2d3800d13f2 0x1ec41b8824706e6 0x7bc150884d05f6) (w 0x17e02f806d0a9a 0x3600684890331 0x36006805f1125 0x35a02fc951104d)))) (q (q (q (w 0x1b7c120400d801a 0x2041b1814e80db 0x2d0452786fa8133 0x33e06781290132) (w 0x26409c80731681 0x21d4016887681af 0x240bb83f28273 0x135409240098a7e)) (q (w 0x53e195857e828f 0x21320bbc657150d 0xc5c426419992ba 0x24ac48683c683df) (w 0x29d442642a186be 0xc5e580895285d3 0x1b4c305867713d1 0x1a6c2a7819287e7))) (q (q (w 0xafa0c9c4311e6e 0x740c9861503ba 0x13dc377804314de 0x1daa021c4b9000e) (w 0x31bc5b941938a32 0xd5e28c835683bb 0x14d429b85071955 0xf1c27e8530883f)) (q (w 0x134420f84231956 0x11162a98454883f 0x125e19084f10a49 0x13343c2831b00f1) (w 0x1242fa40798786 0x18240398a7d012a 0x132e704884c8787 0x1b521a8c42906a1))))) (q (q (q (w 0x1caa29ac5e91ace 0x32b442645378a2e 0x15ce17d8a7e8a9f 0x2c61e2850d0161) (w 0x2bba144c2891099 0x1934250457f8c42 0x12b61b084ac8943 0xd1218ec6f90639)) (q (w 0x1de41bb8ca503ee 0x5bc426434585f2 0xaae155884c82df 0x2132167c2cf1099) (w 0xaa44264583919e 0xc5618a884c8553 0x2132156c2ad1099 0x32c42642a5854a))) (q (q (w 0x36e06d884c8197 0x2132073c0e71099 0x1944426458f8c96 0x167e327884c8b23) (w 0x21320b9c1731099 0xa1c4264285850a 0xc3e187884c850f 0x21320bac1751099)) (w 0x5fc426417b82f6 0x606149818082ff 0x2d1c9ef1099 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123703179010133),(3,66527433515093),(4,4990047236500454996156602895483013),(5,69823915677937673894011027),(6,2040039),(8,572025875844210733),(12,1148544910854865062),(16,1139516821349040314),(17,103366240837765),(20,12819292332),(21,9372085527155850346583),(22,16979255381),(23,118760477745285),(24,139102516093015),(25,1148557008100360373),(28,17114554581),(29,12953510009),(30,69521647351997886754103337),(33,20771641845888924028664703099580252182),(38,117661570228367),(41,140203236565127),(45,1139536064345866327),(46,79792683055667943508590596),(47,524930102672417253277450035241),(54,77078356174465470442488028),(55,68725852823612),(59,2361467000100808409132),(60,8080633277118218895492),(61,3173222820734921252885),(66,9076838540038198648975),(68,1108011415166705845),(69,113260906021007),(70,1139536064413335652),(71,69521425950599287018021011),(72,9150598488138068787264),(73,74357719601440902302318798),(75,923317647600320647),(76,1148539962515472529),(77,981899079788404872),(78,4503229787092090940668270696914985),(81,16980123688),(83,3837170492802037260324),(84,103366241058949),(85,16711950388),(86,8523260553794293334068),(87,2287643987311497232388),(88,9408947489558740271319),(89,127008962420909),(90,127008962699471),(91,8560329705974398378119),(92,38386567995586860485615652),(93,74357940935338842264133787),(101,10000425012),(102,118761551216787),(103,1148539962918068369),(105,9002970478057132163219),(107,77077212201577583012380817),(109,10000310324),(111,117110606307506),(112,959364587232329875),(114,378315014492176388),(115,117107988668468),(119,69825297080375),(131,14429642884),(133,141304223694912),(134,1040450275608510599),(146,1098999269854716051),(147,9150593984538441072661),(152,302088200883787143912926838834),(156,1139528367697559616),(161,1139531663346426001),(163,1099002018633785491),(167,1751935993403334700),(171,9076843046387410395302),(172,589330793846625478553500041397),(178,139104865656919),(180,2069055869756940962659333069717544),(183,95119098552372),(184,8781663611061588770958),(185,92919806599220),(186,125905424130100),(187,9187491979034535583942),(188,103366241132677),(189,125905692565556),(191,125905155432500),(192,774711505958502453),(194,118479379365666524575940649),(197,9445881510652964102334),(198,17113202740),(201,9408965512752537256086),(202,1148545463832027319),(203,3837386691972967055367),(204,140204712845364),(205,10847144912193109417993),(215,73753182891143743805882501),(218,1035927981732978822),(221,14315123785353289572356),(223,1148557009240973495),(225,140754602934455),(232,136904567431383),(238,140200686092474),(244,1787976884513071108),(245,1819489987813892140),(247,12953559092),(248,436884902009708561),(252,9445746395516713492679),(255,88859811125191751070040070),(257,851249055560015940),(259,792729751416569992),(260,9445881522747726225598),(261,1153058410315055285),(262,1108012517295775942),(263,1013430876934627473),(264,73752924623212613851259028),(265,14499433610549794291756),(267,14899970195),(268,8707894651364148945029),(269,138554371768461),(275,140752589619415),(277,123710025187532),(279,5963711797206095146526713565061124),(280,77078282337941882249027756),(281,16980123829),(282,130304812490874),(283,1436703261813415940),(285,468430989786751023),(286,126459139006569),(287,10256777048639016419346),(288,77380661434359821083853020),(289,1148557009711014095),(293,10402971780),(294,27203819665191654117556273),(296,1148557009711014109),(297,139103657795686),(299,633901773896676370963838394561),(300,127006546559159),(303,1148557008100040852),(304,120959232516244),(305,9003056068993060839629),(306,463926289976598566),(308,106114683756605),(310,12483698833),(320,4706091023448653364388929567383605),(321,9187491979584291397839),(322,12282388532),(323,12550823988),(324,12013690932),(327,7748474768760792842387),(328,37782916828106973918961700),(330,17531453724441157293981700),(332,139103053717710),(336,1153045214162231489),(338,103365100077108),(339,1108004270019068111),(340,1098981675118002228),(341,1098976176620339252),(342,9002857882567748780084),(343,2028401911310838193864330094723078),(345,9445746396616225120463),(346,28412966872745219692077060),(347,127008962437172),(353,9445872500154771898583),(354,74357129229051205103542439),(355,104465886920854),(356,116011228913830),(359,11610923060),(362,574473393843658247406673633301),(363,69827377619015),(364,74356280566225577106915463),(365,30829748429675369062522886),(366,1639370194458026028),(367,1139544860908855486),(370,14966907031),(372,118761551527988),(373,628949711360505988119847649435),(374,4649007398023202455628),(375,77380034168461628520775712),(385,534854476883333206077973372969),(386,563005484933062701),(387,17114587340),(388,1031430430359199892),(389,12953559214),(390,140203236532443),(391,12685107252),(392,12953510054),(393,139103322218702),(394,106115557072948),(395,140754603008193),(396,571992889958408224),(398,139102986444973),(400,69827377635407),(401,140202430939286),(402,134702926586022),(412,572025875709927444),(414,1432213955031851062),(416,106115690905654),(417,8449568142649289932933),(418,562985691106353184),(419,12953575596),(420,563009333223759925),(421,7121235915813681872988),(424,1139534415682797773),(425,1148541614736023735),(426,140203236507841),(427,1148531717184864401),(429,1148557009174143191),(431,1153045214363582677),(434,76774980764688875326193806),(444,119860794851527),(446,14497276040),(447,9445872500154906116311),(449,1819489987679658030),(450,139103724937380),(457,257522056647699677509469937670),(460,8043753310768690528389),(464,8412652158497456267406),(467,1099008066954502340),(471,999917878962151559),(477,1153045214564909261),(478,314474552673922236670552981580),(479,224306412503116),(481,1035937327514755217),(485,139103322169537),(486,16980025508),(487,309514329667076999896604573728),(488,140752589611221),(490,9445746396616359346385),(492,137454054760658),(495,9408884439714182652111),(496,9445872510600199282876),(497,454892702778335252),(499,1135037413527888044),(500,572025878663061551),(501,8707854109071898083473),(503,118210453495869),(505,5192928282312582728862953171296348),(508,454899300049502253),(510,292763115857379348),(511,38387453479846891496267846),(512,2515276312909971341079932716826660),(514,562985690569449504),(516,9933299847),(520,38388006931717495716503634),(522,1148536116372553878),(523,16711688380),(527,1153061707440652501),(528,12396648917279309037584),(534,16711950505),(535,609133602643964089856338354214),(537,314462765019928638537383469100),(539,563009333156831302),(540,15053106167432971141196),(542,1098998720098902164),(546,4021845122214286106644),(556,990910679573102740),(558,1099005318041018564),(560,34088551882774),(562,1148557008301646014),(563,15101239492),(567,4611978786491718869033),(568,114358941237381),(570,999917878962077846),(571,8523395679932775022742),(573,135802303979668),(575,8523368657785120546951),(576,136903963369685),(586,118210453495986),(587,572025878663102543),(589,562979093835259945),(590,52232909922324),(591,1139531663681945745),(592,8523427206229543993549),(593,999917878962176183),(594,1148544913942167758),(595,1139528367697477686),(596,454896551404675113),(597,139103590424753),(598,1153061708849963191),(602,123709756711093),(607,3542193746401240399948),(608,110016861721360227189096492),(609,7896071221203576725568),(610,138000857333908),(611,309510701745762383706624155669),(612,1013428677843796103),(613,123709488275508),(614,120410818969748),(616,1153045214162231501),(617,1139533865389334624),(620,15101075508),(621,1135035214705164388),(635,563003285574426692),(636,866596112242166784197556568142),(637,140204444524760),(639,314474552489441285133971152949),(640,123315045737117300424278060),(657,9445881507353757933740),(662,77380661308244735987212496),(665,114360820310158),(666,77380661420849021664755887),(667,1153061708849930412),(668,563000534983155748),(670,37782953708079374922121269),(672,1139537714687484116),(674,77078097838970447452364950),(675,118761685901510),(677,1099005318040944749),(678,2039872),(679,140754200223796),(680,77078356160943122526535734),(682,562985691240636436),(683,118780577708301172588511270),(684,772468305686171296656277982380905747113042722044642639876),(685,74357424381469331744276628),(686,562985691240636452),(687,73753072152125359902728340),(688,3689691127350883926025),(691,1062977070777794724),(693,1148524020469522608),(694,1153061709118496958),(696,32989308690452),(697,563000535318700052),(699,8322211925),(700,140204712960188),(701,1148555359436914863),(703,1130533264211607716),(704,468430990793383983),(705,1107989974219931700),(706,1148553160883421371),(707,4686035980413466746921),(710,1071984270166769830),(711,16980549684),(712,16443416628),(719,16443547700),(721,9076897063189559279668),(730,1787975784867209222),(734,563017030140936269),(735,69822218338743175975985174),(742,1153060609606852813),(743,50583239294995),(745,9371959417022582866041),(749,50583239565331),(750,1148544913942167745),(757,12148129956),(760,584377824726676274136057512110),(763,8781695140107338227888),(764,3099323250600973582342),(767,1013431976446304464),(768,1139547610023682263),(772,15436669071),(798,71335183677961896652873934),(812,563000536660934676),(820,1153061707440652495),(821,17114341428),(822,1153061707440685263),(825,68726725288027),(826,140754200363224),(831,9076811514592278274183),(833,4686036000755103023164),(835,119860794851473),(836,9408979005958091751510),(838,4685968447310448222249),(841,3136266277794537988117),(843,463926291520200745),(844,950360138837049492),(848,2028456387321843234921523932602389),(850,1148536114761842854),(853,999917327058567313),(854,1153060608667254972),(855,9408695258289840373905),(856,4686036000755103023157),(858,10134626445),(860,999899734268543126),(863,7121299000295003660429),(864,140203236565190),(869,73753035317191154599231637),(876,1153061708313116862),(877,15101255878),(881,140202833797265),(882,2040001),(887,53332153114644),(889,1031444175261311109),(890,9408947481311798935702),(898,378313914779222020),(899,15089999637986056552494),(900,216055242866692),(901,463901001746030614),(902,218254266122244),(903,414377898519330836),(904,213858904293420),(906,3318039),(907,17181941953),(908,81919790981188),(910,120960574783635),(912,1139547058119573556),(913,69827377356839),(914,463922444504784918),(915,140750441808037),(916,860288146155643045),(918,70126220505421030774784055),(919,140203236565158),(920,2361457992901419450412),(921,571992890495377430),(923,3252501),(924,67625804152854),(925,110016271425549869557055508),(926,3350805),(928,3252503),(929,12147933320),(930,1153060608666992819),(931,3350807),(932,140202632241302),(934,1153056207734816956),(935,3136216737647807332357),(936,3837386693622905561120),(937,9371508992729892266037),(938,68725651234869),(939,4612140932571314167849),(940,9371513496330056687701),(941,3318049),(942,71939646596769812619509897),(943,37782363340203724858834988),(944,4648867771589668995111),(945,3252517),(946,864790642713690166),(947,490947339595644932),(948,38083524775852071021019158),(951,3252519),(952,3285287),(953,210474894029341685010047090692),(954,14832804046),(955,216057927548972),(957,217707194990636),(958,1031444175731146949),(959,222105241501740),(960,224854020571180),(961,8560329707622524969126),(962,120410818642060),(963,486445391383273513),(964,1764713253186938012756388855562244),(965,4612122914324514005045),(966,309512818251485001538230124564),(969,101554380970547025157554192),(971,4575080794195117850661),(973,860244157368016937),(974,136904567431384),(979,9076811514592278274198),(980,113812205420694),(982,3219781),(983,68723436593188),(985,1139538264443338916),(987,1153061709319610551),(988,136904768676021),(989,140750441865268),(990,3285319),(991,3318087),(993,222657145061452),(994,633901773380113490954656653488),(995,104465886683271),(996,224307217989731),(998,121504558719084),(999,1148555359436914881),(1000,8486515701484524347494),(1001,1567320846489067599),(1003,3318097),(1004,628938829810491170219801157685),(1005,1099002018633785492),(1006,140754602811564),(1007,9408884439714115485872),(1008,563003285440143392),(1010,1108004270018969747),(1011,8781695141205171814550),(1012,114360954527880),(1013,3318111),(1014,9002984002601855197236),(1015,8781713156155114905767),(1016,8449622214436684669076),(1017,4538191810746502094868),(1018,4685936901221664596009),(1019,9799082121),(1020,1153060607526371541),(1023,486445391383175204),(1025,69521425955105635625517190),(1026,6715186856612164182057),(1027,314474553005986137548154847276),(1029,1824013929413140486),(1030,8486321998861926047785),(1031,140204712632503),(1033,3984965149812410720297),(1034,3837377668281373466665),(1035,125352446599209),(1036,18135842856281024290144260),(1037,7748434234164988919940),(1038,534854476883333206078308917289),(1039,9371981942711529709673),(1045,53332421566486),(1048,135255031472307),(1049,112711687086220),(1051,17114325164),(1054,17114456257),(1056,1040453574210543748),(1057,972859992817418385),(1058,51682885427219),(1059,17114521793),(1060,16949705685048860366105256507327447079),(1061,999899734134145166),(1068,2576175541549510750351607013744722),(1069,16711901399),(1070,122610378350624),(1108,119311306784854),(1126,1148557009174118615),(1129,69827377741886),(1130,51682885672982),(1131,563009333223923780),(1132,69825297276990),(1133,108313439240333),(1134,9445804950009323200717),(1136,1071984270166614182),(1137,1153061708313116883),(1138,571987392802971689),(1139,67624126308374),(1141,140204712845519),(1142,609136323133165828765366542398),(1143,9371810785588281720979),(1144,74357719601440902302277839),(1145,17114521813),(1146,12147925126),(1147,1237124),(1148,1099008066954502308),(1149,391843407506776071),(1151,14563606612),(1152,14563606624),(1153,9113790571682171748500),(1155,51682885673030),(1156,1153058410180837502),(1157,140754200207543),(1159,436900846203306001),(1160,14497013896),(1161,8302025743849005637831),(1162,19647295310230786880356356),(1163,14563410004),(1164,14563410006),(1165,114358941220999),(1166,1148539965200146604),(1167,8523368657784918950023),(1168,135255031472338),(1169,118209782268051),(1170,1824012829767278596),(1171,123709353541768),(1172,1153058408905801936),(1174,122106193677446371126640672),(1176,387322213545590788),(1177,1148544913472233662),(1178,9408884439714383716527),(1179,30240126828564),(1180,14295408692),(1181,9999908916),(1182,1116974629257904180),(1183,1153060608197492924),(1184,3320765255823988736044),(1185,140204712829133),(1187,1153058410180837559),(1188,16712114228),(1191,117110606307475),(1192,4685909879623900274705),(1194,1148522370866495638),(1196,1139538264174731440),(1197,1044962122311065775),(1199,73752592523266991143714902),(1200,563017027993190445),(1202,1153060607593390268),(1203,140754468577468),(1205,1220660),(1206,118761685704839),(1207,140200551833772),(1208,124807321936022),(1209,1153060607592603709),(1211,563016479982411861),(1212,69825498669118),(1214,1139534415481462938),(1217,46733808001044),(1220,1153060608667254963),(1221,4464575966839121977352),(1223,12282159236),(1224,468396903785209861),(1225,14967038078),(1226,454896551270359060),(1227,9002984003701568995476),(1228,32989040254996),(1230,117107988676740),(1231,14295408774),(1232,1148518522240204950),(1233,1071984268623085677),(1234,69827377725500),(1235,1153052362061488304),(1236,571992890495336480),(1237,571992890495352870),(1239,10000318596),(1240,1220742),(1241,572025878327337013),(1242,14496628869),(1243,76775054650753708889129102),(1245,633902377325937933076073472041),(1247,1139547610493419735),(1252,38387195238940657437827113),(1253,9445881522749001547998),(1254,9408965508355497320620),(1256,32946549349750620708782124),(1257,139100905971886),(1259,468400752277233669),(1260,32989040255012),(1261,3689754181594427990020),(1263,572010484829167686),(1264,16980336855),(1265,34088551882790),(1266,16980091054),(1267,15503990999),(1269,563007134804648013),(1270,130300651741276),(1272,140204243140801),(1274,3837377660034230853670),(1276,571992890495377446),(1277,69822679752751),(1281,123709689569486),(1282,17181450423),(1283,9445881521099734106327),(1284,77380034150470326601253037),(1285,1153052362061512877),(1286,9408974512256620175567),(1287,140204578291884),(1288,1108005919353659542),(1289,12953575613),(1292,69827377856604),(1294,4686035998007666155573),(1296,77380550686333686760472748),(1297,604184865318429912086008791125),(1298,16980025491),(1299,83017289097254),(1301,563017029335531597),(1303,71335183677954199131553924),(1305,945853788350218387),(1309,563017030140862524),(1310,125350030385157),(1311,9335151509363719110844),(1315,4058752127206357917734),(1316,563009333223923732),(1317,68726725247027),(1318,999899734134145169),(1319,12685058222),(1320,68725651431484),(1321,563003285440069692),(1322,990895283725566097),(1325,382843355278901268),(1326,1098977826827509908),(1327,140204712976565),(1330,69825297104947),(1332,1148553160883396798),(1337,30240126844950),(1339,122060489080982),(1343,563000534983155732),(1345,14295687315),(1348,118209782145156),(1351,9408965501208202059959),(1352,9933226007),(1356,463926292660953093),(1357,9003038032051945513128),(1359,1107994922022486151),(1367,1098997068482363525),(1372,1153045214564909263),(1374,1153045214162247887),(1375,1153045214162190541),(1378,14496743557),(1379,9003002018649834406021),(1389,126451958226985),(1391,9076843046387410083975),(1392,15101075639),(1395,1153061709118496990),(1396,124806717800596),(1397,118211795779765),(1398,391858251249369095),(1402,1148518522441531542),(1406,122058073038998),(1409,544992186539229222),(1410,140750441808044),(1416,14497013908),(1417,69827377872958),(1418,9445881518899099844780),(1420,17114259637),(1421,1153061707843354796),(1427,1148541614803321039),(1431,4612172464368527310884),(1432,3136320334185749331972),(1433,9076766473646993752159),(1435,31131979875570177766735876),(1438,4058752127208773836841),(1439,495452590638030889),(1440,140199880671404),(1441,968371786755506323),(1442,14429888659),(1443,490942942623146004),(1444,47832917008403),(1446,53332421550148),(1447,572010485097603104),(1449,140204712845502),(1450,1153061709319692478),(1451,9445881522747390746814),(1453,121502545199136),(1454,1148540514956067020),(1458,140204712845505),(1459,1026918033095172228),(1460,463926291654434857),(1461,14967038156),(1465,140200686092464),(1468,175375997321260),(1469,4648867771589467684908),(1470,4648867771589669011500),(1477,69827176046639),(1482,2361444477154332344336),(1487,1153061709319749815),(1489,1148557008100319422),(1491,3837386676580274069545),(1496,68725651152941),(1497,68725651284027),(1498,1004420927289540672),(1499,468430992672219143),(1501,77380661429843023692267622),(1504,3837386691975785865248),(1506,1153061709319692471),(1507,77379185420048368298098742),(1508,1135029716073300092),(1516,69825297129531),(1517,141295700901952),(1521,572024229395554336),(1523,572025876515348512),(1524,1004420926618452022),(1526,108312969494662),(1530,1148555359436914878),(1534,1148524020603781296),(1535,7121289985947379646558),(1537,572024229395554366),(1542,113811265822860),(1547,68725181653069),(1549,4021840617514677665836),(1552,68725584339004),(1557,140204712566957),(1560,292764215503298592),(1561,562985691509088288),(1562,9408947493957323702462),(1563,1148557008100057269),(1564,314465183056012789434441646124),(1567,16980353230),(1568,9335151509363249086651),(1574,3837314625581896466439),(1575,463926292258414633),(1576,73752887684684622807072900),(1578,572025878461554743),(1581,633902378211985201893505482950),(1583,1824027674583752780),(1584,1783495277937418316),(1586,70126220825214540153864254),(1587,1004420928631717972),(1588,140202162446514),(1590,563003284902903825),(1591,12953534641),(1595,9297978721614351212598),(1599,8523395679932774531204),(1600,69827377872990),(1601,140202162446517),(1602,990904630581035153),(1606,117110136520878),(1614,68726255427661),(1615,463906499438460975),(1616,292766964148076561),(1619,131407076188294),(1623,4021840609816753848364),(1625,1153060609606852828),(1626,16980123831),(1628,118761685704852),(1630,1044961021390258340),(1631,139104933036248),(1634,891803995751981191),(1635,118759403692165),(1637,80274080735364),(1639,140204444549336),(1640,609136020532996765652402487430),(1641,9187514495383337353363),(1642,80274080735366),(1647,136904567333047),(1648,14496727175),(1649,14497276052),(1650,17114341552),(1652,3689691126247949647876),(1655,936845491127328904),(1657,1148518522441482390),(1663,17114800357),(1664,10067517573),(1665,9076770979996407218326),(1669,563000535318634528),(1670,4575224926977527496773),(1677,1153061707239112879),(1685,1153061707440578750),(1689,140754602696873),(1694,571992890830938160),(1695,9076770979996205965462),(1698,436884902143926289),(1702,139104932921559),(1705,4686035998007800373303),(1706,16980304085),(1707,106115489988780),(1708,1130525566757953671),(1711,118209647952019),(1717,118757188100105),(1723,562985691106394148),(1724,112711754195080),(1726,140204712960181),(1727,2597141),(1728,103913848496181),(1729,1117020816129425449),(1736,140204712960220),(1739,136904768659639),(1741,8781713156154913759408),(1742,1031424932129833108),(1743,1035953266741813289),(1747,140199880695953),(1751,1040435979809603750),(1752,9408911461862038323398),(1754,1148545463832068262),(1758,139104060408001),(1766,118757189025927),(1768,9150593984538441072788),(1772,563000534513369133),(1773,563000534983090213),(1776,572010484829167638),(1780,1108003718115508390),(1783,9445881522748867059900),(1784,140204712976574),(1786,1148554810687914216),(1788,9261373532570748764310),(1789,631423777755100336306609701014),(1791,572025879535558743),(1799,563003285440184340),(1800,9150593984538441056279),(1802,140754200363221),(1809,116561924366501),(1812,16980222145),(1815,454893802491289620),(1816,1837521980522930254),(1819,968379483134885942),(1820,4464575992129231691817),(1824,463926290647785513),(1826,454892702778163205),(1831,33539064520742),(1841,47832447107091),(1844,14315123789751604518916),(1845,123709353427077),(1846,58337607564880934265954391),(1847,106115489956009),(1848,106115020169364),(1850,3209981195393813356548),(1851,9408852905719624155286),(1852,140752589668557),(1853,563017029805154349),(1858,140204712927415),(1859,1022438075987951764),(1860,53332622811168),(1879,999917878961668231),(1880,118211661512887),(1885,234199826416320516),(1886,1783478785128718412),(1889,572025878663061566),(1890,117661570228361),(1893,463904850171043881),(1899,4095636594410358423596),(1908,77078319190838247581622311),(1910,38387232159450402621153321),(1913,14429618312),(1914,1842007985816510510),(1917,38387232159441056772317225),(1919,3173087706696638316548),(1921,68726725238869),(1922,1004372540053184550),(1924,126457663250599),(1926,69827377856572),(1927,454896551270432809),(1929,14497259670),(1933,572024229798355023),(1936,3837377684775725506565),(1944,1819524072808636460),(1946,982955826473883111824445194263),(1947,563017029469773901),(1950,468412297619251205),(1952,554003234286264358),(1955,240189082819664412155060797484),(1959,468430992672546863),(1960,1148555359436857534),(1962,2398355985748178935849),(1964,945856537129287827),(1965,105014568083509),(1967,98531291680769657035685929),(1981,441403896880578610),(1991,563017030409134125),(1999,123709890969806),(2000,15101305038),(2009,9334872255943473397814),(2017,572024230267854903),(2020,906210193720700407676339077161),(2027,6752310062980900307046),(2044,1026941674272915508),(2055,382836208453361669),(2062,4612172457768839995430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21322d3ca4f1099 0x2c6442640238046 0x16c6575884c8b57 0x21322f9ca5d1099) (w 0x2bd442645f593a6 0x1906557884c8bfb 0x2132322cae91099 0x2a6c426464b968a)) (q (w 0x194661b884c8c9f 0x213232acc2b1099 0x320c4264671991a 0x1ade6af884c8d1f) (w 0x2132362c8f51099 0x367442646c79afa 0x11ee23d884c8d93 0x2132367cda71099))) (q (q (w 0x3ecc42646d1998e 0x1ba6679884c8dbf 0x213237dc7651099 0x97c42640338066) (w 0x1c4e5a0884c84bf 0x213238fce711099 0xf3442645eb8bd6 0x1cae512884c879b)) (q (w 0x21323a5ca5f1099 0xa4c01540df81be 0xa4e3a1884c8057 0x21323a1c7b91099) (w 0x8644264765929e 0x12d625a884c8433 0x21320acc1591099 0x2a442644c5898a)))) (q (q (q (w 0x226044884c8153 0x2132119c2331099 0xc2442646998d32 0x34e069884c8613) (w 0x21320bcc1791099 0x82c42640b38166 0x33e067884c8417 0x391206bc0d71099)) (q (w 0x2c21c8c3911306 0x1d240ee40b1890e 0x30c3a782a283bb 0x183c1ed85668e93) (w 0x269c1e343db8b86 0x169c52a87128c1f 0xa1c18782ac8e9f 0x19163228568861f))) (q (q (w 0x1c1a3b5c48d0fb5 0x2642d3470785ea 0x1434369409981ae 0x3c3206bc65d0d16) (w 0x57417f81c903f6 0x187c31782aa83f7 0x29245a3878c8da7 0xafc0cb89308ef3)) (q (w 0x1fda0cbc61b086a 0x1e3608e81210192 0x114422a83d30865 0x1c5e37c87168f1f) (w 0x1e723c8c6d30415 0x18b42af47998922 0x31423c8ce150f22 0x53c0dd47b1887e))))) (q (q (q (q (w 0x6ee061807b13b2 0x294a3dcc33100f5 0x12e42b982fb05aa 0x1f2e373820a85ab) (w 0x8b6114822d13c5 0x3823eac5791149 0x124c67040e18512 0x9fc07847db801e)) (q (w 0x2e9c4d582c10082 0x3b5c3a081910b36 0x22d2020c3310ef6 0xb623fdc2fb09aa) (w 0x18ac61a405180a2 0x107e375841e85b3 0x3032315c6eb1a55 0x3282410c6cf00e2))) (q (q (w 0x8b435e48278e0e 0x20d626f8c848d7b 0xf1a036c65300d9 0x178418686eb11ba) (w 0x7dc4ec483b8b42 0x20fe1f8850083ef 0x462426c2b702b1 0xeda427c0610202)) (q (w 0x195c24281770cfe 0x2e2c10f8f4082ef 0x341e281768cff 0xf162ec8b1282ef) (w 0x1994221810908f9 0x278c01f84608213 0x9dc6ec81ba807f 0x152a0ddc2fb0ae6)))) (q (q (q (w 0x354c2bb454b871a 0x1c6638c82ac90a3 0xbec1a4853d14a5 0x30c1c8453d8972) (w 0x89e38082268723 0x39d446a84ed0085 0x2592021c5770dde 0x101c47844d789ae)) (q (w 0x1db41978212880f 0x1405081ff08c2 0x197429b41ff84ee 0x14de19b86bc8427) (w 0xc842eb84f507fd 0xfce25783f28643 0x2d0a1ffc4b91491 0xcc435846bd8252))) (q (q (w 0x214e63b88628edb 0x2156450802d1159 0x219c431800110c9 0xf1c3798cbc90af) (w 0x1ea40458148919f 0x24e42418ce291a3 0x1bfe37f854e91bb 0xa920f1c1e31071)) (q (w 0xa1c63748df83de 0x188c31c82a891d3 0x9be13788388c47 0x13220bac1751071) (w 0x25ac67044c98202 0x23c43628ce291e3 0x23c60f780228d8b 0x23c6478864b001d)))))) (q (q (q (q (q (w 0x11f4312863b0551 0xd2c17884e708f6 0xc241c0447b934a 0x11ec25781ef1ff2) (w 0x45447880491126 0x19ac12386c5022e 0x25ac46f4117910e 0x15c08b81cf02b6)) (q (w 0x23741cf41179072 0x23e42b485c3004e 0x205c56d859f0a7e 0xa2415543098b2a) (w 0xc2441c439f8196 0x110c17586b68613 0x2b7c007866b0512 0x2b6c2cf853f0cc2))) (q (q (w 0x16541848025102e 0x1a4441c8887022e 0x5e618a8178822f 0x3bca175c4970865) (w 0x45e443811712d6 0x45e08b82331121 0x1c7a054c17f0151 0x1bfc447811712d6)) (q (w 0x6c0e34117910e 0xc2627b85768467 0x1fa43678cef0e25 0x14747088de08867) (w 0x11ee4648463088e 0x37c1438c6f17fd 0x231c33c811709de 0x1f6a24bc8c90e42)))) (q (q (q (w 0x3b0c48b44f788c6 0x13dc22382e91126 0xca40bc81170512 0xc44488d570702) (w 0x45c5b384f701be 0x5bc73740df854a 0x23a46ab44f7854a 0x37c2cf817b0552)) (q (w 0x374206fc4f7054a 0x118c06f876501e6 0x193c63740df822e 0x355c09184930b22) (w 0x37c0bc80a90046 0x8e27b811708c6 0x125c44e847b022d 0xaa2011c0231166))) (q (q (w 0x8a054c6210c6a 0x7bc26c866b082e 0x18e03188388047 0x20e2011c96b0045) (w 0x16cc41c40df9a66 0x5e62168838822f 0x122400680f719a5 0x219c25488ae83df)) (q (w 0x105e06c876a8553 0x20e2216c5c50c15 0x18c43e741df83be 0xd5223dc51307be) (w 0x1bb418b44978a2e 0x13de42489e289b3 0x17f2148c1630521 0x197450345138206))))) (q (q (q (q (w 0x93c3c045b38d0a 0x3bd41b98377065a 0xfec76b432d8632 0x29942fecfc307f7) (w 0x6c072464f8c2a 0x1184335c03f01cb 0xb3430f85f28d6f 0xa143e380470052)) (q (w 0xa436985828d8b 0x1b1400782cf004a 0x3ec14986991eb2 0x1f40a4402592d6) (w 0xb3e37b84d68527 0x135e4328031094d 0x4cc095826d0129 0x18403e884f0296))) (q (q (w 0x3f410b8d01001e 0x18403a8096812b 0x25e4f08515078e 0x4ec12580fd1a01) (w 0xf1c03a80971362 0x25604a89e10a2a 0x21b204bc0d9094e 0x25425384d7091e)) (q (w 0x25e03080971b9a 0x3c1ce814300b5 0x123c09284591086 0x135c32480d910da) (w 0x25404b8865094e 0x1bac296405b987e 0x197407e86f4812b 0x34e2c880d2812f)))) (q (q (q (w 0x12b2092c515075d 0x18bc16241338cbe 0x52e375866c8287 0xe62082c1051eb1) (w 0xf0425040e381c6 0x1b631f806c84db 0x23a162cf370aed 0x1bac291408f8886)) (q (w 0x2c632e80b08733 0x1fb21d7c59f0c89 0x25dc2bb44a18b22 0x12b650986be894f) (w 0x95a291c2230cfd 0x23bc51942578df2 0xc861d283208a5b 0x20e21d2c1610f11))) (q (q (w 0x5bc41c426784ce 0x160e2d7883882df 0x20e22d2c5a51071 0x9c441c45a98b52) (w 0x97612e883884e3 0x20e212dc25b1071 0x74c41c41d583aa 0x1a6034883883a7)) (q (w 0x20e2033c0671071 0x67441c417382e6 0x67e0cf8838833b 0x20e20d0c1a11071) (w 0x69441c41a7834e 0x75e0eb8838834b 0x20e20d1c1a31071 0x76441c41db83b6))))))) (q (q (q (q (q (q (w 0x7860f0883883b3 0x6ca0d8c1b70361 0x6dc0c141b3836e 0x6060db81808307) (w 0x102035c1b700d5 0x16dc52541b784fa 0x19161a3874c8b5f 0x15a42b182150301)) (q (w 0x85632f88928303 0x1c122b4c2f113b1 0x8e40d840a5814a 0x19fe01b89308cdb) (w 0xc2a34cc6530f95 0xd341638381033a 0x186c62646bf821e 0x37d21c9c29d0726))) (q (q (w 0x8a432746c58ca6 0x193e15e82c104fa 0x14ac1f8806f079d 0x19cc50c82ec80df) (w 0xf3e037852685db 0xcc47e18f8f0c9d 0x248c007464f8cf2 0x19946f4467380ce)) (q (w 0xf1c03f80548deb 0x42423e800f0882 0x3a02aca890cca 0xd842a2407f8346) (w 0x6c42d441098cc6 0x178431885890b26 0x13c4718447d95ce 0x21f22a2c52b0a52)))) (q (q (q (w 0x1c3a37fc00d0dca 0x58c71c84490896 0x112e13381e28893 0x1c16133825d03e5) (w 0x1eda38fc4b90691 0x121414147218dc2 0x1d360338e6a8507 0x3a066c0f50199)) (q (w 0x263a3b2c9110f8e 0x3647898123004e 0x23b23b5c48d08ce 0xb1c16683290c72) (w 0x198c0d285bf01d2 0x1e26031800e8b7f 0xc444247b79222 0x2b144b689ae8f8f))) (q (q (w 0x44416347cb9972 0x267422d47cf8346 0x167440e47db958e 0x4be097828e8fdb) (w 0xb1c31386cd0cdd 0x11e41db8f09153e 0x194c00681030946 0x45c667428f9a7e)) (q (w 0x37e37680de876f 0x265a23cccd11a05 0x18240a844a3873a 0xe742d8447588ea) (w 0x19be782809c8ca7 0x82e10589390f21 0x19d637881170ce9 0x1b3606d81730549))))) (q (q (q (q (w 0x340a23cc43b08f1 0x19ca022c0450092 0x18c4cf4049834a 0x1e4608e81210ce7) (w 0x47409080631361 0x26c40338122903b 0x20e640e80f911ee 0x6d60f181b503bd)) (q (w 0xb1c166872903c1 0xb1c0ce81f28e53 0x6764d0896f0516 0xc42364c1750d91) (w 0xcc43414849834a 0x327c27b82ae909f 0x3d5401f83711692 0x782157c32f04ee))) (q (q (w 0x27d227bc1a50b52 0x7449b48dd8b3a 0xbdc1d248df803e 0x15c21d2c9371332) (w 0xfd4234457185ee 0x180c36a43f588d6 0x283c4e644698bf6 0x6942d287828bf7)) (q (w 0x77e39481de8c07 0xf12362c1170d89 0x125c45843338666 0x2e521e2c8b710f2) (w 0x134a24bc1cb00b2 0x14d236ac8b50332 0x37bc35385f507ba 0x14d62c786850b8e)))) (q (q (q (w 0x22c476581bf10cd 0x35c5ab8ae70652 0x6fe34284d30a1a 0x1c842e682f10551) (w 0x1b540df83c712ce 0x22d426988eb0d0a 0x134e1588bc6837f 0x78a353c5e10b65)) (q (w 0x67c02381f302de 0xd565e48354833f 0x17043e28541127d 0x55a255c4ab0b42) (w 0x291a0abc5a90342 0x256471146d58322 0x18c438285630f66 0x170449f8cb305c6))) (q (q (w 0x2132171c5830c8e 0x2c9c50145638b82 0x25624380b1012a 0x1ca62c181750acd) (w 0x17843ef8a0b0461 0x5f41cd857e8463 0x10b46c1417d8ba2 0xe6e21185e70c1a)) (q (w 0x175407488e31ced 0x26ec36a82c10746 0x76a216c5030322 0x13c73b419f833e) (w 0x238c32d847d0b26 0x140c57386310bc2 0x10a42e5860a809f 0x13e02783ad078e)))))) (q (q (q (q (q (w 0x3c08880511ced 0x172c2f88d8302fa 0x23c31986350732 0x197c2818a8f1a36) (w 0xd3c31583c70852 0x1d343db405186a6 0x8aa047c48d019a 0x123415040cd86be)) (q (w 0x8ae033800e8223 0x11f6146835380c6 0x32e07a80cb0b45 0x15fe14286410f6d) (w 0x168c37480db00fd 0x70a03fc65f0196 0x1c44340db8a2e 0x130e26188748387))) (q (q (w 0x164e431800710c9 0x6ea2e5c32900f5 0x17aa0ddc53d0972 0x329c23945d182de) (w 0x1b5c36c86331ab2 0x2d6c4c444738cba 0x1b845d1895509ce 0x149c7848b328be3)) (q (w 0x1d1431284af0dea 0xdcc17886a90d5a 0x6742e485f10652 0x197437086850206) (w 0x1c443886111d6 0xbec25c83ce8be3 0x17c4305c891079f 0x16c41145f1831a)))) (q (q (q (w 0x1b840a988eb178a 0x20a4034891080b7 0x199c02d849309ae 0x50c634405b82a6) (w 0x1a46bc8d0100aa 0x1acc4178bc90786 0x156081819d04ce 0xb740b587631001)) (q (w 0x12e43a4853914a6 0x15417d871f0a7a 0x70c081819d03ea 0x54c02d818d10c2) (w 0x15e202ac0070be2 0x16e430823d101e 0x1fc06581130afd 0x1fe32f859f0d92))) (q (q (w 0x165402d82d51121 0x15411e886100fe 0x16e6bc83c680ab 0xf1c4b383270425) (w 0x1fe37088eb13c2 0x221a065c007110e 0x1a402d41138332 0x1e2408c414384e2)) (q (w 0x25ac47b864b02d7 0x1bc17886cd110e 0x182c44884b90a4e 0x50a037c0070196) (w 0x221c41288eb13c2 0x32e0378153000e 0x50e20a8323078d 0x1c02a81bb1121))))) (q (q (q (q (w 0xe3410140cb8196 0x160c0ba83af054a 0x80e0348ef2833b 0xb762db838d0e51) (w 0x221c4b582031049 0x1c03781530196 0xca410483c680df 0x1ec2e684cf0f66)) (q (w 0x16544ec899902b6 0x3644370802d0d0a 0x44c11e857905e2 0xb7422a402d805a) (w 0xb540ce80bf07fe 0x8f401688910972 0xb602a806f0b2a 0xf1a02ac72110c1))) (q (q (w 0x12647bd406f8a6a 0x67c11581e28197 0x25ac2f5830f04ba 0x5d42cf839f0b06) (w 0x21cc01688848227 0x2de419d402d9112 0x67e1288240833b 0x23ac2e483130d59)) (q (w 0xb9c4be42038dd6 0x80c2f483c703e6 0x11941ad88eb059e 0x25455c8f9e8407) (w 0x140c37584870162 0x66444840b1805a 0x1a2c22083d88333 0x179c1f9814a8413)))) (q (q (q (w 0x39e410483c70846 0x52e32e85030dd6 0xb400080b1110d 0x140c375819e805b) (w 0x174438940b18cba 0x37c0168884833f 0x8ae2e28a2e805b 0x90613b8dd90ef1)) (q (w 0x9463598bdb09a5 0xc4a0ecc18703b1 0x1f5444842cf91d6 0xb7617882fb0aee) (w 0xc4e1918357078d 0xcee1a285211bb1 0xad21a2c5b90691 0x6c13b86a10676))) (q (q (w 0x112a19dc5550aba 0x18e438c434982de 0x167c2b38565071a 0x294470743578b6e) (w 0x4443439f8972 0xd5e1788356875f 0xf7c1d68637012d 0xfce2a08d908787)) (q (w 0xf1c0a6817d0495 0x2f245fa8323141e 0x29cc4f180e90652 0x1bd2191c6b310de) (w 0x16ca20ac1a511c2 0x1784448844b8dc2 0x6ec4444465805a 0x6ec20a88608377)))))))) (q (q (q (q (q (q (q (w 0xb42d485e108ca 0x238435241bb88c6 0x2f6c3534415834a 0x21ca232c6b31102) (w 0x15dc44341bb8376 0xd4c38284f68933 0x1f9c6d780f506b2 0x17842d481a511c2)) (q (w 0x1e2c016886101eb 0x6ec24c82fb1112 0xf7c50141bb90e6 0x140c57386310462) (w 0xebc1acc30d0dd6 0x6ee01685a90376 0xf7e09180f306a5 0x1bb406b847b078d))) (q (q (w 0x1364016447b8bc2 0x167c51141bb8376 0xf1a267c53f02ea 0x23ac370853501ae) (w 0x1b2c18781f289a7 0x2cc0ba859f02ae 0x133a187c5a90a7e 0x196c62d44cf8b4a)) (q (w 0x178426988908acb 0x55c318857a8acf 0x145c0cf857f8cb6 0x188a2c1c02d0376) (w 0x36d46d881a10b4e 0x7822d9c5a90bc2 0x9762d4825d0342 0x6614281a50031)))) (q (q (q (w 0x10e73a882b0085 0xb40dd874b1121 0x6ec00c88608b73 0x28f40214019805a) (w 0x133c44383090dde 0x160c0dd80190972 0x6644485b9005a 0x17842d489a708f5)) (q (w 0x1ba021c26f0dda 0xc3a037c6eb0486 0xb8409f42438cb6 0xf9c2b6821b05ce) (w 0x282c11886050e0a 0x28341e38429134e 0xc34375806f0486 0xb432d85e10b52))) (q (q (w 0x1cd200cc0190376 0x6c06386b7029e 0xcec0b381ff00df 0x29cc4d88a90818f) (w 0x105209fc187034e 0x59e01685a90bc2 0x162c04580691af1 0xb640a181510e0a)) (q (w 0xca463383c30b0a 0x157435980fd0d6e 0x1784225889f0aaa 0x59c431865b0b52) (w 0xb4021801910ea 0x22e07a802c8087 0x146428882670c1d 0x1b846f889cb106e))))) (q (q (q (q (w 0x59e2d485e10cb6 0x31e2ae80c70aa9 0xb42b78167113e 0x218c0218895112e) (w 0x21d2021c0190116 0x10e00c804301be 0x2c6c2b287051411 0x178432d850b0b0a)) (q (w 0x22e375830d0b52 0x912021c02d0086 0x162c262808503aa 0x6841b1857b05b2) (w 0x196c0cf896b0bde 0x3dc09781f2810b 0x3c0b781570886 0x25ac36682a50c46))) (q (q (w 0x169c633857e825f 0x25ac2d983b3025e 0x1acc016865b0086 0xb9408e40198032) (w 0x124c4b580850b66 0xb402180190cce 0x1b5a00cc02d0116 0xca407483a31bf2)) (q (w 0x1974765870b1376 0x2162da88188087 0xbdc097c67d1475 0x1c343aa877a82af) (w 0x3aec70741678bb6 0x6ee0128be8834f 0x75613f84350c39 0x2620ffcac50ec9)))) (q (q (q (w 0x3cd210dc511025a 0x12dc1ca42438572 0x176c13d845307c6 0xe00180c1086a) (w 0x5840618f3d14b5 0xb86344889084f7 0x6456d8df11121 0x17a402581b285cb)) (q (w 0x18cc31d86dd0d4a 0x182404b404b8cba 0x40c0a881090096 0x1acc5a98bc910de) (w 0x64c09983c68097 0x1a14370872101f6 0x12c43288910cbe 0x642bb83290097))) (q (q (w 0x221c128885e812f 0x36c43741098aee 0x1c7c0ae876681b7 0x294422785390a7a) (w 0xbec25c8a7f0186 0x3a099c0970032 0x168449a8a0f02fa 0x22220becbf500a6)) (q (w 0x2246cf41338266 0x64c15b88168327 0x6320c9c0190cba 0x3d3c0ce41338266) (w 0x1a7c29c861102ba 0x185c14d8e0e831b 0x67459b8f4f0392 0x9ec0ab818d05fe)))))) (q (q (q (q (q (w 0x28120c6c4b90bb6 0x21ca0cec87d0dda 0x8c42f4195832a 0x946011887a8367) (w 0x1bb43dd40898112 0x217c5f489f084f7 0x5f215bc65d0d66 0x2ed40a1814d0252)) (q (w 0xadc359887b1c6e 0x50c28b89328287 0x73c112819a8287 0x6720bec16313ea) (w 0x6340be82b70286 0xcf43d187710652 0x25c00c86b30266 0x654423887c8287))) (q (q (w 0xadc0a185950b36 0x1bea0a1c1330032 0x5f635981b304f6 0x21f20a1c1330286) (w 0x71a056c03b015a 0x126c02c829b0ec2 0xf4c30a81550d46 0x16d41ca82c50fc2)) (q (w 0x12e437783090186 0x21820aac0070b3a 0x1eb43ad8155015a 0xcf43cf87a50f42) (w 0x221c003859b0b3a 0x25c00c86b30286 0x211c45140978266 0x1364458859b000e)))) (q (q (q (w 0x64099809710f2 0x24c43d58002812f 0xdc0e4815d029e 0x403c4c5870b0322) (w 0x2b65a988c28007 0x98c19185c30fdd 0x1cbc2d083c70c42 0xb6477480b500a6)) (q (w 0x2f2445e8a6917ea 0xc05685e11be2 0xac419480190d66 0x4ce32e8463012e) (w 0x27d41fc80c10529 0x4cc13b900f1c5e 0x30604b832b0032 0x2e8c475853516b9))) (q (q (w 0x2244099c65d0dc2 0xca417280c10287 0x5561e98cae8183 0x14f438f8a530936) (w 0x39a20c6c2fb04ee 0xbf46ed419b829e 0x6440e480150336 0x130452942639316)) (q (w 0x20fc295427b8972 0x9ec1b587e10a4e 0xcac0a787810ffa 0xc4a16cc4b9065e) (w 0x20b407e86cf1af2 0x73c02b8f5105cf 0x7c435186770402 0x98c16c82fd1cf6))))) (q (q (q (q (w 0x3040c684b90652 0x6404b832b065e 0x994790855884c7 0x2cfc627853b1606) (w 0x1402e430f8322 0x275c2a980c5039e 0x19641bb8a530d46 0x1639a871b0972)) (q (w 0x152479e81d50189 0xbb45a6867b093a 0x149c29583f11282 0x53c39a800506d6) (w 0x27ac25c832f0656 0x118c1318305000b 0xcbc060818d0972 0x17600c80970656))) (q (q (w 0x1acc446899317e9 0x167416c8e7b0cee 0x30425c805d0b36 0x17604b80190652) (w 0x66a001c59b0005 0xcbc1958777030a 0x99436388a48183 0x72400a80030182)) (q (w 0x22442cd898b0322 0xca4359857705c2 0xe02e80970032 0xcbc0c6800505b1) (w 0x1aba002c0070656 0x1b3c0e48713030e 0x7c435188290402 0x1c00281f505fa)))) (q (q (q (w 0x63425c805d0652 0x25c195832f0006 0x1cbc45240058032 0xafc1fa8187114e) (w 0x1ed439e80c50142 0x741e989db072a 0x308435186150c26 0xbf473d839f14a6)) (q (w 0x142cd859d05b2 0x17400184b9031a 0x25c00c832b065e 0x211c5aa88808007) (w 0x221c19486b317b6 0x17600180058aee 0x3062ed900f0cfd 0x71c3c5829b0481))) (q (q (w 0x126c14a8a730182 0x403c13b81570bb6 0x275c3b340c18972 0x12e432c8a530d46) (w 0x12e439d83fe829f 0x1d8c3ca8300830b 0x1d840e4816d82da 0x11520a7c14f05a6)) (q (w 0x2dea0cdcf3d13ae 0x185433e8553014e 0x12e434f8a530d46 0x12e422283fe839f) (w 0x9fc05082be83ab 0xc046bf80c48403 0x1d840e481d50402 0x3040a781cf05a6))))))) (q (q (q (q (q (q (w 0xcfa0a7c4b90336 0x294c35183d3046e 0x79c25c819b039f 0x305c27c41d583ca) (w 0x1eb43f583950772 0x235c19f879f0f4a 0x75411bc2051e06 0x7940f384b90336)) (q (w 0x57c2dd8b2e83ab 0x53e25c814f03aa 0x294c351801d0ecd 0x5b20afc4b9073e) (w 0x1d9c22a416d8b3a 0x292a0eac4b907fe 0x1dcc15f844f0ece 0x71c0ea82010cfe))) (q (q (w 0x30425c876102da 0x53c2ce815f05a6 0x7c00b81c682db 0x11540098232802f) (w 0x5b43988189002e 0x30425c815f05a6 0x73a009c14f0b3a 0x642ce84b90d66)) (q (w 0x118c25c86b3046e 0x7940f380190b3a 0xe7c00e8a52802f 0xffc00e88d6803f) (w 0x4c00b801f040a 0x643598463029e 0x17425c8003012e 0x2fd40ee887c8027)))) (q (q (q (w 0x3a460b852509ce 0x19dc47d82bf19d2 0xbc4731869b1496 0x1acc0af87610ece) (w 0x16742cd84b90652 0x1bbc184801d000e 0x185447d40178032 0xfd423582c50756)) (q (w 0x1eb43de81e9072a 0xcfc3cf87a30f42 0x7400b81e703ca 0x1bbc184859b0b3a) (w 0x4c44380070862 0x64359800300ba 0x2cf44584003812e 0x184436e8bf50baa))) (q (q (w 0x12f465740138cee 0x222202ec69f0d3a 0x3a1444840038006 0x22041358050812f) (w 0x1bac00c866710de 0x1784243847280a3 0x221c37585030db2 0xe19480030002)) (q (w 0x165400c835915b5 0x140c58a414f910e 0x620b6c6eb0cba 0x1f466a41c78096) (w 0x33c0a883131af2 0x6ec41180fd0d9e 0xbec01288671a8a 0x643598371038e))))) (q (q (q (q (w 0x36a03ec0070006 0x2f6c5aa86b317b6 0x1f443940cf8d66 0x3b2c056407d908e) (w 0xc4488df10266 0x10bc0d340db8032 0x66c4c58191006e 0x192c3fb41338972)) (q (w 0x2a20d3c82d05ce 0x4cc0d38bf512d6 0x351425c819b015e 0x36c17d82f10cba) (w 0x1f4001801906e2 0xe8c0748dfa8153 0x1b545d382c10baa 0x222206dc65d0322))) (q (q (w 0x2eea054c5170152 0x2f6c28b8ba301b6 0xa52099c0190d66 0x12e44f181570bb6) (w 0x71e011887c834f 0x69c0e3893310e5 0x36c1e284b90336 0x2a409980190d66)) (q (w 0xf1203ec00300fa 0x2a68078ecb034e 0x1f206dc84710f1 0x2e7c434407d8a2e) (w 0x22341c88b368267 0x12bc2ed813313ea 0x15e42e48ae70d5a 0xbcc17886850dc2)))) (q (q (q (w 0x4ce001801906e2 0x19520cdc36110dd 0x145c41b819b0266 0xd3c440413380fa) (w 0xd0408441cf90de 0x1f409981098d66 0x5141ee85328267 0x7b43a781d589ca)) (q (w 0x20dc4b5821b0132 0x219c6a281bb1046 0x1acc1b882fb004a 0x217a0ddc6910032) (w 0x1acc0eec34106c2 0x1f400181330376 0x175436a888c8267 0x1a1400c88cd15ce))) (q (q (w 0x7520ddc5170dc2 0x14c33641d58436 0x7543a741e58e5e 0xd8c4b588250132) (w 0x224417d8d45106e 0xc00c83710376 0x1f6099807d0a2e 0x2660df86e11169)) (q (w 0x21f203ec07d1111 0x6476588c316ca 0x272c1aa84648377 0x2f6c32e81bb0bc2) (w 0x175436a41bb8d66 0x8c448887d119a 0x19740dd85670032 0x8c43941bb8a2e)))))) (q (q (q (q (q (w 0x1acc0dd80a9037f 0x1f409980190006 0x84a03ec007110e 0xbf444888870dc2) (w 0x7d4003800306e2 0x42406740a980fa 0x4260038887019f 0x42425c82ff0a71)) (q (w 0x221a084c01902ba 0x6ca099c00701b6 0x221c09981090a26 0x1f40fa80a9000e) (w 0x1c0dd88868213 0x57613b849a8267 0x6ee34f82050d35 0x221c28b8bf5038d))) (q (q (w 0x19dc15d8191106e 0x12e40ae81bb0c2a 0x1f40fa80030266 0x42400c80070152) (w 0x1c054888701b6 0xf1c2438abc80fb 0x140c3758e790412 0x80c448407d80fa)) (q (w 0x1f40e140a985e2 0x1b642f0805080fb 0x140c3758ba302da 0xb3c573809480a3) (w 0x42628186eb0d0a 0x14608481cf00a1 0x64c2ca82d5102d 0x1f443082e51112)))) (q (q (q (w 0xfcc448416d8032 0x5b20c9c019102e 0xdc20b6c86106c2 0x1f42ce800305ba) (w 0x9443041bb8032 0x5b60b681bb0387 0x21840ca803b10f9 0xee00c859b0b2a)) (q (w 0x620b6c07d02da 0x28ac657419595b6 0x185430d81bb9496 0x61c0d882bb043a) (w 0x14e158872f00a6 0x14a0e7c8170031 0x224472784b905fa 0x73c3978579030e))) (q (q (w 0xc1b882f1032a 0x6403e88890b3a 0x2b6c03e405382da 0x1cbc40b41cf8032) (w 0x1f400189e3030e 0x7560e7816d0032 0x56443985c308f5 0x16742ca82510bc2)) (q (w 0x16bc15d41e78032 0x1cbc2cf8187074e 0xc2425c838d102e 0x7540f388870aee) (w 0xac44448053039e 0x6403e800302da 0x1f4000814e8007 0x30fc6c840038006))))) (q (q (q (q (w 0x554529405391d6 0x1f617d81570e3e 0x150c433805310de 0x2e8c42e8d90829f) (w 0x64003804a82ab 0x150c03e88888097 0x12a03ec24f0492 0x53c03e816d86c2)) (q (w 0x64001824f0492 0x21ba0a1c14300fb 0xd842a186b30dbe 0x1e4a0a1c07d0286) (w 0x1f5c3fe827b06de 0x12e45d9877f0e22 0x53c2d58866829f 0x924127807d0286))) (q (q (w 0x150c001801904aa 0x2cdc02c81ca80fb 0x30c14d85b5033a 0x2e543fe818504f6) (w 0x2ec42ed877b0e22 0x12e400c87550006 0x1a7c7a0819c80b3 0x15840e540c38972)) (q (w 0x383c515844f0536 0x15f47a085810c2e 0x88c10f84b90bb6 0x50c5fe887c8287) (w 0x87c11180c305e2 0xc12382b700b2 0xd8415b40598032 0x2240d9405980b2)))) (q (q (q (w 0x33c2a180590cba 0x1f435981dd00fa 0x100203ec07d01b6 0x205430c8279071e) (w 0x2182044c1631e1e 0x14f40e140c382da 0x93c1248255029e 0x1d5c22682a28287)) (q (w 0x22bc17d803d02c6 0x30c0a188670d1e 0xf603e80030032 0x1f629d84490c39) (w 0x1f40ce40c390d6 0x1c3c34a82970186 0x1640b18b2f0a72 0x36c0be84b90032))) (q (q (w 0x1c443803d019e 0x92a01ec01915b6 0x2140a68d01006a 0x5543bd8bc9105e) (w 0xcac1b6836901d2 0x1acc765870b0652 0xc127824904aa 0x230a01ac019201e)) (q (w 0x17d201ac03500a6 0x19742bc84d30bd2 0xd601a889100a7 0x38ba02cc5170085) (w 0x16445c80ad0b96 0x22f202cc019000e 0x16437088c31c82 0xd40cc80598032))))))))) (q (q (q (q (q (q (q (q (w 0x26640748126806b 0x1b1c17886670e16 0x155a03ec0190af2 0x177c7908809032e) (w 0x22946278b3f0a76 0x229c448819100fa 0x9241278099006a 0x6401e80030d66)) (q (w 0x140994035800e 0x2dea002c035007a 0x55c0d38221031a 0xd625c8bb1201e) (w 0x53c64e830f1119 0x12e45d882550492 0x1f635980190006 0x185430d827d0375))) (q (q (w 0x2dec5be812e810b 0x64411d80850576 0xc3a056c4b91762 0x8ec05680c3993a) (w 0x1acc01a807d038e 0x4a03ec0190006 0xcac1b4805d0a2e 0x21e4127865d0652)) (q (w 0x9f43af80848027 0x1b545d382bb07ee 0x93c11d81910026 0x211c11d80c310f2) (w 0x1403e88b11146 0xf400186b3000e 0x15a402940058032 0x15dc46188a70af2)))) (q (q (q (w 0x954124814e8027 0x407201ec4b91762 0xc2400b801d0ece 0x1200bc8870dde) (w 0x66c0254005832a 0x35c02a83c68097 0x12c2f086e111d6 0x12e0038887000a)) (q (w 0x3d542e3836f05dd 0x35c19484e7078e 0x23ac6f884d3119a 0x178432d82470dc2) (w 0x38bc1b4807a80a7 0x14c44840558952 0x6402580050006 0x23402a874a80a7))) (q (q (w 0x14c170889103ca 0x1c002856f0006 0x14e00c804b0562 0xca46f88bc90db1) (w 0x14c5ed8133110e 0x1c00285e10d66 0x12e00c80990096 0x1884345845d078d)) (q (w 0xf1c20c85f680a7 0x156273850d0a4a 0x14c1e385c51b35 0x24d45fa868b141e) (w 0x168405a8055056e 0x91c00285e10972 0xd840f240538006 0x12c0a1888700a6))))) (q (q (q (q (w 0x1400380190006 0x156423887a80a7 0xbc4439856b10c1 0x12e412380550eae) (w 0xc0258143110e 0x5f402980070032 0x12c00180190286 0x31405080ae80a7)) (q (w 0xdb41b7839f003e 0x327439b87d70842 0xf45d9877b0efe 0x12e45d882550492) (w 0x14c01a81bf003f 0x12c00180190d66 0x64c00240359112 0xf401d404b806a))) (q (q (w 0x6400180350b3a 0x8845be403b8096 0x79c00b405393c6 0x2ec401e815f00a6) (w 0x12c25c803b0562 0x7042ce80050d66 0x222400c8003006a 0x5e2a8886e800b)) (q (w 0x199c1cd8fa10129 0xc00c86eb048e 0x197400b80050732 0x19444484017800a) (w 0xd641ad84da806b 0x221c00280170bc2 0x22200bc0050002 0x218401a82490152)))) (q (q (q (w 0x140c00b80030032 0x25c2c94017800a 0x221a00bc005002e 0xd6002800100a2) (w 0x1f4445c82cf1b21 0x166c2ce81931186 0x1400c8035002e 0x364402c858e802f)) (q (w 0x5c00282cf0162 0x1b8c41740359122 0x95401a85e106b6 0xd600280030032) (w 0x7141ac80131171 0xd42ca859b0b3a 0xc00c8017000a 0x4e0028001110e))) (q (q (w 0x10c1948315070d 0x1bac0018247085a 0x140c0848881123a 0x5c0008013110e) (w 0x13a01ac019000a 0x7b437585e1061a 0x230c2cd80348077 0x424440891d0076)) (q (w 0xac400988870a06 0xc1238019002e 0x52a009c0050002 0x140098003048e) (w 0xe4428005075e 0x16a002c0fb0625 0xe4a009c82100ca 0x13b4487401782c6)))))) (q (q (q (q (q (w 0x1dec121882b0f86 0x31b417a832f03d6 0x101412a81f11a8a 0x1adc2ae401982a6) (w 0x23cc00140358aaa 0xf632684a28077 0x10e17d8d551169 0x12e56d826d102d)) (q (w 0xdcc1ba85231de9 0x462027c3fd1e62 0x24b461c40518206 0x1e5c4cc40538f86) (w 0x13dc4464055926e 0x2fc35c804f04ce 0x3f4273805115fa 0xe0a027c03b1126))) (q (q (w 0xcc41ba837313f6 0x28c439804f10c2 0x85c4488c5f06a6 0x151425784b9096e) (w 0xec44984e70a56 0x110c064810480b3 0x13e027835300b7 0x218413b8331047d)) (q (w 0x317c1df8741009e 0x224c278846318c2 0x9c404d404f8076 0x13c20e882500d2) (w 0x2d3c1e7889113c2 0x16428f85db0832 0x2502027c03b1126 0x4460b87550a6e)))) (q (q (q (w 0x1afc44888610cf2 0x13c439826f0146 0x2d3c27880590a3e 0xdda027c03b1126) (w 0x3a24029824d05f2 0x35e2029cbd90a52 0xf1c412806904e2 0x278402983ed0836)) (q (w 0x12e444880a310e6 0x2d3c02785290a4e 0x13e442803b1126 0x26a02cc03b1125) (w 0x27841388d790d0e 0x3c06a805080bb 0x1f3c165828d06a6 0x4a41a9407d8cca))) (q (q (w 0xcdc11686c2810b 0x216042814c8113 0x172046c3530231 0x2874412889100d2) (w 0x17601d889302a6 0x21cc081834d00f9 0x25e027805d012b 0x21cc25c80a31121)) (q (w 0x115446f87088133 0xfc11f807b0e7e 0xe0204dc5db04ee 0xd4c3828ef3026a) (w 0xca40a681290256 0x118c27380fd0136 0x28602e809910e6 0x9bc051834b1121))))) (q (q (q (q (w 0x25c43080990142 0xec449805d10e6 0x22402a404f809e 0x17629084b901de) (w 0x1b0a027c04f1109 0x26c204bc6bb0fe6 0x19940ef80510346 0x26c4221852c80a3)) (q (w 0x1441ae806306a6 0xec07e886100fa 0x1461b3804f0b2a 0x146028809510c1) (w 0x191c2e08a3f0f65 0x1f62ca823d1122 0x8a41ba8521012d 0x1f42b782db13f6))) (q (q (w 0x56c0fe82f105e6 0x1ec05c84af1332 0x28744fc803f0136 0x13c23180590662) (w 0x2342027c87300a2 0x9a404d407d8256 0x28c44884b9134a 0x118c02c804f04de)) (q (w 0x9bc134404f80a2 0x13e027888480a3 0x145409b8833078d 0xd7404086ab0292) (w 0x278408789e5064e 0x14cc28a884a8103 0x25608784270106 0x13c4290832d1c61)))) (q (q (q (w 0x321448d89b0812f 0x2041e380750856 0x14a03ac9e1012a 0x14e0a985290836) (w 0x25c02980751049 0x12c44488cb510e6 0xec44984af0972 0x14ac20e83be80a7)) (q (w 0x13ac2788153065a 0x1d427183c68103 0x149a03ac9e1012a 0x1d441281530102) (w 0xec4498a1d1122 0xfbc4d2407580a6 0x1d44398cb51122 0x2184029803b1126))) (q (q (w 0x2cc40984053809e 0xcd45f18ecb007e 0x9dc02a805d0d02 0x12dc25884b9201e) (w 0x139c53b405d91ca 0x24942294075878e 0x1ec46c83831c5e 0x403c19880971eaa)) (q (w 0x172040c4b711ca 0x204c445405d9c5e 0x11346de85b70b82 0x2244040887300ba) (w 0x224c23184af0972 0xfc48a405d8076 0x20647283311eaa 0xce41ff83d305d5))))))) (q (q (q (q (q (q (w 0x239422a845100aa 0x15680785db0102 0xf1c04ac12b0f51 0xc7c4f08e290042) (w 0xa6c24b81668043 0x269400880c1098e 0x15407e80211122 0x23942318329066a)) (q (w 0x1742ed808110e6 0x156807803b1126 0x56c44883851115 0x223449b82411c5e) (w 0x17402a8ecb00f6 0x14e027805308c6 0xd4c1be4055910a 0x45c6a6405d83de))) (q (q (w 0x88c76b407b911e 0x1b628b806c812f 0x156a04cc117137d 0x36407e845b0c3e) (w 0x26e21d84631152 0x38c31386bd001d 0x43422d8d3f1422 0x118c45480d901fa)) (q (w 0x26c050c6610876 0x12e444e84af0137 0x17203dc07b118e 0x1ee03d805d8912) (w 0xc0a04dc09b1139 0x120444240a38b32 0x26e25784b90136 0x2a62048d01001d)))) (q (q (q (w 0x2232056c4890f95 0x2c644780af801a 0x224a056c1030159 0x1bc40368947100a) (w 0x224424484af0c7e 0x1ec04d888f0162 0x26e12988b080f7 0x3061e38429157d)) (q (w 0x30e14186fd02ee 0x1fd443340c5890a 0x22dc24489470132 0x1bc4036800d0136) (w 0x1804060406d8c7e 0x1bc403684850506 0xaa2036c07b095e 0x6444fc88b709f6))) (q (q (w 0x22c417d80ad10ce 0x224402e8489001a 0x30a036c07b00da 0x1b60368485095e) (w 0x11043d3862907b1 0x14bc4898a030133 0x121c28286db01fa 0x30656f806a815b)) (q (w 0x12bc03d80ad1165 0xacc1e3406d80da 0x141437b83510586 0x12e4440407b890e) (w 0x30e43a80ad90f2 0x33e18e834705bd 0x12a206bc25b040d 0x33a06dc78712e6))))) (q (q (q (q (w 0x33e18e831f0c8a 0x4a438e84ad0275 0x19c08340d181a2 0x231c08580ce820b) (w 0x33e036887f095e 0x41609181050239 0x41434b80a11181 0x1164326838d1176)) (q (w 0x10ec45480d912be 0x22cc06784b9113a 0xf42050c4af08c6 0x121c11340cf8e02) (w 0x1b443f80a1020b 0x120433a80c28143 0x1b940368489095e 0x36c43d41098142))) (q (q (w 0x26fc4a385ad10be 0x1204061863f0216 0x1b9424484af0212 0x31403680a10dfe) (w 0x1dea036c4af0142 0x338a050c2f705fe 0x31607e81210ce6 0x151a01ec0dd0079)) (q (w 0xdfc03d40db875a 0x26d203dc4870dee 0x207407b810706a6 0x3de06c8ce281bb) (w 0x168412c895b0615 0x49400741078a7e 0x141419484748213 0x43e0fc86da8217)))) (q (q (q (w 0x1534449800d1019 0x161c461411780ba 0x4964d988908243 0x15cc093c0bf1621) (w 0x45c65f81251196 0x45e2a684890cae 0x216c24486fd021d 0x145c3cd8472821f)) (q (w 0x45c1db86e7001a 0x49643080af0912 0x40c4a38625051d 0x1b9c09284890cae) (w 0x1b6036888f022e 0x14fc0d285a50b15 0x4961858380822f 0x1364db840f0099))) (q (q (w 0x117c09d831b11b5 0x4ae094843f0e3a 0x19341ce89030011 0x60403c877c8013) (w 0x2629f864d0012 0xe04139807d18dd 0x1e61a680fb058e 0x250436e821d141d)) (q (w 0x1f632d83ed0bda 0x2dcc41e877504c1 0xb3423e81de825f 0x4c633185a9034a) (w 0x36407d8a830119 0x4d6270849e8267 0x107a042c0850235 0xf6c1154137891a)))))) (q (q (q (q (q (w 0x50e38082a08277 0x19344c781471085 0xf0420983a1005e 0x364233848d0bfe) (w 0x52e48588848293 0x53606c83df1039 0xd7c0668ab9078d 0x25ba066c48b09a2)) (q (w 0x53e31585e71416 0x3ae07580ed0bf1 0x223a076c7b1001d 0x23fc0a641558a9a) (w 0x2724449414d910a 0x57e0a6806d110e 0x2c20b3c7f51125 0x2182058c15502be))) (q (q (w 0x223c05886f10296 0x48446240b19122 0x5540b3888f001a 0x16b444541218d22) (w 0x2bc05188611b2e 0x2c4090854d05f6 0x28e0a688ff111e 0x28c35986e71211)) (q (w 0x221447f888f0c86 0x223c37e80cc8147 0x28e44280a31112 0x124437e83d51251) (w 0x124437e853109fa 0x15da057c6691f42 0x33fc44540b18a7a 0x221c3a98576819b)))) (q (q (q (w 0x55406680a300da 0x552066c889111e 0x28c06688890162 0x5e2058c06d110e) (w 0x554058888f0b0e 0x1b444380a30aee 0x222c0938994819b 0x224c06688610f3a)) (q (w 0x2c444781790922 0x28c2bb815505f6 0x2ba036c06d110e 0x2c403684910dfa) (w 0xfc16d406d911e 0x2be33181168147 0x2c603680531141 0x1dc46983fb1625))) (q (q (w 0x231401d88a6819b 0x22dc02988ac822f 0x48603680031142 0x49e432803b10e1) (w 0x52e37b854105c5 0x53603680531135 0x5560368053113d 0x57e17f85bb1e19)) (q (w 0x59e441803b10ed 0x5b6451803b116d 0x34f20bbc4d710dd 0xaf20bcc2f903ee) (w 0x9dc19a87af0cd6 0x6162eb850082fb 0x276401f87b901c9 0xbec19887330aaa))))) (q (q (q (q (w 0x2e2c39188dc831b 0x7920c9c67900da 0x1684211818b029e 0x230a0a7c6eb094a) (w 0x28c4fc409b8136 0xec45240a38662 0x180c431418b917e 0x139c63241959132)) (q (w 0xcc44fc8281030e 0x15602a806c832f 0x221c0ccc5771109 0x67600188548337) (w 0x221a0d1c7c7110d 0xc450405980b2 0x6ce25d8438834f 0x22244398ae110c1))) (q (q (w 0x223404588928377 0x1ffc4bc89d08117 0x33403b8f1b0d2e 0x58c0c9815f0f5e) (w 0xf5c00b40778cf2 0x1b42ce82910eae 0x3fc1da401785f6 0x2b9a066c40d0262)) (q (w 0x3ec098415f8462 0x44638081108327 0xb2a0e0c9e7110d 0x199408183291062) (w 0x70c358809a8387 0x21ac0c6809a8387 0x26e03681170386 0x70404d810510f9)))) (q (q (q (w 0x26d204dc889110e 0x57a0e0c98f00ce 0x1f6a0afc4230a0e 0x4c4164832501fe) (w 0xca42578861034a 0x123417d86b1134a 0x23c43740ff9112 0x26c018888901fe)) (q (w 0x64c42b408f80da 0x1b404d8463011e 0x12340e08130811f 0x44442f40ff9112) (w 0x24207fc88901fe 0x23c07f88571092 0x26c44484630cce 0x514042408f80da))) (q (q (w 0x139c1b280d9027a 0x22407482f10ff6 0x5a4399821d055e 0xd9c198876d117a) (w 0x1b401882b10d66 0x21604d8889091a 0x226246814310e5 0x2160478889010a)) (q (w 0x26c3b6802b1121 0x3d6c0ed402b8d66 0x9bc38087270712 0x2142d4802b0122) (w 0x22242318667011e 0x224a015c06d0136 0xac045408581ea 0x193420b402b9112)))))))) (q (q (q (q (q (q (q (w 0x20ea045c8890056 0x2ba047c6eb02be 0x150c42b8195019a 0x1ac444840af80da) (w 0xac05783310296 0x22c00188a108c6 0x1b404d88890002 0x4ec03381e2815f)) (q (w 0x9bc3808727160a 0x169404580af0122 0x222423186670056 0xae446806d0136) (w 0x22e3a688f70f21 0x47a04dc19310c9 0x2184024c1030092 0x120c21d810d133e))) (q (q (w 0x267c024409b8136 0x2182024c48308fe 0x16fc43040af810a 0x15bc01580af09de) (w 0x31c015409b8136 0x15bc0188891015f 0x16404d806d088e 0x39414f40c780da)) (q (w 0x36409a40cd853a 0x10ec23b40ff9052 0x3fc455411f8906 0x1b0c0a984e7023e) (w 0x87410f822906ea 0xfc06682f30146 0x118407481791356 0x9dc223856f0056)))) (q (q (q (w 0x1ac4063809b0662 0x26c06383310ade 0xfc2d4872c807f 0x15bc01580c70662) (w 0x164036403f8136 0x232c5ed83168137 0x26c018803f1102 0x1dbc11740a380da)) (q (w 0x6c15a40c78e6e 0x33613b829f053a 0x3af419f84bb0ea9 0x11845398225019a) (w 0x6c06387a101d6 0xac13b829d053e 0x31e01f88728037 0x3fe1c586ed1125))) (q (q (w 0x26c00d82f104de 0x28c2b78447007e 0x3d442f401b818e 0x26e01f801b1106) (w 0x2141378ce510e1 0x33200dc01b0136 0x14627788d300a2 0xfc22388731122)) (q (w 0xc42b7802b0036 0x16fc42f408580da 0x15bc015801b09de 0x6a04dc03f010a) (w 0x9bc2b7802b1cda 0xdec30640a38136 0x3b142078403048a 0x9742f281a10b1a))))) (q (q (q (q (w 0x16a423180a30616 0x21ba04dc09b04de 0x13bc042809b0b7e 0x6c2b7802b0062) (w 0x267c671408580da 0x268a04dc43b021a 0x1dd450c85e3080e 0x189c31c812b095e)) (q (w 0x10fc09480bd0c5e 0x19c1a9806911ee 0x36413785a90036 0x6c09f81e08037) (w 0x6e063826f0b52 0xa62051c4830189 0x4344cf845b054e 0x1924241843b0cc2))) (q (q (w 0x21401f888110ee 0x1c5c45540bd8036 0x21400d80bd0146 0x21dc024885e8037) (w 0x12442488648093 0x28c01f80850036 0x3bc40389068037 0xac2778dff00a2)) (q (w 0xfe33c85370022 0x1b433384931071 0x6c2b7802b0a3a 0x6c2b7802b009e) (w 0xc449401b80da 0x12650e88628057 0x13bc377869311a9 0x2bc43e408593be)))) (q (q (q (w 0x6cc1a240af8036 0x13b427487810f86 0xd4066832b03d6 0x327c19d83f905f6) (w 0x111c057887304ee 0xd603680311122 0x2224246841f1125 0x224a01ac035015f)) (q (w 0xd6443803501be 0xd601a813310c1 0xd44398d5310c1 0x13d427984be817b) (w 0x3c344d288d307ae 0x21cc223833105f6 0x224401a80bd10c2 0x218205ec06d0062))) (q (q (w 0x1234045405180a2 0x111c02888890117 0xc444880bd006a 0xd6443813300da) (w 0x1264398d530091 0x439982fb01d5 0x124444885710e6 0x6c01a802d1126)) (q (w 0x104401f404980da 0x144218800710c2 0x221201fc06d09de 0xfc028c8890002) (w 0xb4449819b0092 0xfe036801b006a 0x6c01a802d1125 0x214442401b80da)))))) (q (q (q (q (q (w 0x6c01f82b1006a 0x221c01a806d00a2 0xb624180f68037 0x13a01acd551121) (w 0xfe036801b0146 0x118c48c80dd0035 0x21d200dc03f0036 0x21d201fc86300be)) (q (w 0x53402988630fea 0x230a024c06d0036 0x6c3fa818d1aaa 0x21cc024886108c6) (w 0x3f43c6404f8136 0x6c0278053007e 0x2fc671404f80da 0x48421d87d91332))) (q (q (w 0x118c027812702ce 0x3432027c06d0076 0x1f2422987d30196 0x20471784350b9e) (w 0x225c3f1900f0b6a 0xbcc0218ef50ef6 0xcc40c6818f1eaa 0x5e44fc88e50fea)) (q (w 0x219c0b6887904ee 0x10e036801b08c6 0x27c00783b31989 0x3d541c18715047e) (w 0xcc407e8d01030e 0xfc13b89f911ca 0x2c4024886310ea 0x10c027848300a6)))) (q (q (q (w 0x1b401d84630036 0x11406c8dcc807f 0x10e332810308f2 0x284454180e3001d) (w 0x10ec69f804308fe 0x15401f86650206 0x120c02a403f9112 0xfc48c803f0087)) (q (w 0x121c671403f88c6 0x280c2974045807e 0x354264800e8093 0xfc24380450192) (w 0x21841d98196807f 0x16542318adb00b2 0x2b6a022c06d0036 0x6c036843b123e))) (q (q (w 0x1144d8404f8202 0x27e2022c03f19c6 0x218444280b9037a 0x118c022848300b2) (w 0x116036801b007e 0xe1422e805b17d9 0x2dc16a88910c8e 0x2b6c2ca88170a7e)) (q (w 0x146036801b110a 0x31fc31286f308b9 0x14444485051242 0x2d450883c70096) (w 0x6c01f8adb102e 0x114081866500da 0x22444f083c680a7 0x205c05a82d500a2))))) (q (q (q (q (w 0x120c48c888515b6 0x1654231804500a6 0x21cc036801b007e 0x116c6c083e0807f) (w 0x95a022c6490df2 0x11d431483470b92 0x151c28a8d3f06f2 0x1fe402284dd0532)) (q (w 0x10ec44886f90c92 0x3b2a022c03f01fa 0x55446188b50216 0x82028c0fd0036) (w 0x14407e8ecb0652 0x8601f801b008a 0xf2c010814d1161 0x8601f804500a2))) (q (q (w 0x120c24381551169 0x120c02a8918808b 0x86231802100a3 0xf1c50c83c9195d) (w 0x1e0428a850f0366 0x3c6c194833508ea 0x23940ae8ecb1c82 0x14e07e86790036)) (q (w 0x32bc3e6405b911a 0x1df41e4864d08ae 0x14542878b6b115e 0xca419a84750a0a) (w 0x23940ae8ecb1c82 0x16c21d80fd0036 0x17c06788b080bf 0x53202dc03f00b6)))) (q (q (q (w 0xf240c2405380a6 0x14145b58c81112e 0xcd423a878109ce 0x5747658e410652) (w 0x17e07e801b11ca 0x14c02f81051161 0x118c028803f00b6 0x3644cb40218042)) (q (w 0x143c090877d0c9a 0x118c23a85050a2a 0x121c241812080a3 0x3a4194818b00a2) (w 0x23143858ecb1c82 0x6c01d84630042 0x1aa010c86100da 0x38c3ba800f01a2))) (q (q (w 0x3f45088d3f0236 0x267c330801b007e 0x120c010843b021a 0x36c1e3405180aa) (w 0x14e07e86611422 0xeea028c0511111 0x121c28280530e02 0x8601f802100a2)) (q (w 0xa340ff8cb50089 0xfc1a68103092a 0x10c0ff40458042 0xd340818495051a) (w 0x6ba021c021007e 0x3c2db88af02b6 0x3c34787829d16d6 0x4941788afd0352))))))) (q (q (q (w 0x4840218c6f00f2 0xa2c49081ff0906 0x25c413a8627051a 0xc441a684951d62) (w 0x843328103008a 0x8601f84630036 0x12ac24187f90c79 0x2d429f86f90b82)) (q (w 0x604005877c8087 0x13c01e864d001e 0x2d429f85950906 0x1b40108adb102e) (w 0x1d42de403d8036 0x278c65783290792 0x90407e84c70a6e 0x12e40ab80111432))) (q (q (w 0x167408288890f16 0x10c4488679016a 0xfc2ca8adb102e 0xf4442846300b2) (w 0x46036801b0042 0x6ec51d82f104b1 0xf4442801110c2 0x16402188910cf2)) (w 0x842ca8adb102e 0x6c231803f06ce 0x1180da 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,123703179010133),(1,17114497145),(2,1148530067917693073),(3,66527433515093),(4,21194349789103728811353075073796605596601246195753),(5,69823915677937673894011027),(6,2040039),(8,1761333),(9,9408821359077393211444),(11,37782658497119402471104553),(12,309516445471715248288376889361),(13,434216),(15,309514329408709980228730363945),(17,1581108),(18,1499188),(20,12819292332),(21,14228111481),(22,1761493),(23,118760477745285),(24,139102516093015),(25,1148557008100360244),(26,14430150780),(28,17114554581),(29,17114521721),(32,172883549220833401560516293576421726847017),(36,8302034753247485034702),(37,8043739795566057300009),(38,9371954913422083604630),(44,8456708182),(46,16711868456),(49,9195020328),(51,9195003944),(52,9731907624),(54,983093),(55,207993573673893186987182170130),(59,314474552637028734227267887145),(60,12953551031),(61,16980386007),(62,42373828151970583349088097605146591276),(63,17114833111),(68,15101239360),(69,15101239336),(70,82473305391144),(71,1148545463832322273),(72,9150598488138068787264),(73,74357719601440902302318798),(74,113812205691030),(75,4095636594410358448172),(76,1013430327178879126),(78,4503229787092090940668270696914985),(80,1783494176009527342),(82,378347999841009668),(83,3837170492802037260324),(84,82473305391249),(85,16711950388),(86,9298167925025503092800),(87,14295220320),(89,127008962355252),(90,127008962699471),(93,74357940935338842264133787),(96,609136625549358398486132850729),(97,9298167936027263213632),(102,3468379745208492286005),(105,959370085729984564),(107,788209658779205672),(109,127008090284239),(110,14497275944),(112,959349193935314996),(114,378322711207911430),(115,117107988668468),(117,3210111804183201357847),(118,73752887684684618646208644),(122,140203236188200),(127,106115489988734),(131,127008962519223),(132,972895730904744068),(134,1040450275608510599),(135,16711950551),(136,15101239489),(137,15368355880),(139,1035897191648772182),(143,1040453574143418518),(151,1148535015921385620),(155,17114603733),(156,1139528367697559616),(163,1099002018633785491),(164,8301994214253030465681),(167,9408879935014976536617),(172,589330793846625478553500041268),(174,562980193548214313),(178,139104865656919),(181,675621317765005352),(183,95118829191208),(184,8781663611061588770958),(185,90718635196456),(186,125905154768936),(187,963870384137904182),(189,125905692565556),(190,38388006837117711668387861),(191,125905155432500),(193,1026915284114505769),(204,14228095063),(205,14363033724),(206,1139528367697019001),(207,140199409909800),(209,139102583201876),(210,127005875298344),(211,116556689252436),(216,819750800901324841),(217,1837537373954220110),(218,70126183859667699789512744),(219,172883549220833401560516280063423821479977),(223,524340),(232,136904567431383),(233,97317853143080),(235,128104178720808),(236,792723703497818151),(244,1787976884513071108),(245,1819489987813892140),(247,16711868563),(248,436884902009708561),(253,38388006927186405009727526),(261,9445854496201421529140),(262,1108012517295775942),(263,1013430876934627473),(264,73752924623212613851259028),(266,16577388670),(268,8707894651364148551732),(269,1148538311436017716),(282,130304812490874),(302,127005338173480),(303,1148557008099770420),(322,12282388532),(323,12550823988),(324,12013690932),(329,855768601663250567),(332,139103053717710),(338,103365100077108),(341,1098976176620339252),(342,9002857882567748780084),(363,69827377619015),(372,118761551527988),(387,17114587340),(392,12953510054),(396,571992889958408224),(400,572025879065714767),(409,572025879065534511),(417,8449568142649289932933),(420,1044930230432989224),(427,574473395282612384192801513524),(466,309511305987302251089151295506),(467,1099008066954502340),(478,314474552673922236670552981580),(486,16979886132),(492,137454054760658),(500,572025878663061551),(501,8707854109071898083473),(506,47834259382294),(509,4095636603756207259692),(514,562985690569449504),(516,9933299847),(537,1148532263920664628),(539,563009333156831302),(542,1098998720098902164),(558,1099005318041018564),(563,15101239492),(564,9408965512754282086577),(567,4611978786491718869033),(568,114358941237381),(588,14362312789),(592,972894631594008628),(594,1148544913942167758),(595,66526561099861),(596,454896551404675113),(602,123709756710964),(609,7896161332229927927872),(610,137999716352052),(613,123709488275508),(614,120410818969748),(619,1139528365683712054),(637,140204444524760),(639,314474552489441285133971152949),(665,114360820310158),(672,1139537714687484116),(677,1099005318040232005),(678,2039872),(679,140754200223796),(682,562985691240636436),(687,73753072152125359902728340),(689,76473339781261803480842292),(696,68723436593172),(699,8322211925),(707,4686035980413466746921),(712,16443416628),(719,16443547700),(721,9076897063189559279668),(723,12685000756),(724,15638257704),(725,17114259508),(728,118211795779636),(734,563017030140936269),(745,9371959417022582866041),(750,1148544913942167745),(761,1098976177224319028),(762,139100905914420),(765,9408911456361258533036),(766,2576168107864461350941290377101356),(805,14429610036),(807,38388006918205595376345110),(809,1031442526463107124),(810,140204712501300),(823,35893516918730857462395918892006711334),(824,117109935161396),(833,4686036000755103023164),(835,119860794851473),(838,4685968447310448222249),(844,140204444418100),(858,10134626445),(864,140203236565190),(866,140204444647464),(871,140199611998260),(872,118756987674676),(873,135800693096500),(877,15101255878),(887,53332153114644),(899,1842040971433844782),(901,463901001746030614),(902,218254266122244),(914,463922444504784918),(917,16979746868),(919,140203236565158),(924,67625804152854),(929,136904768675892),(931,3350807),(936,3837386693622905561120),(940,9371513496330056687701),(942,71939646596769812619509897),(948,38083524775852071021019158),(949,15101239479),(950,4686036000755102965813),(954,14832804046),(957,217707194990636),(958,1031444175731146949),(962,120410818642060),(967,2576135918400793430707230954848276),(972,16711983329),(974,136904567431384),(991,3318087),(1006,140754602811564),(1010,1108004270018969747),(1012,114360954527880),(1014,534854476883409767271974215721),(1016,8449622214436684669076),(1019,9799082121),(1025,69521425955105635625517190),(1029,1824013929413140486),(1035,125352446599209),(1037,7748434234164988919940),(1039,9371981942711529709673),(1043,123617277034373528068292625),(1045,53332421566486),(1050,959379433189441681),(1056,1040453574210543748),(1058,51682885427219),(1063,4686036000755103006775),(1064,4685909891720541642807),(1065,9298113876332685008950),(1067,7896161326732369723446),(1068,2576175541549510750351607013744722),(1127,8560320694376492990597),(1129,69827377741886),(1138,571987392802971689),(1139,67624126308374),(1147,1237124),(1148,1099008066954502308),(1149,391843407506776071),(1151,14563606612),(1152,14563606624),(1163,14563410004),(1171,123709353541768),(1180,14295408692),(1181,9999908916),(1182,1116974629257904180),(1184,3320765255823988736044),(1185,140204712829133),(1188,16712114228),(1192,4685909879623900274705),(1200,563017027993190445),(1205,1220660),(1223,12282159236),(1224,468396903785209861),(1234,69827377725500),(1236,571992890495336480),(1237,571992890495352870),(1259,468400752277233669),(1260,32989040255012),(1270,130300651741276),(1282,17181450423),(1288,1108005919353659542),(1292,69827377856604),(1296,77380550686333686760472748),(1299,83017289097254),(1301,563017029335531597),(1309,563017030140862524),(1317,68726725247027),(1318,999899734134145169),(1337,30240126844950),(1345,14295687315),(1356,463926292660953093),(1389,126451958226985),(1398,391858251249369095),(1417,69827377872958),(1460,463926291654434857),(1497,68725651284027),(1499,468430992672219143),(1504,3837386691975785865248),(1523,572025876515348512),(1537,572024229395554366),(1549,4021840617514677665836),(1560,292764215503298592),(1561,562985691509088288),(1568,9335151509363249086651),(1578,572025878461554743),(1590,563003284902903825),(1623,4021840609816753848364),(1637,80274080735364),(1647,136904567333047),(1648,14496727175),(1663,17114800357),(1669,563000535318634528),(1698,436884902143926289),(1705,4686035998007800373303),(1717,118757188100105),(1723,562985691106394148),(1724,112711754195080),(1791,572025879535558743),(1815,454893802491289620),(1850,3209981195393813356548),(1853,563017029805154349),(1859,1022438075987951764),(1879,999917878961668231),(1885,234199826416320516),(1889,572025878663061566),(1899,4095636594410358423596),(1910,38387232159450402621153321),(1917,38387232159441056772317225),(1919,3173087706696638316548),(1926,69827377856572),(1933,572024229798355023),(1955,240189082819664412155060797484),(1967,98531291680769657035685929),(1991,563017030409134125),(2000,15101305038),(2017,572024230267854903),(2020,906210193720700407676339077161),(2027,6752310062980900307046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x8622381a31121 0x222201ec06d0022 0xd0c007403f8222 0x1024037809f0fee) (w 0x276441488a502b6 0xbec2aa81f10952 0x111c008887701b2 0x11aa021c01b02ba)) (q (w 0x29cc05281b91ebe 0x5843df84ed0e16 0x35dc0f580cd01ca 0x57423782fb0aaa) (w 0x21cc00d827711f6 0x2184223803d0086 0x23dc01384668087 0x364246811d0246))) (q (q (w 0x10e0218889004f 0x221a022c17d0ae1 0xb5c27f404f8022 0x264415c882b08da) (w 0x21143bd83a50e1a 0x239476184ef008a 0x6c13b88fb02ba 0x1c2c17880ea80a3)) (q (w 0x177444680d9025e 0x222c22380110036 0x91c07f40539126 0x2843b481e913ae) (w 0x12a471780a705e2 0x57413b805302c6 0xd9c02780510036 0xf4021803f088e)))) (q (q (q (w 0x1c442403f90c2 0x1b401f8043809e 0xa404a81f2807f 0x14604184270a66) (w 0x14e2668835078d 0x1c40148293001d 0x2a0c096878500e6 0x293474382108053)) (q (w 0xfaa02ac51b0efa 0x137c21585c3072e 0x10f43be4005800a 0x10940a4405b8c9a) (w 0xbec0f8882480bf 0x1ae00d8889007a 0x152002c3610009 0xa6014864d0eea))) (q (q (w 0x20c3f484711995 0x2a0c014842700a2 0xa606c801101f6 0x102c20785330bf5) (w 0x1cbc36084270356 0xa2028c5e1094a 0x16035803f000a 0x1c00d80171115)) (q (w 0xf4002806d009e 0xdc412a8824800b 0x249c02382d10652 0x3c02f862d0c76) (w 0xe743be845b131e 0x119c26a8147087a 0xbec00d803f01b2 0x1934002848d007a))))) (q (q (q (q (w 0x1b424687ed1116 0x16002803d0036 0xc840fd84b31835 0x22340c38f0d134a) (w 0x1e4083831105e2 0x224c33c84ef0b7a 0xfc4398a050dda 0x142a1804f0036)) (q (w 0x224a00bc889007a 0x2814376888b00ee 0xfc158889110e6 0x6c036804f0062) (w 0x1600b8889000a 0x16002876b007d 0x1b200bc0110345 0x1b2002c0050086))) (q (q (w 0x2200bc447002e 0x28641f684af00a6 0x21cc6578ed705e2 0x1db40ae8045019a) (w 0x166c2ca801110c2 0xfa46ff8adb088e 0x36433c84ef0b7a 0x167400b8891009e)) (q (w 0x26036801b000a 0x198c07d804d0b11 0x234c2ea83290012 0x4435984ef1bfe) (w 0x2244027851d0b2a 0x1b456d853f002e 0x29ca004c0050036 0x2094028886101d6)))) (q (q (q (w 0x21cc0c382fb03e2 0x2444985dd0e5e 0x13c223801115b6 0x1b400280171122) (w 0x6c03688170036 0x161c0444009800a 0x224456d814f1126 0x6c0368005002e)) (q (w 0x205c00880091112 0x5e00d806d000a 0x16c017820f0181 0x36423384d5124e) (w 0x14fc22389170b2a 0x218407d8adb0cc6 0x6c0368005002e 0x1440b80091112))) (q (q (w 0x2222004c01b00da 0x129c33c8a2b077a 0x221444984310002 0x142cd819b110e) (w 0x1b400480030036 0x139c04e40058022 0xcc40c8866e8013 0xeb43f2800e8023)) (q (w 0x8200bc661021a 0x1bc4105401b806a 0x1422388ff111e 0x1bc4247820a8043) (w 0x167c0104029800a 0x6e448801b000a 0x3a010c0050225 0x139c1788eaf01a6)))))) (q (q (q (q (q (w 0x128449c88d3134a 0xbe002843b0906 0x3f4302811f1005 0x17542db855f1d5e) (w 0x2c4c50c802f09ce 0x194c49c859f11a6 0x6c21d84830942 0x1c0c4438331000a)) (q (w 0x6c34886b30a3a 0x132c458402f90e6 0xcc446984e7013a 0x5c3be4035800a) (w 0x10ec086800f0016 0x1432985b10906 0xd426588b28017 0x1400d84830016))) (q (q (w 0x21cc0178021110e 0x5e00280e08017 0xbe4398d530035 0x12bc4d282f105d1) (w 0x142400d84230a5e 0x24e43f884b5078e 0xbc4448005091a 0x2e00280230016)) (q (w 0x10cc017cd790d0d 0x23dc00b800f00c2 0xe449c86cf0026 0xe8c21b4013800a) (w 0x1b041838caf00fa 0xcbc63684a50166 0x12c17e82f50652 0x7c46a2815315b6)))) (q (q (q (w 0x118c00988250032 0x6c01188730072 0x16444980050a86 0x2c057800b0042) (w 0x17f462a400b911e 0xd633c831917ce 0x120c02d864b0211 0x221c49c85b10ca6)) (q (w 0x2c4304039800a 0x9600280248017 0x1bf4105400b8016 0x167c0028d531112) (w 0x14005801b0072 0x224a00dc00b091e 0x123c00d800b09f6 0x2c2a688610016))) (q (q (w 0x2862005c00b19be 0x19c0da401b86ae 0x244694039801e 0x3c6c02040098662) (w 0x19e434683331cf6 0x221425c80591766 0xf6446800b1122 0xd40ac852113d9)) (q (w 0x31547e189610baa 0x15bc00586790662 0x1d1c3e04035800a 0x9fc5db83a901e2) (w 0x26ac16085d70aea 0xcc40c8868d1df6 0x10662081f2807f 0x224401e803500b1))))) (q (q (q (q (w 0x2b6c01f8058806b 0x17042cf88f9007b 0x167c47c888d000a 0x2232021c0050b82) (w 0x17d4020403d807a 0xf42a085630bca 0xd42e0804302f6 0xd6002800b0b3e)) (q (w 0x144b5872b0151 0x223c01a8860807b 0x28ea01ac8870042 0x2c43a80c30036) (w 0x6e00286790a3a 0xd4020c005037d 0x10e011887e806b 0x118c0058d530335))) (q (q (w 0x19e42538858808b 0x5dc26b88530862 0x2c2a1804510c6 0x202c0f5404588c6) (w 0xbf457688e707ea 0x1a8c5258e750e72 0x1bbc2db801d0d36 0x166c1c688c5074e)) (q (w 0x22442188007089e 0x67445088710eb2 0x118c2cf8021008a 0x1401a800b0006) (w 0x5d400d401d911e 0x118c26185950272 0x21d42bb80031106 0x6e002800b0046)))) (q (q (q (w 0x113c50c854b10f9 0x130c2cf801b0b36 0x15dc21880031106 0x4e428e8875015a) (w 0x1400584630046 0x74021801d006a 0x14219401b800a 0xd60058884803b)) (q (w 0x33fc44988510a99 0x16b43a18887006a 0x6e43080050036 0x25ac67086d1001d) (w 0x141554043800a 0x11e00282ac808b 0x24e2025c0050549 0x14073404d800a))) (q (q (w 0x1460028288809f 0x1642029c0051291 0x142cf4055800a 0x17e002828480b7) (w 0x5fa035c005050d 0x1449d406d800a 0x1c6002893c80df 0x169a039c0050b45)) (q (w 0x142d54075800a 0x1e600285f280ef 0x195203ec0050c95 0x143384081800a) (w 0x216002854e8107 0x3aea044c0050d9d 0x140194095800a 0x26e002825e8067))))))) (q (q (q (q (q (q (w 0x25aa04ec0050799 0x1410c409f800a 0x28e00280aa8143 0x2ca052c0050989) (w 0x1436940a7800a 0x8e00280228153 0x5ba055c00502e5 0x1434c40ad800a)) (q (w 0x2c6002819e815f 0x86a059c0050691 0x1400f40b7800a 0x221c03d8888800b) (w 0x224400d80350aee 0x2e600d8888803f 0x121c231801100b1 0x43c447802310e6))) (q (q (w 0x26ac4b081b68023 0xcc434685d90bae 0x42e980910cf2 0x2460c886670006) (w 0x6c480879d111d 0x4400580230122 0xd400f80210172 0x221c03d88908023)) (q (w 0xbf41fd401b8aee 0x1a0c4698b1305ea 0x7346b582c0803f 0x7c1248189013e) (w 0x233a05ec33115b6 0x1414508884100da 0x2d42d0848701fa 0x121c05e80b58cc2)))) (q (q (q (w 0x4405c801b0042 0x2d408b40bd806a 0xd40008011017a 0x2d443e40bd8172) (w 0x2e40118011017a 0x2e401a8001110e 0x74405a88c0817b 0x27c47b881a816b)) (q (w 0x5c2060c62f0c5a 0x14242f180870762 0x17940d6875c810f 0x23dc06080750232) (w 0x11741f280a10282 0x16c7d083c70b86 0x1e6446085a10a7e 0x18a431683d9013e))) (q (q (w 0x23e411a80468143 0x28404380c100da 0x232433c805b0c5e 0x1e6446085a1011e) (w 0x2ec09e4047813e 0x24c2f281f300ea 0x14fc005805b1f42 0x542005c5a1014e)) (q (w 0x61c0d88239144e 0x834043858b081e 0x11c00585e30a12 0x2324198853f013e) (w 0x230401085a1011e 0xd400d80b50f32 0x21fc05e80b90022 0x2e401180bd0f32))))) (q (q (q (q (w 0x1ac0f9400b90c2 0x6e051888e8023 0x2272010c051001d 0x940054035834e) (w 0x27c055816a8017 0x11e07e809d00fa 0x146443802d1109 0x15402780ab0089)) (q (w 0x16e005888a809f 0x2882035c0471121 0x46405681d303ae 0xbc42ea80bf0096) (w 0x2c4c3818c030f1e 0x12e473d869b134a 0x1acc03586910cf2 0x2c02880fd0662))) (q (q (w 0xdc04a406b90c2 0x6244eb82c1039a 0x1400f8c030f1e 0x19e425c8e7b0d36) (w 0x2092002c03f0662 0x254444880fd007a 0x21840358051000a 0x181c0e98118800b)) (q (w 0xbc42ea80bf0096 0x2c4c60185b70f1e 0x12e473d869b134a 0x1acc44887030cf2) (w 0x1654023833100a2 0x1440b800501fa 0x223c44488610016 0x8c443802510e6)))) (q (q (q (w 0xf6443805d000b 0x26a4430810300e5 0x10c412825502a6 0x21cc24481ef013e) (w 0x1432b803d00a6 0x1644388890046 0x97405980110105 0x45400b40118b52)) (q (w 0x19c03180ed001e 0x3e02680550022 0x224423185770345 0xf601288608023) (w 0x66400281651121 0x354c01e403f800a 0x21cc023c0050087 0x1674261403f807e))) (q (q (w 0x12e005887b10fe 0xa2028c0790305 0x11c01f889100a6 0x10c0cc402990e6) (w 0xfc2a680050052 0x1ec002c8890046 0xfe2cd8eec8053 0x372021c0270009)) (q (w 0x221a023c005090e 0x221a014c8910052 0xdc77f405d808e 0x7340e489ab002a) (w 0x7c32782490312 0xa41988009002b 0x121c01e805b0b3a 0x52004c05d000a)))))) (q (q (q (q (q (w 0xd9c00283310122 0x16c02e859d0052 0x560218009112a 0x2400a802510ad) (w 0x2602180050a3a 0x230406d8fa10091 0x43c243809916d2 0x1b6c1d180fd0a0a)) (q (w 0x56023805b000a 0x40c012c09f0239 0x43c002848710da 0x244438005002a) (w 0x22c44240098082 0x5600480050002 0x5400dc01b0009 0x460088008802b))) (q (q (w 0x73402b89170235 0x25c074818900de 0x193c00f84f505ea 0xcc462a884f1f86) (w 0x14000851d007e 0x242ce86791f1e 0x245c012401f80b6 0x2400280010a3a)) (q (w 0x10c00f885701f6 0x4400284630a3a 0x12a000c009002a 0x5423180430046) (w 0x644780010012 0x1600580510089 0x600086670035 0x2604d8943060d)))) (q (q (q (w 0x4016804d115a 0x400488c88023 0x111c008803100e2 0x401580099122) (w 0x4403f88c88023 0x224400480350932 0x144401940098002 0x2043ee8299078e)) (q (w 0x162008c9430dc2 0x6e44780158002 0x12cc0d988271281 0x149c6858f46803f) (w 0x1d445e08c6d003e 0x54c2cb853b1866 0x35c35a8118803f 0x2c400f882500d2))) (q (q (w 0x2444980271112 0x165c0038035009a 0x2184000801b00b6 0x27c00b808c8013) (w 0x26004888e802f 0x1ca00dc4ed0e49 0x15402680fb042a 0x207c003401f8002)) (q (w 0x5400f80350006 0x400580090ade 0x1c03b88c8800f 0x224a003c0010012) (w 0x76415f40098002 0x294054827508d2 0x19c055804f0072 0x3e4079836301d2))))) (q (q (q (q (w 0x134058801711ee 0x2c0078002802b 0x2400180150017 0x3c005886a801f) (w 0x2e4478009000e 0x4462801f0005 0x69407d8fd6801f 0x1c000805f001e)) (q (w 0x3d4460400f8016 0x1c005800f1192 0x1b1400440078002 0x8c439800700a6) (w 0x240088890800f 0x221c01d888e8017 0x460098824801f 0x44003801910e5))) (q (q (w 0x3c44780070b3a 0x2214005888500b6 0x218401188890012 0x199c47f80ae8017) (w 0x2403b80090016 0x2e4428009026e 0x3e044802f0039 0x12008cc31000d)) (q (w 0x1c03280610042 0x4e223800a800b 0x4c0048003111d 0x1c00d8fc88007) (w 0x2a640f440018002 0x1c1c3bd88110002 0x7c420280111866 0x2c003857702a6)))) (q (q (w 0xc37380848003 0x2dc00740078012 0x27c0008825000a 0x14c443888900b6) (w 0x22340048003000e 0x21cc01e8003001a 0x405180028003 0x46)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h36 h44 h58 h59 h64 h76 h79 h92 h100 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u78 := (R (R (R Z3949 u14 14) u36 36) u100 100)
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3813,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1083 21),(R Z1983 u167 167),(R u120 Z2900 120)⟩,⟨⟨(R u79 Z334 79),Z4077,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u57 Z1254 57),Z2252,(R u57 Z3118 57)⟩,⟨(R u76 Z547 76),(R Z1521 u14 14),Z2413,(R u120 Z3310 120)⟩,⟨(R Z930 u81 81),(R (R Z1653 u80 80) u92 92),(R (R Z2619 u59 59) u179 179),Z3525⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3900,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1131 21),(R (R Z2034 u36 36) u56 56),(R u121 Z2931 121)⟩,⟨⟨(R u1 Z408 1),Z4123,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2304 101),(R (R Z3183 u58 58) u190 190)⟩,⟨(R (R (R u76 Z616 76) u80 80) u92 92),(R u78 Z1543 78),Z2439,Z3357⟩,⟨Z969,(R (R Z1761 u97 97) u100 100),(R u120 Z2674 120),Z3609⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4027,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1170 85),(R u121 Z2102 121),(R u121 Z2974 121)⟩,⟨⟨Z469,Z4151,Z469,Z469⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2353 u14 14),(R (R Z3235 u64 64) u191 191)⟩,⟨(R (R u78 Z723 78) u80 80),(R Z1578 u15 15),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3425⟩,⟨Z996,(R u101 Z1889 101),(R u120 Z2790 120),Z3651⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4053 u36 36) u100 100),(R u76 Z172 76),(R u76 Z172 76)⟩,(R u120 Z1217 120),Z2169,(R u121 Z3039 121)⟩,⟨(R u78 Z502 78),(R u85 Z1475 85),(R u78 Z2374 78),(R u120 Z3292 120)⟩,⟨Z897,(R u79 Z1598 79),Z2586,Z3489⟩,⟨(R Z1040 u92 92),(R u101 Z1936 101),(R u120 Z2837 120),Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3820,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1103 85),(R u101 Z1988 101),(R u120 Z2908 120)⟩,⟨⟨(R u79 Z346 79),(R (R Z4105 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u121 Z1271 121),(R u76 Z2259 76),(R u121 Z3138 121)⟩,⟨Z554,Z1527,(R u79 Z2417 79),Z3319⟩,⟨Z941,(R (R Z1657 u80 80) u92 92),Z2641,Z3553⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3908,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1142 21),(R u120 Z2051 120),(R u121 Z2935 121)⟩,⟨⟨(R u1 Z420 1),Z4130,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1337 u92 92),(R u101 Z2320 101),Z3206⟩,⟨(R u79 (R u78 Z645 78) 79),Z1553,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3376⟩,⟨Z979,(R (R Z1787 u33 33) u36 36),(R u120 Z2680 120),Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4034,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1187,Z2122,(R u121 Z2978 121)⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z4166,(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,(R Z1389 u92 92),(R u78 Z2359 78),Z3241⟩,⟨(R (R u79 Z771 79) u80 80),Z1583,Z2547,Z3441⟩,⟨(R (R Z1011 u28 28) u148 148),Z1905,(R u120 Z2794 120),Z3666⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4057,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1222,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3090⟩,⟨Z512,(R u85 Z1488 85),Z2383,Z3296⟩,⟨Z903,Z1608,Z2591,Z3496⟩,⟨(R u21 Z1050 21),(R u101 Z1941 101),(R u120 Z2841 120),Z3754⟩⟩⟩,⟨⟨⟨⟨Z35,Z3825,Z35,Z35⟩,(R u85 Z1107 85),(R u101 Z1998 101),(R u57 Z2923 57)⟩,⟨⟨(R Z376 u136 136),(R (R Z4112 u36 36) u100 100),(R Z376 u136 136),(R Z376 u136 136)⟩,(R Z1282 u81 81),(R u76 Z2268 76),Z3158⟩,⟨Z558,Z1533,(R u79 Z2424 79),Z3323⟩,⟨Z945,Z1732,Z2645,Z3598⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3917,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1156 85),(R u57 Z2067 57),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z440 65),Z4134,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1341,Z2330,Z3210⟩,⟨(R u79 Z660 79),Z1560,(R Z2484 u80 80),Z3385⟩,⟨(R Z983 u81 81),Z1810,Z2688,Z3637⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4040,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1194,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2982 121)⟩,⟨(R u78 Z492 78),Z1393,Z2366,Z3252⟩,⟨(R (R u79 Z775 79) u80 80),(R u79 Z1587 79),Z2557,Z3449⟩,⟨Z1021,(R u37 Z1910 37),Z2798,Z3690⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4064,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u120 Z1227 120),Z2214,(R Z3102 u92 92)⟩,⟨(R (R Z534 u12 12) u15 15),Z1500,Z2390,(R u120 Z3301 120)⟩,⟨Z922,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2600,Z3503⟩,⟨(R u85 Z1066 85),(R u37 Z1960 37),(R Z2858 u117 117),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1111 85),Z2011,(R u57 Z2927 57)⟩,⟨⟨(R Z403 u80 80),Z4116,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1296,(R u37 Z2281 37),Z3178⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z1539,(R u79 Z2428 79),Z3328⟩,⟨(R Z959 u17 17),Z1756,Z2651,Z3603⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4022 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1166 85),(R u57 Z2080 57),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z449 65),Z4141,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1358,Z2341,Z3231⟩,⟨(R (R u78 Z718 78) u80 80),(R Z1574 u15 15),Z2488,Z3417⟩,⟨Z990,(R u37 Z1873 37),Z2770,Z3644⟩⟩,⟨⟨⟨Z147,Z4047,Z147,Z147⟩,Z1213,Z2165,(R u121 Z3029 121)⟩,⟨(R u78 (R u76 Z498 76) 78),(R u21 Z1458 21),(R u78 Z2370 78),Z3261⟩,⟨(R (R (R Z800 u12 12) u14 14) u15 15),Z1592,(R (R Z2565 u58 58) u178 178),Z3472⟩,⟨(R Z1036 u92 92),(R u37 Z1914 37),Z2824,Z3696⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4070,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1242 57),Z2220,(R u57 Z3106 57)⟩,⟨(R u79 (R u76 Z543 76) 79),Z1511,(R Z2408 u15 15),(R u120 Z3305 120)⟩,⟨Z926,Z1634,Z2613,Z3519⟩,⟨(R u21 Z1078 21),(R u37 Z1971 37),(R u120 Z2890 120),Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3814,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1084 21),(R u101 Z1985 101),(R u120 Z2903 120)⟩,⟨⟨(R u79 Z335 79),Z4078,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1256 u17 17),(R u76 Z2253 76),(R Z3129 u53 53)⟩,⟨(R u76 Z548 76),(R Z1524 u14 14),Z2414,Z3313⟩,⟨(R Z932 u81 81),(R Z1654 u92 92),Z2630,Z3545⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3902,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1133 21),(R u120 Z2045 120),(R u121 Z2932 121)⟩,⟨⟨(R u1 Z414 1),Z4124,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2310 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z1544,Z2444,Z3359⟩,⟨Z970,Z1765,Z2675,Z3610⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4031,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1171 85),(R u121 Z2106 121),(R u121 Z2975 121)⟩,⟨⟨Z479,Z4152,Z479,Z479⟩,Z1378,(R Z2354 u14 14),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z761 79),(R Z1579 u15 15),Z2541,Z3427⟩,⟨Z1001,(R u101 Z1891 101),(R u120 Z2791 120),Z3661⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4054,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u120 Z1218 120),Z2170,(R u121 Z3040 121)⟩,⟨(R u78 Z503 78),(R u85 Z1482 85),(R u78 Z2375 78),Z3293⟩,⟨Z898,(R u79 Z1599 79),Z2588,Z3491⟩,⟨(R Z1041 u92 92),(R u101 Z1937 101),(R u120 Z2838 120),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3821,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1104 85),(R u101 Z1995 101),(R u120 Z2909 120)⟩,⟨⟨(R Z349 u69 69),(R (R Z4106 u36 36) u100 100),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1274 121),Z2261,(R u121 Z3143 121)⟩,⟨(R u79 Z555 79),(R u78 Z1529 78),(R u79 Z2418 79),Z3320⟩,⟨Z942,(R (R Z1658 u80 80) u92 92),Z2642,Z3557⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3910,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1143 21),(R u120 Z2053 120),(R u121 Z2936 121)⟩,⟨⟨(R Z429 u137 137),Z4131,(R Z429 u137 137),(R Z429 u137 137)⟩,(R Z1338 u92 92),(R u101 Z2322 101),Z3207⟩,⟨(R u79 (R u78 Z647 78) 79),Z1554,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3380⟩,⟨Z980,(R (R Z1788 u33 33) u36 36),Z2682,Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4035,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1188,Z2126,(R u121 Z2979 121)⟩,⟨⟨(R u76 Z488 76),Z4167,(R u76 Z488 76),(R u76 Z488 76)⟩,(R Z1390 u92 92),Z2361,Z3242⟩,⟨(R (R u79 Z772 79) u80 80),Z1584,Z2548,Z3443⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1906 37),(R u120 Z2795 120),Z3668⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4058,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u120 Z1223 120),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3099⟩,⟨Z528,(R u85 Z1490 85),Z2385,(R u120 Z3298 120)⟩,⟨(R Z906 u17 17),Z1609,Z2592,Z3498⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1957,(R u120 Z2842 120),Z3755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1108 85),(R u101 Z1999 101),(R u57 Z2924 57)⟩,⟨⟨(R Z377 u136 136),(R (R Z4113 u36 36) u100 100),(R Z377 u136 136),(R Z377 u136 136)⟩,Z1288,(R Z2270 u100 100),Z3166⟩,⟨(R u76 Z595 76),(R u78 Z1536 78),Z2425,Z3325⟩,⟨Z946,(R (R Z1734 u33 33) u36 36),Z2646,Z3599⟩⟩,⟨⟨⟨Z87,Z4017,Z87,Z87⟩,(R u85 Z1157 85),(R u57 Z2070 57),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z441 65),Z4138,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1352,Z2332,Z3211⟩,⟨(R u78 Z702 78),Z1562,(R Z2485 u80 80),Z3390⟩,⟨(R Z985 u81 81),Z1811,(R u120 Z2691 120),Z3639⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4041,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1196,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3026 121)⟩,⟨Z495,(R u21 Z1449 21),Z2367,Z3258⟩,⟨Z797,Z1588,Z2560,Z3469⟩,⟨Z1027,(R u37 Z1911 37),(R Z2804 u117 117),Z3691⟩⟩,⟨⟨⟨(R u78 Z287 78),(R (R Z4067 u36 36) u100 100),(R u78 Z287 78),(R u78 Z287 78)⟩,(R u120 Z1228 120),Z2217,(R Z3103 u92 92)⟩,⟨(R u79 (R u76 Z539 76) 79),Z1501,Z2394,Z3302⟩,⟨Z923,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2604,Z3505⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1961 37),(R u120 Z2887 120),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3870,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1112 85),Z2020,(R u57 Z2928 57)⟩,⟨⟨(R Z404 u80 80),Z4117,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1305,(R u37 Z2284 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R u76 Z613 76) u80 80),(R u78 Z1540 78),Z2429,Z3351⟩,⟨(R Z962 u17 17),Z1757,Z2656,Z3604⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4024,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1167 85),(R u121 Z2093 121),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z450 65),Z4145,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2343,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R u78 Z719 78) u80 80),Z1575,(R u57 Z2490 57),Z3418⟩,⟨Z992,(R u37 Z1875 37),Z2771,Z3645⟩⟩,⟨⟨⟨Z153,Z4048,Z153,Z153⟩,Z1214,Z2166,(R u121 Z3036 121)⟩,⟨(R u76 Z499 76),(R u21 Z1461 21),(R u78 Z2371 78),Z3262⟩,⟨Z883,(R u79 Z1595 79),(R (R Z2566 u58 58) u178 178),Z3473⟩,⟨(R Z1037 u92 92),(R u101 Z1932 101),(R (R Z2827 u53 53) u56 56),Z3742⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u15 15),Z4071,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u57 Z1245 57),Z2221,(R u57 Z3111 57)⟩,⟨(R u79 (R u76 Z544 76) 79),Z1513,Z2409,Z3306⟩,⟨Z927,Z1636,(R (R Z2615 u59 59) u179 179),Z3521⟩,⟨(R u21 Z1080 21),(R u37 Z1972 37),(R u120 Z2892 120),Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3816,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1085 21),(R u101 Z1986 101),(R u120 Z2906 120)⟩,⟨⟨(R u79 Z343 79),(R (R Z4103 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u121 Z1265 121),Z2255,(R u121 Z3132 121)⟩,⟨(R u79 Z550 79),(R Z1525 u14 14),(R u79 Z2415 79),Z3317⟩,⟨(R Z934 u81 81),(R (R Z1655 u80 80) u92 92),Z2636,Z3547⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3906 u36 36) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1140 21),Z2046,(R u121 Z2933 121)⟩,⟨⟨(R u1 Z415 1),Z4125,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1335 u92 92),(R u101 Z2316 101),Z3204⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u78 Z1545 78),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3372⟩,⟨Z971,Z1782,Z2677,Z3611⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4032,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1180,(R Z2112 u97 97),(R u121 Z2976 121)⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4153,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,Z1381,Z2356,(R (R Z3237 u59 59) u191 191)⟩,⟨(R u79 Z764 79),Z1580,Z2544,Z3428⟩,⟨Z1002,(R u101 Z1895 101),(R u120 Z2792 120),Z3663⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4055,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1219,Z2188,(R u121 Z3041 121)⟩,⟨(R u78 Z504 78),(R u85 Z1484 85),Z2376,Z3294⟩,⟨Z899,Z1601,Z2589,Z3493⟩,⟨(R u21 Z1044 21),(R u101 Z1938 101),(R u120 Z2839 120),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1105 85),(R u101 Z1996 101),(R u120 Z2910 120)⟩,⟨⟨Z370,(R (R Z4107 u36 36) u100 100),Z370,Z370⟩,(R u121 Z1277 121),(R u76 Z2262 76),(R u121 Z3144 121)⟩,⟨(R u79 Z556 79),Z1530,Z2420,Z3321⟩,⟨Z943,Z1712,Z2643,Z3560⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3911,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1144 21),(R u120 Z2057 120),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z434 65),Z4132,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1339,Z2325,Z3208⟩,⟨(R u79 (R u78 Z648 78) 79),Z1557,Z2482,Z3382⟩,⟨Z981,Z1808,(R u120 Z2684 120),Z3633⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4038 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1190,Z2135,(R u121 Z2980 121)⟩,⟨(R u76 Z489 76),(R Z1391 u92 92),(R u78 Z2362 78),Z3247⟩,⟨(R (R u79 Z773 79) u80 80),(R u79 Z1585 79),Z2551,Z3445⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1907 37),Z2796,Z3670⟩⟩,⟨⟨⟨Z247,Z4062,Z247,Z247⟩,(R u120 Z1224 120),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3100 u92 92)⟩,⟨Z532,(R u85 Z1493 85),Z2387,(R u120 Z3299 120)⟩,⟨(R Z908 u17 17),Z1614,Z2593,Z3500⟩,⟨(R u85 Z1060 85),Z1958,Z2849,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1109 85),(R u101 Z2000 101),(R u57 Z2925 57)⟩,⟨⟨(R Z400 u80 80),Z4114,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1293,Z2276,Z3167⟩,⟨(R u76 Z600 76),Z1537,(R u79 Z2426 79),Z3326⟩,⟨Z954,(R (R Z1735 u33 33) u36 36),Z2647,Z3601⟩⟩,⟨⟨⟨Z88,Z4018,Z88,Z88⟩,(R u85 Z1158 85),(R u57 Z2074 57),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z446 65),Z4139,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1353,Z2335,Z3225⟩,⟨(R u78 Z703 78),Z1566,(R Z2486 u80 80),Z3412⟩,⟨(R Z988 u81 81),(R (R Z1813 u97 97) u100 100),(R Z2697 u100 100),Z3641⟩⟩,⟨⟨⟨Z139,Z4042,Z139,Z139⟩,Z1199,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3027 121)⟩,⟨(R u78 (R u76 Z496 76) 78),(R u21 Z1452 21),(R u78 Z2368 78),Z3259⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),(R u79 Z1589 79),(R (R Z2562 u58 58) u178 178),Z3470⟩,⟨Z1028,(R u37 Z1912 37),Z2806,Z3692⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4068,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1235,Z2218,(R Z3104 u92 92)⟩,⟨(R u76 Z541 76),Z1504,Z2399,Z3303⟩,⟨Z924,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2606,Z3506⟩,⟨Z1076,(R u37 Z1969 37),(R u120 Z2888 120),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3871,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1129,Z2026,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z405 u80 80),Z4121,(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2287 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z1541,Z2435,Z3352⟩,⟨Z967,Z1758,Z2662,Z3606⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4025,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1168 85),(R u121 Z2096 121),(R u121 Z2945 121)⟩,⟨⟨Z455,Z4146,Z455,Z455⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2346,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R u78 Z720 78) u80 80),(R Z1576 u15 15),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3420⟩,⟨Z993,(R u37 Z1879 37),(R (R Z2776 u53 53) u56 56),Z3647⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4049,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u120 Z1215 120),Z2167,(R u121 Z3037 121)⟩,⟨(R u76 Z500 76),(R u21 Z1462 21),Z2372,Z3263⟩,⟨Z894,(R u79 Z1596 79),(R (R Z2567 u58 58) u178 178),Z3475⟩,⟨Z1038,(R u101 Z1933 101),(R (R Z2829 u53 53) u56 56),Z3745⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4072,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u57 Z1248 57),Z2222,(R u57 Z3112 57)⟩,⟨(R u79 (R u76 Z545 76) 79),Z1515,Z2411,(R u120 Z3307 120)⟩,⟨Z928,Z1641,(R (R Z2616 u59 59) u179 179),Z3522⟩,⟨(R u21 Z1081 21),(R u37 Z1973 37),(R u120 Z2894 120),Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3817,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1086 21),(R u101 Z1987 101),(R u120 Z2907 120)⟩,⟨⟨(R u79 Z344 79),(R (R Z4104 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u121 Z1268 121),(R u76 Z2256 76),(R u121 Z3137 121)⟩,⟨(R u79 Z551 79),(R Z1526 u14 14),Z2416,Z3318⟩,⟨Z936,(R Z1656 u80 80),Z2639,Z3548⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3907,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1141 21),(R u120 Z2047 120),(R u121 Z2934 121)⟩,⟨⟨(R u1 Z417 1),Z4126,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1336 u92 92),(R u101 Z2317 101),Z3205⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u78 Z1546 78),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3375⟩,⟨Z972,Z1785,(R u120 Z2678 120),Z3612⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4033,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,Z2117,(R u121 Z2977 121)⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4165,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,(R Z1388 u92 92),Z2358,Z3239⟩,⟨(R u79 Z765 79),(R u79 Z1582 79),Z2545,Z3430⟩,⟨(R (R Z1010 u28 28) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2793 120),Z3665⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4056,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u120 Z1221 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3052⟩,⟨Z505,(R u85 Z1487 85),Z2382,(R u120 Z3295 120)⟩,⟨Z901,Z1606,Z2590,Z3495⟩,⟨(R u21 Z1046 21),(R u101 Z1939 101),(R u120 Z2840 120),Z3753⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3824,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1106 85),(R u101 Z1997 101),(R u120 Z2911 120)⟩,⟨⟨(R Z375 u136 136),(R (R Z4111 u36 36) u100 100),(R Z375 u136 136),(R Z375 u136 136)⟩,(R u121 Z1280 121),(R u76 Z2265 76),(R Z3155 u117 117)⟩,⟨(R u79 Z557 79),(R u78 Z1532 78),(R u79 Z2421 79),Z3322⟩,⟨Z944,Z1729,Z2644,Z3561⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3916,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1154 u151 151),Z2064,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z437 65),Z4133,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1340 u92 92),Z2329,Z3209⟩,⟨(R u78 Z650 78),Z1558,(R Z2483 u80 80),Z3384⟩,⟨Z982,Z1809,(R u120 Z2686 120),Z3635⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4039,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1193,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2981 121)⟩,⟨(R u78 Z491 78),(R Z1392 u92 92),(R u78 Z2365 78),Z3251⟩,⟨(R (R u79 Z774 79) u80 80),Z1586,Z2553,Z3446⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1908 37),Z2797,Z3689⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z4063,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u120 Z1226 120),Z2201,(R Z3101 u92 92)⟩,⟨(R (R Z533 u12 12) u15 15),Z1496,Z2388,Z3300⟩,⟨Z920,Z1620,Z2594,Z3501⟩,⟨(R u85 Z1062 85),(R u37 Z1959 37),Z2850,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3867,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1110 85),Z2009,(R u57 Z2926 57)⟩,⟨⟨(R Z401 u80 80),Z4115,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1294,(R u37 Z2278 37),Z3168⟩,⟨(R u76 Z606 76),(R u78 Z1538 78),(R u79 Z2427 79),Z3327⟩,⟨Z956,Z1755,Z2649,Z3602⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4019,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1159 85),(R u57 Z2076 57),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z447 65),Z4140,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1355,Z2340,Z3227⟩,⟨(R u78 Z705 78),Z1571,(R Z2487 u80 80),Z3415⟩,⟨Z989,(R (R Z1814 u97 97) u100 100),Z2753,Z3642⟩⟩,⟨⟨⟨Z141,Z4043,Z141,Z141⟩,(R Z1206 u56 56),Z2164,(R u121 Z3028 121)⟩,⟨(R u78 (R u76 Z497 76) 78),(R u21 Z1456 21),Z2369,Z3260⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R u79 Z1591 79),(R (R Z2563 u58 58) u178 178),Z3471⟩,⟨Z1031,(R u37 Z1913 37),Z2823,Z3694⟩⟩,⟨⟨⟨(R u78 Z290 78),Z4069,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u57 Z1239 57),Z2219,Z3105⟩,⟨(R u76 Z542 76),Z1507,(R Z2406 u15 15),(R u120 Z3304 120)⟩,⟨Z925,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2610,Z3517⟩,⟨(R u21 Z1077 21),(R u37 Z1970 37),(R u120 Z2889 120),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3872,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1130 21),(R (R Z2032 u36 36) u56 56),(R u121 Z2930 121)⟩,⟨⟨Z406,Z4122,Z406,Z406⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2290 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R u76 Z615 76) u92 92),(R u78 Z1542 78),Z2437,Z3353⟩,⟨Z968,(R (R Z1760 u97 97) u100 100),(R Z2669 u56 56),Z3608⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4026,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1169 85),(R u121 Z2100 121),(R u121 Z2973 121)⟩,⟨⟨Z459,Z4147,Z459,Z459⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2351 u14 14),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R u78 Z721 78) u80 80),(R Z1577 u15 15),(R u121 Z2516 121),Z3424⟩,⟨Z995,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2777 u53 53) u56 56),Z3649⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4050,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,Z1216,Z2168,(R u121 Z3038 121)⟩,⟨(R u76 Z501 76),(R Z1470 u157 157),(R u78 Z2373 78),Z3291⟩,⟨Z896,Z1597,Z2583,Z3488⟩,⟨(R Z1039 u92 92),(R u101 Z1934 101),(R (R Z2830 u53 53) u56 56),Z3746⟩⟩,⟨⟨⟨Z333,Z4076,Z333,Z333⟩,(R u57 Z1251 57),Z2250,(R u57 Z3117 57)⟩,⟨(R u76 Z546 76),Z1518,(R u79 Z2412 79),(R u120 Z3308 120)⟩,⟨Z929,Z1647,(R (R Z2618 u59 59) u179 179),Z3524⟩,⟨(R u21 Z1082 21),(R u37 Z1974 37),(R u120 Z2896 120),Z3811⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
