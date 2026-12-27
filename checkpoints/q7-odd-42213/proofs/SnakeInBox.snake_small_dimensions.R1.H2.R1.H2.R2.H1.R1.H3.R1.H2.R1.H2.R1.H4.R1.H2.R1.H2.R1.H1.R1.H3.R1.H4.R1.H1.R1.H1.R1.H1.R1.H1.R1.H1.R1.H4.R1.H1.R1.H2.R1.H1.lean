import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2749861 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 2064632) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 385069) (lf 12396576851988690042896) (lf 17114816699)) (node (lf 110511187370117) (lf 1482805) (lf 136904298930329) (lf 3326247)) (node (lf 117110136316053) (lf 1441187619047702576) (lf 15101272225) (lf 3318163)) (node (lf 1288081174635397134) (lf 57729796874309) (lf 1925347) (lf 2031651))) (node (node (lf 9463472261) (lf 7315365933) (lf 14430150867) (lf 9408965512754617893054)) (node (lf 95667176464518) (lf 135252682358950) (lf 1810525) (lf 3391797)) (node (lf 118207768879251) (lf 55530505183301) (lf 1062977070777794724) (lf 3211625)) (node (lf 55528357437477) (lf 8560262138234951729288) (lf 13503516619794991923246) (lf 13087801408))) (node (node (lf 4765048839) (lf 7449600047) (lf 990909030104334484) (lf 3162371)) (node (lf 14161207443) (lf 35738221977629) (lf 139103053717709) (lf 3342661)) (node (lf 88520954912905) (lf 125908377182341) (lf 1908841) (lf 3416479)) (node (lf 8412526040113556504708) (lf 6241787981) (lf 811091) (lf 2031811))) (node (node (lf 13745036271621) (lf 11215841098488869093392) (lf 119311441764553) (lf 3244303)) (node (lf 29139004465157) (lf 4362592315) (lf 69825364418639) (lf 3375445)) (node (lf 119859250946194) (lf 113812943986823) (lf 15638241481) (lf 10201423896)) (node (lf 22542605918217) (lf 7449731143) (lf 16712130791) (lf 16913186902)))) (node (node (node (lf 1597573) (lf 10994736881380318609442) (lf 123709085556937) (lf 16980598973)) (node (lf 110512261177481) (lf 1387137825643986964) (lf 9150593986187843240088) (lf 3457321)) (node (lf 117110136283269) (lf 175926223011888) (lf 15504023779) (lf 3490145)) (node (lf 106113677861009) (lf 12101532526851584983048) (lf 16980484325) (lf 17046986878))) (node (node (lf 11074117765) (lf 11611185293) (lf 14430134419) (lf 2089209)) (node (lf 7674566190327676371080) (lf 1107989973884518550) (lf 53332555767885) (lf 3178813)) (node (lf 14429642899) (lf 55531042086981) (lf 13208337187768711561254) (lf 3342701)) (node (lf 55528894341157) (lf 745549) (lf 16040714415) (lf 123158187999296))) (node (node (lf 13355786375) (lf 12819226791) (lf 1540282755446358038) (lf 3252619)) (node (lf 15944596496403) (lf 103916399665309) (lf 9298167940976811278492) (lf 3408201)) (node (lf 720660063086346376) (lf 1630279) (lf 57731139051561) (lf 3441023)) (node (lf 56628003266567) (lf 14027432133) (lf 2056439) (lf 116561655005256))) (node (node (lf 40133852274697) (lf 11879686313) (lf 136904298930391) (lf 3408153)) (node (lf 83418980732527781374738436) (lf 8523358271) (lf 140202833862871) (lf 3539285)) (node (lf 51131384569883) (lf 127008023109831) (lf 128108474212521) (lf 10940022812)) (node (lf 10920940892388331929636) (lf 14027448519) (lf 17114783959) (lf 16913268832)))) (node (node (node (lf 1335443) (lf 1433763) (lf 15101206729) (lf 2089087)) (node (lf 86321394720901) (lf 103366241173668) (lf 104576584825608357357961242) (lf 3195179)) (node (lf 1677910035) (lf 581699) (lf 13134568226422340206628) (lf 3391845)) (node (lf 303139) (lf 119310502125765) (lf 16980484269) (lf 105565196386356))) (node (node (lf 13221798021) (lf 1433647) (lf 51132995510293) (lf 2072825)) (node (lf 7674638256168252833928) (lf 16845873339) (lf 12839366271999406604316) (lf 3408193)) (node (lf 1261021641035644936) (lf 117111747322053) (lf 131407143526599) (lf 3309935)) (node (lf 125905692598437) (lf 1679555) (lf 1941737) (lf 16913006656))) (node (node (lf 13355901063) (lf 1450033) (lf 119311441649815) (lf 3350935)) (node (lf 46731190509587) (lf 106115557138589) (lf 6510338139) (lf 3539273)) (node (lf 972865490711134344) (lf 47833655336967) (lf 136904835916005) (lf 16644177936)) (node (lf 96218610196615) (lf 15906480325) (lf 2056419) (lf 13422649416))) (node (node (lf 79791760605864921497911300) (lf 1466419) (lf 136903762043033) (lf 3522841)) (node (lf 99516339626131) (lf 12953575599) (lf 1144037465621446862) (lf 3473751)) (node (lf 8117288054694580748428) (lf 8486430125394151096454) (lf 136904835670185) (lf 16912711708)) (node (lf 92919941079177) (lf 16040714383) (lf 2023639) (lf 139653278580836)))) (node (node (node (lf 2483101701) (lf 1417261) (lf 6107603027) (lf 14093884496544365527102)) (node (lf 918828892453707908) (lf 103366241058964) (lf 16846151899) (lf 3326251)) (node (lf 47830433718279) (lf 1728707) (lf 130307497435301) (lf 3359079)) (node (lf 1466531) (lf 128106595131529) (lf 1957999) (lf 126455917625396))) (node (node (lf 4764803079) (lf 7449485359) (lf 1531274456545656852) (lf 2072769)) (node (lf 10134659219) (lf 1548349) (lf 121510733455517) (lf 3547567)) (node (lf 84122774184073) (lf 125907571875973) (lf 9076870068535266394278) (lf 3252619)) (node (lf 125906229502117) (lf 1794255) (lf 1071986469257216176) (lf 14228676692))) (node (node (lf 13745036271623) (lf 35737416605737) (lf 9076798002144061571222) (lf 3547567)) (node (lf 46731190542357) (lf 139100905971869) (lf 69825498701903) (lf 3260747)) (node (lf 10404369013426366930962) (lf 98531217785703672605851654) (lf 136904835915977) (lf 109961363914776)) (node (lf 15503581351) (lf 5436465223) (lf 1859763) (lf 16644735060))) (node (node (lf 110511187370119) (lf 12550840499) (lf 119311307448473) (lf 3359007)) (node (lf 99516339658901) (lf 1144019871287689390) (lf 193520556818524) (lf 3178845)) (node (lf 8117414157133615890572) (lf 57729259987013) (lf 876643) (lf 1597603)) (node (lf 1044931881915957412) (lf 53331750412305) (lf 8523833403) (lf 2031723))))) (node (node (node (node (node (lf 1106053) (lf 17047683198) (lf 1106053) (lf 1106053)) (lf 483373) (lf 123709085573321) (lf 16846119099)) (node (lf 110512261111941) (lf 29140480991253) (lf 136903761928345) (lf 3375401)) (node (lf 99516339626117) (lf 175926223028284) (lf 15101206689) (lf 3375457)) (node (lf 88521223381137) (lf 44535120437257) (lf 2056427) (lf 2031779))) (node (node (lf 10000343173) (lf 11879686309) (lf 14698586323) (lf 17114833145)) (node (lf 1187857) (lf 135252682358934) (lf 53332555817045) (lf 3473717)) (node (lf 10268893319) (lf 55531042054213) (lf 1892455) (lf 3342697)) (node (lf 29139809902597) (lf 8560262142083443769480) (lf 17114718439) (lf 109964048269376))) (node (node (lf 9597689991) (lf 7449468943) (lf 990910679573102740) (lf 3187075)) (node (lf 14161240211) (lf 35738221912093) (lf 121510330736797) (lf 3227975)) (node (lf 119307817394325) (lf 7822338331541218279556) (lf 57731273498697) (lf 3359103)) (node (lf 1368103) (lf 6241755205) (lf 811059) (lf 2064451))) (node (node (lf 22541666164741) (lf 11879702697) (lf 136903762043093) (lf 3326223)) (node (lf 46731190509573) (lf 69823350956091) (lf 8523604055) (lf 3391829)) (node (lf 1286173) (lf 127008023060679) (lf 15638241449) (lf 16644243480)) (node (lf 26940786663433) (lf 5302181903) (lf 16712130775) (lf 139652339056726)))) (node (node (node (lf 1204359) (lf 1433773) (lf 14027432137) (lf 16980484285)) (node (lf 110512261243017) (lf 1387141674136010772) (lf 9150593986187843141784) (lf 3506473)) (node (lf 6641530511650192507012) (lf 12953575613) (lf 8634112179769926238370) (lf 3514795)) (node (lf 1008911880453062808) (lf 12101532530700077023240) (lf 15906676941) (lf 98967321215016))) (node (node (lf 13221601413) (lf 15906218149) (lf 14698569875) (lf 17114800353)) (node (lf 7674638247921714299016) (lf 4228358203) (lf 53332555767837) (lf 3277117)) (node (lf 14429642887) (lf 55531042021381) (lf 13208364209916567142438) (lf 3211631)) (node (lf 55528357404677) (lf 745551) (lf 9372022478413690945710) (lf 125357211287616))) (node (node (lf 10134610055) (lf 16040452263) (lf 1540278906820018198) (lf 3260675)) (node (lf 29138736029715) (lf 139100906021045) (lf 1826911) (lf 3424585)) (node (lf 7969714099905612644488) (lf 47834058006599) (lf 1621353597059760200) (lf 3473791)) (node (lf 10846892702916925472774) (lf 14832771277) (lf 2023651) (lf 117661166649416))) (node (node (lf 40134926016521) (lf 11879686289) (lf 123709622509721) (lf 3424537)) (node (lf 86321931657363) (lf 8523341883) (lf 140202699612375) (lf 3359063)) (node (lf 51131384569877) (lf 127007486173319) (lf 16712016073) (lf 105563585773596)) (node (lf 10920940888539839889416) (lf 14966972615) (lf 2089207) (lf 139653010145376)))) (node (node (node (lf 1597587) (lf 1532079) (lf 14027399313) (lf 1720444884832075870)) (node (lf 95118293082253) (lf 103366241173652) (lf 14967087323) (lf 3244331)) (node (lf 47830433718291) (lf 680003) (lf 13134550210374361710628) (lf 3457381)) (node (lf 319523) (lf 119310502125705) (lf 139104127590605) (lf 109963242962996))) (node (node (lf 1105927) (lf 3288719399) (lf 1531274456545771588) (lf 16980582625)) (node (lf 1543675923) (lf 12819325083) (lf 12839352759550854397980) (lf 3440961)) (node (lf 153933305790484) (lf 125907840344261) (lf 127008828350631) (lf 3342703)) (node (lf 99517145063557) (lf 1794253) (lf 1941713) (lf 139650862661696))) (node (node (lf 13356032135) (lf 35737416622121) (lf 135804653068487) (lf 3416479)) (node (lf 46732801122323) (lf 139101174472885) (lf 53332690001999) (lf 3162443)) (node (lf 972865490711117960) (lf 56629748359175) (lf 16712016103) (lf 16912613392)) (node (lf 127005338443943) (lf 13758931085) (lf 2056403) (lf 16644636744))) (node (node (lf 84122371432583) (lf 3959857203) (lf 123709622493385) (lf 3244315)) (node (lf 117108525670547) (lf 17114341567) (lf 1843297) (lf 3490135)) (node (lf 8117414157133615939732) (lf 8486466157489704943750) (lf 9150634525732254580904) (lf 139648446742556)) (node (lf 128104447402149) (lf 8781650092566125265038) (lf 136905708339416) (lf 16644882534)))) (node (node (node (lf 4630585349) (lf 3288703013) (lf 5704933395) (lf 1720444884026638398)) (node (lf 3154255887) (lf 12819259559) (lf 14967070875) (lf 3178801)) (node (lf 5838659603) (lf 1859779) (lf 1062977070778040516) (lf 3424615)) (node (lf 1859747) (lf 8560262142083443769540) (lf 69826438291535) (lf 16644472884))) (node (node (lf 1543626759) (lf 4228243495) (lf 990910679573217476) (lf 2040033)) (node (lf 10403094675) (lf 35738222026805) (lf 139103053766813) (lf 3178821)) (node (lf 88520954929289) (lf 125908377247941) (lf 9076843046387410583718) (lf 3449251)) (node (lf 125906229436549) (lf 1925327) (lf 1007715) (lf 15033983072))) (node (node (lf 22541666164743) (lf 26941055115281) (lf 9076770979996205891734) (lf 3383707)) (node (lf 29138736029701) (lf 139100905906333) (lf 6510338127) (lf 3293515)) (node (lf 102814874558611) (lf 98531217821735768159698950) (lf 136904835915945) (lf 116558433779736)) (node (lf 15503515783) (lf 7449747535) (lf 1728691) (lf 16913170516))) (node (node (lf 110512261111943) (lf 12148170899) (lf 136903762026649) (lf 3522847)) (node (lf 117108525703317) (lf 1581121) (lf 1585320401457348688) (lf 3277149)) (node (lf 1288081172219478030) (lf 40136939708425) (lf 1007723) (lf 14228414548)) (node (lf 1044928033423917192) (lf 53331750395977) (lf 17114833147) (lf 2031851))))) (node (node (node (node (node (lf 1204357) (lf 17047715966) (lf 1204357) (lf 1204357)) (lf 483375) (lf 14027448521) (lf 9372081034554964132026)) (node (lf 92919001391241) (lf 1387141674136125476) (lf 9150593986187843240136) (lf 3408169)) (node (lf 117108525670533) (lf 1441187619047702576) (lf 1859683) (lf 3408225)) (node (lf 106113677893785) (lf 57729796874249) (lf 1941613) (lf 2064419))) (node (node (lf 11074084997) (lf 12685025453) (lf 14295916691) (lf 2089213)) (node (lf 44531361898505) (lf 135251876954262) (lf 53332555816989) (lf 3506485)) (node (lf 118207768879239) (lf 46734143692805) (lf 13208364209916567371846) (lf 3178861)) (node (lf 55528894308389) (lf 8560262142083443753096) (lf 16040911055) (lf 116561118134336))) (node (node (lf 10134560903) (lf 11879702695) (lf 1761367) (lf 3195139)) (node (lf 7748434236364146507923) (lf 11658617006051033448476) (lf 139103053717661) (lf 3342663)) (node (lf 119307280490633) (lf 8412634141899923931268) (lf 57731273498665) (lf 3383707)) (node (lf 56628003282983) (lf 7315497029) (lf 679987) (lf 2064579))) (node (node (lf 40133852209157) (lf 11879702673) (lf 119311441764505) (lf 3178773)) (node (lf 46732801187861) (lf 4362592303) (lf 123710025195735) (lf 3473749)) (node (lf 33537051025429) (lf 118210990497927) (lf 136904835899593) (lf 16912678936)) (node (lf 57727649128457) (lf 7449862223) (lf 2040055) (lf 15772418144)))) (node (node (node (lf 1335431) (lf 1417379) (lf 114912724066449) (lf 16980353213)) (node (lf 6198790635083801870468) (lf 103915996995749) (lf 1794139) (lf 3522857)) (node (lf 7822122132367603810436) (lf 12953559201) (lf 1876069) (lf 3539297)) (node (lf 1008911880453062800) (lf 12101532530700077006856) (lf 15906676909) (lf 16644374568))) (node (node (lf 11074183301) (lf 15906349229) (lf 8043744303020015894674) (lf 17114800321)) (node (lf 7674638256168252850316) (lf 4094124059) (lf 53332555702301) (lf 3350935)) (node (lf 963853893275631750) (lf 97926090784102505085681668) (lf 13208364209366475784230) (lf 3244399)) (node (lf 55528894275589) (lf 12175328519692063703106) (lf 1958125) (lf 15772155968))) (node (node (lf 11208351879) (lf 12819226767) (lf 1540282755446259734) (lf 3293443)) (node (lf 46730922074131) (lf 139100906021021) (lf 53332690034775) (lf 3457353)) (node (lf 972865490711134356) (lf 56630151028807) (lf 1621353597059530792) (lf 3506559)) (node (lf 10847144907794593103878) (lf 15906513101) (lf 2023635) (lf 125357748158536))) (node (node (lf 40134926082057) (lf 12953460905) (lf 136903762043081) (lf 3473689)) (node (lf 99516071190675) (lf 8523341871) (lf 1144037465621479638) (lf 3408215)) (node (lf 88521223348365) (lf 127008023044231) (lf 16712016041) (lf 13087506460)) (node (lf 10920940892388331929608) (lf 16040714439) (lf 16577781975) (lf 16644866148)))) (node (node (node (lf 873787397950718084) (lf 1532067) (lf 1728595) (lf 1720444884832075838)) (node (lf 112710479126669) (lf 99517749035156) (lf 16846135515) (lf 3260715)) (node (lf 1677910023) (lf 1614019) (lf 13134568226422339960868) (lf 3506533)) (node (lf 1351843) (lf 128107668906181) (lf 139104127590573) (lf 117659824472116))) (node (node (lf 1006706695) (lf 4228259887) (lf 1531274456545771540) (lf 16980582593)) (node (lf 1812127763) (lf 16845889723) (lf 123709890978005) (lf 3506497)) (node (lf 153933305790472) (lf 125908377215173) (lf 131407143297191) (lf 3482023)) (node (lf 125906229469349) (lf 1925325) (lf 1941681) (lf 13422362691))) (node (node (lf 7305658333200028598407) (lf 26941189333009) (lf 9076798002144061571270) (lf 3482023)) (node (lf 15944596496389) (lf 103915996946589) (lf 69825498701911) (lf 3195211)) (node (lf 1269787) (lf 56630687948871) (lf 15638257865) (lf 98966247473176)) (node (lf 11342766215) (lf 8707854109071898083468) (lf 2056371) (lf 16913072200))) (node (node (lf 92918464454791) (lf 3557187603) (lf 123709622493337) (lf 3277083)) (node (lf 117110136283283) (lf 17114325179) (lf 1585320401457348688) (lf 3539287)) (node (lf 8117414157133615939724) (lf 1646665) (lf 893035) (lf 12080930868)) (node (lf 97318121808009) (lf 1712209) (lf 2056315) (lf 16913317990)))) (node (node (node (lf 4630683653) (lf 7315267629) (lf 6107619411) (lf 14093884496544365527102)) (node (lf 9961593105863934074886) (lf 12819161239) (lf 14698569883) (lf 3211569)) (node (lf 5838659591) (lf 1613893) (lf 1062977070778040484) (lf 3457383)) (node (lf 1351717) (lf 7969930299079227113608) (lf 69826438291503) (lf 16912908340))) (node (node (lf 2617434119) (lf 7449468967) (lf 990910679573217428) (lf 2040001)) (node (lf 12013707411) (lf 35738222026781) (lf 123709890928845) (lf 3227973)) (node (lf 119307817394327) (lf 117111747289221) (lf 9076870068535266164902) (lf 3187075)) (node (lf 6641602578041397330052) (lf 1794243) (lf 1007699) (lf 15301640259))) (node (node (lf 40133852209159) (lf 35737416605713) (lf 9076798002144061472918) (lf 3178761)) (node (lf 46730922074117) (lf 9298023808194401632412) (lf 8523620447) (lf 3342667)) (node (lf 120407060603027) (lf 118211393167559) (lf 128108608430249) (lf 123155503644696)) (node (lf 8486285992611741450374) (lf 5436465167) (lf 1126035161941164210) (lf 139652204838996))) (node (node (lf 84122371432581) (lf 1532083) (lf 136904298930377) (lf 3211559)) (node (lf 99516071190661) (lf 35738356260913) (lf 193520556818512) (lf 3293533)) (node (lf 1288081174635429910) (lf 57729796874311) (lf 1941739) (lf 15033720928)) (node (lf 1044931881915957384) (lf 53331750395921) (lf 16980599003) (lf 2064491))))) (node (node (node (node (lf 1335429) (lf 876591) (lf 14027448465) (lf 16980599021)) (node (lf 110511187435657) (lf 1387141674136125460) (lf 8265118743802991411352) (lf 3424553)) (node (lf 117110136348821) (lf 175926223028272) (lf 6913040483) (lf 3440993)) (node (lf 123705863938201) (lf 12101532530700077023300) (lf 1639370194860736556) (lf 2064547))) (node (node (lf 13221568645) (lf 12684992677) (lf 14698602707) (lf 17114833121)) (node (lf 6493974569610265067656) (lf 135252682260630) (lf 51133398294557) (lf 3522869)) (node (lf 14429659287) (lf 55530236715013) (lf 13208364209916567371814) (lf 3244397)) (node (lf 55528088969221) (lf 647245) (lf 16040911023) (lf 117660629778496))) (node (node (lf 11208302727) (lf 12819243183) (lf 1540282755446358086) (lf 3227907)) (node (lf 1220629) (lf 106115557187765) (lf 139103053652125) (lf 3375433)) (node (lf 119307817394313) (lf 8412670172895966150788) (lf 57731273269289) (lf 3408255)) (node (lf 56627600613383) (lf 7315628109) (lf 1666398938913718322) (lf 17047249022))) (node (node (lf 22541666230281) (lf 97318390276241) (lf 123709622509769) (lf 3375385)) (node (lf 46732801122309) (lf 69823350956079) (lf 123710025162959) (lf 3490133)) (node (lf 51129237069845) (lf 127007083520135) (lf 136904835899561) (lf 139648178307096)) (node (lf 10920688686960707141640) (lf 7449731087) (lf 17114783975) (lf 16644833376)))) (node (node (node (lf 1597575) (lf 1532077) (lf 14027432081) (lf 1139548160517701820)) (node (lf 7379454313395251101828) (lf 103915996881045) (lf 6241869851) (lf 3162411)) (node (lf 1237015) (lf 565315) (lf 13134568226422340206660) (lf 3375461)) (node (lf 1008911880453030032) (lf 114912455614661) (lf 16980484301) (lf 16912810024))) (node (node (lf 13221666949) (lf 8707709976289488437388) (lf 1744981) (lf 2089185)) (node (lf 7674638256168252850312) (lf 12819341499) (lf 51132995575837) (lf 3375425)) (node (lf 1253401) (lf 97926681079912863791333380) (lf 128108608413863) (lf 3285391)) (node (lf 99517413531813) (lf 1695949) (lf 1958065) (lf 16644571200))) (node (node (lf 11208417415) (lf 16040583343) (lf 119311441748167) (lf 3326211)) (node (lf 29139004465171) (lf 106115557138605) (lf 69825498701915) (lf 3490121)) (node (lf 972861642219094152) (lf 56630687899719) (lf 15638257893) (lf 3539327)) (node (lf 11745435815) (lf 14832738501) (lf 2023603) (lf 126457259802696))) (node (node (lf 79791760533807327459983364) (lf 11879653521) (lf 119311441666201) (lf 3490073)) (node (lf 117108257235091) (lf 12953575611) (lf 1144037465621479630) (lf 3424599)) (node (lf 121508719763613) (lf 7896134315035445444742) (lf 15638012073) (lf 16644276252)) (node (lf 10920940892388331913224) (lf 13893165199) (lf 2023655) (lf 16913301604)))) (node (node (node (lf 1089541) (lf 1053944579064430754) (lf 5839167571) (lf 1720444884831944766)) (node (lf 918828891648401540) (lf 846776247694688404) (lf 14967070931) (lf 3309867)) (node (lf 5838675991) (lf 1630403) (lf 128108474179749) (lf 3539301)) (node (lf 1368227) (lf 119310502109321) (lf 9298226494919463764140) (lf 123157382692916))) (node (node (lf 2617319431) (lf 3288719375) (lf 1531270608053633044) (lf 2072801)) (node (lf 5570224147) (lf 9224227824150620029082) (lf 139103053766869) (lf 3522881)) (node (lf 153933305774088) (lf 117111478853765) (lf 9076870068535266394310) (lf 3391859)) (node (lf 125905424130181) (lf 1695939) (lf 1712305) (lf 14227767363))) (node (node (lf 1122313) (lf 35737416622097) (lf 8191327264458147414166) (lf 3514795)) (node (lf 29139004497941) (lf 139100905971885) (lf 6510338135) (lf 3244363)) (node (lf 1946378259) (lf 56630687883271) (lf 15638257833) (lf 105563317338136)) (node (lf 15503532199) (lf 1695823) (lf 1859795) (lf 139651399532616))) (node (node (lf 92919001325703) (lf 1482931) (lf 136903762026697) (lf 3326235)) (node (lf 86321931657349) (lf 17114325167) (lf 1585320401457348688) (lf 3359067)) (node (lf 8117414155484147122316) (lf 44535120453701) (lf 909419) (lf 12886237248)) (node (lf 792726454291169416) (lf 53331750412361) (lf 8523833435) (lf 139653412798566)))) (node (node (node (lf 4630814725) (lf 7315234853) (lf 5839151123) (lf 17114816703)) (node (lf 113811198713999) (lf 104465551376534) (lf 9224371956933029675162) (lf 3375413)) (node (lf 10268893331) (lf 46734412161093) (lf 1044961022799544484) (lf 3539303)) (node (lf 29140078370853) (lf 8560226109437932765320) (lf 69826438094895) (lf 139650057355316))) (node (node (lf 4764917767) (lf 4228243471) (lf 972894631594852500) (lf 16711950529)) (node (lf 14161191059) (lf 35738221977645) (lf 139103322218709) (lf 3293509)) (node (lf 119307280507017) (lf 125907840311429) (lf 9076870067985174806694) (lf 3219847)) (node (lf 8412490009117514285188) (lf 1053962173398220994) (lf 1007667) (lf 2031683))) (node (node (lf 40134925950983) (lf 35737416572945) (lf 9076798001593970114710) (lf 3211535)) (node (lf 46732801155093) (lf 1564735) (lf 69825364451415) (lf 3178833)) (node (lf 120409073885339) (lf 127007486189767) (lf 16712016101) (lf 126454038577176)) (node (lf 1384489) (lf 6375989319) (lf 17114800375) (lf 16644751446))) (node (node (lf 92919001325701) (lf 1466515) (lf 123709622395033) (lf 3309863)) (node (lf 117108257235077) (lf 1441187619047702576) (lf 193520556802128) (lf 3342685)) (node (lf 1288081174635429902) (lf 44535120453641) (lf 1958123) (lf 1925283)) (node (lf 1044931881915941000) (lf 53331750363153) (lf 16980598971) (lf 2064619))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x111a403c34f088d 0x1dba404c35509a6 0xae4160860f098a 0xa7c2e782a69017) (w 0xa9e39d8706853f 0x203e27c880d8cd6 0xa62408c2770545 0x1122409c1030366)) (q (w 0x16f430b4815882e 0x1c463a08710902f 0x199c32d86eb0899 0x135c40dc1351033) (w 0x207e1e98096903b 0xa1a410c4d70899 0x1d14375482381be 0x5da363c6c7104b))) (q (q (w 0x14e2413c3d3079e 0x199a414c5cf0bb2 0x20b6224882b904a 0x10f401780f30029) (w 0x174c21e482f8876 0x20ce20b84349063 0x20d607680fd0029 0x117241bc7450e85)) (q (w 0x10fa22bc4570b9a 0x20e6084845d866e 0x171416080d7050d 0x208608b88209077) (w 0x1e6c3ce86230f3d 0x1e8c23b87a4907b 0x120c3e4483f8f5e 0x11e43ec484188f6)))) (q (q (q (w 0x1d6a420c8410fa6 0x21043b1875908ee 0x2116080843c9087 0x211e37587450dc1) (w 0x1b52424c7410d61 0x1d1438146d58e7e 0x13f4426c7431097 0x21464238436909f)) (q (w 0x1cd43784853888e 0x170428948558e3a 0x21663a086e290af 0x15a428d485b8e0a) (w 0x212e42586ea90bb 0x1c2c384485f89ee 0x13f4430c6b50e13 0x212642486a090c7))) (q (q (w 0x184a432c36308b5 0x195c3a648678b7a 0x21ae198843a90d3 0x85a436c7450d5d) (w 0x173c149486f835e 0x21ce198844290e3 0x17ca43ac6310f61 0x4043ec48778bca)) (q (w 0x1c0c27e48798f36 0x1a5c38086da90f7 0xa9243ec209075a 0x9ec149487f83aa) (w 0x52441c0f51103 0x15c42f9488581ea 0x22260d78298910f 0x1a6610486510d31))))) (q (q (q (q (w 0xa8a445c4210879 0x75414f488d8bd6 0x22462e18512911f 0xefa449c4c50879) (w 0xa4a44ac4b90986 0xf241d1489784ee 0x88c10b48998742 0x22763a086a09137)) (q (w 0x1f063c187c10029 0xa24373870b0d49 0x1f7a450c437113f 0x1f2a451c46f0906) (w 0x228e45187d308e2 0x229638987350dc9 0x13fa453c513086e 0x17bc29e48a990b6))) (q (q (w 0x22b616c82929157 0x85a457c1cf053d 0x21b43a142f585ea 0x22a6454843890db) (w 0x7ea373c70b0dcd 0x1c62458c195032e 0x17dc30b48b38e8a 0x17342ed82a4916b)) (q (w 0x22e62f582a4916f 0x82245dc5c5086d 0x57424f46978d2e 0x17c4152449f8856) (w 0x22b613b88ac917b 0x22fe091811f0029 0x9b62b7826d03f9 0x20ba45fc7c7117d)))) (q (q (q (w 0x424442482f912a 0x225624a85dc910b 0x130c19881050885 0x108c21283bf002a) (w 0x130c43948c1905e 0x231635783029187 0x54a463c0c7029d 0x1cec35948c981ee)) (q (w 0xcd428f48cb8d0e 0x233e30185dc919b 0x52468c4770be5 0x10f422c802f0172) (w 0x108424a84990876 0xeb436a872a892b 0x20ba36ac2e70b42 0x65c18b836f0842))) (q (q (w 0x1cec377482f80a6 0x17ca469c7490ddf 0xba418348d58bc2 0x1c1c39d86ca91af) (w 0x13f446cc38b0d97 0x237639c864691b7 0x85a46fc0010d26 0x1cec34348e185ae)) (q (w 0x238616588e091c7 0xeb400088dd0dad 0xa8c15a860491bb 0x1d92472c27f0bba) (w 0x21bc14a48e78c62 0x23a639c86d690df 0x111a475c2770529 0x1d0436448ed89aa)))))) (q (q (q (q (q (w 0xb6c10b48ef8dc6 0x69428942cd859a 0x23ce426861691e3 0x23d617484dd09fa) (w 0x52327c6510c9d 0x1946149810301e2 0x220247bc70b0de5 0x6940f4488181e2)) (q (w 0x23ee13e821691f3 0x13e247ec1031159 0x23fe375865b0e06 0x39421a4901888e) (w 0x152428949038956 0x21841814905834a 0xc8c3d1490789f2 0x216c27c47a38f56))) (q (q (w 0x242e2c5851a9213 0xa1c486c8490605 0x207608b881c921f 0x244e3c5891180da) (w 0x19c248ac70b0d9d 0x245e09b86718cb2 0x248cc3230865 0x23b248dc6490c8e)) (q (w 0x247620b8435108e 0xa2448fc5c50869 0x4da490c6a10dc6 0x15241c4480f901e) (w 0x249626e84f89247 0x233a493c0670269 0x85c1df88cf884e 0x24a62be858d0b16)))) (q (q (q (w 0x1cca491c06d1245 0x23ec151492b8d32 0x24a2496c19703b2 0x65c0ec892d0536) (w 0x239214dc57d0b1a 0x541a183b3076a 0xa6c28d851d0062 0xed613b82908537)) (q (w 0x1772153c2a70d0d 0x1964346457d856a 0x1a3631e87908d0f 0x82232cc6590d4d) (w 0x1b2c27f46a791be 0x1a4e349820891bf 0x85a472c6d70759 0xb2410b4929858e))) (q (q (w 0x1eb43b582c985aa 0x1754158886e8f5b 0x1b2c1c3486f8b06 0x18c4402492f89fe) (w 0x22a2499c6291263 0x162428e49358956 0x1a843a08668926f 0x1b8c45d82889273)) (q (w 0xb414946e38d42 0x1b8e3a086e29277 0xa2249ec2270525 0x1cd4366493f81be) (w 0x8ba4a1c66d1283 0x2440bc49458126 0x25263598306928f 0x4dc4a5c80d09fd))))) (q (q (q (q (w 0x253e2ca851c929b 0x19a24a8c5bf0c2d 0x12a4219495390b2 0x190c320800092ab) (w 0x65c2f0829a92af 0x674475879c8537 0x4dc0f580c701be 0x195432b866d0d16)) (q (w 0x152449186cd0d9e 0x113c14d87ef0646 0x1e3c03685f308a2 0x17841a4831703ae) (w 0x14cc29780530386 0x24cc3088369085e 0x1ec214dc3630faa 0x18c414d444f8c7a))) (q (q (w 0xb243b8429b91ce 0x1ffc06380d90526 0x9dc16486508caf 0x12ac48e89328ca3) (w 0x9dc32b86510ee2 0x65c1a4831703b2 0xa6c3f088e700a6 0x1cd434446518ffe)) (q (w 0x4ca344c66d0caf 0x21a430946cd822e 0x16fc47683db0de6 0x134c49f893309fa) (w 0x1b5c19783ad034a 0x191c32186490d76 0x18c08980010c82 0x4dc099843700b6)))) (q (q (q (w 0x199c34f86e10e06 0x128c25480df082e 0x69428f87ee8c83 0xd244104643833a) (w 0x194c32089208c93 0x192437586ed0cb6 0xdd40eb878f0c86 0x37c2f984870722)) (q (w 0x17841a486510f3a 0x239c299852f09e6 0x1ff414d87e1085e 0x13e214dc7c30f0a) (w 0x43c22646418956 0x194632c893e8c93 0x1b3e08782df1021 0x1acc335c73b0cd5))) (q (q (w 0x23b2434c1330de7 0x79a490c4d511fe 0x18c414d4959833a 0x256e20b88ec8537) (w 0x9042d082e31255 0xa22495c6130c2e 0x4da4aec1371272 0x1b3c40b495f80ca)) (q (w 0x1bac3a188ed089a 0x75c3c746cf89aa 0xd0428f47438c62 0x258e379813492c3) (w 0x1f2c3d3806d0612 0x1b446581e68f97 0x25963d987d70612 0x20fa4b3c06d0269))))))) (q (q (q (q (q (q (w 0x199c35789670612 0x1f2c4b286cf0cb6 0x6ec2cb85b904a2 0x2044212810f002a) (w 0xac415786210bba 0xfa41f58217058e 0xae41b783af0776 0x674113846308ee)) (q (w 0x9dc47585f30526 0xc5c442874303b2 0x70c0cb85e10692 0x14cc29a852f00a6) (w 0x1f6c318829b11ce 0x4da163c6310536 0xa6c3ed459781b6 0x15240f5429b8c62))) (q (q (w 0x18c43ed46cf834a 0xdbc23b88c08e87 0x1f2e0298197062e 0x20ba442c6b10605) (w 0x1f2e3e5836308c6 0x1134417c84b09f9 0x250e4a181349183 0x113a4b2c4630be5)) (q (w 0xd0422149698c62 0xd7c48887d492d7 0x75c3c788e70692 0x23b2488c6310fc2) (w 0x194c37586a11076 0x25b633386690cb6 0xc242e081e50a25 0x1bac358871311da)))) (q (q (q (w 0x1a8c32d86530caa 0x694145869f0d42 0xe9418e83350fde 0x15c03387530826) (w 0x11dc499896d026e 0xdbc3b880d70582 0xc5c3f089110f96 0xa6c29780530692)) (q (w 0x1e3c3ff88e712d2 0x17844b2863103ae 0x1e4a329c29b0a5e 0xd2432987951226) (w 0xd7c1b482c711ce 0x25941b742c783ae 0x14bc14d82c7062e 0x178446885e100a6))) (q (q (w 0x17ca14dc29b0a5e 0x14bc2f082c788f6 0x18c43ce46538536 0x177408f842c8cab) (w 0x85c15782b11022 0x7644758293044e 0xee432a883504ee 0x11c4241836f0776)) (q (w 0xc5c2f081970be6 0xa6c299852f00a6 0x11c42f943bb8ca6 0xa6c29785e10ca7) (w 0x256c26a882e8cb7 0x1f841a489330d43 0xe0c32181ea8f2b 0x6f2321c31d0702))))) (q (q (q (q (w 0x16d42c680af00fa 0x2a23e5c51b0a3e 0x1f2c1a1802b00fa 0x402f86cf0fde) (w 0xeb436b87390c8e 0x10dc25180d301ce 0x1dc40c186430866 0x1d1434186e11206)) (q (w 0x1d4c499895b0dd6 0x105c3ca83ff07f6 0x1ff43f087d50f1e 0xa040cb87850f86) (w 0xf5c1f783e9075e 0x196c029831706de 0xa6c0eb852f0a66 0x18c41dd81c30692))) (q (q (w 0x120c2f940a98e86 0x2a42f0852f0536 0xa6c29785e1058e 0xa6e3a286828153) (w 0x11321ddc90d0509 0x108422c452f91fe 0x120c04581528a67 0x191e16789288c87)) (q (w 0x147232dc22705b9 0x17ca36bc51f07a2 0x18ec3f544818902 0x108421f47958152) (w 0x20be3a2870e8f97 0x185a3cac6290f29 0x23fe271883585d2 0x243614485c30a21)))) (q (q (q (w 0x24461b4835f090d 0x1872489c56b0be5 0x4b230ec5250b76 0x1132494c011001a) (w 0x1d224b6c34f09c6 0x83c17c496f8e76 0xc09649718416 0x23bc1c64973800a)) (q (w 0x25d615782dc91df 0x9dc49dc93b0769 0x109c272845492ef 0x4a4214845a92f3) (w 0x4a43e0497b8be2 0x2054423843492fb 0xb4c3ff864692ff 0x26063d184368c8f))) (q (q (w 0xa424c1c5650be5 0x26161078279037e 0x261e02880530549 0x26262cd859d10f9) (w 0xe224c5c4110749 0x142429c498d8d8e 0x26462ac85f2931f 0xa524c9c04702a1)) (q (w 0x265607e8153004a 0x1c6a452c8a50a1d 0x1cd438e496f92de 0xa6e14d87188e3b) (w 0x1c662cc83490a7d 0x265e3f084e31009 0x26660e1810f0549 0x532389c7350e25)))))) (q (q (q (q (q (w 0x196a39ac1510046 0x196e14a8293055e 0xe724cdc1d90541 0x234c40a499d863a) (w 0x17ac17982a0933f 0x268e18e85129343 0x112c289882f0dd5 0x1bae283834f0646)) (q (w 0x10fa417c2471135 0x1764148489b8202 0x269e210889a934b 0xa92327c64f0001) (w 0xabc17c49a983b6 0xbd617b82f49357 0xa52109c21305b9 0x92c15049ad8376))) (q (q (w 0x204412482a48497 0x17fc10b89af84ee 0x141c29349b18b92 0x266e2f7899a9367) (w 0x26aa4dac5ef1021 0xa524dbc811135e 0x18bc401493d927a 0x26764ce87d28c5f)) (q (w 0x1ada4dcc2b10bb9 0xbd440846b78d72 0xd3c28385289377 0x23fc4698448937b) (w 0x26dc14949bf89c6 0x97c3a849c184ee 0x26ee2f589ba9387 0xbce17985eb1021)))) (q (q (q (w 0xa5421f8335037d 0x10442aa83a2938b 0x272605f85dc938f 0x1c6a4e5c04f0541) (w 0x142429b471b8e76 0x25fe20b897e8e77 0x19ea4e6c027087d 0xd9c4e3467b8d72)) (q (w 0xeb447486bc8d73 0xc8c3f746bd865e 0x8a40df48e98faa 0xac40f49c78052) (w 0x271e0ca89c6903f 0x16aa302c5830c09 0xc5c1b9457f8afe 0xdc618b837086e7))) (q (q (w 0xdba285c31b0a15 0xc64216436f862e 0xd1e18a8346885b 0xd121a1c3150685) (w 0x65c0ee4345862a 0x6fe0ca81be83bb 0x7020dec1950379 0x179440841c1832a)) (q (w 0x25962f189648b57 0x20ba4d3c465134d 0x15d42c3482f832a 0x72e0c981ca8b0f) (w 0xcba0e6c1930399 0xc441ad432f861e 0xd66188835886b7 0x1682196c30f0659))))) (q (q (q (q (w 0x1e2445f45a18aee 0x1eb63bb87ac917f 0x25b24dec5431379 0x17bc496496d822e) (w 0x261610a8984925b 0x262224ac3bd0929 0x193400049898aee 0x191632280008c9b)) (q (w 0x822000c64b0001 0x1a44104464b8d1e 0x82634a82088d1f 0xeb2348c6d30759) (w 0x1b6c1d646958db2 0xeb636e83ac8da7 0x171a248c6f70921 0x1d1433c45c78e6e))) (q (q (w 0x12463a284908cf3 0x19ba2e3c7410b8d 0x1cf4325466f8e16 0x1a4639e86908c97) (w 0x1a3a322c73f0c89 0x1ce4361468f8e7e 0x639780008d87 0x1a52104c72f0411)) (q (w 0x1c0435f46958e5e 0x1b6638086fc8d7f 0x1b4a326c7010c99 0x1ab433146d38e02) (w 0x19de35686768cc7 0x52340c6ad0d01 0xc6400a43b7876e 0xc5618a80148633)))) (q (q (q (w 0x5218bc3170029 0xec400a431b8636 0xef61de80148763 0x52356c7b90029) (w 0x1f1400a46db8f42 0x1bde3e380148dbb 0x5237ec7bb0029 0x4c1df40158eda)) (q (w 0x1c063bc83be8027 0xefa004c009077d 0x1dfc380400f801e 0x142e0cd850a877f) (w 0x1ab218dc19b0635 0x1ddc36d46ad8ef6 0x1b763c386dc8db7 0x1bf237bc7890ded))) (q (q (w 0x1da400a46fd8efa 0x1c06496829e802b 0x1baa24ac5c90929 0x69448646eb8a86) (w 0x48c08f86da8e17 0x1cde0d285148e5f 0x1ce60d288910509 0x1dc235cc0790d71)) (q (w 0xcd41d2473d8582 0x1d06208873f8ac2 0x1ce644e87110e71 0x2400780130f81) (w 0x47c18a47458ff6 0x47c3e0476d8246 0x17bc29d47798246 0x196c150477b83ae)))))))) (q (q (q (q (q (q (q (w 0x24f416e82928efb 0xa52300c5d50c02 0x22323bfc1b504f6 0x15bc1d147a185ea) (w 0xf1443e47b98822 0x14442898575043a 0x107c1a8891a878b 0xa523ddc449089a)) (q (w 0xc623e2c2770366 0x14e23e3c8b703aa 0xc22446c5a303ae 0x93405348918572) (w 0xb414840a7848e 0x2372486c98504f2 0x10e2496c41b0832 0x12ac06c813712a6))) (q (q (w 0x237e46f838c92a7 0x227442c88bb050d 0x7140e386a6850f 0x9e448682928d4f) (w 0x22d626788b4930b 0x13e24e7c0d5026d 0x213427c44d189a2 0x213625184cf116a)) (q (w 0x13e24e8c4a30865 0x275625189d3899e 0x4ca268c4a309a1 0x10d24ebc0cd0222) (w 0x1c0c42c8837102e 0xa5a4ecc4f90e0a 0x277606389db833a 0x82435549df84ee)))) (q (q (q (w 0x27740f74209858a 0x1aae471866b026e 0x2624e9c4a513a5 0xc41a249e187a6) (w 0x27961e7874493c7 0x279e26281070879 0x19324f4c4c110d5 0xbac30b49eb8192)) (q (w 0x16c08a813485d7 0x1d3c33d817c93db 0xf4c015834493df 0xf4e08381790882) (w 0x25f24f8c4610879 0x8e430a497d8256 0x8e430d49f3846a 0x31c09b4235846a))) (q (q (w 0x276e13b89da93eb 0x16c09a803d03d5 0x161a4fbc6870ce2 0x24624fcc6910e4a) (w 0x15d44fc49fb8832 0x27f60ce81ea93f3 0x27fe20086910dbd 0x28062f6836308a9)) (q (w 0x1b02501c21d0b0d 0xc3c00e832d0c9e 0x10842308458803b 0xc441878922865b) (w 0x4ac09486dc8d83 0x64c0c881ea9247 0x64e01f85288323 0x281611c82331365))))) (q (q (q (q (w 0x281e03180dd026d 0xf961ef83e50a49 0x282616982d10ee1 0x64a505c2d3112d) (w 0x141c2874193807a 0x283e0ac817e941b 0x1912508c3f711c9 0x284e4f681350222)) (q (w 0x1002169c2d30769 0x12ca1d4c3ab0752 0x246c37d80cd0192 0x27c2200c8e50d2a) (w 0x1a6439449f18842 0x184a394c5751406 0x185a2bdc57b0aee 0x143a501c2e30bf2))) (q (q (w 0xd8c29b43c7878e 0x285e2108440942b 0xb8418182ad02fd 0xb864f6891b0d26) (w 0x184a50cc2b90605 0x286e26c84fd07b6 0x4da50ec0310629 0x8dc5074a1f80da)) (q (w 0x27dc4ee8136941f 0x10d24eec67100b6 0x7ba05bc0cd016e 0x21924fbc1a700c6) (w 0xc1a510c42108c2 0x19bc0994a2385ca 0x289e08486dc944b 0x1a2609b868903dd)))) (q (q (q (w 0x7ba514c5bb1435 0x11024efc13713be 0x2872515c421020e 0x1a1c4ef4a1d832a) (w 0x1cb42d049df8ce2 0x15d42bc850e945b 0x15d62fc86148a1f 0x15e621f83cf0991)) (q (w 0x168230ac013062d 0x203409a4a2f8e66 0x94c12c86969463 0x169c0ec85389467) (w 0x13f4365838c946b 0x1abc41b86168d97 0xc1c46581ec946f 0x28e626e88029197))) (q (q (w 0x28ee2f8897d08b1 0x9ec07a893d1389 0x4ac22d49c59072 0x279251ec5f106ca) (w 0x10f421f849b06ba 0x4a407a80c512f6 0x9dc51d8a3d0f82 0xc0a4f2c4211072)) (q (w 0x22444ef4a3f8d6e 0x236427f48918d6e 0xb9c161869691b3 0x277e183830905c6) (w 0x28e640086251471 0xc0a520c6251001 0x290e15e8a37946e 0x1be417185f90966)))))) (q (q (q (q (q (w 0x7aa522c69110fa 0x25c434382a90386 0xc41c481bf0da2 0x28ac14b831d033a) (w 0x12943b782d9020e 0x236c1e083f7148a 0x1e040ef845f0692 0x152440087bf0ff2)) (q (w 0x200c13b85f10fda 0x96412984a11482 0x117e210842f0f5e 0xc0c0b482ad0411) (w 0xba433c86b302fa 0x43c09a86670cd6 0x285a0b4c7f90f02 0x1c3418e867113ea))) (q (q (w 0x278a368c4fd0d96 0x28ac2778297075e 0x12943b782d9020e 0xf041fb8a45091a) (w 0x13cc217845f0da2 0x20043df87f90f02 0x128413b87ed0a92 0x200c129825902d2)) (q (w 0x1ebc3e9806d1482 0x281c20041698502 0x117e33889dd026e 0x17e422f874f0c2d) (w 0xb641fb887d05c6 0x128c191876f0d96 0x5a43ec84a90956 0x1fe43c0825304b2)))) (q (q (q (w 0x1fb42a488010f7e 0x200c13b87d300da 0x10020b4c7af1482 0x4dc4fb81ed007a) (w 0x1acc33588e3026a 0x1b4c37c84b313be 0x117e03685490d22 0x1aac4a4c2e91291)) (q (w 0x117c252876f05b2 0x1efc3fc8781085e 0x1b43f685491002 0x684110851488bf) (w 0xc1c18482e3058a 0xb6435486ab0d66 0x128c191876f0d22 0xfdc22f87d90956))) (q (q (w 0x1c3438b84fd0782 0x1fe414081691122 0x1fb42a488010f7e 0x200c13b87d300da) (w 0x2720b4c7af1482 0x1914170865f07c6 0x237c46c8327007e 0x2cc33d86b70a92)) (q (w 0x1c343388135026e 0x21f2059c06d09f2 0x55424842c59406 0xba44e3881702ee) (w 0x20dc16c84c5052e 0x59424843e38bee 0x1adc17488170606 0x1b43388137106e))))) (q (q (q (q (w 0x106421941658bee 0xf8c4fd87d888bf 0xfec16281650ede 0x96406380b307ee) (w 0x20dc09b825f04a6 0x1c0c338889110b2 0x5a427c870d0e0a 0x9dc51c8a411006)) (q (w 0x1efc3fc878103be 0x152440087af0fbe 0x2ce3e9806d0fda 0x100414b803d12b1) (w 0x4d409b8a07018e 0x4da01ec66b11c6 0x11844f241658de6 0x8242fc861882d3))) (q (q (w 0x275c170830307ce 0x19ec33886b705d2 0x94c38188370e1a 0x1fe43c0828104b2) (w 0x1adc46b83e38f7e 0x18c0b487d90e1a 0x1adc33d82e08923 0x1a4c2fc86190e9e)) (q (w 0x16c03189d71236 0x1456174825904a6 0x199c30cc8370c35 0x1fe43c082e90a2a) (w 0x21b430d45158f7e 0xf7428a86a9860e 0xba424884fd07b6 0x14560b487d90956)))) (q (q (q (w 0xc1c12982590589 0x1c3438186b7106e 0xba428a89ff09fa 0x1fe43c084a30952) (w 0x5a43ec83750f7e 0xba44ec451580ce 0x131c25d87448d57 0x96404e82e09123)) (q (w 0x246c33087f904a6 0x124446b87810f7e 0x19ec35580cd01b2 0x13e438686b70ce2) (w 0x18c02d80670a2a 0x1ebc520880309ba 0x1f7c05981690fb2 0x14563388a068923))) (q (q (w 0xb821f1c70d07c6 0x19c433d8a0713ae 0xba430d874f0d6e 0xf8c27e83db07ba) (w 0x1fe43c0825304b2 0x6840f343e38f7e 0x43c15482090386 0x4d416f82e305ce)) (q (w 0x19c434383070612 0x17fc30741e78d6e 0x236617486a88cc3 0x79c38684fd07b6) (w 0x1e0414084ab07c6 0x1f6413b85f10ff2 0xf8c0f348df82d2 0x1c34338813701b2))))))) (q (q (q (q (q (q (w 0x1e0414088df09f2 0x1f6413b85f10ff2 0x213c16243e382d2 0x97c129825913fe) (w 0x237c01e894891bf 0x12a4255876f05b2 0x1efc3fc87810946 0x27201ec2771002)) (q (w 0x27b450982e10cbe 0x79c12f825304b2 0x4dc50380b701b2 0x19c433d8859026a) (w 0x13e438687050d6e 0x1f6424883e3007a 0x17c413b84dd02d2 0x1efc3fc87810502))) (q (q (w 0x1f7c52088030fda 0xf605983750f5e 0x2002059c96f0c35 0x108450041698c72) (w 0x5a401e41e788c2 0x10142058744807b 0xf8e31887d485c3 0xac44bb449180da)) (q (w 0x4a424a83170c0a 0x116422a85dd0256 0x108423186310c52 0x261224ac2770bc6) (w 0x177424c86050562 0x18c431485530a16 0x12662f1842112ca 0x10f421f83cf0689)))) (q (q (q (w 0xf2002c00501ea 0x142c24a44918922 0x9dc4b284990aa6 0x85417c82a091bf) (w 0x12524a4c1970422 0x201224ac8df0b02 0x18c431488df89ba 0xb640df83b492b3)) (q (w 0x1acc50c496f91fa 0x4d4356866b12ee 0x2616087812b0252 0x27044db890d05f1) (w 0xba44c285ab135e 0x252424a890d8fba 0x77c13b85e30c52 0x128c16289329293))) (q (q (w 0x1b0427c825304b2 0x1c1c287819103da 0x1c4441b86571282 0x19a4333866d0cd6) (w 0xa8408781c3026a 0xfec1fb82771022 0x6462a483230d96 0x143e1da8977037d)) (q (w 0x258a360c5a70a79 0xae44db8303021e 0x64416f89710a1e 0x25240c8c1df0c52) (w 0x1fba383c5e312b2 0x59418349498c62 0x1c1e383894882cb 0x27b44eb8a071235))))) (q (q (q (q (w 0x124438383e292b3 0x27f44754707807a 0x1b6c33681030cae 0x4ac09481c3026a) (w 0x178c40882a1021e 0x25c44b7496384ee 0x254c3b587b10c4a 0x1e8c4a9876b12c6)) (q (w 0x1ddc2a484950f4a 0xf8c0ef87070f56 0x177224ac03d0922 0x108424c85830b02) (w 0x243224cc2770bc6 0x126431487a50bc6 0x178c0c8449983be 0x6464a484990996))) (q (q (w 0x1dac4b8896f0f61 0x254c3b5896312a6 0x6443d587a30a92 0xf8c0ef84990c52) (w 0x646248803d092a 0x124626c84cf0da5 0x125625580d913b1 0x1c0a20cc41913a1)) (q (w 0x118c21e44998c32 0x218427c45838842 0xf431e81908c33 0x6640ca82908323) (w 0x4dc40684fc8e0f 0x1da416887068f47 0xd741b286148ed3 0x22641a383a08c2b)))) (q (q (q (w 0x1eae42d84388f4b 0xe6a285c5810a15 0x10fa2c0c3a3004e 0x216c21a486181ea) (w 0x244a486c4f91133 0xf40c8846d0bc6 0x244e04a81788323 0xf44a4c6310fc1)) (q (w 0x137446c403d8322 0x271c2ed82968323 0xe1c1ef84fc91b3 0x95c51143df87ee) (w 0x258e502830692a7 0x13f24b7c34908a9 0x13f226dc3f709b6 0x1b9c21943e587ca))) (q (q (w 0xf6429249858e2a 0xf961f289b787b6 0x11524e3c1cf0541 0x155429b44eb89d6) (w 0x155c44649d18b46 0x14dc3ca8538911b 0x10b22efc5df0c22 0xffc27e47958182)) (q (w 0x2bc010809893bb 0xff427d4021815a 0xff607c82928133 0x186a27dc36312f5) (w 0x17bc4d449df8e9a 0x278e2de84489353 0x279627c884b0891 0x27b609388b708b5)))))) (q (q (q (q (q (w 0xdc24fac0790631 0x116c22c837187d6 0x27924fbc5e30852 0x1aec19749fb8942) (w 0x24f40df46bb92ae 0x1102500c29513fb 0x6e428e4a038846 0x209440a4a058b1a)) (q (w 0x14dc05485389427 0x286626b84fc8153 0x211e40388471231 0x1122511c5090a39) (w 0x1f40a44a39904a 0x142428d4a4581ee 0x93c1254a478aa2 0x2926210845a8497))) (q (q (w 0x9dc2f289cb0b55 0x1c0c2de8a389397 0x113251cc4fd11ea 0x13c0ee4a4b869e) (w 0x23ce47984f8949b 0x17842a885090151 0x87e10f89f8949f 0x1eec08981190c9d)) (q (w 0x1492528c8e5075a 0x17ca529c44d10aa 0x15962b28a5588da 0x229a4c8c46d1321) (w 0xcd421d4a578646 0x229421b4a5988e6 0x29260958a48914b 0x177252dc3230871)))) (q (q (q (w 0x28943524a5d8a12 0x10ec017843c944b 0x232603f88c894bf 0xa64149827b1439) (w 0x298e2b681fe94c3 0x1102532c0d70265 0x12ac21c4a6794c2 0x1354320443981b2)) (q (w 0x29a641288ec8c83 0x2112535c4d713c9 0xcdc221484588ea 0xd7c29b4a6d820a) (w 0x28562f68a1494df 0x53a538c22b0379 0x17b44324a738116 0x29d619a843e90cb))) (q (q (w 0x1c5a53bc4c50c1d 0xfac22d4a798cb2 0x118c22c43eb88b2 0xf3c21f4a7b8bc6) (w 0x9bc0fe4a7d887a 0x15e62bc843c94ff 0x1162540c25f060d 0x1084231845500a2)) (q (w 0xd0c28f4a838bc6 0x2a1e027845a950b 0x221a2efc5a30bbd 0x11844f448878906) (w 0x3ec44949e98842 0x2a2e21084651513 0x110a546c4050749 0x312547c101066a))))) (q (q (q (q (w 0x484076827b0852 0x2a4e212843c9523 0x14f254ac42514e9 0x219254bc5ed06c6) (w 0x213c30d4a998852 0x2a6e07d8582909f 0x10142b083350735 0x135c27c4a9d86ba)) (q (w 0x2a3e23c8a8e953f 0x222e08084651115 0x1162550c2df0551 0x175c28d4aa3884e) (w 0x147c538851a954b 0x7ea553c5d714e3 0x3bc54a4aa983ae 0x2a562c6852081df))) (q (q (w 0x2aae3df86310f85 0xa92556c08b0749 0x40414a4aaf83ae 0x11c02489ec9563) (w 0xecc2774ab38be2 0x2ade2f282c6956b 0x260a299c5f10a65 0xa5255cc4830bca)) (q (w 0x54255dc1b501da 0x2afe23f8abd8116 0x576215815d0189 0x23aa560c58d0a39) (w 0x3f43564ac3836a 0x157c32946ad81da 0x9e414846538be2 0xd544ad4ac5836a)))) (q (q (q (w 0x2b262f782a0958f 0x240e25589091205 0x26f41a781e10711 0x28862f68a209213) (w 0x14f62d185e70a79 0x89c2d1c0310379 0x8f40e542278a36 0x19820e5c5250a52)) (q (w 0x193a294c217059a 0x13aa330c0d301ce 0x21aa213c5e9084e 0x18c43c244eb897a) (w 0x1bae20b86ea8bd3 0xd3c4de88550899 0x21ae07e89ac8f0b 0x14824e4c2b51391))) (q (q (w 0xd3c40e4acb8b6a 0xbc44e34acd80da 0x298e0118a62959f 0x596033825f02c9) (w 0x5b6057816d0155 0x21fa568c47b1135 0x17a43c0487f8256 0x1e0619185128bd3)) (q (w 0x7ea569c0fd0f89 0x263a56ac1b30046 0x13744ec498f83b2 0x112256cc4ab15af) (w 0x19c09b486790ce 0x2ace559815080cf 0x29d256dc5db0529 0x149a56ec42108c2))))))))) (q (q (q (q (q (q (q (q (w 0xf441a140b38166 0x74e0e986c095bf 0xdba360c4251389 0x11024e2c53907da) (w 0x154c1634ae1866a 0x17944684ae38bc2 0x19641424ae58ad6 0x524045848495cf)) (q (w 0x45c09a4ae9829a 0x2bb62e9844095d7 0x12ca577c08b0295 0x16f44764af18782) (w 0x263a579ca1b07b2 0x154c2ef498f8bde 0x2bd62b688768bbf 0x2a6257bc1270299))) (q (q (w 0x15c4634a998242 0x2be60188342918f 0x29ea432c46f10c9 0x4043564a7b8842) (w 0x3be23c80ee8d5b 0x1d0254cc46f1531 0x11fc35c474188e6 0x2a62f080a88d73)) (q (w 0x2642446c5e71119 0x178452e49918bc2 0x29262f88a4895f7 0x2a7243fc5f110fd) (w 0x155c0e94a9d88c2 0x18062fd860083a7 0x27b2360c0110d81 0x2c4fb49ed8be2)))) (q (q (q (w 0x28e626a8a3893ef 0x13b627683b909e1 0x12278c27b1575 0xbc3d24005884a) (w 0x1ec3e04abb8742 0x12a41d64afd8f1a 0x141c4784aff8946 0x17a406a89ea91e3)) (q (w 0x6b60d6828881ab 0x7aa477c8ef0865 0x1aea4f5c1c700b6 0x242428946bb8bd2) (w 0x1b9445989410e26 0x141c20b89190dc2 0xf3e1e78af89213 0x246421b866115fd))) (q (q (w 0x44c2254af98bd2 0x144a580c34f083e 0x2052581c28914f2 0x1cba415c1331056) (w 0x145c1a24b0581fa 0xd3c2924b078062 0x17ac2ee45258a0e 0x44c2244b098bf6)) (q (w 0x1dc0ea81fa9617 0x44c1aa88dc961b 0x23762f48815088e 0x532225c34f0895) (w 0x2ac2587c12101da 0x1e124fec10113fa 0x135c3f14785821e 0x1c4438547e389ba))))) (q (q (q (q (w 0x3d43bf80049623 0x11402484568eff 0x17b41b189789627 0x17dc26f861292f3) (w 0x2c5e3628358962b 0x1102411c2731045 0xf0427c4b198bae 0x17a44954b1b89fa)) (q (w 0x26262f489889257 0xf12353c5e90d4d 0x17a44ab43c58bd2 0x62f4800092af) (w 0x24b2322c5e90c89 0x17a4327492d8bd2 0x246e2f4891a8c9f 0x1a5a326c5e90c99))) (q (q (w 0x17a434c46978bd2 0x1a4e2f486928d33 0x1a3a325c5e90c95 0x17a43dd468f8bd2) (w 0xb162f482c48f77 0x28ca43ec5e910f9 0x17a41044a338bd2 0x25662f489588413)) (q (w 0x72200c5e90801 0x17a4394401d8bd2 0x29462f48a508e53 0xc0a2f4c5e90cc1) (w 0x159c43b466185d2 0x2c7e4b881c0963b 0x2c8607580f70f81 0xba426e8951121d)))) (q (q (q (w 0x2c9658d83ac9647 0x2bc4593c6950df5 0x5fc01d864e9653 0x3840b380cf02fa) (w 0x5f401d817e819f 0x34c2f481590077 0x19dc37c80cf15e2 0x2c6c1ed83ad0d22)) (q (w 0x19e42bb84f909fa 0x33e35a87090d5e 0x2332070c49309dd 0x15c443b46918ac2) (w 0x168448d872c9657 0x201c47683e106a2 0x27fc12e887c8e5b 0xc0c55580ce84bb))) (q (q (w 0x22d430b85f91646 0x33e26e82e90c36 0x1d4a591c8290549 0x2aa596c7d507fe) (w 0x164411485b907e2 0x33c51f874e8453 0x73c15240cf85d2 0x183c29485c90baa)) (q (w 0x8ac11185b8947f 0x19764ab865c965f 0x19cc507407180e2 0x283e326891b0d2e) (w 0x24324ecc4d513b1 0x186a598c4cd0946 0x1dc0a84b3389aa 0x2cd646487790f82)))))) (q (q (q (q (q (w 0x1bf252bc50714ad 0x1f940098009001e 0x2cde32783ac8fcb 0x2ce61fb834b070d) (w 0x10a42f8812908b1 0x2cf60d282889677 0x2cfe0fe802503f1 0x20aa299c1270a65)) (q (w 0x45448d4b41822e 0x2d1611c85a09687 0xa8c47dc1cf11f5 0x1e825a3c5e5053e) (w 0x188247dc29f11f6 0xc7c59b462185ea 0x2abe2f78aae9693 0xcdc07f84790885))) (q (q (w 0x2d3608484409697 0xdba5a7c5c31209 0x6940f74b518092 0x2394361835896a7) (w 0x1b0e09382a486b3 0x54a559c1251565 0x15925aac1510172 0x293415145658bc6)) (q (w 0x193c58b4a4d8542 0x28be34c8a2e962f 0x192615483490c91 0x168e28e85a30a35) (w 0x264a5abc0f70291 0x3ac18b404f809e 0x264e0c1814b01ee 0x11024fec27713f9)))) (q (q (q (w 0xafc34c49a39346 0x2d6e57f8b598576 0x209441b8817100d 0x2126424830096bb) (w 0x2d7e13982750d4d 0x1a4a465c06d1195 0xc8c4784b618b3a 0x1be32e806e96c7)) (q (w 0xa4232ec1171035 0x1b40f745cf8b9e 0x14e0298a8696cb 0x2422543c47110ed) (w 0xa6c4d949098a8e 0xcac46e4b6791f2 0x120c43b4b69886e 0x1ffe31887fe96d7))) (q (q (w 0x2db60e5864d0cfd 0xc225b7c3450875 0x69414246198c32 0x2dce191843696e3) (w 0x2dd606f8323050d 0xd3c20e84df088d 0x2de63268a3296ef 0x6860d0825903dd)) (q (w 0xfec1c683c309fd 0x2df615c866096f7 0xfec19083c709fd 0x174322869c96ff) (w 0x1fea5c0c26100ca 0xb8c2ba47fb8ffe 0x44c08c864e8aeb 0x2e0e25484fe8fff))))) (q (q (q (q (w 0x1a5a5c2c68f0cf9 0x25aa5c3c2e705c6 0x22c3dc496b820a 0x2e264ea89f88f73) (w 0x2d5a5c5c5bb0a4d 0x9042934b5780fe 0x3fc0a7423b8476 0x215e19188568a4f)) (q (w 0x10ca5c6c0e71235 0x12c21e3c329078e 0x184a258c6950df6 0x8cc0e64695906e) (w 0x2bfa37dc1eb03de 0x17d43094b8f8ffe 0x9643494b918c1e 0x2e5616888969727))) (q (q (w 0xdee00d837b0d75 0x161a5cbc2c10515 0xa2a110c28b0442 0xbfa5ccc2bf0352) (w 0x1e436e42ff9466 0x2e7607c88ac9737 0x26c25cfc64f15fd 0x76c29d49b18ff6)) (q (w 0xbc40cb82169743 0x1fec15182a505de 0x14f62aa853c9747 0xa2a12ac2550d25) (w 0xbaa0cfc19f057e 0x17dc1d642eb8bf2 0x186c30b83e1174b 0x694110870a974f)))) (q (q (q (w 0x2ea650587548443 0xaae2fc82ab0c2d 0x9525d5c3d909f9 0x1584290425584b6) (w 0x1bc0f5425b8b12 0x246c34982550466 0xb940e6406f9556 0x1bc0f442558602)) (q (w 0x1aea037caab0d4e 0x7a621a84370786 0xa82180c7e30fd5 0xe223f5c199032e) (w 0x1b725d6c35100be 0x2ec608f8baf8246 0x2ece284854f0a35 0x1c0210bc7fb042d))) (q (q (w 0x1fec16647018ff6 0xb263fd82c8859b 0xbd2417c7fb105d 0x1fec47042f58ff6) (w 0x26ee3fd89ba91c3 0x223d0c7fb0f41 0x1fec00740098ff6 0x4e3fd8012801f)) (q (w 0x14a230ac7fb0c29 0x1fec5a345298ff6 0x28fe3fd8a3e968f 0x23ea310c7fb0c41) (w 0x191c14c47fb8ff6 0x1886125862091f7 0x23ea5dac0130db9 0x15bc4c548fb8366))))))) (q (q (q (q (q (q (w 0x6c4560498b8116 0x6c454a4ac18ac6 0x141c2884a958ac6 0x240078bb48a23) (w 0x2bbe23f8aee976b 0x2ede15d82bf0d2d 0x14823dcc47f0f71 0x65414a4bb98b12)) (q (w 0x11fc4c541998332 0x2eee28385129317 0x23842fd85eb0c41 0x9dc44b8199127a) (w 0x9bc2b781fc8bf7 0x1eb417a89c68c43 0x1ddc2f5827705aa 0x6bc13481f68f5b))) (q (q (w 0x2ef602282a105ea 0xbdc17a82c91111 0x22e60ea88b89113 0x2efe045847f029d) (w 0x1ee25e0c4d70f2d 0x48c44747b98692 0x98c1348216911f 0x299608b8a649787)) (q (w 0x10da172c2e510f9 0x6d41da4bc58bd2 0x21c40d78ba2978f 0xbd43fd4bc98532) (w 0x2f2e08b87648ff7 0x1b724c5c31d1315 0x7c0f44bcd83aa 0xafc0d4828483d3)))) (q (q (q (w 0x2f4602281f6979f 0x1dea177c2ef042d 0x2f4e55785d90aae 0x111a5eac277155d) (w 0x17643bd47b98f72 0x1d925ebc55d155e 0xeb25d4c7571752 0x275458d87ff07b2)) (q (w 0xc4426a80dd09fa 0x2f6e5e181fc97b3 0x26ba177c2f105dd 0xc945a442f18bde) (w 0x33406e864e864b 0x238412381f69693 0x168612085a097bb 0x1c4442c8507078d))) (q (q (w 0x2f7e2dd8616878f 0x2abc1c9827d17b5 0x2f6e2b781d717ae 0x26361a7898d088d) (w 0x1df2577c18715dd 0x23ac3ba477d84ee 0x21544de4775832a 0x271429d4be18896)) (q (w 0x15c423e85f2938b 0x1dbc06c876288fb 0x2f9632a879a97c7 0xa840e782c9112d) (w 0x9dc40185eb1112 0x14ea5f3c63b1113 0x18ac3cd4be9930e 0x1dd45f3879f17d7))))) (q (q (q (q (w 0xa8417b830097cf 0x179414982c9039e 0xe7a180c2771112 0xc045e04bed863a) (w 0xc063ba844517ce 0xa840fb822505e9 0x30437b41f78bd6 0xac4285862b0bba)) (q (w 0xb742d589cb03ae 0x1794561865b0efa 0x6cc13b893d0526 0x31c317863311d6) (w 0x135c3f34be785f6 0x1dcc06c876697df 0x1dce06389c1117e 0x179447581b30c52))) (q (q (w 0xbec0638be717de 0x1e7c5f58bc097cf 0x31c271830117ce 0x2f0645688008603) (w 0x2b4c3bc4be7818e 0x524280814e95a7 0x1f4c191898d00ae 0x2b4c5ea87f3177e)) (q (w 0x140656187ed082e 0x20dc32782e9174d 0x1c0c480803f078e 0x190425589e50e0a) (w 0x2f543f985010fce 0x2f8c07180d115a6 0x1efc3f68be70ede 0x31c5618301082e)))) (q (q (q (w 0x11f454f87e8974f 0x16ec289843111d2 0xa8416f86170fde 0x1dd445682c9039e) (w 0x9dc14985e51586 0x10c606388eb033a 0x18c43f788e90a25 0x2b0c23e88ff0b76)) (q (w 0x23dc3a688eb033a 0x43c40a86ed0e22 0x31c2f286111382 0x19043f44a9f85f6) (w 0x10c454f86310ee2 0x23dc38887030e9a 0x43c40a86ed104a 0x31c5d385e51382))) (q (q (w 0xc06308830105f6 0x1c2440a8bd9088d 0x2f92218c41711ee 0xbdc40243018602) (w 0xa4c16481cf0542 0x9dc45688890bca 0x2e9e49e87fa953f 0x2f8c5dfc7791375)) (q (w 0x9dc49e87c51006 0x30418c4bd9818e 0x75c5f3c50b0bba 0x26ec17a89cb0542) (w 0x24f40d987730c02 0x2a7c5ec85e511d6 0xbec06382771586 0x31c3ba8301107a)))))) (q (q (q (q (q (w 0x7cc31f877c8603 0x23ac2f286330902 0x1206505880083e7 0x1ec23b9c0c70f5e) (w 0x9dc14988ad05a2 0x47c50586dc907b 0x2702505c72f0246 0x2f6613b893d1746)) (q (w 0x282e47581b31415 0x2ea406c8a090ed5 0xa4c41e8bd91416 0x31c13b87730bca) (w 0x1a343cd47738c22 0x73c47d468d8ee6 0x2f8c17989a10ef2 0x31c40188890f5e))) (q (q (w 0x1eb43d942f384ee 0x1d5a3b9c16305a2 0x1dac4dd80d90e5e 0x2b3c323472f8f66) (w 0x6cc3b9872f0eaf 0x17944758293127a 0xbce063827705e6 0x1e6c3cf862d0f21)) (q (w 0x1dd4180868d05e6 0x18dc40042f3818e 0x10dc1c1899c8603 0x19c442c83f50262) (w 0x205437a86ed1472 0x105c087804500a2 0x1c44288438389aa 0x161437687ed033a)))) (q (q (q (w 0x28fc40a8bc7076a 0x2004250811705b2 0x1fcc16f89d912e2 0x13541c18bd5053e) (w 0x75418087e70912 0x3c408187630f82 0x11142178bc101f2 0x18443c182fb05e6)) (q (w 0x140627185008707 0x105c32084ab1131 0xf9c2dd83c48c5b 0x23fc175861b078b) (w 0x1c443a683050302 0x67411886b70cf6 0x1bd437688f70572 0xa4c14a88e1094e))) (q (q (w 0x45c400897f102a 0x14043b184e305d2 0x1efc13b8ac30fda 0x1dbc31687e70f06) (w 0x1a361478bdc8a03 0x295c453898b0fa5 0xed43f6819d0a0e 0x754400868d178e)) (q (w 0x1f043f98077111e 0x2b4c07e80ed17aa 0x18b43f38783082e 0xf9c01a8b368d1b) (w 0x10dc30d801b02ae 0x1d34098817d0302 0x23dc338867b10b2 0x12bc25386f50dda))))) (q (q (q (q (w 0xba408b897f102a 0x1404346876309c6 0xbcc20b83830ede 0x2ef415243838f7e) (w 0x3c408187c103aa 0x17ac3c182771112 0x2e9a280c3831006 0x1a363c1827715a6)) (q (w 0x3b43bc88b90f81 0x1a3613b868d01fa 0x17742fd84970f29 0x1114217850b1002) (w 0x17ee56185eb04ee 0xbdc397c8e11001 0x9dc2fd81d71592 0x1e0c13b8ba70f06))) (q (q (w 0xbde17d8601112e 0x2e42fdc9730219 0x1e46222842f0ee7 0x6bc14887830e5d) (w 0xbdc3c887fb135e 0x200c2f585010d1a 0xa4613b87830706 0xb240d98bb1135d)) (q (w 0x2e741fe877511d6 0xbde2f2827701f2 0xbac30d848f0789 0xc140be818111fe) (w 0x1adc33d87110e9a 0x205437a86ed11ee 0x1fbc3e1899712fe 0x8c40e782a105be)))) (q (q (q (w 0xa4c0ce82b90592 0x1dd456188ad11d6 0x18442f28277088a 0x91c5e8812c8707) (w 0x9dc16481cf0542 0x29404e43c58bca 0xeb425886631472 0x90c1f3830f0786)) (q (w 0x60421b861b091e 0x21643a6813102fa 0x1bb447b86710cf6 0x138c4bf88150dea) (w 0xb7c47380a5882e 0x3c409680331396 0xbcc222810f0706 0xe0e14882f702c6))) (q (q (w 0xbe43e3831b0af9 0x7545ec80f10206 0x16ac4d782a5032e 0xbec13b86110706) (w 0x2a7a1c1c2910bca 0xa3c1e243fd8eea 0x16dc0fe43c581e2 0x1f5c18e8571073e)) (q (w 0x12c62838a57114e 0x156c0fe85af1155 0xbd43f884b10fee 0x272c0ea8987008a) (w 0x2f1c0ce81af025a 0x105c22283c5076a 0x24a407885e504ee 0x6bc4dd44b1888a)))))))) (q (q (q (q (q (q (q (w 0x75416486f7076a 0x12c44d782a5032e 0xe0c1fe80f10206 0x179413b82f305ee) (w 0xba456c42f78522 0x48c0f980150dfa 0x7ce47581b3023e 0x17d4271899f11fd)) (q (w 0x2b0c2f2850b0bba 0xe4c1b7438384ee 0x7f445586331222 0xe0c1fec55b0be6) (w 0x1114217812d0182 0x2cda1c1c10f0bca 0x6c0ab83e7061e 0x5f40c084370c36))) (q (q (w 0x19ec42c874d0262 0x1bd437688f70ce2 0x25fc40a84af094e 0xe0c01984e3014a) (w 0x238441788e70496 0xb7c14e865b055e 0x43c2f282fb082e 0x7cc47582770526)) (q (w 0x296179829105ee 0x73c0eb886f17cd 0x2944e582a103e7 0x2b0c47582930366) (w 0x29614885e504ee 0x18b43f286331769 0x541de83b1076e 0x2e409180fd002b)))) (q (q (q (w 0x10bc05280b90bf6 0xbdc14882f3088a 0xa7617c87ea814b 0xbec0528211042a) (w 0x29630882910bca 0x5607e80ed0029 0x18b41c1c63b0fd1 0x26c42ee43e78ee2)) (q (w 0x4340d7850b017e 0x23844bb83b5178e 0x7545ec801507ce 0x2f544d782a5032e) (w 0xbcc2178611014a 0xbdc14885e504ee 0xc6c18c85dc802b 0x22fc08f81230c02))) (q (q (w 0x18242ee40a584ee 0xff42f282770a16 0x20bc37b824b0182 0x1df415782f511c2) (w 0x2b0c222842f0542 0x29413b893d0526 0x7cc2f288eb0366 0x9dc1498ac30bca)) (q (w 0x1f5a052c8eb0366 0x156c2b887f714ae 0xbd441787f103fa 0x272c0ea8045055e) (w 0xa4c49e819d014a 0x105c3ba8ac311d6 0x7dc37b40a584ee 0x2e413b80fd0272))))) (q (q (q (q (w 0x4e605c812d051e 0xed437b81af05e9 0x9dc150813912ee 0x25ca09cc0b90bca) (w 0x238436e81f381fa 0x29409c81cf0172 0xbdc00a82f305f6 0x1b7209cc4450522)) (q (w 0x1bdc18d83191612 0x2e413b813912ee 0xa4417b8015014a 0x43209cc2f305f6) (w 0x7de05c80030246 0x1e24383862305b9 0x7dc09c820d042a 0xbec179842f014a))) (q (q (w 0x4e600a82f70522 0x83614988e10cb5 0x121a125c2fb12e1 0x14842f981ff072e) (w 0x177216ec5670c56 0x92c16e850b0c3e 0x111421780ed017e 0xa92125c5e504ee)) (q (w 0x8b41258a63179a 0xabc4708217044a 0x65c1068bd5051e 0x16ac2f289af054a) (w 0x1bda125c27705f6 0x142c3fd82171392 0x25dc1da8bc7035e 0x65c0ea820d0496)))) (q (q (q (w 0x2f542d589af054a 0x179417b80150272 0x5613b82fb0522 0x10dc191826d0fa5) (w 0x138c40a86ed10b2 0x75402289a11006 0x43c5ca80f10f82 0x1fb44098277082e)) (q (w 0x2f2209cc2d1178e 0x6bc177424b84ee 0xa9414f85cf04db 0x92c07887c103aa) (w 0x1ebc16888130272 0x4b209cc2770f06 0x111443a82ef1396 0x11141e283b5035e))) (q (q (w 0x1dda125c0f101f2 0x9b436d42918ed2 0xa9416481d5076a 0xa4412585ab135e) (w 0x179441e80f10206 0x9dc17981630272 0x7cc3e04139802a 0x111421780b903ee)) (q (w 0x22ba0f9c7af0902 0x92e167864705de 0x75415b80bb0f81 0x1724457829f042e) (w 0xed40d78ba305de 0x12040f9824b1276 0x2ee13b87830f5e 0x1ea442c847d1301)))))) (q (q (q (q (q (w 0x25fc40a84ab0dda 0x105c56180a509c6 0x2963b5810f0bca 0x10bc0528b050ee5) (w 0x271a052c0bb088a 0xa4c49e864705de 0x1d5a0f9c5e504ee 0x18d436e424b84ee)) (q (w 0x2e40fb824b12ee 0x179421780a503e6 0xc2c38340a58176 0x179405287770fd6) (w 0x23843d840a58176 0x2fc2be821683e7 0x2f1c36d81af0a16 0x8340f98977076a))) (q (q (w 0x65c4d785ab17aa 0x2ec2f282a503aa 0x6bc1da41f384ee 0x65c0f9824b1746) (w 0x2ec2f280a5054a 0xbcc13b80150272 0x2d440fe401597ca 0x85c1348bdb014b)) (q (w 0x1dec2f9824f07da 0x176414f855b1052 0x2ee2f282a504fa 0x253a09cc4831579) (w 0x22431041f38362 0x8362d3853883ef 0x92e13181d103f9 0x1c12136c0770f81)))) (q (q (q (w 0x158c28e4291878e 0x253c10b42b78b12 0x9144708ac5134a 0x1b72122c1fb03fe) (w 0x144a168c07f00ee 0x216c48c42dd930a 0x912179c4ab0c82 0x7ea122c1b51162)) (q (w 0x215429242f58386 0xb7619482dc85ef 0x147c28e802f15bd 0x9e40d782168617) (w 0x1b721e2c2930532 0x72a1f3c10301e2 0x2bfc1cf86810692 0x13f41f2831d07ea))) (q (q (w 0x216438e8703086e 0xff637686f1104a 0x229c45281ab13f1 0xff456388dd0656) (w 0x105c59884d50952 0x67417a41ab8a0e 0xbd620b86eb17c2 0x23dc38e874d0c39)) (q (w 0x13842cd84470de2 0x1b9c48c43fd86aa 0x1fc03b831a88fb 0x13c42b18245056e) (w 0x5540be4245836a 0x10dc141851282ab 0xa0e42c87110b8e 0x20a41f68bc30149))))) (q (q (q (q (w 0x75c5578bd304fa 0xe941f48372814b 0x75c05d42b78742 0x13841aa8a528177) (w 0xce456581fe8903 0x129e2b18083036e 0xada257c63b1001 0x48c0db83391552)) (q (w 0x12c604585690ef2 0x31c0728aef0edd 0x13c60878a6a89c3 0x186c1ed824310f9) (w 0x12a42518a390302 0x19ec3a682bf0576 0x23dc0678a6b05d2 0x105c08788150dea))) (q (q (w 0x201a280c4d50f86 0x261c18b42f785ee 0xbdc44387d48a4b 0x33c15f82bb1312) (w 0x1f0c20b84a90946 0x15f626a85e50fde 0x211a2e3c0e50c59 0xd2448e45cf882e)) (q (w 0x22c0a780c71576 0x15f42e787d50906 0x135428080bb0fea 0x111421788050ada) (w 0x1e1c25787e9002a 0x200431488010fde 0x20ac26a89328afb 0x1d9400a80df021e)))) (q (q (q (w 0x200425787e90afa 0xc8c42888068bd7 0x20945b445fb882e 0x4dc334866710b2) (w 0x77c25481ab00ae 0x20ac08c84171662 0x243400a80df09aa 0x13543fa85fb0faa)) (q (w 0x111440280bb0ada 0x1fbc3e18787082e 0x15f43b2801501be 0x17ac40084af0fd2) (w 0x24ca0d5c8010c52 0x15c4c645018a02 0x2a540d8831d03fe 0xafc4c4457d84d2))) (q (q (w 0x33c1758b1b0bd7 0x2d1c16f88b50c36 0x23dc381874d0afa 0x201426a88ed104a) (w 0x1f0c3c387e90ace 0x2ae43ea8629069e 0x15f405d87f48afb 0x5420b84450a02)) (q (w 0x1e1c25787e90356 0x135c5a041ab9002 0x1d942bec0df0a03 0x12bc3f480150356) (w 0x18062b385f28357 0x200431e81ab0f61 0xd3c5e987f28357 0x7f2304c4470692))))))) (q (q (q (q (q (q (w 0xe4e0eb877b0726 0xd561ab8355166d 0x6ac30ec6370fcd 0x17ec463898c8c3f) (w 0x17ee26a8323082e 0x2f3a310c6251005 0xa0c3a682c50b7e 0x16742cd87af0cb2)) (q (w 0x128c37a86ed11ee 0x201c17b86390952 0x105c3f985070b9e 0xc8c3df81ab002a) (w 0x187c26b85570fa6 0xbd2141c1ab0c42 0x26342fd8057021e 0xbd626a8323082e))) (q (q (w 0x28e40c183ff0ea1 0x1ebc087811f166a 0x1e0c2228639014a 0xbd43f980a58fa6) (w 0x105c26a89030ede 0x111427984850fa6 0x187c1418621085e 0xa0e3b181ab002a)) (q (w 0x2e4217ac6390f5d 0x1284254874d1312 0xd3c403890111ee 0x16242b180a50fe6) (w 0xae415f82bb109a 0x1f4c3df80cf05d2 0x1dbc2178445090a 0x1f9c20b84d51206)))) (q (q (q (w 0x1d8c31b82f5014b 0x18dc0d544858c42 0x6ac24287ec8b9f 0xb12141c283002a) (w 0x60430d83dd0486 0x1bd447b867b0e9a 0x28e453588150782 0xba442684d5082e)) (q (w 0x223c58f8b0c87bb 0x2d5c242c0eb0f82 0x209c1a345fb95d2 0x16dc5e1839f02b6) (w 0x1e0c58681ff0f82 0xb722dbc56f0116 0x70c05989890952 0x6740e08971053e))) (q (q (w 0x706283850d0c22 0x2cc48084a91311 0x7ec2db81c30692 0x1efc20b842f0382) (w 0x15bc26a850d0116 0x13e2059c507109a 0x193c57f83ad0522 0xff40a180b3002e)) (q (w 0x1e0c20b8bdb0fe6 0xae4174884d09aa 0x17ec08d811d0576 0x33c15f83dd021e) (w 0x171c3b7856f0f7e 0x14342e782fb0fce 0x111400a82810c22 0x3dc24240b3885e))))) (q (q (q (q (w 0xf7408780b3029e 0x1efc14080cf057e 0x171c3b7850d0116 0xbec2b780150fce) (w 0x6ac17a85cf0c22 0x11fc22284b08167 0xd2418e88528287 0x140c1d183a509c6)) (q (w 0x11fc0a184e1157e 0x50e2b4808b082e 0x2fb20e0c4a70ef1 0x128425d843305c2) (w 0x28fc2e881f28523 0x216414841f38c1e 0x13e449083490e0a 0x33c15c81f30942))) (q (q (w 0x15a40458783082e 0x171c3b7858909aa 0x50c3d781f38fce 0x1fb40e086390fda) (w 0x18840d580150166 0x2ce3b181ab0506 0x10dc21a832b171d 0x95c3544143882e)) (q (w 0xa465d5895a8507 0x2cc06f85010c3d 0xe8c3e940b3802a 0x15c1a483f506fe) (w 0x1c1409b895b09fa 0x1b8442c8671104a 0x111427984890dd2 0x182216ec42f025e)))) (q (q (q (w 0xc8c21b86e1104a 0x20943dc42f5882e 0x262c20b84370dc2 0xafc1ee447f8fa6) (w 0x19e40bf43dd819e 0x254c242c1590d5e 0x246c34b86730136 0xafc15d884d0c9a)) (q (w 0x1d4406782e9023a 0x171c3b787bf0306 0x2ba407380d31006 0x12262718b408137) (w 0xa2a253c20d042d 0x227442c828703d2 0x6ac31880b283d3 0x12c642588068357))) (q (q (w 0x13860d283231141 0x7ba280c89f0869 0x1c4411042a7854e 0x2e41524221913a) (w 0x16de2e188a68a07 0x13860d2832309c2 0xc922e7c2b90515 0x16944554325861e)) (q (w 0xce40dd851e8bf7 0x182649c828a8673 0x17ea270c54909c1 0x18c43d745fb86be) (w 0x1f4a311c6390c3f 0x50a315c5530aaa 0x23b42bd8aab1756 0x209441b86e70e12)))))) (q (q (q (q (q (w 0xa2c415869f0d4a 0x135420b81a501be 0x1a5c2cf86a88c67 0xcac3268a33170e) (w 0x4640898143086e 0x20ac15f82bb05ba 0x1fe420b80df0c66 0x14a20a1c4d50f7e)) (q (w 0x28216ec5ad0b4e 0xd7c1f983b70122 0x57c154874503b6 0x85c13e82b302b6) (w 0x1f02050c5ef0f06 0x1d141b38017093e 0x1a5c2fd88ab0c9a 0x163c050823103b2))) (q (q (w 0x1efc3fc86070b66 0x174451a40a18c62 0x57e2f7860f0a52 0x2860b980a102f1) (w 0xe7c357834914d1 0x51c3a8881f1502 0x2c8405081770306 0x9f415982a503b6)) (q (w 0x111427685ef0fce 0x189440182e90c6e 0x51e2d987010c62 0x25a1afc5ef1645) (w 0x5dc0a781830102 0x2c8415981470142 0xd7c0ec81db042e 0x1c0416e815f0b1e)))) (q (q (q (w 0x43c08e811b0942 0xf7415f82bb13b2 0x111427682e9019e 0x1e0c3df87f9082e) (w 0x50c3b185c70ede 0x18dc3f386251006 0x25e31886230fda 0x64446b82430909)) (q (w 0x451986970cea 0xaec426811d0c9a 0xba406783dd057e 0x34c07385c709aa) (w 0x1efc3fc80970003 0x18dc3f386251006 0x283a04bc6310c46 0x216446b84370656))) (q (q (w 0x1d3c3a386b70cf6 0x128430785f511fe 0x276415d811d0236 0xba406783dd109a) (w 0x13543df87f9082e 0x164410c86230b8e 0x188c3df87f90002 0x189440187d3012e)) (q (w 0x18ac3f686370fce 0x25e318879b0c62 0x25c050c2b9019d 0x18943cd87e71006) (w 0x25e31186310c6e 0x14420a1c5a514dd 0x21b44a841478a8a 0x5de318862082bf))))) (q (q (q (w 0x128c38989f9028d 0x9d414485010d46 0xcac15f82bb00de 0x141c0d288a70652) (w 0x28cc5b3406f8a8a 0x44c4c486a70c9a 0x2cc415f82bb0232 0xcac26a86331056)) (q (w 0x105c0d288a70652 0x27e2121c5450a0e 0x1c4438584350946 0x1bc342889d10b2) (w 0xca44768809007e 0x141c20b81a5114e 0x1be31182bf0a8a 0x1c940c9827512ad))) (q (q (w 0x1964110871d0512 0x69437a86ed0de2 0x33a0c9c5070a8a 0xca4195819300de) (w 0x141c20b81a5114e 0x1be31182430a8a 0xaec4c4848113f1 0x1c44145819f0e16)) (q (w 0x1bd437684a30cb2 0xca4037881512fe 0x6943118417114e 0x426a85070a8a) (w 0x1fe431186370fce 0x1fb43cd81770f7e 0x1be04b86310fe6 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,21103644608690191453597032849281982485),(2,8412688192242479177875),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,6235476935654773530676),(14,25390246441303524251942918),(16,515044718053547161499015979150),(29,1288081174635429895),(30,8412530502476195242009),(39,972869339471618183),(41,9076770979996205637767),(51,1261030437329993745),(55,76472970616618674243043369),(56,178283314408939000453610389508),(76,12986944728738600427537),(77,856080339214465012903877006459716937250291084029507528778751448113173),(80,851250155071479861),(82,2821381865775804532681557340453550913925685301),(83,7047444454062500708488),(84,9187550532977523703905),(89,9150346227178059522133),(91,12544200348019135275027),(93,9187518997880366186646),(103,572010483352567861),(106,14942159953224739758086),(112,1144037465621504206),(119,1031441426146336915),(156,9187383865151929393302),(161,9076843046387410657481),(163,13134568225872583925796),(170,1288114711887855638),(174,8080475631340185878675),(175,1445725305683034163),(178,2398355975300804935697),(180,2031809),(182,62870636581021727692275848),(200,572017632325673008),(204,12148039828),(207,11363487112520941248532),(208,89464348029149190027550728),(213,761166618121920597),(214,11363649242107861958661),(222,810742502202318980),(223,1026915284316102788),(224,9150616495386866688151),(229,886453928013460644046087454726),(230,1324114368627269638),(233,1108012515215138985),(238,1035923583082487942),(243,1040453574143418569),(244,567607605098280528745254924711213544914950),(249,23112760244435390752009727337495889883303053369397),(251,110512261349521),(260,32038784983802034472189980),(262,9076843046387410395302),(265,9298023808193663434908),(267,102266259734690),(271,4021795574921199894565),(275,584377824689863841435209760933),(276,5132024096773881398442093855252616),(282,1720444882952527919),(285,13208337187768711503919),(290,1139536611954204825),(293,1044931332159897735),(298,792370484953813609180878397446),(301,1139536613296603300),(302,144294679032498808326202026140991415001134),(310,9150346253019401756804),(321,38387453479834795660140561),(323,15384967400829514850324),(328,871613155500394659892387553359),(333,2941225),(334,9372053980518385303715),(335,12752044182),(339,13023869716791220797448),(341,1720444882952626235),(347,574473699433001609407595872390),(354,519972560299795235629690440237428496515116),(355,1121531562716471449),(356,851279847053607069),(358,1139514621251829917),(360,1135000025098764425),(361,139101174407332),(368,136354073288905),(370,2150158270771006118245676999983148),(373,210015244501051),(375,106115691282594),(376,127005741146262),(377,314467298934492069413020835869),(378,5030456050777337624909517037314068),(379,272378244514577835265767391305),(383,1000352269719158944143560359977),(384,2031841),(389,70126147164364328548991125),(394,887298196832829572),(395,896305396087570564),(396,950348591616016516),(397,124804368744580),(402,262470492295739760873408970758),(406,9076798001594171465878),(407,11953940561512800755716),(412,8560320698774204096645),(417,954875284611965060),(418,1026932878649892996),(419,1026937276964839556),(426,2150190460839210870385628521054212),(428,2150187984958800258232302042628102),(429,12027736550504854511622),(431,1071984270166507670),(439,963883583378350214),(440,1035950523265114246),(441,1035945575865442438),(445,247610980067397176060280905734),(449,16913473632),(457,70126220951343372233474217),(468,1513259508011958288),(470,15053020595190753755202),(472,923326993851793540),(474,12617949348),(475,932334193106534532),(477,2398355985748044693540),(478,986377388634980484),(479,119860593524899),(482,6936791018916199809172),(483,126034354081518715711144013),(487,995412079304810661),(489,4624934147632914851794182187778205),(494,2576128492271751886425419048984598),(495,106397573658627413702680644),(497,16711745608),(498,108211847831768195333365839),(499,1135006622436991110),(501,9076770979996205965462),(510,38387232159450403762200638),(512,17614157431096058850378155918396276740),(524,1531277205727518788),(531,1148538315999994054),(534,981902380739747986),(536,8701468188776658409987367395074069),(540,12544222866020157857817),(549,12618036865013211799574),(551,16913473600),(555,999917878962077846),(558,7969952822025367224453),(559,1531274456948449348),(574,15827761329388399509577),(575,5030594705806053692053460112441364),(580,572004987136319508),(584,122408425186410819356295234),(586,38386973864499874327928857),(588,1589840494832894014),(595,609136625549358421578226122914),(599,2064609),(600,13023865238483448250441),(616,193520556793941),(621,193520556695625),(624,30528513261097222461005844),(629,8302007727800893153481),(632,680096876221620306),(637,1040450275608436883),(641,1107983376009306259),(645,15436906723),(647,1026924081281597608),(650,1950105370647273477),(658,9076694398458353827972),(659,7969952790685863182469),(660,76473265944715673285705885),(663,3579091739247999762454),(665,999917878962200729),(670,1148544912062988454),(690,136904567349449),(698,1720444884026400827),(700,623989487689483388551901184148),(701,210015244607582),(702,436896998315434009),(703,1144045712428351662),(704,8560262142083443769477),(705,1121517267924459668),(707,200118431744044),(715,1261037034399662085),(720,1648378493358686271),(721,71335183677961894102401192),(725,136901949825174),(731,257522056684620191652565516308),(739,4685909891720541544477),(743,1387212592636002324),(751,140204444541154),(756,15089819494550180372486),(757,21103746035594396545697033529974014005),(768,1121531562515169449),(770,1144052860663316666),(772,1265544484197007380),(778,65894390187793823386845316),(780,3579091739246523285552),(782,16980574304),(783,16980115520),(784,16980574334),(785,2072640),(790,4685909891720541347860),(791,16644841598),(800,12987079838376353505309),(801,9187383865151929393300),(802,1769950938648330244),(803,869298644079460514),(804,846825343151766330858523050071),(805,1751958533056086060),(806,1823994134176776196),(807,1842008532686258180),(808,15975263202941212065817),(809,136904567349401),(810,16711581748),(811,3481897),(812,3547445),(813,76169411045732989051043988),(814,423386198426460168),(816,175930383802428),(821,3449113),(823,3514649),(824,3547417),(827,3350811),(829,3547423),(835,3547433),(836,31433842382078812268691464),(839,1769972931565568044),(840,1031448573777617060),(841,1783483730447679532),(842,1860056473280561246),(843,1819512527466643500),(844,1842030525603495980),(848,4685909891720541765702),(851,2150190453584585897409895756611588),(852,4685968442362645954608),(853,38386973864503724162424852),(854,815235655193903188),(859,3547457),(860,1040455222470844551),(861,247610980104290664207699984388),(862,2150183033198643116711202311913476),(863,3318085),(864,7969952817076222886035),(865,1108003717779865753),(867,2810185),(869,31435650401713008532815880),(870,153937466564628),(871,89464237222577360865640456),(872,36558131129543863999969552932295352328),(873,14942340130748496445506),(874,21103746043025664075431042373938323519),(875,1044961022799618212),(876,3318109),(878,138548264091780),(881,15384967400829044949012),(883,3514709),(887,3449175),(889,2629913),(893,732949363142068955020605325318),(899,12617949347),(900,3514721),(904,3416421),(905,3481957),(908,9076838540034976899143),(909,3449191),(910,3481959),(916,4021732513529488326700),(918,3813600310836138461948333715317828014259191812),(922,972865490711134341),(923,107598382910851808959569961),(924,126034354072493372836585513),(925,9076870068535266418886),(926,1134992872366907445),(927,8449581680390435315848),(928,1031448024021803144),(929,16711843924),(930,136354073264332),(950,887298197302730884),(956,136349710737540),(957,1044962122311188649),(959,7969952816526467080339),(960,107598235323386772274618404),(962,45640750174646680762785830),(976,1148515773058400406),(977,3579091732646768836616),(978,574473094970082794893887996036),(981,1589821251701473300),(989,983027757818548728225922727940),(992,136349240836228),(994,99517144924293),(997,972895731307806868),(1009,139652338819167),(1023,15089828501747556081668),(1027,12618036868861838114889),(1028,12618036870511105556559),(1029,626473226892776360596723966005),(1030,2892057),(1031,3579091739243838603272),(1032,135252682383510),(1033,846776247090651269),(1034,1540282755446382614),(1035,1720444882952806462),(1036,1265563178176659478),(1037,3468379737509561810952),(1038,436896997308571656),(1039,108313439240333),(1040,1540284404713701401),(1041,11363577188362718978073),(1042,3383639),(1043,7564052382712138514580),(1044,1071984270166614182),(1045,3468379745755899019284),(1046,1265563178176757782),(1047,105015844151461),(1048,1130524467246309524),(1049,1531274456680013844),(1050,1720444884831944769),(1051,3383679),(1052,7969952822025367494789),(1053,11363568183911840456729),(1055,977386677893398592),(1056,119307279958088),(1057,119302649348120),(1058,8302025742199402438809),(1060,1391648023146627120),(1062,572010485097603134),(1063,4685968444013859700798),(1067,107598235323379625314820132),(1068,3416405),(1070,8707894651363880632489),(1071,1544788004811014224),(1072,7969952822025031950483),(1073,176478126587984),(1074,8523364151435908554902),(1075,115465033918161135642271766),(1076,176473294159892),(1077,1031423832416788613),(1080,135802303979668),(1081,8117540287063462060180),(1082,16711680064),(1083,16712007896),(1084,1116976830227316788),(1085,226505905651792),(1086,262470492037476332793191841836),(1087,118209446748295),(1088,103366241001619),(1089,117110606307475),(1090,228702781161532),(1093,990910129817165977),(1094,140203236540585),(1096,1139547059999326365),(1097,9335025395928627650708),(1098,9076816019291618558130),(1099,12617949332),(1101,7969952822025031950489),(1102,3416373),(1104,25692699239112873404039188),(1105,119307279974472),(1107,257522057164249056065618214932),(1108,3579082728199984545812),(1109,1071984270166769830),(1110,139100368904340),(1113,3383655),(1114,1720444883154198590),(1115,14161330326),(1117,1531270607113969684),(1118,118209446723734),(1120,3579091736498750930966),(1121,7969952819276588228756),(1122,226503757905980),(1124,7969754636151019479173),(1125,257513593465923043311625748505),(1126,8560320698775009566884),(1127,9076816018191838306482),(1128,1121531562716471497),(1129,3137879),(1130,136904768807128),(1131,175930383802416),(1132,68916557090809215412502669),(1133,31435650401713008532832264),(1135,139654888955999),(1136,1139514621721690274),(1137,3449129),(1138,14610298737421724516418),(1139,16711352344),(1140,1135032463845400645),(1141,12148048020),(1142,12618144956902162448454),(1143,257519336601526065335468851208),(1144,107598235332395619655786537),(1145,4686022487209388245054),(1146,572024229395562561),(1147,3514711),(1148,89464348029142593159110694),(1150,139100368904325),(1151,1720444884831887425),(1152,3579091739247999860806),(1154,107598124629397786098835497),(1155,3579091739246523301948),(1156,255046176864326375480163336233),(1157,1044961022799618244),(1158,3579091739247865643028),(1159,2398355985748044693524),(1161,66498484090639526938181777),(1162,3514697),(1163,238045945298952),(1164,12544240884268099321929),(1165,1787965337157812228),(1166,38386973855493776128655380),(1167,1531274456545517588),(1168,4685909894469455069254),(1169,138552894742660),(1170,193522570109020),(1171,1261030437330010129),(1173,7748194942241065255946334895611948),(1174,262468981064678267941168398340),(1175,31435650392705809278091332),(1176,17047691390),(1177,2039934),(1178,3579051200253008257044),(1179,1139538264443338916),(1181,103366241173637),(1182,99517749108884),(1183,11363577184513824161817),(1184,3481929),(1185,180871340670984),(1186,71333560125763489279221905),(1187,66497856775238581375606917),(1188,16711860310),(1189,154487894016080),(1190,3579082725447514095624),(1192,1720444882952634419),(1193,175926222905361),(1194,12544222866021097775172),(1195,1751936540138848260),(1196,14647975849154721423385),(1197,12618144956902162473030),(1198,1955580071587468181512),(1199,1261048029516038149),(1200,8560320698775009263749),(1201,886461786031288140784655122479),(1202,136904768676053),(1203,1261048030589820950),(1204,2039872),(1205,8449599696438547423365),(1206,12618144960200697258009),(1207,9076798002144061571143),(1208,139650863194285),(1209,117657945956485),(1210,9298023809294114586780),(1211,12617949317),(1212,8523409192380991725769),(1213,118761685827731),(1214,136353871487108),(1217,1121531562515169481),(1219,135253286338695),(1220,314470321470415540720478142508),(1223,1071984270167023791),(1224,136904701567177),(1225,4381493223491685054086858595696774),(1226,7969808689242353901701),(1228,135251875913751),(1229,127006345150639),(1233,7221082576900328431826064871538724),(1235,968391031027835033),(1236,127005539614855),(1237,1144019871287713966),(1238,1031423832416747653),(1239,135252078354582),(1240,9335183004320849477782),(1241,13208364209916567396390),(1242,127006345175190),(1243,13208337187768711651407),(1244,9076816013242291151026),(1246,13208332683068834390054),(1247,4686022481711024578582),(1248,9372053980518049562772),(1249,1116971876787560489),(1250,609136625549358436973267959942),(1253,136901949825159),(1254,7969952822021810364549),(1255,1261023840260128773),(1256,9408947490108965724358),(1257,1585336894333083677),(1258,1585336894333083733),(1259,153937332346899),(1260,38386973855493776128589844),(1261,103366240927781),(1262,1585320401457192977),(1263,1927610466885681214),(1264,887303695062114436),(1265,1540298698834763798),(1266,3579091739247999860758),(1267,9335025395928627847325),(1268,1139528917520589001),(1269,89464348038143194538647559),(1270,972895730300928153),(1271,1724930338490368022),(1272,990910129817329812),(1273,1720444884831576111),(1274,63778253305456582278062212),(1275,75264118746180302954217619),(1276,4021795574921199894572),(1277,8153897781426362400790),(1278,8412674663849263308932),(1279,262470492148165809933201719312),(1280,8412530547011919970436),(1281,990912328840544404),(1282,1044961022799421613),(1283,1261054627659587589),(1286,13134568226422474448964),(1287,26125523834746536901935366280785028203013233229828),(1288,980480551227314684194674253890),(1289,1860038328989687830),(1290,8781695141208057897161),(1291,990910129817288852),(1292,193520556761168),(1293,14094897809210108289103),(1294,108312969494662),(1295,1261048030589820948),(1296,1040449725718405270),(1297,1062977070912282788),(1298,169876224393236),(1299,9298118379386046660742),(1300,14094897809208564785231),(1301,8117535783463230546077),(1302,1783486482179801134),(1303,33551602663459632861003820),(1304,194065480204296),(1305,14905446628855839596585),(1306,1108013067185963183),(1307,4686022485558174400572),(1308,4685909891720206098454),(1309,9150584978438899777668),(1310,972895731106521223),(1312,2089208),(1313,38387896201692564689477661),(1314,5903665252851260727429),(1315,1121526065091354820),(1316,972895731307823239),(1317,12618036868861838041110),(1318,9076834016644946051240),(1319,1121527164602982497),(1320,465523892125557326400555437718122614956036),(1322,1121531562716487881),(1324,8449622216635707965641),(1325,12544240884268099248148),(1326,9224480049372071608498),(1327,990910679573217413),(1328,887312492832915590),(1330,1261055727976554521),(1331,66498779337639292866560134),(1333,436899747228958742),(1334,8117540287063193264261),(1336,70126147164355531113824388),(1337,7969898756286629200020),(1338,8449581680390569533588),(1339,9335178530960543547549),(1340,2924853),(1341,1121518367436087446),(1342,972894631594926228),(1343,1044928033423761544),(1344,1441187619047546897),(1345,1121518367436087431),(1346,574473397570472581674774593668),(1347,136904768675993),(1348,9335025395928627650713),(1349,1139528917520195737),(1350,8560262141533687939208),(1351,8449599694788474871961),(1352,968373436022988947),(1353,990910679572709523),(1355,8781695141207319584934),(1356,1040449724912705683),(1357,9187469458837173674137),(1358,1031442526463713481),(1360,1107983376009314367),(1361,9076798003793396162710),(1362,1062977070777917636),(1363,70126147096801536703266948),(1365,67),(1366,70125667467947571225632921),(1367,127005539770518),(1368,959366238378950809),(1369,972895727750684807),(1370,1144037465621381325),(1371,136904768659609),(1372,136904567234713),(1376,125909249401001),(1377,125906229469332),(1380,127006345150630),(1382,3800466176181677662233),(1384,9187437930889862357145),(1386,8560104494653659848837),(1387,4685909894469320687636),(1388,4685909890619486216212),(1389,116010624778388),(1390,1031442526463664276),(1392,8449599694789079015572),(1393,136904701550745),(1394,16711852233),(1395,1950091627557437476),(1397,153937466564616),(1398,1130524467044843668),(1400,12839352759550854438940),(1401,945892588104301574292467490895),(1402,16711876777),(1403,972895727750684820),(1404,3791270980257251462960290220463081835398078470),(1405,9224493560170953719986),(1406,9150490364358582894632),(1407,123314344747336099095494722),(1408,12618036865012607426579),(1409,257522057164172478927826354196),(1411,1049450876786745509),(1413,12617996332616565071891),(1415,7969961813278951940243),(1416,1032535084037082625523725967380),(1417,999917878961578119),(1418,1720444884026613847),(1419,252563344724350999821138575364),(1420,1022438075987951764),(1421,193520556818509),(1422,136904567357609),(1424,1116979029519540358),(1426,1010265461440143036158426333250),(1427,12876304794493026664514),(1428,2150165702038314504837535380291612),(1429,136903694819497),(1430,1135017066924613713),(1431,1071984268623061157),(1432,3579078225700204462100),(1433,14093884489946423287870),(1436,99135754568063921825587268),(1437,122060287959187),(1438,11363649242107862130708),(1439,1044931881915957381),(1440,423386199433093140),(1441,14647012045846229434372),(1442,1648378493358686257),(1444,15089819494548301324294),(1445,990909029500002437),(1446,8117526774614708363397),(1447,107598124516805045628854313),(1449,89464348029142593159110664),(1450,972865490711109768),(1452,15089914069593136472110),(1453,17614238568164229386743457245607403566),(1454,124826276812127629019258942),(1455,2150190453584401461496005454520324),(1456,119688342114800850189107244),(1457,881444743842984925567394422825),(1458,89464347903039054343864345),(1459,272378244514577812723161440294),(1461,136904768561305),(1462,59485062437019034444379781391863300100),(1463,564567156804165031984178462852),(1464,11363649245956354228265),(1465,12544240880419607224340),(1466,126034243319974085320417305),(1467,12618144960200965808201),(1468,2150098845719447346883892655210500),(1469,106397573658627413568462856),(1470,175934545059905),(1471,881519697280694527872081698889),(1472,12130544221903226470881691335905116169),(1473,1585320400853270605),(1474,1328620168083259436),(1475,14905541226988472623148),(1476,7139722650202174111517055874777132),(1477,13208422760010325221414),(1478,119989023840511190087385094),(1480,945862663279975253389777682526),(1481,119687567144357779625852969),(1483,11363487112520337170452),(1484,11363649248705133256724),(1485,9298064320797154025604),(1486,139100368904345),(1487,2150175606465360032561454028734468),(1488,9076843046387410583687),(1490,123315119627687931564097602),(1494,99135754523020228232028167),(1495,1134991228871524484),(1496,138548733993092),(1497,129757876101316),(1498,138553096519884),(1499,14905446628856040955950),(1500,1139538264443093156),(1501,13134550211474074664996),(1503,77078171400739271252058244),(1505,102266461036706),(1506,1012737713966424133435226759174),(1507,125906699329705),(1509,138548666359831),(1510,1135000026038288516),(1511,11363649248705133297709),(1515,1040442028130115734),(1516,1144049557430255764),(1519,1720444883288440894),(1521,1116978479696093205),(1522,1474612),(1524,74357498236005666159640711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749861,get4 s2749861 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749861 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25e2d182230a39 0x183a0bbc0cf1005 0x24320c9c5fd0976 0x88631b87e70942) (w 0x10dc2cc86950dc1 0x146c28e831d165e 0x183c2e885f50b46 0x16240c982e10442)) (q (w 0x28431288030ac2 0x171c3b784d5082e 0x1f9c31186251006 0x1fe4000879b0c6e) (w 0x188c31288030f7e 0x1f4c3cd86370fce 0x1e32037c06f0c62 0x1be03782218c62))) (q (q (w 0x85a111c1c30d9d 0x17442ff8243946a 0x2ce45d68af885bb 0x152420b89150dce) (w 0x1b1c59c43f38646 0x184c495859f0e5a 0x2f3c312880309aa 0x24145b185c30b76)) (q (w 0xfcc3a686a50e2a 0xc8c2a487bf0ff2 0x188c27080d301ce 0x24721f9c61d082e) (w 0xd2c5cf40018002 0x23b407380d306a2 0x216437784370866 0x16645c887470e92)))) (q (q (q (w 0xd0c1e484c70b72 0x25c16d831d0062 0x14242d1851b0a3a 0xdd420b842f0a9e) (w 0x204bc4d50b12 0x188c3df87f90942 0x183c2fa88fe8003 0x1d341a785890002)) (q (w 0x25c3f9880711ee 0x1fb431185c70ede 0x1efc3cd878d07e6 0x189440184d50ff2) (w 0x105c03786310fce 0x1f9c31288030142 0x18dc318879b0c46 0x1be2a78a228003))) (q (q (w 0x4d204bc6d3170d 0x1b43d140a180b6 0x103404a83d485b7 0xf562c98333098e) (w 0x243a1f9c0f7128d 0x1274216415f82be 0xac4f040c38186 0x103623389788057)) (q (w 0x21aa240c4650a65 0x1514478448584ee 0x127e2f78a34893b 0x24b20a1c5550285) (w 0x87439444bb8626 0x131e18786ba843b 0x2c5a270c54916c5 0xc441bd44ed8622))))) (q (q (q (q (w 0xf1638383c486f7 0xd62187c30f0d79 0x15741c943598622 0xc4618883548727) (w 0x2d9a1aac41d1661 0x9ac11445018a8a 0x14462bd892a8453 0x92a299c2d91101)) (q (w 0xf441a28397072a 0x1c1c13c8217087a 0x299c001822b037e 0x183c2ed84410a32) (w 0xa6426282930baa 0xdea115c2d9020e 0xc8c48442798072 0x8a6203822886f7))) (q (q (w 0x1a3c47b82e713bd 0x1c842cc84d512b6 0x153429c88030692 0x148c0eb888d0ef6) (w 0xf462a081df0ff2 0x18c43b184891005 0x17242ea82a88a33 0x15f431387e68b27)) (q (w 0x1e6c3b184891006 0x14c41af44898c62 0x17bc0eb8bd707a2 0xc421afc7d30a82) (w 0x1bbc21b88ed0656 0x186c3a3874910b2 0xbd41af87f31312 0x1efc1ee810f0236)))) (q (q (q (w 0xd5417487f90166 0x12a406782bb057e 0x200c2718417121a 0x18c4311879b0fce) (w 0x43c509435f8002 0x105c5b982f50dc2 0x4244835f08fe 0xbd6318880309c6)) (q (w 0x122405281c103e5 0x200c17a87ed0002 0x18dc318879b0c46 0x18b43b740a58c4a) (w 0x18c440180a5173a 0x29631887e70a32 0x2920e0c0790745 0x92c3e040a58c6e))) (q (q (w 0xb644098881078a 0x1024201800883e7 0x29631280a485eb 0x8220afc15f0605) (w 0xc0c12982590556 0x1d34174835f860e 0x37c06c84310d6a 0x1e343fc80a50ec6)) (q (w 0xbfa1e2c62309aa 0xfc32682e905d6 0x24844f286b7106e 0x12ac15c870d0e06) (w 0xa4c07180d10c82 0x105c5ce82770ede 0x1efc3fc80a5018e 0xf14000862309aa)))))) (q (q (q (q (q (w 0x18c43f3878d1006 0x34602b839e8003 0x2efa000c6250001 0x1e0c13b8485127a) (w 0x52e03e814a81c7 0x2f6449e8973037d 0x144a17fc27711d6 0x1a0c388883717be)) (q (w 0x45c4df43c58d0a 0x631b800087a3 0x10bc222810f0135 0x37c3b187f9018e) (w 0xf743f3880309aa 0x1efc312809b9006 0x1f9c3fc80010c46 0xf7631880a50f36))) (q (q (w 0x29406388ad17c5 0x73c0fe44038c62 0x225c16588e11786 0x29406384030116) (w 0x405985410f06 0xf7431887d30ff2 0x1efc3fc809a87bb 0x29431186250fce)) (q (w 0x9b204dc6310002 0xb640f985331026 0x7cc179876e83e7 0x105c20182450fda) (w 0x2cc2a080a5018e 0xf743f387f90002 0x1884318809b0f36 0xd0a000c6370c62)))) (q (q (q (w 0x186a04dc38f0792 0x176415140a585d2 0x89c03740b38b96 0xb7c30d41f38a12) (w 0x22ac2ec85990552 0x11241a4810f0a76 0x17bc412883711da 0x2418d422789aa)) (q (w 0x1f9a122c00f0026 0xb04067426d8c62 0xe3e174815e85e7 0x20b21eec6310ec5) (w 0x1b52201c6cd022e 0x15ec40b86131436 0x16f4386874f1636 0x6944ae43138626))) (q (q (w 0x11fe41681328813 0x9d40898a250511 0x107c089847e8913 0x146640c813288ff) (w 0x732298c89d1621 0x94c43e4037806e 0x3cc2128892839b 0x9cc119821c8afb)) (q (w 0x1c3414486cf16f6 0x227429886571282 0x1a24334866d0ce2 0x17560d2806d026e) (w 0x45c27e880d0265 0xb422145fb89ae 0x189e1a089610c0f 0x18ae048810502f1))))) (q (q (q (q (w 0x1354224841d0625 0x18d63d788030c67 0x199c33888250c4a 0x148c31881170266) (w 0x12dc26087448c83 0x91e12382168cc7 0x18e431b864104d9 0x22ac41486488c83)) (q (w 0x205c30982df0b32 0x17bc26a82270b7a 0x1dea113c837104a 0x1a5a324c31b062e) (w 0x278a339c2bd0586 0x89a33ac8ff09c6 0x2b22113c1d70aae 0x166416f853f0bb2))) (q (q (w 0x113443388170692 0x17bc41288370892 0x190632083dc8cf3 0xc22340c0f30f81) (w 0x86e15f828b0436 0x11022acc55911a1 0x17442e9877b0722 0x4c18a455d8aba)) (q (w 0xd0419d83bf001e 0x1eec1f08a2c8d1b 0x206a34ac44d10ce 0x183a1a8c05d06a2) (w 0x1af616686bb8b5a 0x174c2eb820d0a72 0x74c35e88aa841b 0x224c245855d0722)))) (q (q (q (w 0x1dbc262820d0882 0x11142f781d70f06 0x35c063855709e6 0x1cb20e9c0010fb2) (w 0x107458a88b505ce 0x2baa106c3f714a2 0x1b420a8117105a 0x111424587d3087a)) (q (w 0x13b21c8c4c509e6 0x19c41f0813500b6 0x20dc31a844d10ce 0x13b626a8611104a) (w 0x1b7c37c83a915e1 0x13e427e805b12ae 0x199c3818135124e 0x1efc26a800109da))) (q (q (w 0x1e341c88375022e 0x35c06385230ede 0x74c26a80cb01b6 0x83626a820c83a7) (w 0x430e81d30fb1 0x2820e9c6390c82 0x4641a840a18232 0x1124120881686a3)) (q (w 0x1e6a120c69510ce 0x83427e41d383a6 0x15ec48a870916f6 0x18c40e9420d89aa) (w 0x209441b824083a7 0x90433381348483 0xc0c1718a328723 0xcc422043a98612))))))) (q (q (q (q (q (q (w 0x24cc0e9862089db 0x107422441d383a6 0x3a22bdc4df0abb 0x3a655589570cca) (w 0x284231ac1d30ec5 0x190658d84fd13a6 0x18d2332c5c50509 0x1c6422346358c62)) (q (w 0x19d608786748d2b 0xdac29f83f100a9 0x205c34a861a80ab 0xfc64248b7086d7) (w 0xcd42b08aa514e9 0x108c21d453f8b12 0x227441d4695896e 0x35c53284030cd2))) (q (q (w 0x7ce2a781f28807 0x1af620a85c11345 0x1b1e3a880690fa5 0xa8415181c30f09) (w 0x26f414d86ce8dab 0x182630481368537 0xe2a36dc2c101ae 0x29e4145438b9286)) (q (w 0x69c19385128dbf 0x11344cc89bc864f 0x1bae1a788251166 0x1b6a377c0b90215) (w 0xefc18c46f7834a 0x1976271865c877f 0x13fa37cc6d31465 0xc1a27fc3fb095a)))) (q (q (q (w 0x11e40e046fd84a6 0x1c0619b8b4c8383 0x85a37ec2e70df9 0x11e421d470784ca) (w 0x404220470b866a 0xf4c46c81788e2b 0x1c6659384b287a7 0x165a390c063139d)) (q (w 0x2bcc27e459780c6 0xc22392c837104a 0x184a394c2c304b2 0xfc1ac45a18b42) (w 0x100201fc4470892 0x186a1acc4a5095a 0x11e453942ed85da 0x36c065864e8803))) (q (q (w 0x15a419a839e8893 0xf341e4851a8e5b 0x183c06385ce8793 0x201a2e7c5d11632) (w 0x209447f84e30b7a 0x3fc553472f906e 0x1da606a86728eaf 0x1dae1d280490735)) (q (w 0x1dce202840b0011 0x113608c83570899 0x2db220fc41f1615 0x19323bac34f1602) (w 0x1c3a3bbc0d512be 0x71c074477d8e5e 0x2dc414589bd04ea 0x1bc440586590e3a))))) (q (q (q (q (w 0x110447685d30dea 0x1dbc26280fb0d7a 0x51c18e858505e6 0x200c3be8513064e) (w 0x6942a2834f0c4a 0x1e343f9879b0a0e 0x43f387d30fda 0x71e3118ab7025e)) (q (w 0x71e0e386310ae5 0x1e2a289cacd0ec5 0x1d543cb8793159a 0x22cc3ba45738f32) (w 0x1740328703104a 0x16161a788db09fa 0x192e130864b0d35 0x19761a7806d0cb9))) (q (q (w 0x70c08788b71125 0xa6c063881b0ede 0x1b42ea84d50db6 0x122c40181a50a8a) (w 0x18c431287ed0f1a 0x188c1ee834f088a 0x18c43f9429b838e 0x9b6136829b0bab)) (q (w 0x9b414dc6310fa5 0x71e31b81c70ae6 0x1b5437582df1189 0xae430684410b9a) (w 0x27f455882930062 0x144c13b87ed0202 0x1f9c3c6880309aa 0x188c0e386310c4a)))) (q (q (q (w 0x9b61fb82c4838f 0x21f20e3c1c70ba9 0x71c14d451385c6 0xa9c27e41c78c6e) (w 0x2b9c18942a780d6 0x90446243138b8a 0x2f6415c810f05d2 0x4044fe80170526)) (q (w 0x15ce13b88030f7e 0x199c33888250c65 0xc9c07445d5826a 0x16ec32c8711167a) (w 0x1c1408e811b0b7e 0x286451c88f50e1a 0x1cc02a40e98a92 0x108c18c874503b6))) (q (q (w 0xd142208b19084a 0x18ac0bc8779012a 0x3a41ff87510306 0x1f4c3c180cf0572) (w 0x58c2f7812f0fda 0xffc153409581f6 0xafc5c242a784be 0x23e418482e3006e)) (q (w 0x1a1c0d2830703de 0x3a201bc6b70dfa 0xb12074c0cf0582 0x964193c5110bee) (w 0x1adc01b88370dfa 0x252288c70d0e06 0xfec28884f90942 0x409780e907ee)))))) (q (q (q (q (q (w 0x135429187bf0ff2 0x18d43e987ed0a92 0x9cc1dd40958502 0xeee12c8a33170e) (w 0x1bd439c837711d9 0xeec18480370d62 0xb044e983130da6 0xfec28880950ede)) (q (w 0x148c00080e907ee 0x18d409787f90f7e 0x152426a81a50502 0x1e340e387d30fda) (w 0x1b408b85d4806f 0xa9a04ac1830ec6 0xf4c04a875113b6 0x148c262810705b2))) (q (q (w 0x1e343f68549038e 0xc9a04ac4d50fa6 0x3a635b88370dfa 0x1c3438183210696) (w 0x152427e86cb11b6 0x3a4381431389aa 0x19cc18140e98e1a 0x94c13643218dfa)) (q (w 0x68427f84fd13a6 0x20dc471870903de 0x152435786b30d6a 0x1b4c5c383208343) (w 0xfdc1fd80e913a6 0x3a639484d50626 0x15ca0f7c2e91005 0x200c26a85230bde)))) (q (q (q (w 0x20dc0d3820c84db 0x1abc35a81a1104a 0x3a403684d50a92 0x1d8c03685d50226) (w 0x148c04a876f04da 0x1f4c3fc87bf038e 0x256401878d0fda 0x29e1ff80a70ea1)) (q (w 0x200c01b80950f35 0x18c43f386250c46 0x49c43240378c6e 0x2c0c2e288a6812b) (w 0x3a60d285490646 0x26b20d0c0810a4d 0x18c43fe41c78212 0x169439d420d8ff2))) (q (q (w 0xc4e2c0831484db 0x2cba190c0df0265 0x82c1d7840b0afe 0x110c3ab843a864f) (w 0x11444c3836e86ef 0x14e429d82a50b4a 0xf4e1ae84548777 0xf4a228c3231419)) (q (w 0x28c21e9c4e708ce 0x125c27744e780da 0x148222bc45708b6 0x27fa24bc3350ad2) (w 0x4a4062425784ae 0x147a062c42904fe 0xffc46d45118aa2 0x209441d844a8a4f))))) (q (q (q (q (w 0x4cc3348667113a 0x18a4402444b81ae 0x3a42e08b728ae7 0x65c0cd853a8aff) (w 0xe6c02983128bab 0xd8c2f68a9908de 0x18ae2af8a708627 0x85410885e50539)) (q (w 0x1ba108c7830c52 0x344e242158b12 0x147214ec19b032e 0x116a319c19b032a) (w 0x17c4093848106e2 0xe1a1b8c4650842 0x2e3234dc9b7069a 0x65434846bd81a6))) (q (q (w 0x132c4b746918336 0x1f0431e82108dd7 0x3600680070022 0x66e0cd81950dad) (w 0x15fa108c7ab09e9 0x37432644f581be 0x118c21f40cd819a 0x1b5e23b843a8aff)) (q (w 0xa4a39dc0ff087d 0x32c32247558202 0x141c11d89628eaf 0x29f4583843e8477) (w 0x1c4442b84328eeb 0x15b453f477d90b2 0x15662f085588f07 0x25923c2c36904d9)))) (q (q (q (w 0x24c440147898abe 0x1e462a889f68f17 0x2a9a303c0310c0d 0xe923c9ca75066a) (w 0xfdc46047958ee6 0xb42bf44d389a6 0x2bd22bfc4210062 0x17c41e9479788c6)) (q (w 0x130c25c800887a7 0x1e6e2838b028f33 0x13e23cfc42510c1 0x6943cd47a98fc6) (w 0x13962728aa28f37 0x1cea288c5090a21 0x12e421e473b866e 0x109407a843c8f57))) (q (q (w 0x1ece27983828f5b 0x1a5e37e84910d2d 0x1ee61d783b90991 0x185630a835d0011) (w 0x2a02273c4e709f9 0xc08547bb8d6e 0x69c06e86888f8f 0x1e162f68784834f)) (q (w 0x1a343f1c58b1765 0x1fae2f883ea8fcb 0x176032805d1235 0x178c231842108a9) (w 0x11562c68bb280cb 0x1aea3fbc56f1559 0x1aee2eb8a150ba6 0x27d2052c4dd0149)))))))) (q (q (q (q (q (q (q (w 0xebc55a47fb8102 0x11441e3821e901b 0x25521e3c7110f02 0x153c3c24781863e) (w 0x16862d086168f0b 0xe1c1c6803906b5 0x9fc09482a48073 0xd8439648138be2)) (q (w 0x3fc4e6472d80f6 0xd2426588da81ff 0x55240cc45b08b2 0x20dc41a41558cf6) (w 0x29ec05c8316905b 0x1f1a032c0651506 0x1942c147c78016 0x196210846314be))) (q (q (w 0x1c923abc0db0ead 0x894123472589aa 0x2b544754225855e 0x91e0d981d70ab6) (w 0x2d0a2adc08514fd 0xf0c26348358222 0x2e8221ac437086a 0x22521b3c5ef06ce)) (q (w 0xabc149442b8856 0x3044da42af84ee 0x26d205fc0bf055e 0xac415a88970172) (w 0x14242f780bf0bba 0x281410b40bf84ee 0x2fc008850903b2 0x30413b85028183)))) (q (q (q (w 0x8b414b42af8bde 0x129c116c1b90a3a 0x4405f80c1055e 0x2fe13b85090bde) (w 0x6ec19c830b1359 0x85c21689b88183 0xc2c2c683b9052e 0x6ec19c851d06de)) (q (w 0x65410a42af8006 0xabc18b42b18f0e 0x14dc4c7819703b6 0x9dc28485ef0a72) (w 0xd9c18a42af817e 0x8b428f802f0616 0x2fc13b85090372 0x17bc0ed8be8845b))) (q (q (w 0x146a185c2770a12 0xc2c18a842d8b5a 0x30415780bf0a12 0x1472060c2770a12) (w 0xabc06081950b5a 0x1a4414e40c18a12 0x1a34485800e855f 0xaa415a85dd0846)) (q (w 0x9dc29a836f00a2 0x142424f8a05042e 0x16942f780c1055e 0x147c4b0831480a3) (w 0xaa450e842c8553 0x1424028853b03b6 0x17bc06082af017e 0xc5c0dd82a880a3))))) (q (q (q (q (w 0x142429c853703b6 0x17bc06082af017e 0x14419a842c855f 0x14628480c1055e) (w 0xc5c28d85ad0a6d 0x2fc15481bb143a 0x14e2060c5ef0a12 0x3040cb86330b5a)) (q (w 0x2e82060c5ef0a12 0x22154c5ef06da 0x10b418a833f0b4a 0x7641168217119e) (w 0x17bc29d85370baa 0xaa406080bf04ee 0x90a157c50900a2 0x147c19f8009119e))) (q (q (w 0x17bc11683170376 0xaa406080bf04ee 0x14415783690a12 0x6540cd8a84817f) (w 0xabc1b180bf000e 0x142402882a90182 0xb5c14b40078a9e 0x4ac4d440518372)) (q (w 0x24f43d089c0817f 0x1a3428d40c184ee 0x1f6400087de832b 0x10ec25c87c68337) (w 0x20ba0ddc423087e 0x11e40d0422d84fa 0x90e19a84548343 0xabe39080a11235)))) (q (q (q (w 0x16245d983cf0429 0x12d425e8744856b 0xdb60c183f28617 0x9b21b7c47309d5) (w 0x15b42ad426d8a9e 0xfce2bb8a2e879f 0xc4a16ec5c905b9 0xd2c2694197832e)) (q (w 0x10b6191877c8627 0x30222ac5450f35 0x32c24440c18332 0x12261e08b288333) (w 0xeea103c20704ad 0x18c0d342578bde 0x81e103825c834f 0x1e7212ec0f310e5))) (q (q (w 0x1f8a1ddc76501be 0x9fc0ae44a78666 0x34618e80d082bb 0x1ccc1d684df0b41) (w 0x82c10944d3974a 0x84e1fd8b828417 0x1e42177c2ef0541 0x137e543856508e2)) (q (w 0x85a275c0f31525 0x140e2ec827d1582 0x194228fc54916a5 0x13d407486e90b86) (w 0xeea27ac0df034a 0x14d62f280c70182 0x235a29dc5b71141 0x29622adc10f10d2)))))) (q (q (q (q (q (w 0x4d225ac423096a 0x95a2bbc10f00ae 0x1c9212bc1d70726 0xe4e33386710e1a) (w 0x135437a870d0521 0x16ac59e879c8523 0x6c400843500e2 0x2ccc2df82df086e)) (q (w 0x256c47b874d1436 0xf6c1fc83f70dc2 0x1f0c27e872507b2 0xa4432c84d5082e) (w 0x1e7459e878e8b1b 0x9e440085ab0176 0x184c16f85bf086e 0xf641f087f5109e))) (q (q (w 0x209441b895b1012 0x1634382870310b2 0x11143c382910cb2 0x1b7213cc4d5082e) (w 0x131a148c0fd01da 0xc840508a070226 0x1acc42c866b086e 0x20021f0c4170d62)) (q (w 0xc444ad44c78c52 0xc4633486ed140e 0xaec43e8393140d 0x21640f4819f086a) (w 0xf8437e8311113a 0x20ac23f84a90232 0x135420b890d06aa 0x1f0c3fe879d0776)))) (q (q (q (w 0x7a63b284af0fd2 0x10c414986b516f9 0x9dc5e5882b018e 0x1d9431e87b103d2) (w 0x151c3f787d51572 0x13543c787fd0a8a 0x12bc3f484c7100a 0x145437441e99002)) (q (w 0xeec41584370ffe 0x152c55c87230eca 0x200420b87c30faa 0xc463fa87ef000e) (w 0x228437085bf1059 0x9fc57d43e1886e 0x1dc441380c302c2 0x18141f080c701ca))) (q (q (w 0xc441ba83430766 0xc740ce8031041e 0x7cc523806f0b46 0x105c21784450b5a) (w 0x201426a85410f1e 0x1fa44008a4f098e 0x1c3ce8509095e 0x1be0f487f50fde)) (q (w 0x11fc1c98279026d 0x13544158119021e 0x1bd2061c4af0fd2 0xeb401f87ff0a2a) (w 0xd5441584a90186 0x105c3e187fd121a 0xfe25787e909aa 0x200401f8b6b0ec9))))) (q (q (q (q (w 0x120c46a403f8faa 0x25cc50041619002 0x58417f83ba83e7 0x1e3c222803f018e) (w 0x179426388050a82 0x1f540f487f51002 0x1e3c037850d0a92 0x15ca01fc801089e)) (q (w 0x200425787e909aa 0x2060408b9a80df 0x3e40b0c62d0ee1 0x7a625787e9018e) (w 0xf1a107c44f1001 0xdec376859b0946 0x1fbc283880705ee 0x1f0c2a9855f0fea))) (q (q (w 0xfc3c78801082e 0x9e625787e909aa 0x20540b881550de9 0x47c5d7813d0052) (w 0x3e406088eb021e 0x1fa425084ab0ee2 0x83c17d85e5095e 0x13c406041559002)) (q (w 0x121c174815503d2 0x11143ea82790be6 0xbec2f28417085e 0x24cc26a8655041e) (w 0x55625787e91002 0x43c33885350d99 0x105c27c89e50e1a 0x83c3b282fb1002)))) (q (q (q (w 0x2f2a0b8c4af0fd2 0x17942b585f30906 0x28ca13cc80102aa 0x28418482e3019a) (w 0x1d3433882b906be 0x10c437a82930d6a 0x9e44158815018e 0x120c3b281710956)) (q (w 0x13540aa856b0be6 0x1ff432a82771266 0x1e3c25787e90f86 0x33610788010bca) (w 0xa043b283bb1681 0x20042b58b6b019a 0x55625787e909ae 0x1d941dd806f1055))) (q (q (w 0x2002037c0cd0502 0x12841b641719266 0x29ac15c873d165a 0x2ebc0b880cf1472) (w 0x105c087806f023e 0x33410784af0fd2 0xc4c37c427982aa 0x1adc46b84d105d6)) (q (w 0x1d3441287030dea 0x1e0426a881511ee 0x135440a86ed10b2 0x105c3e187fd02e2) (w 0x1e3c10784af0fd2 0x1a820b8c1550faa 0x5543ea83f70696 0x88a17bc4af0fd2))))))) (q (q (q (q (q (q (w 0x9fc17482a5078a 0x52402b80730dba 0x3943b88183148a 0xa9c29d8753018e) (w 0x17943f788e9034a 0xfec47740e58faa 0x52457f83ad00ae 0x193a111c0c70bd2)) (q (w 0x24341f08aff0346 0x46c42683250446 0x1f0c3fe82e9023a 0x1e3c066803f082e) (w 0x83c26a81550faa 0x46e17b84af0fd2 0xd3c18e85110fe9 0xa9c46d86cb033a))) (q (q (w 0x1fa43a98b2d00d6 0x83c01f8801095e 0x68e0aa87d50f1e 0x68c0b881830235) (w 0x3340aa827901ca 0x105c400878f007e 0x12bc3f484d5041e 0xfc2e38770807f)) (q (w 0x24cc06684af0fd2 0x128c192403f9002 0x10dc41988050186 0x19a442c86290f02) (w 0x1b409b81130232 0xfc3b283bb00de 0x12bc3f484170ffa 0x1e3c06682811002)))) (q (q (q (w 0x2d0201fc1550faa 0xbc36e406f81be 0x104c3fb8b55009e 0xf3c04284830c86) (w 0x3ac0b0402f8eca 0x13e25787e9018e 0x1d94027811f0291 0xfd4120887a809f)) (q (w 0x5240588543021e 0x6dc01680290fde 0x1ff40d587c3002e 0x12bc3f4893309aa) (w 0x1d94042826f03fe 0xfc01787d50ada 0xf3c0278bcd1002 0x24cc3b2803f010a))) (q (q (w 0x2f14269402f9002 0x256c403834b06f2 0x216441288370f02 0xffc27e87050e06) (w 0x13f2027c4d5082e 0x1f5459687f50962 0x11143c381390176 0x200425787e9082e)) (q (w 0x120c46440c3807e 0x12ac51c8771165a 0x43c08f8baf13ca 0x1ec426a802f0186) (w 0x1fa420b863d1266 0x200401f8765095e 0x256c1be84f6805f 0x1b8442c88250e0a))))) (q (q (q (q (w 0x217c4ad40c389aa 0x30c21983790702 0x6aa061c4d5082e 0x13a066c03f0ffa) (w 0x1d4c5968a39023a 0x1dc40c281830f62 0x1ff43ea80c30956 0x13e25787e90f86)) (q (w 0x13c24188771001 0xbc2638805019a 0x1d9401f88010ada 0x201426a806e805f) (w 0x200425787e90c52 0x18f4400402f805e 0x4fc0a280c0809f 0x17e410383048187))) (q (q (w 0xba41e886b707f2 0x1bd425184a91472 0x43c15c881513ca 0x105c3e18bd9112e) (w 0x1d94314880509aa 0x1d4c1ba87e90f62 0x179406184870112 0x11142578655009e)) (q (w 0x542a08877085e 0xfc400802f0ffa 0x31c07881608113 0x20c03d86dd0112) (w 0x179443b80c3090e 0x542a0842f088a 0x18a4402804f0ffa 0x2004017803f0caa)))) (q (q (q (w 0x1dc2044c4af0fd2 0x7544ec84ab07ce 0x1fa440882a505be 0xfc3148805095e) (w 0xbc32a82770bca 0x5d2061c0c71002 0xb24159881f031e 0x25c417c839f03ee)) (q (w 0xfd44e581d50496 0x40c27e86dd0a4a 0x12ac41287710e06 0x2e44f288150942) (w 0x105c3c380c3021e 0x224314880509aa 0x13c32a82770bca 0x12bc09784870fd2))) (q (q (w 0x150443b842f088a 0x200401787fd002a 0xf6c1034089807e 0xba405282eb060a) (w 0x12a435b874d1472 0x279437a88f70946 0x225c08782b9102a 0x121c1ba808917b2)) (q (w 0x10bc22287c3025e 0x135402787b1082e 0x12bc3f48629100a 0x150443b86550bca) (w 0x200401787fd002a 0x1f145d84015807e 0x1d940f48bd90113 0x18a440285e5002a)))))) (q (q (q (q (q (w 0x2004017803f0caa 0x2b441cc8774802b 0x21c414c85db058e 0x5340a7830d0eaa) (w 0x543ed880108f6 0x3fc2ed8994805f 0xfe0a681531762 0x2e603e80730db9)) (q (w 0x9f4301842314b9 0x127c0a18217176a 0x90c28487870bde 0x40401f40c3894e) (w 0x33625787e8807f 0x202072c7730739 0x4040a784010d82 0x23c2498b1281ff))) (q (q (w 0x269c21080270af2 0x61401787e11116 0xfc06684f30312 0x53a013c101029e) (w 0xbe080877f05a2 0x9c06085e51001 0x9e08080ff005e 0x82c5268ae31001)) (q (w 0x5bc2e6804f0cb6 0x2ac450e8607087e 0x9dc08f81231276 0x9c08080891762) (w 0x11ec4004027807e 0x15b45434027804e 0x1f6c00a87e11002 0x9dc45e402f804e)))) (q (q (q (w 0x13e01286dc807f 0x844044c55f11d1 0x2c4c59684ab0996 0xa4403980810ee2) (w 0x5340a880c701f2 0x11c458787b30fd2 0x543f08801150e 0x1f8409380270fb6)) (q (w 0x1ce01387db002a 0x2c4c214804f15b5 0x224365404f88b2 0x15043d987e9165a) (w 0x132c02b87d5150e 0x1cc09d8141009e 0x543f085e308e2 0x2802027c0270fb6))) (q (q (w 0x2e403e827b09be 0x1f8409d8141009e 0xbc01387db002a 0x13e2017c80100e6) (w 0x2164382862911be 0x1ecc3f487ef14b6 0x1fa4255855f0faa 0x31c07c87710f66)) (q (w 0x1f845438471029e 0x49c01387db002a 0x543f08801005e 0x2a1c2b580270fb6) (w 0x1f6c00a87e11002 0x13145154027804e 0x13e0f980c0805f 0x1c1a02bc06d101d))))) (q (q (q (q (w 0x1374479407384d6 0x2564349407d85d2 0x21c4c940818dfa 0x94466408986ca) (w 0x1c92047c5d7154e 0x2e635786b50e12 0x14ba07cc56b156d 0xd2c46d40ff89ae)) (q (w 0xd34497411b87ee 0x1074480411d87ee 0x4545a44139899a 0x239402e8137026a) (w 0x13f209dc9d7075a 0x136c09d413f87ee 0x52a09dc4d10426 0x8e429540f781ee))) (q (q (w 0x191c5f241418466 0x52e07a8a26828b 0x3020a8c4ab0fb5 0x8f41f941538b9a) (w 0x24604880aa82ab 0x1f6a0b0c2771561 0x11720b7c7e1002a 0x16f44794171820a)) (q (w 0x21ca0bac4d513ca 0xd841cd4189897a 0x68e53087ca831f 0x6ae0238045053d) (w 0x4a44bd84e50c29 0x6220dbc5f108ce 0x9c3b2418988e6 0x7ce58d871883d3)))) (q (q (q (w 0x1a5c43e83f705b5 0xaec41141f78dfa 0x84c4ea81f70417 0x227435a870d033e) (w 0x4dc334866f0ce2 0x1a620fbc06d01be 0x134c0cf85750dfa 0xfec44e88370d6a)) (q (w 0x19a4333866f0726 0x1354036813705b6 0x1bf45db83a8833f 0x1c2458d84d2841f) (w 0x1abc35a80b9106e 0x32c326864f041e 0x13541a8819f01b6 0x7dc3ed84630fc2))) (q (q (w 0x13ea108c7fd0f86 0xd9c0b7831508da 0xac42a885090186 0x67c15487e08187) (w 0x10f427580c7143a 0x1f6c0ca84230972 0x84436d81f70ee2 0x16942cc852300da)) (q (w 0x177c40287fd0f86 0xc406187d5033a 0x2a42d6851b0a3a 0x1c5f285510a12) (w 0x11c40b740c38f1e 0x95a0cfc877156e 0x1d940618b1d0a06 0x2a415885af033e))))))))) (q (q (q (q (q (q (q (q (w 0x30e2848551093e 0x30a0cfc19f0ec9 0x22061c9690c62 0x18c41c141f7867e) (w 0xaba061c0c30427 0x25d42874223883e 0x1a9211ec9cb12e2 0x1bac1c5424188fa)) (q (w 0x1b440c810f09ce 0x137443188d68487 0x9ae01e8be48497 0x9cc15d82e307e1) (w 0x3a42e0853a84f3 0x14e42d7825681d3 0x694074425783ae 0x134a074c3230a92))) (q (q (w 0x20dc384864f16fe 0x1a0c34580db0e22 0x6645b286890d0a 0x135408d8351034a) (w 0x22aa0ccc06d0a92 0x13a13dc5a506d2 0xc5a027c277020e 0x1dec15485af167e)) (q (w 0x204c10985530152 0xa9e2a98a868523 0x21dc05f831b04ad 0x154c2f08277048e) (w 0x1f6a05fc1d71026 0xf45f284f512ca 0x1d9406187ef0aa6 0x18c43ea87e1054e)))) (q (q (q (w 0x94459f403d8426 0x2abc06f86490ab6 0x17645f287db10fe 0xa4405f89651026) (w 0x1d9401e878f03ae 0x154c3c387e1054e 0x1e0a01ec9690c62 0x1c0c4ee87530aee)) (q (w 0x75c11380bb0cce 0x1f542f0829d09aa 0x154c01e8445033e 0xe4205dc2130c62) (w 0x304500810f002e 0x9dc027823d0296 0x18a431e80c30a46 0x2adc3e185e109aa))) (q (q (w 0x2ec3c7806d0426 0xf4222816f033e 0x5e31887d50aa6 0xaec1718757121d) (w 0x2d141f9872b04e6 0x14140cc825904a6 0x2f9410885990152 0x178429185f3002e)) (q (w 0x46c1a887fd0f86 0x25a406187ef0a92 0x67c05d878f00da 0x1f5401e84d50aa6) (w 0x5ba00bc2130c62 0x5c31889910ab2 0x13342ae40179266 0x1084231843a807b))))) (q (q (q (q (w 0x2a60d18be4809f 0x2f9205dc4230f55 0xa3430740bf8526 0x17f425b842314ba) (w 0x46e17a85808187 0x213a0ccc009077d 0x3c0cc41a387ee 0x84635b83068333)) (q (w 0x213a113c49909f1 0x91e1fb823d8b3e 0x29b212bc2bb121d 0x3ec461428d898a) (w 0x130c230825c8523 0x29f4276848a84bb 0xa762aa8a968527 0xa9e23c833506ed))) (q (q (w 0x2eca083c10717c9 0x2312154c5890d1a 0x21643c042b196ba 0xb464bb8be4858f) (w 0x2f9216ac2d517c9 0xa545f241af835e 0xbd64088be4852b 0x2f92167c2cf17c9)) (q (w 0xa5c5f241018202 0xa6614c8be4852f 0x2f92085c2810215 0x3c45f241038206) (w 0x3b60768be481e3 0x2f9207ac0f517c9 0x4245f240fd81fa 0x6ce0d98be48213)))) (q (q (q (w 0x2f9213bc27717c9 0x6d45f242cb8596 0x6e60dc8be4836b 0x2f920dec2810379) (w 0xb645f2428f851e 0xb5e16b8be485b3 0x2f9217bc3b517c9 0xb245f242ff91fa)) (q (w 0xc164758be48593 0x2f92186c89b17c9 0x24f45f24311934e 0xc9632d8be4862b) (w 0x2f9219fc8e117c9 0x279c5f2434b935e 0xb4e1698be486ab 0x2f92002c00517c9))) (q (q (w 0x2a3c5f2435f9072 0xda64228be486cf 0x2f921bbca9117c9 0xa0455343798d5a) (w 0xdf65618be486f7 0x2f921c0c88b17c9 0x26c45f2438b890a 0xe665ce8be48723)) (q (w 0x2f921d4cbd917c9 0x2f1c5f242f185e2 0x8ae1158be48767 0x2f921dac53317c9) (w 0xce45f240e381c6 0xefe3aa8be48673 0x18aa0e9c28103a5 0xa0431a43c58502)))))) (q (q (q (q (q (w 0xf3e14086ee878f 0x2f921f0c7ad17c9 0x1e7c5f243e78e2a 0x10064418be487e3) (w 0xeea003c00717c9 0x3045f243bb8502 0x1460288be48183 0x1f1a0ddc2810375)) (q (w 0x71c5f244178502 0xfe01f8be4838f 0x2f92013c02717c9 0xa04047402f805e) (w 0x5860b08be4811f 0x2f920f4c1e917c9 0x1c045f2415382a6 0x52e0a58be4883f))) (q (q (w 0x2f92214c2810f25 0xa0415340c38186 0xcac45d81ac8503 0x10dc2e2893e835b) (w 0x6600d8019054f 0x1a0200dca1f0fa5 0xe4c04b432b94da 0xb0c0b5806702ca)) (q (w 0x88a04bc4ad094a 0x1abc35988250cd6 0xc0c3948b8682d7 0x135436988e502d6) (w 0x11fa111c4ad094a 0x1a4c050891b01aa 0x1bf439082e3170e 0x2e41c983030e52)))) (q (q (q (w 0xb12050c4d50446 0x20dc38689d31636 0x1ca433386710726 0x32423f40d58dfa) (w 0x88e52088028193 0x1fe40b582af01aa 0x19d206ac0c90f7e 0x1eba0b5c837104a)) (q (w 0xb1621083310dae 0x1f021b7c42106dd 0x119c2108a3d14be 0xdbc0db44318c7e) (w 0x200a1b7c4310022 0x1b5c063873d071e 0xcc40c482c504ba 0x6dc26584e913d2))) (q (q (w 0x119c00883e11676 0x297a008c36f0842 0x1f020c4c42108ce 0x108451e81890c76) (w 0xf4a008c01108ce 0x4431d830b0842 0x62658d88e48023 0x520dbc0db1236)) (q (w 0x137424a40018002 0xb162a4842c802b 0xc1c1ef84d10399 0x73635886c90e0a) (w 0xccc2c585610a35 0x15a40da85208617 0xcce2b087948663 0x2eea1b7c6310fbd))))) (q (q (q (q (w 0xdbc3f0438f8e26 0x1bf4394851286df 0x11e439f43d38606 0xf7e07786910ff6) (w 0x662140c5610501 0xf7c216c3cb080a 0xa0614080ef0846 0xe841e683e90331)) (q (w 0x11e419a856910ba 0x1a443fd84230bae 0xa0614083df01de 0xf7c140842d06cd) (w 0xc5a140c0ef0846 0x1e61d2839b00f2 0xc6c1d0808b0789 0x3bc34883170f82))) (q (q (w 0xa0439d8335061a 0x20021b3c56108f2 0xd9c00784b71572 0x1e4202870b0796) (w 0x11e4140873b0ac2 0x1e6348833501de 0x132412285890329 0xcd42d9885c81df)) (q (w 0x125c0f882a4832b 0x2f40ca85cb0b66 0x8c085808d079e 0x1014077842314ea) (w 0xe6c1e584110826 0x158403c83350742 0x27a434a80ee811b 0x2f654e8561066a)))) (q (q (q (w 0x20c011808f14e9 0x7d40de408f866a 0xe942d98520832b 0x158419a8023005a) (w 0x2cec18b402395ba 0x2002011c6910046 0x2f401184531306 0x16e2008c08d0022)) (q (w 0xfb415b8b2f032a 0x198c0e982e1005a 0x200434a853f0b12 0x1d8c0468561066a) (w 0x8e00887df00f2 0x8c016c25b1001 0x18c43dc4023866a 0x8c00b83730c76))) (q (q (w 0x1322008c08d0022 0x175c03d830b0e82 0x6ec53a853f0852 0xcd40088003082e) (w 0x42a008c56100f2 0x110c2eb84250c4e 0x1e419a80110876 0x2a3400740118ac2)) (q (w 0xdec18c830b00f6 0x25ac27585d70846 0x158419a86910876 0x101439640238022) (w 0x10940cc837b0632 0x2362b083350d22 0x2f60078405031d 0xe6c085c5b30a35))))))) (q (q (q (q (q (q (w 0x29d407983170636 0x12e405e8691011a 0x158400880230986 0x23c199408d866a) (w 0x4401184b9011a 0xeda008c561066a 0x175c0cc80bd0672 0x41c4618a750176)) (q (w 0x441f885610d22 0x10440774023866a 0xedc18c839b0876 0x158434883170762) (w 0x8c19a801107e2 0x2f4205876a8047 0xce42eb835e811b 0xcd40468022811f))) (q (q (w 0x8e2b08011011e 0x23c2e585d90a49 0x441f886910ac2 0x252c033408d866a) (w 0x2bf43b187e70ea2 0x172c2f9808d0742 0x29d406384b500f2 0xfd4211843b0942)) (q (w 0x8c1de876b0826 0x441f88691011e 0x1dac08583350ac2 0xfc40478023077a) (w 0x158419a86910022 0x109421181988023 0x19e04b80a08047 0x183a046c4d70fbd)))) (q (q (q (w 0xc0a047cae1051e 0x1bf434982e30556 0x20dc311872901aa 0x13e438687030d6e) (w 0x1dbc312880309aa 0x1e3404784a1098a 0x146c19885d10bae 0xcd4400858904b6)) (q (w 0x10bc1ba88430ac2 0x1f7c23987e70ff2 0x23e008846108ee 0x196406b8b970c45) (w 0x200c26a84f90e1a 0x13140ce876f0c4a 0xdd4421833504b6 0x1f7c23987e7085e))) (q (q (w 0x23c008846108ee 0x4423b88010942 0xc0c16f80b2812f 0x227440586b102d6) (w 0x173c40185d10d3e 0x20042c486250a36 0xdd42b08335107e 0x118423b87df085e)) (q (w 0x67404b808f0022 0x23e008847702d2 0x23c00884770059 0x2d7c1444011866a) (w 0x6e414b402d83c2 0x25e41a8134811f 0x244a059c4dd05d5 0x8843c740bb8986))))) (q (q (q (q (w 0xc740ce82a6817b 0x3be06f851b0a3a 0x42e18f83fb070d 0x63e4f982331715) (w 0x19c409dc7090275 0x6b607381ac832b 0x6ee3e98a4b0fbd 0xebc010809f042d)) (q (w 0x110c3b681528043 0x58408083690c0e 0x4e62528138813f 0xde0428087006d) (w 0xc8c2a1838f0dc9 0x1934107415394b6 0xecc05e41d38b2e 0x7c631d875c83c3))) (q (q (w 0x1dc20fac54308a1 0x18c304415182a2 0x27ac0e9406381b6 0x88635b86710d0e) (w 0x22844c489b3065d 0x7940f186bf0952 0x2dc20d82e304b2 0xc2410789d504ea)) (q (w 0x16c03181d30606 0x1a7c459860900da 0x227435887090dce 0xa2c352866f0266) (w 0x106020838880b7 0x27bc30b406380be 0x78e0ff80bc816f 0x2fa0dac1b50179)))) (q (q (q (w 0x18f40b441e58bb6 0x83e093834a83ff 0x48609081250f81 0x53c02481e508b5) (w 0x180405e4049824a 0x7963a187d8824b 0x2f203bc0770179 0x7ec05e42458ada)) (q (w 0xb8c12c869883f7 0x1bf45ac83030612 0x9d631887c084b7 0x2caa140c7970179) (w 0x2f2144c0bd08ee 0x17c4550428f86fa 0x9d613a86dc854f 0x662155c56f0179))) (q (q (w 0x60c07b41998026 0xade1d787e481ef 0xbba175c4790e75 0x11bc04442ef84ee) (w 0x63e11c818e8113 0x6204fc1ff013d 0x99c05e401981ba 0x99e13480bc81bb)) (q (w 0x2f20d7c1af0179 0x15c405e42698ace 0xc2e2b180bc8613 0x2f218bc5570179) (w 0x98c05e426f84de 0x21604280bc84c7 0x2f2045c08b0179 0x1d405e407f80fe)))))) (q (q (q (q (q (w 0x1ee03d80bc80eb 0x2f20d9c1b30179 0x74405e41cf839e 0x75e0eb80bc83a3) (w 0x2f20d8c1b10179 0x75405e40838106 0x7e60fc80bc83ab 0x77205ec1fd0179)) (q (w 0x77c0df41dd83be 0x6f60ef81bc837f 0x2de20efc5e713a1 0x9dc1df41fd80be) (w 0x55c02e81308637 0x22d424488e502ce 0x199c33d874d02fa 0x1cbc18986f511ee))) (q (q (w 0x43fe87c312da 0xf0400b87f509ae 0x45c17481751472 0x23443ea41318706) (w 0x18a440285e50262 0x15ac222816f0f62 0x1b0a098c7d50c7a 0x98c10b41578be2)) (q (w 0x23d4401416784ce 0x20044fc862507ee 0x1cdc25482bf0b76 0xb1439c8419120a) (w 0x1f9c55588590e22 0x99e2a481a50646 0xc8c0e684db05c9 0x7363fc87050a92)))) (q (q (q (w 0x152436781fd11f1 0xafc25181cc83fb 0xafc0e642c58576 0x161c39b41cd8576) (w 0x73422f86e50e26 0xafc2a48323058a 0x73607486bd0e4e 0x7341d383fb0071)) (q (w 0x152419185e90d8a 0x1a140fe86a70d92 0x1fe406982bb057e 0x7f403180e901ce) (w 0x152419187f90576 0x1a1407480e701a6 0x1040f540638d92 0x106364868500be))) (q (q (w 0x12ec57f82410509 0x28cc1fd83d904e6 0xc8c28f838d0712 0x19342f48549034a) (w 0x17e07480d301ce 0x1cdc1ad83a70b0d 0xa14351871309c2 0x694191820304e6)) (q (w 0xd3412a41cd8a92 0x28cc322867d0d62 0x1b140e681fd0c9a 0x10435e87270bd2) (w 0x18c19181a50a92 0x3a406980e70d0a 0x2462069caab0ff2 0x1c4c37286a30cca))))) (q (q (q (q (w 0x34c57f8039093a 0x3a42f486c506fe 0x6942a4804100be 0x1a1436480630646) (w 0xa1201ccaab0ff2 0x1b9432c8713169e 0x12ec57f84330dd2 0xe41c3810b07ee)) (q (w 0x1b2403180410bd2 0x69419187f91556 0x99c07480e70a92 0xd940ea89ec8073) (w 0x11bc093814f1642 0x28f419540418116 0x108426284611126 0x4540888a0e80bf))) (q (q (w 0x1f640d689d50642 0x216438488d700be 0x1adc338867b0cb2 0x1fe43a787470e9a) (w 0xaec40082e90f7e 0xbcc3b780cf057e 0xcf4082844080c7 0xebc44887d90842)) (q (w 0x3c004827481a7 0x10c05640098026 0x56c13a400f8162 0x4e0ec81db042e) (w 0xa9416f85d906d5 0x75c33c810f053e 0x10e41b88250bde 0x1cd455980eb04e9)))) (q (q (q (w 0x49c0c280ad95ee 0x39e3cc8a6c8163 0x632075c1b302c1 0x4160a7814d010a) (w 0x59a085ca5f079d 0x5360ab80bd04fa 0xe820adc3410621 0x14b41a487a50062)) (q (w 0x59e05e81e30386 0x61607e81b30531 0x6362928a4904e9 0x6b6084857f0609) (w 0x204c151824903b9 0x1fa20e1c27f0252 0x8b405e41cd8c62 0x85a0ecc29f054a))) (q (q (w 0x47c13a41db839e 0x7343f3411f8246 0x75c18b80bc8247 0x7ae18488d083bb) (w 0x7e20ecc1d903f5 0x11320fec2a1044a 0x73c177420389aa 0x87a0a2c2cf028a)) (q (w 0x141c0fa8bbb0d36 0x85c0d781e283eb 0x7460fc81d1008e 0x6c404980dd045d) (w 0x16540d8851c81bb 0x1dc03f82748363 0xbda0f1c27f00ef 0x4ac01f421f835e)))))))) (q (q (q (q (q (q (w 0xb5c10f422d83aa 0x1c44a98692843f 0x644eb8115106a 0x37c10d820b1556) (w 0x3762ca80dc8033 0x55e0eb882902ad 0x23a105c1831225 0x16544a2408f85aa)) (q (w 0xbd20dcc2d90372 0x19c44ac422f824e 0x183402480a88483 0x12623283810202) (w 0x22054c0691701 0x2d40ac4249896e 0x1da05ac18102fe 0xc5c0eb814d1026))) (q (q (w 0x53613781dc80ef 0x56613882a712a1 0x133c1fd825b0759 0x2624176887c82ff) (w 0x956139825683bb 0x1acc35a866b0275 0x86413e81da8277 0x5020edc2a3053e)) (q (w 0x19c438d813706fe 0xfdc3a7874910fa 0x262442786a90c36 0x50612a815f057e) (w 0x8662f8830914a9 0x196442c80190641 0x1c3438286b70ce2 0x6606f84fd0f46)))) (q (q (q (w 0x86610c80410ec5 0x86a00fc01f061d 0x91a10dc6b70cb2 0xc2c5dc424789b2) (w 0xa2c3f6831d033a 0x227406f8b75050e 0x84212bc3030d62 0x13f4034870d04c2)) (q (w 0x12441fb869d0f46 0xafc5db887d0d1e 0x1fe4174825504ae 0x1d32108c0df0f7e) (w 0x2d1430d874f032a 0x13740a0813b060e 0x200c10882e701be 0x1efc36987310c4a))) (q (q (w 0x128c25486310ff2 0x200c10882e7048e 0x12a431887d30c4a 0xc5c0ab41418946) (w 0x213c2cc89890fe6 0x2edc43e849107ee 0x1efc3fc80cf057e 0x19ec05a415784aa)) (q (w 0x774354874f046e 0x1da05ac2010b3a 0x137405a4077801a 0x8de57f81958cee) (w 0x1fcc3df87f902c6 0xba40ab825500ee 0x12a431886251006 0x13640d142478946))))) (q (q (q (q (w 0xba40ab859d048e 0x1dc3f986251006 0x55e25184a90c62 0x200c3fc8b59019d) (w 0x166c42741a38c4a 0x772123c4d907ee 0x14ac38e874b09ba 0xd4c10282010b3a)) (q (w 0x55c2f481a30392 0x1dc3f9824715fe 0x1fe4312880305d2 0x128c25486310f7e) (w 0x162406e852882af 0x1d8a06ec00d0fda 0x18c43e9814102ae 0xa2c5cc801e8283))) (q (q (w 0xf9200fc89d050e 0x1c3438f874f1452 0x68e31281ee82af 0x7c44241c98c62) (w 0x128c57f887d16b2 0x64200fc2550952 0x641ed83f904c2 0x57c15f868f0d3a)) (q (w 0x1efc3fc801f09b2 0x9541ba86251006 0x50410c80df0392 0x166414e41ef8c62) (w 0x81c3f9819103ae 0x19dc26e8019016a 0x12a4251816315fe 0x189440187bf0ff2)))) (q (q (q (w 0x86406f825506ea 0x1d4403180dc816b 0x167c427861b07f2 0x8c416680b509b2) (w 0x50410c81c903de 0x128431886251006 0x2d6c0674141801a 0x1dc17487f3048e)) (q (w 0x12a425182110ec6 0x189440187bf0ff2 0x1fcc12382368393 0x128c0b1876300ee) (w 0x8143df87f90952 0x189440181c905ce 0x14a42e881b083df 0xb343f685890c1e))) (q (q (w 0xe1448b41b1801a 0x8e4052884f0e9e 0x37c26e813b11ae 0xb9c3df87f903de) (w 0x5040e486251006 0xfe415f864a8393 0x166c427815f0d52 0x7be12a801f09b2)) (q (w 0x15340af8b590e45 0x68c00f81ef09b2 0x200c0a087bf0ff2 0x1f4c10c80df0c4a) (w 0x18c30d401f8392 0x2d40d884d90b3e 0x200c00f823105ce 0x7243e986250432)))))) (q (q (q (q (q (w 0x18c40a085410942 0x2d645c3823c803f 0x1bfc36c80cf057e 0x1c6425984d907ee) (w 0x192a05ac7bf0ff2 0xc1c4ee82bf0576 0x1d3435b87090606 0x50626788b50e9e)) (q (w 0x1d4436383ff0da1 0x8ec06e415f8fa6 0x1d2411886b70e36 0x1fe445a81410e9e) (w 0x169c17c859281bb 0x202c2dc897d0bfe 0x1d142c7840f01a6 0x1fcc18b81d704f6))) (q (q (w 0xba406782b901ba 0x1234267815f04de 0x1f4c17d86251006 0x3763ec8a8b0ec6) (w 0xaec051859d0c95 0x92c0af884f057e 0xba43fc84dd019e 0x18944018a8b0ec6)) (q (w 0x8e41f940a38fb2 0x213c15f82bb0347 0x137417480cf0496 0xe9c1fd80a30393) (w 0x58c3e980dd016a 0x128400f86251006 0x23d42fa880a8147 0x150c3f68589019e)))) (q (q (q (w 0xfec0e486251006 0x28c3e98803074e 0x7c3ec862500be 0x8c4174814081bb) (w 0x200c3fc85430362 0x1504312805f0fa6 0xb744b885928283 0x200c17d80cf1016)) (q (w 0x163c069897d001a 0x1fcc0eb827b0e8a 0x37405a848d0282 0x17c3e980a30a82) (w 0x58c25086251006 0x7e318801f0fb2 0x1dbc31282f31005 0x7e318801f0147))) (q (q (w 0x76c5c340b59002 0x21f2069c00d05be 0xaec1238aff032a 0x128c06782e9057e) (w 0x1f6c0b180dd8952 0x1f54499896502a2 0x1fd43fe87c3048a 0x1c6c2964141802e)) (q (w 0x8cc3a4850707b2 0x64405287ef040e 0xaec0f789890aca 0x33c1748019057e) (w 0xdd43fe87c311be 0x184406f84a90946 0x1f6c49980170fea 0x64200cc1410512))))) (q (q (q (q (w 0x1d2438d816704a2 0xafc15d8989014a 0x128c2548507019e 0x22c3ed87ef1266) (w 0x643b281eb0aca 0x1f0c3fa814108da 0x2d400b85e3048a 0xadc3a24019803e)) (q (w 0x1b7c24e401f8f0a 0x28cc125408b834a 0x1c6425983f70db2 0x213c0d1824a816b) (w 0x50617483a707f6 0xba40c881551195 0x19ec01d86fa82ab 0xee33e874f0d0e))) (q (q (w 0x94c0d1868f014a 0x1fb42a481a502aa 0xba43e9806d0ff2 0x200c06782bb057e) (w 0x123c31287f3003e 0x50405a83ab091a 0x1fe406782bf0576 0x1894401842f0f7e)) (q (w 0x643e988010996 0x152400f87ec82cf 0x200402f8166832b 0x69401d41678ede) (w 0x68c3f6868f014a 0x6540aa801f04a6 0x2d41d5848d091e 0xba415f82bb0282)))) (q (q (q (w 0x290440184dd019e 0x1b421787bf0ff2 0x1fcc0b381e70fa6 0xf0c365401f8032) (w 0x74a01dc0b50912 0x44405ac6b70ce2 0x22d405b874f022a 0x91c01d85f7091e)) (q (w 0x1b406782e90576 0x200c01dc4dd0a8e 0x1fe400c87d31482 0x17c00f842f0f7e) (w 0x1fb200fc8010ede 0x182437b819d042a 0x35c16087d300da 0x11840858a208283))) (q (q (w 0x1084097814113e2 0x55c1e9410b82c6 0x19c431286b51006 0x1b42a381370cde) (w 0x5063df87f90fa6 0x1fb421d831d0115 0x1fcc0a0801108c2 0x129416080d70216)) (w 0x1284210801f095a 0xfc8010032 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,712789),(2,8412688192242478899252),(3,15504023604),(4,14631420108),(6,163),(7,7674638256168252833927),(8,15369674953),(9,69821812514896399675121796),(10,4685909890619486216217),(11,2040039),(12,7932536851990615334952),(13,10331293683938851233812),(14,25390246441303524251942918),(15,614083247107102778363883200537),(16,4219253760957356236317245979197585),(17,117112150016204),(19,16912687156),(21,108313439338637),(22,419245490406791950403391823703690264518660),(23,9335020892328060756020),(27,76472970765273749857050711),(28,41210611379176817594188280122994761769),(29,11601851326022017983615877936160008015278294401049),(30,1540284404982276118),(31,118208641286196),(32,9150553444991278194728),(33,15238051006223309529128),(36,9335160505017161687092),(39,1121517267924459716),(40,9335083923479846879284),(41,9076770979996205637767),(42,609136323133350497794323972231),(43,29319919527911915526496276),(45,11601851326022017821312032847459316725868117827604),(46,14647043593583743614985),(47,9335169512216416821405),(49,521353796551962813485973232591716955365401),(50,9187478468785342161058),(51,172881056634404904272801227465333502320657),(55,423386199433322521),(56,178283314408939000453610389508),(57,102266460979345),(58,79723788034088),(59,127008022667304),(60,125908377215129),(61,110510113611816),(62,572024229395660865),(63,84121834528808),(64,435607955214782193932870705013816843116569),(65,110510113595432),(66,84122371432488),(68,532374972757682964120619630737),(69,31133566403657354145243156),(70,136353803935839),(71,8449410521610939695156),(72,62870636581019528467644549),(74,1040449725517078681),(75,14647975838706609225732),(76,12986944728738600427537),(77,954878033323925636),(79,68010194893609951653208116),(80,172881056634404904272801227475779668123673),(81,9335169479773038059573),(82,1720444884026662977),(83,5030510527697029477226264367079497),(84,1480779323962796200058800211902473),(86,7969961801733878522006),(88,972895729965310105),(89,210015244525627),(90,71947041400341473385902101002742546438),(91,4686022485557972779030),(92,1445725305884565583),(93,64382863906313925882445969),(94,1044931881714384936),(95,103366039601204),(96,1107991071516950580),(97,5132058767558347808823805551616052),(98,118207835963539),(100,423386195674996755),(102,2064480),(103,572010483352567861),(104,8560226109437931724809),(105,1000329906215088799356757205032),(106,8052730660229118212312928069328921),(110,172881056756109267229115274790504258510876),(112,1144037465621504206),(113,9408956496203809456180),(114,65894427067769522454855813),(115,7969952819826344042629),(116,3726625148993387438100),(117,959350842195345448),(118,84122639949876),(119,6896781907640951416353291023851545),(120,86321663205428),(122,117107988783156),(123,7969700589106730508421),(124,136903493492889),(126,84122639835188),(127,436899747228860438),(128,117108257234996),(129,86321663090740),(130,554662426678361923099286470696),(131,117108525670452),(132,117107988668468),(141,70125999554385140944257157),(142,31435871776159289402007620),(143,10268893316),(144,1117010915356762244),(145,1835104),(146,1121531562515169320),(152,1135044001134084121),(156,436899197473046557),(157,97020208170713515693719577),(159,1585320401457242185),(161,1108012517094449353),(162,9076667382907902787624),(163,13134568225872583925796),(165,1135024214086041652),(166,127003324907560),(168,1135023664799686749),(169,31133566511757490439618580),(171,15938558894019246301263),(172,115460348620828791330816051),(173,8449577176787116400692),(174,986374640124461203),(175,41210530531823794999465489485427097625),(176,117108995465268),(178,2398355975300804935697),(180,2031809),(181,1860069667755450433),(182,62870636581021727692275848),(183,16913187028),(184,7969952822025367298181),(186,4685909894469454905366),(187,9372062935482716618805),(191,3568292112821534112499934936021202642653323305),(194,846760851511083048),(196,980554900497293909560847351874),(198,609131789255725601508948066436),(199,115465624213968196416708655),(200,572017632325673008),(201,1139540462795194525),(203,574474001627545014367587459225),(204,119860929085644),(205,139104865665236),(207,138555177107480),(208,959377231817392261),(211,31435797935115607229014021),(213,12751806599),(214,1121514519010517044),(215,95118829191208),(217,90718635196456),(218,125905154768936),(219,3925075450783760369066426662858031348259635206),(220,76473007492139706985095220),(221,103372308125991632708026390),(222,774709854475821097),(223,1026915284114505769),(224,70125556787483129102409863),(225,9076834030386760695849),(227,1031441424602669108),(229,886453928013460644046087454726),(230,16711942240),(231,11745419304),(232,574460399773021121163970379816),(234,11208286248),(235,15503515688),(236,9076843010648181899304),(238,519972560299817519759766127567471764783148),(239,1148544913740734662),(240,125906698272808),(241,98416559464488),(242,1736788),(244,16911859736),(248,136899398991896),(249,58488181990143066294456934038170517532),(250,3992318007127934411533372769555606571399544898),(251,1031444175261311109),(252,1044931881714614312),(253,1044926384022028328),(254,609136623999615735608856821800),(255,193),(257,103367843513969610435272711),(260,32038784983802034472189980),(261,66498484090637877402304657),(262,107),(263,1108003717578432564),(265,2039904),(266,139103724937380),(267,102266259734690),(269,1950094376336465940),(270,490934144717955118),(271,139099831173160),(272,4828284216538656316666435257155900582643572754),(273,2031742),(274,105016045478050),(275,4685968444013859799102),(276,76473118312215738227761288),(277,139102516387892),(278,118206560108584),(279,1108003718585065524),(282,1720444882952527919),(288,15976668343618211487769),(289,40878142403238241188206586428999933977),(290,16712015912),(291,4685936918815461417022),(292,1139532216055480524),(293,572010484359241776),(302,7933059331129169125523),(305,11879702568),(308,136904835899432),(309,8412152194057900466201),(310,1108012517295775942),(311,11879456808),(314,9798992004),(315,1466420),(316,38387121307833780555612201),(320,136903627808808),(321,38387453479834795660140561),(324,136903493492776),(326,9335025395928023670917),(327,125904013918248),(328,7969952819276588228761),(329,5030592245342030360152408532910228),(330,97867541938228),(331,846774597487591476),(332,103365100077108),(333,16980181064),(335,12752044182),(340,9335092958719668560078),(341,15638011944),(343,983009019209995691254937231378),(344,314467903286721405687140171836),(346,9335092958719869878472),(355,15385021453372368724041),(356,851275997957562420),(357,139100906020916),(360,12617556020),(361,139101174267956),(364,139100905775156),(365,29319919473868719998050324),(366,9335183032362355490978),(368,136354073288905),(373,959382182840967301),(376,127005338288180),(377,572010483352510493),(379,12617809972),(383,139098758094900),(384,2031841),(386,11007066164),(389,15638241320),(390,7969952822025031721012),(393,436896997912944662),(394,97868145918004),(395,15638257704),(396,950348591616016516),(397,117110606078004),(402,76169411045731338307141684),(403,76775349870719781553152165),(405,614084758375580238029186572422),(406,9076798001594171465878),(415,1139514621251829812),(417,954875284611965060),(418,1026932878649892996),(419,1026937276964839556),(424,423386198627786759),(426,9335025395928627650612),(428,17614238568162113323670618696392425476),(438,8117414155484079988869),(439,1753174),(440,8486470664937689784454),(443,968358592548855860),(444,689132665597231156),(448,990910129816936500),(449,16913473632),(453,125904350126132),(456,9335182999372375965748),(457,1265581320789745743),(460,139098758258740),(468,1144049555349864500),(474,139098758209588),(477,1134990674685763605),(483,1139537709519003701),(484,1044961022799651021),(488,4686022481711024578585),(489,435582533303392589543607963695422059651101),(490,9335083938325132976273),(494,16979787800),(496,990910679572701236),(497,16711745608),(499,8117526774614708133940),(501,9076770979996205965462),(510,38387232159450403762200638),(512,117110606028852),(513,3468379734762661847065),(516,30527332525343722908581896),(518,1040455223679312073),(527,8117526774615043514420),(531,1148538315999994054),(533,9076816019291618295955),(540,12544222866020157857817),(548,15089733919008555704326),(549,255041944922882352690147565590),(550,12618036868861837647879),(551,16913473600),(554,31133566403653505653219348),(555,628947897159993720095716720790),(576,122060220833945),(580,262471399174598938578800623644),(584,122408425186410819356295234),(586,38386973864499874327928857),(590,13134545706772720951337),(591,127558852821167),(595,127008962617545),(629,990910679572783251),(634,3726625148993387438105),(639,1585320400316342301),(640,33249260523574189116170278),(645,15436906723),(652,3468379737509561810964),(659,31435650401709160040374280),(660,76473265944715673285705885),(663,3579091739247999762454),(664,126034501659974902867107860),(669,257522056684620191652699734036),(670,1148544912062988454),(690,136904567349449),(697,16913473662),(701,1540300897656692758),(702,1139529467276009619),(705,1121517267924459668),(706,141574580437472461531079393268395602673689),(757,21103746035594396545697033529974014005),(765,436896997979660308),(778,8043748802220925706402),(780,3579091739246523285552),(782,16980574304),(783,16980115520),(784,16980574334),(785,2072640),(791,16644841598),(800,8032705751221024315005589015511069),(806,1823994134176776196),(809,136904567349401),(811,3481897),(812,3547445),(814,4685936913317500362777),(816,175930383802428),(821,3449113),(823,3514649),(824,3547417),(825,14905446628856040898589),(829,3547423),(836,31433842382078812268691464),(841,1783483730447679532),(852,4685968442362645954608),(853,38386973864503724162424852),(859,3547457),(860,1040455222470844551),(861,626467786099326739774585774268),(867,1117002668414541833),(870,153937466564628),(873,14942340130748496445506),(874,609123929872343606670033346633),(881,15384967400829044949012),(889,2629913),(894,1441221704109383721),(900,3514721),(905,3481957),(908,262471399174598936929398964252),(910,3481959),(912,1261030437598470149),(916,1441187617906696221),(919,15237582618667453587521),(926,1134992872366907445),(929,16711843924),(930,136354073264332),(939,14499438108649850052614),(948,2150098845719558013830939430526982),(955,1002816059322052934992117514246),(956,136349710737540),(962,127008962699471),(964,136904567349461),(965,2080894),(980,1585406721173233756),(989,1950094376940412945),(992,136349240836228),(1013,972895731106570390),(1027,12618036868861838114889),(1029,626473226892776360596723966005),(1030,139653010940109),(1035,1720444882952806462),(1037,3468379737509561810952),(1038,436896997308571656),(1040,1540284404713701401),(1042,3383639),(1048,1130524467246309524),(1051,3383679),(1053,11363568183911840456729),(1056,119307279958088),(1062,572010485097603134),(1068,3416405),(1082,16711680064),(1084,1116976830227316788),(1086,262470492037476332793191841836),(1097,9335025395928627650708),(1102,3416373),(1104,25692699239112873404039188),(1105,119307279974472),(1108,3579082728199984545812),(1113,3383655),(1114,1720444883154198590),(1115,14161330326),(1120,3579091736498750930966),(1129,3137879),(1131,175930383802416),(1133,31435650401713008532832264),(1135,139654888955999),(1138,14610298737421724516418),(1139,16711352344),(1140,1135032463845400645),(1145,4686022487209388245054),(1146,572024229395562561),(1152,3579091739247999860806),(1155,3579091739246523301948),(1165,1787965337157812228),(1167,1531274456545517588),(1169,138552894742660),(1170,193522570109020),(1176,17047691390),(1177,2039934),(1178,3579051200253008257044),(1179,1139538264443338916),(1184,3481929),(1188,16711860310),(1190,3579082725447514095624),(1192,1720444882952634419),(1196,14647975849154721423385),(1202,136904768676053),(1203,1261048030589820950),(1204,2039872),(1208,139650863194285),(1214,136353871487108),(1220,314470321470415540720478142508),(1229,127006345150639),(1237,1144019871287713966),(1249,1116971876787560489),(1257,1585336894333083677),(1258,1585336894333083733),(1262,1585320401457192977),(1277,8153897781426362400790),(1281,990912328840544404),(1286,13134568226422474448964),(1291,990910129817288852),(1292,193520556761168),(1304,194065480204296),(1305,14905446628855839596585),(1307,4686022485558174400572),(1308,4685909891720206098454),(1309,9150584978438899777668),(1310,972895731106521223),(1312,2089208),(1313,38387896201692564689477661),(1325,12544240884268099248148),(1327,990910679573217413),(1339,9335178530960543547549),(1341,1121518367436087446),(1344,1441187619047546897),(1347,136904768675993),(1348,9335025395928627650713),(1349,1139528917520195737),(1356,1040449724912705683),(1357,9187469458837173674137),(1365,67),(1371,136904768659609),(1380,127006345150630),(1382,3800466176181677662233),(1387,4685909894469320687636),(1388,4685909890619486216212),(1394,16711852233),(1398,1130524467044843668),(1407,123314344747336099095494722),(1420,1022438075987951764),(1421,193520556818509),(1426,1010265461440143036158426333250),(1430,1135017066924613713),(1431,1071984268623061157),(1438,11363649242107862130708),(1444,15089819494548301324294),(1445,990909029500002437),(1454,124826276812127629019258942),(1456,119688342114800850189107244),(1463,564567156804165031984178462852),(1467,12618144960200965808201),(1475,14905541226988472623148),(1476,7139722650202174111517055874777132),(1481,119687567144357779625852969),(1497,129757876101316),(1499,14905446628856040955950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749861 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x14242a7858901dd 0x19a43f6889d10b2 0x37c3e9801b09ea 0x2284068840881df) (w 0x694031881712a2 0x22031c2e901be 0x9b42c484a70326 0x1d4420980630fda)) (q (w 0x33c17482b902ca 0x15541b185ed01be 0x1fcc07786251006 0x1dbc312880309ba) (w 0x200400f87d90956 0x90434940638032 0x64405282530e9e 0x33c15f82bb1312))) (q (q (w 0x64312880301a3 0x128c40087bf0ff2 0x18c00f87d90952 0x200454580a2803f) (w 0x18e00f87630fb2 0xe627984450071 0x97c0c840a38fa6 0xf2459787510b32)) (q (w 0xd0c0de82b90416 0x2ecc4018031019e 0x8542a786250b12 0x200405187ed0a12) (w 0x252051c0c7085e 0x155406782b90d76 0x28c077c6251006 0x1d8c40080190942)))) (q (q (q (w 0x18c255876f003e 0x2cbc2cc80a48147 0xd0c0de87470792 0x200c18e80310dc6) (w 0x18942c48bb3033a 0x1fb428482150a9e 0x200400c87d301d2 0x3bc0518063085e)) (q (w 0x7c3b188010942 0x37431040a38fe6 0x12ac40087bf0ff2 0x115a052c0a300c6) (w 0xdb409085f10112 0x97c43e875107ae 0xaec4c4819104a6 0x13cc06782b9057e))) (q (q (w 0x3440187bf0ff2 0x2943e988a30c4a 0x200400c84a1088a 0x12a4251801f0ec6) (w 0x28c03184ab0ede 0x18e23880ac803f 0x28e00b86310fe9 0x49c03140a5803e)) (q (w 0x19640ab887c80c7 0x1a24280802d038a 0x26242a281a5034e 0x14c43a3861a805b) (w 0x28cc10e82fd0922 0xaec4c4802d04a6 0x15140d2805b057e 0x31c2c18742805b))))) (q (q (q (q (w 0x20dc0ac405b8942 0x127409580530e1e 0x132c18e827508aa 0x13c2318a5f09d6) (w 0x178c3ed842100ca 0x12844998631001a 0x29400c801f00b6 0x4401d87d480a7)) (q (w 0x1ff43ed87ef0eca 0x24cc0b186310f86 0x14c00c801f014a 0xec54d87428077) (w 0x1fba01dc01f0942 0x14e31887db0f12 0x160c18e80c70115 0x18c43ed873d009e))) (q (q (w 0x64250803b00a6 0x34201dc0a5003e 0x1ff43e184a90946 0x13e49986310eca) (w 0x69422a85c50a75 0x194c02740538a8a 0x64413c85ea80b7 0x60c3a9825f019e)) (q (w 0x1fbc2b98aab00c6 0x128c027863100b6 0x18c40a8404f8952 0x29401d842f009e) (w 0x84c00cc019003e 0x5c00581c2803f 0x6430e400b8bc6 0x6600f8801003e)))) (q (q (q (w 0x188a00fc1270159 0x64227403b8032 0x1b1c29340198076 0x1852027c7d30ea2) (w 0xec400405b82ba 0x126c3a240198032 0x200201dc3eb08b2 0xbec31140638c46)) (q (w 0x20340738a3a80cb 0x392045c421075e 0x20c19b83b906ba 0xba456b40a581ce) (w 0x8e408880a8815b 0x19c41838133026e 0xafc113870d0d6e 0x33c17484dd124a))) (q (q (w 0x3463e987bf0032 0x8e405480970d25 0x1c3435b867111ae 0x249415f82bb044e) (w 0x32c06782e909ba 0x1fe400c80d101b6 0x1f4c3f387af0f7e 0x25e3b181690446)) (q (w 0x2a63d782f30445 0x116c079825d00b5 0x17c451e897d04ea 0x1dbc2108461014a) (w 0x200a02dc00d0152 0x2964008625015a 0x6402d87d901be 0x1f9c3b180970f5e)))))) (q (q (q (q (q (w 0x247c59e405b82d2 0x200a04bc89d10b2 0x19c4520870d124a 0x643e9806d026e) (w 0x200c17986228153 0x20043b787e70c4a 0x1f9c0548762815b 0x31413a40a980b6)) (q (w 0xec07080e70656 0x22c2f8832d07d6 0xee2108461147a 0x2b4054805f1001) (w 0x22e518892480bf 0x22c38681150169 0x1b411180a9924a 0x1efc3fc80190fa6))) (q (q (w 0x11844498800816b 0x31c0658063016a 0x1d8c21080ad00be 0x18a02dc05b0fce) (w 0x16c3ec80df014a 0x16e3f387630032 0xb2202fc00d042d 0x3419f40a5801a)) (q (w 0x3160068318816b 0xe42068c00d0a51 0x3416e40dd801a 0x39e006822481cb) (w 0x222039c00d00e5 0x340104089801a 0x27e006809e8043 0x742074c00d0319)))) (q (q (q (w 0x3400940ef801a 0x3ce00681448027 0x16a006c00d03f9 0x283202dc8010c6e) (w 0x1c4c38283fb1712 0x1b9442c88a9023a 0x296c19185430352 0x1dc02d410b82a6)) (q (w 0x200431b80ac80ef 0x115c2eb8142815b 0x17b42378127012a 0xb840cb409586c6) (w 0x77c29e84270bae 0x1674163887c8223 0xaec12385bd0e0a 0x213427c8227057e))) (q (q (w 0x137406782e900fa 0x2002095c7d9023b 0x4ce056805b1516 0x1fe43df80190256) (w 0x18c3f988030fa6 0x1eba095c7e71482 0x4ac23780ad0162 0x16240c940b180b6)) (q (w 0x10402d41418fda 0x1eec3a84041815a 0x127407b8717028b 0x158418e87ed068e) (w 0x10141ae83a3073a 0x16c23780ad075e 0x22d404c81dc81ef 0x1ad42cd88370e12))))) (q (q (q (q (w 0x97c54081910d5e 0x115a04cc2e909ba 0x1d44043808901ee 0xba415f82bb0132) (w 0x49c2f8803b019e 0x1fe43df80191006 0x16c23787e7015a 0x2c43f9812b0082)) (q (w 0x61c00f403b9482 0xec056805b08d6 0x1f4c01c8077003f 0x26c59740398fce) (w 0x127c5d980d103ee 0x8542c481410a6e 0x200415c8599056a 0x137417480cf044e))) (q (q (w 0x88c3f685090a9e 0x1f6401c87ed0f0a 0x17b405680190266 0xc0403187e7003e) (w 0xe404a801e8073 0x11bc088403b80b6 0x1f02020c55506c6 0xec20686b90236)) (q (w 0x2a641b185550082 0x16c00f803908de 0x7140c781ec803f 0xee379817e8073) (w 0xb638289d50059 0x472020c969003d 0x16e3ed88050ffa 0x1f0c3ed811d1009)))) (q (q (q (w 0x1e240518631041a 0x1d6a03bc21307c6 0xec09b4087823a 0xee1fb806d00ae) (w 0xec044c0cb0151 0x1b401d894c812b 0x1fbc3e1810a8077 0x201405187db01be)) (q (w 0x1dc14086310faa 0xa0404340998426 0x5c3af87611556 0x2643b381f10eb2) (w 0x266318801e810f 0x151c12187c30129 0x64036820d0fea 0x118c21085e3002e))) (q (q (w 0x21c04c87d5003e 0x24c40208019003e 0x22401d4095803e 0x13d43de403b80da) (w 0x1dc106803b0f6e 0x10404a8019010e 0xca4016403b803e 0x1f2406f8053012e)) (q (w 0x1ed43e887cf0f9a 0x21c03b80170076 0x10404a8019003e 0x1f7427a87f0805b) (w 0x1dc04a802d0fae 0x6400f8041010e 0x7c04c8382805b 0x2643b2402d805a))))))) (q (q (q (q (q (q (w 0xb600f8629005a 0x20141dd88df0d55 0x10ac277403b8fb6 0x29ec1f584eb04fe) (w 0x1dc40b8892304ea 0x13cc2f1880505e6 0x142c210846d147a 0xec31880170022)) (q (w 0x6402083830c62 0x18a400f802d0c62 0x3845b7402d803e 0x12041f58003101a) (w 0x178c00b842106e2 0x1f52001c12708e2 0xa01dc7f500b6 0xea001c4f30ca6))) (q (q (w 0xc4b48aab002e 0xe31482130c62 0xb4001856b150d 0x2002001c019003e) (w 0x20ec4034019878e 0x19a4333889d104a 0x86c5c38b5c803f 0x174320870d0e06)) (q (w 0x135400f81370eee 0x112c089811901ae 0x5f411f809c803f 0x2c6c38c848f02f6) (w 0x1fe43df831301fe 0x19ec381865f09ae 0x1bd441280690eae 0x20741a8806f0a32)))) (q (q (q (w 0x45c26b84031042 0x1f7c3df87f3069e 0x18c3f380030fa6 0xc3ef80190ec6) (w 0x1f7a00cc8010c6e 0x232016c00309c6 0xb4317403b8006 0x100c016c03b0fce)) (q (w 0xc3ef80630ede 0x20942bd403b8ec6 0x5d433383930912 0x45c2fd82e90d9a) (w 0x167414140418002 0x246c3268693170e 0x1efc020405380c2 0x18c01d81630ff2))) (q (q (w 0x188400187df0ec6 0xee400861d1002 0x1c34224803d1649 0x19c41c98357104a) (w 0xf609a881b0cce 0x1272029c05900a5 0x1c5c1018b1b003a 0x151411086f50e1a)) (q (w 0x7606580df034a 0xd437a867b0301 0xaec0298071089a 0xba4067803d057e) (w 0xf1c3f9801d022e 0xb41ba87f90f7e 0x443f680cb01b6 0x6401d80df0fb2))))) (q (q (q (q (w 0x1d8c00187df1006 0x1f9a00cc80100c6 0x200431280190602 0xdb43bc81488033) (w 0x151c46d401d810a 0x1354158402d869e 0xa940f181d8806b 0xee2f7831703ae)) (q (w 0xf640182f300c5 0x27743a881830039 0x200415c8703098a 0x1f6407d80cf0e5e) (w 0x200c26a80630002 0x6400187df0fa6 0x1d4200ec03d0ede 0x1de44ee807f029a))) (q (q (w 0x1fcc021803b0e06 0x200c26a8019003a 0x7600187df0fa6 0xb603583ff0059) (w 0x92a01dc17700c5 0x312029c3ff04be 0x2c64212802300aa 0x85401b83450882)) (q (w 0x1de404981bd0026 0x2ec1b6817302f2 0x17bc02987510306 0xae400e87d31006) (w 0x66c07d84c50fbe 0xc031803b1002 0x4e00c803d0ede 0x12245bb88d31169)))) (q (q (q (w 0x91c38187a91432 0x4c3f982e90e5e 0x1efc3e9803d0002 0x1f7c40180630ff2) (w 0x16c40e040138006 0x31440583610b66 0xa3414885d30046 0x1f644208a890afa)) (q (w 0x33c00088010ede 0x6400187df05e6 0x4c1ba880300c6 0x4e400861d1482) (w 0x9d200cc1f309f1 0xdba00ec08300f6 0x25a400940238006 0x1f0c3fe8040806f))) (q (q (w 0x8d44698b768077 0x1c0c5db8307036e 0x2d7412382b10d5e 0x36c326810f01a6) (w 0xf626a83510196 0x122420e85f707a1 0xc4c29788c10083 0xd3c00f803b007a)) (q (w 0x5bc26a82890faa 0xe0c3fa87fd0f86 0xdc00b80030002 0x4c2f280230c62) (w 0x4a00fc0131266 0x18c4009403b8146 0x1562078008807b 0x8c00f865d0075)))))) (q (q (q (q (q (w 0x4c01e8130803f 0x1d0a00fc023003e 0x7c49840238002 0x7e00986290026) (w 0x7c3188ab70ec9 0x4c3a18013048a 0x2c6c10e814680b3 0x1c3c0d288d70dfa)) (q (w 0x1fbc15d86af0e06 0x67c2af80cf0e5e 0x7c1b784d50026 0x16401d803d0006) (w 0x24cc0094037806e 0x7c4734037806e 0x3e43ea401f8026 0xdc009801f007a))) (q (q (w 0x4c10980130e86 0xe001836f0002 0x274c248813f0da5 0x1e14154401389fe) (w 0xde2608248803f 0xf4a01dc12904e9 0xea201ec0130ce6 0x178c0244059824e)) (q (w 0x4843f540498006 0xe040ad80370092 0xc01384650842 0xc16c8a76806f) (w 0x1fcc17480348093 0xc6c15c8003000e 0xc03c829b0c62 0x18c40718802806b)))) (q (q (q (w 0xdbc00180350202 0x11d425f809e806b 0x187c00180350246 0xc0ff8027006e) (w 0x71c07a8274804f 0xc13b822d051e 0xd542ed8296806b 0xde001810705b2)) (q (w 0x17b400f80c30429 0x12200fc0030b12 0x3a202dc4c51062 0x49413b81ad0016) (w 0xc40084630bc6 0x17401383dc80bb 0xfd403985b880c3 0x16a426e88f502be))) (q (q (w 0x17d42ff874501a2 0x23c14b833b0a2e 0xb6401780490326 0x1843d784c5020e) (w 0x151c31288030b12 0x1f4c02e801f0fe6 0xc13b80350022 0x1cc1fa8020805f)) (q (w 0x17fc19d88f50e8a 0x183c50b85f50bfa 0x8631288030b12 0x15c2ce81150ed1) (w 0x128411389070116 0xba402987510042 0x1fe4013818b09ba 0x13cc01a806d0f7e))))) (q (q (q (q (w 0x443e980610f5e 0x7c3f986251006 0x9dc028802f0ede 0xf2010c00300ba) (w 0x55c01c89d309fe 0x20dc32b86b50e1a 0x19b433786711166 0xd6201cc5470cce)) (q (w 0xba408a8907048e 0x31c01082b909ba 0xe4390813712ce 0x200c3f9802f0ede) (w 0x1fe402e8625003e 0x1ebc01a806d0f7e 0x187400887d300c2 0x7e02e863100ba))) (q (q (w 0x7e00f806500b9 0x3d413180ef0f81 0xc2c0e380b50596 0x6d413b81e1051e) (w 0x2392010c8010006 0x1efc3fc80d50272 0x41c02d402f89aa 0x17e451b40358006)) (q (w 0x1ddc3498769170e 0x19c439486fd026e 0x324320870d0d6e 0x1fe426a835101aa) (w 0x1dbc310806d0f7e 0x443e98589006a 0x1d8c00884f30916 0x200400f87df004e)))) (q (q (q (w 0x200430e80210f5e 0x52a010c80100ca 0x784147800d03aa 0x9a40da85e504ee) (w 0x1f5201ec0210006 0xf40088051959a 0x5c3fa801f1292 0x8401387650706)) (q (w 0x4431880208023 0x17c408080588023 0x39c0d5401f8006 0xc2c0ea81f903f6) (w 0x9e00089488043 0x2fa01ec0030529 0xc14b40578006 0x16e001829880b3))) (q (q (w 0x3b202ec003020d 0xc07a40618006 0x1a600180fc80cb 0x9da035c0030211) (w 0xc16c406f8006 0x1ce001887880e3 0xbfa03bc00305ed 0xc05240798006)) (q (w 0x20e001830480ff 0xc32042c00305a1 0xc18a40878006 0x22e00183248113) (w 0xb4a046c0030169 0xc002408f8006 0x24e0018208800b 0xdda04ac00304d5)))))))) (q (q (q (q (q (q (q (w 0xc1c540978006 0x26e00180dc8133 0xea204ec0030731 0xc178409f8006) (w 0x29600183b48147 0xf9a054c00307c1 0xc20040ad8006 0x2d600180c08163)) (q (w 0xfa003c003000d 0xc0b0403f8006 0x2fe00181e88177 0x8aa060c003083d) (w 0xc07840c38006 0x32e0018378818b 0x6d2067c0030205 0xc0d940d38006))) (q (q (w 0x36e00181ae81af 0x78206ec003041d 0xc14740df8006 0x38e001831a81c3) (w 0x87a073c0030309 0xc11640e98006 0x3be00180f281db 0x6e2075c00301d5)) (q (w 0xc11740f18006 0x33e06782748007 0x3ce2f184690249 0x3d60b780270335) (w 0x443ad80210195 0x8607080df01a6 0xdbc2f8830b0019 0x2340e780210002)))) (q (q (q (w 0x37c069806f017e 0x32e0e7800c8043 0xc2c49b808d0b96 0x34c03780110fb6) (w 0x32c04640e181be 0x1bc40080cb8616 0x125207bc0df01a6 0x1fa43b888df05d2)) (q (w 0x24cc0e7808d00fe 0x3cc134800d0c52 0x34c03785f101ee 0x3d4070802101be) (w 0x1ec2006c01101c2 0x34c03780ef0196 0x1e9a010c00d01be 0x842f8816f011e))) (q (q (w 0x3406980110002 0x440f2400d81c2 0xb7c0638ad88043 0x27400180b50ede) (w 0x842f880990ef2 0x34203fc2fb0fce 0x89c00484a10b52 0x1d442cc83d501e2)) (q (w 0x34128825f0b72 0x137417485610b12 0x1434038814105c2 0x1c244ac8188811f) (w 0x1acc35a859b0cd6 0x213426e88d70322 0x12543b7409985d2 0xba426e8099011e))))) (q (q (q (q (w 0x1efc010820d001a 0x1d8c3f380070fe6 0x2d2400d408f80fe 0x2dc57f8671022a) (w 0x2cc156807d0e9e 0x4ec18184dd0bf2 0x6e17487bf0fa6 0x6c04080390125)) (q (w 0x91c37e830304b2 0x1efc174813b0132 0x3404787d300da 0x1f9c00387f3041a) (w 0x84400807f0ec6 0x15200dc3010446 0x2fa01cc0ab080e 0x1b600d80558c62))) (q (q (w 0x11c0b683f505b5 0x434063803f009a 0x21402b892304ea 0x94433087530572) (w 0x137404c813b00a6 0x1f0c3fa83830faa 0x1bc00886311266 0x1594005820d000e)) (q (w 0x1b409780210036 0x66c0b74007801a 0x4401180070022 0x18c003c00706de) (w 0x18f400388750017 0x1ac13a40078016 0x35c01e400b80ca 0x19405a400d80d6)))) (q (q (q (w 0x3b4006897d04ea 0x1f6400f8763012a 0x1c308806f0be2 0x17a008c7e70fbe) (w 0x25c02d82b301b6 0x6e073827500c2 0x1a403b8971037d 0xc06e80b5011a)) (q (w 0x7e05f80070be2 0x86052807904e9 0xc07689ab0035 0xe2f8876301ba) (w 0xc0938611003d 0x2002001c6110ec6 0x5200dc0ed0042 0x25400d876f05d2))) (q (q (w 0x443d787e70006 0x16a001c7df000e 0x2c413a806b01ae 0x5601881be8023) (w 0xa00dc0c5019d 0x7d2001c8010c72 0x35c01d401f8a86 0x3b400d8083013e)) (q (w 0x252430880030bc6 0x274c00f401b8006 0x22cc4a087130e0a 0x1b84372885907f6) (w 0x1dc406c8439126a 0x1fbc3ea87c30fea 0x5c05f874311d2 0x25942f9846d000e)))))) (q (q (q (q (q (w 0x6c00182450bc6 0xc1c180031292 0x15200dc0030c62 0x1c00d8003012a) (w 0x6c0e680028037 0xba415888408007 0x23405181050fe6 0x3ac071811f0572)) (q (w 0x1d8c3ec8073013a 0x135405f80010f5e 0x16d405e401b8006 0x234008860f00f6) (w 0x182c008401f8556 0x93c05e85b900f6 0x86155801f04c6 0xac027826f001d))) (q (q (w 0x10ec1a7854304ea 0x8424587d3000a 0x1fb4097829f116e 0x11140cd800d0186) (w 0x1c074809b00de 0x7540468010801b 0x1284006400f839e 0x45c51c817507ea)) (q (w 0x135414f818b05be 0x3c06187af025e 0x3600184450336 0x4602f85ff003d) (w 0x109405483970881 0x2f403d801d0016 0x46155801104c6 0x19fc38e80330395)))) (q (q (q (w 0x150c00986f1025a 0x1f4c0dd8005069e 0x13e425080110916 0x34087816b0e06) (w 0x1efc09784d50a0e 0x3a43d787ed0ff2 0x66c00780c30ede 0x360038003088a)) (q (w 0x12c022826f015d 0x144ee812d0ea2 0xfd4008848b0fa6 0x5d40c584fd0942) (w 0xa9416f8703021e 0x1fcc2f78ac90086 0x1bc061800f001a 0x1114400819b01d2))) (q (q (w 0xc00d812f09aa 0x58c0204005800e 0x75403a80bc801b 0x13e4006808b0016) (w 0xfdc5ae826f0e06 0x1b542c282df165a 0xa2428387d50a86 0x1f0c3fa806f0bca)) (q (w 0x13543d887ef0ffa 0x9142228027002e 0x1540018631000e 0x18c40b7400b800a) (w 0x1400184450016 0xdc2c881be800b 0x2e003828d006a 0xdc22185910029))))) (q (q (q (q (w 0x3600384c5006a 0x3e20a810f13f5 0x4617581a11696 0x110c043800f029d) (w 0xe412686d4801f 0x1bc0568a030b9a 0xb43a8860d04ca 0x1f4c071808d0fda)) (q (w 0x29c51c4013800e 0x28c4cd810f027a 0x1f4c00780130fe6 0xc401480250022) (w 0x2ec044808d037e 0x1d8c039806f01c6 0x1426a80bf0f5e 0x3e00380030002))) (q (q (w 0x400c82af11c9 0x270c35440119636 0x2cbc1cb85990452 0x12400482e115da) (w 0x18442c883270326 0x4e00584c500e2 0x111c04881450de9 0xe7c004834907de)) (q (w 0x124170858f0b6a 0x3045768a03082a 0x4c0df8031004a 0xba400384c509aa) (w 0x1bc03880590a46 0xe5457680488027 0x131400580130b62 0x18641718b928017)))) (q (q (q (w 0x2340508231120e 0x1d42009c4d50572 0x241cb80670452 0x17f4576883111e6) (w 0x1644193860f0bea 0x135406a80130c22 0x240200ac7bf0ff2 0xe7c1a4802f095a)) (q (w 0x280c20a82e107fa 0x6fc01880250182 0x151429184d5002a 0x20c200ac0070fda) (w 0x183a00ccaed072a 0x186200cc0190b62 0x135412c82c30142 0x4c00c80148037))) (q (q (w 0x1efc3fc84d501aa 0x89c15e8b60802b 0x542508019920e 0x1fe400d84d501aa) (w 0xb8c34940158f7e 0x6c00a801d85ce 0x1dbc06a801300b2 0x1fe43df84d50016)) (q (w 0x94c354400b80de 0x129415e89890d26 0x6426a84ad0142 0x6c00e801b09aa) (w 0x2c02e876f01aa 0x2e3fc87bf09aa 0x280c2c781430331 0xc406080491632))))))) (q (q (q (w 0x15542f781bf01ca 0x1bc0388059098a 0xa4c0044007800e 0x1242e885d30286) (w 0x131400385910326 0x290a003c5ef00e2 0x22d400840098bf2 0x2e441b866b0e12)) (q (w 0x1bf435786b30d6a 0x135406480090d26 0x35400d801d0036 0x263fc87bf09aa) (w 0x111400580070fe5 0x243b7805d025e 0x122c00640078006 0x243b7805d000e))) (q (q (w 0xc09784451002 0x1f64002800f0f5e 0x154000c0030002 0x5c02887f4800f) (w 0xc0038ae50c62 0xa002c001000a 0x7fc00280010046 0x18dc06640018246)) (w 0x63c5800109e6 0x86291481 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h28 h44 h58 h59 h62 h64 h91 h92 h120 h122 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2749861 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4165 u60 60) u62 62),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1044 21),(R Z2034 u56 56),(R u121 Z3144 121)⟩,⟨Z182,Z1288,Z2268,Z3506⟩,⟨Z501,(R (R Z1628 u28 28) u64 64),(R u128 Z2480 128),Z3756⟩,⟨(R (R u15 Z749 15) u16 16),Z1830,(R u101 (R u85 Z2745 85) 101),(R Z4011 u60 60)⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1085 21),(R u121 Z2093 121),Z3263⟩,⟨(R (R Z347 u69 69) u79 79),(R (R u91 Z1389 91) u92 92),Z2329,Z3564⟩,⟨Z542,Z1724,(R Z2593 u122 122),Z3794⟩,⟨Z896,Z1868,(R Z2829 u56 56),Z4066⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1144 21),(R Z2168 u122 122),Z3317⟩,⟨(R u65 Z447 65),Z1512,Z2372,Z3641⟩,⟨Z602,Z1758,Z2647,Z3875⟩,⟨Z934,(R u37 Z1907 37),(R u57 Z2926 57),(R Z4098 u60 60)⟩⟩,⟨⟨Z152,(R Z1205 u56 56),Z2251,Z3385⟩,⟨Z476,(R u15 Z1556 15),Z2399,Z3707⟩,⟨(R (R Z670 u69 69) u79 79),Z1798,(R u120 Z2685 120),Z3934⟩,⟨Z992,(R u37 Z1970 37),(R u121 Z3027 121),(R Z4131 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 (R Z1059 u5 5) 21),Z2048,(R u128 Z3188 128)⟩,⟨Z186,(R (R Z1312 u28 28) u58 58),Z2272,Z3512⟩,⟨Z505,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u121 Z2516 121),Z3762⟩,⟨Z820,(R Z1842 u44 44),(R u120 Z2790 120),Z4016⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1108 85),(R u121 Z2106 121),(R u128 (R u120 Z3295 120) 128)⟩,⟨Z401,(R u91 Z1393 91),Z2340,Z3598⟩,⟨(R u91 Z554 91),Z1729,(R Z2618 u59 59),Z3817⟩,⟨Z901,(R u37 Z1875 37),(R u120 Z2842 120),Z4070⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1166 85),(R (R Z2193 u44 44) u59 59),Z3322⟩,⟨Z460,Z1532,Z2379,Z3653⟩,⟨(R Z612 u92 92),Z1765,Z2663,Z3883⟩,⟨Z955,(R u101 Z1932 101),(R u121 Z2935 121),Z4103⟩⟩,⟨⟨Z159,(R u120 Z1221 120),Z2255,Z3433⟩,⟨Z481,(R u15 Z1563 15),Z2414,Z3715⟩,⟨Z681,Z1808,Z2689,Z3942⟩,⟨(R Z1011 u28 28),(R u101 Z1985 101),(R u121 Z3037 121),(R Z4139 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1065 85),(R u120 Z2054 120),Z3211⟩,⟨Z284,(R (R Z1336 u92 92) u122 122),Z2299,Z3519⟩,⟨(R u15 Z513 15),(R u37 (R u1 Z1672 1) 37),(R Z2563 u58 58),Z3776⟩,⟨(R u21 (R u1 Z836 1) 21),Z1846,(R u120 Z2794 120),Z4035⟩⟩,⟨⟨(R u65 Z71 65),Z1129,Z2135,(R u128 (R u120 Z3301 120) 128)⟩,⟨Z405,(R u85 Z1482 85),(R Z2353 u62 62),Z3615⟩,⟨(R (R Z587 u16 16) u44 44),Z1749,Z2632,Z3824⟩,⟨Z922,(R u101 Z1890 101),(R u128 (R u120 Z2896 120) 128),(R Z4077 u62 62)⟩⟩,⟨⟨(R u65 Z129 65),Z1182,Z2205,Z3328⟩,⟨Z466,Z1538,(R u15 Z2386 15),Z3660⟩,⟨(R Z616 u92 92),Z1774,Z2675,(R Z3915 u60 60)⟩,⟨Z968,(R u101 Z1937 101),(R u121 Z2939 121),Z4108⟩⟩,⟨⟨Z164,Z1235,Z2259,Z3439⟩,⟨Z491,(R u91 Z1584 91),(R Z2433 u79 79),Z3721⟩,⟨Z719,Z1814,Z2693,(R Z3959 u62 62)⟩,⟨Z1018,(R u101 Z2000 101),(R u121 (R u91 Z3041 91) 121),Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1076,(R u57 Z2070 57),(R Z3235 u64 64)⟩,⟨(R Z298 u69 69),(R (R Z1340 u92 92) u122 122),(R u101 Z2316 101),Z3525⟩,⟨Z521,(R u101 (R u65 Z1703 65) 101),Z2586,Z3784⟩,⟨(R u85 (R u65 Z873 65) 85),Z1860,Z2806,Z4043⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1133 21),(R (R Z2143 u44 44) u58 58),(R u128 (R u120 Z3305 120) 128)⟩,⟨(R u65 Z434 65),Z1500,Z2362,Z3620⟩,⟨Z593,Z1754,Z2642,Z3854⟩,⟨Z927,(R u101 Z1895 101),(R u120 Z2908 120),Z4082⟩⟩,⟨⟨Z146,Z1193,Z2219,Z3339⟩,⟨Z472,Z1545,Z2390,Z3666⟩,⟨(R Z643 u5 5),Z1788,Z2681,Z3928⟩,⟨(R u91 Z980 91),(R u37 Z1959 37),(R u121 Z2943 121),(R Z4121 u60 60)⟩⟩,⟨⟨Z176,(R u121 Z1268 121),Z2264,Z3460⟩,⟨Z497,(R Z1603 u79 79),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3742⟩,⟨Z723,Z1821,(R u37 (R u21 Z2719 21) 37),Z3992⟩,⟨(R Z1037 u92 92),Z2020,(R u57 Z3118 57),(R Z4156 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4166 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1046 21),Z2042,(R u121 Z3150 121)⟩,⟨Z183,Z1296,Z2269,Z3508⟩,⟨Z502,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u128 Z2481 128),Z3758⟩,⟨Z814,Z1831,(R u101 (R u85 Z2746 85) 101),(R Z4012 u60 60)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1103 85),(R u121 Z2096 121),(R u128 Z3291 128)⟩,⟨Z353,(R (R u91 Z1390 91) u92 92),Z2330,Z3568⟩,⟨(R u91 Z546 91),Z1726,Z2594,Z3800⟩,⟨Z897,Z1869,(R u120 Z2837 120),Z4067⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1145 21),(R Z2169 u122 122),Z3318⟩,⟨(R u65 Z450 65),Z1514,Z2373,Z3645⟩,⟨Z604,Z1760,Z2650,Z3880⟩,⟨Z936,(R u37 Z1910 37),(R u57 Z2927 57),(R Z4099 u62 62)⟩⟩,⟨⟨Z155,(R u120 Z1215 120),Z2252,Z3390⟩,⟨Z477,Z1557,(R u15 Z2401 15),Z3708⟩,⟨Z671,Z1799,(R u120 Z2686 120),(R Z3937 u60 60)⟩,⟨Z995,(R u37 Z1971 37),(R u121 Z3028 121),Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1060 85),(R u120 Z2049 120),(R u128 Z3199 128)⟩,⟨Z187,(R (R Z1314 u28 28) u58 58),Z2274,Z3514⟩,⟨Z506,(R u128 Z1636 128),Z2537,Z3763⟩,⟨(R Z826 u79 79),(R Z1843 u44 44),(R u120 Z2791 120),Z4017⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1109 85),(R u121 Z2109 121),(R u128 Z3296 128)⟩,⟨Z402,(R u21 Z1449 21),Z2342,Z3602⟩,⟨(R u91 Z558 91),Z1732,(R Z2619 u59 59),Z3820⟩,⟨Z902,(R u37 Z1879 37),Z2858,Z4071⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1168 85),(R (R Z2194 u44 44) u59 59),Z3323⟩,⟨Z462,Z1533,Z2382,Z3654⟩,⟨Z613,Z1770,(R (R Z2668 u56 56) u60 60),Z3884⟩,⟨(R Z957 u27 27),(R u101 Z1933 101),(R u121 Z2936 121),Z4104⟩⟩,⟨⟨Z160,(R u120 Z1224 120),Z2256,Z3434⟩,⟨Z486,(R u15 Z1569 15),Z2420,Z3716⟩,⟨Z690,Z1810,(R u120 Z2690 120),Z3946⟩,⟨(R Z1013 u28 28),(R u101 Z1995 101),(R u121 (R u91 Z3038 91) 121),Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1066 85),(R u120 Z2056 120),(R (R Z3232 u59 59) u64 64)⟩,⟨Z287,(R (R Z1337 u92 92) u122 122),(R u101 Z2304 101),Z3521⟩,⟨Z516,(R u37 (R u1 Z1677 1) 37),(R Z2565 u58 58),Z3780⟩,⟨(R u21 (R u1 Z842 1) 21),Z1853,Z2796,Z4038⟩⟩,⟨⟨Z88,(R u21 Z1130 21),(R (R Z2138 u44 44) u58 58),(R u128 Z3302 128)⟩,⟨(R u1 Z408 1),(R u85 Z1487 85),(R Z2354 u62 62),Z3616⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1750,Z2636,Z3825⟩,⟨Z923,(R u101 Z1891 101),(R u128 (R u120 Z2899 120) 128),Z4078⟩⟩,⟨⟨(R u65 Z130 65),Z1187,Z2213,Z3331⟩,⟨Z469,Z1539,Z2387,Z3661⟩,⟨(R Z617 u92 92),Z1775,(R u120 Z2678 120),(R Z3916 u62 62)⟩,⟨Z969,(R u101 Z1938 101),(R u121 Z2940 121),(R Z4111 u60 60)⟩⟩,⟨⟨Z172,(R u57 Z1242 57),Z2260,Z3445⟩,⟨Z492,(R u91 Z1586 91),Z2435,Z3722⟩,⟨Z720,Z1817,Z2697,Z3960⟩,⟨Z1019,Z2009,(R (R Z3102 u92 92) u122 122),(R Z4151 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1077 21),(R u57 Z2074 57),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u15 Z308 15),(R u91 Z1378 91),(R u101 Z2317 101),Z3545⟩,⟨(R u15 Z525 15),(R u101 (R u65 Z1704 65) 101),(R Z2588 u122 122),Z3787⟩,⟨(R u85 (R u65 Z875 65) 85),Z1865,Z2823,(R Z4047 u60 60)⟩⟩,⟨⟨(R u1 Z99 1),(R u21 Z1140 21),(R Z2164 u122 122),(R u128 (R u120 Z3307 120) 128)⟩,⟨(R u65 Z437 65),Z1501,Z2365,Z3632⟩,⟨Z596,Z1755,Z2644,Z3861⟩,⟨Z929,(R u101 Z1896 101),(R u57 Z2923 57),Z4086⟩⟩,⟨⟨Z149,Z1194,Z2220,Z3341⟩,⟨Z473,Z1546,(R u15 Z2391 15),Z3668⟩,⟨Z650,Z1791,Z2682,Z3929⟩,⟨(R u91 Z982 91),(R u37 Z1961 37),(R u121 Z2944 121),(R Z4122 u62 62)⟩⟩,⟨⟨Z177,(R u121 Z1271 121),Z2265,Z3467⟩,⟨Z498,Z1606,(R (R Z2459 u16 16) u64 64),Z3746⟩,⟨(R (R u15 Z746 15) u16 16),Z1822,(R u37 (R u21 Z2720 21) 37),Z3996⟩,⟨(R Z1039 u92 92),Z2022,(R u121 Z3132 121),(R Z4157 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4167 u62 62),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1050 21),(R u120 Z2043 120),Z3155⟩,⟨Z184,(R (R Z1310 u28 28) u58 58),Z2270,Z3509⟩,⟨Z503,(R (R Z1630 u16 16) u64 64),Z2488,Z3759⟩,⟨Z815,Z1837,Z2753,(R Z4013 u62 62)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1104 85),(R u121 Z2100 121),(R u128 (R u120 Z3292 120) 128)⟩,⟨Z360,(R (R u91 Z1391 91) u92 92),Z2333,Z3569⟩,⟨Z547,Z1727,(R Z2615 u59 59),Z3810⟩,⟨Z898,Z1870,(R u120 Z2838 120),Z4068⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1156 85),Z2170,Z3319⟩,⟨Z455,(R Z1525 u62 62),Z2374,Z3651⟩,⟨Z606,Z1761,Z2651,Z3881⟩,⟨Z943,(R u37 Z1911 37),(R u57 Z2928 57),(R Z4100 u62 62)⟩⟩,⟨⟨Z156,(R u120 Z1218 120),Z2253,Z3412⟩,⟨Z478,(R u15 Z1561 15),Z2409,Z3712⟩,⟨Z677,Z1800,Z2687,(R Z3938 u62 62)⟩,⟨Z1008,(R u37 Z1972 37),(R u121 (R u91 Z3029 91) 121),Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1061 85),Z2050,(R u128 Z3200 128)⟩,⟨Z188,Z1319,Z2276,Z3515⟩,⟨Z507,(R u128 Z1648 128),Z2541,Z3764⟩,⟨(R Z827 u79 79),(R Z1844 u44 44),(R u120 Z2792 120),(R Z4031 u60 60)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1111 85),Z2112,(R u128 Z3297 128)⟩,⟨Z403,(R u21 Z1455 21),Z2344,Z3613⟩,⟨(R Z560 u79 79),Z1734,(R Z2620 u59 59),Z3821⟩,⟨Z903,(R u37 (R Z1888 u5 5) 37),(R u128 (R u120 Z2887 120) 128),Z4074⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1169 85),(R (R Z2195 u44 44) u59 59),Z3325⟩,⟨Z463,Z1536,Z2383,Z3656⟩,⟨(R Z614 u92 92),Z1771,(R (R Z2672 u56 56) u60 60),Z3885⟩,⟨(R Z962 u27 27),(R u101 Z1934 101),(R u121 Z2937 121),Z4106⟩⟩,⟨⟨Z161,(R u120 Z1226 120),Z2257,Z3436⟩,⟨Z488,(R u15 Z1573 15),(R Z2431 u79 79),Z3718⟩,⟨Z708,Z1811,(R u120 Z2691 120),Z3948⟩,⟨(R Z1014 u28 28),(R u101 Z1996 101),(R u121 Z3039 121),(R Z4145 u60 60)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1069 85),Z2064,(R (R Z3233 u59 59) u64 64)⟩,⟨Z288,(R (R Z1338 u92 92) u122 122),(R u101 Z2310 101),Z3522⟩,⟨(R u15 Z517 15),(R u101 (R u65 Z1692 65) 101),(R Z2567 u58 58),Z3782⟩,⟨(R u85 (R u65 Z862 65) 85),Z1858,Z2797,Z4040⟩⟩,⟨⟨(R u1 Z89 1),(R u21 Z1131 21),(R (R Z2140 u44 44) u58 58),(R u128 Z3303 128)⟩,⟨(R u1 Z417 1),(R u85 Z1488 85),Z2356,Z3618⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1752,Z2639,Z3830⟩,⟨Z924,(R u101 Z1892 101),(R u128 (R u120 Z2900 120) 128),Z4079⟩⟩,⟨⟨Z139,Z1188,Z2217,Z3335⟩,⟨Z470,Z1543,Z2388,Z3663⟩,⟨Z618,Z1782,(R u120 Z2679 120),Z3923⟩,⟨(R u91 Z970 91),Z1957,(R u121 Z2941 121),(R Z4112 u62 62)⟩⟩,⟨⟨Z173,(R u57 Z1245 57),Z2262,Z3446⟩,⟨Z495,(R u91 Z1592 91),(R (R Z2456 u44 44) u64 64),Z3724⟩,⟨Z721,Z1818,(R u37 (R u21 Z2710 21) 37),Z3984⟩,⟨Z1027,Z2011,Z3105,(R Z4152 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1080 21),(R u57 Z2076 57),(R Z3237 u59 59)⟩,⟨(R Z323 u5 5),(R u91 Z1384 91),(R u101 Z2320 101),Z3546⟩,⟨(R u15 Z530 15),Z1712,(R Z2589 u122 122),Z3789⟩,⟨Z883,Z1866,Z2824,(R Z4048 u62 62)⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1142 21),(R Z2166 u122 122),(R u128 (R u120 Z3308 120) 128)⟩,⟨(R u65 Z440 65),Z1503,Z2366,Z3635⟩,⟨Z598,Z1756,Z2645,Z3866⟩,⟨Z930,(R u101 Z1898 101),(R u57 Z2924 57),Z4087⟩⟩,⟨⟨Z150,Z1196,Z2221,Z3351⟩,⟨Z474,Z1550,(R u15 Z2392 15),Z3670⟩,⟨Z651,Z1796,Z2683,Z3931⟩,⟨Z985,(R u37 Z1962 37),(R (R u121 Z2945 121) u122 122),Z4123⟩⟩,⟨⟨Z178,(R u121 (R u91 Z1274 91) 121),Z2266,Z3500⟩,⟨Z499,Z1608,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3747⟩,⟨(R (R u15 Z747 15) u16 16),Z1824,(R u101 (R u85 Z2736 85) 101),Z4000⟩,⟨(R Z1040 u92 92),Z2026,(R u121 Z3137 121),(R Z4158 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u21 Z1052 21),(R u120 Z2047 120),(R u128 Z3186 128)⟩,⟨Z185,(R (R Z1311 u28 28) u58 58),Z2271,Z3510⟩,⟨Z504,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u57 Z2490 57),Z3760⟩,⟨Z816,(R Z1839 u44 44),(R (R Z2777 u56 56) u62 62),(R Z4014 u62 62)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1107 85),(R u121 Z2102 121),(R u128 Z3293 128)⟩,⟨Z400,(R (R u91 Z1392 91) u92 92),Z2336,Z3570⟩,⟨(R u91 Z548 91),Z1728,(R Z2616 u59 59),Z3813⟩,⟨Z899,(R u37 Z1873 37),(R u120 Z2839 120),Z4069⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1157 85),(R (R Z2191 u44 44) u59 59),Z3321⟩,⟨Z459,Z1527,Z2375,Z3652⟩,⟨Z609,Z1763,Z2657,Z3882⟩,⟨Z946,(R u37 Z1913 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4102⟩⟩,⟨⟨Z158,Z1220,Z2254,Z3432⟩,⟨Z479,Z1562,Z2413,Z3713⟩,⟨Z678,Z1801,Z2688,Z3939⟩,⟨(R Z1010 u28 28),(R u37 Z1974 37),(R u121 Z3036 121),(R Z4138 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1062 85),(R u120 Z2053 120),(R Z3209 u122 122)⟩,⟨Z190,Z1331,(R u37 Z2285 37),Z3517⟩,⟨Z512,(R u37 (R u1 Z1666 1) 37),(R Z2562 u58 58),Z3775⟩,⟨(R Z828 u79 79),Z1845,(R u120 Z2793 120),(R Z4032 u62 62)⟩⟩,⟨⟨(R u65 Z70 65),Z1128,Z2117,(R u128 (R u120 Z3298 120) 128)⟩,⟨Z404,(R u85 Z1475 85),Z2347,Z3614⟩,⟨Z565,Z1735,Z2630,Z3823⟩,⟨Z920,(R u101 Z1889 101),(R u128 (R u120 Z2894 120) 128),(R Z4076 u60 60)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1170 85),Z2198,Z3327⟩,⟨Z465,Z1537,Z2385,Z3658⟩,⟨(R Z615 u92 92),Z1773,(R u120 Z2674 120),Z3886⟩,⟨(R u91 Z967 91),(R u101 Z1936 101),(R u121 Z2938 121),Z4107⟩⟩,⟨⟨Z163,(R u120 Z1227 120),Z2258,Z3437⟩,⟨Z489,(R u91 Z1580 91),(R Z2432 u79 79),Z3719⟩,⟨Z713,Z1813,(R u120 Z2692 120),(R Z3958 u60 60)⟩,⟨(R Z1015 u28 28),(R u101 Z1997 101),(R u121 (R u91 Z3040 91) 121),(R Z4146 u62 62)⟩⟩⟩,⟨⟨⟨Z35,(R u85 (R Z1075 u69 69) 85),(R u57 Z2067 57),(R (R Z3234 u59 59) u64 64)⟩,⟨(R Z296 u69 69),(R Z1339 u122 122),(R u101 Z2313 101),Z3524⟩,⟨(R u15 Z519 15),(R u101 (R u65 Z1698 65) 101),Z2583,Z3783⟩,⟨(R u85 (R u65 Z868 65) 85),Z1859,Z2804,Z4041⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1132 21),(R (R Z2141 u44 44) u58 58),(R u128 (R u120 Z3304 120) 128)⟩,⟨(R u1 Z421 1),Z1496,Z2361,Z3619⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1753,Z2641,Z3835⟩,⟨Z925,(R u101 Z1894 101),(R u128 (R u120 Z2905 120) 128),Z4081⟩⟩,⟨⟨Z141,Z1190,Z2218,Z3337⟩,⟨Z471,Z1544,(R u15 Z2389 15),Z3665⟩,⟨(R u15 Z619 15),Z1785,(R u120 Z2680 120),Z3925⟩,⟨(R u91 Z971 91),Z1958,(R u121 Z2942 121),Z4113⟩⟩,⟨⟨Z175,(R u121 (R u91 Z1265 91) 121),Z2263,Z3449⟩,⟨Z496,(R u91 Z1597 91),(R (R Z2457 u16 16) u44 44),Z3733⟩,⟨Z722,Z1819,(R u37 (R u21 Z2716 21) 37),Z3988⟩,⟨(R Z1036 u92 92),Z2016,(R u57 Z3117 57),Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1083 21),(R u57 Z2080 57),(R u128 Z3241 128)⟩,⟨Z336,(R (R u91 Z1388 91) u92 92),Z2325,Z3563⟩,⟨(R u91 Z541 91),Z1723,(R Z2591 u122 122),Z3792⟩,⟨Z894,Z1867,Z2826,Z4049⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1143 21),(R Z2167 u122 122),(R u128 Z3309 128)⟩,⟨(R u65 Z441 65),Z1511,Z2367,Z3639⟩,⟨Z600,Z1757,Z2646,Z3868⟩,⟨Z932,(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57),(R Z4097 u60 60)⟩⟩,⟨⟨Z151,Z1199,Z2222,Z3384⟩,⟨Z475,Z1553,Z2394,Z3689⟩,⟨Z654,Z1797,(R u120 Z2684 120),Z3933⟩,⟨Z989,(R u37 Z1969 37),(R u121 Z3026 121),(R Z4130 u60 60)⟩⟩,⟨⟨Z181,(R u121 (R u91 Z1277 91) 121),Z2267,Z3505⟩,⟨Z500,(R (R Z1627 u16 16) u28 28),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3749⟩,⟨(R (R u15 Z748 15) u16 16),Z1825,(R u101 (R u85 Z2742 85) 101),Z4008⟩,⟨(R Z1041 u92 92),Z2029,(R u121 Z3138 121),(R Z4159 u62 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
