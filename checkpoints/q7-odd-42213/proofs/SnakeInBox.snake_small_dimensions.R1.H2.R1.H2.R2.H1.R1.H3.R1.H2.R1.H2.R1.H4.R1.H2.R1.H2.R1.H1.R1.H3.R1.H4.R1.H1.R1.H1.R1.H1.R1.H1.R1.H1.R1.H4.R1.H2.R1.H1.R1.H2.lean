import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2749861 : Store4 := (node (node (node (node (node (lf 57349) (lf 11745435815) (lf 5839167571) (lf 2089213)) (node (lf 3154255887) (lf 35737416605737) (lf 53332555767885) (lf 3260715)) (node (lf 1237015) (lf 12819325083) (lf 486445941139456036) (lf 3219847)) (node (lf 6375612439) (lf 12953575613) (lf 2056437) (lf 2031736))) (node (node (lf 4630814725) (lf 97318121808009) (lf 46734747664404) (lf 1843393)) (node (lf 7674638256168252850316) (lf 12953460881) (lf 139103322218653) (lf 3244351)) (node (lf 1253401) (lf 68723570810909) (lf 495453140528185382) (lf 116558433779736)) (node (lf 2214797329) (lf 56630687948871) (lf 16712114357) (lf 126458870415456))) (node (node (lf 4764852231) (lf 3288703013) (lf 9076770979996205891734) (lf 3326217)) (node (lf 1220629) (lf 33538661720085) (lf 69825364418639) (lf 3260747)) (node (lf 972861642219094152) (lf 139100905971885) (lf 15638241449) (lf 126454307012636)) (node (lf 106113677893785) (lf 5436448837) (lf 1121531563521933528) (lf 106113677893785))) (node (node (lf 22541666164741) (lf 3288719375) (lf 8255152219) (lf 3244321)) (node (lf 86321931657363) (lf 135251876954262) (lf 53332622835744) (lf 3318163)) (node (lf 51131384602653) (lf 12953575599) (lf 69826438094895) (lf 138550545711156)) (node (lf 10773348927599370608644) (lf 7449747535) (lf 68727732019261) (lf 10773348927599370608644)))) (node (node (node (lf 1106053) (lf 15503515783) (lf 5839151123) (lf 17114800353)) (node (lf 113261375774854) (lf 11215841098488869093392) (lf 53332555702301) (lf 3211569)) (node (lf 5838675991) (lf 35738222026805) (lf 9003074085041039229092) (lf 85771570872336)) (node (lf 4228046863) (lf 869299194305052832) (lf 2056439) (lf 123159530176596))) (node (node (lf 11074084997) (lf 1044928033423917192) (lf 9003002018649834406036) (lf 3195139)) (node (lf 1812111379) (lf 3959840787) (lf 53332690034775) (lf 3195205)) (node (lf 17593863946260) (lf 95509714816837451367415836) (lf 9076843046387410583718) (lf 126454038577176)) (node (lf 6509830161) (lf 118211393151111) (lf 16443547861) (lf 138553766936676))) (node (node (lf 9597689991) (lf 4094009381) (lf 119311441764505) (lf 3244303)) (node (lf 46731190509587) (lf 32988905898004) (lf 123710025195735) (lf 3211601)) (node (lf 3959660571) (lf 9298023808194401632412) (lf 68726792429645) (lf 105564391079976)) (node (lf 106113677861009) (lf 7315497029) (lf 8389615675) (lf 106113677861009))) (node (node (lf 84122371432583) (lf 7449468967) (lf 4501428942933745877018) (lf 3227941)) (node (lf 117108525670547) (lf 4094124083) (lf 8302034753247350751392) (lf 3342691)) (node (lf 3394471143134332141588) (lf 1144019871287689390) (lf 16040911055) (lf 117660629778496)) (node (lf 125905424130181) (lf 5302181903) (lf 68727664902204) (lf 125905424130181)))) (node (node (node (lf 1089541) (lf 22542605918217) (lf 14295916691) (lf 17114603713)) (node (lf 44533509398541) (lf 11879702697) (lf 68725718556701) (lf 3227955)) (node (lf 10268893331) (lf 68723570860061) (lf 1892455) (lf 123154966773776)) (node (lf 423372451980984342) (lf 1459212463857246212) (lf 2056419) (lf 139652204838996))) (node (node (lf 11074183301) (lf 483373) (lf 1761367) (lf 3285391)) (node (lf 5570224147) (lf 12148170899) (lf 69825498701911) (lf 3342661)) (node (lf 88520954929301) (lf 139100906021045) (lf 66527500755045) (lf 92369446043676)) (node (lf 35736342732817) (lf 647245) (lf 16712130775) (lf 139653412798566))) (node (node (lf 11208351879) (lf 11879686309) (lf 123709622493337) (lf 3178773)) (node (lf 29138736029701) (lf 1098981675319574676) (lf 140202699579599) (lf 3162451)) (node (lf 102814874558611) (lf 69823350956091) (lf 1639378441399271468) (lf 138549740404776)) (node (lf 1351717) (lf 7315496973) (lf 13946306041455445753914) (lf 1351717))) (node (node (lf 92919001391241) (lf 11879702695) (lf 16846151899) (lf 3162407)) (node (lf 117108525703317) (lf 4228341787) (lf 15436906723) (lf 3342701)) (node (lf 8117288054694580748428) (lf 35738356162593) (lf 1007715) (lf 136352327729216)) (node (lf 1026915284316102788) (lf 14966972559) (lf 9335178535360133824700) (lf 1026915284316102788)))) (node (node (node (lf 1409392645) (lf 468396903785332744) (lf 51132995624981) (lf 2072769)) (node (lf 2951695242168969052172) (lf 11879686313) (lf 123709890977949) (lf 3195197)) (node (lf 14429659287) (lf 35738221912093) (lf 61029808136231) (lf 85772107743256)) (node (lf 2214830105) (lf 125908377182341) (lf 1728691) (lf 136353804124246))) (node (node (lf 1543577607) (lf 1532077) (lf 51682885550102) (lf 3178761)) (node (lf 14161191059) (lf 1482805) (lf 8523620447) (lf 3342663)) (node (lf 119307817394313) (lf 139101174472885) (lf 15638257893) (lf 116558702215196)) (node (lf 53330676293657) (lf 1695949) (lf 2089207) (lf 53330676293657))) (node (node (lf 1122313) (lf 11611185293) (lf 1008925627905638552) (lf 3293461)) (node (lf 46732801187861) (lf 12819161239) (lf 53332690051105) (lf 3244381)) (node (lf 51129237069845) (lf 8523341883) (lf 139104127590573) (lf 116560312827956)) (node (lf 55528894308389) (lf 15906480269) (lf 16846119099) (lf 55528894308389))) (node (node (lf 86321394720901) (lf 1450033) (lf 68725987057755) (lf 3326247)) (node (lf 99516339626117) (lf 4501284810151336230938) (lf 55531981545509) (lf 3309935)) (node (lf 4228128795) (lf 35738289143840) (lf 811059) (lf 1753174)) (node (lf 56628003282983) (lf 1513254010252525584) (lf 69827176415294) (lf 56628003282983))))) (node (node (node (node (lf 155653) (lf 11342766215) (lf 6107603027) (lf 17114833121)) (node (lf 5301739535) (lf 26941055115281) (lf 68725987057749) (lf 3309867)) (node (lf 1677910035) (lf 16845889723) (lf 468429893160960036) (lf 3277179)) (node (lf 6375858209) (lf 12953575601) (lf 2007267) (lf 2064508))) (node (node (lf 2508919334607006007301) (lf 792726454291169416) (lf 50583239688212) (lf 1144052860462039232)) (node (lf 7674638256168252833928) (lf 1466419) (lf 121510330736797) (lf 3277119)) (node (lf 18143619768341) (lf 68723570745373) (lf 131407143297191) (lf 117657945423896)) (node (lf 4362346521) (lf 56630687883271) (lf 16980549861) (lf 136354475212896))) (node (node (lf 2617434119) (lf 4094042157) (lf 9076798002144061472918) (lf 3244301)) (node (lf 15944596496403) (lf 32988906012708) (lf 6376054863) (lf 3293515)) (node (lf 972865490711134344) (lf 139100905971869) (lf 136904835899561) (lf 136349911810076)) (node (lf 123705863938201) (lf 6241787981) (lf 2056315) (lf 123705863938201))) (node (node (lf 22541666230281) (lf 7449485359) (lf 6241869851) (lf 3326241)) (node (lf 99516071190675) (lf 135252682260630) (lf 53332488618016) (lf 3162467)) (node (lf 51129237020685) (lf 17114341567) (lf 1648378493358686254) (lf 139650057355316)) (node (lf 99517413531813) (lf 5436465167) (lf 68727731888189) (lf 99517413531813)))) (node (node (node (lf 1204357) (lf 1035923583082487942) (lf 12470404365078758055954) (lf 17114800321)) (node (lf 9346855575561) (lf 11215908654132681342992) (lf 68725987057693) (lf 3244337)) (node (lf 47830433718279) (lf 35738222026781) (lf 8707908163813707907236) (lf 1179664)) (node (lf 6375858199) (lf 1613893) (lf 2023651) (lf 126458065109076))) (node (node (lf 13221568645) (lf 1044931881915957384) (lf 9002984002601856041108) (lf 3227907)) (node (lf 3422724115) (lf 1378133375302656018) (lf 69825498701915) (lf 3227973)) (node (lf 13745371906056) (lf 106115557187765) (lf 9076870068535266164902) (lf 136349643374616)) (node (lf 6510092321) (lf 127008023044231) (lf 16443547829) (lf 139653278580836))) (node (node (lf 10134560903) (lf 7315234853) (lf 136904298930391) (lf 3260687)) (node (lf 46732801122323) (lf 103915996881045) (lf 123710025162959) (lf 3244369)) (node (lf 6107144219) (lf 9298010295745849426076) (lf 68726792429613) (lf 1376296)) (node (lf 123705863905425) (lf 5167947789) (lf 8523833435) (lf 123705863905425))) (node (node (lf 92919001325703) (lf 7449600047) (lf 14967087323) (lf 3260709)) (node (lf 117110136283283) (lf 4094124059) (lf 6913040483) (lf 3178861)) (node (lf 3394471143134332141580) (lf 1581121) (lf 16040911023) (lf 123158187999296)) (node (lf 125906229502117) (lf 7449862223) (lf 68727664771132) (lf 125906229502117)))) (node (node (node (lf 1409359877) (lf 26940786663433) (lf 14698602707) (lf 2072825)) (node (lf 26940249612297) (lf 12953460911) (lf 68725718491165) (lf 3309875)) (node (lf 118207768879251) (lf 35738221977645) (lf 61029942616135) (lf 136349106503696)) (node (lf 423372451980984334) (lf 1459221259950268420) (lf 2056371) (lf 123159664394326))) (node (node (lf 13221666949) (lf 483375) (lf 51682885648454) (lf 3293443)) (node (lf 3025491222364862709779) (lf 1532083) (lf 6510338135) (lf 3211591)) (node (lf 119307280507029) (lf 139100906021021) (lf 57731273498665) (lf 98966515908636)) (node (lf 53330676293661) (lf 745549) (lf 2040055) (lf 138555109113976))) (node (node (lf 11208417415) (lf 12685025453) (lf 136903762026649) (lf 3195157)) (node (lf 46730922074117) (lf 1098977826827436180) (lf 1008928926708973774) (lf 3227987)) (node (lf 119859250946194) (lf 4362592303) (lf 16980484325) (lf 139649252048936)) (node (lf 29140078370853) (lf 14832771277) (lf 17114833147) (lf 29140078370853))) (node (node (lf 756683911430455428) (lf 12819243183) (lf 14967070875) (lf 3211559)) (node (lf 99516071190661) (lf 8254906427) (lf 1876069) (lf 3162479)) (node (lf 8117414157133615939732) (lf 35738221944865) (lf 1007699) (lf 138551351017536)) (node (lf 1026919682631049348) (lf 53331750412305) (lf 2089087) (lf 1026919682631049348)))) (node (node (node (lf 4630618117) (lf 468400752277372936) (lf 51132995510293) (lf 16980385985)) (node (lf 2951695242168969035784) (lf 12953460909) (lf 121510733455517) (lf 3244349)) (node (lf 14429642899) (lf 68723839311917) (lf 495453140528414790) (lf 98966247473176)) (node (lf 2214830097) (lf 116561924366468) (lf 9224480056518695862450) (lf 138552827412566))) (node (node (lf 2617319431) (lf 1532079) (lf 9076798002144061571270) (lf 3211529)) (node (lf 10403111059) (lf 33538661834789) (lf 69825364451415) (lf 3162443)) (node (lf 720660063086346376) (lf 106115557073053) (lf 16712016103) (lf 117658213859356)) (node (lf 53330676293649) (lf 1794255) (lf 2023655) (lf 53330676293649))) (node (node (lf 13745036271623) (lf 15906349229) (lf 1117015867454570648) (lf 3244315)) (node (lf 46732801122309) (lf 104465551376534) (lf 53332622934096) (lf 3277149)) (node (lf 51131384569883) (lf 8523341871) (lf 1957999) (lf 123157382692916)) (node (lf 55528088969221) (lf 1695823) (lf 1144052860663316666) (lf 55528088969221))) (node (node (lf 95118293082253) (lf 35737416622121) (lf 53332555816989) (lf 3162411)) (node (lf 117110136348821) (lf 12819341499) (lf 59930430971973) (lf 3342703)) (node (lf 6375612443) (lf 292768064666468384) (lf 679987) (lf 1835104)) (node (lf 56627600613383) (lf 123709085573265) (lf 69826371108926) (lf 56627600613383))))) (node (node (node (node (lf 155655) (lf 15503532199) (lf 5704933395) (lf 17114833089)) (node (lf 3154239495) (lf 35737416605713) (lf 53332555767837) (lf 3326251)) (node (lf 47830433718291) (lf 9224227824150620029082) (lf 486445941139210276) (lf 3309947)) (node (lf 1812127759) (lf 12953575585) (lf 2007251) (lf 2080894))) (node (node (lf 9463472261) (lf 1044931881915957412) (lf 9003002018649834406084) (lf 3162371)) (node (lf 1204243) (lf 3959857203) (lf 9298167940976811344076) (lf 3350935)) (node (lf 13745439023113) (lf 95507501207548606221221916) (lf 9076870068535266394310) (lf 123155503644696)) (node (lf 6509830169) (lf 1468229558850871302) (lf 16980549845) (lf 138553498501216))) (node (node (lf 4764917767) (lf 3288702989) (lf 123709622509781) (lf 3260685)) (node (lf 29138736029715) (lf 32988906012692) (lf 8523604055) (lf 3342667)) (node (lf 972865490711117960) (lf 139100905906333) (lf 16712016041) (lf 138548935098396)) (node (lf 106113677893777) (lf 7315529805) (lf 8523849851) (lf 106113677893777))) (node (node (lf 9739988966106397196292) (lf 4228243495) (lf 6376087635) (lf 3178789)) (node (lf 117108257235091) (lf 1107989973884518550) (lf 15101305049) (lf 3228003)) (node (lf 51131384569877) (lf 17114325179) (lf 1648386740299874350) (lf 1572928)) (node (lf 99517145063557) (lf 6375989319) (lf 68726792364093) (lf 99517145063557)))) (node (node (node (lf 1204359) (lf 1384489) (lf 14430150867) (lf 2089185)) (node (lf 26939175854089) (lf 106114751783081) (lf 68725718556749) (lf 3260721)) (node (lf 5838659603) (lf 68723839311931) (lf 9003056068993060733092) (lf 116557896908816)) (node (lf 279240770828025870) (lf 55531042086981) (lf 2023635) (lf 136353669906516))) (node (node (lf 11074117765) (lf 1044931881915941000) (lf 9003002017000365523092) (lf 3252619)) (node (lf 5570207763) (lf 1482931) (lf 6510338139) (lf 3260741)) (node (lf 17593863946248) (lf 106115557187741) (lf 9076870067985174806694) (lf 138548666662936)) (node (lf 35736342732825) (lf 117661570228358) (lf 16443416757) (lf 136354877866086))) (node (node (lf 11208302727) (lf 7315365933) (lf 123709622509721) (lf 3293455)) (node (lf 15944596496389) (lf 846776247694688404) (lf 140202833862871) (lf 3293521)) (node (lf 6107389979) (lf 1564735) (lf 1639378441399468108) (lf 117659019165736)) (node (lf 123708011454617) (lf 7315628109) (lf 8523833403) (lf 123708011454617))) (node (node (lf 84122371432581) (lf 7449468943) (lf 16846135515) (lf 3309861)) (node (lf 86321931657349) (lf 8254890043) (lf 194620404039779) (lf 3195245)) (node (lf 3394471143134332092428) (lf 35738356260913) (lf 1941681) (lf 125357211287616)) (node (lf 125906229436549) (lf 14966972615) (lf 563017030879117372) (lf 125906229436549)))) (node (node (node (lf 2483101701) (lf 26940786647049) (lf 14430134419) (lf 16980582625)) (node (lf 2951623176328392572936) (lf 106114751766697) (lf 105181121531399715726917660) (lf 3326259)) (node (lf 10268893319) (lf 35738221977629) (lf 61029808365639) (lf 138548129792016)) (node (lf 423372451980951566) (lf 125908377247941) (lf 1859795) (lf 125358687682646))) (node (node (lf 13221798021) (lf 163831125229612) (lf 51682885648406) (lf 3326211)) (node (lf 10134659219) (lf 1466515) (lf 69825498701903) (lf 3227975)) (node (lf 88520954929289) (lf 106115557138605) (lf 66527500754985) (lf 105563585773596)) (node (lf 35736342700049) (lf 745551) (lf 17114783975) (lf 139654620758136))) (node (node (lf 13355901063) (lf 15906250925) (lf 136904298930329) (lf 3227925)) (node (lf 46732801155093) (lf 9002857884217955877012) (lf 1843297) (lf 3178845)) (node (lf 1286173) (lf 69823350956079) (lf 15906676941) (lf 105565196386356)) (node (lf 55528357437477) (lf 14832738501) (lf 16980598971) (lf 55528357437477))) (node (node (lf 24740957921293) (lf 12819226791) (lf 1810525) (lf 3227943)) (node (lf 117108257235077) (lf 3959840795) (lf 59930162520133) (lf 3211631)) (node (lf 8117414157133615890572) (lf 292768064666468384) (lf 1007667) (lf 139650862661696)) (node (lf 1368103) (lf 53331750395921) (lf 69827176546398) (lf 1368103)))) (node (node (node (lf 2483200005) (lf 468400752277356552) (lf 50583239802948) (lf 2040033)) (node (lf 6493974569610265067656) (lf 11879686289) (lf 123709890928797) (lf 3277117)) (node (lf 14429642887) (lf 68723839311901) (lf 495453140528414758) (lf 105563317338136)) (node (lf 4362346525) (lf 125358017388676) (lf 16712114405) (lf 139652339056726))) (node (node (lf 4764803079) (lf 12483674284) (lf 8191327264458147414166) (lf 3227913)) (node (lf 14161207443) (lf 33538661834773) (lf 6376087639) (lf 3195211)) (node (lf 7969714099905612644488) (lf 139101174472861) (lf 15638257833) (lf 123155772080156)) (node (lf 87046201075363972785569808) (lf 14631420108) (lf 2023639) (lf 87046201075363972785569808))) (node (node (lf 22541666164743) (lf 3288719399) (lf 6376104027) (lf 3277083)) (node (lf 83417800140907063963435012) (lf 135252682358950) (lf 436900847076114464) (lf 3293533)) (node (lf 33537319477269) (lf 11732696719620923932718) (lf 69826438291535) (lf 126455917625396)) (node (lf 55528894275589) (lf 5436465223) (lf 2072701) (lf 55528894275589))) (node (node (lf 112710479126669) (lf 26941189333009) (lf 68725718605909) (lf 3195179)) (node (lf 117110136283269) (lf 12685107355) (lf 59930162274341) (lf 3252619)) (node (lf 2214780943) (lf 35738289045536) (lf 67076786634802) (lf 1867876)) (node (lf 1324083581899038726) (lf 14027448465) (lf 9408965512754617893054) (lf 1324083581899038726))))) (node (node (node (node (lf 141838207991812) (lf 15503581351) (lf 6107619411) (lf 2089209)) (node (lf 9961593105863934074886) (lf 35737416572945) (lf 68725987057741) (lf 3178801)) (node (lf 1677910023) (lf 1548349) (lf 9003074085041039229124) (lf 3342715)) (node (lf 4228079639) (lf 12953559201) (lf 2007219) (lf 117661971955796))) (node (node (lf 10000343173) (lf 8560081976655523119240) (lf 8117540287063797563540) (lf 3187075)) (node (lf 1543675923) (lf 3557187603) (lf 1826911) (lf 3178821)) (node (lf 18143619751945) (lf 95509714830349899919622172) (lf 9076870068535266394278) (lf 125354526933016)) (node (lf 4362346513) (lf 127008023109831) (lf 16980549813) (lf 139653010145376))) (node (node (lf 4765048839) (lf 7315267629) (lf 136903762043093) (lf 3162383)) (node (lf 46730922074131) (lf 29140413874196) (lf 8523604047) (lf 3178833)) (node (lf 1946378259) (lf 9298023808194401697964) (lf 1941613) (lf 139648446742556)) (node (lf 123705863938193) (lf 6241755205) (lf 8389615707) (lf 123705863938193))) (node (node (lf 9740061023700435124228) (lf 3154436111) (lf 8255168603) (lf 3195173)) (node (lf 99516339626131) (lf 4228358203) (lf 15101304993) (lf 3309923)) (node (lf 2213753419977885646860) (lf 17114325167) (lf 17114718439) (lf 116561118134336)) (node (lf 125906229469349) (lf 7449731143) (lf 68727664902236) (lf 125906229469349)))) (node (node (node (lf 9798992004) (lf 26940786663461) (lf 14698586323) (lf 2089153)) (node (lf 18143082815497) (lf 97318524493969) (lf 51132995575837) (lf 3162419)) (node (lf 5838659591) (lf 68723570860085) (lf 9003074085041038983332) (lf 117657408552976)) (node (lf 423355958903881742) (lf 55531042021381) (lf 2023603) (lf 138552693194836))) (node (node (lf 13221601413) (lf 385069) (lf 9003002018649834291348) (lf 3260675)) (node (lf 3422740499) (lf 12550840499) (lf 53332690001999) (lf 3293509)) (node (lf 17593863929864) (lf 103916399665309) (lf 1908841) (lf 139648178307096)) (node (lf 53328528777241) (lf 126457663250566) (lf 17114800375) (lf 138553901154406))) (node (node (lf 13355786375) (lf 3984766962290204639244) (lf 136903762043033) (lf 3326223)) (node (lf 46731190542357) (lf 1098981675319574692) (lf 140202699612375) (lf 3342673)) (node (lf 10404369013426366930962) (lf 4362592315) (lf 1639370194458083372) (lf 123156577386536)) (node (lf 1008911880453062800) (lf 6241755149) (lf 8255135803) (lf 1008911880453062800))) (node (node (lf 92919001325701) (lf 4058562945784431820814) (lf 14832853147) (lf 3326245)) (node (lf 99516339658901) (lf 4228341811) (lf 15504023779) (lf 3309933)) (node (lf 6936696433977169445004) (lf 35738356260897) (lf 1908913) (lf 126456722931776)) (node (lf 810742502202318980) (lf 13893165199) (lf 68726725247036) (lf 810742502202318980)))) (node (node (node (lf 4630585349) (lf 468400752277372964) (lf 1744981) (lf 2072801)) (node (lf 2951695233922430500872) (lf 97318390276241) (lf 105181121517887267174711324) (lf 3178813)) (node (lf 118207768879239) (lf 68723839311925) (lf 56631493189671) (lf 139647641436176)) (node (lf 1318945) (lf 125907840311429) (lf 1859763) (lf 126458199326806))) (node (node (lf 1105927) (lf 1433773) (lf 47834259308566) (lf 3350935)) (node (lf 10403094675) (lf 12550824083) (lf 6510338127) (lf 3293511)) (node (lf 119307280507017) (lf 106115557138589) (lf 66527500738601) (lf 1277980)) (node (lf 53328528744465) (lf 181425459019852) (lf 17114783959) (lf 139654889193596))) (node (node (lf 13356032135) (lf 12684992677) (lf 1117015867454570708) (lf 3277077)) (node (lf 46731190509573) (lf 1098981675319459988) (lf 53332690051153) (lf 3195229)) (node (lf 33537051025429) (lf 8523358271) (lf 15906676909) (lf 1474612)) (node (lf 29139809902597) (lf 15906480325) (lf 17114816699) (lf 29139809902597))) (node (node (lf 9887797121271134789636) (lf 11745419407) (lf 53332555817045) (lf 3309863)) (node (lf 117110136316053) (lf 8254873627) (lf 59930162520101) (lf 3285391)) (node (lf 2214813719) (lf 35738289143856) (lf 811091) (lf 1736788)) (node (lf 25841275035655) (lf 1513262256791076940) (lf 69827176546366) (lf 25841275035655)))) (node (node (node (lf 4630683653) (lf 92919941079177) (lf 50583239802900) (lf 2040001)) (node (lf 7674566190327676371080) (lf 12953460905) (lf 123709890863261) (lf 3326269)) (node (lf 963853893275631750) (lf 68723570810925) (lf 468430992672604198) (lf 1245208)) (node (lf 6509830173) (lf 1630279) (lf 16712114389) (lf 125359358771296))) (node (node (lf 1543626759) (lf 1417261) (lf 9076798002144061571222) (lf 3293449)) (node (lf 7748434236364146507923) (lf 29140480991253) (lf 8523604059) (lf 3244363)) (node (lf 972865490711134356) (lf 103915996946589) (lf 16712016101) (lf 125354795368476)) (node (lf 88521223381137) (lf 1679437) (lf 2039929) (lf 88521223381137))) (node (node (lf 13745036271621) (lf 4228259887) (lf 6241869907) (lf 3326235)) (node (lf 83418980840616371454885892) (lf 135252682358934) (lf 53332622934048) (lf 3342685)) (node (lf 51129505521685) (lf 12953575611) (lf 69826438291503) (lf 136351522422836)) (node (lf 10773348923201055662084) (lf 6376005711) (lf 68727732019293) (lf 10773348923201055662084))) (node (node (lf 95118293049477) (lf 35737416622097) (lf 51133398294557) (lf 3244331)) (node (lf 7822122132367603810436) (lf 16845873339) (lf 486445941139456068) (lf 3187075)) (node (lf 4228128791) (lf 35738154827808) (lf 2023669) (lf 1884262)) (node (lf 1324114368627269638) (lf 123709085556881) (lf 17114833145) (lf 1324114368627269638))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ee61d084af0865 0xb6e16d858f05c5 0xb36166858705ad 0xb3216bc2ad05bd) (w 0x17e2171c0f903ca 0x100421a47bb8b8a 0x95c12c816e8f7b 0x179c2b9841c8f7f)) (q (w 0x1f0e2b985f88f83 0xb123e2c4b30871 0xcdc16847c781aa 0x142c2c1850e8f93) (w 0x163c2cb85268a17 0x5d417e81528a1f 0x161421347cb82e2 0x100420f4427885e))) (q (q (w 0x1f36079800e885f 0x17142f547cf81c6 0x10f42c684428fa3 0x110e08487c4887b) (w 0x1f162d085a70f65 0x1f4e3c084550ef5 0x1af23eac0f70851 0x11443bb47d78e02)) (q (w 0x11343bc47d98ef6 0x16f416f47db8ef6 0x1f7e2b985f48fbb 0x192a3eac5ad0fa9) (w 0x14c43cf46318c62 0x1f860f1823c8c97 0x1f8e39980f70e71 0x8f23f2c58f05a1)))) (q (q (q (w 0x3dc3ab47e7852a 0x17023f5c7770fd3 0x1b8436147ed8b66 0x1fbe11a83b70d06) (w 0xb423f8c5a10ead 0x1fd607587f38562 0x1a123fbc1e30599 0x10a2342c2350c6e)) (q (w 0x16e416f47f9881a 0xb6a3fec3630ff7 0x15e428147ff8406 0x200e1a6837c9003) (w 0x1f8c07780f10eb1 0x1f8e15682d08eb3 0x14aa128c2510479 0xd0c168452b8b76))) (q (q (w 0x201e10082da900b 0x1daa404c3650479 0x1082405c1c30382 0x70c09e480d8802) (w 0x20462e585f8901f 0x204e2c6859905c1 0x8d240ac5b905c1 0x1f0c21a46838d06)) (q (w 0x5b6245816c902f 0x201240cc5bd05c1 0x3a402c2ad0b4e 0x207608a881b8222) (w 0x207e24583210bd5 0x3b4410c0e1001d 0x209607681449047 0xb0a2ecc5d90b35))))) (q (q (q (q (w 0x2d400748278642 0x10a421f80331053 0x10342368471084a 0x20ae0d584de88db) (w 0x1f5e1db87d70de9 0xd5c1be482d8ac6 0x18aa418c1ab105f 0x1c33f88338dfa)) (q (w 0xcc41a0823c906b 0x1c41986be906f 0x1f841694833876e 0x20e637e86be8fc3) (w 0xb4a41dc5710a01 0x12c4219483d855a 0xccc1a2823c907f 0xd160ec85028667))) (q (q (w 0x18d2420c4b909c1 0xac405f46358c6e 0x10742bb84fe8c6f 0x3e4073800e9087) (w 0x1fce07387f2908b 0x8f2423c1d9042d 0x3e440248498566 0x121406c841e9097)) (q (w 0x213e18b85ea909b 0x6e426f48518b8a 0x15562aa850690a7 0xdfa42ac5d70479) (w 0x4040964857862e 0x18b4315800690b3 0x18b625c84de8c57 0x1bea2ecc4130bb1)))) (q (q (q (w 0xf242f3485b8d0a 0x81c42482de90bb 0x218615682ce90bf 0x1d92431c0d50ead) (w 0x20d411a48658c3e 0x219e0f58860906b 0xc5c06a85750589 0x19fc11a484f909e)) (q (w 0x107c2b985e68cff 0x21ae2b884fe90d3 0x8f235fc6bf076d 0xcbc11e432b8656) (w 0x21b639a832f867e 0x1f862c982ff0fc1 0x1074437c5730bd5 0x21ce2a9850890e3))) (q (q (w 0xb4243ac03105a1 0x354163487784ae 0x15662ac850890f3 0x21ee0dc81af0e69) (w 0x1a43ec5750bf1 0x4a2312c6270c4a 0xc1c1c446278212 0x220624284de90ff)) (q (w 0x4a2441c1af09bd 0xd4442d48858182 0x17d42fc826b0ac6 0x221e1cc850c90b7) (w 0x4ba444c4b109bd 0x15c1d6488b81a2 0x223e03d80a0911b 0xb14448c5750bd5)))))) (q (q (q (q (q (w 0x207e2e2881e9127 0x28244ac2a305bd 0x111c2e0429d853a 0x226625c87ba912f) (w 0x1d363a684b10ea5 0x1d4e20882b50b35 0xb1244dc44f0b81 0x67c26f489d81b2)) (q (w 0x2286206843e913f 0x272451c4b31055 0xbf41a348a584ee 0x22a6143837e914f) (w 0x20aa455c3210e69 0x22be24188ad8972 0xd22195c3350655 0x12cc26f48b184ae))) (q (q (w 0x22d61c584269167 0x6b618e81ad06fd 0x22de26283570bf1 0x140245cc4910bd5) (w 0x10ba45dc2c70af2 0x167c44b48bd8922 0x22fe13b8088912f 0x1fba460c491083d)) (q (w 0xda2461c1490296 0x47a462c2370472 0x2182463c00b0012 0x2326156887590ea) (w 0x16f408d84150881 0x233608d800e9197 0xcb6196833b0479 0x1b24354c7010d51)))) (q (q (q (w 0x23462e288b8919f 0x8e415781f1059d 0x15402b82e091a7 0x2d4018800e91ab) (w 0x235e15682d110c2 0x23662ae855f0fdd 0xb4a46dc04d0285 0x237607981450052)) (q (w 0xb7c13881150415 0xe7c29648df85ba 0xd343dd48e18ab6 0x7d408082e091c7) (w 0x239e2ce85c091cb 0xb4c16882fb1161 0x23a610382dc9163 0x23ae2dc836305b9))) (q (q (w 0x1dfa476c55b0a49 0x11340a148ef8a6a 0x23ce26287ba91e3 0x1ef2128c27304a1) (w 0x165c16748f5898a 0x18d400348f78b06 0x23e610482e08c6b 0x202247dc2fb06d1)) (q (w 0x7b4169480986ce 0x9d417048fd8b56 0x8f413ac2ad05ae 0x147247fc5890baa) (w 0x16ec474490189d6 0x240e2dd82d691d3 0x241616b827511f5 0x234243bc87705a5))))) (q (q (q (q (w 0xd3416e4907863a 0x242e40482d69213 0x22da486c4eb0a3d 0x2414168490f8b8a) (w 0x16e44854905855a 0xd8c2dc82d69217 0x244e05c859a9223 0x23b248ac05305b9)) (q (w 0x36446048ed873e 0x8dc11d834a922f 0x2466015842a8697 0x1cda48dc5c50bed) (w 0x1aaa48ec783063a 0x20e61c983b71072 0x966016825903e1 0x2182028c051117d))) (q (q (w 0x16cc16b48bf8b42 0x20f62d0883c923f 0x1f2244bc5b1112d 0x168c2ac47c981de) (w 0x221e2d488868ab3 0x1f8242fc5bb10bd 0x122c44f47e18b02 0x18ce31980069243)) (q (w 0x1a314c629000d 0x19ec11a40078c5e 0x19ee33e82348c5f 0xaaa11ac6810469) (w 0x1a4c155467d8d22 0x1a3e34782aa8d03 0xeda155c6950555 0x1af41db46918d76)))) (q (q (q (w 0x1a5636083b68d27 0xeda35dc6c3076d 0x1b4c20543b78d8a 0x102e368840a8d7b) (w 0x13b2360c6e509d9 0x1b9c27646c38dd2 0x13b637184ec8d8b 0x1742368c7030ba1)) (q (w 0x1c142e846d38e0e 0x191e37f86468ba3 0x1bca338c6ff0ce1 0x1bfc31746e38dfe) (w 0x1a3e37f868e8c5f 0x102a348c6ff0d21 0x1bfc276440b8dfe 0x194e380865289db))) (q (q (w 0x1a62333c7010ccd 0x1c0436b46998e02 0x1b9638086ec8daf 0x19ea314c7010c51) (w 0x1c04349467b8e02 0x18f637e863c8d27 0x19a232ac6fd0ca9 0x1bf433a46698dfa)) (q (w 0x1aae37e86aa8ceb 0x19f235ac6fd0d69 0x1bf435e467d8dfa 0x1b0637e86c08d7b) (w 0x1ab2335c6f70cd5 0x1bdc32246ad8dee 0x1a3637b868c8c8b 0x8d2003c6f7000d))))))) (q (q (q (q (q (q (w 0x1bdc34a42358dee 0x18fe370863e8d2b 0x1962326c6e10c99 0x1b8435746598dc2) (w 0x1ade37086b68d5f 0x1b72366c6e10d99 0x1b8431946dd8dc2 0x1aee37086ba8c67)) (q (w 0x19ba327c6a50c9d 0x1a9432f466f8d4a 0x19e635286788cbf 0x1a7a320c6a50c81) (w 0x1a94331469f8d4a 0xaae35282aa8cc7 0xb6a352c5a11191 0x162423646e190be))) (q (q (w 0x1b9e0ec88ba88db 0xb0a374c1d90a09 0x1d12376c1d91002 0x1df2379c315062e) (w 0xa9441a46f78a6e 0xa40f846fd854e 0x1bfe45882dc8053 0x175c43b834905a1)) (q (w 0x20243fd45d78b26 0x1c0e1ab83788e03 0x1c1607280f5001d 0x1fba383c3150e05) (w 0x140428182470792 0x130c25e86ba9003 0x22ee0f282d290bf 0x175a464c5a7055a)))) (q (q (q (w 0x80c00745d78b02 0x2496183837e9247 0x234c1578031059d 0xb3412c817491a7) (w 0x14042b885e6924f 0x101420188329253 0x24b6067812e9257 0x20d2497c05d1255)) (q (w 0xb42498c1f903f6 0xe22469c2af11a6 0x12ac4084933869a 0x24d6066812e9023) (w 0x24ba49bc4ad09bd 0x33c097841f00c2 0x11dc20e492f890a 0x11dc25584de9273))) (q (q (w 0x85c47281289277 0x24f623b893691cb 0x31c49fc1030251 0x250e23a84de9283) (w 0xb524a2c4f50af9 0x251e15680c103a2 0x252619482350d39 0xe424a5c0070cad)) (q (w 0x253627f850103b6 0xb440e880c111c9 0x23962de82ad10c2 0x17e24a7c0c30c65) (w 0xe3c011495186b2 0x8e0ed806101a6 0x254e02e81070259 0x7fa4aac6970649))))) (q (q (q (q (w 0x1841c8495789d6 0x17aa4acc21d0a0a 0xc46188895b8b92 0x17da4aec11d1199) (w 0x17ea4afc25f04c6 0x1a424b0c25f04c6 0x258e1fc86c7127a 0x24f44b2c1071065)) (q (w 0x259e060812e927b 0xb524b4c6930d91 0x10c10c496b855a 0x1eda4b6c05d025a) (w 0x1b94344496f9222 0x91c1e2828b0aa2 0x1a44375855092e3 0x25d6030821892e7))) (q (q (w 0x17d24bbc24712e5 0x15c427589798ac6 0xa2c11882411002 0x25ee34986890dea) (w 0x25f6145862f0d0d 0xfe24bfc01f0a09 0x91c2a8496992d2 0xe4431a86b09303)) (q (w 0x7c0974983803e 0x261e3008784930b 0x19fa4c4c6010ee9 0x261a4c5c2ef0cfa) (w 0x26360d284df0972 0x147a4c7c5630bed 0x26343c149918af2 0x264e12185ee931b)))) (q (q (q (w 0x26562a4838d1085 0x265427183df12c5 0x256e186895a92c7 0x4b401180c71279) (w 0x258c0318091025e 0x8e27183df132a 0xf7c048c4ad12d1 0x21ac2f3493d89c6)) (q (w 0x24f44b1c5490782 0xfe249ec1a509c6 0x13dc2be48cf919e 0x252e4a580de932f) (w 0x76c10c89570a05 0x260c35d89650cee 0x4b405384ad020e 0x24f4031827d025e))) (q (q (w 0x138c1ef802312c6 0x137a011c98d034a 0x8e011893d834a 0x24024abc0450a3d) (w 0x4ba4c6c26304ba 0x14024ccc06101a6 0xe34495499b89d6 0xb32211c41f0846)) (q (w 0xfac28d499d8656 0x26124d0c3e5133f 0x29c31a498580c2 0x8540ed812f025a) (w 0x26264c487729347 0x269619c83370e89 0x269e2d383390fc5 0xe424abc04312ad)))))) (q (q (q (q (q (w 0x13ac27f49a98782 0x26b60a781929357 0x25d24bfc1db12fd 0x1bac37886251346) (w 0x169c41b82d492eb 0x268e156899d0ee6 0x21824d7c1030c51 0x268a4d8c5a70672)) (q (w 0x25ba4d1c12f0182 0xf8c043496f9362 0xa2c118835d032a 0x65635086490d16) (w 0x1a8c145823106b9 0x21c32386310d0e 0x2a40c8818f07c6 0x4a403081950c56))) (q (q (w 0x25ca0cac953025a 0x20042808231079a 0xf1c1e685048c63 0x31c06184968c8f) (w 0x1a5431586db0d47 0x2b420548018d7e 0x158a20cc41908be 0x262c1f0857d09d6)) (q (w 0x1b8c20c85f90bea 0x4bc34385cd014e 0x854145897d025a 0x117e4b082b90482) (w 0x1bd423b86a91351 0x17d41f0856312f6 0x14042828571130a 0x25844b8845f1336)))) (q (q (q (w 0x268a22fc4e10786 0x4b408085bd04ea 0x15c4318497180c6 0xb941a688110bf2) (w 0x25c40e8821903ea 0x18c1f9812d0202 0x25840d284e108be 0x8c2de82ad0972)) (q (w 0x253420d84fe88bf 0x25361e689768c63 0x1a4c1a886f5131d 0x14044cd85710fde) (w 0x1a1437849718c8e 0x37a4bdc98112e7 0x17d223dc47708f6 0x1fbc1f086310ae2))) (q (q (w 0x1a1432b86b108f6 0xde41a8897b046a 0x304053896b060e 0x8540ed812d025e) (w 0xa0413d82b903a2 0x8d60dc84e10786 0x25ec4a683511021 0x266c2b8885a8c63)) (q (w 0x1402318c6310a02 0x17d41a8857112f6 0xf0c31883e10bf6 0x169c25c84e1046a) (w 0xa0413d81b90046 0x17342fc423588be 0x8d43c1445f86a2 0x180430c8774846b))))) (q (q (q (q (w 0x262e083894a8c63 0x122605384810912 0x11744a6897f12c9 0x106c4c1494d814e) (w 0x200449f8634931f 0x1eda400c45d076e 0x18c631887730c1e 0x13fa4d1c9a50599)) (q (w 0x16b43c749b3879a 0x1aac36c8496936b 0x106c4c783910186 0x8d611a8630892f) (w 0x1aae096894d025d 0x1aaa36cc4eb12ad 0x6e410a8023096e 0x11ec34946ab846a))) (q (q (w 0x11ee1fc86c90ca6 0x29c0ed82870572 0x6e410a812d025e 0xde417581928ca7) (w 0x254c315867f069e 0x138432983e3129b 0xa0413d80230d56 0x4b409780a703b6)) (q (w 0x122411a81b9042a 0x8540ed812d025e 0x8d40dc80230572 0x194e32388008913) (w 0x1b941c889810a09 0xfe406386c90d52 0x25b432984e108f6 0x4b403081290c8e)))) (q (q (q (w 0x25d436e86a288f7 0x125c28289810dde 0x184109847b076a 0x191c4b6812d0252) (w 0x26a423b86928427 0x1aa437289810a0a 0x138432383f90d92 0xc2c0b3447b8ca6)) (q (w 0x194e081894c892f 0x11ec25b84e107c6 0x9ec109896d0502 0x84e15c81b9050e) (w 0x11ee375867103fd 0x1414281898109d6 0x84c03089850432 0x8c244896d0c8e))) (q (q (w 0x84e11a827b0372 0x102c20c80b10255 0xb9c2f484f70afa 0x1eec343897d05de) (w 0x120c0db84d90516 0x9042e2895f08f2 0x135c1f98978846b 0x1a3403b828b012a)) (q (w 0x194432b86e30c8a 0x252c06f803f0db2 0x8d4096812f014e 0x120c120821503b6) (w 0x17144af848b090e 0x12d41ac87ba846b 0x7fc33986930cf6 0x25fc281824709d6)))))))) (q (q (q (q (q (q (q (w 0x4bc053894b130a 0x17144af8219025a 0x152c282441992da 0x1a1c353828b0722) (w 0x13841f085f48913 0x90c2f44671896a 0x18c20c46a38a96 0x19c434886870516)) (q (w 0x120c15c8235034a 0x257c2458479090e 0x194211ac5c50d46 0x4bc05380df0d22) (w 0x106610a81db025a 0x1794354c35106f1 0x19c420c89710fde 0x120c15c82350372))) (q (q (w 0x257c2458479090e 0x1a4211ac5c50d46 0x265a20cc09507e6 0x21ac2f446ab8bbe) (w 0xc941c886ab0d93 0x106414582330d1e 0x1914346869b00ee 0x195401f840b0d5a)) (q (w 0x37c4a586510cae 0x694096812f014e 0x122c23c84870572 0x76c10a82410906) (w 0x4bc053898a807f 0x76c01f81b9025a 0x120c24582b9042a 0x25341f184e0807f)))) (q (q (q (w 0x6e431a83b7096e 0x106601a800e8817 0x102a322c4eb0af9 0x25b423c84870206) (w 0xd3c33d440b8372 0x17940ff83790ce6 0x864281850509d6 0x25b42058061130a)) (q (w 0xd3c1bc440b8372 0xf8c0c7468d861a 0x1a343f784b709c2 0x1844a580a9031f) (w 0xae4205812d0252 0x120c2458479090e 0x9ec14081b912da 0x102e0118213007e))) (q (q (w 0x97c36ec2611359 0xedc24484b70466 0x1c31a86250cba 0x19d4345465d8206) (w 0x13ac12381ff0516 0x864281850504ba 0x197632e8061130a 0x1a4c1f980830129)) (q (w 0x140c27581ff0ce6 0x29c4a58019130a 0x18c13e8219025e 0x138200cc2b90cba) (w 0x122434884b7032a 0x20e096806300c2 0x20c12f82610319 0x4a4030894b0152))))) (q (q (q (q (w 0x6944b68019025a 0x20ec35140198572 0x102c00c40838a96 0x11e42458235007e) (w 0x8c1098483090e 0x7410c40198efa 0x31c058841e8047 0x2c61238992807f)) (q (w 0xf8c4ac81db0ca5 0x18bc353818b09c2 0xdfc1be82e70fde 0x84e2b385fc832b) (w 0x6561be83530329 0x252c0548353031d 0x4b4094806100ba 0xc6c1be82b9032a))) (q (q (w 0x11e424585e506fe 0x1ac20c7c37f090e 0x6564ac81ff0cf2 0x8d60ed80610439) (w 0x18cc19480c3127d 0xf8e31786830d2e 0x85c323899b0329 0x254c1f181d5049a)) (q (w 0x8d41bf837d05ce 0xf8e1a9837c832b 0x63e15c818f032a 0x25b40ff89af0ce5) (w 0x14144cd841b0252 0x25240ea824d042e 0x1214241823505ce 0xdfc1be83530572)))) (q (q (q (w 0x1ce20c7c019031e 0xb3416983370b5a 0x4a410b80c103a2 0xb5c16e810103ea) (w 0x22643c24195855a 0x16f40ca834d06c6 0x26d20cac48b0eca 0x16f416b440b8b4e)) (q (w 0x1e0c4d387648913 0x197607e800e8ca7 0x122408088850ca5 0xd8419588e48913) (w 0x6543b2840b0912 0x1eea0cac18f0032 0xd6c0ff4489894e 0xf742b885fb0a36))) (q (q (w 0x1afc339867107c2 0x135c4a0862b0c52 0x25ac0e882171082 0xd0c2d384770902) (w 0x120c3b984850e6a 0xb9226bc05d00c2 0x146c1a6876f0412 0xf841ee85710bf6)) (q (w 0x12e435f84e10ce2 0x3c08081030c56 0x30407c80e70252 0x1204030805d09ae) (w 0x18c415685bd08ee 0x135e24184850e6a 0x194e09789470439 0x1cd42d3834309ae)))))) (q (q (q (q (q (w 0x121424180190ee6 0x1e0c2d388e489af 0x63c00c84d7134a 0x63e0ca84850906) (w 0x65620680fb0859 0x1b2a0c7c1a5031d 0x108c1fc80c70c56 0x259226bc05d00c6)) (q (w 0xc1c05385eb0b8e 0x135c329812f025a 0x1a8e1ef8999132a 0x1b8e1e083c51085) (w 0xdfc39a83430ee5 0x266426b8653060e 0x18ac36583f89003 0x101402e86cb80c6))) (q (q (w 0x2004067841f025e 0x137c1ef86a30dc6 0x179a202c99909c6 0x1afc20e846709fa) (w 0xfc021862b1256 0x135c096821d0436 0x252201fc3df1332 0x86c173826503aa)) (q (w 0x24bc1bf837d043a 0xf7c01f877309ae 0x266427184df0dc6 0x1a8e080891089af) (w 0x137c1ef80630121 0x2460c784e312c6 0x4bc05384ad12c9 0x137c1ef8235025a)))) (q (q (q (w 0x6404884e312c6 0xf044674091831e 0x19d40ff48019352 0x99433f84eb1083) (w 0x9341be82170a06 0x20044b581d10a0a 0x194c09480630182 0xdf41a783070316)) (q (w 0x102c1ef823506fe 0x6425c898912a6 0x2440c784df09c6 0x62e03189688123) (w 0x4b4205c10312c9 0x8d44b184ad0316 0x194e27184df07be 0x1e0a421c5cd0bed))) (q (q (w 0xf1428281d11362 0x62e03188010316 0x87408081d112dd 0x12e4256818b025a) (w 0x137c1ef82350ca6 0x63c00c809109c6 0x62e351812c8123 0x62c3db8967134d)) (q (w 0x10142d384d68317 0x2440c780190572 0x254c4a086ca846b 0xfc25c89990316) (w 0x138c26f86e307be 0x8d4048818f0032 0x1f0200cc77d034a 0x153a01fc3c1078a))))) (q (q (q (q (w 0x158a048c6bb0dde 0x250441a418b8df6 0x1a340c7c99912a6 0x137a11ac28104f6) (w 0x1bdc00c44058906 0x135e2e385ea8033 0x1aa200cc0190ef1 0xa043414505861a)) (q (w 0xd541be465384f6 0x15ac10385268d47 0xcdc07d87e28d53 0x643c046cb8b5a) (w 0x1b8e2c885fc8033 0x862400c30b06f1 0x55c234486b83ea 0x2396201841c919f))) (q (q (w 0x17c2495c3570bf5 0x12e4202492f8baa 0x181c3bb87830f0a 0x24fe29d88970c26) (w 0x3c2ed82ff0d49 0x166c08e811b08da 0x111c3098607087e 0xab42d885a1081a)) (q (w 0xb44060842288db 0x24943be82ad0b42 0x120c11a8405096e 0xde211ac05d00c2) (w 0x184c3c14423860e 0x1ddc3b28235124b 0x8d649f84f108da 0x11c42ed82ff11a5)))) (q (q (q (w 0x181c29d84f10b36 0x168420688970c26 0x101449244718b62 0x8d42388777094e) (w 0xe7211ac20d055a 0x3ac214842b07aa 0x8d400c45db8016 0x14ec278846c846b)) (q (w 0x11b6156889708e2 0x2182238c85905ad 0x2166425834303e2 0x168443086a503e1) (w 0x11c41a688c50846 0x11c2211c20d0c0e 0x16c421144718b62 0x25044cc862a8847))) (q (q (w 0x8d421148d392a6 0x18b43ba44238032 0x4bc06088771012 0x216249fc2ad0906) (w 0x24fc3b98601118a 0x1d9c238892d0e6a 0x1684106842308da 0x24e211ac019046a)) (q (w 0x111c21444238806 0xfd4271446d881a 0x6430f823487eb 0x8d624584de8033) (w 0xa4e14d82930479 0x62238c6070f09 0x3ac32e4019834a 0x21662e285f48cbb))))))) (q (q (q (q (q (q (w 0xb42496c07d02e9 0x1de249cc0fb065e 0xd3444c40198032 0x9fe13f83e29133) (w 0xdf249fc31b06fd 0x26842704947931a 0xe4c35786ee9293 0x107c126801f0a9e)) (q (w 0x15241c687c0929b 0xf841ee851a8f83 0x251a4a4c94912af 0x80416e494786a6) (w 0x258e267843a92b3 0x22024b2c3170bd1 0x3bc16849678366 0x25b62cf842a92d7))) (q (q (w 0x1f4247cc5bb11f1 0x13c1d7496f88ea 0xb84026814092e3 0x248625c892092eb) (w 0x11024bcc06d0289 0xeba409c1191026 0x110421f897d87da 0x4fc0258144930b)) (q (w 0x189435383929317 0x264e2d682d0931f 0x14224cbc33b0711 0x13822abc55703d6) (w 0x14224d0c1ab0966 0x103422049a989de 0x16cc48a891e935b 0x14c1054915855a)))) (q (q (q (w 0x111622287f8935f 0x23f23fcc33f10cd 0x4744d649b581f2 0x11e425484de936f) (w 0xc6c058837e8953 0x1174232841e9373 0x1094019842888cb 0x151411649bb8b3e)) (q (w 0x26fe2588966937b 0x1f524e0c4b3113d 0x16d410947d588a2 0x5d4012813c8427) (w 0xfb4220402581da 0x111c21f49c3887e 0x1c409d49c58b62 0x10a41ea842a938f))) (q (q (w 0x10ae143837c87ab 0x10fa4e4c1a30259 0x10f221dc43b00aa 0x6ac1be43a98752) (w 0x1034223843a9397 0x14c22049cd8b62 0x27463438288939f 0x38c1588415017d)) (q (w 0x104421449d38226 0x132c08b83a893ab 0x10ee209843a8753 0xde24ebc1d10a15) (w 0x6ac1bc49d98366 0x2776209843e93b7 0x25d24efc5b311cd 0x70c09f4975822a))))) (q (q (q (q (w 0x278e0dd837e93c3 0xb6a4f2c5bd05c9 0x81417049e786c6 0x3dc2d682d293d3) (w 0x134027881293d7 0x16f445048138b7a 0x1c1e0ce87069143 0xb4a4f6c4750be1)) (q (w 0xb4a4f7c2ad0b56 0x27c62d581e701c6 0x27ba4f9c2f306ed 0xc5c1bc49ef83ce) (w 0x14fc22788e693eb 0xabc167444f8b7a 0xa343f342af83ce 0x1f9e2dd82dc851b))) (q (q (w 0xeda4fbc5b50a49 0x7ba4fcc3cd08ba 0x3ec16941ef806a 0x24ba4fdc59f055a) (w 0x18d2199c23d0666 0x21c2497c0cb01b6 0x3ac31b48718906 0x1bf416246378822)) (q (w 0x16dc20989628dfb 0x258e18f85ea8827 0x10d24fec0f310ed 0x4fa4ffc4010212) (w 0x113421e4a0188ae 0x8ec1a34a038232 0xf741d24347846e 0x281e0d58404940b)))) (q (q (q (w 0x205e2628357102d 0x244a504c0f311f9 0xd341bc49138606 0x28361b089589417) (w 0x22ea013c0271379 0x242a45dc5ad01fa 0x6cc11a49bd90ee 0x28462668a02941f)) (q (w 0x205a509c361100d 0x68c3814a158212 0x27b64f6841c942f 0x286624284b9113d) (w 0x4ba3efc7df0869 0x7ac2ac4a1b80c6 0xe6e1eb839a943b 0xf5e2e284b10be9))) (q (q (w 0x17a250fc483085d 0x1ac09d4a218a9e 0x6944594a23822a 0xe4c356869c9167) (w 0x30445a469d864e 0x214e2588852916b 0x20fa512c1a509c1 0x289e33883dd0ae6)) (q (w 0x165c21c88e10fbd 0x16ec16d82dd0202 0x6e41bf4a298962 0x1fb62a287ec9457) (w 0x50c516c38505b5 0x11b62cf846c945f 0x6524e2c40d1389 0x14c448641958b5a)))))) (q (q (q (q (q (w 0x28c62988900921b 0x1fe236cc5310db1 0x16f44db47f98b56 0xabe2d582ae936f) (w 0x175a3f2c57f0fc9 0x14c44cd45d38ba6 0x176e2d685da8baf 0x9fa3e0c48d0f81)) (q (w 0x16b449c427f834e 0x20e12080829273 0x27c20d7c1af1101 0x10442ed499b8562) (w 0x176e24689948823 0x26c201fc48d007d 0x12041db499583c6 0x13ac1a249f188ee))) (q (q (w 0x336066894e868b 0x8624a7c8ef0e95 0x166a519c1fb00ba 0x41421b4a3589e2) (w 0x3cc40e4a378812 0x28ee035800e9473 0x10d20fec03b03f9 0x62417c4a3d820a)) (q (w 0x20ca0a6c5cf029a 0x10cc0828a3f8742 0x11f420e4a418f7a 0x217420e4a43876e) (w 0x194406e4a45891a 0x9040f04a478c4a 0x25e607989789493 0x292e22881cd0289)))) (q (q (q (w 0x1f4245dc2ad1175 0x12cc3ce4a4d8916 0x6a43844a4f8972 0x3543734a51833e) (w 0x12c027843c94a7 0x172c25d85f4887b 0x42425e843494ab 0x296635c83a494af)) (q (w 0x10b62c185950859 0x137a2cac1091391 0x134a4e4c4e10786 0x80c115446b88d6) (w 0xd5c4ed44d380d6 0x29c054819093b7 0x25a414287ee8323 0x2976043819294b7))) (q (q (w 0x18e252fc50f05c1 0x18cc3364a618c4a 0x196c36e4a6383be 0x1b76319862b0d06) (w 0x17ea532c4c10bf5 0x1b462be86d10962 0x10fa533c3dd1065 0x10fe20a85bd0236)) (q (w 0x10f608b843d0279 0x16642c6811905bd 0x228608c88a094d3 0xb0c162801d14c5) (w 0x189e0d1862694c7 0x291a535c1070c55 0x98c2b14a6d814e 0x1c04100884894df))))) (q (q (q (q (w 0x20242fe484985b6 0x227618a889c8bfb 0x149a4f4c5bb13d1 0x1ad41d24a718a72) (w 0x4641704a738d7e 0x50c05a814494eb 0x6860d0812c94ef 0xb7a53cc1190285)) (q (w 0x292a4d7c2dd135e 0x3d40a24a4b81ea 0x296631a8a5894f7 0x62a53ec5c50bcd) (w 0x7bc283418b8d0a 0x10242be41ef8a12 0x236e02988da94ff 0x44e08980e50281))) (q (q (w 0x18d2540c1a3105d 0xab416e4a83821a 0x9241268500950b 0xbc01987ca950f) (w 0x213e241884e8f97 0x872544c1b906f9 0x29840324a8b83ae 0x926124837e94c3)) (q (w 0x2a362e3847d0bcd 0x25c622089710279 0xdfa547c931042d 0x15c4e74a91834e) (w 0x2a4e02b83ae939f 0x17a254ac0d5083d 0x16c444d4a978b8a 0x2a6618b89da9137)))) (q (q (q (w 0x4fa54dc47911b1 0x7641614a9d81e2 0x2a8615282c2953f 0x2a8e25a855d0be9) (w 0x86250bc317142d 0xa0410e4aa58a32 0xe3c2814aa783aa 0xe8c4864aa983b6)) (q (w 0x7428141fb83f6 0x2ab6173891a9557 0x2abe2e3845d0bcd 0x2ac6082810b0c69) (w 0x220a4fac1b913e9 0xd4434148838916 0x10045224ab386aa 0x2ade1f383b6956b))) (q (q (w 0x147255cc0ef1401 0xf843f74abb8ae2 0xfd624383f4957b 0x1fba55fc19f1101) (w 0x1f8a560c27f07e6 0x250c2134ac38b56 0x2a760e08a9c9287 0x4aa562c4830fa1)) (q (w 0x86a563c05d0216 0xe9401e8ac9808e 0xdfc18c8ab29597 0x2b3e0228a6c959b) (w 0x2b4620087bd0866 0x76e00981db0439 0x2b4e1be815d06ed 0x85c093824903c1))))))))) (q (q (q (q (q (q (q (q (w 0xe8c21b41278436 0x2992124cab10c6a 0xe4c41c86af1566 0xbbc174837695ab) (w 0xbd42344ad78d02 0xe344d9841c95b3 0x24341f385649367 0x175c1078901121b)) (q (w 0x263437886fb1302 0x1ac41c98a4295b7 0x2b762b2851c9487 0x267e52083a1133d) (w 0x240410b81d511b1 0x2b7e1f388589483 0x1afa570c4c10866 0x267e200862b133e))) (q (q (w 0x2b8e34a86db0929 0x10ca572c3b50929 0x1745644ae7940a 0x2b265588635086e) (w 0x1afa26bc47d09ad 0x272426f83dd08ee 0x2ba620084e10866 0x10dc1d08a57076d)) (q (w 0x13ac12489b30212 0x152c2f442498802 0x296401e859495d7 0x4243de843707ca) (w 0x31c06984010492 0xf9452c42498c4e 0x1a02576c0c701a6 0x1cd256cc57515b2)))) (q (q (q (w 0x1a02577c7471222 0x9740ff4af185de 0xef2579c219043a 0x1daa24cc499093e) (w 0x183c3d3449f8c2e 0x136447a862115eb 0x267c08281290eca 0x27fc124841f08ca)) (q (w 0x13ac4d98aa903f6 0x295c4cf4af78802 0x2aa44d98af7018e 0x267e20084eb03f6) (w 0x4aa57bcab113e1 0x2be6558863500ba 0x1acc21b80050749 0xedc3498ab115f2))) (q (q (w 0x10841e384650986 0x10841c78401083e 0x11c10c4afb8802 0x42c02e843715fb) (w 0x19cc0928af295ff 0x2bfc5768629086e 0x49606380d30802 0x15f4174868f12a9)) (q (w 0x107427e84f90bda 0x17a2347c45d08ce 0x210c57882e70d56 0x17144af86830ac6) (w 0x9243b2484383aa 0x1bd4421849495db 0x1a4c35d8ac90daa 0x12ec26083b70d22))))) (q (q (q (q (w 0x31c06980cf0802 0x13f453e4843824a 0x4942008843083a 0x18443a348438bb6) (w 0x74416683370e7a 0x3040e889a31086 0xae457d80cf024a 0x179c2e483249087)) (q (w 0xedc27e869f0bde 0x210c24184af083a 0x2bb44d185db0d1e 0x31c09281d103aa) (w 0x267c57d80c1019e 0x92415c840113fe 0x1d3c307874c824b 0x1d2421889ff0c42))) (q (q (w 0x1252092c1250492 0x170c2fa42498daa 0x185c3d3468f8be2 0x210e2e48a208e9b) (w 0x11f434887ef0dd6 0x268e2e485e8933f 0xedc576c67915e5 0x263a57dc51907ce)) (q (w 0x267c1244b01820a 0x18441c4b038d22 0x42421b812b07ca 0x107c2108465078e) (w 0x2c164ff81250802 0x2bfa421c30d1085 0x19bc56486351492 0x1dcc30187748cdf)))) (q (q (q (w 0x63257fc76b1593 0x21c1a7837905d6 0x15f2583c27b0ca6 0x2b5c17385170ba2) (w 0x2c1c1bf837d024e 0x19243198a590cda 0x1654469805d00c6 0xedc2468aff0346)) (q (w 0x34c063866f086e 0x12cc26284010572 0x27fc21b83e508ba 0x10040928b050212) (w 0x2c2e3a687b69613 0x24c42be89b90da5 0x49c56b82e70a2e 0x295c583837f06fa))) (q (q (w 0x68c469864900c6 0x2964319866d0cde 0x34c200843700ba 0x1d942ca82b9018e) (w 0x2c140928b09098a 0x1004084843707ca 0x18443d5412793fe 0x292410d466f8f3e)) (q (w 0x183c3a34a498432 0x2c2619b87e2960f 0x131433785ab160e 0x49c25980cf0182) (w 0x49609289ff160a 0x20e2093c017131d 0x10dc09583e5002e 0x2c1e00b812e960b)))))) (q (q (q (q (q (w 0xb22092c1250e95 0x2c3652981d90bca 0xb842dd85b90f61 0x194c566837c961f) (w 0x14642fd4acd88be 0xb2412685509623 0x21641f387ee9627 0x2c5e1d087ee962b)) (q (w 0x11945638b011609 0x100420f8421078e 0x2be43788550958f 0x21e416482a7150e) (w 0x1d5c52981d909ea 0x100420f8421078e 0x2c343ab4879958e 0x100420f8ac710f2))) (q (q (w 0x1a0243cc9ff024a 0x2ad41db4a538c66 0x12ee25d84c10b8a 0x49643c812510c5) (w 0xfac339851b15e5 0x87412e87ef0cf6 0x604095451b8432 0x49406980611332)) (q (w 0x12cc4ff412593fe 0x17ec2308ab68257 0x18cc431cab30bf2 0x1eec1358b1490f3) (w 0x4943a5499990b2 0x2b1e1178326956f 0x2be623088b70ec9 0x1941bb8aa71565)))) (q (q (q (w 0x194c56681b102c2 0x117c1db86bb0c82 0x2c0618d8aea82c3 0x16ec16b834d14c9) (w 0x10cc1d0876f07ce 0x43431a83b70802 0x100421980450202 0x5841244b05871e)) (q (w 0x75410b41618d22 0x19dc431865303fe 0xd5c532424988be 0x2c140b0c16107ce) (w 0x10cc02283c7156e 0x218e1c787bd0802 0x1ad405786450749 0xf9c1db86bf0c6a))) (q (q (w 0x2c1602288590b8a 0x2c1443181610ea9 0x107c1e38ab715f2 0xe3c3de8433008a) (w 0x1cb20b0c4010842 0x1c9439788638c06 0x18d456d8ad695f3 0x13ac2be80af0c66)) (q (w 0x994194837695af 0x85c0ff8233045e 0x13e45798065050e 0x15f434c86790c82) (w 0xe9405786b30d72 0xca60228ad714b2 0x11f43b283c70866 0x10041da846108fe))))) (q (q (q (q (w 0x1a661c787bd156e 0x1c7a56bca83076d 0x83c4804b0d956e 0x25de4bb85650bae) (w 0x11420f83c715ad 0x2c562008421071e 0x5240ad865306e9 0x1b5424a819d0326)) (q (w 0xb5c3198625069a 0x1ebc3db85b5021a 0xf1c0808ac90c2e 0x1ef42008433008a) (w 0xe841f48699071e 0x107c2108699162a 0x100421987bd02c2 0x824071800e82b7))) (q (q (w 0x242c58789fd10ee 0x169c3d087a7055a 0x2c541d0815b0f4a 0x1a6421987bd0202) (w 0x100420f842102c2 0x249a0adc757161a 0x70c0778699867e 0x4043c287371216)) (q (w 0x1d5c3de84f308ea 0x2c340ad88bd0ef6 0x56e200841f02c2 0x1e920b0c61b0f05) (w 0x1cba3d7c1610c32 0x249a4fec71b1222 0x2bbc58ac0ef066e 0x2c5258cc36b039a)))) (q (q (q (w 0xdac58c873d1016 0x11f458289fd0eae 0x2adc0ad87af117a 0x11d421987bd0202) (w 0xe3c279841f078e 0x15f20adc4010842 0x118452a83a50a2a 0x4344c749fd876a)) (q (w 0x29ca582c04514ab 0x3bc4024b19954a 0x295258ec7351637 0x1ef452ac045078e) (w 0x1dba58fc4010866 0xb841a685bb1622 0x1d540fa82ad05b6 0x2c8620084330202))) (q (q (w 0x19f40ff89fd162d 0x1adc33d86730cfe 0x2c8422f82810ca6 0x8410e821904ba) (w 0xf1c58f8003002e 0x1ef42008433008a 0xa8c40a8b0a8cfb 0x64a35bc4610afa)) (q (w 0x21c0ce88c3069e 0x1fbc36a864f092a 0x1b0a327c691076e 0x1b0e10c851715da) (w 0x6741a781490325 0x19cc36b867b092a 0x193c1f483a115e6 0x40420086c30d6e))))))) (q (q (q (q (q (q (w 0x8640fa825d008a 0x2bfc10e8281050e 0x1ef452a80170042 0x19f42008433078e) (w 0x3bc15689bc8293 0x1db43ba8aef0b56 0xc34581464f8eaa 0x268a35bc47d0fde)) (q (w 0x210c33d46d7861a 0xe8457986730dca 0x86412e82810d6e 0xf1c00b8021043a) (w 0x114080864f14aa 0x108433e8149117a 0x1ef42008433083e 0x52655b815b0e3e))) (q (q (w 0x24443d3861b0f6d 0x19f44f387628cfb 0x8455283a48cfb 0xf9c35f88390d6a) (w 0x1004219804510b2 0xcdc56146e58f7a 0xdac577866f01de 0x210e30887628cdf)) (q (w 0x1b94337c66f0eb6 0x11f43de83c70202 0x216433746e58f5e 0x1b9400b883907ce) (w 0x5243d788bd08fa 0xf1c0808ab70e3e 0x1004219841f0842 0x21e20a4c15b0f7a)))) (q (q (q (w 0x2c743b9415b8c6a 0x13841b88a648dcb 0x9ec3f783dd07ce 0x7e43f747af88be) (w 0x210433f48798742 0xf9c53283551083 0x1ebc10d887914e6 0x114372845f154e)) (q (w 0x11dc3de84010866 0x1eba4dec4850906 0x278c03247af8502 0x27c443c8641150e) (w 0x11dc27583a11482 0x190431f824893c7 0x29940dd835500ca 0x29cc1ee83e709c2))) (q (q (w 0x1b9422f87af13c6 0x1ef42008433008a 0x26f4242848308ee 0x9261c783c70eae) (w 0x1aec53986f912ed 0x2c6c3a3463f84f6 0x25de1ee89a08c83 0xbb44f9463f8c7e)) (q (w 0x25dc35d83290ba2 0xf1c02286e50c7e 0x11dc3de84010866 0x9241c784850906) (w 0x92655b8b0d0eae 0x11dc1e387af1061 0x1cba2e8c71d0653 0x120c39685d10c02))))) (q (q (q (q (w 0x10ca2e8c4010866 0x1d52194c4010652 0x120c194863f8dca 0xfe2194c5d1090a) (w 0x844d0821d050e 0x1a4441c86c7002e 0x25dc2e8c477078e 0x2adc12483291312)) (q (w 0x92624184010866 0xca624186190e59 0x1b1e0228a8313e1 0xd3458a89030e81) (w 0xf9c2708a65032e 0x40436387b907ba 0x121423a84010866 0x95434747af89e6))) (q (q (w 0xb7c1c486e10b0e 0x1d7453285bb069a 0x40436387b907ce 0x70423a84010866) (w 0x1d842428733067a 0x2adc19487af0906 0x183c39742558f7a 0xcf60e08b148653)) (q (w 0xcf43a286050e8d 0x1d8430287628b0f 0x95419485870d8f 0x11d455b84f3071e) (w 0x95612484850906 0x29ca3d7cb050865 0xd342fd83e70a32 0x8410c81f505b6)))) (q (q (q (w 0x11408087af002e 0xab43e447af8866 0x161c2d5836b15de 0x120c3de84750202) (w 0x1ebc19486c7090a 0x1ef455b824904aa 0x120c23b83c70802 0x100420f84210292)) (q (w 0x926372871c8293 0x3a12ac2090a51 0xd8411e4587822a 0x1b9616f86c786be) (w 0x35c23f848f1065 0x8e0098022891f 0x1ebe009801d0439 0x123c2dd83a10edd))) (q (q (w 0x17740608249120a 0x52405381010b4e 0x1ef42008433008a 0x2c623e4cab70be6) (w 0x2b441f38013003a 0x1244246847d10b2 0x52455b87c90ee6 0x1ef42008433008a)) (q (w 0x2bcc1ab8b108f93 0x9ec140867f0cea 0x4c00e87af0432 0x5943814833808a) (w 0x117c4198a6d02be 0x1140a48ab70f92 0x5963de84010866 0x2054009801d10d5)))))) (q (q (q (q (q (w 0x2b2424882ad15a2 0x1dac3ba87bd0202 0x21ae15688148f93 0x25de2ee8af90c82) (w 0x1ada4c4c86b0f6d 0x2c3c1d085171552 0x262424681f5055a 0x9ec14081f512ee)) (q (w 0x4c00e87af0432 0x10cc3de810115a2 0x26403249778802 0xd3c0ff86530436) (w 0xfa41d0819306a6 0x18ec339848f07ba 0x58c0ac86290c66 0x29c4bb80d702be))) (q (q (w 0x1ef42008433008a 0x2adc0b287c902b3 0x190439741638292 0x4044c4810110d6) (w 0x11f457d885882cb 0x114396848f891a 0x2b0c19e46418432 0x30424789a50e8a)) (q (w 0x190410c804508ea 0x5245688013003a 0x1ef420084330572 0x52406089a7156e) (w 0x1e0a19ec2b902c6 0xcf4248848f8c32 0x2b320b1c2b902c6 0x18cc3b2833d833a)))) (q (q (q (w 0x29b40538433008a 0x1140b1841d003e 0x5243de84010866 0x19fa320cab70572) (w 0xc4419187c984d6 0xc8e46888590f76 0x269a4bbc27d0cfd 0x190415c81490182)) (q (w 0x2696191872c9313 0x2bcc28c88590f05 0x29f43c149bd841e 0x26f410c8a4909fa) (w 0x4040e6813b00b2 0x10042198045083a 0x2c43e449bd8f7a 0x1e9442c87bb0622))) (q (q (w 0x23443c140b1937a 0x8740e882cd060e 0x4040e6813b00b2 0x1f2419187a48f93) (w 0x18a433982b90162 0x18ac4d286330cda 0x1ef42008433008a 0x11453686411312)) (q (w 0x29c20e8433003e 0x30455b84010f7a 0x2c60b182b90292 0x58e0e983130591) (w 0xb2410e836d10f9 0xc8e00b8021058e 0xc4c10b82690cfd 0xd5c1bb85fb0582))))) (q (q (q (q (w 0x32c31586330ca6 0xc8c0ad464181b6 0x56e2108163078e 0x20cc53686330679) (w 0x1d5422f80a7008a 0x10cc0588ab70292 0xb22191c7bd0802 0x254219ec1d30486)) (q (w 0x258433f47c98b9a 0x172c1db4833867a 0x25462fd85f907ce 0x8742bc8a87024d) (w 0x19fc0e982c70592 0x1f24419895106b6 0x18ac20f8421078e 0x100421980450c6a))) (q (q (w 0xf9c57148338f7a 0x26262fc85fb0b96 0x262455986af0725 0x26924dec89d134b) (w 0xa9c163889d03b2 0x185c3b5816302b6 0x17743de8433008a 0x100420f8421078e)) (q (w 0xc0ad849e934b 0x10cc022841f134a 0x190224fc7bd0802 0x10cc022876508be) (w 0xc8c24f87bd0802 0x2c605887568647 0x127e0ec8b130dcd 0x107c21083c7131e)))) (q (q (q (w 0x10cc02286350de2 0x2982320c7bd0802 0x186419149a58132 0xb1c15386408647) (w 0x100421081d9071e 0x10cc4de87728c83 0x100420f8421078e 0x11f41878998937b)) (q (w 0x20cc15382c5137a 0x10cc0eb81d903a6 0x100420f8421078e 0x11f418f8998937b) (w 0xa9c152815b0ee6 0x1144de82c70592 0x10841e387bd0866 0x1ef24ccc401083e))) (q (q (w 0x11fc19349bd821a 0x2bcc28c887910b2 0x19fc31786750d2e 0x874152825d067a) (w 0x5c16382c90432 0x1ef4219804503ae 0x100420f8421078e 0x278c4de883293c7)) (q (w 0x11a24ccc99906d6 0x61c1f386bf08fa 0x17143dd8859148a 0x36c065862b0f06) (w 0x100421980451332 0x2c619180b10f7a 0x1c6a0c3c2490ea9 0xf9c35d4249934e)))))))) (q (q (q (q (q (q (q (w 0x15d443e85f515e2 0x21e433a8af28647 0x138243ec2190cfe 0x25a42fd899982fe) (w 0x26624dec7b90a32 0x1a4c4ccc95107ba 0x26f457986730cf2 0x12043e4887d0506)) (q (w 0x86420e842312c2 0x4c00f801d0f5e 0x10cc0228abf15a2 0x2adc0a487bd0802) (w 0x1ee441c44238162 0x173417385f88d27 0x120423b8a728b9b 0xf9c56a869c937b))) (q (q (w 0xb1434985cd137a 0x75c0e98833054e 0x21343de8433008a 0x190424084770842) (w 0x1906200841f0906 0xa9c0ad89e31065 0x11420f8641058e 0x56e3de84010866)) (q (w 0x1906240899913e1 0x136c0bf83c112a1 0x24bc320841d09be 0x1004219804502b6) (w 0x2c605884230f7a 0x14e42b384ef13ed 0x75c0ec898e82b7 0x1a760228423878e)))) (q (q (q (w 0x194c13f8a610439 0x11431586330cfe 0xed42318a5c9067 0xdb41b9887d0c9a) (w 0x87412e8653050e 0xa9441980170432 0x58c34e82c70592 0x15420b1c045078e)) (q (w 0x263c3738a870bca 0x10841e386350de2 0x10042198045083e 0xb1c2bc82c90f7a) (w 0x11fc23e83268d3b 0x974317887d0d2e 0x5c10c821d067a 0xb1c16482a50d3a))) (q (q (w 0x10841e381630846 0x10042198045083e 0x1ab41c944238f7a 0x11fe1e384950db6) (w 0x20e435383a109d9 0x11fc2f1857d0726 0xfdc04c447f878e 0x108a34bc21b00ca)) (q (w 0x2adc0a487bd021a 0x29840d383748847 0x194c33f821b06a6 0xbe234ec6330c56) (w 0x1b1428b869d069e 0x100423084630afa 0x76406d80cb0c66 0x266616082bf03a6))))) (q (q (q (q (w 0x1afa34ec9310d39 0x25da4f1c48d08fa 0x93c34e42838506 0x18cc15282bd0ca6) (w 0x27ce09d871e92ef 0x27de3cf86110ed9 0x40416182a31029 0x27f610b81f50f7a)) (q (w 0xa0c12e8a610431 0x2a82520c62b0cfe 0x19140ff4a45861e 0x2bca322c23305da) (w 0xd4c33f4a5594c2 0x298410d4a65869e 0x19fc0c9808104ce 0x6741ba830b02ae))) (q (q (w 0x1d5a185c62b14ca 0x7fa1bac7651222 0x194c10b837706a6 0xbe2541c2a5057a) (w 0x2964550c5651576 0x83c13d865302ee 0x12541bb83790762 0xafc160899914ca)) (q (w 0x36c319862b03a6 0x24bc36f86fb014e 0x2b924ccc0d9008a 0xaf41bf4aa58762) (w 0x298428b81a70afa 0xbe2553c21d042e 0x194c5328309054a 0x11842318aa70502)))) (q (q (q (w 0x2a3a564c6330c56 0xb0c18983090ca6 0x12541e783cd12ee 0x2a9452c86331592) (w 0x1b7c06c84011332 0x29c02280db125e 0xddc4d186529333 0xb0a547ca650a9e)) (q (w 0xe8454781d31506 0xc5c26b848d076e 0x1bc4319862b1332 0x36c3148673125e) (w 0x15424ccc0a7008a 0x1bb432383170626 0x106c4cc81d90dd2 0x1546022892f0de2))) (q (q (w 0x8cc10781771541 0x299434e837706f2 0x18ac0e982bf0582 0xc24419469d814e) (w 0x25dc16188338626 0xf241e58a590d3a 0x29c06d898f0762 0x1a76022892f0df6)) (q (w 0xa945418653154d 0x76441982c30aea 0x10042a8841d0d3a 0x36c31486730c66) (w 0x64a2a8c0a7008a 0x64a34ec26504ce 0x1a7410b826104be 0x20cc1ae8a5c9067)))))) (q (q (q (q (q (w 0x1a5c0bf826e92ef 0x18ec10d8a610102 0x6f40c949998c52 0x986141826104be) (w 0x1dc330867f1332 0xa2a4ccc62b0c86 0x1a5c10a83f7012a 0x8cc0a682f902fe)) (q (w 0x15f428b85151332 0x125403b846108c6 0x18ec315868b0c86 0x1145528a590c52) (w 0x9bc0bf8098829b 0x20610d8a610102 0x53c2be851504c2 0x196c36989310cfe))) (q (q (w 0x986022862b0cc2 0x6140bb89a50435 0x1142be82f90a2e 0x6f40be809684df) (w 0x64c04d8086812f 0xbdc28e8211012e 0x1984324826f0ae2 0x8cc0228a590c56)) (q (w 0x298428b821a8137 0x62417980990afa 0x29642b2809b02fe 0x2b7204dc233008a) (w 0x5dc17c417d8466 0x61417c417782fe 0xa2c0bb80950312 0x83c10a817d0ae2)))) (q (q (q (w 0x25613082330136 0x5341d983cf0786 0x1b3c0e982bf0582 0x2964315868b0df6) (w 0x29c02286df154a 0x24c452082168137 0x5de2a6824e829b 0x22c0bb408f811e)) (q (w 0x874530808f0326 0xa0c0de89768117 0x8bc1ae808b011f 0x1a8415282bd029a) (w 0x296431586610c92 0xa0c17381928117 0x298410b8093011a 0xb0c2be86c30a2e))) (q (q (w 0x125423084630116 0x22e5528a590c56 0x53c0a6808f049d 0x192435082a5057a) (w 0x23e31586610cb6 0x90c2be8517042d 0x64a0bbc3270da6 0x85c046c093011a)) (q (w 0x15f4361851714c2 0x24e17682e705d6 0xf3404782c302ee 0x26c04583b3079e) (w 0x1bc436f8aa514b2 0x114053862b0d36 0x84404b869c8117 0x20631586610102))))) (q (q (q (q (w 0xa0c12f81bd0db9 0x17240a7867f0102 0x74c15f80770afa 0x18ac330865b0c86) (w 0x65c4f94077814e 0xa0c10b81ff0d3a 0x404315865b029e 0x19cc5798a6100b2)) (q (w 0x100421980450c52 0x1b1403b8a450f7a 0x278c1ee83e70742 0x304045848d08fa) (w 0x36c319862b125e 0x10cc2a88045014e 0x1de06c87bd0802 0xafc16085ef0129))) (q (q (w 0x18ac34586fb03a6 0x206053804514b2 0x1a6c0a6831f02ed 0x23c16180930c56) (w 0xf241e58a590102 0x263c1d883b30782 0x36c4978077083a 0x10cc2a880a7008a)) (q (w 0x1de06c87bd0802 0x1bb452c85e51549 0x36420d86e9068a 0x20649786df01b6) (w 0x85c4fe8ac703fd 0x1a6c5798a610506 0x19cc2a8878503b2 0x36406d862b0c52)))) (q (q (q (w 0x10cc02280b100ee 0x2adc21187bd014e 0x91c4fe408b8802 0x7642eb814d049a) (w 0x2c403b80db0f0a 0x1ef40538433008a 0x23e2008ab70846 0x27f415e85e10af9)) (q (w 0x2984494828309ea 0x7640478af30116 0x19cc040841d0f0a 0x1dc06d862b0c52) (w 0x29c21980450162 0x100455b84230f7a 0x8640468a608103 0x191417382eb108e))) (q (q (w 0x76404082a50586 0x36c314867300ee 0x108c05380b1156e 0x1ef42008433008a) (w 0x2994400865280ef 0x674319862b0616 0xa0418c837e8103 0x2b440ce80810117)) (q (w 0x10042198045014e 0x5643ab40818f7a 0x2adc040801f083a 0x1dc20084230162) (w 0x9b40cd81928103 0x86c4808a6104d6 0xed40a58a591262 0xdd2046c62b0cfe))))))) (q (q (q (q (q (q (w 0x2c43de87850202 0x263a03bc08100ee 0x20620f8421078e 0x233a047c3c90bdd) (w 0x124420084d70b8e 0xdbc27686d08127 0x138435386ad0612 0xf741f38393058a)) (q (w 0x174400182a70f72 0x1ef4200843302c6 0x25620d848108ee 0x25e4c781271515) (w 0xbb42be86930d89 0x1abc0e9869f064e 0xe4c16282c70d62 0x21f204dc003054e))) (q (q (w 0xb1c10c82a504ba 0x49c04b81d7067a 0x106c04a809b131e 0x10042198045109a) (w 0x25624084770f7a 0x25e31581ab15d1 0x10cc02280a701b6 0x25421087bd0802)) (q (w 0x20cc0ff409b8802 0xa9415f814f042e 0xbdc179819282b3 0x5660ac857d0da6) (w 0x7fc15f82330da1 0x6a4530821b043a 0x196c003815902fe 0x29c31486730c56)))) (q (q (q (w 0x1ee41f383e90d8a 0x10cc02280a70c66 0xafc1418a54800f 0x18a4339862b054a) (w 0x64c0d4828a82b3 0xbdc17982310466 0x1a2c0ac857d0da6 0x29c31986c50c56)) (q (w 0x27c43dc83e9000e 0x108406d892f0136 0x1144268477012a 0x1e3de84010866) (w 0x36c4c783c109b5 0x1c20f841d014e 0x1ef42008433008a 0x1e55b80b100ee))) (q (q (w 0x24bc1ee83c11485 0x107c20e84db01b6 0x10cc02280070906 0x1e03b84010f7a) (w 0x5943b186010ec1 0x4c00e821903ea 0x2c455b87bd15a2 0x52403b84850906)) (q (w 0xf0426e4095800e 0x7c053898f033e 0x10cc00f8ad1008a 0x2adc20087bd083a) (w 0x254003814900ee 0x10cc00f8ace800f 0x25620087bd083a 0xa9c31a86f1093d))))) (q (q (q (q (w 0xb1c2408483071e 0x26e0ec841f0842 0x10042198045012d 0x2c431840978f7a) (w 0x26c06d80cb012e 0x1dc21987bd008a 0x135a04bc0070802 0x28140a683b7061e)) (q (w 0x24a426d854b07ba 0x1ae404b84830f82 0x26c06d892f0196 0x7643de8433008a) (w 0x1c03b8ab70802 0x11423d8980812f 0x25fc10c84eb04ba 0x4c00e81db1552))) (q (q (w 0x2adc240848515a2 0x25c0a4800700ee 0x26e20084330f7a 0x23403a8a8702d5) (w 0x2b640a5857d0b9e 0xedc1fc84eb15b6 0x67c26e83dd140a 0x18d436786b90c66)) (q (w 0xe3403b80b1008a 0x26c20e838f15a2 0x2adc2008433000e 0x25c0a487bd014e) (w 0xe3c0498a6680eb 0x1f0420e809509b6 0x10cc02280750906 0x2adc20087bd014e)))) (q (q (q (w 0x25c0a4800700ee 0x1d63008782800f 0x1edc30b84b30f4d 0x2bf203bc00700ea) (w 0x2360878437007a 0x130c25e83b7125e 0x131400340938802 0x186c3d3407780ee)) (q (w 0x26e4fb87aa812f 0x2c630286030ed5 0x25e05880970ee9 0xe3c4fc82a70c69) (w 0x107c21086e7058e 0x2c620084c303b2 0x18d40a4c4c3076d 0x130c56b414b854e))) (q (q (w 0x52c162847f086e 0x107c2468483122e 0x52e200842108ca 0xe4c35786ef1441) (w 0x2340e985750576 0xe4c35786c482b3 0x10dc1f580430a42 0x178c23f88390afa)) (q (w 0x245c0a58159058a 0x119420f848d0906 0x146a0a5c4010842 0xa9418f825d10fa) (w 0xb2410c821d0af2 0x40eb8017058e 0x1084232848d0296 0x24a0a5c401083e)))))) (w 0x15d420d85ed0792 0xacc2bf057a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,50779349004306307181355049),(12,8412530502476195242009),(17,468396903785209861),(18,544758906216522944908151144581),(19,9187271275161513533573),(20,1026915284316102793),(31,68725181653069),(40,13825794191),(58,2089084),(59,50779459761337440662102057),(64,30226281806164425760096260),(65,563007134804353069),(69,292758717542432797),(70,3837314625581896466439),(71,563000536124137532),(72,4021840617514677665836),(73,2109605833684510811756171631034389),(74,232760535889618931535023636501),(75,139096677417024),(77,1026889990984695872),(88,2109620691382907703057420254347270),(102,1823973793681547270),(137,7969961830870668173448),(146,50779349004302458756079641),(147,3689691126247949672454),(149,53332153114649),(164,1837520880809992268),(165,2535558722211280925690219993571348),(166,17282053177007426723718187985863229444),(172,20771297039972995024902216291790954517),(173,140203236565190),(176,15101075580),(182,37782510801541033137176588),(195,7084108205846123741208),(197,4095636594410358423596),(199,25691813696313195137073177),(200,423372451980943379),(202,8117535783463230546077),(208,13745371881480),(214,562985690770677785),(215,436900846605934617),(247,604186074354943536044875022504),(253,4464575992130506661895),(254,1324083581899038729),(265,1148555359436914878),(282,563003286043754525),(292,9334921779597931872280),(296,105015844151461),(298,9076843046387410583687),(300,125355601207437),(314,135252078354582),(319,4362461201),(326,106115355779241),(329,12953534641),(334,7674624745369370738828),(341,1842004136921817106),(343,1031427681311695017),(358,103366241058964),(363,135252682383510),(365,12752044182),(369,846776247090651269),(392,68725651234845),(401,314465183056003779485535461394),(404,106113073659928),(405,106115557138606),(406,106115557081245),(407,103915996954781),(409,76473561164703735578198173),(418,3837386693623106936873),(419,1135012671898681519),(421,1135011022027219100),(461,130306356584580),(468,8302007728900203028615),(475,224306412503116),(490,9002984002601856114836),(491,572025879535558743),(497,35737349513248),(506,563003284902903825),(514,563003286044188704),(517,3320765255821773955076),(520,1026939476591943827),(521,1148538315999994054),(524,108312969494662),(531,990910679573102740),(533,292768063391268881),(534,1022438075987951764),(535,50583374045204),(541,9076798003793396162695),(542,67103352950413652806238343),(543,122060287959187),(545,53332152991769),(546,9003024538847128756372),(551,136904567349401),(559,69825297129531),(562,52232909922324),(565,1008928926910300366),(566,1121517267924459668),(568,2039934),(580,122604070346814),(583,1581180),(587,19647221428669554555518988),(588,123709890871453),(596,563003285842878496),(605,15053115190025522962517),(617,1044931881915850887),(619,68725584339004),(642,572025876515348512),(645,1062977070777794724),(647,1071984270166614182),(661,1071984270166769830),(682,9003056068993060806852),(683,9003056068993060610221),(684,9335097462319832473764),(707,84122774159492),(714,47833118089224),(742,69825297096763),(745,9408969986663605567636),(747,544994935452770340),(748,74357940935341591244529842),(749,563007134804648013),(766,9408965512754617893036),(786,213856219611140),(787,47833118089236),(788,216055242866692),(789,218254266122244),(790,69825498677280),(791,213858904293420),(793,222652312633348),(794,224851335888900),(795,959366236768223379),(798,3252489),(799,7084238843221471821852),(800,1010197459030734808591603654679),(803,468429892825489444),(805,8412724170455587283040),(806,3318031),(807,475415222032777015772987162652),(809,1819489987478298665),(810,3252501),(812,3318037),(814,117110136283270),(815,3350811),(817,3350817),(819,3219749),(820,3252517),(821,3285285),(823,477891102111347776324932894748),(824,572024229395554336),(826,3252519),(828,3350823),(829,216057927548972),(830,58336795791047550911119412),(831,217707194990636),(832,1819486138784964626),(833,222105241501740),(834,224854020571180),(838,68723839295520),(839,626471413061253009550160543838),(840,213861052039244),(842,220458121805900),(844,564567155512712779746717704340),(847,3350845),(849,571992890025566240),(850,136901815607429),(852,1108013067185963183),(853,37782953708079925550268453),(855,3318085),(858,3252551),(859,170157800757758147670517743929882518585372),(861,222657145061452),(862,14647120165776485146642),(863,217709342736460),(864,218259904036963),(866,222108194734179),(867,12953575596),(868,4612172464368527114300),(869,117110941851805),(870,3318097),(875,68726725025851),(876,544992186538844167),(880,127006345101462),(881,9408947493957323702462),(882,1107991623152009366),(886,3837377668281373466665),(889,1134992872366907445),(891,125352446599209),(894,18135842856281024290144260),(895,5111776360371108715396042048372884),(896,140199679328406),(897,69823350931488),(898,117108257235078),(899,69823350874141),(934,139654956302432),(937,9224480056518695886995),(940,689132662241525788),(983,468400752277233669),(989,69827377741886),(990,51682885672982),(991,6383316631413488566420),(992,68726255427661),(993,69825297276990),(994,134702322122872),(995,382838957232504857),(996,8523595835),(997,66498963746517840032841861),(998,815235655194001542),(999,99516071190662),(1000,69827377725500),(1001,119307280253024),(1002,8302025742199402438809),(1003,201766424133708),(1004,119307280056404),(1005,119307280056406),(1006,118210252128406),(1007,572017632124526614),(1008,9261116804849248575636),(1009,134153036538004),(1010,135802303979668),(1011,127006345150630),(1012,117108257234996),(1013,84122639433780),(1014,136905573990569),(1015,3320765255823988736044),(1016,16712114228),(1017,1098981675319402643),(1018,1098995419684708499),(1019,846776247359185044),(1020,125906229502109),(1021,140200484683926),(1022,140200686010518),(1023,104464947265671),(1025,105007722922016),(1026,139100368904340),(1027,104465350074518),(1028,17114325164),(1029,725165861937872960),(1030,47834460618772),(1031,68010047053911997807755400),(1032,69825498669118),(1033,972895727280791687),(1034,140199679279254),(1035,69824827367446),(1036,118209446723734),(1037,84122774061188),(1038,10268893316),(1039,572025878662783005),(1040,707149264137011332),(1041,86321931657350),(1042,7969714102104837128325),(1043,562979093835186205),(1044,83023128215684),(1045,53332622934081),(1046,4095636601008770613294),(1047,69823350833184),(1048,69825498456112),(1050,2140029502323630850052),(1051,139100905971886),(1052,3689754181594427990020),(1053,554002134774620196),(1054,136901345706132),(1055,572010484829143110),(1056,3763397025106856566790),(1057,1013416031111069748),(1058,99516339626118),(1059,3837377660034230853670),(1060,1148522370128224406),(1061,139100368904325),(1063,4612122914324849532953),(1064,572025878327337013),(1065,4685909894469454929945),(1066,140204578291884),(1067,562985691106377760),(1068,69827377872990),(1069,38387896237737305700835372),(1070,563017029805252677),(1071,222657480679500),(1072,134153036538020),(1073,1148541610239164440),(1074,2039872),(1075,1099004215777730733),(1076,563009333223923732),(1077,140199880605846),(1078,7084401004151520624668),(1079,68725651431484),(1080,563003285440069692),(1081,9335151507164830122148),(1082,1098981675319574661),(1083,1098977826827509908),(1084,2089311044680134223620899460161575),(1085,864776896871931929),(1087,869299193499615293),(1088,436900846605959197),(1089,563003286043729945),(1090,81915763957782),(1091,8560320698775009263749),(1092,572010485164728352),(1093,238708374114467845),(1094,117661570228391),(1095,62870636653085369849487502),(1096,68725651243059),(1097,563000534983155732),(1098,135252682129459),(1099,136904768676053),(1100,105011884302433),(1101,1121530463204860057),(1102,382841706011574301),(1103,53332622934045),(1104,999917878962200729),(1105,53332488675393),(1106,53199193175658590463164552),(1107,9298023808193998979227),(1108,292766963879641105),(1109,7084252354570109820981),(1110,69825498677313),(1111,572025878663045185),(1112,623995531359238162279860240532),(1113,53332488675353),(1114,990910679572062229),(1115,69827176357953),(1116,563017029335351325),(1117,117110136447109),(1118,562997787881611284),(1119,136901815607460),(1120,562996688168656916),(1121,2878034374362090676251),(1122,139650863194285),(1123,117657945956485),(1124,1139510222869659781),(1125,118761685827731),(1126,118207634522244),(1128,572025877857533981),(1129,1787975784061992985),(1130,135253286338695),(1131,1098981675319353478),(1132,38387490413869084560539692),(1133,972869339471618183),(1134,73752444805181622010978437),(1135,74357424264355398253084825),(1136,9076838540034976899143),(1137,105011884302430),(1138,50583642480708),(1139,1121531562716602584),(1140,127006345150639),(1141,140200686010534),(1142,9076843046387409870919),(1143,126451958226985),(1144,8302003195060381991048),(1145,69827377684542),(1146,69824827531286),(1147,124807187701924),(1148,127005539614855),(1149,1144019871287713966),(1150,1031423832416747653),(1151,1139548706582134934),(1153,127006345175190),(1154,76775866442597092035838100),(1155,572025877857574941),(1156,135251876954175),(1157,140199880654998),(1158,906210194384828244073138995238),(1159,69827377684545),(1160,140200686035094),(1161,609140252142192199291855085715),(1162,136901949825159),(1163,562996688168853533),(1164,73752444949314401467441285),(1165,69827377872958),(1166,138548934615101),(1167,136901949825174),(1168,69827377766429),(1169,92919940923524),(1170,2039932),(1171,564567155771003225575670390932),(1173,69826371108929),(1174,66498484090639526938181777),(1175,1842018980395655174),(1176,31131979875570177766735876),(1177,869298093987987519),(1178,144131132672245765),(1179,53332488708128),(1180,959366238379032733),(1181,572010485097603104),(1182,53332622934041),(1183,562985690770808864),(1184,46731391868947),(1185,65289853454952273038524448),(1186,4501496501875354673202),(1187,3837386693622905561120),(1188,3837386691975785865248),(1189,25389360799403214108672004),(1190,269901155104287026273338302525),(1191,126455112474729),(1192,15053115172981817532478),(1193,22542136057863),(1194,117268165960611931365933084),(1195,468430992672694351),(1196,1107989973884592297),(1197,68725651284027),(1198,14429642884),(1199,69827176046639),(1200,69825296998447),(1201,563017029805056045),(1202,563017030878896181),(1203,436900846606229533),(1204,405368501919383568),(1205,9002857884217955819673),(1206,9187451443338951557268),(1207,121504558719036),(1208,40878426359450087458638480498427609236),(1209,200664764760108),(1210,9076770959651415163015),(1212,7969808679346279424133),(1213,37480722140567033904218156),(1214,126458804101254),(1215,3984965149810598518789),(1217,3099395315889445421062),(1218,74357424381469331744276614),(1219,2072702),(1220,2576173057811192995662985037332508),(1221,972865490711117959),(1222,468430992873758767),(1224,468430990793400358),(1225,959370086871089300),(1226,1139516820744937641),(1227,7121298993149721706653),(1229,1031423831812808851),(1230,869294245563105428),(1231,2535548816574977482903601574953004),(1232,53332153073729),(1233,68726724984891),(1235,139101174407316),(1236,9003074085041173471396),(1237,486445941273698372),(1238,9076770979996407218326),(1239,9076834016644946051240),(1240,139101174407332),(1241,3837377684775725842509),(1242,1031423832416821381),(1243,972895731307823239),(1244,563000535318634528),(1245,9187469459386929922181),(1246,30831187487404843432730630),(1247,4685909891720541642781),(1248,53332488675357),(1249,9076770979996205965462),(1250,1121518367436087446),(1251,6235720156976914792593),(1252,53332622811168),(1253,53330676531248),(1254,1121518367436087431),(1255,9076770979996205637767),(1256,14314894102872073764880),(1257,968373436022988947),(1258,9003002018649833898131),(1259,1062977070777794597),(1260,436884902144081949),(1261,69825498456124),(1262,9076798003793396162710),(1263,136904768790744),(1264,8302007697010741919892),(1265,1783494178157273166),(1266,968378385436033174),(1267,140200685912214),(1268,127005539770518),(1269,959366238378950809),(1270,626473226745202394264494555204),(1271,125906229469332),(1272,1837521980522930254),(1274,4612122903329531928601),(1277,1121513417351659677),(1279,51682885672985),(1280,614085967227608350223638904980),(1281,1013431976379072665),(1282,1468229559052197894),(1283,563003286044188737),(1284,1031423832416788613),(1285,105007723020320),(1286,1107991623152033961),(1287,563003286044024861),(1288,1148541614467629209),(1289,106114617516182),(1290,69824827367449),(1291,572025876515299353),(1292,69825498619933),(1293,184665178586120209),(1294,9335097462319832539309),(1295,563003285574426644),(1297,761196308224704647),(1298,53332622835737),(1299,4685909891720273322016),(1300,8523251537251001966679),(1301,436884902009765913),(1302,106114013470870),(1303,7969862725840342794376),(1304,544996034964398118),(1305,3837386660635610390535),(1306,75566940623003356736667826),(1307,47833453633555),(1308,99516071207061),(1309,761192459464155268),(1310,423386199231766547),(1311,255042852133805447216663412740),(1312,17281140446292341691412265411371122692),(1314,68723436593188),(1315,15717068780756244143063044),(1316,722988418703555085364703068164),(1317,8301994206003068993669),(1318,572025878662840349),(1319,139652338819167),(1320,85771571437601),(1321,2140056527769685770244),(1323,50033618206745),(1324,3763487110841554223108),(1325,222853690697250030531020988462),(1327,9076870068535265902742),(1329,247606143699950350403966746630),(1330,217707664891948),(1332,118211661512857),(1333,1787942797505085444),(1334,15717068780757343856017412),(1335,1648378493358686257),(1336,9076870067985376362662),(1337,3763541157889266212870),(1338,1108003717779865753),(1339,972865490711109768),(1340,972895727750684808),(1341,7969952794534355206277),(1342,69827377856604),(1343,549493036447842323),(1344,69823350833177),(1346,135252682383526),(1347,468429893160902701),(1348,436884902143983641),(1350,68726725238869),(1352,35738154827793),(1353,126457663250599),(1354,414377900465627161),(1355,69827377856572),(1356,572025878662881333),(1357,2576175538225075449395465706487852),(1358,7969952812676565639318),(1359,454896551270432809),(1361,572024229798355023),(1362,12839492374438441771036),(1364,3837377684775725506565),(1365,3837377684774584492037),(1366,572025879535263803),(1367,68726725271643),(1368,1842020078028251140),(1369,1819524072808636460),(1370,563017029469773901),(1371,6198651001501764984857),(1372,5030592243528567699611490844876950),(1373,554003234286264358),(1374,33551012273072582468943916),(1375,53332622876701),(1376,240187571441019951737509085201),(1377,125906699329684),(1378,572025878663045180),(1381,98531291680769657035685929),(1385,292768063861006357),(1391,572025878461669447),(1392,572025877991931983),(1393,37480242601799905253621788),(1395,98531217857769513719308294),(1397,563017030409093165),(1401,88859885123832280323784710),(1402,123158255353952),(1403,240188478356786131135161884676),(1408,563017030409134125),(1411,310765968152494085),(1412,1098984424098472084),(1414,6198790622437203173461),(1415,801732003204415590),(1421,139100368904345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749861,get4 s2749861 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749861 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10740b1c48d0125 0x52c20082bf02b2 0x17bc1e4854e82b3 0x13bc2b38a7082cb) (w 0xb042f7416b8b6a 0x99c0c0809882ef 0xe9410b8065086e 0x1a0c0a68a4115e6)) (q (w 0x5dc161830f063e 0x19cc31286390c66 0xf041e483cb0c52 0x1ac435c83930762) (w 0x56406580db125e 0x2660a5841b0802 0x1abc377854f0bdd 0x74c20d80db0726))) (q (q (w 0x23c200808d0582 0x106c04c808d0582 0x1c03b814b0802 0x24bc0a4408f956e) (w 0x123413d899e8133 0xddc0c1837e8293 0x130c0a4c149029b 0x97c0de818c82ef)) (q (w 0x17243f7814f04fa 0x10410d86c10afa 0x10dc01e80470746 0xedc331865f021e) (w 0x1174241840113c6 0x2640bb84c3091a 0x12340b181d30582 0x564047841d08ba)))) (q (q (q (w 0x1c55b814b0196 0x1062008077122e 0x176c04680930161 0x1c200804103b2) (w 0x130c4f1404180ee 0x1dd440e8814808f 0x207433e40778e3a 0x131403bc0770652)) (q (w 0x1b6c24a8167033a 0x12cc10c81f50d2a 0x6c34082f505d2 0x440018021002e) (w 0x1aec34886a70726 0x10841e384650546 0x2adc2618401083e 0x2ca001c041000e))) (q (q (w 0x125a047c147021a 0x7e414086531186 0x6c5798219043a 0x23c31a8021002e) (w 0xedc5718677033a 0x1d3200dc3c70d76 0x130c00d40938c02 0x108400384650006)) (q (w 0x19b200dc401083e 0x10c52483930d5e 0x41f284370072 0x1d8204cc0011072) (w 0x7d403b8097055a 0x4401080170432 0x2b8c262808f0c6a 0xf1c04c801b076e))))) (q (q (q (q (w 0xc2108465083e 0x100455b80070082 0x1c25980070986 0x6e40e890a8007) (w 0x16ac15688fd10ee 0x1cb43d487b700ef 0x7c41c408f8ec2 0x23a04bc4bd0986)) (q (w 0x2adc26280c1130e 0xe0018041000e 0x1a047c20d0bba 0x292204cc20d0966) (w 0x10e21b80430072 0x2c60ab815d0319 0x1a4433583e50085 0x406e86510cae))) (q (q (w 0x26d440e4043800a 0x1c7439a82ad0c9e 0x20743fd40b38eda 0xab42d58a091162) (w 0x51e38e876d0eea 0x51c0a5c60f0f09 0x83409280410eae 0x13140aa80c1011e)) (q (w 0x1d1a0a3c20d000e 0x73439e414f9612 0x2c2439e41578382 0x2cc2d5814f0c22) (w 0x210c3aa409b8136 0x51c262809b0eb6 0x8340038041024a 0x2ca0a3c0990182)))) (q (q (q (w 0x51c09284011182 0x1dcc10680410eaa 0x83400384c5011e 0x51c50f8af5011f) (w 0x53e51c866e8167 0x26c0a786110e5d 0x49405988bd1086 0x287c047820d0082)) (q (w 0x13141068003028e 0x25a047c20d000e 0xc7420e85ef0792 0x83400384010922) (w 0x43c536409b811e 0x304561877c8167 0xf242f783070eae 0x10740208007012e))) (q (q (w 0x53204bc401041a 0x1b120a3c1490502 0x7842be82170a2e 0xc3418d85e30ca6) (w 0x278c35d8669028e 0x29b4055843707ca 0x4940208401148e 0x834003845d011e)) (q (w 0x130c35b4147891a 0x1ebc0a4c27b0502 0x11742468043028e 0x1040038401012e) (w 0x264047820d024a 0x130c41c40438136 0x123400384650842 0x8342008043083e)))))) (q (q (q (q (q (w 0x5c0a4821c812f 0x108445e8a1f0042 0x23c021841f091a 0x25c200820d000e) (w 0x10da001c20d0006 0x2b2a01cc21b0072 0x43c058843704be 0x1ad4315808503f6)) (q (w 0x15f2021c6bf0fde 0x13f427a808d14a6 0x17ba042c467155e 0x2340ea84fd0086) (w 0x130c18886bf0c56 0x8340038041010a 0xc2ed80d70192 0x10e1888401083a))) (q (q (w 0x85a042ca870649 0x21e43f7808f931a 0x23e43c808e812f 0x10dc1f2809714e5) (w 0x13f42a5808d14da 0x135c2f585ef0b92 0x8340928041000e 0x100420e838f0bb6)) (q (w 0x172404240978006 0x2ac53984eb0afa 0x1a7c21b80dd000a 0x1afc1db80b30caa) (w 0x15f40558a468137 0x2abc27e84f5011a 0x130c04d40b188ce 0x10409280970162)))) (q (q (q (w 0x176c021820d000e 0xc200841d071e 0x29ca021c401083e 0x14055857d09d6) (w 0x2cc32a843701ba 0x130c2ef845d0d7e 0x2bcc42f86768137 0x4c00e8aa909d6)) (q (w 0x1004364809b0002 0xc248848d000e 0x106c10681250082 0xf94539409b8086) (w 0x100400280a7086e 0x13ac246800708ba 0x10c20d85e509fe 0x1a42059c003041a))) (q (q (w 0x2cc06e86510986 0x117404d85e512fe 0xc248848d000e 0x10c10681250082) (w 0x9a4132891a8137 0x2ce2e2895f042e 0x7455484eb15e5 0x606e80010026)) (q (w 0x15f4154808f0d05 0x13ac28085df0a96 0x51e2ef8944811f 0x1d920a4c62f12a9) (w 0x53e3c2814d8c1e 0x10dc2f484fd011d 0x15f415480af010a 0x2ab4341408589d6))))) (q (q (q (q (w 0x7fc10b808314de 0x15f42f484f90166 0x29cc21b80af028e 0x1be42e28005010a) (w 0xba415540838d76 0x13e427e857d0bd2 0x1a7c0418635011a 0x13042e284bb0cf2)) (q (w 0x26c210838f029e 0x10c22e8491091a 0x83402080070802 0x19410d40438006) (w 0x1fbc31e865304fe 0x29cc43c86bf0d76 0x29c21b83e500cb 0x7dc01c4083800a))) (q (q (w 0x1a44317865307ca 0x37452386510cb2 0xe3c18d80b10106 0x10bc20e895b012e) (w 0x10400381250802 0xe610680030bb6 0x75427e86d700c9 0x43421b8a73011e)) (q (w 0x130c002845d0d76 0x176c00381250802 0xe3c0218039041a 0x1b5c32940658006) (w 0x23421b84fd1596 0x1ad4315810f03f6 0x19426186bf0d76 0xc2ed8401071e)))) (q (q (q (w 0x1c021803908ba 0x1aac27f4065841a 0x1aec53984eb011e 0x29c055843707ca) (w 0x2002c45d000a 0x1402386550cea 0x10420080650842 0xe400185db024a)) (q (w 0x610680070086 0x2b4c10b82650cfd 0x152c0468a410c56 0x17bc06480d709fa) (w 0xc7418888bd083a 0x49420080010922 0x610680430006 0x1e0a001c5750bd1))) (q (q (w 0x131404c80930002 0x1d6a000c20d000e 0x43a540058c22 0x256c4dc8682800f) (w 0x10627e81de8073 0xe41bf825f06f1 0x10e18b85ee8073 0x4b431a803d086d)) (q (w 0x10040dc80c71562 0x1962ba82c2808f 0xb0c531824106ed 0xc2418986828107) (w 0x12cc306877a810b 0x3543ad408f8f0a 0x1942f540938e4a 0x15042a9850a812f))))))) (q (q (q (q (q (q (w 0x26e27585028133 0x4a2023c0d3008d 0xc341bc40ab8332 0x78c0f2801a815f) (w 0x2ce3fc86988163 0xcfc436880912b1 0x1fda063c5b9055a 0x3261b38809065e)) (q (w 0x80419782e3001d 0x32416b82dd0222 0x288c07785b9055a 0x2052069c0ef0386) (w 0x34c39b40dd8406 0x43e301878281a7 0x1ffa092c05b0259 0xa6411e4159822a))) (q (q (w 0x18443b2415d8522 0x1d44302874882c7 0x16ac0f3886082cf 0x5f608087bc82ef) (w 0x5fe4ff83290e39 0x2c1c21041819056 0x11e20080471562 0x27c20c1c6010e59)) (q (w 0x6e402384e107ba 0x5fc3de84330306 0x23c20081810906 0x5fe14a8996808f) (w 0x2520c0ca0509c1 0x100420f84df0366 0x137c0cb8a008307 0x10c420b842f0182)))) (q (q (q (w 0x21220c2c4d50b7e 0x4040c241899012 0x7040bf41858f7a 0x18143a283630312) (w 0x40b387bd0202 0x59c300877282cf 0x11c0c28483090a 0x1b3c1fc4167811e)) (q (w 0x6ec49783c107ba 0x10bc26d841d0306 0x1004219804509be 0x32416b417f8f7a) (w 0x1e0a0c1c5b901de 0x23c0b3817f0906 0x11e30080470242 0x23ac10080b11339))) (q (q (w 0x404488876482cf 0x143aa417f8f7a 0x16047804702fe 0x2520bfc1090e49) (w 0x64e21787bd0212 0x1ca40ce898d06f5 0x19fc067831d0e4e 0x27a411f8193069a)) (q (w 0xab40c489ef05ae 0x2c34002895b0b72 0x10cc022862b0182 0x100420e801f014e) (w 0x23c3de8101085e 0x64c06788628313 0x1ef4217817f0312 0x1ef20c4c047011e))))) (q (q (q (q (w 0x424396417f82fe 0x66642287188327 0x80c08487190192 0x16e415682d705c2) (w 0x1ef40808b0d0922 0x6f43018192837b 0x23c0c4817f0f7a 0x27fc38d417f808e)) (q (w 0x5fe047817f0313 0xe20c9c5c708d1 0x29c06b8633033a 0x254200841f063a) (w 0x10cc0228121083e 0x1cf201cc7bd0802 0x2ca04ac74f0306 0x1cc448580ef0386))) (q (q (w 0x372069c00101a6 0x40406940d7855a 0x404a849108ea 0xe424887bd0202) (w 0xd0416740398eae 0x169c156890b0162 0x1d3c3d287bd0202 0x1401c810f0002)) (q (w 0x1d5c0bf808f008e 0x17a427e8080800b 0x10842ba82a70042 0xe620082c50592) (w 0x1a0a023c0470ef5 0x88a040ca630612 0x27fc38f40958096 0x27a2069c08f0163)))) (q (q (q (w 0x58c02340dd856a 0xde41428a6482c7 0x1c220bfc1a706fe 0x1c2a0c1c1c30396) (w 0x1d2c0c1c183138e 0x18ac060810102fe 0xc5c01c80cb01b6 0x1140008401122e)) (q (w 0x9fc042817e8073 0x10cc01c810e810b 0x58c04787bd0802 0x16002804701a6) (w 0x1e1201cc4830309 0xab44f44005800a 0x23e2628004808f 0x34e38e82490e59))) (q (q (w 0x2c600284b10161 0x1e92087c2050fcd 0xcac3f24163934e 0x30416d82d70402) (w 0x1ef408087bb069a 0x269c3a2417f800a 0x3044ff80d2837b 0x34e003808f02fe)) (q (w 0x51c2be85150d89 0x17d42e689a305de 0x145453941478b8a 0x11408683230afa) (w 0x100421985f507ce 0x10bc3de848d08fa 0x1cb20bfc0050b8a 0x2c44ff87250c36)))))) (q (q (q (q (q (w 0x2c604780d302fe 0x23c05889ff0e39 0x6f2058c08f0312 0x7040c28039090a) (w 0x4043f282d681a7 0x234447a834d060e 0x34c0ab81630f76 0x121439b40d3839a)) (q (w 0x5620abc1c1030a 0x3c3d289950d8e 0x3cc0bf815702c7 0x73406980c101c6) (w 0x23c0588007000a 0x2ae430c874481a7 0xe43de84850202 0x10c420b84d5030a))) (q (q (w 0x8841c440398b7e 0x234439b4157859a 0x4ec0ab8307066e 0x1eec3de834d0202) (w 0x2c404780d3000a 0x206c3724157800e 0x78c3f282ad1446 0x1e920c4c2cd03ca)) (q (w 0x55c0c483390c42 0x2c404780d30072 0xe40b14157800e 0x38c079817f02c2) (w 0x1c06981570182 0x1d5c3b2808f0162 0x2c62dd82748073 0x34e3d488050e7d)))) (q (q (q (w 0x158a0abc06f001d 0x27bc3be416184d6 0x18d400f8aaa82c7 0xf9c0b189b3076e) (w 0xd5c2b885cb0bf6 0x10cc0228007116e 0x23c3de80a70802 0x254200fc0050072)) (q (w 0xe3c1ab810d0c6a 0x1004219804502c6 0x7c2178421078e 0xe404787bd0802) (w 0x1e0a003c007000a 0x243c3bd801f8c2e 0x26fc39b40a7800a 0xe400380ef014e))) (q (q (w 0x285438f4007800a 0x1d5c0028039000e 0xe612582c2800f 0x29e2fb8a6f06ed) (w 0x24e15c80930841 0x1020b1c95f06ed 0x17a4164824b0042 0x18ac4f14041862e)) (q (w 0x108420e80cb01b6 0x3840a880be82ff 0x8f42c6800f0e6e 0x6260ac880705be) (w 0x1d940c486210e49 0x15f431a82a30022 0x145411f8109021a 0x51c1d280410d06))))) (q (q (q (q (w 0x1aec1db86690d6a 0x106c23e89e30906 0x171455a8101069a 0xf9c0bf826b122e) (w 0x1004219804510b2 0x32c06d88348083 0x1f4420f89630b9a 0x2164022826b0082)) (q (w 0x17143dd87bd0866 0x1c00280010802 0x2140c14041811e 0x1e0c30d8764821b) (w 0x18cc315810d028f 0x36406d810d808a 0x108421980c10196 0x1c20087bd0202))) (q (q (w 0x1c420bfc041011e 0x1cf440581bf010a 0x18cc31586350c82 0x36406d80451402) (w 0x108421980c10196 0x10c420b87bd0202 0x1c00285bf0802 0x2020bfc17f011e)) (q (w 0x20c1d283130abe 0x15c42fd89511366 0x2a9445b83570aea 0x186c35986d50e3a) (w 0x18a431286330c6a 0x36406d80450e5a 0x108421980d50196 0x1400084010f7a)))) (q (q (q (w 0x5fc020808f000e 0x18d4320408189aa 0x10cc06580db008a 0x1420087bd0842) (w 0x24a041c08f000e 0x10040bf80830102 0xd5c4c44081800e 0x10cc26a83c70e0e)) (q (w 0x1c00281470802 0x20e0408041011e 0x17ea049c4e10f41 0x276a06acab311b2) (w 0x2b8c35d80d50626 0x172c45b40d5878e 0x3561d080d4828f 0xb6c1b782050125))) (q (q (w 0x17ec2ba834d058a 0x29cc1ee83e70bea 0x117c383814701aa 0x11408083c70836) (w 0x24c24787648127 0x1420087bd0866 0x204020808f000e 0x43421940058106)) (q (w 0x10404787bd0202 0x36c06c80cb0182 0x1c0028401083e 0x18ac31980848083) (w 0x6fc40580450e22 0x36c500873d0866 0x40406080cb01b2 0x105c3de842f030a)))))))) (q (q (q (q (q (q (q (w 0x100400385bf0862 0x106002808f0082 0x1c0028a950e3d 0x43a580410802) (w 0x1615686fe8003 0x1e3a180cf0e55 0xc12020c6130ec1 0x78c007823d0176)) (q (w 0x1f8c16682e30b02 0xb741008203065e 0x1ed42dc80c905ae 0xd9c3c24081855a) (w 0xb44197820105ba 0xab404085b30b42 0x235429440838002 0x70c22a813e810b))) (q (q (w 0x24e0418756811f 0xb7411182531011 0x43c040cb8b72 0x166c05e800e81ab) (w 0x81417f80d989e2 0x141a4891f122a 0xb442d989ef1162 0x79415685a110ee)) (q (w 0x36e30a8005907a 0x4361b580c101aa 0x1cba0a3c4b30f45 0x241440e8747019e) (w 0x794303817f8182 0x51c2d985a1107a 0xdac0608001021a 0x30426280930eae)))) (q (q (q (w 0x16840be8904821b 0xdac06080d50b66 0x1020a3c5f3021a 0x40a3875f121e) (w 0x177400287808083 0x1a002c0c10002 0x79406d87b50036 0x143e2887705a6)) (q (w 0xab41b580c10002 0x1d0c4b387a2800b 0xb7410280d88037 0x174c4858809122a) (w 0x20f443b81e502fe 0x1400d85b30b42 0x415689ef0106 0x24a002c36b0182))) (q (q (w 0x1d7a00dc0410182 0x259c3ad40938c12 0x1d8c00d87330126 0x40868041000a) (w 0x78c0be86e4800b 0xab419b82cd0fca 0x188444f87a28037 0x1ecc00d87430922)) (q (w 0x13140608771134e 0x21dc37289048037 0x16840be8041855a 0x304262801b0b66) (w 0x9340a4401b8be6 0x187c3aa409384d6 0x1a00dc01b0ebe 0x1ed4040877102ce))))) (q (q (q (q (w 0x1dd2040c2ad0182 0x31e0aa8337018e 0x242c067881d0e39 0xcaa06dc7750e6a) (w 0x31c06d810d941a 0x20f4168887703ca 0xab404085b30b42 0x182c3b140818182)) (q (w 0x6c040875f0eaa 0x1eca002c001000a 0x22f43e2401b9182 0x79440e82748103) (w 0x3bc4b5883d065e 0x31e2d085b3055a 0x6e406dc4831111 0x9cc04a811e828f))) (q (q (w 0xab4197820105ba 0x40447a40958b66 0x80c42280408293 0xab42f9814905c2) (w 0x59e06a85a10b66 0x25607382cb0129 0x24540bec8090f09 0x22fc0f1811f02ff)) (q (w 0x2560738431012a 0x2540c1c92305c1 0x59c04180e701f2 0x3542d982ad018e) (w 0x8143f080d88107 0x187439e40958402 0x31e4838719028e 0x1d144df861d0f49)))) (q (q (q (w 0x23fc2cd40c7818e 0x3fc0f184f10172 0x20dc35288bf02ee 0x80c02087cf018e) (w 0x524023827505c2 0x16cc15684170be6 0x31e04180d50b42 0xab443b817d05b9)) (q (w 0x16cc04a85b30b42 0xab42d082d113de 0x21dc0bf883d03ca 0x1f3204ac5a1055a) (w 0x2d406cc11f016a 0x10c406a80c7012a 0x2408a80fe823f 0x25408f8147816a))) (q (q (w 0x31c04180d5082e 0xb4441b88b0818f 0x5261b588c4823f 0x150c30484590b81) (w 0x1e0c45c873682cf 0x59c278859b0b86 0x105c07180b90292 0x16842d982ad0862)) (q (w 0x52401381828293 0xbec41b823d04a6 0x47c02383070596 0x168448f85b304ea) (w 0x3a013c2ad06d6 0x78c278823d1226 0x52635288bf02ee 0xb84101811f004e)))))) (q (q (q (q (q (w 0x31c023891f04ea 0x3542d985a10106 0x6a013c2ad06d6 0x51c06c401b934e) (w 0x10c420b80c7816a 0x43b887430036 0x1b1c40340d58802 0x3a06cc3350656)) (q (w 0x8f41018305016e 0x1b1c2c4880705b6 0x21d443081e30dca 0x6c06a80d90102) (w 0x420087710e86 0x23d404a401b855a 0x10c420b80c70202 0xab408640818036))) (q (q (w 0x20dc4608772812b 0x1cd408f81490802 0x9d448f80470b42 0x6c2d982e10406) (w 0x78c45f40b7855a 0x20405b80950dca 0x9c041801b0b66 0x163ab8005055a)) (q (w 0x142200dc56b0a4d 0x8f2013c5530a82 0x20dc15788f70ab2 0x206114822d04e2) (w 0xb32041c06f1475 0x20204ac0ef065e 0xcc1cd408183ce 0x20205bc50d0a12)))) (q (q (q (w 0x2064cd85410106 0x1d0a041c90f0f69 0xd540b140c7920e 0x3660dd83f881ab) (w 0x239a086c8d5001d 0xc1c49941498a86 0x59e4b9854e82c7 0x136a0bec62b14c9)) (q (w 0x23043a1417f95ce 0x61648787648307 0x134a0c4c3a3147d 0x2bda0acc1590706) (w 0x1004210841f071e 0x6e00d823c837b 0x286a0eac3390ead 0x2d417041b7836e))) (q (q (w 0x2ae06780aa83af 0x107c0bf892f0d71 0x168c439417f8802 0x7de15987e683b7) (w 0xef20fcc28d0455 0x18643b241fb8ad2 0x83e2dd8a5e83ff 0x8f210ac6130f01)) (q (w 0x16442ea82218d52 0x8ce29c89a88463 0x6d603181b5025d 0xb0a124c05d0259) (w 0x11cc0a9424f83a6 0x99622488a084c3 0xd12133c2ad1411 0x112408942698a66))))) (q (q (q (q (w 0x9e2d180268227 0x25ea136c5bb0d51 0x101c52b426f848e 0x9f62dc85fc84e3) (w 0x9fe2d383430fe5 0x1d02093c03d024d 0x17ea141c7a1137e 0x1b409e428591da)) (q (w 0x1ca406787408517 0x574100822a851b 0x169c3f18331106e 0xa5637b874a82bb) (w 0x10d402289bd02fd 0xf9c42d417f8802 0x1004258883f0d1e 0xaa62f885c303fe))) (q (q (w 0xaae2a985a313d9 0xa5610a82950001 0x287441b82310555 0x154c2d185070716) (w 0x8c6277826d0b76 0x8fc12b82a90ef5 0x107423a82330a22 0x168c27785070716)) (q (w 0x429782950aa6 0x8ce10a89870802 0x13bc119823103dd 0x14bc14a85530b46) (w 0x8c620082150002 0xf9c289817f0eb9 0x8c44a742338002 0x8c630b82150002)))) (q (q (q (w 0xd5c26282850865 0x10cc1ee817e847f 0x10c43b18a4f1342 0x7fc30087a70802) (w 0x95e30b817f8a22 0xa163d585310f61 0x1dfa14ac64b0f41 0x85400082a98a62)) (q (w 0x95e12b82ab8efa 0x156c172834d0bf5 0x404294852b0b2e 0x16ec41f8435073e) (w 0x4044f442af8962 0x131411f84350b2e 0x42dd852f0802 0x8540ff82570462))) (q (q (w 0x16ec11f42578556 0x5fc000852f0802 0x85412b84ef03fe 0x8cc2fd417f8c2e) (w 0x1004258883f06ae 0x10ca119c21503fe 0x13142fd823f8a26 0x100411987a106ae)) (q (w 0x5fc10a81ff0002 0x1ca20bfc617130e 0xaba119c7270a62 0x854000852f0802) (w 0x261c3bd8231040a 0x49c1ee81bc84af 0x1204097883f09c2 0x203409484df020a))))))) (q (q (q (q (q (q (w 0x49e25884010372 0x2c6c14185310e7d 0x7fc4df81270466 0x49e10a8001052a) (w 0xa34067853101a5 0x2802069c0c10466 0x34c038881d039e 0x304464880502ba)) (q (w 0x105c2ee8431024e 0x7fc1b5852f0b7e 0x95c4c3817f0462 0x9d2069c2150002) (w 0x20dc01980ff016a 0x162c0bb89ef0686 0x2040f380270132 0x5fc118841701a6))) (q (q (w 0xce154877c804f 0x109a013c617004d 0xc2432940818062 0xb141a688948133) (w 0x9cc11e40d386f2 0x49e15282c481ff 0xd3429685970fcd 0x1f7c3e1839f0ab6)) (q (w 0x5762dd84350872 0xc4c164824106fd 0x6f61ca83bc82ff 0x9220e7c1b906f1) (w 0xac04f410b8216 0x10ca017c39d005e 0x44406e409f91c2 0x7fe080881681bb)))) (q (q (q (w 0x27e3e1809f0bf5 0xb22118c7070e79 0x8ce0ec86ed116a 0x1dea124c6c70dc1) (w 0xa9c4c142578c2e 0x15dc21942738592 0xd5413d837c8507 0xa560ce873c851b)) (q (w 0x1bb2155c19f0e69 0x9ce0ec8a9f04e6 0x222a157c0611269 0x289c27042bb80c2) (w 0x17d2160c4b1057b 0x5862b987c302c2 0x10cc21a804514e5 0xb1e1ad85fa808b))) (q (q (w 0x20c4408896114b5 0x27243b287c906ae 0x261c30c82bd09c2 0xb2e0d58764857b) (w 0xaf62598619057a 0xb8e06880c50c69 0x7de0fc835f03ed 0x7e630b82bd0ef5)) (q (w 0x149a15ec4091479 0xdda174c525111a 0x16ec54242eb86aa 0x229411142ed840a) (w 0x1e40f28095051e 0xb6a147c071037e 0x3f447e42ef9526 0xbd60dd88a885e7))))) (q (q (q (q (w 0xa0e4ab83df0505 0x68217bc0270ef1 0x4c094406380c6 0xa0449f4013825a) (w 0x56c02b816a8343 0x93e18f824e860b 0x147a184c479076d 0x1b64096803b007a)) (q (w 0x16b407d84448077 0xc4600087688617 0x9ba18cc4b30469 0x181c3c8426f869e) (w 0x9944be84408647 0x112420685bd0232 0xc9e437841e864b 0xc2a194c49d084d))) (q (q (w 0x111c4b6430b893a 0xca622883288663 0xab4488805311d5 0x35e08a80d680a7) (w 0x3a07bc0f71325 0x224454f406980d2 0xcf61438a908673 0xd161fd83ff0779)) (q (w 0xd2601384830f6d 0xcc2040c0350101 0xc620680350062 0xdfa01ac4470fd9) (w 0x5ba198c24d048e 0x54a05dc0b50176 0xd560ba815388de 0x138c26f83df07f1)))) (q (q (q (w 0x5c4453817486b7 0xd7626489dc82e3 0xca21afc49b0851 0x69c215432981e2) (w 0xdd6532837c86df 0xfe241803f09c5 0x10121bdc48b1381 0x26da1c1c4b9034a)) (q (w 0xadc05f438d8756 0x104c21d83ae817f 0x56c18283ac856f 0xe3e25c892a860b) (w 0x21621c9c4b91449 0x1f4417385e70126 0xb82049c5c50f76 0xb9e2de82b50236))) (q (q (w 0x24621cdc4831165 0x3c4407439d81ea 0x273441489c48743 0xebe25c893c8747) (w 0x111c4dd83a308d9 0x71c27443a3881a 0x263401d8834838f 0xf7414143b589d6)) (q (w 0xbec12980fe8507 0xe4600b839081ff 0x5f6081810702f9 0x18ba1e0c10314d5) (w 0xb421e5c353069e 0x240a17dc2ad05f6 0x16ac05c82fb017a 0x1f8c05a89028173)))))) (q (q (q (q (q (w 0x2e42cd82ff0606 0x16ac15684ef0b76 0x81c2ab823c816b 0x2e605a85ab09de) (w 0x16ec05c82ad03ad 0x142412d82d4817b 0x6c0ebc5ab03d6 0x16ec05a80b9017a)) (q (w 0x23f200dc2ad09de 0x2d62d581ed016e 0x75a05cca150ee5 0xab427781eb016e) (w 0x82404240b78b56 0x3c15684ef0b76 0xab427780b50036 0x2d62d58556810b))) (q (q (w 0x103c0de85550779 0x15417283030b36 0x16ac1568523075a 0x13bc13680b5047a) (w 0x1562b485bb010a 0x82405ac1ed001d 0x75e443800e817b 0x14a405ec209017a)) (q (w 0x214277801b00aa 0x7b40eb40558b76 0x2f429341d7801e 0x16ec042801b09de) (w 0x6c0eb405580aa 0xeac12a408589de 0xe5c0fd40bd8b76 0x2d428641d7801e)))) (q (q (q (w 0x2dc11e85d903ae 0x16ec2948525040e 0x21400d85ab055a 0x2d62778055017a) (w 0xe5c1de85d90441 0x2dc00781ed0a1a 0x6c2d582ad0b76 0xe9c27780bd010a)) (q (w 0x6e29c8055016a 0x16ac363832b10cd 0x21608a88f880ab 0xab443b87011209) (w 0x2de0d38710816b 0x64e201847d0325 0x98c1f5845d1059 0xf341bb85f90bee))) (q (q (w 0xc5c3e885c512ca 0x7ee159825083af 0x17bc12f83c50fdd 0x26e44ad837f06f2) (w 0x29c1e687d68443 0x11742e287d10bd2 0x1eec1f585c50bd6 0x91c2f440a79236)) (q (w 0x216212ac31b06ee 0x1fd212dc7bb04d6 0x11441d0426d8b5a 0x1561b0805485f7) (w 0xea17fc9c312e1 0x14c41da403b8a62 0x25c2a389d68607 0xc5c1c5841b0086))))) (q (q (q (q (w 0x25e26280448087 0x135c546894d11c9 0xd8620083b308fa 0x8fe262823f10b1) (w 0x2a341b084fb11c9 0x1d5a1b0c00108fa 0x6c3ab417782ee 0x14441b080968037)) (q (w 0x1e1457085c5156a 0x100401387830c1a 0x1e0c11f877e812f 0x100430680970f0a) (w 0x1dea04bc001004e 0x17aa11fc785158a 0x14021b0c5c708ba 0x1b1c16e43978482))) (q (q (w 0x1d9c04b87688743 0xf840c543ab8ee2 0x216426d88d904d6 0x3a44ea43ad8f76) (w 0xfec26584e881d3 0xed61f28ade8767 0xf3e1f083df10b1 0x7a41cc842d0a19)) (q (w 0x4744f243e18b52 0xe742cc88dc87cf 0xfde25b86ba87d3 0x26aa1fcc2ad1031) (w 0x8140fb43ff8a62 0x137c0cf809283ef 0x152c5438a968127 0x96e258825a833f)))) (q (q (q (w 0x29921bac8d306e9 0xa340c7440391a6 0xee41dd84a4831f 0x104e24386ba851b) (w 0xa7220dc331152d 0x132c501429d80f6 0x238c16d43a7874e 0x12c44718a28883b)) (q (w 0x108613d867e883f 0x2aec2f3442391a6 0xdf42a7825d04c6 0x26e43f78353128e) (w 0x97635d86ef0d1a 0x138a131c0ed0515 0x122c18e82218442 0x10ae00981888517))) (q (q (w 0x121c26d83c50bcd 0x42415e842a878b 0x10ae25981a50886 0x5e00b80210439) (w 0xa2a010c3b51059 0x101c010428b8366 0x71e24e81c68043 0x2af21dacabf0e75)) (q (w 0x1f244e484e10486 0x1c0c1c789611022 0x90e1ab81ab06fa 0x2172195c32b0ead) (w 0x7e43c1438f878e 0x101e011894a878f 0x2d2216c4850f1d 0x1de2217c5850b1a))))))))) (q (q (q (q (q (q (q (q (w 0x174c3ab443383f2 0x4dc09a83e88877 0xab44f541358b5a 0x12c4570804487d3) (w 0x111625887ba808b 0x296222ec363135d 0x27241ee803d0856 0x12cc254844309c2)) (q (w 0xf760d28013025a 0x2a5a22fc2a714fd 0x25c3c844618642 0x25c39c44638f3a) (w 0x12c16d44658e76 0x23cc3c24467809a 0x64a234c34d06c6 0x137c1e283ad02f2))) (q (q (w 0x171425c87bb0b9a 0x5e62418a7d049a 0x1e1430c8783047e 0x64e310877b0c1e) (w 0x14f40fb815902ad 0x11a43bc415781ba 0xb6c2cb80bd02b3 0x2074007820911f2)) (q (w 0x7de1aa816e817b 0x1fe11c807f0676 0x10e41e280210869 0x1de4527825b07ae) (w 0x1fc12481010232 0x1dec288881f0e6e 0x1e0c3c285c50c42 0x64c3bb80f50c32)))) (q (q (q (w 0x1b2c49087368043 0x1dec05e80210eae 0x1e0c0c987770c42 0x56203fc7850c32) (w 0x39409f82df0892 0x1de205ec2b50222 0x4fc1048449083e 0x24a0acc81d001e)) (q (w 0x1b2c39b848b0972 0xdac0ac80210eae 0x18643c180bd0f0a 0x1dec0c987770b76) (w 0x23e2010c60f0c42 0x3c39b88270546 0x3d407881d9103a 0x14e43be80210fd6))) (q (q (w 0x1ddc30780bd00fe 0x18643c185bb0326 0x1e12010c1570e96 0xe740a0407f8fa2) (w 0x10cc224840d0232 0x1e0a049c0f50b4a 0x28b2049c0931242 0x24c40e800f0412)) (q (w 0x24e0a581c10e6e 0x10cc52787bb0f05 0xb7c0898785069a 0x44406e80730ffa) (w 0x24c005800d056a 0x1dec2dd80210392 0x860c987770c42 0x1e1425c87bb091d))))) (q (q (q (q (w 0x123a049c34d06c6 0x2f60e08737103e 0x279a06ec37b0ef1 0x103408c8325139e) (w 0x1e0a07ac5b90892 0x1e1407a843301ba 0x70439b877b017a 0xab41c380f6817b)) (q (w 0x2f63bb80bd0eae 0x1e1439b83071499 0xab430786cb01ee 0x1e0c3bb877b0eae) (w 0x16e422e40dd8c32 0x55440f834b0f0a 0x62207ac2b90f06 0x293c21c84350812))) (q (q (w 0x207408c80110ef2 0x76404841578202 0x7d410d82190482 0x55c09d82db00b2) (w 0x1d2c3e8848708f2 0x3742e28aa3152e 0x1e0c3c2877f129e 0x64c01080bd0c32)) (q (w 0x3c40acc6210ef6 0x3d439b860f0702 0x186406e8777060e 0x84310877b0326) (w 0x117c00b893081eb 0x1df42758269108e 0x162c2de81ef0ef2 0x237c2b7856d0afe)))) (q (q (q (w 0xc3c18f82790536 0x1d2c15c81590712 0x207c39b80f10b8a 0x37407a860f0f0a) (w 0x18643c1877f129e 0x18843bd8021017a 0x1e1444c81930eee 0x18643c1877b0c1e)) (q (w 0x21fc0ac40178c42 0x207c39b80f11132 0x1e0c06e87770f0a 0x1dec0c980bd0c32) (w 0xacc14980210c42 0xcb200bc60f002e 0x11e439b81571426 0x1e143e884870916))) (q (q (w 0xa7c3bf8389060e 0x37630c87830c1e 0x3741a684b90bf1 0x5c30787850b8a) (w 0x8405e86190f06 0x5e310877b0326 0x25ca010c6cb0ead 0x2a5c162854f054a)) (q (w 0x1fbc0d28670817b 0x2f62e280bd061e 0x37625a856110b1 0x2a5c07ac24b0591) (w 0x37435f4157863e 0xa9c0ee86fd0c56 0x102a0acc2c50592 0x4a4338870b00be)))))) (q (q (q (q (q (w 0x17e0cb81c5025e 0xa7c38581b70e95 0x24c43f41898542 0x122c39b85c500be) (w 0x1e140c4848708f2 0x1c7c30c87830c1e 0x17e310877b002e 0x55c05e80dd0121)) (q (w 0x236426c85f4817b 0x1d2c087877f0076 0xa9405e815903b2 0xb1416482a30af2) (w 0x24c0ab805f152e 0x1e142e28479090e 0x1dec30c87830c1e 0x17e00b871f0c42))) (q (q (w 0x1af401d84b102c1 0x31427b82bf0afa 0x43c01d877e817b 0x2f416182a30af2) (w 0x116c4ae87dc817b 0xf84151800f01d2 0x92c2d485410586 0x2a5c05e80910efa)) (q (w 0x1cdc241877708ea 0x1be435f80c10916 0xedc31a80370d76 0x171404981a50ce2) (w 0x121c23c860f0f0a 0x188430c87830ef6 0x17c06280d10c3e 0x49201bc0170e3e)))) (q (q (q (w 0xe240e2870b020e 0xedc31a8037060e 0x24c14f81a50ce2 0x122c39b8479090e) (w 0x1e0c30787850b8a 0x344310877b0c32 0x5c38f805f018a 0xedc4a98634806f)) (q (w 0xdc0d2874b0ce2 0x171402f80d1018a 0x121c23c860f0f0a 0x18843bd86190f06) (w 0x52a01bc0170e3e 0x18843bd871f075e 0x52a01bc037002e 0x1dec36587770706))) (q (q (w 0x1e1424583ae80bf 0x1d5c02f87370c1e 0x1c7c30c8783006e 0x5e310877b002e) (w 0xf7409480ad0869 0x1f4201bc109034a 0x1ce202fc7bb02c6 0xc9a048c4830916)) (q (w 0x7e43ca40938922 0x26c1e48390815b 0x121c54d409b8bae 0x3762ba8964817b) (w 0x1a12087c3170586 0x37416241258636 0x8cc23a833881bb 0x5861b388e882b3))))) (q (q (q (q (w 0x1dea00cc0190ead 0x22bc43241898c3a 0x225c3bb41938312 0x24940c9853b0ef2) (w 0x64c48788648327 0x64e3038785124a 0x1a609e826300d1 0x167c20684470849)) (q (w 0x716207835e836f 0x1da20e4c83b12c9 0x17a20eec767004e 0x3a201cc31f0072) (w 0x22f43c140e9893a 0xcdc3ab41ef804e 0x7ac19a82ce8413 0x86e43a87568433))) (q (q (w 0x1f42066c0cd0d05 0x90a0bcc48302f2 0x106c55942338972 0xde2598036847f) (w 0x1d5a121c30b0ead 0x3bc3ab40fb81f6 0x92618b889281df 0x92e1dd84cf056d)) (q (w 0x137a126c2b10ead 0x15ec01c429388f2 0x259412080648073 0x196189833106fe) (w 0x1d5a120c33f0ead 0xb3c3ab41e383c6 0xa9e16987568537 0x1d5a158c2d70ead)))) (q (q (q (w 0xcd43ab42b785a2 0xb3e16a8756857f 0x1d5a166c2cd0ead 0x39c3ab40f981f2) (w 0x38e071875681cf 0x1d5a075c0eb0ead 0x3f43ab40f381e6 0xb462d3875681fb)) (q (w 0x1d5a169c5ad0ead 0x7943ab42d58b56 0xab6156875683cb 0x1d5a0f3c1e70ead) (w 0x7b43ab41eb83d6 0x7ce15c81f283db 0x1d5a16bc3430ead 0x21843ab430b8682))) (q (q (w 0xc9e42587568627 0x1d5a197c32f0ead 0x21dc3ab4331907a 0xcde4588756866b) (w 0x1d5a19dc8370ead 0x235c3ab433f920a 0xd0e48587568683 0x1d5a13ac2750ead)) (q (w 0x26c43ab434b91ba 0x6560ca875686ab 0x1d5a1afc4110ead 0x19743ab43639272) (w 0xe06493875686f7 0x1d5a1c1c7d50ead 0x26d43ab438793a6 0xe763e787568723))))))) (q (q (q (q (q (q (w 0xd1a1d6c9eb0ead 0x18dc3ab43478572 0xf864f7875687bb 0x1d5a205c9fb0ead) (w 0x22ec3ab440f92f2 0x99e13387568823 0x1d5a20dc8ff0ead 0x21ac3ab441f9636)) (q (w 0x1060208756884b 0x1d5a219c9030ead 0x11c3ab41998332 0x2c60588756808f) (w 0x1d5a08fc11f0ead 0x3243ab40b38166 0x25604a87568193 0x1d5a13fc27f0ead))) (q (q (w 0x3dc3ab407780ee 0xbb6176875681ef 0x5c2147c28f0ead 0x35c3ab41718572) (w 0x9b6136875681af 0x1d5a029c0530ead 0x2d43ab405580aa 0xae61798756816b)) (q (w 0x1d5a179c3f90ead 0x10bc3ab43e987d2 0x4d609a875687f3 0xbb210cc2190ead) (w 0xc3409242ed8192 0x10be07982cc824b 0x2a5a1cbc247072d 0x74c18f8217048e)))) (q (q (q (w 0x18ac4e486be83a7 0x1e0a091c0d10246 0x6c00c4027804e 0x15fc2c782a6848f) (w 0x116e23287428873 0x21c20d7c4b9035d 0x120c12483170086 0x92611987928087)) (q (w 0x37222ec58b0dc5 0x9c421540dd862e 0x8fe11f837884e3 0xa22215c1eb059d) (w 0x97c34387ef07e6 0x2724149868d0796 0x2684032885706f2 0xfce25983170356))) (q (q (w 0x1f2222fc4ab0525 0xf7c50744658972 0x17ac2e384e30516 0x1f1c16b428b8916) (w 0x17d43478575060e 0x12fc26383b685af 0x12dc0d5825c88d3 0x20741fc425d895a)) (q (w 0xfa43f483830102 0x5de0bb874a8707 0x1d121fcc48310d1 0x1e62216c091085a) (w 0x4ba236c44d121e 0x257c351447380c2 0x1aec1db823f024a 0x17140dd83f508be))))) (q (q (q (q (w 0x8fe116874a8377 0x1d2a14fc29f0e95 0x93415341e783ce 0x103c389445f81c6) (w 0x11ee08c827488ef 0x11f62c08593056d 0x1020a4c1490e95 0x66c388447f85a6)) (q (w 0x1e020cdca510e7a 0x2240c61f002e 0x1ac3a544858a6a 0x7be0f7874280d7) (w 0x28ba245c5450e95 0x44c0078117139e 0x8a43a541138b7a 0x7260ec81c8822f))) (q (q (w 0x62a114c1190685 0x33c049448d87d6 0xb74100832e8127 0x2ec0fb40cf855a) (w 0x2ee11c824100f6 0x1439d811911e1 0x14bc0ce87390e7a 0x78c11683ad012a)) (q (w 0x65c1568237052e 0xcc422d400580e2 0x104414781e50e7a 0x4440ce800f01e6) (w 0x6ac00282290686 0x66a002c71f01ae 0x46416c80cf08b6 0x10bc09d83310196)))) (q (q (q (w 0x3cc0f2841100de 0x32e2dc8197055a 0x1fc4169845b08ad 0xac405a813f0192) (w 0x11340cd40cf8b72 0x38c09f80c9019e 0x32c00781110562 0x35c2dc819706d6)) (q (w 0x1638f8005033a 0x1c32064c477001d 0x51440e840f026a 0x103c00740cb8eb2) (w 0x32406580970e1e 0x44408a81190c12 0x32e08c87788193 0x25c3ec40cf8e3e))) (q (q (w 0x69c06480cf0fa6 0x1c7c0cb81ab033a 0xb7445289ae8193 0x2ec036880911be) (w 0x1c4400780ef00f2 0x45408880c90e7a 0x6740d385b9055a 0x65c0d5871f000a)) (q (w 0x284422a845a80f3 0x4ec07787e90e7a 0x82c026805711b6 0x67403c8275084a) (w 0x65c0d5871f000a 0x1c7a002c1a30b72 0x68c39240578346 0x2ee08c80798356)))))) (q (q (q (q (q (w 0x54a064c60d00f1 0x11ac0b7821306ca 0x11f41c0828d04b2 0xbb41978363012a) (w 0x44420f80ef02c2 0x6c0cb82ad0192 0x2ee30680bb000a 0x1834064c1ab0529)) (q (w 0x6ac05b40bb8176 0x14425283d3111e 0x9443df828d08de 0x3bc1b180950166) (w 0x65c15680c9083e 0x10cc21280b1008e 0x2ec02b83430472 0x139409f4051800a))) (q (q (w 0xd0c02380ef0166 0x2ce0ce845a808f 0x4fc16980b7889a 0x11c0c985b9016a) (w 0x1405d805700a2 0x2141ce836b032e 0x16156800500ae 0x11e2288455016d)) (q (w 0x69c007806d0e11 0x262c0a28111033a 0x2ca028c197027e 0x236c17082f30b66) (w 0x1443f4839d028e 0x11e0cb82ad008e 0x1c3c38980970e19 0x231410f802880a3)))) (q (q (q (w 0xac417082d5012a 0x3bc156833f04ea 0x20c47984628053 0x15e22684510ef2) (w 0x1c4028c1a700a1 0x4fc2268451011e 0x2160cb804701de 0xdc4041894f0439)) (q (w 0x2143a580570ef2 0xa42dd843903a2 0xdac047813f089a 0x1e0c0778005032e) (w 0xa602c8047083e 0x2074036813500a1 0xa601481190c3a 0x14231890f0fb5))) (q (q (w 0x46420f878309aa 0xa40a284510276 0x14602380ef032e 0x1154028846d0f69) (w 0x3bc3c18029028a 0x140cb8047083e 0x140d5877a800b 0x9a002c1a30e3e)) (q (w 0xe3c1ff4029921e 0x7d44f240478a92 0x8cc3c240518202 0x1b61b0829280af) (w 0xd63a5859f0069 0x18fa041c3e10e95 0x6fc13140858902 0x25606d8026811f))))) (q (q (q (q (w 0x862059c5b70495 0x101401340b785aa 0x32615683a08177 0xe0a067c5b312e9) (w 0x2c3e540d78902 0x3562e280d48017 0xea034c1bf00d1 0xa643a5403b89d6)) (q (w 0x4560f1874a81b7 0x1d2a09dc5430e95 0x14f43a541478a82 0x586148874a82a7) (w 0x1d2a038c0710e95 0x7943a5406f80de 0x66e100874a82df 0x1d2a0cec2050e95))) (q (q (w 0x80c3a541a783d2 0x796112874a83c7 0x1d2a0f4c2230e95 0x89c3a541f78456) (w 0x7c610681f08403 0xac2039c20d00e5 0x11e449b420380aa 0x82e14f81f6840b)) (q (w 0x1e12106c59d1135 0x78c00742138b72 0x3de15680f68433 0xb0c139857b0119) (w 0xf7c1b08220811b 0xb9c007421d89c6 0x16f453a421f80de 0x36c0b0823c8447)))) (q (q (q (w 0x586310876481b7 0x12605180490141 0x292a050c0e5027d 0x161c0a140a380de) (w 0x444050422594ee 0x514015881c8143 0x73419480f1153a 0x165c04f402b88a2)) (q (w 0x40416d82e1069a 0x27e2dd819d02ba 0x516112806b001d 0x2914162801d03bd) (w 0x199c33d830f054a 0x29a44e78984803b 0x57608c85bd05b6 0x44a0ebc35703ad))) (q (q (w 0x47416d411380d6 0x270c177422783c6 0x8a62de840d135a 0x2082038c0710285) (w 0x4640a1813f1026 0x14dc18b81588457 0x2fe0a880be845b 0x109a0a8c13b0419)) (q (w 0x8a2106c4a3072a 0x5bc1f442298232 0x242068112846f 0x7dc15980da8013) (w 0x29ec11241138446 0x92e1f68a92844b 0xb32128c13b13bd 0x3a12cc0f302de)))))))) (q (q (q (q (q (q (q (w 0xcc2131c10d136e 0x87a018c0fd0062 0x7ec0fb4273833a 0x8f20fdc2db05c2) (w 0x202415982db0336 0x54c0fb42758e02 0xc3c09341f7833a 0x10dc1f28434824f)) (q (w 0xa3e4c882c2851b 0x1e8213ec85504f9 0x14dc29a879f0036 0xa4e2b885e88523) (w 0x45a14ac9070e79 0x3fc0f241fb83f6 0x66c064429785ba 0x792064c2bf0656))) (q (q (w 0x92c21f4299822a 0x87c007824b9196 0x4e6035806f0272 0x73405080a30289) (w 0x1bc00740a188a2 0x28e15a806b80d6 0x2d20e6c1150625 0x512159c11101c6)) (q (w 0x8620a2c2ad0696 0xacc05a842501e6 0x5bc15340f38b72 0x78c08e82f2857f) (w 0xb4418581cc8587 0xbb61888766839b 0x137a177c9490fdd 0x1e0c18b8483043a)))) (q (q (q (w 0x137c12e877e843b 0x1e0c12ec483007e 0x512179c1ab0c02 0x3cc15981330262) (w 0x3ce2dc82d50106 0x14bc30080430f05 0xbcc01980f30087 0x3cc03c821c81e7)) (q (w 0x1412e40f38c02 0x3ce30080f30f06 0x59a021c0430065 0x9141e8825f05e2) (w 0x5b41bc837f02d2 0x30419783f90e6e 0xa5c04183070336 0x14bc00282ad02ee))) (q (q (w 0x120c01981e70552 0x16dc30087830067 0x16e401941318086 0x10c09882f70f06) (w 0xe5c1bf403381e6 0x1d9401987768087 0x282c16f40338ef6 0x5c306803281e7)) (q (w 0x5408380668067 0x5609782c90252 0x77c0fe803d051d 0x18cc1e08303025a) (w 0x19d400a80c501a2 0x2994341863d0cd2 0x37200ac25f069e 0x43a01ec12702ce))))) (q (q (q (q (w 0x29940b3866903be 0xf406880650d1a 0x74344828907ea 0x194515837904be) (w 0x1d200ec3170372 0xc740494067862e 0x376243822081a3 0x43e16c80ff03d1)) (q (w 0x9c2093c1a50e59 0x143c11141319392 0x54c2b3871f033a 0x213c3bd41338066) (w 0x4ce3b2813300ea 0x7da0a2c0270ef1 0x4441b2806b01b6 0x674287820f0fce))) (q (q (w 0x1c7c0b4c56702a6 0x1dec0a28033109e 0x183c30687650266 0x5bc14b83128267) (w 0xb0c293800f0b06 0x54c156819d05ce 0x4cc01985b50ace 0x120c45187788067)) (q (w 0x1dec3b280750066 0xce3bb860d0c1e 0xd9440480db0531 0x54c156819d0fce) (w 0xdf404c837881b7 0x4ce03c83748133 0x2620b6c1bf1259 0x18ac319817f14ca)))) (q (q (q (w 0x4bc081810700c2 0x1fea04cc1a50252 0xab400281191006 0xb54120842a8207) (w 0x17602e862a82ff 0x1dec0d5806706fd 0x281c10283f683bf 0xdfc18d8683007e)) (q (w 0x1d41a783530356 0x1c9418d813283fb 0x1e4c002810306fe 0x77c0fe82910002) (w 0xac2081c0750066 0x40c0a641338232 0x120c0b288708207 0x40e306810282cb))) (q (q (w 0x1d9408189cb0ef5 0x1dba081c60d002e 0xd6a0efc535002e 0x1bac0b28373007e) (w 0x256c341862f0d9a 0x6ac1ad403f8906 0x256c3e086530d9a 0x9ec1438483007e)) (q (w 0x40c03a814d0502 0x1ddc306877b0066 0x299402e812c8067 0x5f201fc0c502fa) (w 0x1840be405d8f5e 0xf9a081c12f0252 0x29410b800f03ea 0xb3c06f81e103da)))))) (q (q (q (q (q (w 0xb541bf83070f5e 0x29606084f3055a 0x1fbc0b382931291 0x5941d880dc82cb) (w 0x199408180a506da 0x6427983cb0ca2 0x6e4102834f0862 0x1841e040a586a6)) (q (w 0x21a030c12f0252 0x644054818d096e 0x4a043c0df0782 0x28cc043802300a2) (w 0x18406082cf03a2 0xab4218801905aa 0x8e33f864d0cb2 0x40c01fc2bb007d))) (q (q (w 0x6ac0d0834d014a 0x1860ec808c80a3 0xdbc0da805d00c5 0x5c3b3405d850e) (w 0x21e224822880c7 0xa2a046c37b0169 0x1c7a052c1b3063a 0xbba054c4f3003a)) (q (w 0x5434684eb07ea 0x2a43bf871f0efa 0xde412f806500da 0x99403c831706fe) (w 0x1dec0a680750066 0x1dec4fa8764802b 0x11741a687830e3e 0x1e6307819d0a4e)))) (q (q (q (w 0x16dc00a856702a6 0x5601982650c02 0x183c38f801d0ec9 0x18043c1877b0552) (w 0x7600a803304ca 0x14bc00e856700f1 0x99430085b7002a 0x30415f40158066)) (q (w 0x40408d8129001e 0x23200ec2c3055a 0x3f415f407985a6 0xb0c03c811b001e) (w 0x5430782d3055a 0x5630685b70066 0x23bc3bf8051039d 0x1e6132871f082e))) (q (q (w 0x73c04c8281007d 0xc5c01fc1b91456 0xcc132871f0eca 0x1dec3078075002a) (w 0x9ec01186528133 0x1e402883071512 0x29420b868d00ba 0x1dfc00281a111de)) (q (w 0x10c4132871f048e 0x1cdc07d817f1012 0x10c400c82ad014a 0xcc13280150e3e) (w 0x1dec04c8075029a 0x5a419240158c1a 0x31408381228047 0x1460d2812f025a))))) (q (q (q (q (w 0x103422487e907a9 0xf2c4e8405d85a6 0x2b041bf837906a6 0x81418b868d00ca) (w 0xde41a6808680cb 0x1d9418b81690066 0x1e630087830e3e 0xcc22480090045)) (q (w 0x1df2004c0790e3e 0x8e078820d045a 0x129c01182350e6d 0x5426884cf077a) (w 0x1d43b280330892 0x1e618b88aa8047 0x183c00480230e3d 0x8e0d582aa8013))) (q (q (w 0x26004860f0595 0xcc004805d0e3d 0x5426884cf077a 0x138403280748013) (w 0x133c1de83bf094e 0x1763b2801509a2 0x243b28067007d 0x23201fc60f00ba)) (q (w 0xb4c2db82c3003a 0xcc00481a5007e 0x5c3b2401d802e 0x1cdc441807480bb) (w 0x129c26f8475032a 0x10c400e8019037a 0x133c00481a5007e 0x1dec00a84d10066)))) (q (q (q (w 0x1aa004c015099a 0x54c0ce811305ce 0x760a381f2802b 0x15a01fc2330ec9) (w 0x1e1202bc05d0012 0x7041c440658012 0x236416387ee80cf 0x21e00b803e80eb)) (q (w 0x2361278a9f02cd 0xc8a04cc22f00e9 0x2a642418781006a 0x1df201ac2150f06) (w 0x2cc26881bd04d2 0x64c54c877f0f0a 0xe8c0db838b088e 0xd424187810eee))) (q (q (w 0x24943c0403588ea 0x1e9a01ac0350153 0x802059c61d0c0e 0xd43bd40c5834e) (w 0x1c201ac7810c3a 0x120c3b940718396 0xd443240dd8ed6 0x37606e8766806b)) (q (w 0x1aa01ac0350f01 0x38403540df81ca 0x1a2070c143027e 0xea2072c2ff082a) (w 0xe9c24c4103889a 0x44e4328780820f 0x184c3c28a990f05 0x1e9c42887828247))))))) (q (q (q (q (q (w 0x1e0430e86130246 0x1e043038113006a 0x236418f8aea806b 0x48e2e283d708ca) (w 0x67417080a303f5 0x312051c5bb02a6 0x44403540c5828e 0x223c02480888223)) (q (w 0x5c41a3825300f6 0x3a4034404982ea 0xbc00585a9103a 0x70c1dc83bb07e2) (w 0x3c41948451038e 0x116412887268017 0x243c01a8778805f 0x181c3c280a90226))) (q (q (w 0x36426d40358f02 0x15c01a406989be 0xd640bd82f880f7 0x171418782a50f92) (w 0x2a60cd82dc8113 0x1e6a001c0030589 0x20b206cc7b70012 0x1eec23c83cf04d6)) (q (w 0xebc1c983c510b2 0x1da2089c5c50972 0x1e9a0a6c7750012 0x1220b2c7930012) (w 0xa024c3bd00fa 0x1b92001c31f01ea 0x1f62de811b056a 0xe62e28039107d)))) (q (q (q (w 0xd207ac1a307c5 0x5ee3bc817180ca 0x5f6119805d0069 0x1e720bfc0270eed) (w 0x1ec0be81f90c02 0x49c098417d84ae 0x5f43c141278966 0x1de2089c1130263)) (q (w 0x2439d418d80ca 0x44c0bd41918e8e 0x5ee01987908227 0x44e08980370261) (w 0x25a40ab805b05c5 0x121c03a8051076e 0x12e41c98465040a 0x171455181a5075e))) (q (q (w 0xd40c681310226 0x16e243830880a3 0x1d6257828309c1 0x146098803700a1) (w 0x144089c1610ef5 0x14450b813080a3 0x55e01a818d00a3 0x182001c0030079)) (q (w 0xf60e48339079a 0x1440cac60d0f09 0xd429b803c80a3 0x191c030403d862e) (w 0xd429b81d90672 0x4c401b877a80c3 0x14638f815700a2 0x563bf8779002a))))) (q (w 0x38440e806f1049 0x7fc05140e180a2 0x25ba0abc01500a2 0x45c405808100f2) (w 0x20743b9806f044a 0x7e40ce80a30142 0x54c028877b08a2 0xf3))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,37782621554081212985098260),(2,4362502177),(3,9150287705672744869909),(4,17114521721),(5,557139516457749766241967612049),(9,17593863946245),(10,56080864813096),(11,1581177),(12,8412152194057900466201),(13,15504023604),(14,8596957448203126874152),(15,1843324),(16,117110941655092),(17,105563586043937),(18,544758906216522944908151144581),(19,8322211925),(20,69824827531329),(21,1013427027100016793),(23,616561847306179106371832971288),(24,1121514519010517044),(25,17114497145),(26,983093),(27,68725987008537),(28,38388006895679900993626157),(29,4464575992126815543303),(30,37782658497119402471104553),(31,12885942369),(32,9372054009103271493684),(33,31435797993671749508898848),(34,314474552673922236670552981580),(35,4612235524109293625421),(36,343041184048270395276757310140207823200309),(40,1245237),(41,140200685658164),(42,125907034955828),(43,14429397089),(45,1837537373954220110),(46,991296),(47,58337164770965571198763100),(48,37782658497119402135560233),(49,116556353404992),(50,14429438073),(51,7121298999746992775321),(52,101553347939368098071150657),(53,84122438541352),(54,563003285842657312),(55,84121834528808),(56,8302007694811517296680),(57,648593671881523241),(58,3837386691425358962720),(59,1148543809329725492),(60,571992678135645554126453383208),(61,14429200437),(62,118210453405843),(63,139646366089276),(65,125904013918248),(66,689118917004001308),(67,8523817057),(68,572025876112646177),(69,292758717542432797),(70,2535571094356827459098052686889001),(71,7969700589106730508421),(72,954848891298914397),(73,562996686692261913),(74,572010484829167648),(75,123703179010133),(76,314467903286734919235539517487),(77,802221719300356454291347898377),(79,1040401339219894312),(80,1013427027099983912),(81,127003861893160),(82,68725986828317),(83,4686036000755103023164),(84,1107989973884592168),(85,46731190542358),(86,139103523487844),(87,562985691710447648),(88,127005338288180),(89,16711139424),(90,9076897068137361604660),(91,1031430429486719028),(92,9298023774105379725337),(93,436900846740611104),(94,314474553005990655443782287404),(95,7748474770410060284051),(98,8449401510561984847912),(99,74959156772283886418436161),(100,1107991623889223720),(101,10268893270),(102,17531121683041232512786438),(103,9187451424093672472711),(104,562996687027806233),(105,74354472222288771794862100),(106,572025876515356719),(107,8302025743848870977588),(108,1134976383652405334),(109,140203235115048),(110,9298167936027263213632),(111,959350843269783592),(112,972865490978775080),(113,84122639949876),(114,40878426359450085613743392897239253137),(115,86321663205428),(116,9003024536647970824339),(117,117107988783156),(119,86321931657268),(121,9076599807466505994272),(122,35737349513241),(123,117110606078004),(124,86321663090740),(125,117108525670452),(126,117107988668468),(127,12819341489),(129,1013428127551135879),(131,8523409193480435769497),(133,391835709717291015),(134,1107994921686679684),(135,7047507506656709771304),(136,84122774085672),(137,786496),(138,95118829191208),(139,1044926384022028328),(143,604172774658065048909860995124),(145,2576175535807150023188263989772341),(146,1842040971433844782),(147,76167935004423030863224857),(149,53332153114649),(152,1015861),(153,1108003718585065524),(154,7859002109165579575348),(156,8486470636347233214504),(157,136904835899432),(162,14362312789),(163,15638241320),(164,1121531562515169320),(165,1581182),(166,864760405808562240),(167,1032256),(168,1121522215726293032),(169,15638257704),(171,8522967775285944426536),(172,534854476883333206077973372969),(173,140203236565190),(174,1035946675980976281),(176,1843264),(177,869291495843684413),(178,1008875593884500054),(179,4021840609816753848364),(180,140203235942440),(181,140203236565158),(182,66498484090637877402304657),(183,90718635196456),(184,14429438005),(187,125906698272808),(188,69827377766485),(189,116556689252436),(190,2072629),(191,14228095063),(192,98531217871284160153518086),(193,74959156763273936035790868),(194,105561640116311),(195,7084108205846123741208),(196,2039904),(197,4095636594410358423596),(198,8456708182),(199,314462462050491363246976794649),(200,702630819223224348),(201,2040039),(202,1843326),(204,5608481308422950846488),(205,11745419304),(206,15503515688),(207,4686036001857030864941),(208,562985690569449504),(214,562985690770677785),(215,572010484694491161),(221,4686035998007196393489),(222,1031444175731146949),(226,9002997515050206601364),(230,139099831173160),(233,38388006927186405009727526),(234,139101174472756),(235,572025878998425653),(237,1139538264443338916),(238,1139528367697559616),(239,1035894441795649577),(241,11208286248),(242,1044931881714614312),(243,125905154768936),(244,792724804889280552),(245,125905692565556),(246,125905155432500),(247,9150287688078344232980),(248,1026915284114505769),(251,127005405282344),(252,2072663),(253,9076843010648181899304),(257,1108011415367761972),(258,68725987041312),(260,106115556941876),(261,1044941227563221032),(265,2023550),(268,91819019894824),(269,1098981675117879348),(271,7932847633355085234216),(272,309514329667076999896604573728),(274,972894628239057032),(275,118210251776040),(277,7969961801733878521988),(278,534854476883409767271974215721),(280,8264843976389180268597),(281,8523620417),(283,959350842195345448),(287,1044931881580167208),(289,1013428127953821748),(292,1008923972798693441),(293,1035946675980787859),(294,12013690932),(298,563017027993190445),(300,846760851511083048),(301,572025878663061551),(304,122608030015634),(305,74356907868130566590316676),(307,125904350126132),(310,117110606028852),(311,37480722140570883134464046),(313,8523364120095532040232),(314,140199276494888),(318,1148548761762775212),(319,139098758209588),(321,468430991934496847),(322,9371981942711529709673),(326,47834259382294),(330,67705601854596109759586369),(331,74357498046828092725690408),(333,1098981675118133300),(334,7674624745370176069774),(335,12953460776),(339,1098976176620339252),(342,1466420),(343,184665178854596613),(344,135252682129460),(345,9076897068137562923060),(347,1098981675118002228),(348,1031441424602669108),(350,51682885181459),(352,572010484829118496),(353,118206560108584),(358,103365100077108),(360,16980549684),(361,16443416628),(362,16443547700),(363,42041784859015450743794292544598876185),(365,12752044182),(371,14429765779),(372,74357719601440902302318798),(373,571992890830880815),(374,7896161332229927927872),(378,436884902009708561),(381,8301994186211859808392),(386,1148544913942167758),(393,134153036398644),(396,563003285573992477),(401,136903425769556),(403,139098758094900),(404,1013427027301343385),(405,106115557081140),(406,106115557081245),(408,136900204724276),(409,76473561164703735578198173),(410,1098976177224319028),(411,623995531359238160629116338228),(413,139100905914420),(414,35738154770449),(416,1098981673305948212),(418,123709689569425),(420,9371513496330056687701),(421,73752444791660927054290996),(426,139101174267956),(430,9076811514592278274198),(431,1026939476591665204),(433,959364588843016244),(439,35738288988177),(445,117107988676660),(451,968358592548855860),(454,1040450275608535175),(456,1031422181739896884),(461,563003285574426649),(462,84122639843380),(467,1040455223410811033),(469,9150598488138068787264),(471,69825498677273),(473,68010194893611054184792209),(474,7895909078422180773973),(482,563017030140936269),(483,1015895),(491,572025879535558743),(494,959351393092788276),(500,117108995465268),(505,4612122915424361160744),(513,25692072027291420736094233),(515,2109578588423922127133101053329414),(517,1121513416210751540),(521,14942425702990713929806),(524,108312969494662),(525,1139548705977974836),(526,747680010039435358),(528,14610114072242869862441),(529,210469453863126397580996771865),(534,1135023664799686749),(541,9408969986661927780404),(542,67103352950413652806238343),(545,53332152991769),(546,572025878663061566),(551,136904567349401),(559,1098968479300739124),(560,572025879400980509),(562,8523620411),(563,12751806599),(564,224308895670348),(568,2039934),(569,184665178586120197),(573,1108003717578432564),(575,9372053992060841263156),(576,193),(578,544992185599828009),(580,122604070346814),(581,16712015912),(582,4095636603756207259692),(588,123709890871453),(596,563003285842878496),(642,572025876515348512),(714,47833118089224),(747,544994935452770340),(787,47833118089236),(789,218254266122244),(790,69825498677280),(794,224851335888900),(824,572024229395554336),(829,216057927548972),(831,217707194990636),(834,224854020571180),(838,68723839295520),(863,217709342736460),(870,3318097),(889,1134992872366907445),(891,125352446599209),(896,140199679328406),(897,69823350931488),(898,117108257235078),(899,69823350874141),(937,9224480056518695886995),(989,69827377741886),(996,8523595835),(1000,69827377725500),(1004,119307280056404),(1005,119307280056406),(1011,127006345150630),(1012,117108257234996),(1015,3320765255823988736044),(1016,16712114228),(1028,17114325164),(1029,725165861937872960),(1033,972895727280791687),(1038,10268893316),(1039,572025878662783005),(1041,86321931657350),(1046,4095636601008770613294),(1047,69823350833184),(1056,3763397025106856566790),(1065,4685909894469454929945),(1068,69827377872990),(1074,2039872),(1085,864776896871931929),(1088,436900846605959197),(1090,81915763957782),(1099,136904768676053),(1102,382841706011574301),(1105,53332488675393),(1110,69825498677313),(1111,572025878663045185),(1122,139650863194285),(1123,117657945956485),(1126,118207634522244),(1129,1787975784061992985),(1137,105011884302430),(1143,126451958226985),(1149,1144019871287713966),(1156,135251876954175),(1158,906210194384828244073138995238),(1159,69827377684545),(1165,69827377872958),(1166,138548934615101),(1170,2039932),(1181,572010485097603104),(1184,46731391868947),(1185,65289853454952273038524448),(1187,3837386693622905561120),(1189,25389360799403214108672004),(1197,68725651284027),(1198,14429642884),(1199,69827176046639),(1202,563017030878896181),(1204,405368501919383568),(1232,53332153073729),(1252,53332622811168),(1260,436884902144081949),(1264,8302007697010741919892),(1281,1013431976379072665),(1287,563003286044024861),(1290,69824827367449),(1292,69825498619933),(1304,544996034964398118),(1306,75566940623003356736667826),(1307,47833453633555),(1319,139652338819167),(1340,972895727750684808),(1344,69823350833177),(1355,69827377856572),(1361,572024229798355023),(1369,1819524072808636460),(1408,563017030409134125),(1415,801732003204415590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749861 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x20605181110415 0x1e41d58153033a 0x1dec21885bf02ae 0x5601a801500a2) (w 0x1e602881690f09 0x37c0a14015802a 0x1dfa051c051027e 0x9cc0a04015802a)) (q (w 0x11241c687050232 0x54119807881bf 0x12c404f413f8a22 0x144400a80790287) (w 0x37e06f876880f3 0x1e406f81530101 0x2060ce8051027e 0x37e28881430029))) (q (q (w 0x77209fc1d70ed1 0xd2445141438466 0xcc3c887750f3a 0xd40408511002a) (w 0x1e0c09f80df02a7 0x54c0a181530a22 0x37e0408511002a 0xed402881c101c1)) (q (w 0x1e43c38a4f08ae 0x5426a85bf01be 0xd404080330a22 0xd4288801500ae) (w 0x89408880a2802b 0x543bf407980a2 0x28e1f987648103 0x1e0c05181950ef5)))) (q (q (q (w 0xc6439b40a383f2 0x1de40a580a281bf 0x2072088c1850147 0xb6c3be8137018a) (w 0xcb423c819b0246 0x704033807900be 0xd3440f83c50e6e 0x12c414f85c5088a)) (q (w 0x2843bd80510102 0x1e0c02880a30222 0x5fa033c77903f2 0xd400b80670222) (w 0x22412a868480cf 0x17141ab870308d2 0x19c3bc4079862e 0xd5c03c87ba80cf))) (q (q (w 0xc5c4b287d1079a 0x1ec03340798b8a 0x7ec462801c8103 0x9e40f1822703d2) (w 0x50441780ed1046 0x3840cb81391016 0x16f401a80150012 0x20403380510232)) (q (w 0xb7c0cd8368803b 0xad420a82e7017e 0x10c43ed40898b7a 0x19c00e808100a2) (w 0x286118876a803b 0x44a051c7070e6d 0x7600e80a30102 0x5040cb80c101a5))))) (q (q (q (q (w 0x14408c85bd14f2 0x70c07040bf80ce 0xd40408165089a 0x206033843100a2) (w 0x1ac3c88449017d 0x14415182b5113a 0xc5401a80670012 0x1c5c2268070817f)) (q (w 0xde44ec81b102ca 0xc5405f82df069a 0x740a680810322 0x16f401a80090862) (w 0x7603380510232 0x540ae838514f1 0x7600e806700a2 0x204c035824b043d))) (q (q (w 0x19c0288015003a 0x7602b877a802b 0x19c00a8051089a 0x7401a4015806a) (w 0x23c0df822a803b 0xd5c050836f0e22 0x1dac00a80510232 0x9ec175405780f6)) (q (w 0x1ec3d34067802a 0x15e02b80350012 0x14402b807b0fb5 0x5b41de40578862) (w 0x1440e1844d0766 0xf642c2833280d7 0xef422082390476 0x40c21e804f04c2)))) (q (q (q (w 0x5cc0358073001a 0x36250802502ea 0x1c54072810700d5 0xd7400a835706de) (w 0x70c22681190b7a 0x3418b830700a2 0x16f41ae8015060e 0x70c2268119027a)) (q (w 0x1264024400d80a2 0x1c541a280e5074e 0x16f41ae833d00f2 0x1440e1844d0232) (w 0x5402b800d00ce 0x360b880570c2e 0x15c0e1844d0455 0x36028800d01da))) (q (q (w 0x19c38380790e89 0x3405140258de6 0x72006c76502e2 0x1de4006c00d0c42) (w 0xc5c06a8078803b 0x12741fd800a8093 0xa0c182877e8017 0xf0c254896907b6)) (q (w 0x344d081ab1146 0x8cc3c2831705ea 0x9f2027c015003a 0x81c1f683ef053a) (w 0xc140b5815b07fa 0x13c09840578ace 0xf43be404f8ef6 0xd400e8001002a)))))) (q (q (q (q (q (w 0x1c2a01ec131009e 0xb941a68377050e 0x16342cc82fb009a 0x10a440e800f0016) (w 0x3a40e28399037a 0x540788329093a 0xf42288131062e 0x1d1a005c5a900a2)) (q (w 0x7e4005860d004a 0x1eaa005c03d003a 0x8b4005860d121e 0x74028803d08a2) (w 0x2e0988015006a 0x20b401c851903a5 0x119410282c10fde 0xf141eb825b0352))) (q (q (w 0x742e280150962 0x1d94385860f0f0a 0x1dec012c1310016 0x15ec28c8044807b) (w 0x59c046803903a6 0x17141e283d704b6 0x5454b801d0962 0x11e41c4830706b2)) (q (w 0x1114258805f069a 0x1d94150860f0f0a 0x6fc279801d0ef6 0x2c098803d00a2) (w 0x1840b18444807b 0xa84307877d0f0a 0x400a87830eca 0x6fc01a801d03f2)))) (q (q (q (w 0x1dec005802500a2 0x1d92012c737007a 0x2c01280510056 0x2943c1400b8e6e) (w 0x9600e800b03f2 0x2c098881f029d 0x59a012c77b004a 0xc0af808b0a0a)) (q (w 0x11843e880d50926 0x1d940ca8321002a 0x9422881590c42 0x5400581310642) (w 0x74000877700a2 0xe40c54003806a 0x1494174839f07b6 0x14bc00687c90b76))) (q (q (w 0x12c447784ef0a6a 0x741eb855b04b6 0xd4001817d0f06 0x6fc02b400b802a) (w 0x29417a87370e16 0x1e143078765062e 0x1e0c00688ef0016 0x5401a800302fa)) (q (w 0xd400186f700a2 0x1243b24003802a 0x1e140be87830c42 0xe001877b0c1a) (w 0x632005c11908fd 0x185c3bd81f9010e 0x1e0c30987810f06 0x93407582a6801b))))) (q (q (q (q (w 0x7601b800c802b 0x1de200ac0030029 0xc39b877b0486 0xae0018406804b) (w 0xc0f383e90e3d 0x16f43f4800a806b 0x2438f800b8006 0x1c0403f40398ef2)) (q (w 0x35c0f5830708ea 0xfa4133881d01ee 0xf600182ad001a 0x1e1455984130441) (w 0x68403a806d06f2 0x7ac0028701060e 0x207407b877f11de 0x12041f4876504ce))) (q (q (w 0xc00682ad0036 0xe43bd80350e3e 0x105c3ec803c806b 0xd601a871f09aa) (w 0x79408b80ff08cd 0xf60a3803983c6 0xae416a8015001e 0xc0f38177055a)) (q (w 0x63401f8024808b 0x96001802102aa 0x634002891d0e05 0xc00685dd0226) (w 0x5c39b8765014a 0x74012c025001a 0x28540ca401d806a 0x9401a801d0ef6)))) (q (q (q (w 0x7600180210eca 0x332010c0a50e6d 0x6b413d86270d1a 0x6840858737007f) (w 0xc0228005001a 0x9401a801d00ba 0xc3404c8124803b 0x1c0c243847900b6)) (q (w 0x1e02012c4b9115a 0x14012401d803a 0x1e5c2e28aa30006 0x243c23840258f3a) (w 0x181c29f8897004a 0x2194006801d0326 0x62400e400d803a 0xc14d400d801a))) (q (q (w 0x9600182a6803b 0xada01ac0030561 0xc16640458006 0x13600180fa8093) (w 0x3aa027c00301c5 0xc07e40518006 0x16e00187f080af 0xb4a02ec00305a1)) (q (w 0xc16a405f8006 0x19e00182ac80c3 0x752035c00303d9 0xc189406d8006) (w 0x1ce001832680e3 0xcaa03ac0030661 0xc19a40798006 0x1fe001833680f7))))))) (q (q (q (q (q (q (w 0xd02040c0030675 0xc1a540878006 0x236001843a8117 0xd7a047c00306a9) (w 0xc4a540998006 0x6600180188143 0x86a051c00306c5 0xc1c340bf8006)) (q (w 0x3360018390818b 0x102a069c00307b9 0xc13340d58006 0x38e001841a81c3) (w 0x212072c003030d 0xc02040858006 0x3a600181988083 0x47a058c0030161))) (q (q (w 0xc13f40eb8006 0x1de001807681db 0x14a078c00304d9 0xc02a40538006) (w 0x2d600180b480ab 0x6a07dc00306f5 0xc1f4401b8006 0x3fe001813481fb)) (q (w 0xe72073c00301cd 0xc05b41038006 0x3be00180ee816f 0x822083c0030fd1) (w 0xc07c41118006 0x45e00181e681f3 0x5ba08fc0030405 0xc00241238006)))) (q (q (q (w 0x35e00180d6800b 0x11ea08ac0030229 0xc22f41258006 0x4d600181768263) (w 0x3da041c0030105 0xc12c40f78006 0x4e600182b2826f 0xb0a09ec0030399)) (q (w 0xc064413f8006 0xc600180308193 0x36a0a0c003046d 0xc09940db8006) (w 0xc3418d848c8007 0x29e05387bb1236 0x52207cc0f9001d 0x1e32099c5b10896))) (q (q (w 0xcc3ce414382f6 0x54439241498f32 0xcc39741338266 0x5343b8414b8e56) (w 0x1c8401e8102829b 0x20c09a8117001a 0x16f40a382968207 0x66c08180270ef2)) (q (w 0x45c03387830102 0x66c14b414f826a 0x3ca0a8c1470102 0xc1c03381290202) (w 0x1404180c1026a 0x1e0c0a381db0b16 0x3a079c117029e 0x45c03080e10262))))) (q (q (q (q (w 0x343e8814a8263 0x4fc0988135060e 0x4cc456872e829f 0x3a4248814f0c0e) (w 0x40c041813f0262 0x4c40a540e981e6 0x1dec29780950072 0x342df80970002)) (q (w 0x3ce3bc8135022e 0x45c395803d0261 0x1874017403d826a 0xf409d80390262) (w 0x13cc08180e901e6 0x1409a8117001a 0x1e2404887d0805f 0x51c11f403d82f6))) (q (q (w 0xdfc13c812f00b2 0x30409a8307022e 0xbe01780050106 0x3a048c39b0f45) (w 0x20c03380cd01ce 0x1e40cd81e48107 0x1d9c0a38079853e 0xbc09a8117001a)) (q (w 0x3240a8877281d3 0xbc09a811700ce 0x1e0c047876881e7 0x45c01380f30b7a) (w 0x1cd2079c0e9005e 0x4c4041871d0126 0xc1c2de813f0192 0x3cc074802f026a)))) (q (q (q (w 0x1c7400b872a8127 0x40e04a877481e7 0x3cc3b8887b0066 0x20c09880e9001a) (w 0x1dac04987690072 0x45c09a814700f2 0x181c08140f3805e 0x1dac079871d10f6)) (q (w 0x4c404180790ed2 0x4d408b81470072 0xe604980e9005e 0x51c30e80790755) (w 0xbc09a8117001a 0x1dda017c0390126 0x8cc3bd4039801a 0x1ed2032c06500f3))) (q (q (w 0x1e403287b30c02 0x5e43bd4065803e 0x43450140838072 0x12242de806701c2) (w 0x1840018139069a 0x20c38f80938b7a 0x6840c7408386d6 0x1401c80830a0a)) (q (w 0xc740c84083805e 0x2d41a680ef06f2 0x184070881d0006 0x20c2de800506d6) (w 0x10841be40e98862 0x68420188d30d1a 0x1401c80e90296 0x194041800d005e)))))) (q (q (q (q (q (w 0x19fc469802e80cb 0x256c14084228107 0x1943c040e98906 0x1cbc457872480cb) (w 0x19401c8607089e 0x3ce03286130f06 0x20a081c92500c9 0x9ec0798039000a)) (q (w 0xd5c057802f0502 0x3cc00280e90f4e 0x1940818607005e 0x2a043c240838072) (w 0x3cc03286070106 0x1de2032c0650c3a 0x1ed2041c065121e 0xbc00d87b1090a))) (q (q (w 0x1dda057c00d0286 0x343bd84b30176 0x3a60328779000a 0x1943bc800d02fd) (w 0x34487814281e7 0x7ba081c0650ef2 0x1ed403b80c101de 0x40c04b872b0106)) (q (w 0x3a4032877901e6 0x194014877880ef 0x1da014c00d0eee 0x1e0203bc0e90c3a) (w 0x52405780838066 0x25e032800d0052 0x1e72074c00d0645 0x4ac05940f38c0e)))) (q (q (q (w 0x3a403280f300ee 0x2202014c0970052 0x5e407780850046 0x20743b580b50972) (w 0xa4030848101c2 0x1dca011c71f0072 0xa424086170126 0xe4310871c8073)) (q (w 0x1de42de80290046 0x1dc429a82ec8047 0x3421884810ede 0xe6014802f0036) (w 0xe401484810299 0xf2011c0390046 0x23c183878f0c42 0x3c03580cd017e))) (q (q (w 0x1f42de8035023a 0x1e1c3c68055016e 0x19c00680610ece 0x157416b40398052) (w 0x11d446987350d7e 0x24ec2a988811392 0x1dcc25c83af034a 0xbc01480610ed6)) (q (w 0x5c014801b0ede 0x5c0bc876a807b 0x18b201ec029007a 0x21c066806d085a) (w 0x69401a811d12ba 0x1e643d180550b7a 0x34030803d0ee2 0xe4011802900ce))))) (q (q (q (q (w 0xd40148160806b 0xa40068062806b 0xe40ef80008073 0x6e014802f0036) (w 0x6c3c680910289 0xd42188023001a 0x6c31083aa8037 0xa400680350862)) (q (w 0xbe05581908037 0x334017860f0f69 0x47c080811d001e 0x5342de80b700fa) (w 0x8c01480670292 0xbe006801b0286 0x21c08880070305 0x16e43b8811f00a6))) (q (q (w 0x2bc01384010066 0x18400d8143005e 0x8c0908029001a 0x187c0148764800f) (w 0x48c0124007800e 0x2d2006c05f00ae 0x344ae800f00a2 0x16f402f8067027e)) (q (w 0x6c00c871c8037 0x1d9c3b587690016 0x8e00385f300f2 0x12418081150479) (w 0x4dc007804f018a 0x3b4039800e804f 0x5540bc80e48053 0xbc50c8734805f)))) (q (q (q (w 0xa406e83ae805f 0xa609f876b082e 0x6401481af0e69 0x8c03c876b005e) (w 0x23ec0134023800e 0x8c1248768804f 0x15c09180488047 0x3e2014c0f1001e)) (q (w 0x5c011402f81ce 0x48c46640238f02 0x4fc01780750082 0x8c01ac5b100b6) (w 0x22b201cc7790be6 0x122c44b8865085a 0xe63bc80390046 0x8c3c985f30069))) (q (q (w 0x122c44b8789052a 0x1dac3c180230f26 0xd601186130072 0xd601a861f0045) (w 0x16c4033803104c5 0x8c2238099088e 0x4640204031800e 0x17aa01cc5f301de)) (q (w 0x17142418039123a 0x6438f86130f06 0xd402d87650eee 0x1c01880230b62) (w 0xd645787768063 0x1dec011861f0061 0xc61e380238ef2 0x1a201cc0070ef9)))))))) (q (q (q (q (q (q (w 0xf1455980bd0d9a 0x21641a8855d033e 0x12c429884eb0f76 0x1dfa01ec0390b8a) (w 0x504051881d0162 0x1fc3f3404f80ce 0x13c3a08067033a 0x283c2ee805f020e)) (q (w 0x2ec3c5404f8962 0x12c4002809f0962 0x1d9401e871f009e 0x12c40cd841c807b) (w 0xb6c0698218809f 0x8f405180eb05fa 0x3dc03d881d009e 0x19c02f81070282))) (q (q (w 0x13c04a878c809f 0xf43b880050e56 0x2e201ec0230062 0x204014404f83f2) (w 0xf2028c19b03c6 0x25a2027c023009e 0x214c27081bb08f2 0x12c40dc83c50ce2)) (q (w 0xf43b285c50046 0x13e492803d809e 0x28c0cd88e305b9 0x1562d980670962) (w 0x15402bca0f0e6d 0xf401187650962 0xd44324055809e 0xf601e804f00aa)))) (q (q (q (w 0x188a027c1f90ee5 0xc62f980310bba 0xc202ac07b03e1 0x231c0f84061924a) (w 0x250a020c04100f6 0x1407e80cf0832 0x114c083809900ce 0x8c258871f000e)) (q (w 0x12c402b40638062 0x13402080d480af 0x48403385b300ae 0x8c21885f300c6) (w 0x184018805b007a 0x5fa01ec765000e 0x2194011803d006a 0x1ea2011c4810062))) (q (q (w 0x1dea018c007015a 0xa341d240238046 0x42c0828409146e 0x1e0c30b8022806b) (w 0x29c02387ee807b 0x1eec4af83eb097e 0x14141ab882f1236 0xe601c85c51602)) (q (w 0x2782020c03d000a 0x4643c680c701de 0x8c22685f30016 0x2e011803d0c3a) (w 0x1de4005861d0e55 0x8a005c0230082 0x2e005804182c2 0xb9c071819d1469))))) (q (q (q (q (w 0x2fc00784150236 0x19c2de813f027a 0xe2023c00700ba 0x10401e800b0346) (w 0x16413c81f68017 0x404002812d06fa 0x67416e834d05c2 0x3a01cc0670b76)) (q (w 0x4fc017895d0112 0x18740058780807b 0x494013400b8046 0x120409f85bd0006) (w 0x8c487801e8007 0x2e00584810eca 0xd4315802b08e5 0x1a1433f88410d72))) (q (q (w 0x154012401f8216 0x48c0874023800e 0xa60648028804f 0x2639180090e5d) (w 0xae005890d1461 0x9d2004c00b0011 0x3403d879d103a 0x19c02f801b020e)) (q (w 0xc0a440358016 0xdac00480350066 0x2343a940038016 0x2d201ac0fb001e) (w 0x1c7c083881d0426 0x2c033805f001a 0xcc14280008083 0xdac00180410286)))) (q (q (q (w 0xe00580070a22 0x1442dc880905b9 0x19c06c879d027a 0x78c07d40518016) (w 0x17c03382e1016a 0x15600587b70b72 0xde41bf83c904dd 0x74418385d70a06)) (q (w 0x4a40608025008a 0x1440fc80550202 0xc42758531128e 0x6c02f8003000a) (w 0x2a200dc06706d6 0x962dc806706ce 0xd2018c00b0f09 0x1fa01ac5b900be))) (q (q (w 0xb8416e8101110a 0x94051803503c6 0x6c2ee80310b72 0x13c41b5805f001a) (w 0xc00280670a22 0x66c484401b800e 0x11c183808106f2 0x1162de800500ce)) (q (w 0x12433f83070085 0xf400881230c56 0x64401789410d1a 0x251c02287b701a2) (w 0x43ce813f0076 0xcc3d5828509d6 0xdac001801b0286 0x1c00580050a22)))))) (q (q (q (q (q (w 0x45408780708003 0xb8416e804b1012 0x34051803503c6 0x942dc806700be) (w 0x600087808007 0x2c3d880410065 0x1bc01381368023 0x2c3c3f3871f103a)) (q (w 0x2c0338011033a 0x1ec400180328023 0xe4003800b09e2 0x461b580010022) (w 0x74007804b021d 0x3e033805f002a 0x443da80db0f59 0xc2000c00b0002))) (q (q (w 0x3a000c0010c0e 0x1f9c1708809022a 0x19c00685b9033a 0xc0298028801b) (w 0x50c2dc800d09e2 0xe00580070062 0x105c019860f0ee1 0xe00080310006)) (q (w 0x400186070ee9 0x187c00140018016 0x2439540018002 0x2601087648007) (w 0x120408380cb0169 0xe00185b900be 0x9dc38581bf0139 0x9e414380090146)))) (q (q (q (w 0xc1c240800506fe 0x17c011802d01ee 0x407e8067020e 0x1dec0fc87830eca) (w 0x2d401180ff0006 0x1ec40482dd0902 0x16e43bb810700be 0x1c7c00080670062)) (q (w 0x22a001c0310c0e 0x19c06b802309ce 0x13543ec810700be 0x1ddc38f80010006) (w 0x2601b804e8007 0x12cc09381810885 0x1ae4000810b0242 0x282006c0c30c6a))) (q (q (w 0x12cc3138013057a 0x40dc810b0212 0x5540018019001f 0xaa008c001000e) (w 0x4e0008537128e 0x400181090031 0x84404d4015800e 0x4e00085370026)) (q (w 0xabc00a800d0251 0x7e40dc810b0e8a 0x400180110032 0x294007400d800e) (w 0x1c00080030032 0x6400b8009001a 0x2600380010006 0x1a1437a86b10025))))) (q (q (q (w 0x3d2006c9470cf6 0x1a34006801f04f6 0x400181a10b2a 0x26004877a801b) (w 0x13401188c70169 0x403385af00be 0x10c42ff878301be 0x187c43281b90032)) (q (w 0x4843bd80090f02 0x1c00080310006 0x429b800c8013 0xfc003873f001b) (w 0x400181a10216 0x40aa800c8003 0x1e0c0c68113000a 0x1df430486010f02))) (q (w 0x1c018800909aa 0x620b87770016 0x181c00080830061 0x62) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h36 h44 h58 h59 h64 h91 h92 h100 h120 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749861 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u91 Z967 91),(R u57 Z2067 57),(R u128 (R u120 Z3292 120) 128)⟩,⟨(R u15 Z308 15),Z1193,Z2340,Z3522⟩,⟨Z512,(R u85 Z1487 85),(R (R Z2563 u58 58) u178 178),Z3868⟩,⟨(R u15 Z731 15),(R u128 Z1636 128),(R u121 Z2931 121),(R (R Z4111 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z45 1),Z1027,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u128 (R u120 Z3310 120) 128)⟩,⟨Z403,(R u120 Z1228 120),Z2371,Z3609⟩,⟨Z565,Z1519,(R (R Z2619 u59 59) u179 179),Z3929⟩,⟨(R u15 Z782 15),Z1782,(R u121 Z2976 121),Z4134⟩⟩,⟨⟨(R u1 Z101 1),(R u21 Z1077 21),Z2220,Z3359⟩,⟨Z459,Z1305,Z2399,Z3666⟩,⟨(R Z615 u92 92),Z1544,(R u120 Z2686 120),Z3954⟩,⟨Z815,(R u37 Z1906 37),(R Z3102 u92 92),Z815⟩⟩,⟨⟨Z155,(R u21 Z1132 21),(R u37 Z2284 37),Z3471⟩,⟨Z486,(R (R u91 Z1391 91) u92 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3756⟩,⟨Z687,(R u91 Z1584 91),Z2826,Z4048⟩,⟨(R Z908 u17 17),(R u37 Z1961 37),Z3167,(R Z908 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u91 Z982 91),(R u57 Z2080 57),(R u128 Z3296 128)⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1205 u56 56),Z2344,Z3546⟩,⟨(R u15 Z519 15),Z1501,Z2589,Z3896⟩,⟨(R u15 Z741 15),(R Z1653 u92 92),(R u121 Z2935 121),Z4115⟩⟩,⟨⟨(R u65 Z64 65),(R Z1039 u92 92),Z2166,Z3319⟩,⟨(R u1 Z411 1),(R u57 Z1254 57),Z2383,Z3633⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1525,Z2644,Z3933⟩,⟨(R u15 Z786 15),Z1809,(R u121 Z2980 121),Z4146⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1081 21),Z2253,Z3385⟩,⟨Z466,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2409,Z3690⟩,⟨(R u15 Z621 15),Z1550,Z2770,Z4019⟩,⟨Z820,(R u37 Z1911 37),(R u57 Z3112 57),Z820⟩⟩,⟨⟨Z172,(R u21 Z1142 21),(R Z2299 u173 173),Z3491⟩,⟨Z492,(R u21 Z1452 21),Z2483,Z3774⟩,⟨(R Z694 u142 142),(R Z1603 u79 79),(R u120 Z2838 120),Z4069⟩,⟨Z925,(R u37 Z1971 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z925⟩⟩⟩,⟨⟨⟨Z35,Z992,(R u121 Z2100 121),(R u128 Z3300 128)⟩,⟨Z369,(R u120 Z1215 120),Z2348,Z3557⟩,⟨(R u91 Z541 91),Z1510,Z2594,Z3909⟩,⟨(R (R u15 Z747 15) u143 143),(R (R Z1734 u33 33) u36 36),(R u121 Z2939 121),Z4123⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1046 21),Z2170,Z3324⟩,⟨(R u1 Z421 1),(R u121 Z1271 121),Z2388,Z3641⟩,⟨Z592,Z1533,Z2649,Z3943⟩,⟨Z791,(R u37 Z1873 37),(R u121 Z3028 121),Z4153⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1103 85),Z2262,Z3412⟩,⟨Z473,(R Z1337 u92 92),Z2425,Z3697⟩,⟨Z650,Z1557,(R (R Z2777 u53 53) u56 56),Z4032⟩,⟨Z883,(R u37 Z1915 37),(R Z3129 u53 53),Z883⟩⟩,⟨⟨Z184,(R u85 Z1156 85),(R u101 Z2316 101),Z3498⟩,⟨Z498,(R u21 Z1461 21),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3817⟩,⟨Z719,Z1614,(R u57 Z2923 57),Z4076⟩,⟨(R Z932 u81 81),(R u101 Z1999 101),Z3209,(R Z932 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z1013 u28 28) u148 148),Z2124,(R u128 (R u120 Z3305 120) 128)⟩,⟨(R Z377 u136 136),(R u120 Z1221 120),Z2359,Z3599⟩,⟨(R u91 Z548 91),Z1514,Z2613,Z3918⟩,⟨(R u15 Z778 15),Z1758,(R u121 Z2944 121),Z4130⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1062 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3351⟩,⟨(R u65 Z441 65),Z1288,(R u15 Z2392 15),Z3651⟩,⟨Z609,Z1539,(R u120 Z2674 120),Z3950⟩,⟨Z796,(R u101 Z1889 101),(R u121 (R u91 Z3038 91) 121),Z796⟩⟩,⟨⟨Z141,(R u85 Z1108 85),(R Z2271 u100 100),Z3418⟩,⟨Z478,(R u91 Z1384 91),Z2439,Z3745⟩,⟨Z678,(R u15 Z1569 15),Z2797,Z4039⟩,⟨Z898,(R u101 Z1941 101),(R u121 Z3150 121),Z898⟩⟩,⟨⟨Z284,Z1182,Z2332,Z3506⟩,⟨Z502,(R Z1470 u157 157),Z2551,Z3824⟩,⟨(R u15 Z727 15),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z2927 57),(R (R Z4104 u36 36) u100 100)⟩,⟨Z943,(R (R Z2034 u36 36) u56 56),(R (R (R Z3234 u59 59) u64 64) u191 191),Z943⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u91 Z970 91),(R u57 Z2070 57),(R u128 Z3293 128)⟩,⟨(R u15 Z309 15),Z1194,Z2341,Z3524⟩,⟨(R u15 Z513 15),(R u85 Z1488 85),(R (R Z2565 u58 58) u178 178),Z3870⟩,⟨(R u15 Z734 15),(R u128 Z1641 128),(R u121 Z2932 121),(R (R Z4112 u36 36) u100 100)⟩⟩,⟨⟨(R Z61 u130 130),(R Z1036 u92 92),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u128 Z3313 128)⟩,⟨Z405,Z1235,Z2373,Z3610⟩,⟨Z566,Z1520,Z2639,Z3930⟩,⟨(R u15 Z783 15),Z1785,(R u121 Z2977 121),Z4138⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1078 21),Z2221,Z3375⟩,⟨Z460,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u15 Z2400 15),Z3668⟩,⟨(R Z616 u92 92),Z1545,Z2688,Z3958⟩,⟨Z816,(R u37 Z1907 37),Z3105,Z816⟩⟩,⟨⟨Z158,(R u21 Z1133 21),(R u37 Z2285 37),Z3475⟩,⟨Z488,(R (R u91 Z1392 91) u92 92),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3765⟩,⟨Z689,(R u91 Z1586 91),(R (R Z2829 u53 53) u56 56),Z4049⟩,⟨Z920,(R u37 Z1962 37),Z3168,Z920⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z985 u81 81),(R Z2086 u33 33),(R u128 Z3297 128)⟩,⟨Z354,(R Z1206 u56 56),Z2345,Z3547⟩,⟨Z521,Z1503,Z2590,(R (R Z3906 u36 36) u100 100)⟩,⟨(R u15 Z743 15),Z1712,(R u121 Z2936 121),Z4117⟩⟩,⟨⟨(R u65 Z65 65),(R Z1040 u92 92),Z2167,Z3321⟩,⟨(R u1 Z414 1),(R (R Z1256 u17 17) u27 27),Z2385,Z3635⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1527,Z2645,Z3937⟩,⟨(R u15 Z787 15),Z1811,(R u121 Z2981 121),Z4147⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1083 21),Z2255,Z3386⟩,⟨Z469,Z1331,Z2413,Z3691⟩,⟨(R u15 Z622 15),Z1551,Z2771,(R (R Z4022 u36 36) u100 100)⟩,⟨Z821,(R u37 Z1912 37),(R u57 Z3117 57),Z821⟩⟩,⟨⟨Z175,(R u21 Z1144 21),(R u101 Z2304 101),Z3493⟩,⟨Z495,(R u21 Z1455 21),(R u57 Z2490 57),Z3810⟩,⟨(R Z695 u142 142),Z1606,(R u120 Z2839 120),Z4070⟩,⟨Z927,(R u37 Z1972 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z927⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z995,(R u121 Z2102 121),(R u128 (R u120 Z3301 120) 128)⟩,⟨Z370,(R u120 Z1217 120),Z2349,Z3560⟩,⟨Z542,Z1511,Z2600,Z3915⟩,⟨(R (R u15 Z748 15) u143 143),(R (R Z1735 u33 33) u36 36),(R u121 Z2941 121),Z4124⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1050 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3325⟩,⟨(R Z429 u137 137),(R u121 (R u91 Z1274 91) 121),(R u15 Z2389 15),Z3644⟩,⟨Z595,Z1536,Z2651,Z3944⟩,⟨Z793,(R u37 Z1875 37),(R u121 (R u91 Z3029 91) 121),Z4165⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1104 85),Z2265,Z3413⟩,⟨Z474,(R Z1338 u92 92),(R Z2430 u79 79),Z3701⟩,⟨(R (R Z670 u69 69) u79 79),(R u15 Z1561 15),(R u120 Z2790 120),Z4033⟩,⟨Z894,(R u101 Z1933 101),(R u121 Z3132 121),Z894⟩⟩,⟨⟨(R Z190 u100 100),(R u85 Z1157 85),(R u101 Z2317 101),Z3500⟩,⟨Z499,(R u21 Z1462 21),Z2541,Z3818⟩,⟨Z720,Z1620,(R u57 Z2924 57),Z4077⟩,⟨(R Z934 u81 81),Z2020,Z3211,(R Z934 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1014 u28 28) u148 148),Z2135,(R u128 Z3306 128)⟩,⟨(R Z379 u136 136),(R u120 Z1223 120),Z2362,Z3601⟩,⟨(R u91 Z554 91),Z1515,(R (R Z2615 u59 59) u179 179),Z3923⟩,⟨(R u15 Z779 15),(R (R Z1760 u97 97) u100 100),(R u121 Z2945 121),Z4131⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1066 85),Z2217,Z3352⟩,⟨(R u65 Z443 65),Z1293,Z2394,Z3661⟩,⟨(R Z612 u92 92),Z1540,(R u120 Z2678 120),Z3951⟩,⟨Z797,(R u101 Z1895 101),(R u121 (R u91 Z3040 91) 121),Z797⟩⟩,⟨⟨Z146,(R u85 Z1111 85),(R Z2274 u100 100),Z3445⟩,⟨Z479,(R (R u91 Z1388 91) u92 92),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3746⟩,⟨Z681,(R u15 Z1573 15),Z2806,Z4041⟩,⟨Z899,Z1958,(R Z3155 u117 117),Z899⟩⟩,⟨⟨Z287,Z1187,Z2333,Z3517⟩,⟨Z504,(R u85 Z1475 85),Z2553,Z3825⟩,⟨(R u15 Z728 15),(R (R Z1630 u64 64) u160 160),(R u57 Z2928 57),(R (R Z4105 u36 36) u100 100)⟩,⟨Z946,Z2046,(R (R (R Z3236 u59 59) u64 64) u191 191),Z946⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u91 Z971 91),(R u57 Z2074 57),(R u128 Z3294 128)⟩,⟨(R u15 Z317 15),Z1196,Z2342,Z3525⟩,⟨Z516,Z1496,(R (R Z2567 u58 58) u178 178),Z3871⟩,⟨(R u15 Z735 15),(R u128 Z1642 128),(R u121 Z2933 121),(R (R Z4113 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z62 65),(R Z1037 u92 92),Z2164,Z3317⟩,⟨Z406,(R u57 Z1242 57),Z2376,Z3613⟩,⟨Z567,Z1521,Z2641,Z3931⟩,⟨(R u15 Z784 15),(R (R Z1788 u33 33) u36 36),(R u121 Z2978 121),Z4139⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1079 21),Z2250,Z3376⟩,⟨Z462,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u15 Z2401 15),Z3670⟩,⟨(R Z617 u92 92),Z1546,(R u120 Z2691 120),Z3959⟩,⟨Z817,(R u37 Z1908 37),(R u57 Z3106 57),Z817⟩⟩,⟨⟨(R Z163 u36 36),(R u21 Z1140 21),(R u37 Z2287 37),Z3488⟩,⟨Z489,(R u91 Z1393 91),(R u128 Z2473 128),Z3769⟩,⟨Z690,(R u91 Z1592 91),(R (R Z2830 u53 53) u56 56),(R (R Z4067 u36 36) u100 100)⟩,⟨Z923,(R u37 Z1969 37),Z3178,Z923⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z989,(R u121 Z2093 121),(R u128 (R u120 Z3298 120) 128)⟩,⟨Z359,Z1213,Z2346,Z3548⟩,⟨(R u15 Z525 15),Z1504,Z2591,Z3907⟩,⟨(R (R u15 Z745 15) u143 143),Z1729,(R u121 Z2937 121),Z4121⟩⟩,⟨⟨(R u65 Z67 65),(R Z1041 u92 92),Z2168,Z3322⟩,⟨(R u1 Z415 1),(R u121 (R u91 Z1265 91) 121),(R u15 Z2386 15),Z3637⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1529,Z2646,Z3938⟩,⟨Z789,(R (R Z1813 u97 97) u100 100),(R u121 Z2982 121),Z4151⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1085 21),Z2256,Z3388⟩,⟨Z470,(R Z1335 u92 92),Z2414,Z3694⟩,⟨(R u15 Z634 15),Z1553,(R (R Z2774 u53 53) u56 56),Z4024⟩,⟨Z822,(R u37 Z1913 37),(R u57 Z3118 57),Z822⟩⟩,⟨⟨Z178,(R u21 Z1145 21),(R u101 Z2310 101),Z3495⟩,⟨Z496,(R u21 Z1456 21),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3811⟩,⟨(R Z697 u142 142),Z1608,(R u128 (R u120 Z2900 120) 128),Z4071⟩,⟨Z929,(R u101 Z1995 101),(R (R Z3183 u58 58) u190 190),Z929⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1001,(R u121 Z2106 121),(R u128 Z3302 128)⟩,⟨(R Z375 u136 136),Z1219,Z2353,Z3561⟩,⟨(R u91 Z546 91),Z1512,Z2606,Z3916⟩,⟨(R (R u15 Z749 15) u143 143),Z1755,(R u121 Z2942 121),Z4125⟩⟩,⟨⟨(R u65 Z71 65),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3327⟩,⟨(R u65 Z434 65),(R u121 (R u91 Z1277 91) 121),Z2390,Z3645⟩,⟨Z596,Z1537,Z2656,Z3946⟩,⟨Z794,(R u37 Z1879 37),(R u121 Z3036 121),Z4166⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1106 85),Z2268,Z3415⟩,⟨Z475,Z1339,Z2435,Z3742⟩,⟨Z671,Z1562,(R u120 Z2791 120),Z4035⟩,⟨Z896,(R u101 Z1936 101),(R u121 Z3138 121),Z896⟩⟩,⟨⟨Z261,(R u85 Z1166 85),Z2329,Z3501⟩,⟨Z500,(R u21 Z1464 21),Z2547,Z3820⟩,⟨Z723,(R (R Z1627 u28 28) u160 160),(R u57 Z2925 57),Z4078⟩,⟨Z936,Z2026,(R (R (R Z3232 u59 59) u64 64) u191 191),Z936⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1015 u28 28) u148 148),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u128 (R u120 Z3307 120) 128)⟩,⟨Z400,(R u120 Z1224 120),Z2368,Z3602⟩,⟨(R u91 Z558 91),Z1516,(R (R Z2616 u59 59) u179 179),Z3925⟩,⟨(R u15 Z780 15),(R (R Z1761 u97 97) u100 100),(R u121 Z2974 121),Z4132⟩⟩,⟨⟨(R u1 Z92 1),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2218,Z3353⟩,⟨(R u65 Z447 65),Z1294,(R u15 Z2395 15),Z3663⟩,⟨Z613,Z1542,(R u120 Z2680 120),Z3952⟩,⟨Z803,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 (R u91 Z3041 91) 121),Z803⟩⟩,⟨⟨Z149,(R u21 Z1130 21),(R u37 Z2278 37),Z3446⟩,⟨Z480,(R (R u91 Z1389 91) u92 92),(R (R Z2457 u44 44) u176 176),Z3747⟩,⟨Z683,(R Z1575 u27 27),Z2823,Z4043⟩,⟨Z903,(R u37 Z1959 37),Z3158,Z903⟩⟩,⟨⟨Z288,Z1188,Z2335,Z3519⟩,⟨Z505,(R u85 Z1481 85),Z2560,Z3854⟩,⟨(R u15 Z729 15),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R Z4106 u36 36) u100 100)⟩,⟨(R (R Z957 u17 17) u27 27),(R u120 Z2047 120),Z3263,(R (R Z957 u17 17) u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u91 Z980 91),(R u57 Z2076 57),(R u128 (R u120 Z3295 120) 128)⟩,⟨(R Z323 u5 5),Z1199,Z2343,Z3545⟩,⟨(R u15 Z517 15),Z1500,Z2588,Z3872⟩,⟨(R u15 Z736 15),(R u128 Z1648 128),(R u121 Z2934 121),Z4114⟩⟩,⟨⟨(R u65 Z63 65),Z1038,Z2165,Z3318⟩,⟨(R u1 Z408 1),(R u57 Z1245 57),Z2382,Z3632⟩,⟨Z576,Z1524,Z2642,Z3932⟩,⟨(R u15 Z785 15),Z1808,(R u121 Z2979 121),Z4140⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1080 21),Z2252,Z3382⟩,⟨Z463,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u15 Z2402 15),Z3689⟩,⟨(R u15 Z619 15),Z1548,Z2753,Z3960⟩,⟨Z818,(R u37 Z1910 37),(R u57 Z3111 57),Z818⟩⟩,⟨⟨(R Z164 u36 36),(R u21 Z1141 21),(R u37 Z2290 37),Z3489⟩,⟨Z491,(R u21 Z1449 21),(R u128 Z2477 128),Z3773⟩,⟨(R Z692 u142 142),(R u91 Z1597 91),(R u120 Z2837 120),Z4068⟩,⟨Z924,(R u37 Z1970 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z924⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z990,(R u121 Z2096 121),(R u128 (R u120 Z3299 120) 128)⟩,⟨Z364,Z1214,Z2347,Z3553⟩,⟨(R u15 Z530 15),Z1507,Z2593,Z3908⟩,⟨(R (R u15 Z746 15) u143 143),Z1732,(R u121 Z2938 121),Z4122⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1044 21),Z2169,Z3323⟩,⟨(R u1 Z420 1),(R u121 Z1268 121),Z2387,Z3639⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1532,Z2647,Z3939⟩,⟨Z790,(R (R Z1814 u97 97) u100 100),(R u121 Z3026 121),Z4152⟩⟩,⟨⟨(R u65 Z118 65),(R Z1102 u150 150),Z2259,Z3390⟩,⟨Z472,(R Z1336 u92 92),Z2420,Z3696⟩,⟨(R Z643 u5 5),(R u15 Z1556 15),(R (R Z2776 u53 53) u56 56),Z4025⟩,⟨(R Z827 u79 79),(R u37 Z1914 37),(R u57 Z3124 57),(R Z827 u79 79)⟩⟩,⟨⟨Z181,(R Z1154 u151 151),(R u101 Z2311 101),Z3496⟩,⟨Z497,(R u21 Z1458 21),(R u121 Z2516 121),Z3816⟩,⟨Z718,Z1609,(R u128 (R u120 Z2903 120) 128),Z4072⟩,⟨(R Z930 u81 81),(R u101 Z1997 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z930 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1011 u28 28) u148 148),Z2117,(R u128 (R u120 Z3304 120) 128)⟩,⟨(R Z376 u136 136),Z1220,Z2354,Z3598⟩,⟨Z547,Z1513,Z2610,Z3917⟩,⟨Z777,Z1757,(R u121 Z2943 121),Z4126⟩⟩,⟨⟨Z88,(R u85 Z1060 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3328⟩,⟨(R u65 Z437 65),(R u121 Z1280 121),(R u15 Z2391 15),Z3649⟩,⟨Z600,Z1538,Z2662,(R (R Z3949 u36 36) u100 100)⟩,⟨Z795,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z3037 121),Z4167⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1107 85),(R Z2270 u100 100),Z3417⟩,⟨Z477,(R Z1340 u92 92),Z2437,Z3743⟩,⟨Z677,(R u15 Z1563 15),(R u120 Z2792 120),(R (R Z4038 u36 36) u100 100)⟩,⟨Z897,(R u101 Z1937 101),(R u121 Z3144 121),Z897⟩⟩,⟨⟨(R Z272 u5 5),(R u85 Z1167 85),Z2330,Z3505⟩,⟨Z501,(R u21 Z1467 21),Z2548,Z3823⟩,⟨(R u15 Z725 15),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z2926 57),(R (R Z4103 u36 36) u100 100)⟩,⟨Z942,(R (R Z2032 u36 36) u56 56),(R (R (R Z3233 u59 59) u64 64) u191 191),Z942⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1018,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u128 (R u120 Z3308 120) 128)⟩,⟨Z401,(R u120 Z1226 120),Z2370,Z3604⟩,⟨(R Z560 u79 79),Z1518,(R (R Z2618 u59 59) u179 179),(R (R Z3928 u36 36) u100 100)⟩,⟨(R u15 Z781 15),Z1765,(R u121 Z2975 121),Z4133⟩⟩,⟨⟨(R u1 Z99 1),Z1076,Z2219,Z3357⟩,⟨Z455,Z1296,(R u15 Z2398 15),Z3665⟩,⟨(R Z614 u92 92),Z1543,(R u120 Z2684 120),Z3953⟩,⟨Z814,Z1905,Z3052,Z814⟩⟩,⟨⟨Z152,(R u21 Z1131 21),(R u37 Z2281 37),Z3449⟩,⟨Z484,(R (R u91 Z1390 91) u92 92),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3749⟩,⟨Z684,(R u91 Z1580 91),Z2824,Z4047⟩,⟨(R Z906 u17 17),(R u37 Z1960 37),Z3166,(R Z906 u17 17)⟩⟩,⟨⟨Z290,Z1190,Z2336,Z3521⟩,⟨Z507,(R u85 Z1482 85),(R (R Z2562 u58 58) u178 178),Z3866⟩,⟨(R u15 Z730 15),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2930 121),(R (R Z4107 u36 36) u100 100)⟩,⟨(R (R Z962 u17 17) u27 27),Z2052,(R u128 Z3291 128),(R (R Z962 u17 17) u27 27)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
