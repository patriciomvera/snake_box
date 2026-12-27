import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2696219 : Store4 := (node (node (node (node (node (lf 57349) (lf 8560081976655523119240) (lf 6376104027) (lf 83572547584016)) (node (lf 918828891648401540) (lf 12148170899) (lf 13208364209916567142438) (lf 16912810024)) (node (lf 12282159251) (lf 12953575607) (lf 16846119099) (lf 16913317990)) (node (lf 12953329821) (lf 1794255) (lf 3326251) (lf 12953329821))) (node (node (lf 9463472261) (lf 15906250925) (lf 12913288357382577635406) (lf 92369177608216)) (node (lf 7674638256168252833928) (lf 105015642742935) (lf 128108541542568) (lf 117659958689846)) (node (lf 119307817394313) (lf 11806492703664571285536) (lf 140203706269886) (lf 119307817394313)) (node (lf 8265006124671490523280) (lf 14027448519) (lf 3342661) (lf 8265006124671490523280))) (node (node (lf 13355786375) (lf 12819226791) (lf 17114587343) (lf 100066027552796)) (node (lf 99516339626131) (lf 35738221912093) (lf 17114718439) (lf 139650862661696)) (node (lf 51131384569869) (lf 15369609413) (lf 3482023) (lf 51131384569869)) (node (lf 1026919682631049348) (lf 123709085556881) (lf 3490135) (lf 1026919682631049348))) (node (node (lf 2751602697) (lf 11879702697) (lf 130307497681093) (lf 15033172003)) (node (lf 47830433718291) (lf 139100905971869) (lf 130857723101360) (lf 15302574166)) (node (lf 999903581619568782) (lf 963883583311200390) (lf 3309861) (lf 999903581619568782)) (node (lf 100617059360903) (lf 188022797295638) (lf 3342703) (lf 100617059360903)))) (node (node (node (lf 1204357) (lf 10994736881380318609442) (lf 16846119067) (lf 12080775184)) (node (lf 11745239183) (lf 103915996881045) (lf 1044962122311188646) (lf 1474627)) (node (lf 14429642887) (lf 17114341567) (lf 139105000063164) (lf 17046683755)) (node (lf 15100813465) (lf 5436448837) (lf 3424567) (lf 15100813465))) (node (node (lf 11074117765) (lf 12684992653) (lf 123710025162959) (lf 10201096216)) (node (lf 10134659219) (lf 104465886920854) (lf 2056427) (lf 12214689846)) (node (lf 972865490711117960) (lf 869299194305052832) (lf 70927023611969) (lf 972865490711117960)) (node (lf 1315075282931302404) (lf 14966972615) (lf 3457353) (lf 1315075282931302404))) (node (node (lf 13355901063) (lf 16040583343) (lf 53332555735073) (lf 117658213859356)) (node (lf 99516339658901) (lf 139101174472891) (lf 17114718383) (lf 15033983072)) (node (lf 720662262378037388) (lf 1630279) (lf 3522833) (lf 720662262378037388)) (node (lf 56628540153895) (lf 1794259) (lf 3211615) (lf 56628540153895))) (node (node (lf 92919001325703) (lf 106114751766697) (lf 128108474179749) (lf 2064419)) (node (lf 47832446984211) (lf 1564735) (lf 2056403) (lf 139652339056726)) (node (lf 18143888220177) (lf 5436399625) (lf 3309863) (lf 18143888220177)) (node (lf 819750800968704134) (lf 122610110881943) (lf 3424633) (lf 819750800968704134)))) (node (node (node (lf 1597587) (lf 128655344124076) (lf 1567303803656044572) (lf 13087408144)) (node (lf 13892968591) (lf 846776247694688404) (lf 860263) (lf 1867956)) (node (lf 18143619768341) (lf 12819292335) (lf 69826438225983) (lf 18143619768341)) (node (lf 106113677893785) (lf 13758931085) (lf 3350935) (lf 106113677893785))) (node (node (lf 13221798021) (lf 4228259887) (lf 15101321423) (lf 15302066200)) (node (lf 14161240211) (lf 12685107355) (lf 16980484301) (lf 13087801408)) (node (lf 12550643867) (lf 565315) (lf 3195139) (lf 12550643867)) (node (lf 99517145063557) (lf 1712209) (lf 3195211) (lf 99517145063557))) (node (node (lf 22541666164743) (lf 35737416622121) (lf 123709622460577) (lf 16912711708)) (node (lf 12147957909) (lf 106115557138605) (lf 131407143362735) (lf 15436636262)) (node (lf 10805797015) (lf 5839052807) (lf 3375385) (lf 10805797015)) (node (lf 88858040197222780681601030) (lf 14564237461) (lf 3490145) (lf 88858040197222780681601030))) (node (node (lf 92919001391241) (lf 12953460909) (lf 1044961022799544484) (lf 105564391079976)) (node (lf 100615582834835) (lf 69823350956087) (lf 1728691) (lf 16913268832)) (node (lf 53328528777233) (lf 1477237857080344584) (lf 3457321) (lf 53328528777233)) (node (lf 57727112241161) (lf 972895731106496662) (lf 3539321) (lf 57727112241161)))) (node (node (node (lf 1409359877) (lf 4094009381) (lf 53332690001999) (lf 16912613392)) (node (lf 7674566190327676371080) (lf 170428463505446) (lf 15638257893) (lf 17047126142)) (node (lf 1261025489527685128) (lf 1581121) (lf 14093889002892771967038) (lf 1261025489527685128)) (node (lf 106113677861009) (lf 7449747535) (lf 3522881) (lf 106113677861009))) (node (node (lf 2617434119) (lf 7449600047) (lf 17114587355) (lf 16912678936)) (node (lf 15944596496389) (lf 12550824091) (lf 130307497500845) (lf 126456722931776)) (node (lf 14698373275) (lf 1728707) (lf 3293443) (lf 14698373275)) (node (lf 125906229502117) (lf 15101206735) (lf 3342667) (lf 125906229502117))) (node (node (lf 22541666164741) (lf 11215841098488869093392) (lf 123709957996704) (lf 12214255651)) (node (lf 12147925125) (lf 139101174472877) (lf 15906709681) (lf 2064579)) (node (lf 14966513807) (lf 118211393151111) (lf 3522841) (lf 14966513807)) (node (lf 127005338443943) (lf 14094467220) (lf 3457383) (lf 127005338443943))) (node (node (lf 112709673787525) (lf 11879653521) (lf 61029808136231) (lf 123156577386536)) (node (lf 14429659287) (lf 106115691405495) (lf 16980599003) (lf 1925348)) (node (lf 53330676293657) (lf 1695949) (lf 3195179) (lf 53330676293657)) (node (lf 10920940892388331913224) (lf 14564384921) (lf 3383707) (lf 10920940892388331913224))))) (node (node (node (node (lf 155655) (lf 1044928033423917192) (lf 16846151899) (lf 85771570872336)) (node (lf 918828892453707908) (lf 12550856883) (lf 131407143297191) (lf 139649252048936)) (node (lf 14429642899) (lf 140200686117047) (lf 16980590828) (lf 139653412798566)) (node (lf 15100813469) (lf 1794243) (lf 3178801) (lf 15100813469))) (node (node (lf 10000343173) (lf 12684992677) (lf 123710025195735) (lf 12080840728)) (node (lf 1204243) (lf 104465887019174) (lf 909419) (lf 123157516910646)) (node (lf 720660063086346376) (lf 869299194305052832) (lf 1148555359906676926) (lf 720660063086346376)) (node (lf 303139) (lf 14966989007) (lf 3227975) (lf 303139))) (node (node (lf 11208351879) (lf 11745419407) (lf 9371954918371161194702) (lf 105563585773596)) (node (lf 10537312403) (lf 1423171021246398492) (lf 16040911055) (lf 14362001475)) (node (lf 85835946946058649289785356) (lf 13758931077) (lf 3514795) (lf 85835946946058649289785356)) (node (lf 1368103) (lf 14027432081) (lf 3539287) (lf 1368103))) (node (node (lf 2751668233) (lf 106114751783057) (lf 125909316706469) (lf 1867811)) (node (lf 30238247673863) (lf 139100905906333) (lf 130857454665904) (lf 126458199326806)) (node (lf 999903581619536014) (lf 1035941177349128326) (lf 3326245) (lf 999903581619536014)) (node (lf 127005875364007) (lf 188022327394326) (lf 3482023) (lf 127005875364007)))) (node (node (node (lf 1597573) (lf 1433773) (lf 1126021967331868826) (lf 100065222246416)) (node (lf 13892722831) (lf 103366241173668) (lf 1071984270166769830) (lf 1597620)) (node (lf 14429905047) (lf 12819325111) (lf 16980476092) (lf 17047576702)) (node (lf 12953329809) (lf 6241787981) (lf 3506487) (lf 12953329809))) (node (node (lf 13221601413) (lf 15906349229) (lf 140202833862871) (lf 13087473688)) (node (lf 10403094675) (lf 855784546461073558) (lf 16980484325) (lf 16912924726)) (node (lf 1269787) (lf 106115624206496) (lf 8657838145) (lf 1269787)) (node (lf 99517413531813) (lf 16040714439) (lf 3490121) (lf 99517413531813))) (node (node (lf 13356032135) (lf 16040452239) (lf 12987084341976450695200) (lf 123155772080156)) (node (lf 10537345173) (lf 103916399665309) (lf 16040714415) (lf 1867843)) (node (lf 846764701413228692) (lf 5839118407) (lf 3227925) (lf 846764701413228692)) (node (lf 56627600613383) (lf 1728659) (lf 3318163) (lf 56627600613383))) (node (node (lf 84122371432581) (lf 97318390276241) (lf 130307497435301) (lf 17046683683)) (node (lf 47832446984199) (lf 35738356244535) (lf 2056371) (lf 15302656096)) (node (lf 35736342732825) (lf 7047094281) (lf 3326247) (lf 35736342732825)) (node (lf 1035923583082487942) (lf 119311441649815) (lf 3449251) (lf 1035923583082487942)))) (node (node (node (lf 106662426886276) (lf 1417261) (lf 1826911) (lf 117657408552976)) (node (lf 82209907356971112272592904) (lf 103366241058964) (lf 7047274537) (lf 15436513382)) (node (lf 13745439023113) (lf 140200551833775) (lf 1720445434923434078) (lf 13745439023113)) (node (lf 123705863938201) (lf 1062963875027648652) (lf 3375425) (lf 123705863938201))) (node (node (lf 1105927) (lf 7449485359) (lf 17114603743) (lf 126454038577176)) (node (lf 7748434236364146507923) (lf 16845873339) (lf 16980484269) (lf 117660629778496)) (node (lf 14698127515) (lf 581699) (lf 3227907) (lf 14698127515)) (node (lf 125906229469349) (lf 6510223439) (lf 3244363) (lf 125906229469349))) (node (node (lf 1677795335) (lf 35737416622097) (lf 123709958062288) (lf 139648446742556)) (node (lf 99516339626117) (lf 106115557138589) (lf 140203773255855) (lf 1925187)) (node (lf 14966595739) (lf 6912794631) (lf 3424537) (lf 14966595739)) (node (lf 88859811084653856798556166) (lf 14497235140) (lf 3514795) (lf 88859811084653856798556166))) (node (node (lf 756688309476966532) (lf 11879686289) (lf 1062975421309026468) (lf 11274838056)) (node (lf 118207768879251) (lf 69823350956079) (lf 137454121795762) (lf 139653010145376)) (node (lf 53330676293661) (lf 1477237857751449608) (lf 3506473) (lf 53330676293661)) (node (lf 10920940892388331929636) (lf 999917878962077846) (lf 3187075) (lf 10920940892388331929636)))) (node (node (node (lf 1409392645) (lf 11879686309) (lf 69825498701911) (lf 139647641436176)) (node (lf 7674638247921714299016) (lf 170428463505430) (lf 128108608659625) (lf 105565330604086)) (node (lf 1261025489527668744) (lf 11806492703664705601584) (lf 140204511707358) (lf 1261025489527668744)) (node (lf 123705863905425) (lf 6375989319) (lf 3547567) (lf 123705863905425))) (node (node (lf 4764917767) (lf 11879702695) (lf 140202699579599) (lf 139648178307096)) (node (lf 1243008891726479364) (lf 9224227824150620029082) (lf 1957999) (lf 12885778496)) (node (lf 981886983818403986) (lf 1859779) (lf 3326211) (lf 981886983818403986)) (node (lf 125906229436549) (lf 123709085573265) (lf 3359063) (lf 125906229436549))) (node (node (lf 1677795333) (lf 11215908654132681342992) (lf 1013431976446263456) (lf 12885426211)) (node (lf 6641530511650192507012) (lf 139101174472861) (lf 130857723298000) (lf 17046683715)) (node (lf 855771900466610318) (lf 127007486173319) (lf 3326235) (lf 855771900466610318)) (node (lf 100616656707719) (lf 14497120404) (lf 3506535) (lf 100616656707719))) (node (node (lf 95118293082253) (lf 12953460881) (lf 1612349146718330950) (lf 15302197288)) (node (lf 100615582834823) (lf 12953575611) (lf 16980598971) (lf 2064612)) (node (lf 53330676293649) (lf 1679555) (lf 3244331) (lf 53330676293649)) (node (lf 97318121824421) (lf 15101272217) (lf 3441023) (lf 97318121824421))))) (node (node (node (node (lf 9518817198302440767492) (lf 1044931881915957384) (lf 14967070875) (lf 9663963152)) (node (lf 1171471) (lf 12282388627) (lf 1071984270166999238) (lf 12215287862)) (node (lf 118209782145171) (lf 12953575599) (lf 139105000063164) (lf 2064491)) (node (lf 10805780625) (lf 1053962173398220994) (lf 3211569) (lf 10805780625))) (node (node (lf 11074084997) (lf 11611185293) (lf 140202833862875) (lf 100065759117336)) (node (lf 1543675923) (lf 104465887019158) (lf 1941739) (lf 15302311990)) (node (lf 972865490711134356) (lf 106115624304816) (lf 8658083937) (lf 972865490711134356)) (node (lf 319523) (lf 16040730831) (lf 3375433) (lf 319523))) (node (node (lf 13355835527) (lf 16040452263) (lf 1843297) (lf 10469531676)) (node (lf 12147925139) (lf 106115557187765) (lf 16040911023) (lf 14362894422)) (node (lf 85837127537679366701088780) (lf 15369543813) (lf 3547567) (lf 85837127537679366701088780)) (node (lf 56628003282983) (lf 15101206673) (lf 3178845) (lf 56628003282983))) (node (node (lf 84122371432583) (lf 12953460911) (lf 130307766132933) (lf 15435874339)) (node (lf 47830433718279) (lf 7084401006900703232156) (lf 129757943038128) (lf 14362173526)) (node (lf 999903581216882830) (lf 4765294601) (lf 3211559) (lf 999903581216882830)) (node (lf 127005338427527) (lf 1540282755446259734) (lf 3252619) (lf 127005338427527)))) (node (node (node (lf 1204359) (lf 1532077) (lf 53332555816989) (lf 105562780467216)) (node (lf 11745222791) (lf 103366241173652) (lf 1071983720075411622) (lf 14362771542)) (node (lf 118209782145159) (lf 140200551866551) (lf 2089087) (lf 17047715966)) (node (lf 15100813457) (lf 6241755205) (lf 3522871) (lf 15100813457))) (node (node (lf 11074183301) (lf 1433647) (lf 15101321431) (lf 117657945423896)) (node (lf 12013707411) (lf 4228358203) (lf 15906676941) (lf 139650191573046)) (node (lf 1270064576834265106) (lf 106115489988768) (lf 3162371) (lf 1270064576834265106)) (node (lf 95119098552453) (lf 13893165199) (lf 3539273) (lf 95119098552453))) (node (node (lf 7305658333200028598407) (lf 8781505959783715618958) (lf 12987084341976450596896) (lf 15302098972)) (node (lf 99516071190661) (lf 139100906021045) (lf 140203773452495) (lf 1867971)) (node (lf 846763051944411276) (lf 6912860231) (lf 3277077) (lf 846763051944411276)) (node (lf 56628540203047) (lf 14698602707) (lf 3375457) (lf 56628540203047))) (node (node (lf 92918464454789) (lf 11879686313) (lf 1062977070778040516) (lf 12080971816)) (node (lf 10256777044238822162438) (lf 69823350956091) (lf 1859795) (lf 126458870415456)) (node (lf 53328528777241) (lf 1477237857751449668) (lf 3375401) (lf 53328528777241)) (node (lf 1384489) (lf 999917878962176198) (lf 3473785) (lf 1384489)))) (node (node (node (lf 1089541) (lf 3288703013) (lf 53332690034775) (lf 123154966773776)) (node (lf 82209907429036952849055752) (lf 1499191) (lf 7047274537) (lf 1474667)) (node (lf 1261025489527685140) (lf 17114325175) (lf 1720445434923434046) (lf 1261025489527685140)) (node (lf 106113677893777) (lf 1695823) (lf 3440961) (lf 106113677893777))) (node (node (lf 1543577607) (lf 4228243495) (lf 140202699612375) (lf 10201423896)) (node (lf 1220629) (lf 12819325083) (lf 139104127590605) (lf 123158187999296)) (node (lf 12550627475) (lf 1614019) (lf 3252619) (lf 12550627475)) (node (lf 125905424130181) (lf 6510223437) (lf 3260747) (lf 125905424130181))) (node (node (lf 2751537159) (lf 35737416605737) (lf 1013431976446263456) (lf 11274616867)) (node (lf 10537312389) (lf 139101174472885) (lf 9372022478413690945710) (lf 1597547)) (node (lf 10805764239) (lf 98531217821735768159698950) (lf 3473689) (lf 10805764239)) (node (lf 100617059377319) (lf 14497235092) (lf 3539297) (lf 100617059377319))) (node (node (lf 1155085) (lf 106114751733905) (lf 1062977070777794724) (lf 13087604776)) (node (lf 10268893319) (lf 69823216705591) (lf 25233981544) (lf 15436906598)) (node (lf 35736342700049) (lf 1477237857751433224) (lf 3522857) (lf 35736342700049)) (node (lf 10920940888539839889416) (lf 999917328870719638) (lf 3219847) (lf 10920940888539839889416)))) (node (node (node (lf 2483200005) (lf 12685025453) (lf 69825498701903) (lf 85772107743256)) (node (lf 7674638256168252850316) (lf 170427993604118) (lf 15638257833) (lf 12214362166)) (node (lf 119307817394327) (lf 11806492703664705601568) (lf 140204511707326) (lf 119307817394327)) (node (lf 123708011454617) (lf 7449731143) (lf 3178821) (lf 123708011454617))) (node (node (lf 10134560903) (lf 12819243183) (lf 14967038159) (lf 92369446043676)) (node (lf 99516071190675) (lf 1548349) (lf 69826438291503) (lf 15772155968)) (node (lf 1286173) (lf 1613893) (lf 3350935) (lf 1286173)) (node (lf 810742502202318980) (lf 14027448465) (lf 3424599) (lf 810742502202318980))) (node (node (lf 22541666230281) (lf 106114751783081) (lf 123709555343520) (lf 1597475)) (node (lf 1237015) (lf 103915996946589) (lf 130857723297968) (lf 17047249022)) (node (lf 999887088542466190) (lf 127008023044231) (lf 3522845) (lf 999887088542466190)) (node (lf 127005875314855) (lf 1761367) (lf 3211631) (lf 127005875314855))) (node (node (lf 112710479126669) (lf 12282405043) (lf 1612349146718330918) (lf 126455112319016)) (node (lf 118207768879239) (lf 140200686117051) (lf 17114816731) (lf 17047519358)) (node (lf 10805813401) (lf 1794253) (lf 3260715) (lf 10805813401)) (node (lf 792726454291169416) (lf 123159866687640) (lf 3506559) (lf 792726454291169416))))) (node (node (node (node (lf 1106053) (lf 1044931881915941000) (lf 14698569883) (lf 92368640737296)) (node (lf 9731956871) (lf 103915996995749) (lf 1071984270166999206) (lf 12886376512)) (node (lf 12282159239) (lf 140200686117039) (lf 16980590780) (lf 2064619)) (node (lf 12953329817) (lf 1679437) (lf 3359031) (lf 12953329817))) (node (node (lf 13221568645) (lf 15906218149) (lf 15101321435) (lf 105563317338136)) (node (lf 1812127763) (lf 100617260679318) (lf 1958123) (lf 126456051843126)) (node (lf 972861642219094152) (lf 106115624304800) (lf 8658083905) (lf 972861642219094152)) (node (lf 1351717) (lf 14027448463) (lf 3424585) (lf 1351717))) (node (node (lf 11208417415) (lf 12819226767) (lf 53332690051153) (lf 13087506460)) (node (lf 86321931657349) (lf 106115557187741) (lf 17114718415) (lf 15033172035)) (node (lf 103914654638235) (lf 1026932878448541828) (lf 3383707) (lf 103914654638235)) (node (lf 30239321546759) (lf 1761491) (lf 3277149) (lf 30239321546759))) (node (node (lf 92918464454791) (lf 11879702673) (lf 130307766132901) (lf 1925155)) (node (lf 47832447000599) (lf 9298023808194401632412) (lf 2056419) (lf 16913186902)) (node (lf 1318945) (lf 7047094343) (lf 3227943) (lf 1318945)) (node (lf 127005875298439) (lf 122610110881991) (lf 3375481) (lf 127005875298439)))) (node (node (node (lf 1597575) (lf 1532079) (lf 53332555702301) (lf 9664225296)) (node (lf 13892706439) (lf 99517749035156) (lf 1908841) (lf 15033860192)) (node (lf 1253401) (lf 17114325179) (lf 70927023726655) (lf 1253401)) (node (lf 15101075617) (lf 15906480325) (lf 3277117) (lf 15101075617))) (node (node (lf 13221666949) (lf 3288719399) (lf 140202833862863) (lf 123155503644696)) (node (lf 12013756563) (lf 12819341499) (lf 15906676909) (lf 12885450816)) (node (lf 10537361555) (lf 1597507) (lf 3187075) (lf 10537361555)) (node (lf 125905692598437) (lf 16040845519) (lf 3162443) (lf 125905692598437))) (node (node (lf 1122313) (lf 1450033) (lf 12987084341976316379168) (lf 126454307012636)) (node (lf 10268876933) (lf 139100906021021) (lf 140203773452463) (lf 15435874371)) (node (lf 846764701413179532) (lf 6912925767) (lf 3277079) (lf 846764701413179532)) (node (lf 56628540137479) (lf 14430134419) (lf 3440993) (lf 56628540137479))) (node (node (lf 92919001325701) (lf 106114751766673) (lf 1062977070778040484) (lf 100066832859176)) (node (lf 10268893331) (lf 35738356211759) (lf 1859763) (lf 15033262176)) (node (lf 35736342732817) (lf 1477224662940811272) (lf 3424553) (lf 35736342732817)) (node (lf 26940786663433) (lf 999917878962176150) (lf 3506553) (lf 26940786663433)))) (node (node (node (lf 872488965) (lf 4094042157) (lf 69825498701915) (lf 15302000656)) (node (lf 6493974569610265067656) (lf 34638307581975) (lf 860201) (lf 2064564)) (node (lf 1261021641035644936) (lf 17114325167) (lf 1720445434923302974) (lf 1261021641035644936)) (node (lf 123708011454621) (lf 5436465223) (lf 3506497) (lf 123708011454621))) (node (node (lf 2617319431) (lf 7449468967) (lf 14967070935) (lf 15771828248)) (node (lf 15944596496403) (lf 16845889723) (lf 139104127590573) (lf 15302393920)) (node (lf 14698111123) (lf 1630403) (lf 3260675) (lf 14698111123)) (node (lf 99517413499013) (lf 6510223377) (lf 3293515) (lf 99517413499013))) (node (node (lf 13745036271621) (lf 35737416572945) (lf 123709958062240) (lf 1474595)) (node (lf 12147990677) (lf 106115557073053) (lf 15906709713) (lf 2064451)) (node (lf 10403111055) (lf 127008023109831) (lf 3490073) (lf 10403111055)) (node (lf 96218610196615) (lf 118761350267028) (lf 3359079) (lf 96218610196615))) (node (node (lf 86321394720901) (lf 12953460905) (lf 1892455) (lf 117659019165736)) (node (lf 12282175639) (lf 69823216672815) (lf 17114833147) (lf 1867883)) (node (lf 53328528744465) (lf 12175328519692063703106) (lf 3162411) (lf 53328528744465)) (node (lf 10920940892388331929608) (lf 15101272279) (lf 3359103) (lf 10920940892388331929608)))) (node (node (node (lf 4630683653) (lf 11879686285) (lf 69825364418639) (lf 10200834072)) (node (lf 7674638256168252850312) (lf 1396149973036613654) (lf 15638241449) (lf 13087719478)) (node (lf 119307280507017) (lf 11806492703664705503264) (lf 140204511576254) (lf 119307280507017)) (node (lf 123708011454609) (lf 7449862223) (lf 3293509) (lf 123708011454609))) (node (node (lf 11208302727) (lf 16040468655) (lf 17114587351) (lf 12080873500)) (node (lf 10268876947) (lf 35738222026781) (lf 13503516619794991923246) (lf 16913006656)) (node (lf 51131384569877) (lf 1459208065340948484) (lf 3449251) (lf 51131384569877)) (node (lf 1026915284316102788) (lf 15101206733) (lf 3473751) (lf 1026915284316102788))) (node (node (lf 1677860873) (lf 97318524493969) (lf 15504023779) (lf 14362001443)) (node (lf 30238247673875) (lf 139100905971885) (lf 1071986469257216176) (lf 123159664394326)) (node (lf 999903581619568790) (lf 1035945575865442498) (lf 3178789) (lf 999903581619568790)) (node (lf 127004935774343) (lf 188022797295686) (lf 3285391) (lf 127004935774343))) (node (node (lf 112711552868493) (lf 12550840499) (lf 1612345848116068390) (lf 11275165736)) (node (lf 118209782161559) (lf 106115691372719) (lf 17114816699) (lf 15435915366)) (node (lf 10805813393) (lf 1695939) (lf 3309867) (lf 10805813393)) (node (lf 1044931881915957412) (lf 1794139) (lf 3539327) (lf 1044931881915957412))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa4a387c34f07bd 0x6de06981b705ba 0xa4a388c27d0549 0x842389c0d30362) (w 0xa3217ec2fd060e 0x17e42dd430785a6 0x11fa2d2c5a50e2b 0x15062df85410bb2)) (q (w 0x154438bc5f90b0d 0x13bc24347198536 0x1c7607381148e37 0xf54255802f068d) (w 0xf2427c850307a6 0x1c8638a85508e3f 0x16f429f85fb0a2d 0x1c8e27483d48a7f))) (q (q (w 0x13dc28147258a06 0x17de2fc85f68e4f 0x1ca607780f50025 0x4ea395c53f07c1) (w 0x1a42396c2850506 0x1afa397c6970956 0x842398c6f1031e 0x141a17dc2fb060a)) (q (w 0x3441ea473389ee 0x1cde25587268e6b 0x1afc36087398d6e 0x1a0439b867a8e77) (w 0x16c239fc6830e7b 0xb5439947418bea 0x1d16295844c8e87 0x141a3a3c5270a2d)))) (q (q (q (w 0x147a3a4c4f705be 0xc54152474b8612 0x1d3e255846c8e9b 0x17f22e8c5d30ba1) (w 0x13dc28245438a86 0x1d4617885168bfb 0xcb23a9c2690421 0x161c14c475584ee)) (q (w 0x1d66255850a8eaf 0xddc2bf85cb0b6d 0xa04146475b8412 0x9dc192475d818a) (w 0x1d8616a85068ebf 0x16023b1c2bd0a0d 0xf522c0c2090a7a 0x76c1544765878e))) (q (q (w 0xbf419247678602 0x141a3b4c2d50356 0x13ec108476b85c2 0x1dbe10d82108edb) (w 0x4a3b8c4b10a15 0x13dc3b54773825e 0x1dde170828c8eeb 0x8423bcc1d50551)) (q (w 0x674343430d861a 0x9dc103477b8d1e 0x17ac2f4477d8366 0x175a3bfc5950bd3) (w 0x12ac26d47818bf2 0x1e1627c840a8f07 0x8022bfc57f0411 0x9b427247878366))))) (q (q (q (q (w 0x16ec1f047898966 0x1b1439445bb8a8e 0x59c190472981f2 0xd141eb478b849e) (w 0x1e3e17882988f1b 0x16f23c8c50109e5 0x1e562fd87938bd6 0x169e2e785eb0b4d)) (q (w 0x16222e7c4f70a35 0xa642c4c5fb0bd6 0x18430047978a2e 0x1e6e16f82108f33) (w 0x1e6a2b7c5eb0add 0x9f414742cd859a 0x1e7620d83de8f37 0xc7a3cfc1330815))) (q (q (w 0xb8c10847a185e2 0x14f429d42cf859e 0x14f614080b28a77 0xa3418582230421) (w 0x1e8e13e8711051e 0x1e96280828309e5 0x162c3d3c5d30b81 0x1eae14182108f53)) (q (w 0x136a3d6c4ad08d9 0x8423d7c4e30442 0x1ea414e47b189fe 0x138c12783208f53) (w 0x16ae2e985aa8f67 0x4622acc5450ab1 0x14cc00247b581ba 0x151c3ab45338a6a)))) (q (q (q (w 0x90411d83248a6b 0x1ede098815e8eaf 0x4523c8c3cd0f21 0xec426f47b981ba) (w 0x1ef6031863c8f77 0x1efe0f187ab0549 0x13ca3e0c27d0515 0x8443df8283056e)) (q (w 0x15142ba47c383c6 0x15162a2858c8aeb 0x764108458d8532 0x1f1e0dc87c08f8b) (w 0x1f260d3833d08e1 0xdc22bdc57b0411 0x16cc1bb47cb80c6 0x1f3616282108b67))) (q (q (w 0xb2e16e82cb0421 0xb7627e84390f3d 0xa323e7c4ab08dd 0x178c2d447d18446) (w 0x151c2c3878e8b53 0x18c02f86068fa7 0x1f5e25b846e8fab 0x1f660bc816d0c85)) (q (w 0x14b6297852d0009 0x15c2297c7a907c5 0x1ea62aa85718bc6 0x1c7638e872107c5) (w 0x150e2e085430a25 0x4622e0c4a90f61 0x17ac2a9472181c6 0x1ec627b851c8aa7)))))) (q (q (q (q (q (w 0x157a3edc05b0235 0xd1423847dd8be6 0x1f8603181188fbf 0x151e2a385870539) (w 0x2722c3c12f0295 0x1dc3b947e380f6 0x1dce1e8814f0296 0x58a3f2c2730139)) (q (w 0x2d41ec47e78602 0xf2c14284f28fd3 0x1fb609780b28fd7 0xc3c29147ef8186) (w 0x17e62fc856c8fe3 0x52a3f9c071013d 0xf1c1f747f58266 0x17ac2de879c8fef))) (q (q (w 0x1d042e445bd8bf6 0x1fc2210c42106ee 0x3741f145c989fe 0x1d0612b83208bd7) (w 0xb9a3e6c2d10f99 0x9e43f947f18446 0x1fe61e383d68fe7 0xcac19382630f99)) (q (w 0x13ac10d828a8ff7 0xcaa3fec2210a0a 0x22404f47ff84ca 0x200e26782109003) (w 0x1fe2402c42907d9 0x1f742bb47f987ee 0x1f323eec2090352 0x842403c2d50e0e)))) (q (q (q (w 0x147a163c2c705ae 0x9c410848098866 0x2036138832c9017 0x83413f81bf0515) (w 0x204601881be901f 0x121a2d2c5a506e1 0x94147481388be 0x1f3240ac0cd0252)) (q (w 0xb44406481784ca 0xcb413882fa901b 0x178c2ec4819864e 0xee4214845a8bb3) (w 0x175e2fc85d68bc7 0x145a2fcc3490919 0x374153481b85d2 0xabc3f8481d8386))) (q (q (w 0xcaa3f8c28f051a 0x1f3417d881f8476 0x9bc17d482185a2 0x932411c327065a) (w 0xbec13188258112 0x208c16887cd1042 0x209e275828c9043 0xcb417c82ff1015)) (q (w 0x78c151480b864e 0x20ae17c82109053 0xf82416c1310575 0xc0c15147958f2a) (w 0x20c61fb87f6905f 0x20ce01180250525 0x1dba41ac4ab0a09 0x104244476f847a))))) (q (q (q (q (w 0xa4c13f876e906f 0x58a41cc32d051a 0x3441eb483b811a 0x20fe17e87fe907b) (w 0x146a420c4ef0515 0x13bc147451b8982 0x20f61e3883c9087 0x122229dc53b0009)) (q (w 0xa9a422c45f0932 0xbfc3e64847807e 0x58a424c32d0656 0xc4c186484b8112) (w 0x21360dd828e861b 0x1474427c2450545 0xa9a428c4f70626 0x214e13e87110482))) (q (q (w 0xa3a42ac4fb0422 0x10ac1f747d18fa2 0x16662cd859890af 0x11fa42cc30d0e21) (w 0x214c3d1485b869e 0x217618187108f47 0x217e13e88510599 0x218601f8043012d)) (q (w 0x63c431c2fb0655 0x219e02382a290cb 0xb2410882ff0ffd 0xb2410847ff85b2) (w 0x117c242486985b2 0x21b601383d690d7 0x1702437c3010551 0x21c6290851f0992)))) (q (q (q (w 0x12cc2558811051d 0x1cd41ed872509e2 0x1d32408c0d107f6 0x202a439c27d01ee) (w 0x11ca40bc849102e 0x21d6281884989ce 0x1704108830f0a3d 0x13ac252850490ef)) (q (w 0xb54193828d1072 0xa411281be9073 0x135625384d490f3 0xd8a1afc33706bd) (w 0xcdc1b04363866e 0xd1e19a834686c3 0xc1a41ec3f91079 0x6940e840c98192))) (q (q (w 0x74e0d281d283a3 0xd52183c331067d 0x128c25f433f8666 0x6a60d181a886ab) (w 0x1ff225fc1070ecd 0x62c411476785be 0x1c7e1c1871e8ffb 0x1dca410c18b1041)) (q (w 0x14e40024773866a 0x14c629880048a73 0x822002c5370009 0x15e410445378aee) (w 0x8262be82088aef 0xdda2bcc5af06ed 0x16d41bb457d8b62 0x16c62db83768b5f))))))) (q (q (q (q (q (q (w 0x155a1bbc5b906ed 0x166c2ae45578ba6 0x15262cd85488abb 0x15e229bc5f30a6d) (w 0x17d429845798be6 0x15de2fa85768a63 0x152a2bec5f50af9 0x17942b3454b8bca)) (q (w 0x166e2f285a28acf 0x822002c5df0009 0x177c2d742098bbe 0x167e2e5859e8b47) (w 0x16c229cc5cb0a71 0x16442b145af8b96 0x156e2c8855a8ac7 0x4a2b5c5910ad5))) (q (q (w 0xce4009437f86fe 0xcd619a80128673 0x4a2c8c65d0025 0xcbc00945b18daa) (w 0xcde19b8012865f 0x4a19dc33b0025 0xe0c009437b86f6 0x16d633a80128707)) (q (w 0x4a2dbc6cd0025 0x1b6400945b98d62 0x174e36e80128b97 0x4a2efc6c50025) (w 0x1b4400945e58d3e 0x17d631580128be7 0x4a315c6c90025 0x1844009465d8d16)))) (q (q (q (w 0x4e32380128c23 0xe12008c0110709 0x3c1c2400b8016 0xe163df82a8801f) (w 0x1dca323c37d0e3d 0x940df467582fe 0xcd2345c28f0fa2 0x122234fc0fb01e2)) (q (w 0x151414d46b183ba 0x13ec13682e48d8b 0x12ac285850309ca 0x12bc17342e5893e) (w 0xa4c147846f04fe 0x1b2624f81b31086 0x1b3625683bf09b5 0xc72368c30d0549))) (q (q (w 0xd3c34946d58efe 0x127426084dc8db3 0x1c7e0d8828e8dbb 0x149c386477384fa) (w 0x208e1dc84528f7f 0xf2c19a487b885e 0x21fe1ed873510fb 0xc9c131826f1055)) (q (w 0xbfc195482b865a 0x20ac43482631103 0x220e19e83d89057 0x21860868861054d) (w 0x9fc442c02d0515 0x8f4108880f901e 0x20e419683270ece 0xa4c43c814e8ecf))))) (q (q (q (q (w 0x141c110876c90f3 0x13dc28f42218a16 0x1d9e16a87668edb 0xa340168227037d) (w 0x142c28384eb0516 0x9fc407828c910f 0x9bc1318210901f 0x222606f853284df)) (q (w 0x46a445c4170a2d 0x9fc416488d8172 0xca413784fb105b 0x46414b81f6911f) (w 0x6940d181f2852f 0x10dc1e6879e9123 0x40c059489389f2 0x4bc14083cf112b))) (q (q (w 0x156414b43cf8182 0x142a742978aea 0x38c29d40ed81da 0x225e06f829a8a9f) (w 0x9f408583010549 0x226e2b885ec9133 0x45244ec4170895 0x1db240ec1f3103a)) (q (w 0x13ec283489f887e 0xb0c104858e9143 0xb0e184876c8413 0x38c002c0050a99) (w 0x7e444b801d0176 0x151414b811b0232 0x22722a6c5750ab2 0xe44041458f881a)))) (q (q (q (w 0x69c05a881c913b 0x207613e87c1051a 0xa44451c031068d 0x142c1ec84eb071e) (w 0x22961e380d70a0e 0x229e06f80b70229 0xcba454c1c908fd 0xf52455c0c501b2)) (q (w 0x2dc29c48ad81ae 0x3c00885b8915f 0x1dc05048b18016 0x2c00785d29167) (w 0x1ec04b48b58e16 0x226435248b7810e 0x38c44448998d6e 0x46405c854e9113))) (q (q (w 0xd1a2a7c11b114e 0xf641c888b98056 0x14521c8c0d7029e 0x146245dc2310466) (w 0x7d2118c2310466 0x156402881190072 0xb5445248bd8aea 0x96c29b8582917f)) (q (w 0x230617a829884b7 0x2092461c27d0519 0xc543b648258622 0x4640f7829c918b) (w 0x46a0f7c5590a8a 0xbac2bf48c7803e 0x43408285ca9193 0x1600280ba9197)))))) (q (q (q (q (q (w 0x11ea466c1a70525 0x231a1cfc39b073e 0xb4c32848c780b2 0xb5446148cf85aa) (w 0x234e2ac85f091a3 0x138a46ac43f0e19 0x18c0fa48d78982 0x236e1d985b291b3)) (q (w 0x104246ec2d50f81 0x168c29985c7016e 0x12cc17d48df8b66 0x238e275850691c3) (w 0x144a472c2d50522 0xbb43a348e78946 0x23ae46984f491d3 0xf62476c7430db5))) (q (q (w 0x18c1b948ef878e 0x11341cc851291e3 0x29400248f3883a 0x23de018833491eb) (w 0x229247cc3b706e9 0x3142db48fb85c2 0x29405c80ec91fb 0x1b2c33180630236)) (q (w 0x157c1d9857891ff 0xec45e81a906e6 0x1f8447f800100a2 0x23ec326840d081e) (w 0x17c42f785590b56 0x1bdc295825509ea 0x12cc0df48fb8d96 0x2374468802d0a16)))) (q (q (q (w 0x23ec47fc6b705aa 0xe4247dc1ed0d4a 0x24061e382e102fe 0x4fc29c88c90639) (w 0x1934031811b0172 0x1f8406f80e31202 0x185c2f885990ab2 0x95c128825509ea)) (q (w 0x1b2c33186f70a56 0x14cc02c854e827f 0x23cc07185b306ee 0x17dc2e887e1114e) (w 0x17c42f385ef0ab2 0x1494206840f09ea 0x1ccc45286fd0c9a 0x23ec09f86b705aa))) (q (q (w 0x4fe36586630dee 0x1bea390c0510e41 0x2384447413f827e 0x185c170888f8a16) (w 0x5e40bb864d0d6e 0x1bec09f816702da 0x231c183413f8df2 0xd2403183b506e2)) (q (w 0x1f82453c3c707ea 0x22f429d48c981ba 0x46c46380a50352 0x18c1b885630232) (w 0xfd445383490b42 0x156436586631192 0x740fa48bd878e 0x9540bc88bc918f))))) (q (q (q (q (w 0x13d42f785ab0be2 0x112c22784130a56 0x5e427a85ef0ba2 0xd741fa48bd8a56) (w 0xf3c0e485b70dea 0x153c00e864d03ea 0x14ec00a80590236 0x37439086cb0cc6)) (q (w 0x1684453401d81be 0x104c1e380dd003a 0x1744225844f03de 0x17bc2ac85750b56) (w 0x22f444c84f50be2 0x4400785b6803b 0x1d0c37e41ef8016 0x1bea44cc5250df6))) (q (q (w 0x740b6864d117e 0x4fc45e86b71132 0xebc21a81ee803b 0x12cc17e87b10eda) (w 0x1bf416a85fd0962 0x4fe37c85250df6 0x23ba2fec4c10a45 0x3642e54899867a)) (q (w 0x13d444d81f8914f 0x22f62d585ee9137 0x233245fc4c10915 0x232608d81f9016a) (w 0x23361e380d707b1 0x14ac190877f09e9 0x23ee08582aa91c3 0x23262ac85751191)))) (q (q (q (w 0x1afa35ec6bd1161 0x23543a548b18a56 0x107428b474b8e1a 0x240e26385ce9203) (w 0x8422ecc5d90bd9 0xef404e4905901e 0x1ccc37d49078116 0x740bc88e1057a)) (q (w 0x8643ee49098d6e 0xaac02c81c303e6 0x1a9413e810b1192 0x242437e82f105e6) (w 0x15d418f82e9055a 0x13d415e85f10b32 0x1adc295817911c2 0x7ce33186f7003a))) (q (q (w 0x60443882710651 0x1d0c37d42198612 0x1a94031854c8fbb 0x198c32682d3103a) (w 0x15362ba85590d96 0x7242f0c5e106a9 0xa5c0fb854f0a2a 0x1b2c331854d00c6)) (q (w 0x84411685750ab2 0x141c25984fb11e6 0x207435286f90a16 0x1bec2ba855905aa) (w 0x17dc2f887dd0dfa 0x13d42f785d10bce 0x223c37d413f827e 0x5dc30b82d30df2)))))))) (q (q (q (q (q (q (q (w 0x4fc0b3816d0c9a 0x7624b801d03e6 0x4fe12882550afd 0x7ce26281e3090d) (w 0x1b8214bc2ff0649 0x139c291401d803a 0x153e06283d48a9b 0x22623eec3c707e9)) (q (w 0x207608d8371016a 0x223e3ad82ed0a2d 0x1422464c2cd1209 0x1c5c14d490589f6) (w 0x242e17e88709213 0x24362aa85a906e9 0x7d2487c4f90a0d 0x12cc28545d78bae))) (q (q (w 0x244e0e481f49223 0x21da2ebc5d708fd 0x1d243b685cf0492 0xb342598504922b) (w 0xcf41b849178422 0x246e00788f69233 0xa6a48ec00b068d 0xc5c438491f85e2)) (q (w 0x107420b85ae9243 0x107420b85b29247 0x1c2c00888b4883b 0x1ea63d481188e17) (w 0x1f3245ac3ab0a45 0x1ff441087fb0492 0x99410847fb8316 0x1d2417e427184e2)))) (q (q (q (w 0x249613883249043 0x374493c34907e9 0x24ae1ae83f09253 0x24b606b80d90025) (w 0x24b2497c0c5066d 0xbc4484492d818a 0x121412281e89213 0x221414649318912)) (q (w 0x24ce03e814e910b 0x27249ac4b10e4d 0x147249bc2670112 0x20a228ec4c9062e) (w 0xb2c14649398622 0x203c492493b81ae 0x23e602f88f8901f 0xecc1b6839b0899))) (q (q (w 0x24961a483ec8737 0x113249ec38f068d 0x73414c439f873e 0xe5c23d493f85de) (w 0xe7e1cf83998732 0x2506199833106d9 0x8604f80210139 0x17ba4a1c1d50545)) (q (w 0xedc22649458ba2 0x374154494782ee 0x252e25585029293 0x20da3ffc7ff1015) (w 0xbf41934837807e 0x124433e494d901a 0xc423481be929f 0x49401e812892a3))))) (q (q (q (q (w 0x254e4218470807b 0x255625781b908dd 0x25a4abc45f08dd 0x213a4acc0890476) (w 0x41c2da42498492 0x219c388484f8202 0xb6c399486784fa 0x384072853a92b7)) (q (w 0x1d924aec37707c2 0x8ec0f5495f87ee 0x67e0cf882a92c3 0xa62415c0d31099) (w 0x39c1f14963834a 0x259e02f860e92cb 0xccc1d883c506de 0x259c08c49698662))) (q (q (w 0x25ae38b85e692cf 0xf524b6c45f09e5 0x452017c3d3005e 0x22ac1ea496f82f2) (w 0x25ce055832e92e3 0x170a4bac33312c9 0x132429046c58d8a 0x25ce067897292ef)) (q (w 0x13c339877d0d95 0xdb41b7848f092e 0x1cd23bec3310666 0x12ac365497987f6) (w 0x10244bec50312f7 0x1a224c0c6d712ff 0xf1422c497192e2 0x13dc3b586889307)))) (q (q (q (w 0x1b2a4c2c2f10db6 0x1a2414889878376 0x1b4c4bb89169313 0x13dc4be498b89ee) (w 0x1b6c4c7c6d7131b 0x6cc149499185e2 0x124c28d86ce9327 0xb8409d499589ee)) (q (w 0x106c29f49978562 0x1b6a4ccc3330f3a 0x26444cc898d931a 0x1b5c34e86af0a56) (w 0xf1c1fc89709323 0x25c636389910d86 0x1b2a4c8c8bd06e1 0x1a2443f899b868a))) (q (q (w 0x25c44b983fb07b6 0x25c6217852090ff 0x2c197499d898e 0x26861dc899f8022) (w 0x268e15882d30275 0xcbc4d189870525 0xb5436b498792e6 0x25cc4c380af051a)) (q (w 0xccc24b837092e7 0x125c33949878662 0x269611381bc9347 0x2682454c3331151) (w 0x23b436b49a1877e 0x25cc34448ed8a4a 0x142a43fc98110fe 0x1b2c36b83d908d6)))))) (q (q (q (q (q (w 0x261c45e84f492e7 0x25ca4d3c063092e 0x22ac0dd832f0162 0x2c636586d705aa) (w 0xa04197834507b1 0x22ac058829109e2 0x2c636b86cb05aa 0x1482498c3571261)) (q (w 0x14124b9c4c70882 0x26a625b84f705b2 0xcba4d5c2b10a0d 0x1a224d6c0ab01aa) (w 0x127c3ef40b18162 0x2bc0558776935f 0x245c18b898a8eef 0x13dc09a84331317))) (q (q (w 0x149c29586db0d8e 0x1b4c4c541358da6 0xaf4146498b89ee 0x26ce35789b1863a) (w 0x1b3a4c6c2f11319 0x12ac237845f0922 0x13d424789a30366 0x26344d985950bd2)) (q (w 0x19140b581350d96 0x1a7443f86290eee 0x2ac36b80b10d5e 0x1a22057c689015e) (w 0x25f42758989132e 0x2c61978645135a 0x1a2409ac8ab0519 0x4f409d82b90562)))) (q (q (q (w 0x2bc05880af1302 0x4ea057c9810dae 0xf1c01740b19356 0x147627b851c8573) (w 0x1b1607386c512e9 0x1dde1f783a907e1 0x48a43fc19d0249 0x1c724c0c18500e2)) (q (w 0x1c76073833302da 0xc7a454c4951151 0x1b4c4d0498984ae 0x265e2d48370931b) (w 0x26861f6804907dd 0xfd24d1c3a3001d 0x11c1f849ab8212 0x26b61df845c87e3))) (q (q (w 0x114a4d9c4bb0915 0x10c422949b58826 0x26e602f8118936f 0x259e0b3818d12cd) (w 0x14ba4ddc2f11331 0x9e427149bd8392 0xec41db84bb0c1e 0xcc4199836d08f6)) (q (w 0x27060348204937f 0x1b4c17d883b0421 0x270e1ac83f49077 0x271627d84090275) (w 0xf1c1fc87350d11 0x27262748506938f 0x13dc00684050161 0x101620383d48163))))) (q (q (q (q (w 0x2c428282b11315 0x1b6c27b87750956 0x20e2058c52b1376 0x34405886af030e) (w 0x1b0c36b86cb0d12 0x101e34e80af138e 0x264a41cc5e709e9 0x262e36b86cb05aa)) (q (w 0xedc4a385a70ef9 0x169c3fd860e8b4f 0x18a434488ed0da6 0x344e287608b4f) (w 0x142c25b883a8efb 0x1df40c08131114a 0x1b5c20982d50212 0x2d44c5477d8d12))) (q (q (w 0x19144ca871d0ce6 0x1b5c344895b09ea 0x106c38a86db0bce 0x104c3be86c312ea) (w 0x1b6c16186d68c8b 0x169c20986450a4a 0xb8434442c38c52 0xfd41ac800f0ee2)) (q (w 0x4244e284e90da6 0x1dc22d3c409001a 0x17fc2cc831d057a 0x104c21e8751001e) (w 0x102436d82f10b4e 0x5e429586d309ee 0x25f431482c30d5e 0x2bc34e84070dae)))) (q (q (q (w 0x1b2c05886888813 0x1abc36b84090d86 0x1a7405784070586 0xac44bf813a8163) (w 0xb0e00689c50a0e 0xe3c4d14407815e 0x13a4281845d08ae 0x32c20283d507b6)) (q (w 0x2bc369819307f6 0x101605886c7080e 0x1b2a204c9850d89 0x102435782db0eb2) (w 0x1a7420384050c52 0x10141fb86c2880b 0x2682203c0b10d8e 0x51c283440989d2))) (q (q (w 0xb0c203840908ae 0x2c436384050d86 0x2c4363842d015e 0x2112057c4050d86) (w 0x1244367835d03be 0x2be05786d68163 0x259c36d843308b1 0x1514073829b05e2)) (q (w 0xccc4b285c30ab2 0x25942df85a912d2 0x1a7419983f70d86 0xb0e13b84e4828f) (w 0x1a24202c2d50eb1 0x101e35786d70d96 0xfec3144147828e 0x2d43924147828e))))))) (q (q (q (q (q (q (w 0x1b5c2ac84ab0236 0x125c03183710b5a 0xcc60b383310666 0x6cc23784ab0dad) (w 0x62431483310ce6 0x3c4c64331828e 0x1b5c255850309f2 0x1b4c22e83bf0772)) (q (w 0x1b5a198c1470662 0x13b41e984610a06 0xcc60a3833109ce 0x18a4307819b08b9) (w 0x250403180610762 0x22a42ed85ab130e 0x126424f86cf0ce6 0x51c34e8331091e))) (q (q (w 0x13ec13841478d96 0xcc6007899e8337 0xcc2230c4ab1209 0x117c23843318da6) (w 0x16a6178831a8b4f 0x16fe1d183a50a41 0x14fa0a3c1470d11 0x176e20d82f10a52)) (q (w 0x127c307c9a70ce5 0x1b2c1a284748c8b 0x17a44bd84f5091e 0x1b6c178831d0b2a) (w 0xaf436b82cd0a3a 0x6c40bc86d3026a 0x101c29589a70ce6 0x4d60a386c70d3a)))) (q (q (q (w 0x25f22f4c48f09e9 0x4d609a86d709d6 0x4d419782811129 0x2be1e380af1156) (w 0x1b1c203852b134d 0x26fc3674135828e 0x6cc237845f0162 0x12ac32281350ce6)) (q (w 0x17bc2d586d70d96 0x51c36384070a56 0x183a09ac781015e 0x2c627a86cb0162) (w 0x1b1c203852b026a 0x2c209ac0af028e 0x14ac05781350bce 0x2be0a386c7080e))) (q (q (w 0xb3433982610f0d 0x13d441a804f03e2 0x13dc0e186450232 0x1b5c36585590bce) (w 0x170c38a86db0a5e 0x1b0c4ba80e70bb6 0x1a743698333015e 0x1b1c20381790a56)) (q (w 0x1372057c689028e 0x5cc18e40b18996 0x7c6067878c826b 0xc9a197c36307d9) (w 0xba416a8407830e 0x1b6c4dd89990d5e 0x18a434e8689131e 0x51c36386d7015e))))) (q (q (q (q (w 0x1abc47686888c1f 0x1b1c307869d8a56 0xfe43b24147828e 0x271c314460f81a2) (w 0x2be0a386c3015e 0x11b20a3c3cd07dd 0x1abe2768471134a 0x2bc20d88730db5)) (q (w 0x1a2406883da8d8b 0x1df60bd88e08e3b 0x1b5a362c6c50d11 0x1d3e24c845f0e9e) (w 0xf7a3c3c7151071 0x124419987870d8a 0xfe436386c30d3a 0x1d3c367871d07f6))) (q (q (w 0x774153469d8d96 0x1c76068828e8d8b 0x1b4c34480d10f45 0x344468474f815e) (w 0x1d3c4cd869e8f0f 0x17aa34ec69d015e 0x2f414745eb8e2a 0x10bc48140bd8366)) (q (w 0x1d3e257846e8d3f 0x1e0a3c6c3150555 0x106c36389690c8a 0x12ec0e1878d0db6) (w 0xf7c23d847f01ba 0x1c543c085ab07c6 0x124427a85e70bde 0x18a419986d70d96)))) (q (q (q (w 0x1a2413e86c30d3a 0x9f415346db815e 0x1a744d386288f07 0x1f0449c82cc8f1b) (w 0x1b2c3c686730366 0x1a2413e86d30dae 0x1b6e05786db0d9e 0x84419885010fd5)) (q (w 0x11b40d7834111ee 0x1fae05786d308de 0x12b410887a50661 0xd7426287eb095e) (w 0x117c422848706ae 0x77424e83c70da6 0x269c33986cb015e 0x26fa198c69d0c52))) (q (q (w 0x1e042d586cb0c8a 0x124427a85e70bde 0x269c33983310d9e 0x1a7431483f70d8e) (w 0x6cc3cd43318db6 0x1b1e187882c8c8b 0x1b4e0d9827f0515 0x81236dc25d0ea5)) (q (w 0x6f23a9c1d904c2 0x11b411187a58062 0x20b617086428fd7 0x11ec23f823703a1) (w 0x20e622f86b083a3 0x20ee10882cf1209 0x2c00780110be9 0x31429e46378c6e)))))) (q (q (q (q (q (w 0xad409d48958796 0x2296073829a856b 0xabc10848a98e2e 0x22ae28385030456) (w 0x572476c52b0895 0x9ac1004903856a 0x11ca0d6c06d035a 0x126c41c44b98972)) (q (w 0x241620d83e09073 0x21324a0c1b30cc5 0x3ec0788591019a 0x3642c840f184fa) (w 0x259e083859081f7 0x236242dc1a510b5 0x19524bac1a3034a 0x15d42478975093e))) (q (q (w 0x36438f497b8be2 0x25f624f86628e3f 0x199c06880f70f45 0x23224c2c61f12ff) (w 0x217c4288749106a 0x1d2627b827d0cce 0x1d24334485f8cd6 0x25ec33148c992fa)) (q (w 0x19ac29284f512f7 0x232624789851192 0x119e33184670a15 0x1743ff819d0c3d) (w 0x18140d181a503ea 0x23724c2c667033e 0x119e33482d508ce 0x17a44bd88110c3d)))) (q (q (q (w 0x19a43a4866b0a4e 0x119c32d88c90cc2 0x25f432a446783da 0x1914331446788ce) (w 0x164638f85908bd3 0x9f415381db018a 0x6c401182028c8b 0x2a423382a112ce)) (q (w 0xa8c02385908047 0x9f432280a90046 0xa8611e81fe8047 0x198a011c0230bd1) (w 0x15d44ba459181e2 0x149c2f4c4f50be2 0x164430f46458caa 0x78c409474990a6))) (q (q (w 0xc4c322866a9027 0x1914428866a9193 0x1d2433488d10cb6 0x198a322c02304fa) (w 0x124c33287499026 0x119c13e82490c8a 0x1d22322c0230caa 0x926233827d0492)) (q (w 0x191405481e101f5 0x232432d40fb90a6 0x187c07d82a305fe 0x9f4429866301e2) (w 0x195412486650926 0x12ac33440f18046 0x125c32a40fb8cc6 0x196a233c0230493))))) (q (q (q (q (w 0x6660b381991362 0x181412b83010cb5 0xba406881230332 0x22442cc827d0e22) (w 0x17c42ba81f5009e 0x119c0d181a509ea 0x6662c880230caa 0x119c0cc85e90c3d)) (q (w 0x19a20ccc0230caa 0x3c60788667059a 0x217a0d1c0d10519 0x16460cc80230a4a) (w 0x46a2f4c0f10e65 0x59c302855700ba 0x2614405819f0ae6 0x17a433585270cb6))) (q (q (w 0xa3405a85910cc2 0x664233827d0cce 0x8c32a861f01e2 0x255a011c97f0cd2) (w 0x198c33281b30956 0x1db202ec48f0922 0x258c33582e90856 0xa3a078c1a50f1e)) (q (w 0x250438e419989e2 0x204406883d509e2 0x39c32f419f87f6 0x3c60d280f1053a) (w 0x1c9a124c05d0491 0x13d4293866b01f6 0x3c438b85e70492 0x8c32c819f0c3e)))) (q (q (q (w 0xb543ac866281e3 0x258a078c0f10cb6 0x92427a40fb85d2 0x92626087b0833f) (w 0x179c3c0849310b5 0x179c3c0885a88cf 0x197c233865500ba 0x176174866b113e)) (q (w 0xc9441a8277101d 0x67a233c66705aa 0x119c32d805d0a56 0x13dc078866105d2) (w 0x2084233405d8cd6 0x258a2c8c4f70cce 0x1742f4c19f12d6 0x196c07886610a56))) (q (q (w 0x8c32c866b0b22 0x92417485e880bb 0x196c295805d0cca 0x3c4330866b0b22) (w 0x67a02ec0230cb2 0x3c4330805d0a4a 0x67e0d2878e81e3 0x199c233819b0649)) (q (w 0x67c32d80fb05aa 0x196407885f10a8a 0x1452011c05d0046 0x1b4a02ec2f10b12) (w 0x20fc3e640f1858a 0x19a207dc94d101a 0x13a41ec40238046 0x67e12f88008337))))))))) (q (q (q (q (q (q (q (q (w 0x6961fd89c907a9 0x1042233c3a308b9 0xec43a245898716 0x8e01186568b23) (w 0x137427283a509a9 0x12c41df84e48bd3 0x116e1e2845a8c0b 0x18a230fc2db0ee1)) (q (w 0x19164b486298d3a 0x2f232ac49d0ea5 0xf2c2a740bd8502 0x195e24986f48a9f) (w 0x22ba32cc1ab11b9 0x246a32dc0230172 0x209c3b5465f8022 0x253a330c0d705c2))) (q (q (w 0x18c3cc4663892e 0x72c02881f48ccb 0x199e0e4829c80a3 0xf8a334c38f0a15) (w 0xa62335c34f01c2 0x8cc23e42ad855a 0x1c9e07381168d3b 0x7ba3a4c4f70bf9)) (q (w 0xb7c28541ef8df2 0x22ac43847538966 0x10942e784c90456 0x1ccc28184b103de) (w 0x132627b86f90d3e 0x24ba34fc34f07c5 0x3a414e477181b2 0x1f3610a81a88f33)))) (q (q (q (w 0xa4c400c2d50df5 0x6c442189af0362 0xcd41ec480b81a2 0x20461a383d8901f) (w 0x11c0fe825d100d 0x6cc14784f1101e 0x34408f8801017a 0xb54383411f9016)) (q (w 0x3440c381229027 0x484431411f823e 0xb1440986db023e 0x264c37c411f85a2) (w 0x204237cc0d1023e 0x203c026835f06f2 0x47409082470caa 0x8443aa83250eae))) (q (q (w 0x9fc0d582770df2 0xa3414984f10502 0x202c068811f1326 0x13c439a411d87f2) (w 0x47e08e80d1051a 0x34414784f107a9 0x6cc400411d823a 0x200a08ec11d023e)) (q (w 0x115a08fc48d094e 0xefc22c412188ce 0xd7e1fb83d2848f 0xeee1e083bb0015) (w 0x112a1e0c4ed07b1 0x14b2233c44d0716 0x8c29844a78046 0x14c6011853a8a5b))))) (q (q (q (q (w 0x14e2299c0230a65 0x8c2bf45398046 0x15fe01185808a77 0x14da2bdc0230af5) (w 0x8c2bb45378046 0x3b601180ec8aef 0x1d6a2c0c023111d 0x8c09f46f98046)) (q (w 0x96e011825a827f 0x237a104c0230411 0x8c00247358046 0x1d5e01188f4800b) (w 0x25723adc0231111 0xec427240238046 0x15a40e944e5849e 0x168c2e348018a72))) (q (q (w 0x121a2c4c5890b47 0x171e22f81dd0936 0x18623ddc24f0f75 0x7541084803876e) (w 0x202e27584fb054e 0x4fa407c41b0a31 0x204618e832105d6 0x5360a68153029d)) (q (w 0x54e102802503fd 0x122a409c4eb0a05 0x3fc3fb483f8f8a 0x107c1a583de90a3) (w 0x77c1ae84888697 0x106420a85b2883f 0x1b440ea87aa90b7 0x3641ec47ab8552)))) (q (q (q (w 0x218e020836090bf 0x26aa444c499090d 0x16342f8488f86ba 0x22460e481f68b1b) (w 0x140a2bfc57f0bc1 0x11b2252c4a50952 0x48a254c46f0f4a 0x17dc3a340c7818e)) (q (w 0x16a244fc31f0b26 0x1c544b245a98a4e 0xf1c1af48af8bce 0x232638a870e86bf) (w 0x1e3a252c4a50e0d 0x1c1e2f885450392 0x202246fc179063d 0x18c0fc4809862a))) (q (q (w 0x246e174894891eb 0xfc2497c70709e9 0x12c1b143f18096 0x1a7e38a869e9283) (w 0xd8a4a4c34707a5 0xb40de494d808a 0x253e00f8756837b 0xf2c14281010fdd)) (q (w 0xdd41c6844e850b 0x14b42c247ef876a 0x14b612c805b00a6 0x14c22c2c06306e9) (w 0xd82070c0e101ca 0xdc14e495d8092 0x15dc2b2403781ce 0xbb429d457783a6)))))) (q (q (q (q (q (w 0xc04195496385e6 0x31e03780c692cf 0x25a620c84150df1 0x262236ac6d509e9) (w 0x10cc462496b82f6 0x132626486fc92eb 0x144a4bdc6eb0df6 0x260a1cec3df073a)) (q (w 0xc54290497d8866 0x20b24bfc4c10866 0xc243a4482d85aa 0x21be43786aa8e93) (w 0x194a4c2c9830c19 0x1d644a582e109ee 0x7d43e681f6930f 0x1a9446886fa9313))) (q (q (w 0x263623c829e9317 0x86610c82d710e1 0x1a5c34c87370d21 0x18e43a1863a931f) (w 0x217435549958c46 0x129442a49998e1a 0x266e0f3848890ab 0x231a40dc81b0549)) (q (w 0x149c35f48c78032 0x268e043804c933f 0x269624c84c110d5 0x269e32082db0d35) (w 0x1a92186c4a50619 0x205e2528691102e 0x1afa4d5c2bf0639 0x130444447398e72)))) (q (q (q (w 0x1541b8488988be 0x139c236435186a2 0x1a644628684935f 0x26ee24c846c9363) (w 0x1a4a074c0e90535 0x26fe34886991112 0x70c0e488890e01 0x26ee22f89ba938b)) (q (w 0x271e34886930e5e 0x84217ec4a505f9 0x129417d4211894a 0x1da6252876885f7) (w 0x1f0a1c2c4a50709 0x12943d147c3894a 0xb3e25282ce8f47 0xb1a165c4a50595))) (q (q (w 0x129440c42c7894a 0x1dbe252876e9033 0x21923fec4a50ff9 0x12944344865894a) (w 0xb3625282cc90d3 0x216243bc4a510ed 0x12943684859894a 0x2e252800a8da3)) (q (w 0x8823b3c4a50ecd 0x12941374221894a 0x3e252800e84df 0x2452008c4a50021) (w 0x129448b4915894a 0x242e252890a922f 0x24ea48ec4a51239 0x12943fd493b894a))))) (q (q (q (q (w 0x9c625282708ff7 0x208207dc4a501f5 0x12943ff4821894a 0x22ae25288aa8fff) (w 0x20ea36dc4a50db5 0x12941dd483b894a 0x197e252865e8777 0x1f1241fc4a5107d)) (q (w 0x12943d547c5894a 0x1296252880a8f57 0x1a1c34c87490d25 0x202e07785ca8e93) (w 0xaa24e4c00b0cb9 0x131441249cb820e 0x273e00885ca939b 0x2c008800f0be5))) (q (q (w 0x259e13b89668be7 0x254e0d9849f12a5 0x2726008800f1391 0x21c23a7c1af0e9d) (w 0x9fc36d4871861a 0xb54149828d0ed2 0xb54410875e8ed3 0x2c00885b49043)) (q (w 0x274e36d832a93a3 0xcb419382f90db5 0x21a436d888093ab 0x25da440c9d50592) (w 0x240c0b14977862e 0xaea047c0f5011e 0x1eac108828302a2 0x169e24d85a682a3)))) (q (q (q (w 0x1eae005800f139d 0x240e08381010b6d 0x11d24e7c1750c05 0x250a4eac49f0956) (w 0x22404b4943861a 0x984136821093af 0x276e098821093b3 0xb3c0a7814b00f6)) (q (w 0x277e0d987c093bb 0x2786188830b0421 0x5424f1c9950c4d 0xc0c192825d04d2) (w 0x10e422086bc82a3 0x75c046804c8607 0x44007801293cb 0x10e422080138016))) (q (q (w 0x17d24f3c935122a 0x30630e80c101a6 0x1bc30b80bd0c21 0x24524f4c06900e2) (w 0x9b426e49eb8866 0x2742136c49d0982 0xbe410849d1801e 0x13bc24e86b085f3)) (q (w 0x9f436246b18d8a 0x3a411a81d293db 0x2a432e40e98f32 0x27be0c786a2846b) (w 0xaa408381010b71 0x230c16681d50622 0x76c4e547738ee6 0xb5441387609397))))))) (q (q (q (q (q (q (w 0x2ac15d8210904f 0x272c15485b903aa 0x22140d589e1094a 0x2ae3b9827d0f82) (w 0xb7c16689e10ef1 0x9a417d40ab8156 0x2192134c407065a 0xaee16c82c90db6)) (q (w 0x7f217cc2ff05f1 0x13720fec1d700d2 0x101e348872f093e 0x12960e9856b0bc1) (w 0x15ae08081070c55 0x17860ef849b0405 0x116211cc23906a9 0x1edc10843558772))) (q (q (w 0x16941ef47b793c2 0x12ac4d745a5869e 0x259a4d7c94b093e 0x7fa4b3c4450e62) (w 0xdb20a9c1530382 0x9c419441c18716 0x272e36c83de8717 0x14fe1f082e90a7d)) (q (w 0x1f5a4f8c8630409 0x131424341af835e 0x8442e086c693e7 0x27d63d785c08d8f) (w 0xd522a0c54112c9 0x132c27049f78862 0x106c2ed83e093f3 0x22de03388b68bb7)))) (q (q (q (w 0x27ee255849f08dd 0x1b4c42087d70421 0x80c103823b059a 0x3be07785e48407) (w 0x1b4e03780690b95 0x842101c1b30405 0xa34149827f0356 0x22da4fec2cb0faf)) (q (w 0x39c2ed48b784d6 0x2194111832c8bb7 0xb6c34349ff831e 0x134c2914a018c7e) (w 0x148e1e2860889a7 0x21da486c90d0231 0x1a419d48779242 0x127c10189fb00de))) (q (q (w 0x27ea490c1b3017a 0x6cc4fd4a0388be 0x8443e289f2940b 0x27c2503c4e709f6) (w 0xa0c38d83ab13b2 0x1ac60ee86c50d62 0x3ba362c0f51015 0x5f406340ef81ea)) (q (w 0x202e0e1829c818f 0x27c608081070b95 0xaaa4cbc34f132d 0x4cc0a44a098622) (w 0x26ce1a489b29417 0x97e135825f0421 0x1232135c3b106d9 0x12cc1084a0d86c2))))) (q (q (q (q (w 0x1ec2508c50b141f 0x274a509c4cf062e 0x9a416c82c905f6 0x139c4fd4269830e) (w 0xaf40a749d39296 0x97612e8220942b 0xa0c50bc9f30421 0xa0e4f082ab09de)) (q (w 0x13e41dc83bf0cbd 0x252c4e982e5135e 0x220427b815093a7 0x22061db837282a3) (w 0x141a48fc545123d 0xaec3aa4a19859e 0x8f411042bb831e 0x147c4d482fc847b))) (q (q (w 0xc9425982fa8eab 0xb543d245058a0a 0x1e96236846f05b2 0x280a267c4cf0f61) (w 0x1f140ff47b18366 0x3c40d981af0db6 0x27041b049a988be 0x20fc25583a10c62)) (q (w 0x21a426284e309ba 0xb2416c87c504ee 0x20613780809383 0x77432c82f90545) (w 0x109c3964a0384fa 0x133a0adc16302b6 0xbf643482d905fa 0xca2213c65905f1)))) (q (q (q (w 0x39c4f7425d84ba 0x54e0ea8152899f 0xc94230c46104e1 0x9b6259826c8cb3) (w 0x1c2e26084c30e15 0x139c27d81f31421 0x41c1b0472d8a0e 0x78c4fb848b0506)) (q (w 0x13724f7c2cf0306 0x286e4f98a118476 0x192a508c2451421 0x13e42844a1d82d6) (w 0x26ce0e189b2943f 0x1e3c25d81c30915 0x17dc3ce85190692 0x7cc1084a218e2a))) (q (q (w 0x27ba511c4e709f6 0x27be16782e3098a 0x255a512c9e102c5 0x27841c249578932) (w 0x17ce21c85f2870b 0x11ca504c1e31411 0x1540fb4a278446 0x2341258a0c80ab)) (q (w 0xac44e408d8122 0x92e13e871e8123 0xae2428c3f910a1 0x3dc077489d87ee) (w 0x25f60c6897c81df 0x2242514c43f1229 0xb2c36348918926 0x1dce46887728d8f)))))) (q (q (q (q (q (w 0x259a047c00d011d 0x126c4d448d18632 0x236121808c92cf 0x227a0e6c1cd0d39) (w 0x13ac40d469d8a4e 0x86618482189037 0x1ac2001c00301d1 0x5fc45b40e9893a)) (q (w 0x23e1c0808e8d63 0x154244fc0630e4d 0x10e431b48b78a8e 0xc3e18789169353) (w 0x227a48bc4f7062e 0x13ec5074a2b8e32 0xb3c507c5070a16 0x5d402f811a945b))) (q (q (w 0x28c627582aa945f 0x2572519c0dd0505 0x171c41c80e90756 0x278442587b681d3) (w 0x284c18782488f6f 0x5ac08a484b89ee 0x5cc0bc861c92bb 0x110418b84d2946b)) (q (w 0x134e178872a862f 0x19ea395c2cd0fad 0x125c33d46578cae 0x16344d98518946f) (w 0x17dc38a841b0f3a 0x28e617889b38bce 0x255a51dc4ef0549 0xc323f5c45f0fd6)))) (q (q (q (w 0x1462136c24904da 0x13bc25d82ab05d2 0xd2406e84890916 0x1c542fb879d07c2) (w 0x7ec36e4a3d8836 0x7ee25589571112 0x174a36ec2371001 0x234c08a4a3f820e)) (q (w 0xb34450821091a7 0x290624886f49143 0x131432a8863107d 0x139c2834655841e) (w 0x75415082a290c7 0xb7c13e81b31142 0xf2c3f642a193be 0x12ac3f587588fdb))) (q (q (w 0x106c3a44a438932 0xbf439947498826 0x291e26284e2948b 0x98e19482630441) (w 0x46a40dc41b1035 0x18c24b88eb91d6 0x141c11585029493 0xda43ce481b9036)) (q (w 0x2936524866c9497 0x2732527c1790d0d 0xca24e6c86903c6 0x294616d8a2d04ca) (w 0x180c131827b1399 0x59c527830114a2 0x1ff24e6c16d02ee 0x273434d860b134e))))) (q (q (q (q (w 0x29340bc817702da 0x293e24b84f4939b 0x1f0a4e6c9cd0c45 0x13a427582a70966) (w 0x1f0e527866c8967 0x142c43184b30a0d 0x5ac1c2863f05c6 0x12ce52680dd0d0e)) (q (w 0x218e03b80d5029d 0x12cc528c063022d 0x12ce3e185f10ab2 0xb8e1c282e31221) (w 0x4cc0ab83bb0131 0x1dc06a804f0292 0xb8c06e884f022e 0x5d40b586070c7a))) (q (q (w 0x273425986710cf2 0x59c3e185f10ab2 0x11ca171c685149a 0x28c21ddc4b50682) (w 0xca4283822103c6 0x12ce4e6868e8443 0x2824277808d02b5 0xc0411082db10d2)) (q (w 0x19b452883dd01ba 0x63c3e185f10ab2 0xcb2046c2e30966 0x1a120adc327047a) (w 0x1db2046c623011a 0x922110c4f71156 0x54c434423d9156 0x1cb413b80e905b2)))) (q (q (q (w 0x17320a9c3dd093a 0x252c34842e3947a 0x1d141d887891446 0x1a640bc841b05c6) (w 0x1a1c13681dd0d1e 0x117c0da87de84db 0x9b6136808c85c7 0xa0c3c48a2f0a45)) (q (w 0x27bc31f44b383ba 0x1cb425980dd12ba 0x1c5451983e28967 0x6bc1a484b30aa2) (w 0xf74348845f1072 0xf1452344b383ba 0x1a1a25aca2d04f2 0x9b6136808d0966))) (q (q (w 0x12ce15f82c10a75 0x9b6046849d04d9 0x1e720a8c2fd02a1 0x171c1a484bb0a86) (w 0x1d2434c86911072 0xaec18c84770d1e 0x1a14046826d02a2 0x12d4304408d8c46)) (q (w 0x12744ae8a2f0c7e 0x22a42a8896f0d1e 0x546073868705e2 0x54434c81fb0d21) (w 0x1d241f04151811a 0x197c434890e84db 0x9dc20384c3098a 0x271c22f89fb0682)))))))) (q (q (q (q (q (q (q (w 0x54415dc4770d22 0xbf6061865c82a3 0x17c42ac889f0cd9 0x23604681510f86) (w 0x16ea061c0c30b0d 0x101e20d815181ce 0x97635882fb04b9 0x188a25ac49d1471)) (q (w 0x284c11e408d811a 0xeac0078360847b 0x1f141a08489090e 0x13a427d84f907b2) (w 0xf621d5c49b08be 0x150e27484f9123a 0x161e00780110669 0xf622e3c3450682))) (q (q (w 0x2c48e80110672 0x41c506465f801e 0x24e41c289f709de 0x13140f1820b0306) (w 0x77451e4749945a 0x1e260bc86d48edb 0x24e427883fd07a9 0x12743b64839945a)) (q (w 0x22ae19983de8edb 0x1a42487c9d30d21 0x1d2448789119486 0x1a423a4c68507ba) (w 0x17343a283b105ca 0xb960bc841b0eda 0xf8406e881b0709 0x1f0c2f387150bee)))) (q (q (q (w 0x1a3c20d868505ca 0x1d2441c86870e92 0x1a1404680b507ba 0xb940a9891085cb) (w 0xf243cf41538d0a 0x39c48242e589f2 0x71e0e38004870b 0x117c0d783ab1295)) (q (w 0xeae1ee849d0d22 0x1f0c3a4c9090bcd 0x23405a86870756 0x9b2046c15301ce) (w 0x9b638a831901ce 0xb64164827110c9 0x1a3c1d5c18f02b6 0xaec3e185e704da))) (q (q (w 0x23623b8153011a 0x1eca0a9c3cb066d 0x5d44dc426d857a 0x1ece176813e8577) (w 0x8f23e1c88306e1 0x23434c823d89ee 0xac0138098811b 0x5fc4ee402b868e)) (q (w 0x11342c788da868f 0x234311481b88ce 0x106c38b8a209073 0x21c04c488385e2) (w 0xce419a83d291b7 0xefc007800b0022 0xfec22e81210c8e 0x20e4488c189121f))))) (q (q (q (q (w 0x12643f5491d8d1e 0xef427047eb8956 0x1494360495d8c36 0x23242f349cd8a56) (w 0xbec138832a93a7 0x8824f7c2d90592 0x10e44bb422192ee 0xb6416489c90422)) (q (w 0x1ccc184897305aa 0x6ac14549fb926a 0xb543ac86fc941b 0x13ac5064a138d32) (w 0x9dc3af850505f6 0x61c3b3450585aa 0x28364fd8a128ecf 0xc0c48a4a138a4a))) (q (q (w 0x284c34389cd126a 0x34441343038a56 0x60416d815a904f 0x26bc27c85c69427) (w 0xd3c4de49af9296 0x1c443a989e0937b 0x6760ce890e9443 0x1382516c4e907a5)) (q (w 0xd561dc8355075e 0x6f623981bd07b1 0xb24434827113f1 0x6f4164c5c70772) (w 0xb6427384e909f2 0x12ac347850b0a06 0x146a1d7c3030d22 0x1cdc34c4425884a)))) (q (q (q (w 0x11cc293868688e7 0x6fa1d7c3af0d22 0xb5413e88dd110a 0x27e618186ea837f) (w 0x1852517c44112ed 0x93c12b84e1077a 0x149c39b86f29467 0xc0c4fc84050d6a)) (q (w 0x63c4fb4a39875e 0x56e0c7815a947b 0x13a4472895107b1 0x28f40f748e58ec2) (w 0x142c258876109f2 0x28f651c83af05aa 0x1bf2521c5270d6d 0x290c4bd49eb93d6))) (q (q (w 0xa3a51eca3d0606 0xf6c27884b11146 0xa3a451c3d50e4a 0xee426584db12a2) (w 0x254627483d90b8e 0x1554381833d132d 0xa2408d895710ea 0x125c0318951016a)) (q (w 0x1cfc31d88a102d6 0x1cdc3a989870e76 0xb5427c84ab1026 0x252c27489790eb2) (w 0xf441dc89b68aab 0xa241dd88750d7a 0x155429388a112a2 0x139c25588130ea6)))))) (q (q (q (q (q (w 0x252c3ac82d509f2 0xebe51c83af147a 0x25ca1ddc869141d 0x2c410846bd8612) (w 0x139c27d81af13b2 0x21a2409c49f0956 0x2762058c2770162 0x136c26e85bf055e)) (q (w 0x1ad429386f3098e 0x26bc40988350162 0xc0c4fc84ab093e 0x5a44dc40b1875e) (w 0xebc2828690855f 0x1c94258865e8607 0xefc22944db8c8e 0xfec06884da8b7f))) (q (q (w 0x59c0b4898489b7 0x261652184c892a3 0x5224a4c02f1291 0x2c245cc3d91172) (w 0x26ba058c303130a 0x2c4181c94b1026 0xd3c2a040b1875e 0xd6c24643af8392)) (q (w 0x36a0f2c4d103ca 0x1194516435b8152 0x2062232c50b0a0e 0x1d4c45044d193de) (w 0x204e24a83ae8a83 0x1a4c48a84410be5 0x10e448a4441926a 0x1a4448b897303de)))) (q (q (q (w 0x5b408c41ef926a 0x20422f9c06301ce 0x103c22748118966 0x94418f48a1876a) (w 0x204640882ef122f 0x18c24c2c2ed1355 0x17c42ac87670be6 0x28dc33d80b109ea)) (q (w 0x2d452486308be7 0x205c4c5878702ce 0x19ec05885f30d4a 0x17ce34886610c9a) (w 0x4fc11684b311c1 0x163c1d985af0a82 0x17444748467089a 0x13d42f385ef0bee))) (q (q (w 0x19342f986b702e6 0x1bf451b86610836 0x1bdc365867b0d22 0x17ce05881ef0dd6) (w 0xc3a365c7430e71 0xc3e27b8973145e 0x19b239cc2f3122d 0x1d0e338875905aa)) (q (w 0xb5434c47678be6 0x1cee39d87370eb2 0xcf427086d904d5 0xb643f581bd04e2) (w 0x139c3ac84ab05aa 0x9ae4a584fb09d2 0xf6427083bd0b8d 0x189c30680d104ce))))) (q (q (q (q (w 0x183236cc7d902e2 0xec42708267076e 0x150441686d9089a 0x12ec13586870cc2) (w 0x1d6427484f90a26 0x1cec20d84ab1296 0x17442d585e70bee 0x9ae05884f50bde)) (q (w 0x252c3ac84e70f49 0x125c13546d98956 0x58a135c5f30ece 0xe8c1de860101de) (w 0xa241ec43a3874e 0x95c4ae428990ea 0x132c24b88e1049e 0x261c0b982890b8e))) (q (q (w 0x12ac39f86990a82 0x252c27c84e90e6e 0x138239dc759057a 0x17bc12785d10b22) (w 0x198a2c8c4f511c2 0x132c2c8848f1436 0xa2431e85c702e6 0x2c433686610a82)) (q (w 0x13e427484e70956 0x106c3ac82bd1296 0x274c27a473f8e76 0x1fac34984930ecf) (w 0x1cec20d87590162 0x3bc51044938e7e 0x5e40b986410c3a 0x144c3a884bb0b22)))) (q (q (q (w 0x2c427a85e70bee 0x130c50d40ef8836 0x3bc24786630a82 0x198414483450b8e) (w 0x13e415e873b0926 0x252c3ac84e709d2 0x3be2f9826b0956 0x3bc2f984050d1d)) (q (w 0x101639b85f284d7 0x1852249c2670421 0x5ac17483a3126e 0x16a418d816702de) (w 0x17c42cc8a330642 0x171c265849709ea 0xa243258091068a 0x1a3c3308753059a))) (q (q (w 0x2c44a584e909f2 0x1ad433c85f30956 0x3bc20286f304d6 0x3be2f98759057a) (w 0xf620b7c82d1401 0x3dc3d1426b81a2 0x2234011431b81a2 0x5c0a140239496)) (q (w 0x15742ac80b90236 0xe8e2d18410802f 0x2232202c0650245 0xf2c2e9405980b2) (w 0x27c015806507b2 0x24dc044807d00ee 0x186c06589dd04ce 0xef432f402b8ca6))))))) (q (q (q (q (q (q (w 0x5ec30d802b0786 0x32c058844d02ce 0x239c38442678ca6 0xf2409988b88b23) (w 0x1134133816706fa 0x99e32980cb0162 0x1d1447983970b79 0x17dc1ce45a38836)) (q (w 0x106c2d185cd0e2a 0xb0412a8320873b 0x168e20d88c884ab 0x167211cc2390a25) (w 0x10344764513894e 0x111407745f3882a 0x197c08e86908cbf 0x1a943b686f48e77))) (q (q (w 0x8f611e84408e7f 0x15040388185033d 0x232411e86990c36 0xec42f3865f076e) (w 0x13d42f785d1089a 0xec4015476d8162 0x1b040b9817b04ce 0x274c11e402b82ce)) (q (w 0x13d42f785d10056 0xae3b6873b0162 0x8dc387834b0949 0x24242c6851901d6) (w 0x197c0f686b705e2 0x13d42f385f70e2a 0x3ae058802b0e76 0x1cfa11ec2310965)))) (q (q (q (w 0xac27a85e71192 0xae07580b10cbe 0x12ac49082c30d0d 0x2c422683b1093e) (w 0xac32f85ef0ba2 0x1352075c0b109ea 0x1c43f9819f0116 0x9e425a84df030a)) (q (w 0x248439b86090d32 0x2c427a849f0956 0x11341d883b701d6 0x13d42f785d10cbe) (w 0x197a075c02b0162 0x197c490868704d2 0x3ac0b982678056 0x67c1de89ae84d3))) (q (q (w 0x186c0658071068e 0x272a038c7370ca6 0x5ec03882f11366 0x197c24f892104ce) (w 0x2c427a85e70e2a 0x3ac0b382690056 0x1a14074869280e3 0x179c38a83dd0e1e)) (q (w 0x197c49080b109ea 0x1ada015c0710056 0x19843264071823a 0x13741d289ae81d7) (w 0x12ac24f82770586 0x106c0f786fc833f 0x251427a41ef8056 0x7bc490847284cf))))) (q (q (q (q (w 0xae015841b0cbe 0xf920f7c34f115d 0x1a52134c44d06d2 0x9a2161c6bb0ed2) (w 0x2dc29988a110b6 0x5bc399434b8032 0x2d401b82c30696 0x2bc05881150232)) (q (w 0x180a161c0e7052a 0xc244ad832904ea 0x190c3ba8686874b 0x5b40bb816f074a) (w 0x1c542e882c302ce 0x179c2f785450ab2 0x2c44f184f50be2 0xb0e286802b0cbe))) (q (q (w 0x24d448a830f1351 0x9a2187c02b0c46 0x17bc2e885e70e2a 0x1cdc37b426989ea) (w 0x17442f387150696 0x17c42ac81190bde 0x18fa1d2c0b109ea 0x19844f343e59432)) (q (w 0xe9427b897707ca 0xdc1348413015e 0x15644b781190a8a 0xc3c07384f50be2) (w 0x9a605882c3052a 0x5cc31187750c39 0xac161826902f2 0x197c282862284d3)))) (q (q (q (w 0xca2161c02b0c4e 0x4c445286db05d2 0x194c16d81810296 0x106c38486c10696) (w 0x46405a803707c2 0x156438a85d1022a 0x17c42f385ef0a8a 0x2c416180e709ea)) (q (w 0x9a414a80af0cbe 0x13d40a885e68297 0x98a0a8c0b10586 0x186c16d88a505d2) (w 0x54420d86c10ca6 0x5dc27a85f10a8a 0x52c0b382c302da 0x18ca0a5c2690162))) (q (q (w 0x14641ef8479096a 0x18ec20d82f10b1a 0x17dc38a82690cbe 0xac0a584f50bce) (w 0x1c5433541518162 0x15f41c3870a84c7 0xc24e85650916 0x70c1a482630e06)) (q (w 0xb94002879912ca 0x194c2098419082a 0xdc00c834b07c2 0x25bc1c281190e12) (w 0x17440a8817901ce 0x17bc2a285590e2a 0x52c27a85f10bce 0x2c414a80af04d2)))))) (q (q (q (q (q (w 0x18c2001c65f03da 0x250c16640378056 0xda0a5c27d05be 0x189432f814b13be) (w 0x169201bc0030056 0x2754101833d009e 0x188c31881b3093e 0x1d1a0a8c02b0cbe)) (q (w 0xa8c06e82e90f2a 0x54431989ed03ba 0x189413e865f0586 0x188c01b863b0006) (w 0x104c46240378056 0x106c31d80030c4a 0xd1a01bc02b006e 0x67c348415187a2))) (q (q (w 0x1d9a0cfc6870cbe 0x20e434982038162 0x26c2015c02b0162 0xac20d84130006) (w 0x98e410869a8057 0x13dc131814b0a0d 0x9a6282869a84c7 0xb0e16a84270ebd)) (q (w 0x179a055c0dd0155 0x2aa16dc4f50b76 0x1de416640ab8586 0xb9615e878905d2) (w 0x1f040d588550a0d 0x3142e942e585ca 0x1b041258773097e 0x1a92187c2630d5a)))) (q (q (q (w 0x1b421a3c0030e6e 0x1f0405a81ab0f72 0xd2e13e814b1186 0x13d42f88559068e) (w 0x2c401b865f0056 0xe160808a3e868f 0xd1c356824b05ca 0x2c4101841b061e)) (q (w 0xac01b80030cbe 0x1a9c425802a8407 0x1a92172c2030006 0x1a9c015865f12ce) (w 0x8a187c2030006 0x17c42ac839d0be6 0x119c22685e70e2a 0x8e27a85ef0ba2))) (q (q (w 0xac01186610c81 0x1ab4187869b0d52 0x2c401b800305ca 0x106c42586ac85cb) (w 0xac00186a705ca 0xb0c35c42e58406 0xa8c29f86c08587 0x2ac16181dd1406)) (q (w 0x80c00180b104c6 0x2ae015827d0cbe 0x1c0a0a5c14b0e65 0x3744f6864f0046) (w 0x17dc0a5859105b6 0x8e05884f50bce 0x13d42f885590695 0xdc01180aa8297))))) (q (q (q (q (w 0xac17286610406 0xe144f640238cbe 0x8c20d814b0e06 0x197c05882e50496) (w 0x8e101802b006e 0x13d44f685eb0bcd 0x8c19980af0d9e 0x197c058802b0406)) (q (w 0x30c12e85e48047 0x19044d3860b10c6 0x59c001865f0d36 0x8c0bb816d02f2) (w 0x12fc4964003806e 0x20b433088c30fb2 0x5e40b680030056 0xe32f80370046))) (q (q (w 0xa011c50d131d 0xd9c3ce402b8922 0x17342fd844d0f26 0x1a4c20d88830ea2) (w 0x123c05886850d32 0xac011819f0006 0xde03886308047 0x281431382d51081)) (q (w 0xde01b89210366 0x197a038c5050d6d 0x1ae2055c023006e 0xdac226414b8a0a) (w 0x101c2a885cd0232 0x39c00180b10836 0x80e50686c0833f 0x1b2c0558269033e)))) (q (q (q (w 0xc72055c0230cbe 0x67e05885930ec6 0x97639b884b0de9 0x98e31989210de9) (w 0x113410283b713d1 0x220c3cb85cd0386 0xbc434e824f0c62 0x2c424786fd0836)) (q (w 0x98c3d880030cbe 0xac011865f04ba 0x248435242058156 0x8c32f82050c4a) (w 0x97620d84d2840b 0x39c05884410e06 0xba4454819e84c7 0x9720cfc4f70492))) (q (q (w 0x1ec437e424981ce 0x2c4131819f0492 0x1ec4352419f8cbe 0x2ac102819f0d4e) (w 0x8e011865f0056 0x52a055c02b0d25 0x52e32f80ab0056 0x1a1c13b89c10659)) (q (w 0xdc0b3848f07ba 0x52c32f80030046 0x2343d88070806f 0x2c40a58037021e) (w 0x248431940378cbe 0x197c52080ab0056 0x8c01b81790006 0xd242de87508057)))))))))) (q (q (q (q (q (w 0x20ec10784c5107e 0x6bc34c863f0836 0x1a440fd84ab08be 0x5cc001848f0cbe) (w 0x8c01b86850162 0x1ec4075408d8056 0xdc0b9802b011a 0x1ae2011c0230cbe)) (q (w 0x984523402b8922 0x23f439540378a82 0x23612581d503b6 0x92c0468903054d) (w 0x197c046c69104fa 0x124438140eb8046 0x67e24886928297 0x2aa0d7c4910c65))) (q (q (w 0x123c32f80eb0542 0x3aa001c0230006 0x197c1ee800301d2 0x67435b40038046) (w 0x150a011c0ef0c62 0x45427180b50996 0x25240b384cf08a2 0x2ae132860509d2)) (q (w 0x1ae2074c2d502b5 0x3a4338869b075e 0x195c07780230d22 0x6940b3826c8047) (w 0x34448783b90996 0x7bc33740e989b6 0x5ac36a40eb8cfa 0x13d438382f10c9e)))) (q (q (q (w 0xaf44bd80eb0d4a 0x166407488870c62 0xc05884f50be2 0x1a4432b80ef0cc2) (w 0x8e01186910a82 0x8a074c0030dd5 0x27dc2e340238942 0xb640c781bd01d7)) (q (w 0x139c285868702b7 0x12ac28184e909f2 0x6960778023033b 0x1a6c35c83af0c4d) (w 0x69416a89790ce2 0x140c27486630a16 0x69607780230956 0x11640f7c3bf1391))) (q (q (w 0x1d44127841306aa 0x59c2cc85f70b52 0x13d436a85f10bce 0x142c15e80b105e2) (w 0x7ee255850309f2 0x1a12102c33d0f95 0x8c331847303f6 0xd520fdc1a501de)) (q (w 0x16a436a824f02ce 0x13d42f8859905e2 0x92e1a787ca8493 0x92433786a70c4a) (w 0x171c27a85ef0b56 0x15544bc8289067a 0x13e433181a503f6 0x142c28182bd09d2))))) (w 0x2c401184ab01de 0x47 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,16979337303),(2,2435096330065307287556),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,981897982155915292),(11,130868433726703586047631365),(14,8412530502476195242009),(16,7674638256168252850309),(17,1139537161777119319),(21,126456722956352),(23,14497235077),(27,9335097463418136207529),(30,972865490711117959),(40,89464348038143194538647559),(42,10920940892388331929607),(44,10330361346456203501573),(46,11474451344426015399991),(56,1139536062198390848),(64,61662338081325388810788996),(70,139103523233961),(71,8191286701821307068551),(72,108313439338637),(85,25579100039240463817838389706084236378770514829337),(87,1491011),(88,16979599447),(94,1031423831812808851),(96,6678405983748827086872),(97,103364831715475),(99,761194658957279365),(100,869294245831483545),(112,15089828501747556081668),(116,139103523569751),(117,1031448024357314720),(118,25994340335139282386731012),(119,139103254675543),(120,1031430430090764457),(125,140200686035104),(142,106115020169369),(143,77077544414117043620905126),(144,123709555335328),(154,96718788372538105765789725),(159,14905446628855839596585),(163,999919528296767638),(165,139653412798569),(166,1004406081533935756),(168,9335029890729746079889),(169,116011832492164),(173,344404972195096796187296363598468395466920),(183,139100905013276),(204,116010624778388),(205,16845930644),(206,9335083949318840057920),(207,15436513385),(209,103366241173657),(212,160531650748420),(214,8560068465856640852101),(215,126454038601752),(219,99517413433477),(222,584376917884746612275324223656),(223,76472970675218252400263336),(224,12101532537847171039300),(227,163424709428498567262059511812),(230,13208337187765825708079),(232,886453928013460628651850924038),(233,10847144907794660253702),(242,1040455772629491847),(247,1013429776953229492),(248,1031443076017758341),(249,1044962122311065775),(254,6494042136800291659911),(257,139654956302400),(258,12101951378659360448537),(260,3910984495092619116572),(264,12483674284),(268,140202632290461),(272,17114833118),(280,14093889002891697856559),(282,810730956054904964),(284,945896811449463764696139677759),(286,67133761984557883882707436974241095709),(291,123709957972128),(293,99135754595085518851350553),(298,96718788228411921164140573),(301,32038895664264827462058000),(303,102266461036689),(307,23690477672),(309,115461875736729),(311,106115355779217),(312,12953534641),(321,8560329682332012560534),(322,12282208403),(324,76473265985267862752174261),(331,869298094457880751),(342,1396149423549374502),(343,1261023840260243473),(346,981889732597473426),(348,14497276037),(349,1261043631469543441),(355,106115557081245),(356,626468994951381897755386978493),(357,103915996954781),(358,139100905971886),(359,139100905914525),(366,140202431103133),(369,1044962122512277637),(380,106115691372716),(381,12953575596),(382,810734254589788292),(385,16980418729),(387,178125984538628),(390,140200551833772),(395,140204511453359),(397,12282405017),(407,69521425955105635693084806),(408,14563672131),(410,108311694327940),(411,109411205955716),(412,116008275722372),(413,124804368744580),(415,12027736550504854511622),(424,12101532534548031938567),(429,6641530511650326749316),(431,15101255876),(432,117661570228358),(433,126457663250566),(443,15053020595190753755202),(445,112709740839044),(447,113809252466820),(449,120406322233476),(453,869299194305134752),(456,8412661156899544367261),(460,1612345848116158543),(461,871608924296951023683817209888),(463,886471458323293278057397870624),(465,32039965719552235623956508),(469,16980385985),(477,16980123822),(480,15235317908),(487,118209647976595),(504,972895731106242695),(514,5903647236803349586055),(516,1130525566757953671),(526,119688342092277903713206338),(527,8560329705974398263431),(528,311992929939422362203222278210),(530,1148555359436939483),(557,1013431976445870225),(560,1139536612759666865),(562,1139538814199070908),(563,12987084341976450572320),(569,139103590318206),(585,102266461061265),(595,1751936540138848260),(596,71335183677961894102401192),(601,14905446628856040898589),(604,8449626711987856973988),(612,139103523577982),(616,16980123808),(626,129757941997617),(642,139101174407337),(649,1463706163987136516),(653,140204511650014),(654,17114833071),(657,123709085351952),(662,1338760365869130634451910846971913),(663,391851654179504150),(664,1842008532686258180),(665,1787965337157812228),(666,227053312335910),(667,1751958533056086060),(668,1823994134176776196),(669,1819512527466643500),(670,7748447747163028619411),(672,16980025518),(674,3547447),(675,227052842434582),(676,3547409),(677,3252501),(678,1148548762098712766),(679,14496997523),(681,3449113),(682,76473007712820487510802519),(683,3514649),(684,3547417),(685,3350811),(686,3547421),(689,3350821),(691,3252519),(693,1008906931979452512),(695,3449129),(696,3481897),(698,3547433),(699,262474118076930293647676858374),(700,14352044320389790793794),(701,1783483730447679532),(702,14499618272979467206722),(703,33551602663459632861003820),(704,4259616578594857141790073091914923799635935276),(706,12101532530699741241369),(707,981897982156251268),(708,262471399174585426130516852764),(711,106390195064580722116526109),(712,1720514704223068254),(716,3547457),(717,3252551),(719,3318085),(721,1860056472005386327),(723,1040457421158686884),(725,3514697),(727,14942340130748496445506),(728,80273342496875),(729,14610298737421724516418),(730,756685010740740136),(731,125354124558468),(732,864771401797632064),(733,227055460081686),(735,123709958062285),(736,140204578291884),(739,125908712800453),(740,140203706269883),(741,138548264091780),(743,140204713033950),(744,3514721),(745,1143994578694602878),(747,31435871654534059164729352),(748,3088743),(749,4685909891719199383577),(751,963850593599782998),(752,8523427179288220205191),(753,1013428677844263072),(756,9372008966515296960686),(761,106389051204313066236018717),(762,684627416702812184),(763,3383679),(764,1071983720075149383),(766,1148555359436914878),(775,14429888665),(776,657604719426961424),(783,139101979811997),(788,548888),(789,1008886589873487968),(795,981897982155882520),(802,180335008161859),(803,16980336856),(810,70126220897294127646212265),(812,1139536612759683260),(813,14942159953224739758086),(814,98965845491844),(816,16980025501),(817,15436415081),(818,83572547723273),(819,1396172513025007638),(820,139101979844796),(821,1540287703248216083),(826,8006774240481167679622),(837,8412530547011919970441),(846,4685896368825487982624),(847,227056064061462),(855,70126147096801536703266948),(856,779215654804922503),(862,17114456257),(866,138548733993092),(867,1148517422460141725),(868,76170776109298042581254292),(870,1071984270032773325),(873,1135000025098764425),(874,4722834892969180889120),(876,1139538264443068584),(877,106115355779241),(878,274853518764904977228000968708),(892,262470492037476332793191841836),(904,104465887043734),(905,846776247090651269),(906,3383639),(907,3383607),(908,154485544902678),(909,1071984270166614182),(910,99517749035161),(911,99517749076101),(912,10330424401798990340103),(913,16846094484),(914,139104060375188),(915,10330568524683177787400),(916,84122774044758),(918,1139538264577245367),(919,1941684),(920,138549270413376),(922,17614157431096058850378155918396276740),(923,17114833125),(924,96718788507646093580116000),(926,17114136616),(928,96718788228420167501348881),(929,1139536611080929320),(930,12986944728737795022880),(932,1697926882869567510),(933,1135044559480823934),(934,140200014921878),(935,1044961022799356073),(936,14093889002891697987639),(937,16980025517),(938,9408979025751919280321),(939,2435096331165020241924),(940,16980418748),(941,14647012062339038109700),(942,12617949331),(943,106115624304809),(944,139104999710901),(946,14497276052),(949,139104999612573),(951,105015844151461),(952,109413554888838),(955,972895731106570390),(957,810736453881167936),(958,3837359652233596502033),(959,3088705),(960,3383655),(961,100617462005910),(962,1139532766213980314),(964,38689463587320367321415705),(965,11806713432827434115132),(966,8590483497),(967,1396185707835744294),(968,1017933926738911410),(973,100617461989524),(974,1540300898059345990),(975,1126021967331868829),(976,96718788507646094117044256),(977,100617461874836),(979,3514711),(980,1337586683192983560),(981,138553096519884),(982,1044961022799618244),(983,130857454665901),(984,1139537714687156393),(985,122106193731489567728869417),(986,1261090910939324424),(987,67102135271650004267352209),(989,1071986469256175665),(990,756690501184462857),(991,139654889218113),(992,103366375415972),(993,12102009949646054014984),(994,1040433780048076967),(995,1031427681043259565),(996,1044961022798503973),(997,12101532525202183102489),(998,160531986292740),(999,1139538264443338916),(1000,99517749108884),(1001,1860056469454905382),(1002,92368640614409),(1003,846776247426293908),(1004,864776896871931929),(1005,1261025489527668741),(1006,122060220711062),(1007,1044961022799282309),(1008,1261030437799796758),(1009,62870636653085369849487502),(1010,7674624745369370738828),(1011,8191223664071176011918),(1012,14094467093),(1014,801727055402270867),(1015,871608924296951023683682697224),(1016,76169411045732989051043988),(1018,986391683225854100),(1019,122060287959190),(1020,123709488136340),(1021,12953493649),(1022,12953550993),(1023,139101174423712),(1024,252559716987521837668862312452),(1025,138548129570897),(1026,8302007728900404797638),(1027,106115557138606),(1028,140204511600823),(1029,170435509936150),(1030,106115020202144),(1031,115457138711697588155506750),(1032,8194885800189954724826600075165725),(1033,463918594066292761),(1034,7969808689242353901701),(1036,12953551008),(1037,65803925516484858459704438238558289949),(1038,812173298511150848917463310344),(1039,869299193432563872),(1041,123709958062287),(1042,8781474434586324025489),(1043,139101174407321),(1044,1040435979809603759),(1045,1031423832416821381),(1047,1148524020133937318),(1048,123709958054038),(1049,103366240837765),(1050,139105000005820),(1051,1044962122310688903),(1053,1139540459775164573),(1054,118210654806169),(1056,124807187701924),(1057,124806717800596),(1058,127008962560166),(1059,824256598411124871),(1060,1130533264211607716),(1062,1031423832416747653),(1063,824251100920053800),(1064,122060220588185),(1065,100617462079638),(1067,9408852906269715611798),(1068,1148518522441531542),(1070,1148524020133961878),(1071,115461875736709),(1072,532369531816794499237045960839),(1073,846764701413154949),(1074,123708011577516),(1075,104465887043719),(1076,139101174472878),(1077,1071984270167023814),(1078,972892978166177925),(1079,1135013220110745654),(1080,140202632208556),(1081,140200014946457),(1083,17114579116),(1084,68915708509049480019157140),(1085,140202833805519),(1086,116011698274436),(1087,8302007716801951219860),(1088,12101532540045724098568),(1090,103366241173637),(1091,1139536062668251304),(1092,140203236565158),(1093,14093889002891899527230),(1095,1040453574143393927),(1096,10920936392637465042952),(1097,139102919516317),(1098,99516138307731),(1099,1396149973036507155),(1100,14429618245),(1101,4722834883621922570248),(1102,15101255813),(1103,10330568524684251570196),(1104,12987084341975309352989),(1105,1139536064547299476),(1107,1135006621900095622),(1108,1860034479021023257),(1109,188022797295683),(1110,118761350144157),(1111,1697904892972556313),(1112,138551351058529),(1113,62870636594536924620849285),(1114,9408965499558397796542),(1115,154485075001366),(1117,1720445434922934319),(1118,3088713),(1119,1148545463832068262),(1120,1396185707433091110),(1121,103366375415956),(1123,10920940888539839766533),(1124,227056064118871),(1125,1135025315879510148),(1126,118210654806173),(1127,106115557138460),(1128,1135030814108999849),(1129,1697874653382623252),(1130,138553432137854),(1131,1148545463832150192),(1132,10920940888539839889433),(1133,7674566190327542120583),(1134,1139516820879220900),(1135,96718788372538105765691417),(1136,3837359652233596502048),(1137,16980082867),(1138,76473155142657889380139156),(1140,1720444882952659003),(1141,4722834874824755675144),(1142,12986944728738600329248),(1143,14430011540),(1144,12101532530699875459097),(1146,10920940892388331913241),(1147,108312969494662),(1148,12101532540045589946385),(1149,968378385771675814),(1151,9335079422629535612992),(1152,14093889002891899428926),(1154,1540300898059345942),(1155,932341890627543180),(1157,140202632290476),(1158,31435023095294520595759112),(1159,139103321718937),(1160,16980385945),(1161,89464348038150891455676424),(1164,1477288986652753928),(1165,100616454529047),(1166,9335092931775592923223),(1167,1950128462002315286),(1169,122408425186410819356295234),(1170,999917878962176071),(1171,999917328870326343),(1172,999917328869679127),(1173,8523368657784918950023),(1174,99515802632220),(1175,38690312169093846274596905),(1176,574474002033395901436303573126),(1177,7564011834922329342097),(1178,17114833101),(1179,936844940499099788),(1180,127005875388591),(1181,99517749117085),(1182,130307430326404),(1183,1396172513696210991),(1184,126457663250599),(1187,12987084341976450146321),(1188,125358822801612),(1189,16980590821),(1190,126457663250575),(1191,2545947935142031040518),(1192,68010268572417933160194073),(1193,1031432078955454612),(1194,1044961022799421613),(1195,129757876101284),(1196,6457112614906776092808),(1199,15101255828),(1200,1035925232349929606),(1201,14905541226988472623148),(1202,1540278906014588953),(1204,2150175607069896720337866884235308),(1205,96718788372538105765634065),(1206,1126026915805282482),(1207,10330613566177009647636),(1208,1148548761964372158),(1209,17114456254),(1210,140204712927415),(1212,123709152469145),(1214,17114603665),(1215,140203236532407),(1216,761192459732680849),(1217,123709957603473),(1218,96718788507646094385348637),(1220,89471284018418509091504132),(1222,93695846661227923003334678),(1223,1474686),(1224,1697914238821498888),(1225,1031427680908943508),(1226,106113073659928),(1228,9298028307393566195766),(1229,8560329705973257527431),(1230,140202833731774),(1231,138551351058559),(1232,999917878962176135),(1233,7305658333200229924999),(1234,140203236565190),(1238,123709555318944),(1242,123709555343455),(1244,1261025489527685137),(1245,129757876101316),(1246,463918594066292758),(1247,98967187603558),(1249,8191322758109539254407),(1250,9408974510595741392935),(1251,13154812006),(1252,119860593524916),(1254,139650862686305),(1255,5756032705080064180249),(1256,981897982156013608),(1259,6494042131851214160008),(1261,95669055627419),(1263,1031427681043259561),(1264,12819292332),(1266,7305698876042572267655),(1269,1139536065151279230),(1272,138550747259012),(1273,1044962122311000230),(1274,9408970011955795984558),(1275,15101190304),(1277,17114833089),(1278,815247201408360596),(1279,123708011577509),(1282,1139536614974202025),(1283,9335183032362355490985),(1284,1040432131183337622),(1285,986376289861664908),(1288,129757942767783),(1289,16980123805),(1290,720662261975318589),(1291,8560329705972452130982),(1294,8264843959344669401113),(1295,139104060399804),(1297,9335183032362355581100),(1298,8191178622027588354190),(1299,8707894651363545030829),(1300,140204712845493),(1301,26296424220603845705908244),(1304,1130507972356915350),(1306,702645111263600673),(1307,15302197353),(1309,124807321936022),(1312,15436906601),(1314,140204712976577),(1316,576483294439481364),(1319,25233981481),(1320,1261030437330010132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696219,get4 s2696219 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696219 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b54190865b0f65 0x15642cc816b0236 0x56a0d2c4f50be2 0x13a427387590956) (w 0x1a420adc94b09f2 0x1c920cec0ef033a 0x1c741ed88a308d6 0x7ee13e80d107f6)) (q (w 0x6720dfc1bf0d6d 0x812124c02311fe 0x189c1448205869e 0x252c3a182d509d2) (w 0x16ac12484ab0eb2 0x6740fd84f50bde 0x198c07780230162 0x1ae40ad8690833b))) (q (q (w 0xa5a0adc0ef033a 0xeec132815b05aa 0x56e011819d0d72 0x6f20cec18d0cc9) (w 0x60c32741bd944e 0x18c1a889f7034a 0x171c10286cf0dfe 0x19b431181bd067a)) (q (w 0xaf427384e909f2 0x12ac3ac894b08e6 0x13d42f785ab0d22 0x198c07780b11222) (w 0x7ec31841bd82b6 0x9260778023037a 0x46418380e50a25 0xe24326816b00b2)))) (q (q (q (w 0x18c335824b11e2 0x17c42ac878d069e 0x17bc2d585e70e2a 0x92437a80b109ea) (w 0x6f4330815b0cf6 0x8ec27042498cc6 0x15044f08a310996 0xdc212ec753109e)) (q (w 0x18cc1a789f7033a 0x18c1a881a4833b 0x81436786ff0c9e 0x171c1dc825d033a) (w 0x13e4144833d068a 0x252c2aa82bd09d2 0x16ac12484ab0eb2 0x19840fd84f50bde))) (q (q (w 0x2c4331815b037a 0x19c2011c0ef0046 0x176427a40ef831e 0x38607085a082b7) (w 0xb720cec0cf0d5d 0x1c434841bd8792 0x244407440718046 0x17d2102c63103f7)) (q (w 0x263428a424981b2 0x151407382f1115e 0x9762f385f70be2 0x22aa131c4c901d1) (w 0x9a63228331136a 0x1a92136c01f06e1 0x13d4131825d011a 0x1c410280230162))))) (q (q (q (q (w 0xc0c01140719482 0x22bc27a407180e2 0xc0c03886f4811b 0x2c448e40238046) (w 0x97617888a880e3 0x16ec08c841312a1 0xa26338864300c6 0x1d8413280ab0651)) (q (w 0x22a4174828905aa 0x17c42ac85e70006 0x150433080b109ea 0x7ec31880e7052a) (w 0xa22055c69101d2 0x179c07380ab11ca 0x2c427a85f10ab2 0x7ec31887530cc2))) (q (q (w 0x1a92055c69101d2 0x1d4c05581bf837e 0x27ac07440ab8d22 0xbc445486308513) (w 0x7ec27a85e70512 0xa2605586910162 0x3960d280e50231 0x221c031816b057a)) (q (w 0x189433786a90c82 0x2c427a85f10ab2 0x138c3c58458834b 0x1c1b083b90752) (w 0x140c1e082bd127a 0x288c0f9872d0916 0x78c26280b107ba 0x3741578606852f)))) (q (q (q (w 0x78c31e8a09104a 0xaac0aa824c8543 0x5560b386d505d2 0x1934031816b01c9) (w 0x55422c84130b22 0x135c26c82bd0542 0x17c42ac85030a0e 0x2c427a85e70bee)) (q (w 0x3960f184c50a1a 0xd2419e87cb0cf5 0x139c274848d07b2 0x78c102829701ca) (w 0x17c42cc8541098a 0x2c427a85ef0b56 0x69413e80230ea6 0x1984055828904c6))) (q (q (w 0x2ae34880e903f6 0x18c40df889f0cf5 0x7ec27a85f10ab2 0x39634887530162) (w 0x18c40b587bd0e4d 0xaf413182f10daa 0x13d42f88559110e 0x1a4433080b103f6)) (q (w 0x55605580b501ca 0x6942a0827d1271 0x2d4072815504c6 0x1a4401186610156) (w 0x1f6c29c40ab83f6 0x9a405540e58cb6 0x17bc2d585e70e2a 0x2ae05880e909ea)))))) (q (q (q (q (q (w 0x19520aac38f0a11 0x12742a080370772 0x3a401183dd0ea6 0x2ae05580378d22) (w 0xde0558037146d 0xe011800300e1 0x12642558a1113e5 0xdc01182cd08be)) (q (w 0xe01b87590006 0x20dc38d823f0401 0x9fc19a87c50422 0xbc433740238502) (w 0xbd428b40378d06 0x2ae06c884c80e3 0x16c434a86f704fa 0x1b943548105021a))) (q (q (w 0x13cc16f884081d3 0xf1c13e88590372 0x1c1434a86f709ee 0x1b9435480e90e12) (w 0xf1c1fb83ec81d3 0x191c1648464834b 0x1bdc25583f706be 0x1bdc18186d8837f)) (q (w 0x1c1435d86ef037e 0x21aa0dfc5270a4a 0x171c1af41fb8986 0xba408582a4840b) (w 0x1bfa11fc4a30a2a 0x125c248867f0f62 0x179c2fb823e84c7 0x1c1437b826309ea)))) (q (q (q (w 0x1b940df827d0dca 0x3a635480e90d2a 0x6761ed819d07a5 0x11320dfc2730421) (w 0xb14138423f82f6 0x203440c886504d3 0xa5e120881e8513 0xdca150c0030d65)) (q (w 0x16ac08c82a59252 0xabe2f885ef0ab2 0x1dac00183f70d19 0xaaa161c64709f2) (w 0x63c3ff42c98096 0x2560a0809485b7 0x50626683570909 0xb7608681050669))) (q (q (w 0x6608c80190229 0xcac3fe82d905f5 0x12c44442d984f6 0x171c1e9404b934a) (w 0xc3e24e8a0685cb 0xca60dd88430fbd 0x257a198c2b105cd 0x8bc14c433381ae)) (q (w 0xcdc19c83ec868f 0xd460ba87408697 0x27221aac8070fad 0x1a321b3c43b086a) (w 0x12ac4ab436b8006 0x7061c681c0870b 0x14521c6c2170b01 0xd341b6438f85e2))))) (q (q (q (q (w 0xe841b1434d8732 0xbd617a85148733 0x1eda1cec8d309e9 0xfec1ed43a58216) (w 0x10c40c4808e875f 0xf0621189a0811f 0xf7e08c894f0235 0x5521f0c0030c71)) (q (w 0x7c419d415589ce 0xfe41f789a101e6 0x11c41741f189da 0x177a023c27d10ba) (w 0x1d02034c06900de 0x10642d7406f82f6 0xfb63d481f887cb 0x17a20fdc35703f5))) (q (q (w 0x86e105821b044e 0x65405083a7012d 0x89e21b8146832b 0x14c0e788b70231) (w 0x40c08485d2839f 0x101e0318912874f 0x14c02d80a30a65 0x11064938370884f)) (q (w 0x462059c4eb0165 0xaba228c0530072 0xd5c402445980c6 0x11ce32d881088cb) (w 0x242246c49711e9 0x9fc13844a1844a 0xb4c06482718646 0xe261c48306894b)))) (q (q (q (w 0x171a0a3c423028d 0x32c1d744b5886e 0xf54013887c8197 0x64c065803d0252) (w 0xbc1ad8146804f 0xf61e683f707aa 0x1972065c34107b5 0x7ba079c0fd01e6)) (q (w 0x117421180fd8772 0x42c418419388ae 0x64e1fb819283df 0x8621adc6d90d2d) (w 0x4cc4e44219887e 0xdae1b58696875f 0x996132886908c1 0x64a0cec3f90339))) (q (q (w 0x13ca0c9c68f0ef6 0x2a405683ef0806 0x2b622f83c707aa 0x100e2e384ad1375) (w 0x10dc09b80b30815 0x2ce1e383d10b8e 0x1a5c397830f0a05 0x125c336848f0e9e)) (q (w 0x67e348819f08be 0xf041ea802f0469 0xf1c23282e5028e 0x2ce08180b2846b) (w 0x19740fd8477138e 0x117c24c841f05c6 0x2b42e389c685cb 0x19740fd847705ca))))))) (q (q (q (q (q (q (w 0x117c24c841f05c6 0xb96181869685c7 0x2fc05685c707ad 0x12a205fc3c707f2) (w 0xb8c24c845f0e5e 0x171c05980ac861f 0x117c18784af08da 0xdc2056c49903f6)) (q (w 0x15d42d581f50f92 0x18c27a85f10bde 0x26fc4d281c30692 0x126422f84770d32) (w 0xc3e23b89c68167 0x166c10a88bb0af5 0x7dc0fa868505ea 0x70c0f384bb067e))) (q (q (w 0x16144228485072e 0xcc1ae806306e2 0xc3c19e83450cba 0x17bc2ba85f70b56) (w 0x1a5427a85f10bce 0x126422f847707ba 0xb8c33680b3015a 0x291434b40ad833e)) (q (w 0x149429586990d0e 0x8d61fb82348167 0x8d434780b30159 0x2fc4958382815b) (w 0xf1c1a285c701e6 0x2fe24c819c8167 0x188c05f83f90165 0x12640fd82e3015a)))) (q (q (q (w 0x2fe1b383ee8167 0x7c4237821b0951 0x3cc05f872f0166 0xf1c1a083f9068a) (w 0xdc20cec5c7086e 0x13d42f785ab124a 0x67c1e3852503e3 0x115210dc063067a)) (q (w 0x29240b381750a46 0xf5434380b50a4e 0x10dc10d868f06b6 0x188c2e3866d078e) (w 0x224c34b421b833a 0x1f7211ac16d0c7e 0x16420842e381ba 0x29420985330896))) (q (q (w 0x8d408c82e31492 0xd4c2d985790b8a 0xdc41cb83b50692 0x15642d585d10b0a) (w 0x149427a85f10bde 0x1a2410d83f70d1e 0x2cc349819f0d2a 0x18c2e383ff067a)) (q (w 0x263c336819d0c46 0xb743338684833b 0x10f43ee421b81ba 0x16ac1b883490436) (w 0x13d42f885ef0a8a 0x188c34780630a4a 0x1a4c0cf83f907ee 0x19b41a2833d0166))))) (q (q (q (q (w 0xf5210dc19d131e 0x149c0f84235816a 0x18c21e835b0d0e 0x19b419e819f078e) (w 0x7c610d819d131e 0x7c431180f30eed 0xd141e3819d0436 0x42c1fa419d85ca)) (q (w 0x86e029853283e3 0xb9615782e380b6 0xd82187c267089d 0x46a19fc9a50096) (w 0x6e02b80930036 0x24e21b843d1391 0x173a1adc1030cb9 0x7ea1b3c4c70876))) (q (q (w 0x8e428b41fb8932 0x3f607e84528473 0xe921cbc2670899 0x1b445943a582fe) (w 0xf5e1dd869687a3 0xae2067c0cf10d9 0x24a079c0f307f2 0xfe434883d30682)) (q (w 0x127c0ce42b9878e 0x67c23f81c90cda 0x56c34880b30d26 0x21441f986850692) (w 0xfe41e383d30572 0x1a62059c19f01e6 0x1a3c0c988570a4e 0xf1c1fc80f30166)))) (q (q (q (w 0x1a6449a80be82b7 0x2cc0ad85250d2e 0x2ce07983f9078e 0xd6a05fc0d505f9) (w 0xd0434840d58212 0x56e1e383d301e7 0x10241ac879f1391 0x2fc049810907e6)) (q (w 0x64e0ad8765078e 0x1fda0cec75b0b65 0x18fc0b6839d01ba 0x149405a819f0c46) (w 0x24c05987650326 0x10a44e4419382b6 0x1a3c07e82b98846 0x4f401e815b0326))) (q (q (w 0xf60c9868f0166 0x18fc07e82c30d2d 0x64c34782b9007a 0x276c0ae403d82b6) (w 0x42404386b113ca 0xbc43c440fd82fe 0xc140b1415b8a4a 0x56c34382c70112)) (q (w 0x188c4778675057a 0x67c1fb868f0166 0xf1c0f88685007a 0x25a0c9c0bf02fe) (w 0x1a1c0a4827502ae 0x37406a896f00ee 0x156405986230326 0x1a3c29284f50be2)))))) (q (q (q (q (q (w 0x5fc01e819f07ee 0x182407ec0fd017e 0xd241ba804f11f2 0x16ac2c2866d06da) (w 0x1a3c29284f50bde 0x2cc311819f07ee 0xe6c0ce4157807a 0x5b42c7839d1142)) (q (w 0x7c434281570c7e 0xdd41b6805b0692 0x16ac1e386950d12 0x67c27a85ef0ba2) (w 0x1a3c29280b30c46 0x8020abc03d07ee 0x97c0cec49d03ba 0xd5c4e487850272))) (q (q (w 0x36c01681d10d26 0x28c34281f111de 0x14cc304875b0d2e 0x17c02d83650ace) (w 0x19b401a841d009e 0xe74450811b089a 0x1a2409e816d1492 0x17c42ac83c70d2a)) (q (w 0x17bc2e885e70f02 0x2cc311819f09ea 0xf41fb868f0a4a 0x55a016c157067a) (w 0xebc0ae40db9132 0x3f4084808706b2 0x18240bf80db017e 0x2cc311804f00be)))) (q (q (q (w 0x45a016c02d0c7e 0x15641e3802d054a 0x13d42f785ab0be2 0x14940598623033e) (w 0xb601e83f70d1e 0x18c4788929022d 0x188c1e3802d0cda 0x16ac2f885590166)) (q (w 0x1a3c29284f50bde 0xb601e819f07ee 0x45c03b804f0131 0x36e0bf80dd01aa) (w 0x8409cc937037d 0x4c41ac865d00ee 0x36c0ae83f5025e 0x2cc31183c70116))) (q (q (w 0x149427a85f10ab2 0xf40cf83f70d1e 0x36c0ae415782fe 0x1ec50540db82fe) (w 0x21c04480bf0422 0x4cc3cf850101b6 0xf1c0bf81571392 0x17c42ac80b30c46)) (q (w 0xec40cf852509ea 0x1a3c01683b70c12 0x67206dc03d07ee 0x22c32e83630052) (w 0x9e4050809f010e 0x12740d682828053 0x19741b180a183ba 0xc7a099c0870116))))) (q (q (q (q (w 0xb0425989630462 0x1d40a28143088e 0x62c34381330136 0x29c34281f10052) (w 0x9e4299875b0146 0x37401a804f00b6 0x46c2d985af0cda 0x5b42c78a49073a)) (q (w 0x1a5434480db0c7e 0x16640598623078e 0x17dc2f8855d0ab2 0x13d42f785d10bce) (w 0xed41d8819f0a4a 0xb41db86090766 0xa601e83f70d1e 0x163c08c821b0b65))) (q (q (w 0xf4431f816d016e 0x1a241d883b50766 0x1072016c0150d2a 0x2dc450844d05ca) (w 0xd62f785d102da 0x1dc50581951391 0x62c01680350c7e 0xf1c34a868904ea)) (q (w 0x17442f88559016a 0x37429284f50bde 0x67c01480d500da 0x188c01e83f70d1e) (w 0x85c18f402d8166 0x14943a484f4806b 0x1d60bb89b880db 0x29e14f8897038d)))) (q (q (q (w 0x584098826f120d 0x272404580a705d2 0x5b431f80771416 0xb40c5866d0fc2) (w 0x1b434380750c12 0x7c406a8685002a 0xf1c34480dd07d6 0x151405a80b30c46)) (q (w 0xa427a85f10ab2 0x67c1fb868f0a4a 0x22c1d7402d807a 0x53a053c16302be) (w 0x29c17d807b05ae 0x5e40b686870c7e 0x28543c440d582ce 0xc041d2868700f6))) (q (q (w 0x29c17488970d0a 0x1a24002863f0a8a 0x35400c811900a6 0x2d401680750c12) (w 0x149427a85f10ab2 0xf40cf83f70d1e 0x5fc01480b30c46 0x156403a86090c7e)) (q (w 0x1a3c29284f50be2 0x188c01e819f07ee 0x107440d40058166 0x2dc450853301b7) (w 0x6408c8053000a 0x1a2403a860901aa 0x2d405986230d2a 0x17bc2e885f10ab2)))))))) (q (q (q (q (q (q (q (w 0x1a3c292802909ea 0xb401e819f07ee 0xec44c8370800b 0x1a2420e80198a66) (w 0x1fbc05280b50d2a 0x188c00281110226 0x17bc2d585d10166 0x1a3c292802909ea)) (q (w 0x1d601e819f07ee 0x1a5434480191035 0xfdc3478525033e 0x2d405c8075007a) (w 0x140888113014a 0x16ac2e880b30c46 0x149401484f50bde 0xf40cf83f70d1e))) (q (q (w 0xdcc01d83de8033 0x16ca03ac3b711f2 0x29c1d982e91116 0x2ec1b9854b02fe) (w 0x1a5434480010076 0x631f80a50226 0x182400083df0881 0x4443f7801900ea)) (q (w 0x174401680050226 0x17bc2ac85f70b56 0xa427a85f10bce 0x2cc31183c70d12) (w 0xfdc3478525033e 0x3cc4774001807a 0x272002c001016a 0xb1c13780890786)))) (q (q (q (w 0x5240a786870262 0x156408c816702f2 0x1f429284f50be2 0x2cc47586228033) (w 0xfdc3478525033e 0x10741718029807a 0x2cc31186950d12 0xe1c01e83f70d1e)) (q (w 0x67c133402d8002 0xf41fb868f0a4a 0xb4171881b00eb 0xa429286950d12) (w 0xf41fb868f02da 0xb600280b30c46 0x1a54344807501b5 0x5b400083870a4a))) (q (q (w 0x188c01e83f70d1e 0x74434940a78166 0x197205dc349033e 0x7c405d835d0142) (w 0x37406f87810d0a 0x159c27a839d0bce 0x14c01680a3014e 0x5b4524866d0052)) (q (w 0x67c0598623078e 0xf41fb868f0a4a 0x2b4348402d800a 0x236a050c0b30c46) (w 0xd8c020817f0786 0x18fc03e83790142 0x272050c001005a 0x57409883c30272))))) (q (q (q (q (w 0x5fc03e8109010e 0x18c07e866c814f 0x64c06e8019009e 0x2cc31180a7017e) (w 0xf41fb868f033e 0x4016863f000a 0x226447c40018142 0x2d427a85ef0b56)) (q (w 0x18240bb805f0052 0x67c05986230002 0xf41fb868f0a4a 0x1617f83d68003) (w 0x1f40a68937058d 0x1a5a00cc18b017e 0x272014c18b05b2 0xe3200cc019010e))) (q (q (w 0x237c4458519046e 0x1a1c178815b0fa6 0x1a5434486850052 0x17c42cc84130c46) (w 0x149427a85e70bee 0x16bc11e4029870e 0x222c34e87890b12 0x149427a85e70bee)) (q (w 0x12cc2c4402d8892 0x28ec23640a18b5e 0x12c4348849f0b8e 0xc8409f866d0d2e) (w 0x17c42cc85af0142 0xa4224843d086e 0x17dc47489470c12 0xba429284f50bce)))) (q (q (q (w 0xe1c1d9802d05e6 0x104c1f480750126 0xfdc347819f0002 0x1a540598623007a) (w 0xe4a016c6870d12 0x1f4258893702a2 0x163c31f869702fe 0x140c1228a308143)) (q (w 0x1a5c25883bb09c2 0x284016827b000a 0x251c30484490052 0x104c1f480750c46) (w 0x24c0cf85250166 0x1a3c1d983b10002 0x18fa002c03d07ee 0x5b434b86870c3e))) (q (q (w 0x188c002844b02f2 0xfdc34785250166 0x24c03a8413007a 0x9ec00c40058002) (w 0x1a1c31f807d0786 0x11340b3817902da 0x251c3048093000a 0x1494000841300ea)) (q (w 0x188c01e83f70d1e 0xbc44b540018166 0x663ea8116800b 0xa61b083a91169) (w 0xb61a180790725 0x13cc15980c51185 0xf613e845f0796 0x117c0f189550421)))))) (q (q (q (q (q (w 0x2a41534075807a 0xa4203cc07504fa 0x285c0dc846f0456 0x117c01e807500f2) (w 0x1eb4007403d84fa 0xadc27983c90b8e 0x120c1b080490556 0x7cc4aa821104fa)) (q (w 0x172a03ac4c308be 0xcd203cc1e70376 0x1e2049c4710fbe 0x12240f380930956) (w 0x11b422f803d00ea 0x12240f3809311ee 0x1d601e845f00ea 0x79c19b81bb0125))) (q (q (w 0xf422f8487090a 0x288c2e5407580ea 0xf404981bb0372 0x9f403a83c709e6) (w 0x2644527403d88be 0x266a03cc063092e 0x117c03a803d06ba 0xb7c148403d8932)) (q (w 0x6e425c40758372 0xbe440387c68127 0x29e06282488143 0x582056c0f50809) (w 0x10b40f740b38262 0x29e06880a68177 0xf0205fc0d90651 0xbfc05040d5879a)))) (q (q (q (w 0x3ce16d88d08143 0x15fa07ac4950495 0x5fc3db40fd8946 0x45e24a84068223) (w 0xd1a098c52b0f11 0x38c0e7413385ee 0x4fe24887008273 0x1c320a1c4910d4d)) (q (w 0x13f4212414584ba 0x5363df86c08293 0x139c2e0823b090d 0x55e248864e82a3) (w 0x25ba0afc4970d01 0x1ca0b0c75b0e6a 0x20d2004c009001a 0x10ac4d041939092))) (q (q (w 0x6762168456832b 0x1a020cfc4291045 0xe241b841ad8006 0x10641d141bf86e6) (w 0x1b6c0ff41c7882a 0x1a5a078c1b301e2 0x3c20e7c6fb0366 0x3c637d8697093e)) (q (w 0x74634b81bb0df5 0x56410e8229012d 0x1c0401485fd023e 0xa6c4de81c305d2) (w 0x1c74275827f053a 0x3e437389050e1a 0x18640c2812301ba 0x210c14982bd00de))))) (q (q (q (q (w 0xc64458868103a2 0x1c542f885450b32 0xa606680070bce 0x20cc30c82bd00dd) (w 0x22c4340802900d6 0xa62f885990632 0x1ae27e84390a3d 0x33608e86c90df5)) (q (w 0x14f43ae87d10661 0x21fa07cc3cb0502 0x12c37d411f87f6 0x1c34292839682b3) (w 0x3ec38641d181f6 0x5c40e8841b03bb 0x1fec0af86191006 0x194408f86f1030e))) (q (q (w 0x13c440a411f819a 0x33e09486c5019e 0x1bea094c52503b9 0x5c627883d9068a) (w 0x1b140b880ab0df5 0x254187411f823e 0x16642a4825700de 0x1942f886191006)) (q (w 0x1a040af85cb09ea 0x194406680f902e6 0x25645886bf009e 0x1d1418787ef038d) (w 0x1c1430c880302f6 0x17bc2e885ab0dae 0x14f207cc15f09ea 0x1942e583cb025e)))) (q (q (q (w 0x22c435f804f01f2 0x1bea032c095027a 0x19603286d3017a 0x2562a3856d03e9) (w 0x25e207cc8070f81 0x32c37d412f8792 0x23da065c3fb01a2 0x1eac013871d011e)) (q (w 0xf6c2a7812f0196 0x25e427883fb01a2 0x33c09240278de2 0x22c4013408f81a2) (w 0x57c01484f48197 0x3dc35580cd0196 0x5f401380d10d8a 0x33e04781870d7e))) (q (q (w 0x32c527802900c9 0x33434081870d7e 0x344093808f02fa 0xf92047c027019e) (w 0xc3c3a28401081e 0x32e27a85ef0ba2 0x1aaa067c5f30df1 0x23e047812f8636)) (q (w 0x34404787650dcd 0x9441d980ce811f 0x228418f82bf0196 0x5cc09a82551022) (w 0x17bc2e885f10b32 0x103437c40cf949e 0x32c12a88ed0766 0x48a0b8c1731022))))))) (q (q (q (q (q (q (w 0x5f436281c780ca 0x3443408a4f0052 0x14ac18c83f90dce 0x71a0e8c08f004e) (w 0x1b9c01380d1018e 0x31e0be808f07f2 0x1c7c1a184f104d5 0x5f436280c682fb)) (q (w 0x25a20bec31903a2 0x16642e8817104aa 0x17c42f782ef05d6 0x1a040af8a4f019e) (w 0x5f432880cd02e6 0x34436b8705070e 0x9c29583f90dce 0x61440140cf811e))) (q (q (w 0x19440881230196 0x17c401486c50b32 0x5cc340815f149e 0x1b5c3828651019a) (w 0xc641fc86e701a2 0xa604780270a56 0x13ac0de83170f55 0x1b14482871f0e1a)) (q (w 0x9c38a80c701ba 0x23c18c83f90dce 0x3440e889fd019e 0x2fc01140658052) (w 0x4fc22f85a7051e 0x13d437d81cf091e 0x27f410580650bce 0x344295802903a2)))) (q (q (q (w 0x64407d4023804e 0x3441fc86e7023e 0xa604780230d7e 0x12ec3ce85f90e01) (w 0xa6440788c90386 0x1c34252841b05d2 0x151438a85f70052 0x4a452785f10bce)) (q (w 0x1a04064819109de 0x8c35f811d023e 0xfe4373802701a2 0x2b2011c12f011e) (w 0xd040494027830a 0x139c48587ab0053 0x1d2c46a86bd00d6 0x37c1ce40658e1a))) (q (q (w 0x166440885390cb6 0x13d42f8855900b2 0x15c12c408f82d6 0x14e432d858311d6) (w 0x1e8409984b30a6e 0x38c06f85990a8a 0x1b42f882bf0582 0x23c0bc84f502b6)) (q (w 0x2bc03680e30a56 0x9cc2494057852a 0x23e178813480db 0x1132049c07b0fc9) (w 0x6a402840c78766 0x6000836a8193 0x32e11782330901 0x2532000c001131d))))) (q (q (q (q (w 0x9a419540cd875a 0x1cdc37040cf864e 0x1d6437040fb8dce 0x476373800105aa) (w 0x1acc29380fb0dd1 0xb54000411d823a 0xd543ae88a6823f 0xc0784129900e)) (q (w 0x77c0ec812881e3 0x70c297834f0e02 0x8c31c80e701e2 0xc37d412f8006) (w 0x7540ed812882b7 0xc078812f0d56 0x18c1a785d681e3 0x8c31c868102be))) (q (q (w 0x1c040e180f9034e 0x9f444285cb03ce 0x21ba07cc8070eba 0x3e4094c6ab13e2) (w 0x1aac13e8807110a 0x1bec055812881f3 0xcaa094c6ab04fa 0x4be18c85250e62)) (q (w 0x4bc27a869f0bcd 0x14944ff86f0825f 0x7d42b885ed09ea 0x4be0d3812f0226) (w 0x2ac09789f11331 0x18e409481c30df6 0x9f405a828f0046 0x1c04094823b0d56)))) (q (q (q (w 0x1aac17f827d1052 0x4be07c868102be 0x8c31c80630d01 0x46c0b3829682e3) (w 0x70c0fa85730aae 0x18e434081a702e2 0x229a0b8c15f0046 0x5c4147417d818a)) (q (w 0x4bc13e81e102fa 0x3e635580f90252 0x7401887f90de1 0x232c0be80ab051e) (w 0x9f40118639021a 0xfdc37840318dce 0x2840be801d07e2 0xc438882a70f46))) (q (q (w 0x9f407c86e7078e 0x8c31c86810d56 0x1c344e285348063 0x292408d85250aa2) (w 0x1bc400e816d00c6 0x8c31c83dd07ee 0x3e606b8651016a 0x1b9c094c0e71455)) (q (w 0x2d4011863901f2 0x4a6174812881f3 0x201c14581b90df5 0x2942097c30505f6) (w 0xa400e41718e32 0x10b411386f1001e 0x5c406e877705f6 0x18e405a80f91342)))))) (q (q (q (q (q (w 0xa61ee82e90046 0x74378842d1061 0xbec40382930372 0xf740118639060a) (w 0xa4a014c0290212 0xc1417d88070372 0x3e405a812881f3 0x18e401486e70df6)) (q (w 0x3e437d40298046 0x13bc278802902fa 0xa60188681025e 0x172c37d834510bd) (w 0x148207cc4f10502 0x12ec287870d11aa 0x17b427a829908fa 0x15c437387170f02))) (q (q (w 0x72408b88130ada 0xfb4272890c8253 0x186413789d6825f 0x171a0b4c16702d2) (w 0x225437381371262 0x5a409780dd01ce 0x118c25081290e02 0x2419e846b08d2)) (q (w 0x2ac2e583cb07b2 0x233c0118639052a 0xa3c0d382d3058a 0xa407c828d100e) (w 0x5f4340803102be 0x8c31c80630df6 0x10b44d040098d02 0x3e61e3800907ee)))) (q (q (q (w 0x4be38689c50539 0xe742a885250e2e 0x29220b4c16d14a2 0x5b4032c0650a4a) (w 0x7405a80d70ca2 0x8c31c83dd0de2 0x8c032863882e3 0x1fbc06d40658de2)) (q (w 0x13d42f785ab0ba2 0x15d44c441918a4a 0x6fc38085ad0392 0x23541fa834906ba) (w 0x14c42b085a10322 0x19405c865b0eb6 0xcc36b870502da 0x1bc400e8063078e))) (q (q (w 0x18e406f80dd07ba 0x60413840658046 0x1944678651051a 0xd74422406582e2) (w 0x4a404a87010386 0x1bc400e8293034e 0x8c31c806307ba 0x1c5c0c8812e812b)) (q (w 0x2dc05c85510a66 0x233c0b681690fc2 0x5c40318065012a 0xf7407c86f1003a) (w 0x18e434086d70e0a 0xa4018815f0046 0x1c32019c0090066 0xa7448281c31112))))) (q (q (q (q (w 0x154437d87170e2a 0x39c40987e10e02 0x1a04378816d00cb 0xa2204ac0230c72) (w 0x25422283190e62 0x25601880330dce 0xc8c1a082250101 0x65c1ec814f10f2)) (q (w 0xa3413f84f10526 0x59c032408181ae 0x9fc04086f10716 0x233c32880d7051a) (w 0x1c01986e7012a 0x18e434080290012 0x96a004c0310046 0x12644aa40299182))) (q (q (w 0x1d6c3f0403188be 0x29242f880b90ab2 0x5b42928191149e 0x3c4004403380c6) (w 0x8c31c40658dce 0x25600186e28103 0x1b82078c0030dbd 0xc4c41440f98006)) (q (w 0xd5c21e83f48253 0x7600e8000825f 0x53e14080c50521 0x14220afc4cd12e1) (w 0x13e41e4896d050e 0x26410f808282d3 0x70c45f4083813e 0x12cc07180e482e3)))) (q (q (q (w 0x64621686e081cb 0x16e20cbc16b139d 0x82081c1030212 0x1f5444041a980da) (w 0x10d44e841c78c0e 0x1a0c4fd8680839f 0x7760d6867683a3 0x77e33181fb146d)) (q (w 0xe942da820d0351 0x12ca0d4c28502fe 0x32e09a831f0196 0x83c0df84270275) (w 0x12cc0f5812b002e 0xba417982a902ca 0x16bc2d9859d0196 0x5e4450858f0af2))) (q (q (w 0xe0433f86730ce2 0x1e042f88599072a 0x17bc2e885ab0bce 0x18f433e852509ea) (w 0x78c0c587e683c7 0xe841d681c70352 0x7c41a4835706b2 0x13d42f785ab0216)) (q (w 0x6a61e3843d0a4a 0x8604f802100e5 0x1f8c04b80410731 0x1a02020c0cd00f6) (w 0x16ac0e3818b09a2 0x74429284f50bde 0x30c2da418b8692 0xb3c34040c390c6))))))))) (q (q (q (q (q (q (q (q (w 0x11341d880210112 0x2010c24f02fe 0xdb419e81e3919a 0xaf44708021088e) (w 0x5e4087817f0186 0x16ac1a481c70ba2 0x19c429584f50bde 0x2010c35d0316)) (q (w 0x8e434140c38ee2 0x111c2be82210bba 0xcf41f3836d0736 0x19cc06188ef07aa) (w 0x17dc23b81790cfe 0xd240e085d10bce 0x14ac27a85ef0b56 0xf1c1ae818b0ce2))) (q (q (w 0x8431e8681081a 0x109c1b8402183ba 0x23bc20e833d11ee 0x1a041498a290d06) (w 0xd2433f8673057a 0xd741da844b0b56 0x17bc2e88021089e 0x19c40bc852b09ea)) (q (w 0xf401b40218316 0x4c4340867b1452 0xd7400080c30042 0x860ee818b0ce2) (w 0xd9c1108935039d 0x108428880ca821f 0x18f20e0c8a10b5e 0x40d681c10cc2)))) (q (q (q (w 0x19fc339847b073e 0x1e042f885990692 0x13d42f785d10bce 0x105c34086710a56) (w 0x5e40008a290d06 0x62c33880210cfa 0x7060d686770d02 0x37415481a91281)) (q (w 0xe7434182e9006e 0x16bc39a810f0196 0xd2433f8673081a 0x17c42cc80210cfa) (w 0x19dc34085e70f02 0xecc2258467035a 0x17440bc81c1089a 0x19c429584f50bde))) (q (q (w 0xde029805b0316 0x274417483a90165 0x93c036807d11be 0x5fc449809f0132) (w 0x33402780370c7a 0x71c2f885990042 0x19dc34083490b56 0x70422683b1035a)) (q (w 0x13d42f785d102f2 0x20740c586710a56 0x5e41a481ad0cee 0x17bc2d585f10ab2) (w 0x62c338852b09ea 0xde19980008043 0x2742036c0d70001 0x274203ec5e3135a))))) (q (q (q (q (w 0x191c21583670b7e 0x26629386810d06 0x27e25585c71375 0x1a0432380ef00f9) (w 0x19c203ec3f70132 0x1f433b409983a2 0x26203ec6810162 0x1f433c852b0a4a)) (q (w 0x26621f887680fb 0x2742059c7110001 0xa0400040d7887a 0x43e18a806a81df) (w 0x2320c5c0030e09 0xe72046c34f0922 0x6ac00041a98fb2 0x70614580008357))) (q (q (w 0x20e3c28f0001 0xa3400041b7836e 0x7461688000839f 0x2068c0d10001) (w 0xa4c00041ef8522 0x82e389800083e7 0x2069c0d30001 0x36400040c5818a)) (q (w 0x6c60d8800081b3 0x2106c27d0001 0x6cc000420f84fe 0x6e60dc80008367) (w 0x20ddc1bb0001 0x1f04000421b85c2 0x8963d18000843f 0x2113c2cb0001)))) (q (q (q (w 0x21cc000422b8f36 0x8c641e8000845f 0x211bc7d10001 0xb3400042398fe2) (w 0x9164298000847b 0x2124c8ad0001 0x1a2c000424b879e 0x96646e800084a3)) (q (w 0x212dca290001 0x233c000425d8722 0x99e49d800084bf 0x2134c92d0001) (w 0x264c000426b90ce 0x9c6415800084df 0x213ac60f0001 0x2f4000427b8a7a))) (q (q (w 0x9f63308000817b 0x213fc85f0001 0x30400042818f06 0xa0e4a980008183) (w 0x2142c6c70001 0x2814000428793be 0x68e0d180008517 0x2146c5050001)) (q (w 0xa2400040bf817e 0x98e13180008513 0x2147c75d0001 0xf40004047808e) (w 0x2860508000807b 0x203ac0750001 0x2ac00040a7814e 0x8e01180008157)))))) (q (q (q (q (q (w 0x20ccc1990001 0x33c00040818102 0xa464138000819f 0x2032c0650001) (w 0x5f4000414f829e 0x26004800082fb 0x2018c0310001 0x83c279400182d2)) (q (w 0x60c123416989fe 0x91e24884f48307 0x1bc437380bb0d55 0xb6c05d82a08527) (w 0x4843348586852f 0x22740c788690c8e 0x1a8434d83f706be 0x42c0594121852e))) (q (q (w 0x48436f86a3052f 0x3cc00441218526 0xc35586bf0de2 0x8b417982f70242) (w 0xf400e400985d2 0x48608e84f481e7 0xa4635982910dcd 0x1fb213fc34504fd)) (q (w 0x3442ef872901de 0x95c030889a853b 0x177c0138613092e 0x7cc14781a70376) (w 0x18614880d1023a 0x16542b7849703f1 0x1b7c309806f04ae 0x49c0c48185009e)))) (q (q (q (w 0xa44068811d024a 0x110a092c061057a 0x9340b180fb0996 0x70c17482110112) (w 0x4d41588137049e 0xf2c13d81f903ea 0xa742ef804f0c92 0x184c0c280ad0246)) (q (w 0x17c42cc857500de 0xfec36f8497149e 0x88c0dd8729024a 0xa44068811d034e) (w 0x1b7a037c061057a 0xf54056c3fb0efa 0x177c013861304ae 0x71c077827f092e))) (q (q (w 0x18415e806f0332 0xa0a013c29101a2 0x7f411e4061868a 0x124405686e7049e) (w 0x49c2f086130dc6 0x18439485df1302 0x9bc05e82bd00d2 0x34401386770366)) (q (w 0x27ec37340278522 0x63c14440618d66 0xce24b803280d3 0x1c32037c99f0299) (w 0x1bc2056c6f10a4a 0x12416440bd81e2 0x12bc0dc84748093 0x77c20189d081f7))))) (q (q (q (q (w 0xd2a091c663146e 0x108c01783d50152 0xf1c091814701aa 0x59c22d402f87ee) (w 0x8d41fb81150032 0x13d42f8855901ba 0x9d4310807d005e 0x20c421683f7078e)) (q (w 0x8fa00cc1dd085a 0x10dc06b402f876e 0x13d445e88f88153 0x6b4091867681ab) (w 0x48e13e868081af 0x1a04092c11f0eb1 0x104c40d41278cf6 0x174408c81f105c6))) (q (q (w 0x17c42f7866f0ab2 0x19fc27a80570042 0x4de0b6867300fa 0x12ac000c0010709) (w 0x1a0451b866301ae 0x3b401d87c281af 0x2e405b81370226 0x15c2f785ab016a)) (q (w 0x19dc1e381230c7a 0x1f406b84f5035a 0x1cf434181270ce2 0x19cc00c86790cfe) (w 0x13ec1098210826f 0x8f4065850912c6 0x268c0f381e10cfa 0xda401685af0b6a)))) (q (q (q (w 0xf0c25880a30766 0x104c05480ed089a 0x13c02d87d500a6 0x22840f8810b0352) (w 0x17442c781370236 0x19bc2cc85590f02 0x842f885e70bde 0x1a0c06b84f500ae)) (q (w 0x5b409386710e7a 0xf1c339807d0cfe 0x19e434081ad0cee 0x66091863d0032) (w 0x19dc00c82750c41 0xd436a4019835a 0xa6401c829a8043 0xd64b18134805b))) (q (q (w 0x64a027c49700a9 0x47c17d84b70372 0xd6259803480a7 0x15631c82ff0775) (w 0x129a03ec2870031 0x3b2054c0df01c6 0x1d6c06d403b8076 0x46c08a88a100b6)) (q (w 0x23a02dc5570ba2 0x1dfc090408f8a52 0x634316861306a2 0x1d6415e84971222) (w 0x35e39b80f88197 0x184c3a884131305 0x1b542f381750bee 0x125c487862d0242))))))) (q (q (q (q (q (q (w 0x1d6400c82bd0196 0x1ba417886e10606 0x1acc08e86a101ae 0x9f432440d78756) (w 0x243c316816b01b7 0x66a06fc3ab0d66 0x13e452480b501d6 0x243c4a580190c5a)) (q (w 0x37e06f811d0606 0x1acc18180cb0031 0x32e06f811d0756 0x73a06fc2070031) (w 0x9dc00c40eb89de 0x4560d9801881f3 0x2ca077c0ef038d 0x83c3b7411b8142))) (q (q (w 0x7cc0d1832d064e 0xbec0674121830e 0x3440c3812103a2 0x39c4058486819f) (w 0xa7c1a481708243 0x4842a682e9115e 0x17c42a284c101ce 0x48e06181ee8243)) (q (w 0x83415181d5044d 0x1dc0128958824f 0x8ac11b85f5050a 0x2cc15180c10202) (w 0x9618a820d04d6 0x28d204bc251012d 0x5ec1178601004a 0x202012c16702e6)))) (q (q (q (w 0x8bc012862f12ea 0x30618a80b2804b 0x7ac1388089012d 0x34c083820d12c2) (w 0xa8a03bc56b00ee 0x1de03b8315041a 0xc5403b81270415 0x1de32586150ad6)) (q (w 0x2a044c97d0c21 0x10cc4ce818300d6 0xc5408381010112 0x5e40b580c100ee) (w 0x2260b3802502ea 0x1dc044897d032d 0x5d40bc816b0182 0x25fc012c167004a))) (q (q (w 0x834094826680ef 0x28743174025804a 0x941178089946a 0x344112402580ee) (w 0xf84316407781ee 0x17c42ba88d8812f 0x6433181c309ea 0xc440d381270546)) (q (w 0x71c0e787bf1272 0x25c036827d04ce 0xdc03b8025041a 0x18040bc8614804b) (w 0x5d40bd862e8183 0x3de139886081a7 0x18aa080c20d0bea 0x1ec080817901ee))))) (q (q (q (q (w 0x92c05989e1036e 0x3040b3820d0216 0x1ee03b802501a6 0x1ec04b81790179) (w 0x87a012c02500ee 0x4c03f809d0ede 0x3415a815d0862 0x21c18589e1020e)) (q (w 0xdf442380828027 0x41c003820d0026 0x8a404e4007810e 0x21c1e28007043a) (w 0x2240b3816b032e 0x1e03b802513c2 0x1c009c0bb012d 0x2cc03b80250112))) (q (q (w 0xc3244007820e 0x94328829700f7 0x9a411c407f82d6 0x5ac03f80bb00f6) (w 0x940448319041a 0x224009800700ee 0x16da003c077004a 0xc35040138516)) (q (w 0x6432c801c804b 0x47c1d5862b0ebe 0x7400c40778b96 0xcd403b828d00a6) (w 0x172c00183ab0c56 0x14c067863680a7 0x14e1bd838306fe 0xcd411880030bbd)))) (q (q (q (w 0xc2e540778b96 0x14ac0bc8a4880f7 0x1fc009801880ff 0x18ac03b85f50676) (w 0xcd402985b906be 0x1fa403d85df0b96 0x2652009c3350672 0x13dc3aa4053819e)) (q (w 0x16294800480ef 0x6202ec52700b9 0x127c00c407b8356 0x20e24d801880ff) (w 0x62043c49d0031 0x98400c409784f2 0x19e0338018813b 0x62059c1b10031))) (q (q (w 0x75c00c40bb83aa 0x3060ec8018817b 0x62069c1b50031 0x7fc00c40f783b6) (w 0x6610080188203 0x7aa083c1ed03d1 0x7b4039412783da 0x4a608a847080e7)) (q (w 0x4a2083c241020d 0x43c037412980fe 0x4d603f84de821f 0x4de256834108e9) (w 0x20c22f80d30fbd 0x34e08a822a8107 0x1baa0a3c4910dd9 0x536378811f0eb2)))))) (q (q (q (q (q (w 0x1bc4379825b01e1 0x3c60a686b50a4e 0x536058825b0239 0x45406f803f0201) (w 0x57645880f90df6 0x1f7409d804502c9 0x864035810909fe 0x343a588d50612)) (q (w 0x57403f86fa801b 0x1aac4098052808b 0x14940068061008e 0x11602288b10a56) (w 0x1c02023c5c711dd 0x3c40a68159008a 0x53403288b0808b 0x7440f7406181e2))) (q (q (w 0x2643a581b909d6 0x184035c6fb02fa 0x3c40a688b10a4a 0x284c3294045808a) (w 0x238c0e0406182da 0x14ac101413b823e 0x3c42928045015a 0x21c06089f2808b)) (q (w 0x252421685be815b 0xd7c1e3819f0b8e 0x2c408e83f70c8e 0x45423a40b1808a) (w 0x65419740f180fe 0xfdc0a6c87b0856 0x2c40378045078e 0x576058802282b3)))) (q (q (q (w 0x156415d897d0c31 0x11407383e30b86 0x56408e834f00de 0x171a0b2c0b10e02) (w 0xc54404884912e6 0x2c40378045021e 0x1bc43881b9095e 0x59435586fb0162)) (q (w 0x1141f084330162 0x4740ae80b100de 0x43e05886bf02b2 0x12640fd86cd0f55) (w 0xe8412089f4823b 0x2694444811d06c2 0x146c0a484990096 0x43c37d84c10a42))) (q (q (w 0x476058804500de 0x10ac217833f0df5 0x114037810f023a 0x1264366406f8162) (w 0x235c3d781508163 0x204c355410f8982 0x2c009411d8e02 0x672005c011001e)) (q (w 0x112007c3f7031e 0x672008c06f00d2 0x2cc0e3404587ee 0x3dc086828080d3) (w 0x1fc07d809880df 0x5041df800a8133 0x10ac28d84e7021e 0x72c02740fb8292))))) (q (q (q (q (w 0x4361218126809f 0x1e420a0c1690421 0x157c4c44151841e 0x2a646380a90226) (w 0x41a021c0430219 0x18c2083c8890096 0x2a067c6b7019e 0x2c626081490162)) (q (w 0x16ca084c1091385 0x1ed43ee410d82c2 0x14b20a4c34906d2 0x734259415980be) (w 0x586110808082bb 0x112c25980170219 0x102c21085af0256 0x13f40de86511142))) (q (q (w 0xf1c1ee850d07fe 0x4362ac870502f2 0x12bc0a7824b05cd 0xef42e481350026) (w 0x43400584c70212 0xcf447c8619012e 0x1fc04c8345026e 0x24fc09c839f022a)) (q (w 0x1e042d585d10df6 0x17c42f385ef0a8a 0x4fc38086ab09ea 0x88405783c70022) (w 0x6204bc16102f2 0x9b200cc11500fe 0x23ac15787570292 0x15641e380110232)))) (q (q (q (w 0x2662f785ab0be2 0x25c084c2210de1 0xc9204bc2210d7e 0x3e4485830903a2) (w 0x3040a04097812e 0x306444845f0062 0x8841e380970df6 0x71c05988ca812f)) (q (w 0x1bc106817d044a 0x89406183f48167 0x364034410d878e 0x1bc08681050026) (w 0x3ea034c097041a 0x1a41fb814d010e 0x1040f84069878e 0x1c8423980988083))) (q (q (w 0x166424b81791492 0x4452785f10ab2 0x1afc355806900c6 0x2bc11080810e0a) (w 0x13c3e68050810f 0x16742d084a70ac6 0x29403c801f060e 0x15642ba81190292)) (q (w 0x292422c85f1076a 0x3cc0038a4f0e02 0x20436b86bf00c6 0xf7400884970442) (w 0x13e0438069078e 0x7403b800d00d5 0x1a4286805307ba 0x257a006c109009e)))))))) (q (q (q (q (q (q (w 0xfdc1e381950186 0x3621f800d034a 0x13e251838f01d1 0x22c049843d1449) (w 0x1460bf810b077a 0x4d2029c23301f9 0x10f425a40698956 0x10dc02083a480d7)) (q (w 0x2a020c17f079a 0x1de2df8647033e 0x20621184290409 0x7c427880430555) (w 0x20403b4043819a 0x10c0b1408187ee 0x22ec0fb40878216 0x9cc088408b838a))) (q (q (w 0xc32020c4370082 0x24e4ce84c70f5e 0xa54057816d00b5 0xb6016857680b7) (w 0x25e4a38413055d 0x1aea04ac0950e01 0x1c24382838f0756 0x6fa04cc4a301d2)) (q (w 0x25a061c11301c2 0x1ab204bc177076e 0xdc2066c6a1001a 0x1b9a01dc1190076) (w 0x2112070c70d001a 0x7d403c81c30692 0xe144dd81a7067a 0x15d403184970956)))) (q (q (q (w 0x1e60088a4f0be2 0x3ce360800d0d65 0x17bc2e8805f012d 0x1de1fb8076812f) (w 0x14e41718353037d 0x124429d857b0b3e 0x4412385ef0b56 0x9601286aa81f7)) (q (w 0x163c49180c70b5d 0x3f60b980c79142 0x41a04fc1fb013d 0x12641dc815f0126) (w 0x343704093867e 0x278447d41058dfa 0x3a60c580e8820f 0x1bba084c18b0dc9))) (q (q (w 0x2428a40998132 0x146a004c011097a 0x2c41dc842f021e 0x1fd4499800a8163) (w 0x1bf44ab8702821b 0x3fe07f8224821f 0x4460088497125d 0x9d40118003004d)) (q (w 0x9e39b86e88047 0x2462089c21b0a11 0x4a40ac82f508f2 0x13bc45d82090f1e) (w 0x7bc3d08021112e 0x16642a285f70b56 0x17c42f385ef057a 0x124412380570daa))))) (q (q (q (q (w 0x5e438286d70022 0x38417880230c72 0x5441084021822a 0x7ec05681290b8e) (w 0x1942018c45f0062 0x1c0402b802100da 0x8c31c8031027e 0x8607086e70e0a)) (q (w 0x5fc08681e50e01 0x186408b80130422 0x69c0dc81bb041e 0x7cc0e780eb000a) (w 0xaf412585990aea 0x2d436a86510be2 0x292424b8033149e 0x1b5c00882f10042))) (q (q (w 0x8c31c81790e0a 0x11a002c0e10dce 0x42c01e80510082 0x3b42b080c88043) (w 0x194402c825501fa 0x186408c80a50042 0x16642ac85750ba2 0x17c42f78097016a)) (q (w 0x2cc27a80631492 0x1aac01e813f0e02 0x1c1436b8011000a 0x384011863902f2) (w 0x179a002c6e7078e 0x25400882470b46 0x176c012803d07ba 0x141ee80230c72)))) (q (q (q (w 0x11e008808c8083 0x269404181530181 0x484527404b8096 0x26941d4804b0932) (w 0x440238095067e 0x141ee80230c72 0x27c2023c0410e1a 0x94106874d0156)) (q (w 0x1c3400283dd008e 0x225c07240058082 0x15643d081330536 0x1b542f885990a8a) (w 0xbc40b5801109ea 0x4fc24b80308083 0x11c0208292808f 0x1b9c07080370ca2))) (q (q (w 0x8c38286d70c72 0x121201bc0050de2 0x1e9c25d89650692 0x117c14d858b00ba) (w 0xf7403f808d012a 0x18e401b80e705e2 0x252025c0110046 0x4403f80b1011a)) (q (w 0xdc1ee80050de2 0x12c38680230c72 0x24c0a285e68097 0x1bc4008811d149e) (w 0x18e401b83dd000a 0x1602582950046 0xc741ce80f71235 0x34c15e80b502fa)))))) (q (q (q (q (w 0x17c42cc800700fa 0x9401e813f09ea 0x18e401b83dd000a 0x30a025c0110046) (w 0x29241a78119003e 0x17c42ac806301ea 0x4427a85ef0b56 0x1c04a813f0096)) (q (w 0xf740028025007a 0x1b5c0118639006e 0x5f40778012800b 0x2fc08080df007e) (w 0x1afc08a807f01f2 0x25c014401f800a 0x7242a283c70e0a 0x8542f385f70116))) (q (q (w 0x15d40318891022e 0xa60088a4f0be2 0x1afc014800f0de1 0x604036810c801f) (w 0x25c328825f0c32 0xf1c38286d70066 0x112014c011149e 0x7ec01486f10e62)) (q (w 0x18e4023800f0e02 0x38437380050d7e 0x232a007c01f0046 0x1aac106811b0156) (w 0x1435f86e7001e 0x1afc1ee8064801f 0xc7a002c00f000a 0x22407e808f02ba)))) (q (q (q (w 0x4ec313400f85e2 0x16643c085d1001e 0x17c42f385ef0c3a 0x18cc27384f50226) (w 0xc43e7862f035e 0x4404084ab00fe 0x18ec31a8629022a 0x14001862d001a)) (q (w 0x29c069401f8046 0x18b400f862500de 0x7e00280030046 0xa642b4845103a5) (w 0x1c5c2a985d1018e 0x55c0a3849104c6 0x1b542c985950b2e 0x441788089063a))) (q (q (w 0x6fa014c295015e 0x16cc1a4859d05c6 0x2e405b83f50af2 0x40c1a6858f1142) (w 0x16ac2e8805b00d6 0x13d42f385ef0f02 0xac35c86b502da 0x44014816f0d76)) (q (w 0x20414a80af078e 0x44c1a2833d0062 0x47c11e822d057a 0x1fc3e784e70a12) (w 0xa608a84ab01e2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139540463600836827),(1,2072663),(2,2064613),(3,12281454625),(4,1720444883556892719),(5,14631420108),(6,2089175),(7,17979777363341883902021074654728155509555204989740451616972829),(8,129),(9,9798992004),(11,130868433726703586047631365),(12,1031421082832273448),(13,693328631907169929454030012421),(14,1026874047126118425),(15,15368257560),(16,8449577160294710542481),(17,1876121),(18,14362787894),(19,1139536614168445014),(20,626466878814359925280355975193),(22,51509735024641985656579100647662878759),(23,12987084341976450474001),(24,127008962699304),(25,314468810091671995611888197657),(26,67132504475162457479154663042536800285),(29,3657703346091682047100551778908453776107044868),(30,15504023735),(32,314468810349926418142319583257),(33,569519521387219274612482367529),(36,896320791733747847),(39,14093889002892570574913),(41,4095636594410358448172),(42,869299743725125656),(43,314468810350066029730768068633),(44,10330361346456203501573),(45,8701470671003929588611250070429716),(46,1400689310483095607),(48,76776124467294253451845657),(51,79723788034088),(52,9335124483916388761640),(53,125909048418501),(54,1286293),(55,118209782013992),(56,14093889002891697938487),(57,684622468900487209),(58,1139536611752910996),(59,139103322226903),(60,1139537714686009369),(61,11611185192),(62,125906699345960),(63,15638241320),(64,139103590686935),(67,69521425950588290358050857),(68,1008892088639037473),(72,108313439338637),(74,15436791910),(75,933471777132190042483509633041),(76,14094456456995375153238),(78,11879702568),(79,1139537714687459543),(80,125907034955959),(84,6003850754158371154743531952857109),(87,1491011),(93,100617059360808),(94,96218475716648),(98,1220755),(101,1139536614907363414),(102,100064014549046),(103,15301345304),(104,1253525),(105,125906363514920),(106,4722834910561769299985),(107,1139534415145648214),(108,1220741),(109,139102582915100),(116,876598),(120,129757741613096),(121,105561572687936),(124,12953460776),(125,2150190453584585906418743339270148),(126,8215247437956895607509912815935517),(127,118209782161556),(130,15301853270),(131,968374537145385126),(132,1753195),(135,1144044058731069542),(136,572013781887410217),(137,139105000063133),(138,15369281576),(143,16980123837),(145,896319691886461062),(146,16980418753),(147,1035923583015108649),(151,1040449725517127830),(152,3837359652233730818073),(153,1396185707164606511),(157,16980123812),(161,126456051867702),(165,139653412798569),(170,1139535514053419196),(173,1867863),(200,125359426887766),(241,14430011549),(247,103366039732372),(248,999917328870719671),(260,3910984495092619116572),(262,1499315),(269,16980091037),(274,12282151060),(286,16980091054),(290,12282355862),(291,25233981543),(292,14497235101),(293,14429692051),(298,96718788228411921164140573),(300,139101174423716),(302,1026936176379166877),(306,139103590424753),(314,1761433),(318,2072733),(336,139102583783488),(342,1396149423549374502),(366,968382234062151812),(369,1787965337627672585),(378,14093889002892771680311),(381,12953575596),(422,13209345994635333984324),(443,15053020595190753755202),(450,139103724937380),(455,14093889002892771729463),(460,126457864577158),(462,4722834874824755691540),(467,1144032512986611838),(582,1333091880732491801),(601,14905446628856040898589),(654,17114833071),(674,3547447),(676,3547409),(684,3547417),(685,3350811),(698,3547433),(706,12101532530699741241369),(711,106390195064580722116526109),(716,3547457),(725,3514697),(729,14610298737421724516418),(739,125908712800453),(744,3514721),(763,3383679),(788,548888),(874,4722834892969180889120),(878,274853518764904977228000968708),(907,3383607),(909,1071984270166614182),(913,16846094484),(924,96718788507646093580116000),(960,3383655),(966,8590483497),(976,96718788507646094117044256),(989,1071986469256175665),(999,1139538264443338916),(1004,864776896871931929),(1008,1261030437799796758),(1024,252559716987521837668862312452),(1051,1044962122310688903),(1053,1139540459775164573),(1095,1040453574143393927),(1097,139102919516317),(1099,1396149973036507155),(1104,12987084341975309352989),(1117,1720445434922934319),(1143,14430011540),(1147,108312969494662),(1152,14093889002891899428926),(1165,100616454529047),(1167,1950128462002315286),(1201,14905541226988472623148),(1218,96718788507646094385348637),(1254,139650862686305),(1264,12819292332),(1295,139104060399804),(1312,15436906601),(1316,576483294439481364)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696219 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x11ec1d884bb00d1 0x16ac1fa834906da 0x17bc03583a70f02 0x43c0a582470bce) (w 0x142411e809d0052 0x3c4273833d068a 0x12ac03f80310f9e 0x341e381150022)) (q (w 0xa600f80050046 0x62015c2dd0489 0x6604e80bd00ce 0xb8c09680170075) (w 0x163c1bb85b30ab6 0x22409882ed1142 0x16ac2f885590022 0x28c34d85ef0ba2))) (q (q (w 0x16ac1a680190026 0x179c2f7860b0f02 0x1a8c0a18247012e 0x2bc35380cd0c82) (w 0xaf408f823d0056 0xcf41a281130a12 0xc43e780f109ce 0x4404084ab00fe)) (q (w 0x3a41e381150006 0x7c00280230052 0x3c28e86e8802f 0x16643c085d10542) (w 0x179c2f7811f047a 0x91c28486490be2 0x139c27682490922 0x1f3c36f83fd012a)))) (q (q (q (w 0x35c255807f070a 0x42408a80110046 0x1400180170d86 0x246c1ce400f852a) (w 0x1c05d84910daa 0xa8415e823d016a 0x96403e80d3012a 0x5c0078025007a)) (q (w 0x140088115003e 0x12ac000809e801f 0x24404d81a08003 0x1cc093824b0476) (w 0x10c02483990026 0xd1403581f1010e 0x41c4f0810b078e 0x83403a88ef041a))) (q (q (w 0x4440928626802f 0x3431d80010c66 0x99408f83248003 0xd200cc62500aa) (w 0x1b430e80fd04aa 0x189c0038739002e 0x18ec31a86290032 0x17c42cc8445001a)) (q (w 0x125c27a85ef0ba2 0x4312803d0022 0x6011800f000a 0x8c00080810c5d) (w 0x7243274001800a 0x1f84019827d0152 0xc0bc804f1492 0x17c42ba85590f1a))))) (q (q (q (q (w 0x125c27a85e70bee 0xcc32140198022 0x6409286bb04fa 0x1f8200cc0110f1a) (w 0x15643c68a490152 0x125c27a85f10aea 0x184079401f8022 0x1c0c0e4801f02f2)) (q (w 0x5a00cc0030032 0x1403c84450046 0x5e452480b50632 0x7e008800f0002) (w 0x95425989630261 0x17bc2e8878d01fa 0x17c42cc81790e72 0xa6008849709ea))) (q (q (w 0xa400f827d0c81 0x403c801901d2 0xae002800f001a 0x5a010c06d0041) (w 0x843ec8a49016a 0xf1c34d80970c1a 0x1114008849709ea 0xac00680790032)) (q (w 0x3c0008023024a 0x7c0794017800a 0x6409280170d5a 0x34002800300f2) (w 0x192a00bc00f0002 0x1e3424b804104fa 0x49435a40198022 0x1eec24640198032)))) (q (q (q (w 0x132c0d384690b0a 0x20ec0f7833d0b8e 0x125c10d81e3143e 0x3ea00fc0750956) (w 0x192c02c8255130a 0x46405a80a5003e 0x1e3403180071492 0x17c42ba85590b32)) (q (w 0x125c27a85ef0b56 0x1bb400686f30022 0x1e106808100f2 0x99408f80a10649) (w 0x1a8c00386b5003f 0x1bcc37680090032 0x5c04c808100f2 0x427a85e70bee))) (q (q (w 0xc006800f092e 0x36a000c011000a 0xc361862d0066 0x2d43918112800f) (w 0x5e40148a490c92 0xa82004c0030022 0x1c0128009003e 0x424001862d001e)) (q (w 0x41fe80050956 0x401384450046 0x1b7a003c0050006 0xc00080070196) (w 0x34407f4001800a 0x413a86308007 0x1bea002c0010dc2 0x35430b40078002)))))) (q (q (q (q (w 0x23dc09140098002 0x290438d848b111e 0x104c25d8009091e 0xab403882f50386) (w 0x22ec02782170412 0x15142fb87a1063a 0x5e42f885e70b32 0x419e82f1078e)) (q (w 0xd7441b804c8013 0x2c009808502aa 0x200409780150036 0xa6406e80e30386) (w 0x15642a4891f112e 0x13d424782f10a8a 0x23dc0f7400b84a6 0x12ec242888f09de))) (q (q (w 0xbc1c783490826 0x16b42ea85ff06de 0x361db833d078e 0x342cc800b0f41) (w 0x290412383b700be 0x2427a8617091e 0x224c0f1825d02fe 0x4f4036824b0436)) (q (w 0x41e38179003a 0x13c02b864c8013 0x427a85e70bee 0x4cc01682988017) (w 0x2404029400d85e2 0x342a2805d0bfe 0x1e8418e8217057e 0x437b82f102f2)))) (q (q (q (w 0x2e401c86dc801b 0x225c14c829b071e 0x165c38b85f700b6 0x11dc37b800d0b26) (w 0x240058a410c9a 0x400e82f1000e 0x273400080af0d4a 0x437080050a1a)) (q (w 0x437580010d6e 0x40018630800b 0x31406c80128007 0xc00e806f044a) (w 0x1b8400280010216 0xe00086eb0002 0x1608f80f90649 0x4ec002807b05f5))) (q (q (w 0x33a002c003000e 0x140018319003a 0xe00086eb0002 0xc002c00102b5) (w 0xc0c880768007 0x437d80010dc2 0x56c0824003800a 0x30002)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h44 h58 h60 h79 h81 h92 h106 h110 h120 h123 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696219 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1038,(R u37 Z2278 37),Z3895⟩,⟨(R Z296 u69 69),(R u121 Z1271 121),(R Z2619 u59 59),(R Z4032 u62 62)⟩,⟨(R u79 Z550 79),(R u79 Z1585 79),(R u121 Z3150 121),(R Z4152 u62 62)⟩,⟨(R u79 Z806 79),(R u101 Z1895 101),Z3525,(R u79 Z806 79)⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1106 85),(R Z2408 u15 15),Z3922⟩,⟨Z405,Z1384,(R (R Z2697 u100 100) u124 124),Z4055⟩,⟨Z609,(R Z1632 u28 28),(R (R Z3262 u123 123) u128 128),Z609⟩,⟨Z829,(R u101 Z1985 101),Z3641,Z829⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1166 85),(R u79 Z2428 79),Z3945⟩,⟨Z491,Z1514,(R u120 Z2837 120),Z4078⟩,⟨Z691,(R u106 Z1755 106),Z3335,Z691⟩,⟨(R Z934 u81 81),Z2052,Z3722,(R Z934 u81 81)⟩⟩,⟨⟨(R u36 Z160 36),(R u120 Z1215 120),Z2573,Z3999⟩,⟨Z516,Z1545,(R (R u120 Z2909 120) u128 128),(R Z4125 u50 50)⟩,⟨(R u79 Z774 79),(R Z1813 u100 100),Z3495,(R u79 Z774 79)⟩,⟨Z979,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3825,Z979⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 (R Z1059 u5 5) 21),(R u101 Z2322 101),(R Z3901 u26 26)⟩,⟨(R u79 Z334 79),Z1331,(R Z2644 u123 123),(R Z4036 u26 26)⟩,⟨(R u79 Z556 79),(R u79 Z1589 79),(R (R Z3209 u110 110) u122 122),Z4160⟩,⟨(R u79 Z810 79),(R u37 Z1906 37),Z3575,(R u79 Z810 79)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1110 85),Z2413,Z3926⟩,⟨(R u65 Z434 65),(R (R Z1392 u92 92) u123 123),(R u101 (R u85 Z2746 85) 101),Z4059⟩,⟨(R Z617 u92 92),(R Z1656 u128 128),Z3274,(R Z617 u92 92)⟩,⟨(R (R Z908 u26 26) u50 50),(R u101 Z1995 101),Z3656,(R (R Z908 u26 26) u50 50)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1170 85),Z2450,Z3951⟩,⟨Z497,Z1530,(R u120 Z2841 120),Z4086⟩,⟨(R Z719 u110 110),Z1765,Z3399,(R Z719 u110 110)⟩,⟨Z945,(R u121 (R u106 Z2096 106) 121),Z3752,Z945⟩⟩,⟨⟨Z175,Z1219,Z2583,(R Z4013 u62 62)⟩,⟨Z528,Z1553,(R u121 Z2940 121),Z4132⟩,⟨Z788,(R u36 Z1825 36),Z3505,Z788⟩,⟨(R Z983 u81 81),Z2203,Z3860,(R Z983 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R Z2354 u42 42) u62 62),Z3905⟩,⟨(R u79 Z346 79),(R Z1339 u122 122),(R u60 (R u36 Z2655 36) 60),(R (R Z4042 u26 26) u50 50)⟩,⟨Z566,(R u79 Z1596 79),Z3231,Z566⟩,⟨Z815,(R u101 Z1938 101),Z3613,Z815⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1131 21),(R u79 Z2417 79),(R Z3932 u50 50)⟩,⟨(R u65 Z450 65),(R u85 Z1481 85),(R u120 Z2793 120),Z4066⟩,⟨(R u79 Z647 79),(R u37 (R u1 Z1666 1) 37),Z3319,(R u79 Z647 79)⟩,⟨Z923,Z2011,Z3663,Z923⟩⟩,⟨⟨Z149,Z1187,Z2479,(R Z3959 u62 62)⟩,⟨(R u106 Z501 106),Z1537,Z2851,Z4090⟩,⟨(R u79 Z751 79),(R u36 Z1774 36),Z3432,(R u79 Z751 79)⟩,⟨Z957,(R u106 Z2158 106),Z3762,Z957⟩⟩,⟨⟨Z184,(R u120 Z1223 120),(R Z2591 u122 122),Z4019⟩,⟨Z541,Z1560,(R u121 Z2944 121),(R Z4139 u62 62)⟩,⟨Z792,(R (R u36 Z1842 36) u44 44),Z3512,Z792⟩,⟨Z999,(R Z2220 u123 123),Z3864,Z999⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1081 21),Z2387,(R Z3916 u62 62)⟩,⟨Z401,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u120 Z2674 120),(R Z4049 u26 26)⟩,⟨(R (R Z590 u28 28) u44 44),Z1606,(R Z3236 u59 59),(R (R Z590 u28 28) u44 44)⟩,⟨Z820,(R u37 Z1961 37),Z3619,Z820⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1144 21),(R u79 Z2424 79),(R Z3938 u62 62)⟩,⟨Z470,(R u85 Z1490 85),Z2798,Z4072⟩,⟨(R u79 Z660 79),(R u101 (R u65 Z1703 65) 101),Z3325,(R u79 Z660 79)⟩,⟨Z927,(R u120 Z2045 120),Z3670,Z927⟩⟩,⟨⟨Z155,(R Z1205 u56 56),(R (R Z2485 u110 110) u128 128),Z3985⟩,⟨(R u106 Z505 106),Z1541,(R u120 Z2898 120),(R Z4100 u62 62)⟩,⟨(R u79 Z768 79),Z1809,Z3439,(R u79 Z768 79)⟩,⟨Z969,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3789,Z969⟩⟩,⟨⟨Z286,(R u120 Z1227 120),Z2613,Z4025⟩,⟨(R u79 Z545 79),Z1580,(R u121 Z3137 121),(R Z4143 u50 50)⟩,⟨Z796,(R u101 Z1889 101),Z3519,Z796⟩,⟨(R Z1015 u28 28),(R u106 Z2253 106),Z3881,(R Z1015 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1039 u92 92),(R u101 Z2316 101),Z3896⟩,⟨(R Z298 u69 69),(R u121 Z1274 121),Z2639,Z4033⟩,⟨(R u79 Z551 79),Z1586,(R (R (R Z3205 u110 110) u122 122) u128 128),Z4153⟩,⟨(R u79 Z807 79),(R u101 Z1898 101),Z3545,(R u79 Z807 79)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1107 85),Z2409,(R Z3923 u26 26)⟩,⟨Z406,(R (R Z1389 u92 92) u123 123),(R u37 (R u21 Z2716 21) 37),Z4056⟩,⟨(R Z612 u92 92),(R Z1653 u92 92),(R Z3263 u123 123),(R Z612 u92 92)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1986 101),Z3645,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1167 85),Z2429,Z3946⟩,⟨(R u106 Z492 106),(R (R Z1525 u26 26) u62 62),(R u120 Z2838 120),Z4083⟩,⟨Z692,(R u106 Z1756 106),Z3337,Z692⟩,⟨Z936,(R u120 Z2053 120),Z3724,Z936⟩⟩,⟨⟨(R u36 Z161 36),Z1216,Z2577,(R Z4001 u50 50)⟩,⟨Z520,Z1546,(R (R u120 Z2910 120) u128 128),Z4126⟩,⟨(R u79 Z775 79),(R Z1814 u100 100),Z3496,(R u79 Z775 79)⟩,⟨Z980,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3830,Z980⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1060 85),(R Z2325 u110 110),Z3902⟩,⟨(R u79 Z335 79),(R (R Z1336 u92 92) u122 122),(R Z2645 u123 123),(R Z4037 u26 26)⟩,⟨(R u79 Z557 79),(R u79 Z1591 79),(R (R (R Z3210 u110 110) u122 122) u128 128),Z4161⟩,⟨(R u79 Z811 79),(R u37 Z1907 37),Z3578,(R u79 Z811 79)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1111 85),Z2414,Z3927⟩,⟨(R u65 Z437 65),(R Z1393 u123 123),(R u120 Z2790 120),(R Z4063 u62 62)⟩,⟨Z618,(R (R Z1657 u92 92) u128 128),(R u60 Z3283 60),Z618⟩,⟨Z920,(R u101 Z1996 101),Z3658,Z920⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1171 85),(R Z2458 u44 44),Z3952⟩,⟨(R u106 Z498 106),Z1532,(R u120 Z2842 120),(R Z4087 u50 50)⟩,⟨(R Z720 u110 110),(R u36 Z1770 36),Z3415,(R Z720 u110 110)⟩,⟨Z946,(R u121 (R u106 Z2100 106) 121),Z3756,Z946⟩⟩,⟨⟨Z178,Z1220,Z2586,Z4015⟩,⟨Z532,Z1554,(R u121 Z2941 121),(R Z4133 u50 50)⟩,⟨Z789,(R u36 Z1837 36),Z3506,Z789⟩,⟨(R Z985 u81 81),Z2205,Z3861,(R Z985 u81 81)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1076,Z2382,Z3908⟩,⟨Z375,(R (R Z1340 u92 92) u122 122),(R u60 Z2656 60),(R Z4043 u26 26)⟩,⟨Z567,Z1597,(R (R Z3232 u59 59) u61 61),Z567⟩,⟨Z816,(R Z1957 u110 110),Z3614,Z816⟩⟩,⟨⟨Z88,(R u21 Z1133 21),(R u79 Z2418 79),Z3933⟩,⟨Z455,(R u85 Z1482 85),(R u120 Z2794 120),Z4069⟩,⟨(R u79 Z648 79),(R u37 (R u1 Z1672 1) 37),Z3321,(R u79 Z648 79)⟩,⟨Z924,(R u36 Z2016 36),Z3665,Z924⟩⟩,⟨⟨(R u36 Z150 36),Z1190,(R (R Z2482 u110 110) u128 128),Z3960⟩,⟨Z502,Z1538,Z2852,Z4092⟩,⟨(R u79 Z754 79),(R u36 Z1775 36),Z3434,(R u79 Z754 79)⟩,⟨Z959,(R (R (R u106 Z2164 106) u110 110) u122 122),Z3763,Z959⟩⟩,⟨⟨(R Z191 u100 100),(R u120 Z1224 120),(R Z2592 u122 122),Z4020⟩,⟨Z542,Z1562,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4140⟩,⟨Z793,(R (R u36 Z1843 36) u44 44),Z3514,Z793⟩,⟨(R Z1011 u28 28),(R Z2221 u123 123),Z3866,(R Z1011 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u85 Z1103 85),Z2388,Z3917⟩,⟨Z402,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2677,Z4050⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1628 u28 28),(R (R Z3258 u123 123) u128 128),(R (R Z591 u28 28) u44 44)⟩,⟨Z821,(R u37 Z1969 37),Z3620,Z821⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1156 85),Z2425,Z3939⟩,⟨(R (R Z484 u26 26) u42 42),Z1496,Z2806,Z4073⟩,⟨(R Z669 u69 69),(R u101 (R u65 Z1704 65) 101),Z3327,(R Z669 u69 69)⟩,⟨Z929,Z2046,Z3716,Z929⟩⟩,⟨⟨(R u36 Z156 36),(R Z1206 u56 56),(R Z2486 u128 128),Z3987⟩,⟨Z506,Z1542,(R (R u120 Z2906 120) u128 128),Z4101⟩,⟨(R u79 Z771 79),Z1810,Z3449,(R u79 Z771 79)⟩,⟨Z970,(R (R (R u106 Z2169 106) u110 110) u122 122),Z3791,Z970⟩⟩,⟨⟨Z287,(R u120 Z1228 120),(R (R Z2615 u49 49) u59 59),(R Z4026 u50 50)⟩,⟨Z546,(R u79 Z1582 79),(R u121 Z3138 121),(R (R Z4146 u50 50) u62 62)⟩,⟨Z797,(R u101 Z1890 101),Z3521,Z797⟩,⟨Z1016,(R u106 Z2262 106),Z3883,Z1016⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1040 u92 92),(R u101 Z2317 101),Z3898⟩,⟨Z300,(R u121 Z1277 121),(R Z2641 u123 123),(R Z4034 u26 26)⟩,⟨Z554,(R u79 Z1587 79),(R (R Z3206 u122 122) u128 128),(R Z4158 u62 62)⟩,⟨(R u79 Z808 79),(R u101 (R Z1904 u69 69) 101),Z3546,(R u79 Z808 79)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1108 85),Z2411,Z3924⟩,⟨(R u1 Z408 1),(R (R Z1390 u92 92) u123 123),(R u101 (R u85 Z2736 85) 101),(R Z4057 u50 50)⟩,⟨(R Z614 u92 92),(R (R Z1654 u92 92) u128 128),(R u60 Z3270 60),(R Z614 u92 92)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1987 101),Z3652,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1168 85),Z2435,Z3947⟩,⟨(R u106 Z495 106),Z1527,(R u120 Z2839 120),Z4084⟩,⟨Z693,(R u106 Z1758 106),Z3339,Z693⟩,⟨Z943,(R u120 Z2057 120),Z3742,Z943⟩⟩,⟨⟨Z172,(R u120 Z1217 120),Z2579,Z4003⟩,⟨Z521,Z1547,(R (R u120 Z2911 120) u128 128),Z4127⟩,⟨(R u79 Z776 79),(R u36 Z1822 36),Z3500,(R u79 Z776 79)⟩,⟨Z981,(R (R Z2195 u44 44) u59 59),Z3854,Z981⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1062 85),Z2333,Z3903⟩,⟨(R u79 Z343 79),(R (R Z1337 u92 92) u122 122),(R Z2646 u123 123),(R Z4040 u26 26)⟩,⟨Z558,Z1592,Z3211,(R Z4167 u62 62)⟩,⟨(R u79 Z812 79),(R u37 Z1910 37),Z3579,(R u79 Z812 79)⟩⟩,⟨⟨(R u65 Z69 65),Z1129,(R u79 Z2415 79),Z3930⟩,⟨(R u65 Z440 65),(R u21 Z1449 21),(R u120 Z2791 120),Z4064⟩,⟨(R (R Z644 u5 5) u15 15),(R (R Z1658 u92 92) u128 128),Z3317,(R (R Z644 u5 5) u15 15)⟩,⟨Z921,(R u101 Z1997 101),Z3660,Z921⟩⟩,⟨⟨Z139,Z1180,(R Z2460 u44 44),(R Z3953 u50 50)⟩,⟨Z499,Z1533,Z2849,(R Z4088 u50 50)⟩,⟨(R Z722 u110 110),(R u36 Z1771 36),Z3417,(R Z722 u110 110)⟩,⟨Z954,(R u121 Z2102 121),Z3758,Z954⟩⟩,⟨⟨Z179,(R u120 Z1221 120),(R Z2588 u122 122),(R Z4017 u26 26)⟩,⟨(R Z538 u15 15),Z1557,(R u121 Z2942 121),Z4134⟩,⟨Z790,(R (R u36 Z1839 36) u44 44),Z3508,Z790⟩,⟨Z989,(R Z2217 u123 123),Z3862,Z989⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1077 21),Z2383,Z3909⟩,⟨Z379,Z1341,(R u36 Z2657 36),(R Z4044 u26 26)⟩,⟨(R (R Z588 u28 28) u44 44),(R u79 Z1598 79),(R (R Z3233 u59 59) u61 61),(R (R Z588 u28 28) u44 44)⟩,⟨Z817,Z1958,Z3616,Z817⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1140 21),Z2420,Z3934⟩,⟨Z459,(R u85 Z1487 85),Z2796,Z4070⟩,⟨(R u79 Z656 79),(R u101 (R u65 Z1692 65) 101),Z3322,(R u79 Z656 79)⟩,⟨Z925,(R u36 Z2022 36),Z3666,Z925⟩⟩,⟨⟨(R u36 Z151 36),Z1193,(R Z2483 u110 110),Z3981⟩,⟨(R u106 Z503 106),Z1539,Z2858,Z4093⟩,⟨(R u79 Z755 79),Z1791,Z3436,(R u79 Z755 79)⟩,⟨Z967,(R (R (R u106 Z2166 106) u110 110) u122 122),Z3764,Z967⟩⟩,⟨⟨Z247,Z1225,(R Z2593 u122 122),Z4021⟩,⟨(R u79 Z543 79),Z1566,(R u60 (R (R (R Z3077 u28 28) u44 44) u59 59) 60),(R Z4141 u50 50)⟩,⟨Z794,(R (R u36 Z1844 36) u44 44),Z3515,Z794⟩,⟨(R Z1013 u28 28),(R Z2222 u123 123),Z3868,(R Z1013 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1104 85),Z2390,Z3918⟩,⟨Z403,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u120 Z2680 120),Z4051⟩,⟨Z598,(R Z1629 u28 28),(R (R Z3259 u123 123) u128 128),Z598⟩,⟨Z822,(R u37 Z1970 37),Z3632,Z822⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1157 85),(R u79 Z2426 79),Z3943⟩,⟨Z488,Z1500,Z2824,Z4074⟩,⟨Z671,Z1712,Z3328,Z671⟩,⟨(R Z930 u81 81),(R u120 Z2047 120),Z3719,(R Z930 u81 81)⟩⟩,⟨⟨Z158,Z1213,(R (R Z2487 u110 110) u128 128),Z3990⟩,⟨Z512,Z1543,(R (R u120 Z2907 120) u128 128),Z4102⟩,⟨(R u79 Z772 79),Z1811,Z3458,(R u79 Z772 79)⟩,⟨Z971,Z2170,Z3820,Z971⟩⟩,⟨⟨Z288,(R u121 Z1265 121),(R (R Z2616 u49 49) u59 59),Z4027⟩,⟨Z547,Z1583,(R u121 Z3143 121),(R Z4147 u50 50)⟩,⟨(R u79 Z804 79),(R u101 Z1891 101),Z3522,(R u79 Z804 79)⟩,⟨(R Z1036 u92 92),(R (R Z2274 u100 100) u124 124),Z3885,(R Z1036 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1041 u92 92),(R u101 Z2320 101),Z3900⟩,⟨(R u79 Z331 79),Z1319,(R Z2642 u123 123),(R Z4035 u26 26)⟩,⟨(R u79 Z555 79),Z1588,(R (R (R Z3207 u110 110) u122 122) u128 128),(R Z4159 u62 62)⟩,⟨(R u79 Z809 79),Z1905,Z3572,(R u79 Z809 79)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1109 85),(R u79 Z2412 79),Z3925⟩,⟨(R u1 Z417 1),(R (R Z1391 u92 92) u123 123),(R u101 (R u85 Z2742 85) 101),Z4058⟩,⟨(R Z615 u92 92),(R (R Z1655 u92 92) u128 128),(R u60 Z3271 60),(R Z615 u92 92)⟩,⟨Z883,(R u101 Z1988 101),Z3654,Z883⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1169 85),Z2437,Z3948⟩,⟨Z496,Z1529,(R u120 Z2840 120),Z4085⟩,⟨Z700,(R Z1761 u100 100),Z3341,Z700⟩,⟨Z944,(R u121 (R u106 Z2093 106) 121),Z3746,Z944⟩⟩,⟨⟨Z173,(R u120 Z1218 120),Z2580,Z4006⟩,⟨Z522,Z1550,(R u121 Z2939 121),(R Z4131 u62 62)⟩,⟨Z777,(R u36 Z1824 36),Z3501,Z777⟩,⟨Z982,Z2201,Z3858,Z982⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1066 85),Z2344,Z3904⟩,⟨(R u79 Z344 79),(R (R Z1338 u92 92) u122 122),Z2647,(R Z4041 u26 26)⟩,⟨Z565,(R u79 Z1595 79),Z3220,Z565⟩,⟨(R u79 Z813 79),(R u101 Z1937 101),Z3602,(R u79 Z813 79)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1130 21),Z2416,Z3931⟩,⟨(R u65 Z449 65),(R u85 Z1475 85),(R u120 Z2792 120),Z4065⟩,⟨(R u79 Z645 79),Z1659,Z3318,(R u79 Z645 79)⟩,⟨Z922,(R u101 Z1998 101),Z3661,Z922⟩⟩,⟨⟨Z141,Z1182,(R Z2461 u44 44),Z3954⟩,⟨(R u106 Z500 106),Z1536,Z2850,Z4089⟩,⟨(R Z723 u110 110),(R u36 Z1773 36),Z3427,(R Z723 u110 110)⟩,⟨Z956,(R u121 Z2106 121),Z3760,Z956⟩⟩,⟨⟨Z181,Z1222,(R Z2589 u122 122),Z4018⟩,⟨(R u79 Z539 79),Z1558,(R u121 Z2943 121),Z4135⟩,⟨Z791,(R (R u36 Z1840 36) u44 44),Z3510,Z791⟩,⟨Z995,(R Z2219 u123 123),Z3863,Z995⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u21 Z1078 21),Z2385,(R Z3910 u50 50)⟩,⟨Z400,Z1358,(R u60 (R u36 Z2667 36) 60),(R (R Z4048 u26 26) u62 62)⟩,⟨(R (R Z589 u28 28) u44 44),(R u79 Z1599 79),(R (R Z3234 u59 59) u61 61),(R (R Z589 u28 28) u44 44)⟩,⟨Z819,(R u37 Z1959 37),Z3618,Z819⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1142 21),(R u79 Z2421 79),Z3935⟩,⟨Z460,(R u85 Z1488 85),Z2797,(R Z4071 u50 50)⟩,⟨(R u79 Z657 79),(R u101 (R u65 Z1698 65) 101),Z3323,(R u79 Z657 79)⟩,⟨Z926,(R u36 Z2029 36),Z3668,Z926⟩⟩,⟨⟨Z152,Z1199,(R (R Z2484 u110 110) u128 128),(R Z3983 u26 26)⟩,⟨(R u106 Z504 106),Z1540,(R u120 Z2897 120),(R Z4099 u62 62)⟩,⟨(R u79 Z761 79),Z1808,Z3437,(R u79 Z761 79)⟩,⟨Z968,(R (R u106 Z2167 106) u122 122),Z3784,Z968⟩⟩,⟨⟨Z284,(R u120 Z1226 120),Z2594,Z4024⟩,⟨(R u79 Z544 79),Z1571,(R u121 Z3132 121),(R Z4142 u50 50)⟩,⟨Z795,(R u37 (R Z1888 u5 5) 37),Z3517,Z795⟩,⟨(R Z1014 u28 28),(R u106 Z2250 106),Z3880,(R Z1014 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1105 85),Z2399,Z3920⟩,⟨Z404,(R (R Z1366 u28 28) u59 59),(R u120 Z2686 120),Z4052⟩,⟨Z600,(R Z1631 u28 28),(R (R Z3260 u123 123) u128 128),Z600⟩,⟨Z823,(R u37 Z1972 37),Z3639,Z823⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1159 85),(R u79 Z2427 79),(R Z3944 u26 26)⟩,⟨(R u106 Z489 106),Z1503,(R Z2829 u56 56),(R Z4077 u62 62)⟩,⟨Z690,(R (R Z1737 u42 42) u50 50),Z3333,Z690⟩,⟨(R Z932 u81 81),(R u120 Z2051 120),Z3721,(R Z932 u81 81)⟩⟩,⟨⟨(R u36 Z159 36),Z1214,(R u121 Z2516 121),Z3997⟩,⟨Z515,Z1544,(R u120 Z2908 120),Z4124⟩,⟨(R u79 Z773 79),(R Z1812 u100 100),Z3488,(R u79 Z773 79)⟩,⟨Z972,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3823,Z972⟩⟩,⟨⟨Z289,(R u121 Z1268 121),(R (R Z2618 u49 49) u59 59),Z4028⟩,⟨Z548,Z1584,(R u121 Z3144 121),Z4148⟩,⟨(R u79 Z805 79),(R u101 Z1894 101),Z3524,(R u79 Z805 79)⟩,⟨(R Z1037 u92 92),Z2276,Z3886,(R Z1037 u92 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
