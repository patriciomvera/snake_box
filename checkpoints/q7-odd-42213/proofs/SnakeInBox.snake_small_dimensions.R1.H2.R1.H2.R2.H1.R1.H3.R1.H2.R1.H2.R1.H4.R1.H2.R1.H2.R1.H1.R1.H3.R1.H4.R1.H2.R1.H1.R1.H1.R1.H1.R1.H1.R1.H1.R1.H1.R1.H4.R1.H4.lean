import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2696052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 57349) (lf 57349)) (lf 216195324652584968) (lf 127008023060679) (lf 136905372803301)) (node (node (lf 110512261243017) (lf 117657945423896) (lf 110512261243017) (lf 110512261243017)) (lf 35737416622121) (lf 53331750412361) (lf 132507057856721)) (node (node (lf 84023517438318590189256710) (lf 123158187999296) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 34088551858198) (lf 15101255833) (lf 2072701)) (node (lf 106113677861009) (lf 106115691405471) (lf 12913153246644708950046) (lf 3277077))) (node (node (node (lf 9463472261) (lf 3277149) (lf 9463472261) (lf 9463472261)) (lf 483373) (lf 43985364631560) (lf 62129722662957)) (node (node (lf 26940249612297) (lf 1867876) (lf 26940249612297) (lf 26940249612297)) (lf 97318524493969) (lf 101553901350691461298487312) (lf 679987)) (node (node (lf 118209782210711) (lf 125358553464916) (lf 118209782210711) (lf 118209782210711)) (lf 4501284810151336230938) (lf 1117015867253227672) (lf 9445872513900345131228)) (node (lf 10773348923201055662084) (lf 35738289045536) (lf 15436906723) (lf 3244321))) (node (node (node (lf 11208302727) (lf 3211631) (lf 11208302727) (lf 11208302727)) (lf 3984766962290204639244) (lf 6241787981) (lf 139104127590573)) (node (node (lf 679955) (lf 138549069316126) (lf 679955) (lf 679955)) (lf 8855301943827497320592) (lf 5839167571) (lf 1728691)) (node (node (lf 102815008776339) (lf 131956697071716) (lf 102815008776339) (lf 102815008776339)) (lf 68723570810925) (lf 1810525) (lf 141304224555201)) (node (lf 1368103) (lf 55530505183301) (lf 8707908163813707907236) (lf 3195179))) (node (node (node (lf 40134925950981) (lf 109960827043856) (lf 40134925950981) (lf 40134925950981)) (lf 3154436111) (lf 1695823) (lf 131407143362735)) (node (node (lf 17044108140563) (lf 125356405981236) (lf 17044108140563) (lf 17044108140563)) (lf 1482805) (lf 14832804037) (lf 16577781943)) (node (lf 53328528793625) (lf 35738356244535) (lf 1008927827197329612) (lf 3318163)) (node (lf 127005338443943) (lf 125908377182341) (lf 9076870068535266394310) (lf 3244349)))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 1106053) (lf 1106053)) (lf 97318121824421) (lf 127007486173319) (lf 136904835899561)) (node (node (lf 1207006484530044932) (lf 131951596797976) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 35737416605737) (lf 53331750395977) (lf 141303419314385)) (node (node (lf 118207768879251) (lf 136352327729216) (lf 118207768879251) (lf 118207768879251)) (lf 100617327796375) (lf 15101239497) (lf 68727664902204)) (node (lf 1008911880453079192) (lf 105015911309471) (lf 6510223393) (lf 3227927))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (lf 1532077) (lf 14027399365) (lf 68726792429645)) (node (node (lf 2951623176328392572936) (lf 2064508) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 132503030849681) (lf 123709085573265) (lf 2007267)) (node (node (lf 7896026202252887867526) (lf 138552693194836) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12819325083) (lf 1794139) (lf 9335178535360133824700)) (node (lf 125905692598437) (lf 106115557105825) (lf 55531981545509) (lf 3178789))) (node (node (node (lf 11208417415) (lf 3309935) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 7315628109) (lf 1957999)) (node (node (lf 14161240211) (lf 109962437656616) (lf 14161240211) (lf 14161240211)) (lf 3557187603) (lf 5839151123) (lf 16712114389)) (node (node (lf 1302559) (lf 136355548954736) (lf 1302559) (lf 1302559)) (lf 11658900734477227950124) (lf 53332555767885) (lf 141303419248833)) (node (lf 30239321546759) (lf 55531042086981) (lf 1892455) (lf 3326251))) (node (node (node (lf 40134926082057) (lf 125353990062096) (lf 40134926082057) (lf 40134926082057)) (lf 4058562945784431820814) (lf 647239) (lf 1974385)) (node (node (lf 30238650343447) (lf 105565330604086) (lf 30238650343447) (lf 30238650343447)) (lf 32988906012708) (lf 5839052823) (lf 17249018101)) (node (lf 53330676293657) (lf 4362592311) (lf 6510272591) (lf 3211529)) (node (lf 127005875364007) (lf 1630279) (lf 9076870068535266164902) (lf 3211583)))) (node (node (node (node (lf 1089541) (lf 3211601) (lf 1089541) (lf 1089541)) (lf 128104447385737) (lf 1646665) (lf 132506789159081)) (node (node (lf 87420906365063) (lf 1376296) (lf 87420906365063) (lf 87420906365063)) (lf 35737416572945) (lf 53331750395921) (lf 9445818464107209818288)) (node (node (lf 100615582834823) (lf 123158724870216) (lf 100615582834823) (lf 100615582834823)) (lf 1107989974220161174) (lf 14295834777) (lf 68726725247036)) (node (lf 24741763391493) (lf 1581121) (lf 15101304993) (lf 3162395))) (node (node (node (lf 1543577607) (lf 3228003) (lf 1543577607) (lf 1543577607)) (lf 3288703013) (lf 745551) (lf 13429788191944442740780)) (node (node (lf 7674566190327676371080) (lf 105563719991326) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751766673) (lf 132505178579089) (lf 2023651)) (node (node (lf 1677910025) (lf 131955757547606) (lf 1677910025) (lf 1677910025)) (lf 9224227824150620029082) (lf 745555) (lf 1007679)) (node (lf 99517413499013) (lf 869299194305052832) (lf 486444291670442020) (lf 3309861))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (lf 12684992653) (lf 15906513101) (lf 7584211023)) (node (node (lf 5704687635) (lf 125355600674856) (lf 5704687635) (lf 5704687635)) (lf 11289668611578937106450) (lf 14295916691) (lf 16980549813)) (node (lf 88521357582479) (lf 139100906021045) (lf 12839366271999406669900) (lf 1157561459784024256)) (node (lf 56628540203047) (lf 11953940561512800755716) (lf 61029808136231) (lf 3260721))) (node (node (node (lf 92919001325703) (lf 1245208) (lf 92919001325703) (lf 92919001325703)) (lf 12819226791) (lf 14027448519) (lf 62129789829200)) (node (node (lf 47832447000599) (lf 123157516910646) (lf 47832447000599) (lf 47832447000599)) (lf 134152566751396) (lf 14430036119) (lf 8389615707)) (node (lf 10625756967207516225560) (lf 4228341815) (lf 794655) (lf 3178765)) (node (lf 1035923583082487942) (lf 47833655336967) (lf 128108608659657) (lf 3195205)))) (node (node (node (node (lf 106501) (lf 3227987) (lf 106501) (lf 106501)) (lf 1044928033423917192) (lf 44535120437257) (lf 9150666052578913616040)) (node (node (lf 113810124955783) (lf 1638472) (lf 113810124955783) (lf 113810124955783)) (lf 91880723694654925561987088) (lf 62128917192721) (lf 1007699)) (node (node (lf 118208171532435) (lf 136352864600136) (lf 118208171532435) (lf 118208171532435)) (lf 4228358203) (lf 16711950489) (lf 139105067180253)) (node (lf 55528088969221) (lf 35738221944865) (lf 1859683) (lf 3293467))) (node (node (node (lf 2617434119) (lf 3195245) (lf 2617434119) (lf 2617434119)) (lf 7315234853) (lf 1794255) (lf 139104396091597)) (node (node (lf 7674638256168252833928) (lf 123155906297886) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030800529) (lf 132506252353681) (lf 2056403)) (node (node (lf 10268893321) (lf 126458870415456) (lf 10268893321) (lf 10268893321)) (lf 68723570860085) (lf 14832853147) (lf 141304224751841)) (node (lf 810742502202318980) (lf 1153027620231053472) (lf 128108474179749) (lf 3227943))) (node (node (node (lf 40134925950983) (lf 92368640737296) (lf 40134925950983) (lf 40134925950983)) (lf 3288719399) (lf 13758931085) (lf 13503521126143398363182)) (node (node (lf 5704687621) (lf 105565196386356) (lf 5704687621) (lf 5704687621)) (lf 12550856883) (lf 1744981) (lf 16712130791)) (node (lf 855771350710796430) (lf 139100905971885) (lf 139103053766869) (lf 3227907)) (node (lf 10847144907794660253702) (lf 125907571875973) (lf 60480052314150) (lf 3195187))) (node (node (node (lf 110512261111941) (lf 100065759117336) (lf 110512261111941) (lf 110512261111941)) (lf 16040583343) (lf 13893165199) (lf 132507192107241)) (node (node (lf 47830836371463) (lf 138550679928886) (lf 47830836371463) (lf 47830836371463)) (lf 34638307680295) (lf 16711868629) (lf 16980599003)) (node (lf 123705863954585) (lf 4228309023) (lf 712783) (lf 3326223)) (node (lf 22542605918217) (lf 12027664488512367419398) (lf 132506789404841) (lf 3162439))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 155653) (lf 155653)) (lf 22542538801160) (lf 127007083520135) (lf 132506789388489)) (node (node (lf 7379382255801213173892) (lf 123155503644696) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 26941189333009) (lf 62127843434569) (lf 132507057856689)) (node (node (lf 84023517546408279781031942) (lf 125357211287616) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 30239925518358) (lf 16711868617) (lf 68727732019293)) (node (lf 123705863905425) (lf 106115691372719) (lf 1843297) (lf 3293461))) (node (node (node (lf 11074084997) (lf 3293533) (lf 11074084997) (lf 11074084997)) (lf 483375) (lf 43985364615176) (lf 68727060930637)) (node (node (lf 44532435656713) (lf 1884262) (lf 44532435656713) (lf 44532435656713)) (lf 132503030849705) (lf 132505178595529) (lf 67076786634802)) (node (node (lf 118209782145159) (lf 126458065109076) (lf 118209782145159) (lf 118209782145159)) (lf 12819341499) (lf 1117010369560772760) (lf 9445872513900345131196)) (node (lf 10773348927599370608644) (lf 35738154827808) (lf 1876069) (lf 3277089))) (node (node (node (lf 13355786375) (lf 3244399) (lf 13355786375) (lf 13355786375)) (lf 11879686309) (lf 7315529805) (lf 1080994217999302828)) (node (node (lf 1812127763) (lf 98967321215016) (lf 1812127763) (lf 1812127763)) (lf 1466419) (lf 6107603027) (lf 9224480056518695862450)) (node (node (lf 120407194820755) (lf 138553766936676) (lf 120407194820755) (lf 120407194820755)) (lf 11658630518499585720364) (lf 53332555817045) (lf 141303956250849)) (node (lf 30239724216359) (lf 55531042054213) (lf 9003056068993060733092) (lf 3244331))) (node (node (node (lf 22541666230281) (lf 116557896908816) (lf 22541666230281) (lf 22541666230281)) (lf 7449468967) (lf 5436465223) (lf 131957436235982)) (node (node (lf 30238247673875) (lf 126455917625396) (lf 30238247673875) (lf 30238247673875)) (lf 4094074931) (lf 1098999269653364932) (lf 16577650871)) (node (lf 53330676293663) (lf 4362592315) (lf 1135030266232520908) (lf 3326211)) (node (lf 100616656707719) (lf 954875284611965060) (lf 9076870068535266394278) (lf 3277117)))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 1204357) (lf 1204357)) (lf 92919941079177) (lf 127008023044231) (lf 128108474212521)) (node (node (lf 112161729937549) (lf 136349643374616) (lf 112161729937549) (lf 112161729937549)) (lf 26941055115281) (lf 62127843418185) (lf 9445818464107210014928)) (node (node (lf 87421443301511) (lf 138551351017536) (lf 87421443301511) (lf 87421443301511)) (lf 105015642742935) (lf 16711950549) (lf 68727664771132)) (node (lf 1008911880453030032) (lf 105015642808479) (lf 53332555735073) (lf 3277079))) (node (node (node (lf 13221798021) (lf 3342687) (lf 13221798021) (lf 13221798021)) (lf 1532079) (lf 13490495625) (lf 68726792429613)) (node (node (lf 2951695242168969052172) (lf 92369580261406) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 106114751766697) (lf 132505178595473) (lf 2007251)) (node (node (lf 7896026205551422750854) (lf 123159664394326) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16845889723) (lf 761947) (lf 9445872510601273245884)) (node (lf 99517145063557) (lf 141300197728433) (lf 59930162274341) (lf 3195173))) (node (node (node (lf 13355901063) (lf 3342703) (lf 13355901063) (lf 13355901063)) (lf 12684992677) (lf 6241755149) (lf 7584211047)) (node (node (lf 945853788618670227) (lf 116559507521576) (lf 945853788618670227) (lf 945853788618670227)) (lf 3959873587) (lf 12470404365078758055954) (lf 16712114357)) (node (node (lf 2214846487) (lf 138554572243056) (lf 2214846487) (lf 2214846487)) (lf 11658900736126696718380) (lf 68725987057749) (lf 1157563659344281824)) (node (lf 56628540153895) (lf 46734412128261) (lf 61029808365639) (lf 3178801))) (node (node (node (lf 79791760533807327459983364) (lf 126453501706256) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879702695) (lf 7449731143) (lf 62129856946257)) (node (node (lf 47830836387863) (lf 109963377180726) (lf 47830836387863) (lf 47830836387863)) (lf 103366241173668) (lf 47834259308566) (lf 1153058410315284712)) (node (lf 53330676293649) (lf 4362592303) (lf 794711) (lf 3227913)) (node (lf 127005338427527) (lf 47834058006599) (lf 9076870067985174806694) (lf 3277119)))) (node (node (node (node (lf 73733) (lf 3244369) (lf 73733) (lf 73733)) (lf 792726454291169416) (lf 44535120453701) (lf 9150666052579048063176)) (node (node (lf 96216999387271) (lf 1474612) (lf 96216999387271) (lf 96216999387271)) (lf 62126769446953) (lf 62128917192777) (lf 9445818464106941382832)) (node (node (lf 118207768879239) (lf 125357748158536) (lf 118207768879239) (lf 118207768879239)) (lf 1107986125593821334) (lf 16711852185) (lf 141304224768237)) (node (lf 55528357437477) (lf 35738356260913) (lf 15101206689) (lf 3195163))) (node (node (node (lf 2617319431) (lf 3309923) (lf 2617319431) (lf 2617319431)) (lf 4094042157) (lf 181425459019852) (lf 139104396091621)) (node (node (lf 7674638247921714299016) (lf 109961766567966) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607917) (lf 132506252353737) (lf 2023635)) (node (node (lf 2214797321) (lf 136353804124246) (lf 2214797321) (lf 2214797321)) (lf 1548349) (lf 1007707) (lf 909375)) (node (lf 125906229502117) (lf 1153027620231151792) (lf 55531914428452) (lf 3326245))) (node (node (node (lf 13745036271623) (lf 83572547584016) (lf 13745036271623) (lf 13745036271623)) (lf 15906349229) (lf 14027432077) (lf 7584210991)) (node (node (lf 3556974597) (lf 126455112319016) (lf 3556974597) (lf 3556974597)) (lf 12282405043) (lf 14698602707) (lf 16443547861)) (node (lf 720663361889681550) (lf 106115557138605) (lf 12839492374438441861196) (lf 3162371)) (node (lf 56628003266567) (lf 11953940565911115702276) (lf 60480052543558) (lf 3309873))) (node (node (node (lf 110512261111943) (lf 86871619387416) (lf 110512261111943) (lf 110512261111943)) (lf 11745419407) (lf 16040730831) (lf 62129789829168)) (node (node (lf 30238650327059) (lf 125356540198966) (lf 30238650327059) (lf 30238650327059)) (lf 1098981675319574692) (lf 1108003719927611542) (lf 8389615675)) (node (lf 10625756967207516225552) (lf 4228341791) (lf 745559) (lf 3260685)) (node (lf 1035927981531652230) (lf 56629748359175) (lf 128108608659625) (lf 3227973)))) (node (node (node (node (lf 303109) (lf 3277139) (lf 303109) (lf 303109)) (lf 1044931881915957384) (lf 43985364631620) (lf 1941613)) (node (node (lf 113811198828687) (lf 1736788) (lf 113811198828687) (lf 113811198828687)) (lf 91882494582086001678942224) (lf 101553901350691461298487368) (lf 1007667)) (node (node (lf 118209782145171) (lf 138551887888456) (lf 118209782145171) (lf 118209782145171)) (lf 4094124083) (lf 16711753881) (lf 141304224653501)) (node (lf 55528894341157) (lf 292768064666468384) (lf 6913040483) (lf 3326235))) (node (node (node (lf 4764917767) (lf 3309933) (lf 4764917767) (lf 4764917767)) (lf 4094009357) (lf 14631420108) (lf 139104396091565)) (node (node (lf 1204243) (lf 125354929586206) (lf 1204243) (lf 1204243)) (lf 132504104607889) (lf 8855446076609906966728) (lf 2056371)) (node (node (lf 10805780617) (lf 131956428636256) (lf 10805780617) (lf 10805780617)) (lf 35738221977645) (lf 14698569883) (lf 141304224751809)) (node (lf 1026919682631073957) (lf 1153027620096835744) (lf 130307497435301) (lf 3309863))) (node (node (node (lf 13745036271621) (lf 98965710602256) (lf 13745036271621) (lf 13745036271621)) (lf 4228259887) (lf 15906611405) (lf 132507192058063)) (node (node (lf 1243022086067339268) (lf 109963242962996) (lf 1243022086067339268) (lf 1243022086067339268)) (lf 12282388627) (lf 5704933445) (lf 16712130775)) (node (lf 1318945) (lf 864795044787683500) (lf 139103322218709) (lf 3252619)) (node (lf 10847144912193109417990) (lf 125908377247941) (lf 128108608413863) (lf 3277107))) (node (node (node (lf 92919001391241) (lf 105563317338136) (lf 92919001391241) (lf 92919001391241)) (lf 16040452239) (lf 16040714383) (lf 141303419363565)) (node (node (lf 47832447049751) (lf 109964048269376) (lf 47832447049751) (lf 47832447049751)) (lf 30239992635415) (lf 14430150809) (lf 16980598971)) (node (lf 106113677910161) (lf 4228243487) (lf 5839118367) (lf 3178773)) (node (lf 26940786663433) (lf 12027736546106405347334) (lf 136904835915977) (lf 3211591))))) (node (node (node (node (node (lf 155655) (lf 3195211) (lf 155655) (lf 155655)) (lf 26391030841352) (lf 127008023109831) (lf 132506789388457)) (node (node (lf 7379454313395251101828) (lf 125354526933016) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62125695688745) (lf 62128917192783) (lf 141303419347121)) (node (node (lf 87421443301523) (lf 126456722931776) (lf 87421443301523) (lf 87421443301523)) (lf 34088551759894) (lf 14430052505) (lf 68726792364093)) (node (lf 123708011454617) (lf 106115691372703) (lf 6510321745) (lf 3326229))) (node (node (node (lf 13221568645) (lf 3342685) (lf 13221568645) (lf 13221568645)) (lf 163831125229612) (lf 114912455614661) (lf 68727060930605)) (node (node (lf 44533509398537) (lf 1966192) (lf 44533509398537) (lf 44533509398537)) (lf 106114751783057) (lf 114912858284177) (lf 2023669)) (node (node (lf 6715326495144419672198) (lf 131955623329876) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12685107355) (lf 1117015867253129368) (lf 9445872513900345000124)) (node (lf 99517413531813) (lf 141300197744817) (lf 59930162520133) (lf 3293473))) (node (node (node (lf 11208351879) (lf 3260783) (lf 11208351879) (lf 11208351879)) (lf 12685025453) (lf 6241755205) (lf 1135039063399170220)) (node (node (lf 3422740499) (lf 100066832859176) (lf 3422740499) (lf 3422740499)) (lf 3691421747) (lf 5704933395) (lf 16980582645)) (node (node (lf 119859250970779) (lf 131956831289446) (lf 119859250970779) (lf 119859250970779)) (lf 11658900736126696767540) (lf 68725987057755) (lf 141303956250817)) (node (lf 25841275035655) (lf 46734143692805) (lf 9003074083391570215076) (lf 3260715))) (node (node (node (lf 40133852274697) (lf 117657408552976) (lf 40133852274697) (lf 40133852274697)) (lf 4228243471) (lf 663631) (lf 131957436039342)) (node (node (lf 47830433718291) (lf 131953475846196) (lf 47830433718291) (lf 47830433718291)) (lf 3557187621) (lf 1761367) (lf 1117028512710705334)) (node (lf 35736342700049) (lf 35738356211759) (lf 6510305367) (lf 3350935)) (node (lf 127005875314855) (lf 1026932878649892996) (lf 8781695141208057757862) (lf 3309885)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (lf 97318121824393) (lf 963883583378350214) (lf 136905372803273)) (node (node (lf 112161729912964) (lf 138548666662936) (lf 112161729912964) (lf 112161729912964)) (lf 62125695672361) (lf 44535388905489) (lf 9445818464107210014896)) (node (node (lf 100615985504407) (lf 116561655005256) (lf 100615985504407) (lf 100615985504407)) (lf 855784546461073558) (lf 15101239449) (lf 563017030879117372)) (node (lf 1351717) (lf 864796144299262110) (lf 53332488618016) (lf 3293463))) (node (node (node (lf 882795696314450053) (lf 3162467) (lf 882795696314450053) (lf 882795696314450053)) (lf 12483674284) (lf 8560226109437932765320) (lf 13429734148748914294828)) (node (node (lf 114910844559497) (lf 98966650126366) (lf 114910844559497) (lf 114910844559497)) (lf 97318390276241) (lf 132505178579145) (lf 2007219)) (node (node (lf 1253401) (lf 125358687682646) (lf 1253401) (lf 1253401)) (lf 12550824091) (lf 6241869907) (lf 1007727)) (node (lf 125906229469349) (lf 141300197728417) (lf 59380406698052) (lf 3227941))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (lf 11611185293) (lf 14027432133) (lf 62129856897103)) (node (node (lf 3556974611) (lf 117659019165736) (lf 3556974611) (lf 3556974611)) (lf 3691405331) (lf 14430150867) (lf 16980549861)) (node (lf 4228128799) (lf 106115557187765) (lf 68725987057741) (lf 1157563659344150720)) (node (lf 56627600613383) (lf 55531042021381) (lf 61029808365607) (lf 3211569))) (node (node (node (lf 84122371432583) (lf 131951059927056) (lf 84122371432583) (lf 84122371432583)) (lf 12819243183) (lf 909391) (lf 62129856946225)) (node (node (lf 30238247673863) (lf 116560447045686) (lf 30238247673863) (lf 30238247673863)) (lf 1098981675319574692) (lf 14430134471) (lf 2056315)) (node (lf 10625612834976808763408) (lf 4362592287) (lf 6510272543) (lf 3293449)) (node (lf 127005875298439) (lf 56630151028807) (lf 132506789404901) (lf 3350935)))) (node (node (node (node (lf 2483101701) (lf 3293521) (lf 2483101701) (lf 2483101701)) (lf 1044931881915957412) (lf 40136939708425) (lf 9150634525732254580904)) (node (node (lf 96217938927759) (lf 1490998) (lf 96217938927759) (lf 96217938927759)) (lf 62125695639569) (lf 53331750363153) (lf 9445818463007429755056)) (node (node (lf 118209782161559) (lf 126457259802696) (lf 118209782161559) (lf 118209782161559)) (lf 1107989974220062870) (lf 16711950537) (lf 141304224768221)) (node (lf 29139809902597) (lf 35738356260897) (lf 17248821409) (lf 3244315))) (node (node (node (lf 4764803079) (lf 3342691) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 1695949) (lf 132507057823949)) (node (node (lf 7674638256168252850316) (lf 116558836432926) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751733905) (lf 123709085524113) (lf 2023603)) (node (node (lf 17593863946248) (lf 138552827412566) (lf 17593863946248) (lf 17593863946248)) (lf 35738222026805) (lf 745499) (lf 8188182590)) (node (lf 125905692565637) (lf 1153027620231151776) (lf 59380406452260) (lf 3162407))) (node (node (node (lf 22541666164743) (lf 1179664) (lf 22541666164743) (lf 22541666164743)) (lf 15906218125) (lf 14832738501) (lf 7449927759)) (node (node (lf 5704458245) (lf 131952670539816) (lf 5704458245) (lf 5704458245)) (lf 12550840499) (lf 14430134419) (lf 16443547829)) (node (lf 855771900802187406) (lf 139101174472885) (lf 12839492372788973043788) (lf 3187075)) (node (lf 56628540137479) (lf 125907840344261) (lf 60480052543526) (lf 3326257))) (node (node (node (lf 84122371432581) (lf 92369177608216) (lf 84122371432581) (lf 84122371432581)) (lf 16040452263) (lf 14027448463) (lf 62129789599792)) (node (node (lf 47832446984211) (lf 126456051843126) (lf 47832446984211) (lf 47832446984211)) (lf 134153036538020) (lf 15101255893) (lf 1007707)) (node (lf 88521357598865) (lf 34638307647519) (lf 6107619359) (lf 3211535)) (node (lf 1384489) (lf 56630687948871) (lf 136905372803303) (lf 3293509)))) (node (node (node (node (lf 565253) (lf 3342675) (lf 565253) (lf 565253)) (lf 1044931881915941000) (lf 360328107062231048) (lf 68727060930661)) (node (node (lf 927837190414786694) (lf 1753174) (lf 927837190414786694) (lf 927837190414786694)) (lf 91882494649641645491191824) (lf 101553310987325458780586000) (lf 811091)) (node (node (lf 100615985488007) (lf 117661971955796) (lf 100615985488007) (lf 100615985488007)) (lf 8254890043) (lf 1117015867253227720) (lf 141304224522429)) (node (lf 55528894275589) (lf 35738289143856) (lf 194620404039779) (lf 3178785))) (node (node (node (lf 4765048839) (lf 3342701) (lf 4765048839) (lf 4765048839)) (lf 7315365933) (lf 1679437) (lf 132507057627309)) (node (node (lf 188435) (lf 126454441230366) (lf 188435) (lf 188435)) (lf 8855301943827497320616) (lf 8265082710607389065360) (lf 1859795)) (node (node (lf 87971199107208) (lf 138553498501216) (lf 87971199107208) (lf 87971199107208)) (lf 68723839311925) (lf 16846119067) (lf 141304224686305)) (node (lf 1026915284316102788) (lf 1613893) (lf 9003074085041039229124) (lf 3326247))) (node (node (node (lf 22541666164741) (lf 100065222246416) (lf 22541666164741) (lf 22541666164741)) (lf 7449485359) (lf 14832738445) (lf 132507192058031)) (node (node (lf 1243039680132431876) (lf 116560312827956) (lf 1243039680132431876) (lf 1243039680132431876)) (lf 12550824083) (lf 6241820741) (lf 16712130743)) (node (lf 18144022437905) (lf 1135012671898730668) (lf 139103322218701) (lf 3260675)) (node (lf 100617059377319) (lf 117111747289221) (lf 127008828350631) (lf 3309875))) (node (node (node (lf 110511187435657) (lf 109961363914776) (lf 110511187435657) (lf 110511187435657)) (lf 8781505959783715618958) (lf 1071971074416623758) (lf 132507192107217)) (node (node (lf 47832446984199) (lf 116561118134336) (lf 47832446984199) (lf 47832446984199)) (lf 34638307581975) (lf 15101255881) (lf 16846119099)) (node (lf 123705863954577) (lf 96111964126363120197550110) (lf 712735) (lf 3195157)) (node (lf 26940786647049) (lf 12027736550504854511622) (lf 136904835915945) (lf 3227975))))) (node (node (node (node (node (lf 141838207991812) (lf 3244363) (lf 141838207991812) (lf 141838207991812)) (lf 26391030824968) (lf 118211393151111) (lf 136904835899593)) (node (node (lf 7379454317793297612932) (lf 126454038577176) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 62126769446959) (lf 53331750412305) (lf 132507057660081)) (node (node (lf 100615582834835) (lf 131954281152576) (lf 100615582834835) (lf 100615582834835)) (lf 105015642841255) (lf 16711868569) (lf 68727664902236)) (node (lf 123708011454609) (lf 106115691307167) (lf 6510321697) (lf 3211543))) (node (node (node (lf 11074117765) (lf 3211615) (lf 11074117765) (lf 11074117765)) (lf 1433773) (lf 13490512009) (lf 62129722466349)) (node (node (lf 44533509529617) (lf 2031736) (lf 44533509529617) (lf 44533509529617)) (lf 132504104607919) (lf 132506252353743) (lf 2056437)) (node (node (lf 7895918115861830975622) (lf 136353669906516) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16845873339) (lf 1117015867118911640) (lf 9445872513899808129212)) (node (lf 95119098552453) (lf 141300197744801) (lf 59930162520101) (lf 3326241))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (lf 11879686285) (lf 7315497029) (lf 1135037413527748780)) (node (node (lf 14161207443) (lf 105564391079976) (lf 14161207443) (lf 14161207443)) (lf 3959857203) (lf 6107619411) (lf 16712114405)) (node (node (lf 119859250946194) (lf 138553901154406) (lf 119859250946194) (lf 119859250946194)) (lf 11658900736126696767532) (lf 68725718605909) (lf 141303956119745)) (node (lf 56628003282983) (lf 55530236715013) (lf 9003074085041038983332) (lf 3309867))) (node (node (node (lf 40134926016521) (lf 123154966773776) (lf 40134926016521) (lf 40134926016521)) (lf 7449600047) (lf 7449747535) (lf 131407076245678)) (node (node (lf 17044108140551) (lf 138550545711156) (lf 17044108140551) (lf 17044108140551)) (lf 4094074917) (lf 5839151175) (lf 2039929)) (node (lf 53328528744465) (lf 35738356211743) (lf 794715) (lf 3178761)) (node (lf 127004935774343) (lf 1026937276964839556) (lf 9076843046387410583718) (lf 3326269)))) (node (node (node (node (lf 9798992004) (lf 3178833) (lf 9798992004) (lf 9798992004)) (lf 97318121808009) (lf 1035941177416278150) (lf 136905372803241)) (node (node (lf 9961593105864873598982) (lf 1294366) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 62126769446957) (lf 62128917192781) (lf 8892402629997261095088)) (node (node (lf 118208171548823) (lf 117661166649416) (lf 118208171548823) (lf 118208171548823)) (lf 1107989974220161190) (lf 16711852233) (lf 563017030879117372)) (node (lf 29140078370853) (lf 860289795624386718) (lf 17248821469) (lf 3326231))) (node (node (node (lf 1105927) (lf 3195235) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 647245) (lf 13429788193594314162220)) (node (node (lf 6493974569610265067656) (lf 100066161770526) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030833321) (lf 132506252353741) (lf 2056439)) (node (node (lf 2214797335) (lf 126458199326806) (lf 2214797335) (lf 2214797335)) (lf 16845856923) (lf 8255152219) (lf 8255299647)) (node (lf 125905424130181) (lf 141300197630113) (lf 59380406698020) (lf 3260709))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218149) (lf 14832771277) (lf 62129856897071)) (node (node (lf 5704458259) (lf 123156577386536) (lf 5704458259) (lf 5704458259)) (lf 3959840787) (lf 14698586323) (lf 16980549845)) (node (lf 4228112407) (lf 139101174472891) (lf 68725718556749) (lf 1157563658807279808)) (node (lf 30239724199943) (lf 11953868503918762827780) (lf 56631493189671) (lf 3244337))) (node (node (node (lf 92918464454791) (lf 138548129792016) (lf 92918464454791) (lf 92918464454791)) (lf 16040468655) (lf 647183) (lf 62129856716849)) (node (node (lf 47830433718279) (lf 117659958689846) (lf 47830433718279) (lf 47830433718279)) (lf 134153036538034) (lf 14430134423) (lf 1024123)) (node (lf 10625756950164884619280) (lf 34638576148511) (lf 794703) (lf 3326217)) (node (lf 819750800968704134) (lf 56630687899719) (lf 136904835916005) (lf 3178821)))) (node (node (node (node (lf 4630585349) (lf 3162451) (lf 4630585349) (lf 4630585349)) (lf 8560081976655523119240) (lf 44535120453641) (lf 9150666052579047833768)) (node (node (lf 113810124972175) (lf 1572928) (lf 113810124972175) (lf 113810124972175)) (lf 62126769446929) (lf 62127843385361) (lf 1007715)) (node (node (lf 100615985488019) (lf 131954818023496) (lf 100615985488019) (lf 100615985488019)) (lf 9076653868811560468630) (lf 15101141145) (lf 141304224768189)) (node (lf 55528894308389) (lf 35738356162593) (lf 1153045214430625952) (lf 3277083))) (node (node (node (lf 1543626759) (lf 3178861) (lf 1543626759) (lf 1543626759)) (lf 4094009381) (lf 1794253) (lf 132507057823917)) (node (node (lf 7674638256168252850312) (lf 117658348077086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607913) (lf 132505178546321) (lf 2056419)) (node (node (lf 10805780631) (lf 125359358771296) (lf 10805780631) (lf 10805780631)) (lf 68723839311931) (lf 16846135515) (lf 141304224751857)) (node (lf 125906229436549) (lf 9445602264933595480224) (lf 130307766132901) (lf 3211559))) (node (node (node (lf 40133852209159) (lf 86871082516496) (lf 40133852209159) (lf 40133852209159)) (lf 1433647) (lf 15906480325) (lf 7449927727)) (node (node (lf 5704687641) (lf 100067638165556) (lf 5704687641) (lf 5704687641)) (lf 12148170899) (lf 981902380739747986) (lf 16443416757)) (node (lf 855771900802154638) (lf 139101174472877) (lf 139103322218715) (lf 3195139)) (node (lf 10846928735012546469894) (lf 125908377215173) (lf 56631426072614) (lf 3162419))) (node (node (node (lf 92919001325701) (lf 98966247473176) (lf 92919001325701) (lf 92919001325701)) (lf 12819226767) (lf 16040714439) (lf 62129655382064)) (node (node (lf 30238650327047) (lf 131953610063926) (lf 30238650327047) (lf 30238650327047)) (lf 1499191) (lf 14430150857) (lf 1007675)) (node (lf 106113677910169) (lf 4228309039) (lf 745503) (lf 3244303)) (node (lf 26940786663461) (lf 56630687883271) (lf 132506789404873) (lf 3342661)))) (node (node (node (node (lf 4630814725) (lf 3178845) (lf 4630814725) (lf 4630814725)) (lf 385069) (lf 40136872591368) (lf 62129722662989)) (node (node (lf 1187857) (lf 1835104) (lf 1187857) (lf 1187857)) (lf 106114751783081) (lf 101553901283135817486237712) (lf 811059)) (node (node (lf 118208171532423) (lf 123159530176596) (lf 118208171532423) (lf 118208171532423)) (lf 4228341811) (lf 1008923978503880856) (lf 139104127525053)) (node (lf 10773132750418941878276) (lf 35738289143840) (lf 15504023779) (lf 3211553))) (node (node (node (lf 10134560903) (lf 3162479) (lf 10134560903) (lf 10134560903)) (lf 7315234829) (lf 5436448837) (lf 139104127590605)) (node (node (lf 417811) (lf 131951999451166) (lf 417811) (lf 417811)) (lf 8855234388183685070992) (lf 1728595) (lf 1859763)) (node (node (lf 1270064574955216914) (lf 126459138850916) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 68723839311917) (lf 1126020867820241050) (lf 141304224686273)) (node (lf 1026919682631049348) (lf 46734412161093) (lf 9003074085041039229092) (lf 3162411))) (node (node (node (lf 40133852209157) (lf 105562780467216) (lf 40133852209157) (lf 40133852209157)) (lf 4228243495) (lf 15906480269) (lf 132507191861423)) (node (node (lf 1237015) (lf 123157382692916) (lf 1237015) (lf 1237015)) (lf 837769598330101906) (lf 50583239802948) (lf 16577781975)) (node (lf 35736342749209) (lf 1564735) (lf 139103053717709) (lf 3293443)) (node (lf 96218610196615) (lf 125907840311429) (lf 131407143297191) (lf 3178813))) (node (node (node (lf 110512261177481) (lf 116558433779736) (lf 110512261177481) (lf 110512261177481)) (lf 1450033) (lf 1712209) (lf 141303419363505)) (node (node (lf 84022336846697872777953286) (lf 117660629778496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 34088551858214) (lf 16711950551) (lf 138555311210682)) (node (lf 123708011454623) (lf 106115691405495) (lf 647199) (lf 3227925)) (node (lf 26391030841380) (lf 127007486189767) (lf 128108608430249) (lf 3293511))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc3618686b50629 0xbae17586ad05e9 0x137a18ac2d30621 0x16d24a6c7070d32) (w 0x10b24a7c61d0786 0x1a9c393442d8bfe 0xfbc20f47278e56 0x175c34f83028e57)) (q (w 0x170435485c692a3 0xddc0e182fe8b83 0x1ea43e181a1044a 0x1d4c3ac87550eb6) (w 0x1afc2f145c7800e 0x192c39a49538d6a 0x255e032813492ab 0xc024acc69b0601))) (q (q (w 0x257607d895b858a 0x3a4afc6ef0e15 0x24024b0c1050216 0x242a4b1c73b0e72) (w 0x258e4b1893d0e8e 0x23024b2c6af0e41 0x259e49e890b02fe 0x25a61c083870459)) (q (w 0x20124b5c59b0ba5 0x5dc45c496d90a2 0x21443e0496f830a 0x2444282892a92e3) (w 0x140428b890e92e7 0x1a742d9497392e6 0x25de20085e692eb 0x25e647d85171201)))) (q (q (q (w 0x1e4a4bdc6ef0e69 0x25f6413879390a2 0xbba4bfc1a50459 0xaac11649818d6a) (w 0x99413082fe9307 0x9961b483a084c3 0x227a4c2c2b70775 0x1cd24c3c8990a2e)) (q (w 0x18cc39349898d36 0x1d863b0878c9317 0x1e3635686bb0e45 0x263636886cf11b9) (w 0x202a4c7c64b0ce9 0x89421987c71052 0x264e16b82ee9323 0x1c924cac56b1101))) (q (q (w 0x2666368899786aa 0x1f2611287650f91 0x8b24cdc69f0b65 0x21343c4499d8df6) (w 0x267e16982ee8f13 0x8b23c7c7650f1d 0x1b842f449a18486 0x77418649a383ca)) (q (w 0x269e3258670934b 0x23624d4c54b1119 0x16ca4d5c8df030a 0x186c39349ad8b36) (w 0x1acc3608312935f 0x1f1e3e382249363 0x26ce2ff81e70435 0xc4a4dac6ad0e41))))) (q (q (q (q (w 0x41c00749b78dc6 0x243a4ddc1111373 0xe7a4dec40507fe 0xa4c1d049bf86d2) (w 0x56c1d149c186d2 0x1bbc38449c384fe 0xbfa4e3c61b138b 0x272e16289c986d2)) (q (w 0x1b0a4e6c4570c89 0x8ac37f46fd8dfa 0x27460b18872939f 0x274e219896d1081) (w 0xdb41d049d58cb2 0x2766033885293af 0x19124edc84d0eb1 0x27762de85c3049e))) (q (q (w 0x1914124824f0439 0x27861ac822c93bf 0x27824f1c54109c5 0x276c40349e586a2) (w 0x1bfa4edc433000e 0xb6c36183110656 0x27a64bf82f093cf 0xba24f5c3e113b9)) (q (w 0x213440349ed858a 0x27c616982f093df 0x1b0a4f9c63f0b79 0x27de16e89f58df6) (w 0xbfa4fcc69f05fd 0x65c2d949fb858a 0x1d8e3b2876293fb 0x200a3b2c2d70195)))) (q (q (q (w 0x2242198771109e 0x92434289cc93ff 0x6b42df821d0b86 0x137c34e85ac8d0b) (w 0x280600080da939b 0xbbc1c4824b0459 0x280e169831505e2 0x1bfa502c6590e69)) (q (w 0x7fa503c6c30a7a 0xb641164a09832e 0x283637787069417 0x16d2507c6f90d85) (w 0x1a8426f4a11832e 0x23cc30e88f69427 0x285e249858c942b 0x124c50cc0690841))) (q (q (w 0x287631287089437 0x1c2250fc2930409 0x1b2444d4a218cda 0x289606f81349447) (w 0x176c36c8a230dd5 0x289e1e184de9447 0x1bac514c6cb1125 0x1baa515c5db0db2)) (q (w 0x1b2c3754a2d8d8e 0x28c630d8706945f 0x152c519c33d0e15 0x1f0c1124a358dde) (w 0x1c3ac875b0f87 0x1d663ac8006946f 0x35c515475b8eb6 0x28e636385bc9457)))))) (q (q (q (q (q (w 0x21c251dc0691131 0x11443234a3d81ae 0x287a51fc68d0d26 0x240c4a08a4180d2) (w 0xf0c20f4a4391a2 0x291e23f8692948b 0x288a524c0691489 0x245a511c8711456)) (q (w 0x2702515c9130c3a 0x23ec475891702d2 0x15c445b4a4b9192 0xf8a527c56b149b) (w 0x1a3c0158a51889a 0x134c37e4a538b7e 0x18d4116843b0dfb 0xac0dc4a558c6e))) (q (q (w 0x2966034841e94af 0x296e46d83c311c1 0x1d5a52ec7c91095 0x1964003884110a2) (w 0x23cc1e188ea94bf 0x298e223870694c3 0x1632532ca3b1121 0x28c4533c68f08fe)) (q (w 0x1d3c0b483a104fe 0x152c2c187010722 0x282c1884a698dde 0x28c451c4a6b83d2) (w 0xef42a585dd0bb6 0x2984278831494db 0xd7c1b48a6d14b6 0x176c36c8a3314d2)))) (q (q (q (w 0x152c20086ef0bbe 0x29ac1838a549467 0x28e252ac63703d2 0x7ba529c6c714a6) (w 0x16fc529826b0412 0x176c02687070c36 0x100437785dd0bbe 0xe443a7854b09b2)) (q (w 0x82636385830e02 0x3c1f1843713cd 0x279e51c85bf0056 0x13c4276820914aa) (w 0x176c02686d90d8e 0x136420284010bba 0x160c38083910e9e 0x294e2a58a668413))) (q (q (w 0x1b0c18a832b0459 0x6ee12181bb05a6 0x81252ac2d305d9 0x236c4618a6780d2) (w 0x9fc1228a5501ae 0xb6419586c294d3 0x29b60f4822d14d6 0x13b452981bb14d2)) (q (w 0x70436c86e909e2 0x10042ee85df0bb6 0x6ee0f481e502d2 0x294e1b48a1305fd) (w 0x2252534c2d7001d 0x6ec2a581c114a6 0x160c38083910e9e 0x8b20ddc2091466))))) (q (q (q (q (w 0x28c40dd420983c2 0x152c3778a2310e2 0x13b436389e68377 0xd7c39a49e789e2) (w 0x294e24984209467 0x21c4537c0d71125 0x29ce0d98a5494e3 0x7ba53ac45707c5)) (q (w 0x1b0c37f822b13ce 0xf8c26a82d7086e 0x28e42df802b001e 0x28c24f3c6c7009a) (w 0x279a53bc6ef0a96 0x29c453b85bf035a 0x13642ee85db0db2 0x279e36387010802))) (q (q (w 0x1c1a53bc4930835 0x1a5c2d64a798d36 0x29f63a2889694f7 0x8b253fc8070865) (w 0xf0c20d4a81869a 0x229444c84931507 0x15c44594a859142 0x29f41f48a84950f)) (q (w 0x279c51184010376 0xbbc0d58a688377 0xc9c4f449e785ea 0x1a6438549e98d76) (w 0x13544fb4a2389be 0x6bc0d4800f045a 0x29a601583e293ef 0x176c36c86c50dd5)))) (q (q (q (w 0x231c50d8906950b 0x35c46d4a8991f6 0x2a3652582d31517 0xc44547c35f0741) (w 0x23ec46482930db2 0x23ec0b48a8d1496 0x2242525c7370e76 0xfa45448a419482)) (q (w 0x292c39b873b0382 0x21c42008a8509e2 0x2a2612582ee9497 0x2292521ca491485) (w 0x292654287371496 0x69416b89f50459 0x27d44fd88e493eb 0x70448388f706d2))) (q (q (w 0x2382525c1e103ca 0x70454188f31396 0x2a345418902951b 0x1b144fb4a838926) (w 0x2a0e5418a8a93ef 0x3c52589f713ea 0x177402686d907d2 0x7840f286c50802)) (q (w 0x27de06b88e493eb 0x27d40d581af1506 0x1cdc2768a4903ca 0x10041f48a850e76) (w 0x1cdc37549f590e2 0x292e39d86ea9493 0x1c5c3614a838d8a 0x27844f34a8585da))))))) (q (q (q (q (q (q (w 0x5a444b49e1809a 0x2a1416a89e093cf 0x13b42ee81e114de 0x21824f0c6d90d8a) (w 0x2782545c4930932 0x224a4f0c87113ea 0x28bc44b88951396 0x1b640f28a8313c2)) (q (w 0xbca4f0c5db0382 0x290444b4a838586 0x292c4f088710382 0x290636285db0db2) (w 0x2262525c6410b7d 0xc12520ca410802 0x292448b4a8d81d2 0x1b1420085db0db2))) (q (q (w 0x29b45258a429523 0x1bac39d873711aa 0x176c0e086d907d2 0x13b427886c50bba) (w 0x2a1416189c89487 0x23dc1b489fb11ca 0x1bac39d8737120e 0x290c36281c10db2)) (q (w 0x27d44f08a411522 0x13b42ed85dd10e2 0x27862a484de8bbb 0x1d4e3aa8753000d) (w 0xde4546475581da 0x6ec2ee88a893eb 0x17762b5889c8377 0x3b409a41bb8376)))) (q (q (q (w 0x290e0bd83b09483 0x226a536c0eb115d 0x13e444e41bb8376 0x2a461628302950b) (w 0x22d2549c6d90dd5 0x156421d4a958ae2 0x13e42ee4a978abe 0x170a0ddc1bb1533)) (q (w 0x1a842754a9b87c2 0x1a41498916953b 0xac0074a9f8746 0x158e2b184e29543) (w 0x1c1a551c0690269 0x65c1014aa58c3a 0x1e464278790954f 0x1b0a554c069154d))) (q (q (w 0x1d62555c4d105b6 0x4d442680e501de 0x1c323acc433100e 0x201e30d870d8dde) (w 0x2c2556c2931149 0x295c2de4aaf80ea 0x2bc22984ba94af 0x15c44474ab1816e)) (q (w 0x2ad62a5870a9567 0x1f0642887c10449 0x226a55bca5d0cb1 0x141c44e4ab98a96) (w 0x6ee2b581bb1577 0x1b0a55ec5131135 0x1c22196c32f065a 0x209a197c6250682))))) (q (q (q (q (w 0x272413c43312da 0xa441d1409d84e6 0x2a061a98a8092db 0xd7255fc24b06b9) (w 0x16fa560c2270456 0x186c2df4ac388ae 0x2b1e0ad839e958b 0x2b2620283ff0a3d)) (q (w 0x2b2e275869d0ba5 0xee41da82a51501 0x1aec12182ec959b 0x1eda567c2490e46) (w 0x76c4b8c22512e2 0x2b4e3a186ea95a3 0xe3256ac6d90bea 0x179a56bc2270452))) (q (q (w 0x2b6636c85ef0b3e 0x2b6e0058009024d 0x3a56ec279071d 0x1a5c3834adf8236) (w 0x2182571c5ad15c3 0x1762572c06900c6 0x2ba61f78ae78c96 0x1fc2575c59b0ba9)) (q (w 0x13418947f190a2 0x6341754aed8096 0x2bc623b866495df 0x2bce32a86571321) (w 0x7c257ac69d0bad 0x1b044d8831104e2 0x2be60e585d895ef 0x19ca57dc64b0ba5)))) (q (q (q (w 0x1a5c2e94afd8c96 0xeec159896895ff 0x18743844b01876a 0x2c161f485ea9607) (w 0x2302583c61d0b69 0x2afa584c9350afa 0x2afe17882ef0646 0x19c585c4970845)) (q (w 0x2c3e13583b8961b 0x2c461a98a8112d2 0xed41dd82b112d1 0x2c5604a827c9627) (w 0x2a045888969054a 0xbba588cb1306a6 0xacc1164b178d76 0xed41dd837f0706))) (q (q (w 0x2c6e0f4830e9633 0x8b257acaf509d5 0xef42d94b1d86fe 0x2c8601182ea963f) (w 0x13aa591c6330e45 0x9b44d04b2587de 0x2c9e02185e69343 0xbbc17a82d51341)) (q (w 0x17ac30b42f58776 0x2cae57785b49653 0x2cb635486bf05d9 0x2cbe35486bf05e1) (w 0x179a3b1c763000d 0x2cc62cf85ed0dbe 0x2a02599c0670845 0x2c3c1874b35854e)))))) (q (q (q (q (q (w 0x7b41894b378706 0x43408a8b089673 0x2cf61c18a809677 0xe3259fc3bb0772) (w 0x6dc178438d8646 0x9d41874b418daa 0xc5413883129687 0x1bec1168b4585a6)) (q (w 0x125c4c74b478d5e 0x2d263708b1a931f 0xe325a5c6e10629 0xbc21c6c315168a) (w 0x240954a899512 0xd7c186412b8016 0xc341398156969b 0xc325a8c38b169f))) (q (q (w 0x125c33b4b5384d6 0x2d5e2cd85d696ab 0x1bb43914b5987de 0x1bb43944b5b8c36) (w 0x2d7e12182bc96bb 0xbbc5a28a030719 0x93c393438d85a6 0x21bc14a894a96c3)) (q (w 0x218c14a892490df 0x5fc4b483b896c7 0x2d9e024830e96cb 0x236a5b4c49710a5) (w 0xd3c1164b6b8a2e 0x15f44564b6d86ae 0x2dc62cf85e096df 0x2d4e1c18b530771)))) (q (q (q (w 0x1fca5b9c3850619 0x27be1e8843313de 0x2cfe59f8b351631 0x2dd61a982b30775) (w 0xbd61aa82f50769 0x250a5bbc99d0e49 0x6f25bcc91b0786 0x2725bdc027049a)) (q (w 0x1b7418a409d808a 0x2dfe36589f096fb 0x26ca5c0c6dd145d 0x1b3452549b380e6) (w 0x2a6e3698a9a9497 0x29aa567c359159d 0x1a9c4f44a6b8dc2 0x27a60bd8b128d4f))) (q (q (w 0x27aa57bc6b315ed 0x5ec58849eb8da6 0x280e5a28a029623 0x1a342c6cb0d09) (w 0x1d5c003475f8ebe 0x1e3ae80068eaf 0x8923aec7bf0449 0x1f6c16842258f8a)) (q (w 0x1f163ec82d08f7f 0xb423ecc7dd05a1 0x200c21942d18fae 0x1f6e40284328faf) (w 0x10ca3eec8090865 0x203421948039016 0x201640c84ca8867 0x132a404c81b0995))))) (q (q (q (q (w 0x205c265480b903a 0x2036418859c8997 0x167240bc8350b39 0x20cc2ce4819905e) (w 0x1676416859c9037 0x1fe23dac84f0f69 0x213c41f47f9909e 0x1d76427875c903b)) (q (w 0x1f5a168c84f05a1 0x213c26547d7909e 0x1676427859c8997 0x1eaa3bec8510ef9) (w 0x214441c47ab90a2 0x1d5e4288756905b 0x1f6a3e2c8510f89 0x214440c47db90a2))) (q (q (w 0x1dae426876a9033 0x1eb23bfc84d0efd 0x21343dc47ad909a 0x1fce42687f28f73) (w 0x20123fec84d0ff9 0x21344064805909a 0x1ebe42387ae901b 0x1dca417c8471089)) (q (w 0x211c3e84773908e 0x1e42380068fa3 0x1f72112c8470449 0x20a43b647dd908e) (w 0x1e0e41487828edb 0x1e923ccc8290f31 0x20a43fa47a59052 0x1ffe41487fe8feb)))) (q (q (q (w 0x208a40ac8291029 0x20a43af48239052 0x200e41488028ebf 0x1eca3bcc7ed0ef1) (w 0x1fb43cd47b38fda 0x1ef63f687bc8f37 0x1e123b7c7ed0edd 0x1fb43f347858fda)) (q (w 0x1e9e3f687a68fcf 0x267a3eac7ed0fa9 0x1b4456747ed8d96 0x20c6535830c9053) (w 0xba2342c6090d09 0x6f2419c1971336 0x20d61788a890046 0xd9c41cc0fb0601))) (q (q (w 0x211637085e6907f 0xabc1ad484783ca 0x1c9c39086950df6 0x213630286cd0c66) (w 0x213e32182530e49 0x2572428c26d0581 0xb5c178495d86f2 0xdb41cf4a6b835a)) (q (w 0x8d42238990959f 0x238a589c5af0b66 0x1d6a5c1c8db07de 0xa5c1d04b8587e2) (w 0x2e260d582f0970f 0x1c825c5c6d105a6 0x65c174484f909e 0xa941588b1c971b)))))))) (q (q (q (q (q (q (q (w 0xee258ec3bb076a 0x2db41528b8f8706 0xef42714b91963a 0x2e5632487349727) (w 0x2e5e35b86ed0bd6 0x285a5ccc2c30601 0x9dc0574b9b82d2 0x1fbc1e7427784da)) (q (w 0x16bc2d687d70332 0x2e7e14983a2973b 0x276a570cae10b5d 0x108a5d0c4c50986) (w 0x246c0348ba38926 0x225a5d2c92916f2 0xf0c5d14ba786aa 0x2ea644d889914ca))) (q (q (w 0x16ca5d5c48f0b19 0x137c34e82eb031a 0x1c94124899c975b 0x73451b499d8e4e) (w 0x19243394baf838e 0xbd636882f49763 0x7fa5d9cb170e49 0x2ed6187818d0382)) (q (w 0xbba5dbc2d314aa 0xa941164bb985aa 0x38c3ad4bbb8562 0x1a7c1658b12977b) (w 0x192c0e585d4977f 0x100430c4bc18b36 0x123c2194bc38bd6 0x187c2194bc5890a)))) (q (q (q (w 0x159c5e286770ade 0x169c39786a2978f 0x3042c486770cea 0xc041b887c70ebe) (w 0x7240e182f30586 0x8140c681930332 0x1cbe099812f040e 0x19c25e4c0c3027d)) (q (w 0x1ccc4018bcb8c3e 0x1f1c2c4856f0ace 0x159c5e24bcd86e2 0x1ccc5e58432979f) (w 0x1f245e7856f0ace 0x1bdc3e44bd186e2 0x159c3378bc50e6a 0x2f560e58aea97a7))) (q (q (w 0x2f5e09a82fd0409 0x178a5ecc0e313b5 0x7dc2d785991786 0x28da5e1c1f50382) (w 0xbfc0cc8bdb8596 0x19b45e14bdd8406 0x1cd25e1c6690c92 0x2f0a5adc67116b6)) (q (w 0x72c4918bc38dbe 0x7f42d74bdf9242 0x3b4071869f17ba 0x19b45ef830505fe) (w 0x2f7614682851242 0xd225efc7330ce9 0x22825f0c75d0fbe 0x28da397c6d10e5e))))) (q (q (q (q (w 0x6640e48be3819e 0x2f9610382050326 0x29fa5dbc6e3176d 0x1543ad8be78ace) (w 0xddc5f280d5019e 0x2f7c247848506e2 0x21a25f5c8a117d3 0x1e2a5f6c8bb02f6)) (q (w 0x2fc60818bef800e 0x81406a80cf0072 0x2edc44a4bf3826a 0x226c5f5835f0da2) (w 0x2fd6097830097d7 0x2e660978b9905e5 0x2fde401883b0c61 0x1b44103818d1731))) (q (q (w 0x2e8426f4bf98266 0x33c076876297f7 0x1d8a5fec13501aa 0x2ff45ffc05d00aa) (w 0x15bc2194c01819e 0x300e5e2858d0a92 0xc02602c5671802 0x1f243b182cb01c6)) (q (w 0x6640c981c90386 0xc02603c207040a 0x302e0718c09859a 0x2ffe6058bff180d) (w 0xc825fccbf91809 0x1409f85871426 0x1f240ed834b0dee 0x10cc3cd87bd0fce)))) (q (q (q (w 0x8e42b3861f0b56 0x2ede1c28bb69427 0x812603c8bb11e6 0x4cc509c2071426) (w 0x192c3288653180e 0xb842c486770cea 0x5841c886d10e02 0x4841c28310980f)) (q (w 0x303e37182d3181b 0x35406780e70ec5 0x1a8a5f9c13517e6 0x33c3b14c118b4a) (w 0x300c5f9805d00aa 0x2fac5fc8c070ace 0x267c4774beb9136 0x2fa64968be9180f))) (q (q (w 0x2fac5f48bf9180d 0x137a5f4c89b0da2 0x76c0ff4beb8a86 0x301e067875a97f3) (w 0x29fc5f9805d00aa 0x159c24784851806 0x26be2a089ae97e7 0xc02601c58d0cee)) (q (w 0x4cc1024c138d42 0x1ef402a81da982b 0x194c30f84331426 0x2d6c33b856f0c96) (w 0xc5c1af85670b12 0xb4c0908c150382 0x22c439788e90dc6 0x5a40b088ff1206)))))) (q (q (q (q (q (w 0x1cbe368870105c2 0x300a509cc01179d 0x1cbc6018a1317e6 0x226c33485830ea2) (w 0x15245d5472f97d2 0x2d6e5dd83b09427 0x22625f4c119001d 0x2f7c2498bf389ee)) (q (w 0x300c5ff8bc69807 0x2edc44a4bc79142 0x58444786d1178e 0x1e025dbc89d13ce) (w 0x3740768bc7800e 0x4d41038c0b0036 0x1a45f94bd797ae 0x2f5e26c82e117ae))) (q (q (w 0xf3a601c4590119 0x30562d685af0332 0x305e3eb881f0aa9 0x2f5c44a4c198a56) (w 0x1b443978bb7133e 0x2ede0e585d68e5f 0x2bea397c72f1139 0x16ac33b4afb8b36)) (q (w 0x1a42498423040e 0xccc1d1889697af 0x1cbc1aa89e71837 0x307634d82fe8e5f) (w 0xc1418081f7177d 0x2efe2b784f301be 0x2efc60fc4011145 0x30862b38bc1050a)))) (q (q (q (w 0x2f3461086df1145 0x308e5e0828d050a 0x309618281c90ec5 0xf241e6812f0866) (w 0x159c2c3856f09be 0x308c5e684bf1816 0x108a611c28d050a 0x2ea2613c0690786)) (q (w 0xc0a611c1f51846 0x7245ed4c298392 0x302c182830101aa 0x308e61188a097b7) (w 0x2252615c61b0ce1 0x223c4f38c2d981e 0x22746118c2f82c2 0xec2611c89b0e5e))) (q (q (w 0x30ce44a8c31870a 0xa4c44b827f1566 0x1540738134986b 0x5ec607885c986f) (w 0xa5461dcab31873 0x30f41498896987b 0x226c3978c05186a 0xa4c5d3889d1846)) (q (w 0x286c44c4c238e5e 0x159c5df8c2107d2 0x1b7c142828d179a 0x2ef2610cbc11146) (w 0x30d61818bbd81da 0x13346188c211129 0x279c450889d111e 0x1cbc13f815b02c2))))) (q (q (q (q (w 0x9fc6194c219846 0x30c44cf88ae9863 0x23ea618c6d10ae2 0x13cc1f484f71436) (w 0x4844584c33899a 0x1b8c14985711866 0x16341de89e29867 0x278e03484930846)) (q (w 0x2f445df8c1f1131 0x14ac14682851782 0x13dc4894c1f8b1a 0x307e26689e3183e) (w 0x19c432584f71229 0x1abc36f87290c36 0x278c2c68541183e 0x1f2260fc6d1099a))) (q (q (w 0x2f3e5e78bd306e2 0x307e1468285183e 0x30cc4744c319862 0x307c61ec2931867) (w 0x308c397889d1862 0x13dc4594c319842 0x30ec61e4c3f8ae2 0xc0260fcc1f052a)) (q (w 0x5ec5264c3d81d2 0x30c460f88ff10ca 0x1cbc14982951842 0x13dc47d4a4d9846) (w 0x23fc4f384cd13c6 0x1b446118a4d06aa 0x2832397c72f0526 0x23e450a8a4d8a96)))) (q (q (q (w 0x4bc5ed4a1591da 0xeea5edc28d050a 0x19a43a5827f02b6 0x30ec1dd4c1f8b06) (w 0x2f743384c2184fe 0x248430e8bd117a6 0x307c6108c051252 0x1d2c1468285052a)) (q (w 0x16325e8c5830cd2 0x2f4c4608bdd8a96 0xee41af83850ae2 0xa1414a8c3b04fe) (w 0x2c0a5e9cc2f051a 0x24a44908c1f8dde 0x19a45e98a149843 0x2f6c5e688a0942b))) (q (q (w 0xccc6108a15180a 0x1d2c146828517a2 0x293250ac5830cd2 0x240c47e8a4d8c3a) (w 0x28561498a151216 0x1d745e6c7df0685 0x2f125e9c31d17a3 0x1634378831d0f92)) (q (w 0x2b825edc7110e0e 0x301a602c61d0a96 0x1cbc50a4c0781aa 0xc743eb8bcc942b) (w 0x1c1c242848f0de2 0x18740c986770e22 0x2284610c54b180a 0x308e454839105c2))))))) (q (q (q (q (q (q (w 0x10cc618c46d0ce9 0x1cbc6114c3b978a 0x1bc45ce4c23942a 0x16143834b9d8d2e) (w 0x19dc242848f173a 0x2484242c61d17ae 0x28543978c231252 0x5a4610890297af)) (q (w 0xe841338bda9847 0x187461081930ce6 0x308c450854b180a 0x30ea602c2e11152) (w 0x99c3e48bdb0a8a 0x19cc19b833f091e 0x5a41d183a10cee 0x24a449088fd0c3a))) (q (q (w 0x1cbc50a8bd7180a 0x1c445e98706942b 0xa3430e858717a7 0x22a41708293050a) (w 0x30fc6168c3297af 0x133436b89e30526 0x2f0c4514c0597ae 0xb2c18c859b05fe)) (q (w 0x1fbc3e38b03182a 0x11b43eb8803173a 0x15142a684d90ce2 0xa14146861d17b6) (w 0xa341428bce973b 0x2f5c4f18c05173a 0x278e45484cd0dae 0x200c3e383190e69)))) (q (q (q (w 0x1cbc4f188a0973b 0x1741e749e3942a 0x1c2a5e1c2070b6a 0x12144504bcf8de6) (w 0x285426c89e31152 0x2832242c89d0e5e 0x48c56f472f8c3a 0x96c12e873493c7)) (q (w 0x2b7e3768b94942b 0xedc391869106be 0x1cfc1aa8b95896e 0x59c45289e710aa) (w 0x1b4430d827f02b6 0x80c01c875297af 0x35406785ab026a 0x130c24f84df00c6))) (q (q (w 0x20dc41d87d7102a 0x163422184650c5e 0x2f6c5eb88a897b7 0x2fd25ebc411046a) (w 0x19243484c058d36 0x25a4602863b0e6a 0xd5425b83b706be 0x30bc42a888f0e7e)) (q (w 0x5840b388a513ce 0xe410144b782b6 0x30b2602c055026a 0x15c4219888f1802) (w 0x2042610c4650ace 0x30b624f8c238fb6 0x159c6168291112d 0x12dc2c684651842))))) (q (q (q (q (w 0x27341e4841104fe 0x12de454848517ae 0xa74317882d0f99 0x309a5ebc2350886) (w 0x30ce44c8c218b12 0x30ee3eb88370c5d 0x289a61fc2350886 0x8d461f8bdb0986)) (q (w 0x22625edc58d08ca 0x30cc5ed89cd0786 0x2e5225bc485096e 0x56c45288550e7e) (w 0x2e561aa86d102ce 0x2f6e31d8969076d 0x2e54452888f0e7e 0x279c0b0815b06aa))) (q (q (w 0x1082619c8a9172b 0x28542c48bbf07d2 0x18ec39186af0dda 0xedc1af89690ace) (w 0x229444784cd0e7e 0x30bc44d889914ca 0x56c13f81f506aa 0x29964f386d102c2)) (q (w 0x28525dfc2351875 0x307612d8259183a 0x80c2cd803d07f9 0xa7411082311626) (w 0x1f6c3e687fb183a 0xf04620c4690ace 0x310e2c484230842 0xa74622c75d0f95)))) (q (q (q (w 0x312600e85b4988f 0x1a46078c4311f1 0x299448d890b1182 0x5a40b081671866) (w 0x299625b827f090a 0x2b7e3918adf0d21 0xedc1af89690c76 0xbfa619c8f70e7e)) (q (w 0x7dc6238c4386e2 0x16b42da869f0462 0xbfa625cc2d087e 0x16b42da869f03ee) (w 0x30745eb8c4a989b 0x11fc13f8c3317af 0xdc46234c4f8722 0x313c5eb8c3898a3))) (q (q (w 0xd541c886d1181e 0x2f5c27b88b497af 0x104423285710ace 0x18be11a862e989f) (w 0x310a629c4f711d9 0x1d8c3fb4c438596 0x276a1e7c01d079e 0x30ec1e785b50332)) (q (w 0xf3e2b380bd01da 0x124409a899f18a6 0xd5462780630516 0x1044368858d08ca) (w 0x22d41c58b14989f 0x248c116865d03d2 0x2c5627b8863124a 0x314c4e48c511899)))))) (q (q (q (q (q (w 0xbac1ac8351162a 0x63411881f7142a 0x16d434f86970b36 0x30b421f84430b5a) (w 0x23f258ac41104fe 0x159c58a829109ee 0xc0a58ac4650ae2 0x3122628c13503f6)) (q (w 0x3b43ab8c498332 0x305434f8c5101c6 0x20443f8882d0c5e 0x313c58a47f1893e) (w 0x29942c684b7090a 0x22bc61c8c32905b 0x296258ac3550da2 0x10cc6208763078e))) (q (q (w 0x1a409a80bd01da 0x30562b38465185a 0x30542448bd71165 0x119423f827f162a) (w 0x15c44cf85670722 0x23aa58ac6d106aa 0xa2c2488135079e 0x267c58a8063092a)) (q (w 0x2c561aa86d108ca 0x1632541c18d1505 0x101421d4b15962a 0x166c36189150df2) (w 0xb4c2d684f30b32 0x48421e843f0dc6 0x30b44758c3f099a 0x2f5e368890d1166)))) (q (q (q (w 0x3014081878f0865 0x10cc1b187c89867 0xa72620c281073e 0x1f5c11687cb04ae) (w 0xccc1ac83511882 0x30cc0c6823105d6 0x1a42448135017a 0x15c4232848517ae)) (q (w 0x10fc6264bd78ace 0x23ec6168c3f06d2 0x31341e389da985b 0x2f40768c1506d2) (w 0x1a42448135187e 0x11942428bd7185a 0x125447d4bd78ace 0xf1c5f74c2d8522))) (q (q (w 0x2f460285b50206 0x2f5a620c069026a 0x12144168b15185a 0x20b6532858d096e) (w 0xa2c24883cf0269 0x159c2328c4b00c6 0x12542448c14879f 0x303c47c8c1d079e)) (q (w 0x30fc2b888c10722 0x28121e7c4650ace 0x175c42083630dee 0x16a43ed899103ee) (w 0x246c52c84891882 0x48427984f707d2 0x230426688f90dc6 0x2c561448281187e))))) (q (q (q (q (w 0x1f5c1e3877b01b9 0x302c626843f0fe2 0x242c1488b1506d2 0x15c42b38c3f079e) (w 0xf3e494846505c2 0xf3a3f8c69f0bad 0x12dc532858d105a 0x1f5421943cf890a)) (q (w 0x8cc314829d096f 0x159c2b78707142a 0xc12416c6ef12be 0x20b2532c25b04b2) (w 0x264258ac16902ce 0x28544168bd7866e 0x1634232895f0466 0x1bbc38386290ace))) (q (q (w 0x169c2eb8658982b 0x301401c803b173a 0x18c09a80cf0206 0x8cc50a8571182a) (w 0x21243ee878b12be 0x1c1c31485671006 0x30042c684650dde 0x159c2c684650866)) (q (w 0x30b637787070c52 0x1e2c081800101b9 0x2f43eb87dd0ef6 0xb8460a8063026a) (w 0x159c2b8858d08ca 0x30b437787070c52 0x1bbc50a8bd6982b 0x166c3514bd78466)))) (q (q (q (w 0x2e741658659187f 0x202440188491322 0x18c09a80bd0fba 0x30b460a8bd7105a) (w 0x1c1c50a82330c52 0x1214377895f0ace 0x1c42416c58d08ca 0xf244e64b9d8466)) (q (w 0xcdc5e74bd78c52 0x18a421f8ae2982b 0x30b63fa87d295c7 0x20b25e3cbc701b9) (w 0xf3e1e78485162a 0x2baa416c03b0bad 0x16ba58ac25d04b2 0x2a041754c4b8b36))) (q (q (w 0x313e23685d2989b 0x2f43b14c5388d2 0x31560fe8199026a 0x267a62bc3551151) (w 0x316e3688c5986aa 0x1f3a416c0391059 0x166c2d64c5d8eb6 0x31864f282f298bf)) (q (w 0x3134631c90b0da2 0xd5452a4c6585a6 0x1cfc47b4c678da2 0x372634c8f911d2) (w 0x1f343be87db0a92 0x4d412b80bd053a 0x8c40fe819918ca 0x16d23bec2e1031a))))))))) (q (q (q (q (q (q (q (q (w 0x1552632c4450892 0x1f743ad8821019e 0xdf439a455594fe 0x285414e86590442) (w 0x1a5c3f587d51092 0x16bc3ee84331006 0x1df46328bbf1896 0x1df62b7852b0b0e)) (q (w 0xdc054844b13fd 0x1fae05e819917e2 0x2f43f58c651865 0x1df4031828b026a) (w 0x161429585710ade 0xf3c634877d8b0e 0x38c3ab47eb890a 0xa7409a87cd01da))) (q (q (w 0x27fe11881fd0332 0x1a7c00e8bd918a1 0x31945df85af0b6a 0x112c0444bd9980a) (w 0x1dd43b8808f0152 0x3b407187570ea6 0x7f40cc89ff026a 0x15c42b78bd90462)) (q (w 0x30742c385850a56 0xf3c24287eb0ee3 0x27fe2c383ce8fd7 0xd5461c8bdb0e4d) (w 0x23e447488f7115e 0x15c42a0827f0efa 0x2fc40c68c0497b3 0x186c35d8c4905e6)))) (q (q (q (w 0x4d43938725017a 0x23a403186d106aa 0x1dc43be8bd911f2 0x1c923b8c5410ae2) (w 0x1b441aa82f30d76 0xf3c24287708efb 0x2efa3b8c9ff0fd6 0x1e0406e47eb8892)) (q (w 0xd8c4c882250a92 0x2f41758333073e 0x6340fe8199026a 0xa24140816905c2) (w 0x28124ffc56f0a56 0x26443ed83631082 0x31942d78c4b0d2e 0x15bc3f589ff17b3))) (q (q (w 0xa041e784850a56 0xbaa3b8c7710512 0x11242d647eb98ae 0x2f6e36b892893ff) (w 0x20b2619c4010bc1 0x13342714c398b36 0xa742c280a898a3 0x1e043b987d10112)) (q (w 0x2f45e380dd006e 0x7f40cc8587026a 0x28542a6854b0462 0x15bc3ed40378dde) (w 0x166c044c1db0f6e 0x2f45e3801d0b66 0x1bbc50a8203026a 0x18ac2da4773980a))))) (q (q (q (q (w 0x18ac119870898d3 0x72c17e8a0498d7 0x18c10181350ee6 0x1f6c3e58841053a) (w 0xdc2c3856f0fae 0x15142a6854b05c2 0xde3778c6b142a 0x3743b9c7d70ef5)) (q (w 0x7f40cc8135017a 0x31b61b1839e940b 0x28145ec89910e0a 0xb8401b81690ade) (w 0x28542a2854d0a96 0x1a8a01bc6ef18d6 0x1c22502c7030b4e 0x2f45e34bd994f6))) (q (q (w 0x31be24a842298d7 0x12141e780370ee1 0x15452040379142 0x1dc600d8202879f) (w 0x26425cec2351739 0xe8418c8c718ade 0xcfc1d0836b0746 0x31ce2a685450746)) (q (w 0xe841d1831917c1 0x76c3de87f698eb 0x31046258bc39786 0x8f40ff8c65180a) (w 0x31061d18c750326 0x1760cc805d040d 0x319462580691785 0x64c11e81ff040e)))) (q (q (q (w 0xc646208c3717c2 0xe825e1c3a30742 0x31cc5e18c4186d6 0x2f0e1d0836905c2) (w 0x7fc6258c050111 0xc645f08193047a 0xb842a185490a96 0x2f0c1d183a106d6)) (q (w 0x13742da4089806e 0x1f8c1a48193047a 0x22406783cf000e 0xc6402e8bc30a96) (w 0xdc17083a30742 0x4d401c8c6a8113 0x1b445ed47e3840a 0x2f6e37183149787))) (q (q (w 0x301618b81c10409 0x1a444c84f71135 0x1f8e170805d0fc6 0x1f8a639c56f14fd) (w 0x7b418b47e3806e 0x31de577820698eb 0x225445486d1133d 0x22444b8c7998ae)) (q (w 0x31ca044c7e30a96 0x35406783cf0eb6 0x1f8c2a485430112 0x48418b40898b0e) (w 0x33c3ad881298e7 0x18e02a8063093e 0x2732409c33312bd 0x31da63dc43f0886)))))) (q (q (q (q (q (w 0x31ec06a80631836 0x306e242858d08ca 0x306c63bc4110a4d 0x22401b8583025a) (w 0x1c1a60dc7e309b2 0x29fc26f85330b56 0x33c01c875b1742 0x18c09a8207040a)) (q (w 0x1faa63ec46501aa 0x31f40318207031a 0x3542c68c7b08ca 0x1f8c0448037090a) (w 0xe45d040639836 0x120409a820509be 0xf0c06a842318f6 0xdc3f1806300d2))) (q (q (w 0x162421140638112 0x81c37787070b56 0xf44ed47e380d2 0x130c2628c7b0902) (w 0x81426f8c27083e 0x2f9260dc3c300d2 0x1a8409783010632 0x2f4c2d584df1446)) (q (w 0x81c0c982050386 0x2f9637b873497a7 0x28ca63ec9e700c5 0xaec5ca4a338c92) (w 0x22a4452889910aa 0xccc4af8c56972b 0x226c0998bd298ff 0x2e540b482e1185e)))) (q (q (q (w 0x11f25cac16717e6 0x25c255865b080a 0x30be09f832097a7 0x1cfc1db835f1731) (w 0x21540ad82bb1152 0x295444a88a502ce 0x81c3f1818d1786 0x31fc5ca80691836)) (q (w 0x2240318c7d00ba 0x253201bc037090a 0x18b202ec43f0886 0x8f4031c8031076) (w 0x121622180628113 0x2f8a01bc0371141 0x31b23f1c0d5186e 0xa243e34b95866e))) (q (q (w 0x7a42f14bc38502 0xdc44e4be38cba 0x306e1c183b2806f 0x8b2636c4c309bd) (w 0x1bec3944c7d8712 0x32061e3841e98ff 0x4d2641c1cb0405 0x1be421d4c8581d2)) (q (w 0x32261b887c6990f 0xeda5eac73317a9 0x137a15dc2bb02f6 0x5440594c8b897e) (w 0x1ffc3e340b98172 0x323e37d8722991b 0xc52648cc010865 0x15c44604c93944a))))) (q (q (q (q (w 0x1b2c512838c992b 0x30dc6034a258db6 0x325e1de841e986f 0x2252634c19318d1) (w 0x289601b8a3b144a 0x32662b785671005 0x2ffc1e78c550405 0x2f9e2b78be697ff)) (q (w 0xf1c1e08c55977a 0x10ca64dc369060a 0x12242114bff97fe 0x159c5ff8c9b193b) (w 0x26425ffc3690ade 0x1a6c4e44c9b8466 0x2f9c5de8134993f 0x2962650c3c70782))) (q (q (w 0x15bc5f387fd07fa 0x72465081cb193a 0x13e4486892117fe 0x13e447e4bff806e) (w 0x28ec01b8bff193b 0x130c5f54bff944a 0x328616582fe97d7 0x328e2a484890b19)) (q (w 0x108c24084891921 0x228444c83c30ace 0x28965128a3b17fe 0x4d251dc4f91241) (w 0x9e45404bff829e 0x5ec4f48b11159a 0x2c46248858c959b 0x324a648c4f91135)))) (q (q (q (w 0xd4c1164c9380d2 0x324c1c1837f133e 0xa9c1164c938d96 0x324c44a4ca58566) (w 0x2bbc4d64c938db6 0x309a653c3c3117a 0x32a65668855092a 0x329a655c1cb1145)) (q (w 0x22840348ca9190a 0x12544314c859136 0x315c2a5895e994f 0x324c642889b0666) (w 0x1bac2fa84f91132 0x1b6c3658a250e8a 0xfa42794c85806e 0x2eb2654c0df1927))) (q (q (w 0x152c3834cad8786 0x243448d86ef1456 0x32c62a588f8995f 0x32b42a58ba51295) (w 0x2f762498bdc974b 0x32bc5d289411286 0x315c5ee88a4974b 0x32bc44d8ba517bb)) (q (w 0x289401b873b09f2 0x324401b4caf990a 0x32b450b89409967 0x2f745d28bb30a82) (w 0x32bc27c88991966 0x321401b8a250d96 0x2eb41998a22944b 0x22945d488a0974b))))))) (q (q (q (q (q (q (w 0x7d44f3874509f2 0x21825d4ca25006e 0x218a5d6c8b3159a 0x22825eec8b5159a) (w 0x279c5d68bdd1842 0x5840b38ba909f2 0x7ba512c037144a 0x2ea62f385e104ea)) (q (w 0x19ca5d6c6ef12a9 0x2f762d78aeb03ee 0xde01b85031449 0x2272512c38b1635) (w 0x2440574037806e 0x1836306851e9637 0x2f762cd864b17b9 0xff2610c4730cc9))) (q (q (w 0x1946374c859002 0x32be234841a98df 0x2c541d04cb38902 0xf0431485ac996b) (w 0x3a41b38300996f 0x32ee22b83e49973 0xbfa65ec03d07f1 0x33061b28cbf83a2)) (q (w 0x2ef4661c1d50605 0x33163e387c30ebe 0x331e23384630ba5 0xc3a664c3e90835) (w 0x8e40cf4ccb83ba 0x333e19e8708999b 0x33463ae88370c59 0x334e003878b01fd)))) (q (q (q (w 0x2d405b80210119 0x335630e86728043 0x1c8266bc74105e9 0x18cc3904cd98e7a) (w 0xafe12482be99b7 0x2d4c66ecb6d0769 0x1c9a66fc10d070a 0x2e3a15fc3bb057e)) (q (w 0x2c641a78b6d194a 0x2e961e18ba49633 0x2c9a59cc6e11671 0x186c2d64b278082) (w 0x9d42ef81f099c3 0x1cfc58c45df809a 0x338e24c858c9633 0x339632683ed0ba5))) (q (q (w 0x16e601585b90379 0xf42673cb2f0b85 0x6f2674c7530fde 0x33b61788ceb9512) (w 0xbba158c2b10761 0x6cc2df4cef8dae 0x17d43754cf18c6e 0x6ec2f14cf38db2)) (q (w 0x167c2df41bb8bc2 0x1dce240877299eb 0x28e267bc6010dd5 0x2d0a67cc5ef0b3e) (w 0x4740074b4384f2 0x7b456c4cfb822e 0x1b745b38b7c99fb 0x1cdc67b4b6785a6))))) (q (q (q (q (w 0x12602481f099ef 0x6ea67fc1c10619 0x340636c85ef0b3e 0x340e36c85ef0dd5) (w 0x1d8a682c2391875 0x33da683c0e501de 0x2596363863312ca 0x166c684c3c30b65)) (q (w 0x2d6e0bd8b5a9a17 0x2c2a686c14702b1 0x156c3934d0f80ca 0xc3402281569a23) (w 0x2e460c38b909a27 0xe8a68ac9e50e45 0x13aa68bc33f173a 0x167c3614d1981e2))) (q (q (w 0xda41804d1b8d8e 0x347e37786a29a3b 0xbac17782d71541 0x288439a4d2189c6) (w 0x348e39d89969443 0x165a13dc27b02ad 0x10ea692c73d0972 0x11fc20d4d27894e)) (q (w 0x29ae36a8a6a9a53 0x30f22ddc5bb09c5 0x1ec09e4d2b858a 0xa441d04d2d82ea) (w 0x34c636582ee9a5f 0xe82695c3791a55 0x13ca1b3c36702c6 0x18cc2df4d33823e)))) (q (q (q (w 0x101e20384f29a6b 0x336a69bc9690761 0x57c1cf4cdb8d9a 0x34ee15b86949a73) (w 0x34f636a81ad05e1 0x42416b84d50195 0x323e3198c8e9a7f 0x170a12ac2550c89)) (q (w 0x1d044cb4d418b3e 0x2c8e3668b22932f 0x28726a1c3690739 0xb1468e4a1d867e) (w 0x19d26a3c0f11a8b 0x352e14b8d49892e 0x19d26a6c2530c89 0x197c3464d4f8526))) (q (q (w 0x354e0f382189aa3 0x33da6aac54b09bd 0x79410c4cf78d8e 0x356623f85969aaf) (w 0xc5a6adc73d1315 0x1b145244d5d8dc6 0x357e0f283129493 0xbc26b0c6d705e1)) (q (w 0x6e26b1c2d30daa 0x5041984d65849a 0x359e0d68d628663 0x1e62ff80790431) (w 0xbb26b4c33d073d 0x260a6b5c1ad05aa 0x1b841874983853e 0x35be26084ea9adb)))))) (q (q (q (q (q (w 0x11246b8c52b0865 0xdc41bb89909ae7 0x175c13181d69aeb 0x167c4234d778ba6) (w 0x27460b489d09af3 0x35ee06880d90ec5 0x1d926bec54b1445 0xca40a3476589a2)) (q (w 0x6c3b18d729aff 0x3606174870b0e12 0x1c2a0a9cd7f02a5 0x1f428e4d7f8682) (w 0x17cc6bc407d827a 0x281411c8cd09af3 0x360e38587090892 0x1eb407e8c290341))) (q (q (w 0x36163e387c30ebe 0xd0417482390e21 0xc0c01e84ea9b0f 0x13045924d8981fa) (w 0x2e2636b8b889b17 0x16ba58fcb1f09c5 0x190c3914d8d8c36 0x5dc1da4d8f8aba)) (q (w 0x364e23d86649b23 0x106a619c59f1865 0x1f744044d95888e 0x9be1378af09b2f) (w 0x1c226ccc61b19e9 0x5dc69b4d9b8c5a 0x1b541a68d6a9a6f 0x178c23b840c9b3b)))) (q (q (q (w 0x3686038813c9b3f 0x367c4234da38222 0x369e16c830e9b4b 0x147609e80810a39) (w 0x1a8a0a0c1410195 0x110433b4da98dea 0xccc4d74dab8892 0x18e42578694935f)) (q (w 0x95622f82549b5b 0x28920ddc6d90375 0x1b34647445f8dc2 0x323e36c8d1a944b) (w 0x348a4b2c73712c9 0x1b444cb4d1b8d96 0x348e36a8d6a932f 0x26025ebc54f17ad))) (q (q (w 0x1b445d949818d4a 0x348636b8d209767 0x2e5a5c8c7411721 0x1ac42f44b978d5e) (w 0x110463d45e58bca 0x2b8e2208ae28bd3 0x10ca02ec54f00b9 0x27f263dc5430a92)) (q (w 0x276443e49fd8b36 0x26bc50849d995ca 0x7fa4d7c833144e 0x205c3514ae5962a) (w 0x36be2608a269ad7 0x36c60e680550405 0x29226d9c6dd0dd5 0x115c3934a498c1e))))) (q (q (q (q (w 0x291e3248a469b6b 0x16fc534c45514d1 0x36de31989650b7a 0x36e626480e509d5) (w 0x183c6d94dbb87de 0x165c25985229b7b 0xc6418d82fe8a47 0x96c4fc85d49b7f)) (q (w 0x1c400749f984ba 0x370e1f785d29b83 0x12fc5c94dc58b36 0x18ec1ac87269b8f) (w 0x13ac01c85d89b93 0x1d8c40d83f10c96 0x1a742bc84331006 0x1c40f182189b97))) (q (q (w 0x10cc2a384de9b9b 0xc0a6e7c76319d2 0x137a6e8c0f5059a 0x36a6e9c54f14c6) (w 0x68a6eac7530ef6 0x33ac6b04dd78462 0x2d644954ceb8dae 0x7040f0893909f6)) (q (w 0x244454089830426 0xbac16a8077126e 0x37665c485110356 0x1384016845d0115) (w 0x228c1f7841a8117 0x1a4423f889d1132 0x2a040f082750c26 0xef41f083dd0c8e)))) (q (q (q (w 0x84c10e808b09c6 0x1b5c0c083a9075a 0xbac1aa835300ee 0x2e2436085110356) (w 0xee2045c51309f6 0x2d6445143ad9306 0x24b21eec899113a 0x1d2c2fc83dd0ad6)) (q (w 0xeac109821d0382 0xb541aa81ab075a 0x2e24169812b12d2 0x4ae0d582eb06a6) (w 0x1714016860504a9 0x4f2016c3e11536 0xb46ec808b0256 0xd5428884fb0a26))) (q (q (w 0x1dc0d582eb165e 0xf94271402d8dae 0x13ec0858a4e8117 0x3c0828a4e8257) (w 0x4ae01684fb0256 0xea410981df1501 0x9560078071027a 0x4ac0168a6b035a)) (q (w 0xbc416b82548757 0x293a12ac02d0dae 0x4ac09e817709f6 0x10dc29c808a87bb) (w 0x1b5c2688765028a 0x11761f285628117 0x1a3a29cc3550e95 0x113c29c856384f6)))))))) (q (q (q (q (q (q (q (w 0x1d2a29cc3b908b6 0x138c22b844d0ac6 0x25a41dc845d0a72 0x13443b2808b0286) (w 0x4ec1088071001e 0x954540898307ba 0xd541a6812b0756 0x144401686d706a6)) (q (w 0x34dc527408b8a26 0xbac0d284fb053e 0xbbc16a822d0116 0x1b5c04582eb034a) (w 0x4ae2be88b88117 0xb540d289831a6e 0x24ac36b82ef05d6 0x24aa09dc08b09f6))) (q (q (w 0x22e427d82558afa 0x82c09e43ab8116 0x3c16b81051ac2 0x158c49d410583be) (w 0x16bc23f84970c36 0x24ac1f7859b0842 0x179432e874a87bb 0x10d420683dd1272)) (q (w 0x50c0c6821108ba 0x29ac3b28d61126e 0x219c00782d709a2 0x14409c807b00e2) (w 0x13ec28889110dae 0x25a41dc851306aa 0x4141a6898306a6 0x4ec54083ab02ee)))) (q (q (q (w 0x4f2045c02d0116 0xeac0bb808b12c2 0x125448b402d805a 0x3f46ea408b8932) (w 0x19d2082c0f101ea 0x2fda09dc25904c6 0x50e3388675046a 0x1c2a1d5c5311011)) (q (w 0xe408043dd867e 0x264222ec30105fe 0x16cc2d784470c42 0x14e64ac87348933) (w 0x158e3b1880107f5 0x191e2b985791321 0x1af635486bd09c5 0x2026075815f0269))) (q (q (w 0x21aa69cc36d1a71 0x2512435c88700f6 0x36f26ecc6510caa 0x1eec0ec4dbd8e6e) (w 0x17c46194ddb8ebe 0xdb40b1839e9867 0x1d7c3dd81d69bbb 0xc4a6efc0bd105a)) (q (w 0x17cc2f14de192a6 0x1d9a6f1c59f03ca 0x1d7c3d84de58ea6 0x1ee40eb4de78342) (w 0x1b146de4de98f86 0x37ae24986749b7b 0xc0c6f6c69f0ba9 0x115622a8db49bdf))))) (q (q (q (q (w 0x1c8c39386f90ac1 0x86c01182149b6b 0x26d635d89b49be3 0x2da64448b6910f9) (w 0x51a6f9c0d71135 0x1542064c0c90a76 0x379a29dc7d7103e 0x19c26f3c2e90036)) (q (w 0x16d26fac65108ca 0x17626fbc3c305ce 0x20341f881d30cae 0x26442198a7f1af6) (w 0xfc46bd881683a7 0x8ac1ad4df987de 0x66c1744dfb844e 0x37fe05e8dd49bfb))) (q (q (w 0x38062b4856514fd 0x276a701c25d0cb1 0x1b846af4e05877e 0x2c160e08b049abf) (w 0xb14703c0f10601 0x382e3708de29c13 0x81a706c0430819 0x1342f04e0f832e)) (q (w 0x1ff41fd4e118bc6 0x102c6994e1394fe 0x385608a83129a67 0x37aa70bc1cb13f5) (w 0x3f44ed4e198c96 0x2a360e58a8c9c37 0x387639a857715e5 0x264270fc15d0269)))) (q (q (q (w 0x72c1024e218c4a 0x389619c87c69c47 0x12618780490621 0x1792713c7330609) (w 0x1a8468c4e2987d2 0x295c2df4e2b8606 0x38b639886a294af 0x3462717c15f13ad)) (q (w 0x1032609c0f11826 0xc32718c4ff0a2a 0xb4c1874e33821a 0x38de27483049c6b) (w 0x8f42d74e3996ae 0xcec3e44e3b846e 0x1ab41874e3d866a 0x72c3f889c89c7f))) (q (q (w 0x39063b188008fe3 0x390e19b833f1321 0x81a722c3c313f9 0x37940354e47832a) (w 0xfdc07e8af49bcb 0x39260b483a095eb 0x1c1a725c7ad0f85 0x38e2726c6f10a8e)) (q (w 0x26c42794e398396 0x1ad417649b18242 0x1a41034e4f8d4a 0xda471b87f09ca3) (w 0x8340f84e378396 0xb9c1d1420d8082 0x39561b48bac9ca7 0x395e6bb875f0f75)))))) (q (q (q (q (q (w 0x2ba272cc3ef15f5 0x6341034ae98396 0x188430f89909cb7 0x11e023840e9cbb) (w 0x2e9272fcbbd0f85 0x33342d64e618a96 0x3344ed4e638b66 0x399e16382e89ccb)) (q (w 0x311a734c7fd07f9 0x746354c439886 0x1d8c3fb83d29cd7 0x39be2b989da9cdb) (w 0xf0c738c54718d9 0x64c14482069ce7 0x308e61184a09ceb 0x30e427480f11aed))) (q (q (w 0xf342d94e778b36 0xfdc5ab4e798332 0x15e42194e7b839a 0x108c222858c9cfb) (w 0x27fc2c64e7f8912 0x3172740c4890782 0x317614d805f00ae 0x1c1a741c36317c9)) (q (w 0x11946184e858a9e 0x3a2603484229d0f 0x1d6a745c25f0409 0x3a3e3e18e8d8392) (w 0x396a748c2930739 0x14ac3834e5b80d2 0xce43844e938de2 0x3a5e4c88e958de6)))) (q (q (q (w 0x35d274cc6530f85 0xa3c1ce4e9b8c4a 0x19c274fc33f1d3b 0x35a2750c675046a) (w 0x20842a94d6982d2 0xcc71547dd8fba 0x19c2410c0f1006a 0x3a8e31187070882)) (q (w 0x762657c465195d 0xd8c3e3497192e2 0xe141dc4ea586d6 0x2bfe57f89549d4f) (w 0x2552754c4c11ba5 0x63c7524eab8dee 0xa44033839d040e 0x3abe0e083049d5b))) (q (q (w 0x1752758c8350279 0x1f7c1a34eb38d2e 0x15144c84eb58eba 0x2c462a68b109d6f) (w 0x3ae612f82670ba9 0xe744fd81f705d1 0x11765f7845c9d77 0x25d25f7c23d0ced)) (q (w 0x5ac69749758786 0x3af606c875a9a5f 0xd475fc03d0409 0x5945c34ec187f6) (w 0x3b1601d8dfe9d87 0x36c76080bd1add 0x10cc53f87850ffa 0x4c0cc82069d8f))))) (q (q (q (q (w 0x3b2e70984ea9d93 0x13aa766c01f040d 0x8dc3e34ecf88d2 0x81c3af825f0632) (w 0x3bc1d083a3040a 0xe8a768c12f0262 0x7fc09981a3046e 0xfdc2754ed3840a)) (q (w 0x31b276acd070ec6 0xc46b74c6d8a56 0x35be0e683f7040a 0x3b5e022827303e1) (w 0x1f6418f831b0739 0x137c6b985ac9db3 0x11a42998a7f0792 0x3542608ed109d6))) (q (q (w 0x1d6c76c86a3019e 0x3542608ed50ebe 0x3b6e2cd8d6f019e 0x27fe1e489ff09bd) (w 0x195476ec5730865 0x18bc62581f715d6 0x3b3a317ced5107a 0xc7c53f839f025e)) (q (w 0x305419b86a30a8e 0x1d7c3ad87c70de6 0x3b7e06780d50982 0x313a297c52f0d45) (w 0x130476a843307ea 0x3b862188552989f 0x18ba771c4690fad 0xa4c14482811dbe)))) (q (q (q (w 0x166c73d89ff1db6 0x33c06a82e10982 0x13ac02a8ebe8c5f 0xe6a75fcd070ec6) (w 0x76c111825f0692 0x4bc0988e75040a 0x13ac2348ec08693 0x3afc4008ed10982)) (q (w 0xe6e06780d50982 0x17a452c83eb1ae1 0xe6c61383c3144e 0x33c06a84c11d7e) (w 0x3b6e7018be49ae3 0x1f0c772cea50af2 0x1d8c3ad875f1096 0xa2433480cf01aa))) (q (q (w 0x3b6c3e14ee78502 0x1a5c39a4edb9086 0x212c2198e0313fe 0x1a7c4ff87da9dd3) (w 0x1bdc32c83211082 0x1e6c3e4813f17ca 0xe642b98ee99dd2 0x202409a8469072e)) (q (w 0x3b9c077805509d6 0xa2433480cf0982 0x1c226b8cd710502 0x80c34b85a7066e) (w 0x1edc0ed8edf0f86 0x4c4077875b0eae 0xa0414480cf01aa 0x1f0c2a38c148b4f))))))) (q (q (q (q (q (q (w 0x1bc43854edf94fe 0x3b92775c5471dcf 0x1edc1a48bc30526 0x1d5c3af884b0fc2) (w 0x3bc6838e750eb6 0x14ac2aa43498262 0x309c51383f10bd2 0x1f8623480d50982)) (q (w 0x13ac3f08aad0735 0x33c06a84c10692 0xd26170862f1ae2 0x33c06a85a71da1) (w 0x39cc21945a797ae 0x354260839b1d7e 0x3ba21cdcbd7019e 0x4d41cb83991dd6))) (q (q (w 0x3b7c3ad80551012 0xe6c14982890502 0x2f5c2d384eb08d2 0x33c06a84c10692) (w 0x39cc1fd43498c5e 0xe6e3b188010866 0x22422d3c62b0e11 0xf2426f43498692)) (q (w 0x35c61b48e388c5f 0x309c3f085e90735 0x33c06a84690ac6 0xc141cb82048737) (w 0xe6c1e781c900aa 0x3c42608d191ae2 0x1f621a4c3491122 0xe1418a431f863e)))) (q (q (q (w 0x23e448588c10dc2 0x9640ed47e1928e 0xbaa6b8c203040e 0x15cc6274edf974e) (w 0x166c73c89ff019e 0xf41014c4f8982 0x3bc02a84eb1ddb 0x1edc0988d709ddf)) (q (w 0x3bbc1cd875709d6 0x3bc606780d50982 0x1a8c18d82d11799 0x137c2d585a90e1e) (w 0x2832168c52b0a66 0x3bce26e8bcd8b56 0xc7c18c8a050e11 0xa543e3865917ca))) (q (q (w 0x15f43778173142a 0x3bcc26f831f8326 0x3afc42081fd026a 0x1f6c40187a71a0e) (w 0xb445eb80d50866 0xb840678ef10326 0x242c2b585790982 0xd24778818d1dbe)) (q (w 0xc7c09a42d1989e 0x207c42081fd0aa6 0x200c3d38d071d7e 0x15e421987d70fb6) (w 0x33c06a84c10ae6 0x2f3426f431f9de2 0x2f5c77884c1063e 0xb84778818d0fd6))))) (q (q (q (q (w 0xd2462782d10ad6 0xc7e5ea8e3885a3 0x64c12d89ff0c8d 0xc1434f82cb040a) (w 0x7246c480551dde 0x130468c831f0736 0xb4644882d101e2 0xc7e1aa87411765)) (q (w 0x15cc6ba8e3b0b4d 0xe6e40f85528693 0x264441b86f31b35 0x1c223f5c5470fae) (w 0x111c5064bcd8de6 0x313e2a784df17ab 0x68c102821f03b5 0x23026cdcd711bae))) (q (q (w 0x10ca71cc8f916e6 0x341c6748a1908ca 0x1a8a76fc4e901ca 0x173618d8be50b9a) (w 0xe6e3eb87eb0735 0xd8c37b85cd073d 0x3b446eb8bc30406 0x366c260812f112e)) (q (w 0x1d5c3db875f0f62 0x3bc06a8131019e 0x173617082d101e2 0x39f23f5c5731dbd) (w 0x1fac26f4ed18a56 0x1fae07784c11da2 0x1fac2608c4f18f1 0x35416887630b9a)))) (q (q (q (w 0x173607780f1019e 0x3afc3b18dd71ddd 0x174439a47eb8f66 0x2f0c1cb82030dee) (w 0xe72627c7b11bae 0x68c35182370e62 0x8141038ed90b9e 0x1d7c2b187b1189e)) (q (w 0x1eb476d4c4f88d2 0xa046eb83970526 0xfdc7778ec10462 0x13ac2348135189e) (w 0x1a8a627c7eb1002 0x2f941cf85cb0636 0xa245e18ea50dee 0x1cc42e786a298f3))) (q (q (w 0x31e41d08ed31db2 0x4cc3af85630f62 0x225c627cc4f00aa 0x1fac21984411d12) (w 0xb8416880d5019e 0x13042e684eb08d2 0x158a63cc4dd0a56 0xda471b83050392)) (q (w 0x13742208e89112e 0x1734275846918f2 0x31e626080d5019e 0x10ca75fc3690e69) (w 0x1fac275846918f2 0xb4406a80cf0b9a 0x31e629584c105c2 0x1d7c3db87b11b35)))))) (q (q (q (q (q (w 0xefc6274ed18eae 0x13ac23485730866 0x130406a80cf0fd6 0x10cc1df8562989f) (w 0xda471b83050392 0x130427584690ae6 0x1fac44b8c4f1da7 0xb4406a80cf0b9a)) (q (w 0x130463c84df05c2 0x31e64cf8894989f 0x315c4508ed98daa 0xb843f584330a9e) (w 0x3bba76fc52b0982 0x37b2541cd891506 0x72c18283030e66 0x1b54541ca830ac6))) (q (q (w 0x10cc2a78c571142 0x13ac234852b1dbe 0x37b626082e10fd6 0x37b474484410865) (w 0x13ac23484dd0a56 0xb8406a80cf0fd6 0x315c76c4ded8982 0x315c45086d51506)) (q (w 0x11a41e88447141a 0xb843f587f709d6 0x3b72541c4c109be 0x37b426f8a83077e) (w 0x33c3f584eb08d2 0x1fae26082e101aa 0x2a0e1018dd70409 0xb442e687eb189d)))) (q (q (q (w 0x174418242d19122 0x8cc75a45cd8a72 0x313e2b98e7c8fd7 0x15e43778ea90865) (w 0xb445374ded8ae6 0x169e19f85a685a3 0x296a73ecc3f07f5 0xb2c3e34ed98a2e)) (q (w 0x1ea43de8d9a9dbb 0xe6a76fc59d102e 0xe6e2a38991066e 0x276a5e6c3371799) (w 0xeea777c3c507d6 0x2642778c3550e82 0x1a8a779c3f5038e 0x5c7664ef5863a))) (q (q (w 0x3bde0f685e69d9b 0x3be61bf83830459 0x4c3b84efb8622 0x4c00d82068ee3) (w 0x3bfe055806a9dfb 0x60e0bc818310ad 0x19c2780c7b71ae1 0x246a235c46308d6)) (q (w 0x61466b4f038a2e 0x3c1662d887911e2 0x3bc2141c2830f85 0x8d41034f07830a) (w 0x31f61c58c7c9e13 0x19742f54f0b9062 0x3bbc6fc8da89e1b 0x34426083c3077e))))) (q (q (q (q (w 0x741e18ed09b53 0x3b461c283b49bf3 0x3c3e4798b191281 0x35c2788c5171131) (w 0x3792789c41507de 0x8cc11d82070156 0x8ee1e189ae8157 0x23c0c780ab05d1)) (q (w 0x385c1bb83710f86 0xf44217843f0ac6 0x1ddc6bd87f71b52 0xb1406880d90eb6) (w 0xb140c785c6935f 0x3c5632085c49b53 0x13a6d4c1971b51 0x12bc21d4f178122))) (q (q (w 0x3c6e401881a9e33 0x1a8a78ec3eb07de 0xa143e14f1f9036 0x11243184f21851a) (w 0x153c2a38a7e8c63 0xa0e14582829e47 0xa0c12c8de50405 0x399a145c75b0f86)) (q (w 0x30fc0ed4de58672 0x37e261fc223063a 0x3b826fcc3ef082a 0xa2c0ff442f885e) (w 0x1ef40ed428b975e 0x399e1f583ef0866 0x2f0c0ff81c30f85 0xb14174833b066a)))) (q (q (q (w 0x3c3e78789029dc3 0x23621a5c34b0641 0xfc47774c6398c6 0x3e46bd4eef877e) (w 0xefc777843309d6 0x15ec2ba80d10982 0x3c9e0bc888e9e4b 0x13ac776c0351dd9)) (q (w 0x15d42198d7b01f2 0x80a07cc4c10af6 0x3bb427580390062 0xb9c75684a09ddb) (w 0x3bbc02c8eed0842 0x1f6c4f78d7b1022 0x36426084331006 0xa440b74ead81a2))) (q (q (w 0xb9c752839d073e 0x261c4384f29831e 0x3ab4796c3bf1e57 0x129c6438cda9d5b) (w 0x60c692859710d2 0x2ccc7954f2f8e7a 0x137c2a082d11e5e 0x1104438889f0982)) (q (w 0x3ab426f87dd087a 0x15ac2b985790afa 0x22a445284c105a2 0x10cc632862e9d5b) (w 0x36406887631e57 0x15e475681971dda 0x2402756c4c10ae6 0x337a798c73d0e7e)))))))))) (q (q (q (w 0x129c6434cdf8e82 0x165c66d8f33895e 0x227c43881791e1e 0x20b44514f0f911e) (w 0x6342e285990b3e 0x3bbc6bd84eb1dda 0x1b34319843313de 0x34406c84c11142)) (q (w 0x150426f8f2d077a 0x22942608f311e1e 0x15f42b985791152 0x15e47954f0f8ad6) (w 0x65c7768d7b0ae6 0xb442608ead1e1e 0x3c3e22386769d5b 0x3c94795c9ef087e))) (q (q (w 0x3cb62ba80d91d0e 0x137c6d5cdab0fb9 0x3a1c26085751e5a 0x35960138d649e5b) (w 0x36ae743852b1b55 0x3c3e5e28f0f0865 0x19dc79ac44717ed 0x63c17383a30b12)) (q (w 0x3a1c7878d7b1dda 0x3cde2b284c10526 0x35ec1d182e71dd9 0x3cdc26f8c7b0b0e) (w 0x3cde26082931d0e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(16,62871669684270893737582734),(22,8265100717857529208985),(27,8412530502476195242009),(35,1035941177416278159),(36,74357424264358147099312296),(46,68725181653069),(49,33853944789827131569438764),(60,8523301078498788278405),(62,614085967227608350223638904977),(68,33853944789827131569438781),(69,1080973868241920017),(78,113260906021007),(85,892127819399174433753018773330912479742574596),(92,62870636590030026458628232),(100,14161494171),(124,26297272865413426663686175),(130,391843407640846340),(149,123155906297943),(157,62127776063527),(160,7748474781955536371859),(161,307043285955912527111399260236),(169,65893504545896808691417230),(193,1013398437112299536),(221,9187550532977523703905),(233,136129397790455515307314723108239717081132),(260,1040433780048076967),(262,1035925232752582793),(274,220455974060076),(285,633901768398830479986183807017),(298,123159664394271),(304,30239925592079),(306,35737819283488),(311,131957435982001),(315,7047444454062500708488),(317,8818399447380372218006),(321,1783457341564592145),(325,17115270922836599037822069738538319876),(344,7121298999746791473297),(349,77380144655278989489987729),(351,42540427909024748703890405990354649232),(360,92364815900697),(373,12617949348),(378,1153060605781254304),(390,104465886920854),(394,1107989974220185750),(399,1139534415548391605),(406,9076897086833086128283),(407,563017031214342189),(408,75564874335441879278280851),(420,2535603288355037334744369166016567),(421,52507021154371744473241575591072071706),(435,436884901674221599),(454,9076897068139576467606),(461,170159794680888893517279396277449465905196),(469,1801487135586017298),(470,9445602264933461205152),(487,247720521641435143),(494,563017029805154349),(515,9076766473647597731975),(534,69823140833611887920095368),(535,1567320846489067599),(537,224306412503116),(554,1153060606586691772),(558,1744440747103489872843257378029572),(559,1040432131183337631),(565,62129655373895),(578,33853944789827131770781740),(588,279804977871408416812245041188),(603,167681563672652),(613,14351972260597132320786),(654,614085967227608355171911016598),(657,5192910949640395834671003363180696),(663,441403896880578610),(668,60477300727830),(669,3542193746401240399948),(682,307037240588845604125068541956),(689,30830486416546749686530052),(718,213861857525859),(723,563017030409134125),(732,1049447026616762533),(733,73753219784628593227350181),(736,1062977070777794724),(739,2028384578034299038793861311807492),(742,463909798443147286),(750,1753185),(751,131404995559591),(754,1071984270166769830),(756,55531042119757),(774,75264524651116066972008600),(791,454914145604223053),(792,13429788191944442880044),(803,391854952915779628),(834,636377351706831180215142916232),(851,1130507422466949289),(862,124809335447748),(894,74357940935341591244529842),(902,68726725247036),(915,1153060608667254972),(917,463918595274473480),(919,68727060865116),(937,213856219611140),(938,14351814601070975533060),(939,216055242866692),(940,222855504085979434330626260996),(941,218254266122244),(942,213858904293420),(943,222652312633348),(944,3318039),(945,224851335888900),(946,959366236768223379),(949,3252489),(950,3318025),(951,3350793),(952,2751774725),(953,10219933115482406223945),(956,3350799),(958,9445872497404247711908),(959,3252501),(961,3318037),(962,3350805),(964,3252503),(966,1153060608666992819),(967,3350807),(968,3186971),(969,3219739),(972,3318043),(973,3350811),(978,3318049),(979,3350817),(981,3219749),(982,3252517),(983,3285285),(985,3350821),(986,3186983),(988,3252519),(990,3350823),(991,14757656497436332810258),(992,216057927548972),(993,217707194990636),(994,14499402080404399087634),(995,222105241501740),(996,224854020571180),(1000,3285297),(1002,3350833),(1003,213861052039244),(1004,14905230450026009223186),(1005,216060075294796),(1006,4575224926977527496780),(1008,623976489227750945065361915934),(1009,210467337800197694562903515161),(1011,3350845),(1013,4575080794195117875246),(1014,136901815623861),(1016,463909248888660009),(1017,3252549),(1018,3318085),(1020,3187015),(1022,3252551),(1023,3318087),(1025,222657145061452),(1026,14647120165776485146642),(1027,130300517253180),(1028,391848903789715464),(1029,15052948535398095282194),(1030,218259904036963),(1033,12684599388),(1034,3318097),(1035,224307217989731),(1036,216060880781411),(1037,222108194734179),(1038,3187055),(1040,391843405828792327),(1041,3318109),(1043,192970331111500),(1044,1153060604975915181),(1046,56631425687559),(1047,3285359),(1048,1040435979809554582),(1049,454900949786730537),(1050,9003038028203050729609),(1052,391847256133091359),(1055,391848905400533023),(1058,8560329705973257527462),(1059,8560329705973257527465),(1062,5192923329040936262423042153939113),(1063,633901773896676373164203933900),(1064,8855301951524280041616),(1077,8486263457566811160592),(1079,9298239956233342033961),(1190,563009333223923780),(1191,4612194980716322824228),(1192,463909248217432086),(1193,1071984270166614182),(1194,67077793439806),(1195,328780366661992465),(1196,67624126308374),(1197,34088551882774),(1198,47832447229983),(1199,8389361724),(1200,87421443301508),(1201,1157562001754161216),(1202,1139547611097506012),(1203,9297884160865784561694),(1204,106115691282591),(1205,60480052568134),(1206,292766963879641105),(1207,869283249036984350),(1208,30829748429675369062522886),(1209,84119082680392),(1210,454910297179234340),(1211,74357498236005668642955430),(1212,864775247537700928),(1213,8389509182),(1214,2875675),(1215,837769048171552933),(1216,16577429685),(1217,106115355779241),(1218,9445818439364976648352),(1219,10268442696),(1220,7382482995),(1221,9445872508951536042172),(1222,139104663273524),(1223,508963387641036817),(1224,3320765255823988736044),(1225,134153036538003),(1226,117657945514008),(1227,9335178524913699397813),(1228,9445872513898734166197),(1229,55529901023268),(1230,77380587606836832189685934),(1231,134153036554421),(1232,105015844151461),(1233,8781695141206178586793),(1234,855784546259771542),(1235,62129655570512),(1236,9297843613625530097688),(1237,6641553030194527731764),(1238,56631627382820),(1239,1115155692314707320811011693140570680322097158),(1240,9076766467048917483679),(1241,1040442026653720711),(1242,1153060608667254963),(1243,968374537145335958),(1244,824242854582861956),(1245,100615582834820),(1246,1040445326731427912),(1247,35738154885152),(1248,508942495712092192),(1249,97317584117820),(1250,8389492796),(1251,15905824828),(1252,35737819299878),(1253,35737819324454),(1254,486444291267928132),(1255,138555311210671),(1256,711652310518341665),(1257,201766424133708),(1258,33854018585810625662386222),(1259,35737349390367),(1260,900803498021822473),(1261,3320765255821304053764),(1262,623995533130310267332200071364),(1263,76171182140357687318487176),(1264,436895898602676292),(1265,118209782145156),(1266,139100905971886),(1267,105559626096665),(1268,1153027620096696465),(1269,623994323909329235074650570885),(1270,32989040255012),(1271,30226466255621554296102916),(1272,134152700993700),(1273,76473561146694288360972484),(1274,30239120154649),(1275,1080962874132307993),(1276,463901001477644326),(1277,34088551882790),(1278,463926291520200745),(1279,454917444139106381),(1280,1243022086067339271),(1281,9076897063191639744662),(1282,37782953708079925550268453),(1283,623996137740766995190654582939),(1284,454892702644117542),(1285,100617327853740),(1286,8389492828),(1287,76473634987712128990462130),(1288,486444289657053225),(1289,508960089911697440),(1290,8187682863),(1291,508960090381426720),(1292,360328107062009881),(1293,4169401049959085973529),(1294,563017031214440493),(1295,508942494772543496),(1296,4612235519708495314993),(1297,563000536661000252),(1298,9445872508951535780027),(1299,454914145604223049),(1300,16712114228),(1301,8855464086055177527368),(1302,1153058410315186405),(1303,1153058410315186357),(1304,130300517498972),(1305,16040583290),(1306,563003285440045109),(1307,2140029502323630850052),(1308,9187541525778134745284),(1309,1121521665970045012),(1310,10201243701),(1311,633901471333153050184327233708),(1312,247715573369208839),(1313,7121298999746992791697),(1314,454910296508121096),(1315,9445818460804647608401),(1316,1139547611433148585),(1317,9335097462319832473764),(1318,563012082607071317),(1319,14362591329),(1320,954878033391034500),(1321,508960089106333704),(1322,1098981675453816996),(1323,604186074354943536044875022504),(1324,328801260268757017),(1325,8412616116498780954676),(1326,201764276387884),(1327,277332120254906584634660798468),(1328,8412616117598292582454),(1329,563017029805252677),(1330,30239858483222),(1331,328789163828887577),(1332,995412079304810661),(1333,125906229469331),(1334,6715326459403781218327),(1335,12080291865),(1336,12080840789),(1337,9003042535651304448173),(1338,1067469673342738564),(1339,508960089106333764),(1340,68726725247027),(1341,67627213692996),(1342,141303956250688),(1343,217709342736460),(1344,106115557138606),(1345,88255274414892394825711620),(1346,16711852118),(1347,109961766772808),(1348,134152566751405),(1349,900799097895395409),(1350,3800308532600386084889),(1351,105007722922016),(1352,30240126844950),(1353,1153058410180968679),(1354,116558836539476),(1355,139103053717710),(1356,16711852129),(1357,8560320698775009263749),(1358,47833453846550),(1359,594271667546310231512334934025),(1360,108312969494662),(1361,328785314934104086),(1362,563017031214735452),(1363,454892702174330888),(1364,3726571094801937383449),(1365,75566940623001156706558099),(1366,131945757810729),(1367,62870046267194771252543621),(1368,4868332964281059952614886513688712),(1369,1294433),(1370,563017030140862524),(1371,33854018585804027250196524),(1372,116556621946973),(1373,16711360598),(1374,16711360596),(1375,9298257997024627957938),(1376,138551351550127),(1377,73753035317191154129739940),(1378,9003056068993060470893),(1379,88515048620092),(1380,8523404684932469547160),(1381,495452589698629654),(1382,1153027619626934417),(1383,35738154696735),(1384,30829748465705265861550086),(1385,9187586568372283572449),(1386,1121530463808970977),(1387,105565935476894),(1388,1121523316177813670),(1389,963857191877664901),(1390,1076465326785740958),(1391,5192923329948073421049376833667134),(1392,563009333827960868),(1393,68726255394893),(1394,3800484168587807080484),(1395,62129319755814),(1396,4169428079253633032233),(1397,60480052568102),(1398,1107994922022486151),(1399,12617949221),(1400,131957435981998),(1401,4095641104608263618604),(1402,463918594066268167),(1403,8486452634044358377606),(1404,495452588557656105),(1405,62129320009798),(1406,62129655570480),(1407,508967237945180222),(1408,9445818439364976574623),(1409,563017031214735420),(1410,9076870067985173766183),(1411,563012082606833700),(1412,138552827691132),(1413,508946894630821896),(1414,508946894631018513),(1415,9445602264932722991264),(1416,563003284902903825),(1417,250093509938992619872183500836),(1418,56631627227183),(1419,138005085388981),(1420,1139543209829392544),(1421,53198639737299335484866695),(1422,9445602263833748177041),(1423,73752592523266987989418020),(1424,103366240837765),(1425,9445872513900143747260),(1426,463918595878494230),(1427,9076843046387410083975),(1428,41211057936378048911392574108870181030),(1429,846776242996551748),(1430,124807187701924),(1431,15235195044),(1432,8892371100950437871782),(1433,360328106927792145),(1434,1085473625753428145),(1435,77380329122715877623849120),(1436,1040432131183132807),(1437,1135007721680199804),(1438,869299744128032949),(1439,9445818439364641202336),(1440,125906229543045),(1441,1108016912255041711),(1442,1107986125795221654),(1443,9335183005420965167254),(1444,1040435979809603759),(1445,1040435979809628310),(1446,100616455241791),(1447,7010587002959444566166),(1448,824254949814952086),(1449,9445602261084432236694),(1450,508966136420106257),(1451,56631627399206),(1452,463926292795432998),(1453,7121298999747663880337),(1454,9335151509363249086587),(1455,8855301943827497287845),(1456,9445872497403912102053),(1457,8855391997672062066729),(1458,9445746381770133438623),(1459,1121500773102297223),(1460,8855337958878606925848),(1461,1013408882473107508),(1462,139101174472878),(1463,98966650413108),(1464,9076870068535266418886),(1465,869295344537821334),(1466,9445818439364506919072),(1467,77380587606836832189661356),(1468,9298185943824139460677),(1469,125355601207437),(1470,1121500773102297238),(1471,136901480063140),(1472,1153058409375260853),(1473,8486403092793753395252),(1474,14647106647829904506884),(1475,508942496181780497),(1476,959366238378991749),(1477,1139511323186765957),(1478,454896551270432809),(1479,9445602261084499468448),(1480,1139534413736370321),(1481,1098999269653364805),(1482,68723839295520),(1483,1130530513351917630),(1484,604171565363247440832281976857),(1485,4169401060404647960601),(1486,68725651152941),(1487,508942496047636512),(1488,3136320334185749331972),(1489,508960089106317320),(1490,6678284360167790911561),(1491,139100905971776),(1492,609136625549358428175966994566),(1493,508960090381459488),(1494,68727060881470),(1495,31131979875570177766735876),(1496,131399223705648),(1497,1153060607593250997),(1498,74355948493304303291072553),(1499,463924642386993193),(1500,134153036587189),(1501,106115355779217),(1502,1787959290313760772),(1503,37480832969667857997201457),(1504,508963389520142377),(1505,1819489987478298665),(1506,1837530776884428881),(1507,378330957209452548),(1508,1270064574955216919),(1509,508967237811044429),(1510,68726725025851),(1511,68725651243067),(1512,2361457992901419450412),(1513,8892371093253319286929),(1514,68725651382341),(1515,68726255427661),(1516,563009333827764284),(1517,968378385771700374),(1518,508966138433806377),(1519,62127776194608),(1520,4575067281746565644332),(1521,74357830281905344559374511),(1522,7382483003),(1523,26575904844),(1524,968361341193601156),(1525,53332421550148),(1526,8412584580857035210768),(1527,508950742452011053),(1528,25993897505195122300600324),(1529,14430150728),(1530,279253416822448153),(1531,37480722248671019093557292),(1532,727939572700668332718904606726),(1533,27808430148951558582222852),(1534,15089819488501457166344),(1535,283744370790965256),(1536,15089819488502061203481),(1537,108313439215748),(1538,609123930057148844314129145864),(1539,218258762571782),(1540,34088551628819),(1541,34088551653395),(1542,9076766464300138512543),(1543,968380035039142047),(1544,4501496501875354673202),(1545,391851654649405465),(1546,68725651284027),(1547,4575211414528975290444),(1548,558497486722416716),(1549,9445602263833748308143),(1550,3691388975),(1551,68727060865084),(1552,131957436063918),(1553,33853465129440271045066768),(1554,123614952699581494068396036),(1555,3726625152843020312601),(1556,247725470047715335),(1557,130299712094288),(1558,2662705),(1559,5719941592802475300182913255194642),(1560,62127776325680),(1561,9076870067985376272585),(1562,14646962519995230396420),(1563,14647097623035846582297),(1564,56631627014151),(1565,37480832969667857997201452),(1566,279253416822431769),(1567,5963278512146756822074980332527622),(1568,35737349513248),(1569,277317913642401565425711497232),(1570,167679415926828),(1571,33852284393686771224117264),(1572,59380406231045),(1573,59380540940324),(1574,106115020210340),(1575,27381129292),(1576,1098999269787607236),(1577,6913015887),(1578,3579010654109580845060),(1579,106115557138556),(1580,1139544859096834229),(1581,139101174423733),(1582,18610672678221916912980718385530798089),(1583,59380540940356),(1584,9335151479123860635812),(1585,58035007166108944424239156),(1586,55531578957860),(1587,1139516820879220900),(1588,563005483322286121),(1589,378330957544996868),(1590,6107603012),(1591,436889300592959505),(1592,3579073716051450904620),(1593,74356870862035935812698271),(1594,74357461157846294518218887),(1595,1117015867118518345),(1596,134153036537910),(1597,1837521980522930254),(1598,105015642783903),(1599,9335151509363249086651),(1600,454903699236519941),(1601,463901000940683272),(1602,15053002578593220976646),(1603,139105066926284),(1604,1819488887765319724),(1605,116004651442244),(1606,179774043832364),(1607,9224493560170953719986),(1608,16711868500),(1609,1108003719927218247),(1610,138549069316193),(1611,108306794856456),(1612,27179884620),(1613,27203708975711765798461486),(1614,1121514517600829504),(1615,67624327634982),(1616,34088820334630),(1617,436895898267099168),(1618,132504104681649),(1619,7822068058931142991945),(1620,1108003719926571031),(1621,126447528517671),(1622,6936790978778857381961),(1623,5302198340),(1624,9297978721614351212598),(1625,53331616145476),(1626,3800484178484821090336),(1627,563005485335814217),(1628,292764215704543257),(1629,1067478469435760772),(1630,12027664488512367419431),(1631,463904850171019311),(1632,463906499438460975),(1633,463901001544548359),(1634,2089231806845254059076751080964100),(1635,56631426162767),(1636,109406776270916),(1637,9076653868811560542377),(1638,10773389459995748507652),(1639,563017030878896181),(1640,33853944789819433645621292),(1641,16321605477540953080250372),(1642,563012083211083824),(1643,1139534413736353952),(1644,76473782561672966145056988),(1645,9445872513900143747292),(1646,9445872482560639352992),(1647,76472859994753808733560985),(1648,130298906689604),(1649,508960090381090833),(1650,508963389319012425),(1651,9003056068991047344292),(1652,30225949719762040749342724),(1653,8412674663849934520452),(1654,9003038028203050729604),(1655,117110606307506),(1656,73753367372096930460377261),(1657,1153058410181042407),(1658,9003074085041173471396),(1659,1139547611433148645),(1660,1121526065091354820),(1661,100615985488004),(1662,9187519006128649724039),(1663,104465886789671),(1664,1121527164602982497),(1665,1153058410180960485),(1666,37480832969667857997201445),(1667,1842020078028251140),(1668,454917444139032612),(1669,463926292661215268),(1670,65893467769502251583946894),(1671,508946894630887441),(1672,9445872506202488479932),(1673,7010586994713040175239),(1674,77380587633871627314700462),(1675,563000535318634528),(1676,391858252256043033),(1677,9335178538107838931125),(1678,35737819299862),(1679,68726054076466),(1680,8117526774614171492486),(1681,1031427681311695017),(1682,9335137992517052792977),(1683,1085491219885859020),(1684,114903864623172),(1685,30240126787609),(1686,761195758468907153),(1687,436884902143926289),(1688,136901815607474),(1689,9076838533990616129671),(1690,76473561187228334476247204),(1691,7121289985950399848601),(1692,35738154688537),(1693,77380144848956864553558185),(1694,125906229543081),(1695,968373436022988947),(1696,9003056070092773687460),(1697,35738154885168),(1698,35737819324438),(1699,391848905400557593),(1700,508967235931734033),(1701,508967235931873297),(1702,1135039063399170237),(1703,508967236401635369),(1704,77380144848956864486310063),(1705,8560329674634894049415),(1706,563003285440184388),(1707,8560329682331811217544),(1708,1153045214430232657),(1709,9335137994716412084412),(1710,7932955736241568268438),(1711,1040432131183288470),(1712,117110136520868),(1713,125906363785380),(1714,98967322140813),(1715,125906363785385),(1716,4612122903329531928601),(1717,15053092659383337893938),(1718,1040435979809603750),(1719,3800421139084214607879),(1720,88859811120683203371794438),(1721,224307687694414),(1722,3320765255824324354092),(1723,88859848212345678522023942),(1724,1040457421293019305),(1725,224855832567814),(1726,563003285440069692),(1727,563017029805056045),(1728,309521884936805635531355602950),(1729,2535603291678992921266053890555941),(1730,16617114660564635238629881849370001412),(1731,563000534513369133),(1732,391858251249369095),(1733,463918596079820822),(1734,130298906689572),(1735,42540427933790804778689814218281549996),(1736,9445602264933595340953),(1737,131957435777167),(1738,490936345016475718),(1739,27204004159657838140555282),(1740,9003056070092773425261),(1741,48855051561269917769169213553247305732),(1742,1031430430090764457),(1743,4990047236500344315685013342699654),(1744,761196308224721031),(1745,824251651280019591),(1746,40878466961410820634091620507504132230),(1747,1107989974488637606),(1748,143617669242663352779558404100),(1749,558508482644123696),(1750,77380587593332632860598448),(1751,454914145738465353),(1752,463893304023654407),(1753,1153058410180968631),(1754,633901773675279406685503455420),(1755,5132066197616804108732484799856840),(1756,47833453633555),(1757,463918595274121235),(1758,1139547611097129129),(1759,33539064520742),(1760,761192459464155268),(1761,495452590436966473),(1762,495452590638293065),(1763,1098999269652324421),(1764,9445872508950931742893),(1765,2292159903144730675211312935616516),(1766,8560113501852780404871),(1767,20771215885574268217015515326938398724),(1768,47832447107091),(1769,563017029335531597),(1770,234200375970807812),(1771,10773348927599706152964),(1772,131956831281231),(1773,30829305680793252013326340),(1774,53330676514847),(1775,255045268767824442580340498436),(1776,74357719601440899416244374),(1777,9076870067985376010409),(1778,68723436593188),(1779,247606143699950350403966746630),(1780,17531416839961858464342022),(1781,508967237542551600),(1782,224308761387093),(1783,495452587550883862),(1784,1044931881915957381),(1785,14227513369),(1786,7584186447),(1787,3984951630217771196469),(1788,14457078639737977224672522241881292806),(1789,105565801316527),(1790,454896551270432813),(1791,234200376306352132),(1792,217709812572236),(1793,13503521126143398363185),(1794,222854899623056136557652131844),(1795,391847256133091353),(1796,391847256133115929),(1797,1071983720276615337),(1798,963883583378350217),(1799,454892702644117512),(1800,9076870068535266394247),(1801,30830929165428868883472390),(1802,9076766458802244731033),(1803,463904850171043881),(1804,508963389251854384),(1805,222855504085979446974875844612),(1806,36876037869833034429464607),(1807,139625333820366856),(1808,309519165997544756920166334510),(1809,463901001410486280),(1810,14905532195049400811564),(1811,61026586640406),(1812,1071984270166507591),(1813,3210048751038498021398),(1814,53881573204018),(1815,35737349382169),(1816,1121520016099434630),(1817,855784545655709849),(1818,1107989974220185766),(1819,463918594737496105),(1820,76169447826614099730939934),(1821,55531914371117),(1822,1842007985816510510),(1823,1108020211259728038),(1824,179771359150084),(1825,37782252628212986168188974),(1826,3800484189480675614761),(1827,238717171281231877),(1828,436884902143983641),(1829,161082346160172),(1830,68726725238869),(1831,135802303979684),(1832,328789163828871193),(1833,292763116058746912),(1834,563012082741026871),(1835,255045269358156281734655688708),(1836,508963389520404553),(1837,743134073912107033),(1838,34156176249234388490338350),(1839,17531453733450004876681220),(1840,6678284360168126455881),(1841,88255311515560969450618884),(1842,27203708975707365537005572),(1843,1825632288867770111421064421892102),(1844,14647174208971610841094),(1845,378340305340129286),(1846,30226244885681618611650564),(1847,3210084791379046744068),(1848,68725584339012),(1849,563005484866117705),(1850,454899299512557576),(1851,88859848225865822313324567),(1852,454917444138770437),(1853,463926292795170823),(1854,6612367618688432753611712451985414),(1855,436891499951816712),(1856,3726683708984293662752),(1857,7382507579),(1858,563017030879060045),(1859,7583948848),(1860,360328106927792153),(1861,283753167957860360),(1862,14646962515047495122948),(1863,143617668984422448746939432964),(1864,508942496182009897),(1865,8389492827),(1866,68726724976693),(1867,309517654139239919536151314476),(1868,1783487582295244844),(1869,309519165997544756920166375479),(1870,508942496182009901),(1871,563012080190865453),(1872,62129789599789),(1873,563017031214809165),(1874,222105711403052),(1875,9445602261084499345567),(1876,563017029469773901),(1877,62129319690299),(1878,415985334032758358281910919209),(1879,91813382119446),(1880,604183654621506695799975911574),(1881,67627347927078),(1882,4575080794195117850668),(1883,309514329703916443748513726508),(1884,56631426015279),(1885,19647332235249081842548777),(1886,1787975784867184646),(1887,67077591801911),(1888,98531217785703672605704233),(1889,508942496181723153),(1890,319784162456428548),(1891,1137460521234231970184057332236040194681405444),(1892,55528558764037),(1893,2069028635076703945660931598630918),(1894,37936372719621),(1895,47834259382294),(1896,9445602263833748177055),(1897,67792392565136890260648492674486255620),(1898,123616465476733266517180420),(1899,126455112851599),(1900,68917073563599083527512116),(1901,980482364800457493232830758956),(1902,1819484489450373164),(1903,2069053397503233977329353310126084),(1904,122116117895148140516155428),(1905,213861052022855),(1906,8194999685837718226485474987745324),(1907,68725651497020),(1908,83817668090351429750174463972108966541871640085774354),(1909,68725584339004),(1910,391858250309730311),(1911,27204041057644087159070738),(1912,9335065917328211706016),(1913,2089311044680134223620899460161575),(1914,441397847553171506),(1915,74357498236005667501957255),(1916,106115691372716),(1917,9076667379610442629270),(1918,3221561349),(1919,359351473208921209955036354238706356371460),(1920,118478493701241618152095750),(1921,1135030811424161864),(1922,9334921795537360830488),(1923,9335065917328211706009),(1924,490917101146767368),(1925,1040432130780553366),(1926,74357830277398994273820838),(1927,123314603001751481291939888),(1928,15100747848),(1929,5963243847105942717211837374693382),(1930,76473561133181838197891236),(1931,59847953106111429574983815),(1932,1085491219885859022),(1933,3763586205431351590988),(1934,30226798351064124178899015),(1935,14905518706793661481010),(1936,1783487578738401321),(1937,1783494178157273166),(1938,3210116314930593832991),(1939,123705863905310),(1940,8194806562354521216507036572041240),(1941,279804675344751561482273423364),(1942,2515298595528373285599368345681951),(1943,5132046384833003010084922567409680),(1944,1157564208629153856),(1945,1139548710609101009),(1946,37480722248671019093499948),(1947,2515298595528410179087516570132521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696052,get4 s2696052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fdc79cc33b0739 0x353c33b8733088e 0x3bb279dc2931d0e 0x200c3d38d7b1e52) (w 0x15cc79d843f0866 0x3cdc7968dab09be 0xb4426082931d0e 0x1bdc3234f2d9d5a)) (q (w 0xb9410286a3050a 0x3bb402c8039031e 0x10cc7778d7b09d6 0x15cc26089ef1b96) (w 0x3cde06880d90af2 0x3cee1dc8385111d 0x22e4433810d00f9 0x22544b78f3b0e82))) (q (q (w 0x19dc79dc27f052a 0x136479b843f088e 0x3cde2be856b09ca 0x3cdc26f8f3b1b55) (w 0x1364373889710e2 0x3cb416884c109ca 0x3cde756857d0ad6 0x14403a886f0409)) (q (w 0xc4416d800f027a 0x11413981f10dc2 0xe1418681570382 0x23e45848b3b12ce) (w 0x15f479b890b111a 0xb442728f2d0ad6 0xa2a437cead0cd2 0x1a8c310828b858e)))) (q (q (q (w 0x10cc2cd8c4b0a66 0x334c27584690ac6 0x3641e183c901f2 0x65c7768d7b01a2) (w 0x38042a94b3b8982 0x2cec26f8c650a56 0x3446bd875b104a 0x21bc0cb8eed01b2)) (q (w 0x21be16884c11d5a 0x1d7c41f8f291dc1 0x3443a9879d0eb6 0x36426082c51b12) (w 0xc0c0e585629677 0x3ec2bd8f2509d6 0x3ee06882c50982 0x171c1b886f70641))) (q (q (w 0x171e162818f05ce 0x72c70b87330bb1 0x87c04780aa9d5b 0x205c351831d068e) (w 0x171c17480ab9d5a 0x4fc21983bf087e 0x5c44d785730af2 0x35ec26082c501f6)) (q (w 0x1e5c3a987df0f3a 0x3443ab8775000e 0x72c3988d6a81f7 0x2aa18ec3030602) (w 0xba418e84e90836 0x15f40b8813f0b8e 0x14ac2a9842f0882 0x209459d80fb09be))))) (q (q (q (q (w 0x1d4c3ef879d1af6 0x1d5c3ba80070f2e 0xb146c480d901a2 0x15ac168886f0982) (w 0x319429585528157 0x137c1e48c4e81f7 0x20940cb84c101f6 0x31ec31740fb9af6)) (q (w 0x1d6c07d85691c02 0x362405580d11af6 0x130443782c501b2 0x334c78984ea8157) (w 0x1c3c22380f919d2 0x1edc171869b09ba 0x13041728eed0eae 0x3b3a07dc0d101b2))) (q (q (w 0x1d6c07c8f2319a6 0x34406c84c11dda 0x3ec26f842f8a9e 0x37b207dc4c105ca) (w 0xb9c4af45539af6 0x130426e85531dda 0x3fc27545c78156 0x1e2c234857b0c5f)) (q (w 0x13046bd80070866 0x107a387c0d101b2 0x2b9a3bac3f100b2 0x203431681cd07ee) (w 0x20ec37786a30e12 0x14ac2608f231006 0xb9c38785790a9e 0x14ac2a7842f031e)))) (q (q (q (w 0xb4407d85c709be 0xa2a07dc4c10156 0x166c62586a30c56 0x10c429984eb0ac6) (w 0x10bc3878cd3144e 0x3bb406c80d101f2 0x130407d819717ae 0x2aa07cc0ab05a2)) (q (w 0x13041628d890aa6 0x10546cd40ab81f2 0x237a07cc4eb164a 0x24f4478890118ce) (w 0x237c39e88e481f7 0x1cb43258f1e8517 0x10c63fa87b0885f 0xe42108a8307a2))) (q (q (w 0x11a423284eb0062 0xe427545538002 0x1ec41f880591506 0x42a9880313de) (w 0x1ec43dd80f88b8f 0x37e427540f9817a 0x209600e84c119a6 0xefc2e3880301f2)) (q (w 0x216a07cc4c1003a 0x165c692847f1666 0x236c07c84df0a82 0x1304472828b0a2e) (w 0x237c456887702f2 0x3bf407c8f2a8517 0x21bc6d584de90df 0x1304145886f8526)))))) (q (q (q (q (q (w 0xa2e2bc85730afa 0x26be00e80f913dd 0x180c573c6b70b79 0x222443e863319b6) (w 0xef43688f11110a 0x197c35b8d149677 0x180c259868b0b7a 0x222443e843b0c66)) (q (w 0x2cec2ab8f11110a 0x10f407c83bd0da2 0x15f42b98579135e 0xe3435885bc9677) (w 0x2444319810d0c06 0x220c49b893b1172 0x15f407c8b3b189f 0x1b441c885790ae6))) (q (q (w 0x145c4754b3b877a 0x21e447880f918cf 0x15e42b9857d1676 0x222428b89169677) (w 0x1b4407c8c4f0e7a 0x1cf447b4c4f877a 0x15f459d8c4f11e2 0x2cee1c885790ae6)) (q (w 0x11047978b331e21 0x15043ee88a5087a 0xe8c1488852989f 0x356c0ad817d0666) (w 0x21cc44288890a46 0x139426c86e7189e 0x148e26084df0a82 0x336c6e4810d168d)))) (q (q (q (w 0x220c49b893b1172 0x130426f85410a46 0x1cf44524523912a 0x15f459d8523113e) (w 0x21bc14585790ae6 0x15e42b9857d0982 0x21dc07c8b6a8517 0x3e44bc452391be)) (q (w 0x148e2918f0510f6 0xee405684750139 0x4f42cb830d02ae 0x26ac1c2810d0e82) (w 0x21dc46b88ad11b2 0x3c1444b409d91be 0x148c26f8541013a 0x15cc2be84c10516))) (q (q (w 0x1cac4a3409d8af2 0x280c48d86e101f2 0x5e409e80510a2e 0x24f446086d5021a) (w 0x239c446894311f2 0x15f42b98579013a 0x2762b580ab05a2 0x165a056c5ed0b79)) (q (w 0x60e0c18f2f095e 0x38b4145c0f51811 0x18cc4834475859a 0x1b444cc87211206) (w 0x24ec78389068a47 0x148e2918f311112 0x1cae1498efd1ba9 0x21be00e8eef0ac5))))) (q (q (q (q (w 0x2a0a4bcc0130845 0x2d1e0e48b3b806a 0x3f40e48b3b09d5 0x6e23d5c7ab0eae) (w 0xefc1fd4b3b8c82 0xa2c6128ed296d7 0x740828c0986d2 0x3bf414487c0984b)) (q (w 0x1cac32c8dd51082 0x14e416581c90386 0x313e1b48301060a 0x2f843d1816f073d) (w 0x203435186f7044a 0xa2414882fb1db6 0x6c77e82030502 0x3f439581050026))) (q (q (w 0xda41458e37189e 0x2742be84c10af2 0x2b2112c2d10156 0x8c462340ad8b3e) (w 0xb2c3d68a650506 0x36247768b471d82 0x1eac3fd886f1dde 0x200a141c01d0982)) (q (w 0x11d440d87ff16d6 0x15cc2608283000a 0x3c82141c4e90af2 0x2d1c76082cb0f5a) (w 0x3bbc395c7fb1b12 0x7426087ab10de 0x200c31386728f47 0x206c40687c31e42)))) (q (q (q (w 0x11d40e1873306e2 0xa0c3d18dd10516 0xa0e2bc85730982 0x236c3d1c44112f1) (w 0x21dc28b87dd020a 0x1f22437c70111be 0x205c5e487e70696 0x1cb421786a30f32)) (q (w 0x148a1a5c671051a 0xbf417d834b162e 0x3bf4101827f0386 0x112422080130036) (w 0x1b443ee8105174e 0x8942be84eb10de 0x15e42b982d10156 0x1c0404e84df0a82))) (q (q (w 0x1a8a1a5c4c103ea 0x206437b87998596 0xa343fd87ff0f8e 0x477e83fb14ca) (w 0x1eac395856290df 0x1e8c6ea472b90de 0x14e23d1c7750fba 0x1bb432c86a305f2)) (q (w 0x1ffc29188191092 0x80c13f8a650ff6 0x4c00d8efd07f6 0x8c43e145238002) (w 0x3b0416587ad14ca 0x1fec6c48eed168e 0x1cac29187ab0ac6 0x15042bc85730f46))))))) (q (q (q (q (q (q (w 0xd2c27484c109be 0x2ac380809d044a 0x902291c1f505a2 0xfec21181fb03f2) (w 0x1f9c3e487ff068a 0x206c22584490882 0x1f7418e81c306e2 0x2fc6e8828b08ea)) (q (w 0x2ac1128523000a 0x27426f85790ae6 0xd2c27484c10e02 0x36ac472424183ea) (w 0x2ccc6e881fb0306 0x11fc46d87a30846 0x26ac3a085970a2e 0x90446f887711b2))) (q (q (w 0x15f426084df0a82 0x89416880ab013a 0x7d42bc85730e02 0xa0c08284ea8307) (w 0x2742608183003a 0x7d438082250156 0x2bd43b88dd48307 0x2ac0c181cb1ba2)) (q (w 0x7d4380809d05a2 0x37443b880da8307 0x60e2b581828483 0x3bd2141c01d1ba9) (w 0xbe4351431d8596 0xd2e11c81a2868b 0x1674351831b0f7d 0x3bac1a587a90f5e)))) (q (q (q (w 0xb444d785331d26 0x3bb4002801d013a 0x13040fa80ab0aa6 0x1a8c20a8ede8897) (w 0x209405e80bf09d6 0x7d405582d10982 0x16743514523803a 0x373c1e880bf0fde)) (q (w 0x13044d785330a46 0x7d404e82d10156 0x334a1e8c44b003a 0xf447678523817a) (w 0x7d4168801d0896 0xc454143d18982 0xf42225c4eb0072 0x13740fa809d17aa))) (q (q (w 0x11a422543d18afa 0x1dec3c087d70f5e 0x112e002800101b6 0x11a47098f1d1a3d) (w 0x148c6ea84eb017e 0x1d84234862e8aa7 0x35c43db87bb0fb6 0x154c00180130036)) (q (w 0x1b8450140038896 0x15f40014553821a 0xf4426f852b0a9e 0xb4405584c1013a) (w 0x8f431643d183ea 0x1cae4b7813c8c5f 0x11d23b0c7631bd9 0x10cc53f8763101a))))) (q (q (q (q (w 0x13042b985790b8e 0x741e881f50156 0x2234781893c8b8f 0x171c1df8447141a) (w 0x15ac0c181f505a2 0xa3470145c789ba 0xbe477e86470e6a 0x11d43518dd50596)) (q (w 0x20340e481c31092 0x3c8c3c282411006 0x13046f686ef0a9e 0x7d429582d10156) (w 0x137c0c188a90483 0x15e426083d10b8e 0x11d6379879887a3 0x1e1459280bd01b5))) (q (q (w 0x171e00e843313de 0x3bb46b787af1bad 0x130406d8dd50f02 0x1e060fa82d10156) (w 0x25bc441817f10e5 0x1eae3a48b3e8f33 0x1efe44a87af914a 0x2a04447810d169d)) (q (w 0x2eb41af8895133e 0x228436a889f0f7e 0x1efe44b879910e2 0x14446d8b83083d) (w 0x22b4086813d0a2e 0x237c43b88d71356 0x1bbc75489af0f7e 0xb442be85730af2)))) (q (q (q (w 0xf442e481f50156 0x1dc43b047bf8ad6 0x1efc0e58dd115ea 0x2c9448d47bf87a2) (w 0x14409e851701be 0x2bd43a987a91506 0x259c0e58dd10ee2 0x274446893d0afa)) (q (w 0x13041e8856b0f7e 0x60c0fa82d10156 0x60e67f8202813b 0x3b021e8c11d0619) (w 0x1f043fc87bf838e 0x1ac27587690ece 0x3bb40ff82070a46 0x13ac3df82048ecf))) (q (q (w 0x36c00280bd00d6 0x1fe43ae876d0f06 0x1d9c0d187a90f62 0x1c440b5833f0732) (w 0x3e421f84470b1a 0x15b405582d1135e 0x152c60a85650ad2 0x355400e809d03ea)) (q (w 0x72414140f98982 0x26420d1c28b060a 0xa0e60a83dd1d52 0xcfc103834b0e21) (w 0x26443d68bc3082a 0x15a4700880313de 0x1c4220acc150aca 0x10fc223858d072a)))))) (q (q (q (q (q (w 0x13ac0d18365082a 0x355400e80f9020a 0xb4405584c10a96 0x19da07cc09d03ea) (w 0x360c0ff41a38526 0x3a94148833f143a 0x25ec035836b06c6 0x1a8c2e785cb1506)) (q (w 0x37fc05f84eb164a 0x15e4401844b0f02 0x1bbc754857d0006 0x1ecc26080ab0ae6) (w 0x2741688ded0ede 0xa4c1cd400383ea 0xc77e82810512 0x2ac26089af09be))) (q (q (w 0x15cc2be80f905a2 0x2743778ea90af2 0x90426f400383ea 0x15e40018c251c6e) (w 0x2740fa80ab0982 0x3e6033816e8007 0x892120c3650f8d 0x7d404e80030ad6)) (q (w 0x81401884ea8007 0x8967798ae4813b 0x13ac2348e131322 0x16ac3158eed1bfe) (w 0x3bac38587110de6 0x2f5c0fa82d10156 0x130426f83cd144e 0x2fc6ea43958006)))) (q (q (q (w 0x16ac2d28eed0d46 0x1a8a1cdc5331d26 0x1e142d280db017e 0xf343778ded141a) (w 0xb4405584c109be 0x2fe220ac00303ea 0x97c4bd444b853a 0x28540ff871184c6)) (q (w 0x19c22587678dde 0x2c0c3158a051ae2 0x19da225c6ef17b2 0x108a20bc205082e) (w 0x105c0fe866f8cde 0xc6461f87350cb2 0x16d40c983430446 0x166c709844b0e0a))) (q (q (w 0x2f405f84eb0d46 0x200c42486ef000a 0x39e42cd8d7083fb 0x36c00080130036) (w 0x1f9c3ea81fd0447 0x15e46f687bd0f0a 0xc2a7852b0982 0x13740fa82d10156)) (q (w 0x8943e341fd882a 0x1c0c31586a3059e 0x3042112c59b0b5e 0x34bc03543438e06) (w 0x71c575820504ce 0x36c76387c9000a 0x1dac3bf8bc3067e 0x289c60a83cd072a))))) (q (q (q (q (w 0x355470084331006 0x13042b485650a96 0xc5eb82d10156 0x71404e406b83ea) (w 0x1f5c3ae8bc308d2 0x36c6ea877b0f06 0x1bbc6088a0c813b 0xcfc1cd809d017e)) (q (w 0x137c60a8395079a 0x2f5c05582d10982 0x16b21cac1f50006 0xe6e2cd8225140a) (w 0x7fc1ce825f1ccd 0x1dfc3dc8222882f 0x200c1128e128447 0x390c3844225800a))) (q (q (w 0x89427580c50686 0x3b2a112c6ef0ece 0x1cd416780c515e6 0x64c2d48ea50d46) (w 0x1bbc26083c3044a 0xc5eb85791006 0x105a112c0050a56 0x187438286471dca)) (q (w 0x21242da87670c56 0x14ac2bc8e131006 0x81407c83a0859f 0xcdc4c88bc304c6) (w 0x28147528bd90e6a 0xe6c70982cf0326 0x89405e80bf09d6 0x15f403584c1000a)))) (q (q (q (w 0x2f5c2bc88030dde 0x1e9c1ca852b0006 0x7d40fe82d11bda 0x14ac2bc8a7f0446) (w 0x2f5c16880ab072a 0x1ae0fa81fd0006 0x35d207cc5731c25 0x11a470983c318d2)) (q (w 0x374414584eb0396 0x2f5c260800501ea 0x7f6295800300d6 0x7f42608eed0ec1) (w 0x88e00183cd082a 0xf3420a81fd0ec1 0x11a41a442258006 0x724275869b060a))) (q (q (w 0x16a411280fd1b12 0x1ac5eb84c10446 0x20e477442238006 0x1ac5eb84c11aea) (w 0x5c405442258006 0x1f1c62387a5059f 0x1e74167829c8687 0x2f243cb87910fa2)) (q (w 0x13ac17e83430642 0x11a4232846f0af6 0x3b243b881c3044a 0x166c6ea80130032) (w 0x18ac30e87050d3e 0x16d42d98eed0e06 0x14ac2a582d10156 0x88c20a81fd03ea)))))))) (q (q (q (q (q (q (q (w 0xb3e001806b0982 0x36c2758ee30ef5 0x7f4167801b020a 0x2ac26084150a56) (w 0x1ac5eb81f505a2 0x30bc3e042cf8006 0xe7c0b7879f0f26 0x89423484eb05fa)) (q (w 0x3b243b882810522 0x1a7c2cd8dd5107e 0xb4405585b31dda 0x7d4295854b059e) (w 0x1ac260822303fa 0xc30e862b0e06 0x272112c4150e0a 0x89400d8a050596))) (q (q (w 0x2f5c05582d10c56 0x7f40fa852b059e 0xc03584c1082a 0xcdc19f809c80d7) (w 0x88c0358bd91892 0x130420a852b03fa 0x2f5c0fa80ab05a2 0x81a035c2cf0006)) (q (w 0x2c4c11f849b1dfe 0x23c0c98c4b0932 0x1bdc57581c71de6 0x166c0b886a30e5a) (w 0x1dac3bc87a7101e 0x29fc21987d71c26 0x11a42b5857d0ae6 0x1405f80bd09d6)))) (q (q (q (w 0xf340fa82d10982 0x27600183c90786 0x23e4584810d0fc1 0x21da0b8cf05111a) (w 0x154a0b8c1711db2 0x23a445889050da2 0x5c446c887b1216 0x3bb473d818d01f6)) (q (w 0x15cc2bc8a7f0eb6 0xf2404e856b0afa 0xb4405584e5079a 0x1ac00185a303ea) (w 0x27626084df0982 0x13ac0e5846901f1 0x130400280f51ba2 0x64c1bb864681f3))) (q (q (w 0x72477682cb060a 0x29fc3ad80fd1b12 0xf2407c85730af2 0x27451384df079a) (w 0x3b5a04ec0030982 0x1f8471c81570b92 0x23e4460810d070a 0x3e63cc8f05111a)) (q (w 0x239c46b8cdf1159 0x1e6407c88df10ee 0x4340bc8eb081f3 0x22c436880fb85a6) (w 0x21ec48588e91202 0x15ac2be80f911b2 0x168c0fa80ab05a2 0x22a207cc06b0006))))) (q (q (q (q (w 0x15ac44f417180d6 0x15040b8831f03fb 0x7e46324223813a 0x108c3d18dd10fba) (w 0x145c23f88db14b6 0x21dc47387410b2e 0x2ac3cc822311be 0x150403585a305a2)) (q (w 0xc07c809d0a56 0x7d42bc857d0ad6 0xb44438409d912e 0x289c4c340f983ea) (w 0x3e42b580030982 0x6344f8889481f3 0xc36887dd18ca 0x3e4295856b00d6))) (q (q (w 0x2ac44981710af2 0x386c60440f983ea 0x15cc00183cd0792 0x2741b4828b0af2) (w 0x6c632417181f2 0x137c62787dd020a 0xda471b828b02e2 0x15ac07c85730af2)) (q (w 0xb4405584c1013a 0xe035800303ea 0x1ae44b817b10a9 0x2d9204ec2c51b11) (w 0x2ae3a482b716ea 0x6b430286d519cd 0x227c0bf888e81f3 0x6a431b85be82e3)))) (q (q (q (w 0x18dc2e041f98c0a 0x260a111c6050352 0x5dc4474225869e 0x367437d8d8e847f) (w 0xa7c4148983133a 0x1b441aa8ef1130a 0xed41bf8982859f 0x260c5c742d18776)) (q (w 0xd0e168834f16da 0x42c04c815302ad 0x235c06b88788133 0xe562f98d408217) (w 0x1f1a1cdc5cf03b1 0x3a1e6c3350676 0x35c46f4415822e 0x59442a44179106))) (q (q (w 0x181431985c08897 0x126e1f884ea88df 0x10b22a9c9f71111 0x126a1ffc4a507fe) (w 0x3c9c44f442d81fa 0x5d60ba88548937 0x130468c44a5911e 0x225468c88708af7)) (q (w 0x1c1628e88ce8e07 0xe523b0c337073d 0x2ba3b3c6d5035a 0xabc1164769812a) (w 0x5fc457476b8546 0xe6e1cd86a28edb 0x3a9a3b7c59b1aed 0x3642914225844a)))))) (q (q (q (q (q (w 0x1de612587268a47 0x1e0646f8d67126d 0x12ce25986110d25 0x357a3c1c33b1bf9) (w 0x193c33a479185b6 0x1e5e1698d5e8f27 0xd961b282870741 0x17fc6af86bf108d)) (q (w 0x1ec600188908f47 0x1b9c27285830a41 0x1374595452189b2 0x18745818aa50666) (w 0x359c05588851112 0x220c43c88730f32 0x1f462ff88468f7f 0xe143eac1e51ad9))) (q (q (w 0x2254169888f1146 0x33c2608ded1daa 0x1ec437787bf01aa 0x37b23dfc57d0a42) (w 0x1efc44b47e19a0e 0xd2469e88a08f7f 0xf4161869f060a 0x33c06a87631b12)) (q (w 0x130443880f11a32 0x15e43df8ded0f62 0xd2644986ef1d52 0x5c444f8cd71151) (w 0x1db447847bf912e 0xb3e3a082ce8edb 0x14842be83490f7d 0xf460f183d08693)))) (q (q (q (w 0x29c2112c22505a1 0xddc1cd42d18692 0xd2618083030e62 0x1b441aa8b171331) (w 0x279463e89a48737 0x1efe3b5821a8a43 0x8963a0817f0449 0x6940d589b91df5)) (q (w 0x1f9e16982eb1302 0x227c450861d0f5d 0x359c3f383330e12 0x15ac2be896f1b46) (w 0x258445c47af8dde 0x258439547058e0a 0x6ac0d28d37041e 0x11d2395c88f05d6))) (q (q (w 0x35d43238bad1036 0x2ac452861d0c4a 0x1c2412b888f113e 0x130439583331502) (w 0x1bbc754880312de 0x1ebc44a85790ae6 0x22a2395c56b0afa 0xbac0d58705059e)) (q (w 0xc37384e509b2 0x1cac2b5857d12de 0xb443d8872b18ae 0x79410642d1912e) (w 0x38cc1d8813d03ba 0x224a106c385021a 0xaac4b442d185a2 0x1cae6c883bb0e0b))))) (q (q (q (q (w 0xd5c1a7898316c9 0x86c30281be8f5f 0x443b147e78426 0x20e64f28a54904b) (w 0x196426f828f1b55 0x1f044258ded0796 0x1edc3de87db0eae 0x98c165803d03b2)) (q (w 0x14e418083050ba2 0x15cc2b584c109d6 0xc1b4828b0af2 0xf14009841e8797) (w 0x21be1e28e04907f 0x267c5448cfb0a41 0x1d8a290c6d11716 0x1f62473c0cf01aa))) (q (q (w 0x28342d286a3017e 0x7426e89ef182a 0x228a3ecc8030dde 0x2cbc3e8c8990fa2) (w 0x35476a800f0356 0xfa42608871019e 0x13042758ded0f62 0x258644a811d022e)) (q (w 0x25841f888e710e1 0x258626084eb1bda 0x16cc2d6801b1999 0x259e44288870b36) (w 0x259c47383f71145 0x15cc00184c10fb2 0x1ecc3778ea90af2 0x1e5c6b382d11bda)))) (q (q (q (w 0x258426084eb0f62 0x239c443496f912a 0x1e5c4b78b2507e2 0x37b43d88961112a) (w 0x17924b0c4c109d6 0x7942ff830f1466 0x239c1fb88bd0dc2 0x37b437783e91166)) (q (w 0x15f445784c109d6 0x25bc1f888e692df 0x258443988af05a6 0x13ac2be87b11bda) (w 0x10544d249618982 0x148444643d187a2 0x2e2c454452185a6 0x45c3cb88a292df))) (q (q (w 0x239c76a802f001e 0x25be4b780cf0982 0x27fc2cc859b0fa1 0x228406a896f0866) (w 0x15e42b984c10a42 0x15f44478d6707d2 0x148629088728fa3 0x4cc11b82310745)) (q (w 0x11046328423033e 0x1d4c26f84330f52 0xfc477788a111ce 0x13043e880cf01aa) (w 0x359c2bc85730006 0xb443d8857d0a42 0x13042758961112a 0x25863d989668fa3))))))) (q (q (q (q (q (q (w 0xc2608ded0fb2 0xb4475485790ae6 0x3543f049678dde 0x1e5c6b389670fc3) (w 0x1ec444a87d101be 0x37b41e1896092cf 0x259c3f08003110a 0x1f4406f87971ace)) (q (w 0x1f123f0c7b1112a 0x1cb4351839f0636 0x25ac2cd87b70e66 0x4bc45088a31cee) (w 0x39427480030982 0x359c3cb87e10a42 0xb443e880df112a 0x1c0a290c57d0f62))) (q (q (w 0xf2c27482f70982 0x1cd2290c2d10a42 0x3a9431687038ca6 0xf741418a0d0786) (w 0x20ec26084dd0fb2 0xa0e3778ea91006 0x244a3e2cc6711e1 0x39f23e8c7810a2e)) (q (w 0xfea3ecc005017e 0x36c000801b135a 0x1f146b387d10fb2 0x28cc2f547d1825a) (w 0x228c37081e5061e 0xb4c05f86a30b32 0x228c4dc87968fb3 0x368c3ec80db0022)))) (q (q (q (w 0xfa43e88b25112a 0x1f6c3fd86ef09d6 0x126c2b9812d0af2 0x3fa3e8c56b0afa) (w 0xa0c3e880bd1402 0x15cc2be87b10982 0x1e143778ea90af2 0x14840968ded0f1e)) (q (w 0x43444740ff85a2 0x1f4603b800e8507 0x14409e82831129 0x1f7422089870846) (w 0xc420f47d98936 0x1f623f0c3f109d6 0x15cc2be856b09ba 0x1f6607f85210af2))) (q (q (w 0x50c45280f91141 0x13ac35184130e5a 0x1dec06d80bd017e 0x200c3eb85c71036) (w 0x15e42b983bf0786 0x3fc290812d0f62 0x1f6426f801d077a 0x3c4428e40bf8982)) (q (w 0x126c05f87c50506 0x15ac37384e509b2 0x2fe3d885210afa 0x255207ccc7d1c65) (w 0x41207fcdc30d2e 0xf2c2748987107e 0xb442b58521017e 0x4162208422817f))))) (q (q (q (q (w 0x224a141c78111e1 0x2bc46f140bf817e 0x22fa168c6e11af2 0x84c2fc827f1b56) (w 0x22ec632818d0432 0x43445e81e51af2 0x108c1f48051027a 0x37b422084eb164a)) (q (w 0x35ec38785230936 0x15ac05f84c10fc2 0x84e09685730afa 0x17921e5ca3d017d) (w 0x84c44a44138cfa 0x84e26084df0796 0x126c09e45219e22 0x22e4040810d0a47))) (q (q (w 0x15f42b585211222 0xb643df45218426 0x7943d18d5f084e 0x380c1ce45c78c22) (w 0x14841e5470f8e6a 0x14843e2810a8a43 0x15ac05f82e10426 0x1cf425385968217)) (q (w 0xc08588908427 0x1d2439e890a8217 0x1cb626e810a8a43 0xe723bdc57d111d) (w 0x16940e94781942a 0x3aa41068a0d11f6 0xcf41a083390d46 0x1bbc4af833305c6)))) (q (q (q (w 0x3e20e9c0bf0982 0x2294111846f0416 0x3e61de88a91142 0x20b443482d110d5) (w 0x3e43348dcb092e 0x3bbc02884eb0842 0x3442918d7b1a5a 0x2d4409680bf0982)) (q (w 0xefc1e28179021a 0x15ac1df84330786 0x5e428b81d30afa 0x15cc2bc810b0e5a) (w 0x227c2be888f1e22 0x19ca07cc8950ad6 0x3e451e410b8ca6 0xe2c13d40f9817e))) (q (q (w 0x5e642385e315e2 0x3e600180f91121 0x181431986cd15cd 0x6fc10a41d399b6) (w 0x1cfc1d9420b9be2 0x88e5b682be841b 0x1a8c40b8df71bf9 0x1cc41b887c11ae6)) (q (w 0xc043db87bd04be 0x13a41f783490606 0x9ee2bc82c50982 0x10cc15fc4410835) (w 0x20fc07a876310de 0x274001827b09d6 0x15cc05f80f90982 0x173c1fd40f58af2)))))) (q (q (q (q (q (w 0x1eec39887ff0d46 0x13a41a483030602 0x3d4788427b8af2 0x20429143498796) (w 0x15ec275888301be 0x15ac07a891104f6 0x130404e82c50006 0xd2407c80bf12ba)) (q (w 0x3c4424d851c8103 0x9ec27580df14e2 0x15ac2b9857910de 0xc37384e509b2) (w 0x137c4ae82c505c2 0x130404080d1013a 0xe3d880bf01f2 0x2062fe8d9f0bcd))) (q (q (w 0x229a05fcaf10bc5 0x45c44740f58006 0x9ee13c8af081f3 0x168436180c7001d) (w 0x2a2477d838c8693 0x6ac4dd43cb85a6 0x8f45e8444196fe 0x14542b588b888df)) (q (w 0x22ec45e8d0b1166 0x6346b3849b8afa 0x109c206451d96fe 0x86c2f287391592) (w 0x136428e85fd1702 0x17f424d451d89ca 0x2d0c28e803f0436 0x2afc19189e51342)))) (q (q (q (w 0x1b741c8830b18fa 0xb4c54482ef1ace 0x11045bf818d0d96 0x1a9c1a4430b81ea) (w 0x2d9c18781dd03ca 0x2dfc17781ab0616 0x1b2c36e82d31ace 0x1b2c36e83cb01ea)) (q (w 0x279455f430b81ea 0x3be4665434985de 0xb4c6988a891502 0x3d444b86cb0dba) (w 0x383410d430b8616 0x11dc11682af0b8e 0x254c423827915e2 0xb6435f830d0bfa))) (q (q (w 0x224a220c6dd0626 0x17f4549430b8616 0x14760d48a4a8937 0x165a291c65d0bc5) (w 0x197c34845a188a2 0x1a9e39e8cda8b8f 0x354a396ca4b0459 0x2cb439647a38bfe)) (q (w 0x87413589e51a46 0x146407a472d8432 0x1dc6e047b183fa 0x1f1653a85be8f7f) (w 0x178a3ecc51903f9 0x6b439647e18c92 0x307c4a2472d8f7e 0x347c4a547bf928e))))) (q (q (q (q (w 0x246a40bc59b15f6 0x166c40b83ef1a3e 0xbc419982c30f7e 0x13043a187bf85d6) (w 0x13043df48178d96 0x1b2c40b8a2f0c1e 0x381a3dfc8a101ea 0x241c444881786d2)) (q (w 0x223440b8962907f 0xccc161883f183e 0x225436582eb05e2 0x2b542c187b10616) (w 0x1b2c2fe8a930e8e 0x1efe45080f50f7e 0x147a40bc60f15a5 0x1ec427284d90f7e))) (q (q (w 0x21a635a82f08f7f 0x1efe07a86cb0f7e 0x21ae47c894f11ed 0x25124b0cd0b110d) (w 0x25840788d8b160e 0x285408549638786 0xf0c4cd883e92cf 0x2a4c3a383c3160e)) (q (w 0x3d436589630bfa 0x187c2da483f8f62 0x239c1f585730866 0xf0c260842d1a32) (w 0x21ac41f888d1296 0x1efc0c687b10616 0x2c1c26e8ae0907f 0x20fc48d89171456)))) (q (q (q (w 0x205c45087bf031a 0x23d241fc0f50d96 0x362c451486b9a16 0x21ac4b0896381e2) (w 0x362a435c6d9031a 0x21ac44c496181e2 0x20fc3df87b10616 0x139428f88a101ea)) (q (w 0x228a3dfc7b109b2 0x20fe36587390936 0x3464435c7b110e1 0x3d4260883f07de) (w 0x139426c88950a3e 0x22643df87b10616 0x115c40b86448617 0x170c2df86b504a6))) (q (q (w 0x1b2c59782f105d6 0x370a3dfc1ad0c12 0x1ce43df48178c96 0x6b44348a2f0a3e) (w 0x139426c830b0c12 0x14543d880f50d96 0x1cc3d1430b81ea 0x1e8e12b822c80e7)) (q (w 0xbbc17582d512fd 0xc2e18581fc8f63 0x1752215c42b0d09 0x3882327c64f03a2) (w 0xc2c44946858c46 0x2d9412583ba8617 0x240df47bf82fe 0x25be1318734907f))))))))) (q (q (q (q (q (q (q (q (w 0x19ca4bcc13b1bb5 0x107a233c67708ce 0x10b4473843307d6 0xf8c4ee497f8982) (w 0x261e23f8cc8930b 0x1cb653586050e59 0x155e2ab855d0875 0x1e024cdcdf1001d)) (q (w 0x29ec581478186d6 0x42a4d0c61d0786 0x2ec42f1410b850e 0x11060f284409357) (w 0x2024d7c3f113b5 0x2bb4007408183ca 0x276e13581f29373 0x27be32583ef1595))) (q (q (w 0x27c62a785471321 0x369a4fbc16719c5 0xc5a1d2c983074a 0x12b434a4a018716) (w 0x20636e8080895b 0x36ca501c51910e1 0xc4a515c6090d8e 0x15ac4804a33820e)) (q (w 0x29ae501889e94b7 0x79442384270435 0x29ee28a889e94eb 0x21ae18580d710d5) (w 0xed2552c56b14d5 0x14544754ac982e2 0x27fc3ee4ad391e2 0x27fe0b58b868fbb)))) (q (q (q (w 0x902570ce4b0341 0x25a41d6424186c2 0x5dc3958357069e 0xb64291822c86c3) (w 0x1b8463e83170d7e 0x1a9c799884c875b 0x2b966a28896909b 0x37a2573c0d71549)) (q (w 0x1c141da4af5851e 0x1c160bf87af0776 0x26723d7c1951b51 0x2c0e1dd83b504da) (w 0x2c2649c8d03126d 0x2c5e4518d031141 0x1bac54986dd11e9 0x2cae24a8b329527))) (q (q (w 0x224a596c06714a5 0x15ac46f4b3f86aa 0xbd42c88bb2968f 0x18345174b4f86aa) (w 0x145451788de8c1b 0x2f0449b4b518bf6 0x28bc30686071276 0x136446f88f11272)) (q (w 0x1cec5a8812d09ca 0x29ba303c0d70a2a 0xc7c537460d85ea 0x183639d860d0b22) (w 0x139426c86070a3e 0x2d3c4674607825a 0x35c39d86071186 0x2d4662d88de8c0f))))) (q (q (q (q (w 0x2d425b5cc5b1125 0x15ac06b86070c1a 0x2602303caa510d6 0x2b9c303889306aa) (w 0x93405a4607912e 0x2a963628db68c1b 0x3d2573c17f1155 0x5dc76840f58c0e)) (q (w 0x16f459d85c28c0f 0x6dc2e14b3b8d9a 0x128c34a4b5187b2 0x1be465283d50876) (w 0x1b3469a44a38b7a 0x2e2e16c8d6c970f 0x128a5c7c9830435 0x1b345918a250d6e))) (q (q (w 0x6bc1ca44a38c66 0x4345a9439587b2 0x2fc2f343d982ee 0x128e30184a2817f) (w 0x20a301c6390875 0x89445d4b53807e 0x7741054bb1926e 0x1a3432e8b6c8417)) (q (w 0x2f565128ca49783 0x8b21eac3d513e5 0x2f8c39389f38c76 0x2f6639286b70df6) (w 0x1a325fcc6e11bc1 0x145444c4c0984d6 0x309632f868a9823 0x1a52604c2751811)))) (q (q (q (w 0x295c2df84290486 0x1792214c6011472 0x8b2617c6490382 0x30fe35b86fb17c6) (w 0xf32627c5ed19e9 0x200c7524c5b8ebe 0x1c8435b8a5698cf 0x33262218bf698d3)) (q (w 0x213a665c0550269 0x2802666c72108a2 0xf8c59d4a0183d2 0x19043bc8a4a99a7) (w 0x7f428c8a708ef3 0x294e02c8a5299bf 0xba2671c2870799 0x3a0c7794ce7831e))) (q (q (w 0x1b845004ce98ae6 0x33d602c82049403 0x2e22601c0291805 0x1b7c6194b8985a6) (w 0x33fe1698b409867 0xffa685c73d1b59 0x1b545a843ff80fe 0x2f8e3708be296a3)) (q (w 0x2624d8c6e31361 0x5dc3954099801a 0x21a635288688e57 0x2a9253ac5ff14e9) (w 0x7444fc4aa58c02 0x2d3e3a08b4e93f3 0x10a268ac37117c9 0x2e846e744298d8e)))))) (q (q (q (q (q (w 0x26621c80989a33 0x1c12055c17f0155 0x2bb467e47058e82 0x33dc3588aa49a3f) (w 0x68c20c82068d63 0x28e42e1861b031a 0x19d220cc293077a 0x31f41874aa59992)) (q (w 0x1c9c37d89f29993 0x1b840bc49f38e4a 0x1aec18b417983ca 0x192c2b14d238d5e) (w 0x19744f245638ca2 0xf8c25784550d16 0x167c62785bd036e 0x18cc39e86d10bda))) (q (q (w 0x34be0b488708d17 0x10644bf848b1d11 0x1b441a88bb88833 0x228c5928c1092ff) (w 0x37c1168adb08be 0xf2c4bf8a89037a 0x139436e82d316fe 0x337c36281fd0982)) (q (w 0x349442a4d31912a 0x150469ac15b02ca 0x3c407a8daf026a 0x350616587c29a7b) (w 0x34f60348d3d1141 0x15cc219848b184d 0x22942bc842d11ce 0x21c469e84c11142)))) (q (q (q (w 0x146444885151132 0x34c60fe85191a62 0x37c58b89ef1149 0x1b7460883cb19ee) (w 0x168c3628739112a 0x22942b98418962f 0x228c345859f0bde 0x145444c8069164a)) (q (w 0x1b1426084d901e2 0x2c5c448887101ea 0x14646988cdf03fa 0x3acc4aa40f583fa) (w 0x21ac07a88a68833 0x1a2e4f287b081eb 0x3d2212c42514a1 0x1abc29140f58006))) (q (q (w 0x313c1258a5694a3 0x1b44345424b8b3e 0x1b444f28b768d17 0x1adc3548724962f) (w 0x337e13c82d096ef 0x76a67bc0f51135 0x18cc2144d318066 0x227a214c59f0e6e)) (q (w 0x92c6ad4d3d8a16 0x2f0a6a9c5ed0c66 0x7a41164d55866a 0x35be28488fa9ad7) (w 0x3a941cf8ce30741 0x35ce28488da99c7 0x1d5c3da81951ae1 0x22620cac79f0f3a))))) (q (q (q (q (w 0x360e44f8d778a12 0x19da04bc09702ad 0x211a6c4c2390462 0x2062fe80810096) (w 0x8546f8824f037d 0x3646136822c9b1f 0x366e0f286e11b49 0x19c26cec3331a71)) (q (w 0x1cec24d4d9f8916 0x36961478ea49b47 0x355a6d3c55b1135 0x45c0078c7d034e) (w 0x337c7054da9823a 0xe7c6d283a299bf 0x10cc30f8d9e9b4b 0x293c45c4d9f8ae6))) (q (q (w 0x369410f83cc9b57 0x36963af8ce399c6 0x304a6d6c11d1401 0x3c429c86491c52) (w 0x2d1a6d7c0f11d5e 0x142c44d4b478a12 0x37063bc8c689b6f 0xe7c1ce81330cdd)) (q (w 0x344430d85b505ce 0xfa420f466f877a 0x7941cf8b970266 0xef43378333112a) (w 0x1ae437684e30e6a 0x165a337c55b0d9e 0x213c1998451158e 0x1b3c33787250e42)))) (q (q (q (w 0x367a337c5a30ab6 0x213e39983630f92 0x22942bc866f06d6 0x2252337c8970f06) (w 0x34d41cf478383ca 0x85c70685e4958f 0x165c10986870cfa 0x1dac68542178bf2)) (q (w 0x1be42f1865b0876 0x17e435786b70df6 0x215406f89568cfb 0x2254447817d075a) (w 0x63410b868782b6 0x1c84199825305d2 0x17e43c1867d0e4a 0x15f436784e50cde))) (q (q (w 0x2c7a337c4110ab6 0x2c7e2ad86cf0d72 0xe7c1b584991149 0x33342cb815b112e) (w 0x15e42b986cf163e 0x103258fc5a30ab6 0x104c1098217107e 0x94c34385f90b2e)) (q (w 0x1e0c33e87250e42 0xb8c1728b1f0bf2 0x1394337869f058e 0x168c2ad857d0d9e) (w 0xb4210bcd770822 0x5e2168c8951bf6 0x167c6bc8d9b0096 0xb4439241798be6))))))) (q (q (q (q (q (q (w 0x178c23b843a85a3 0x138c10483db0bce 0x1abc35c86fb0df2 0xb442f9859f0d9e) (w 0x22842cf85f30ef2 0x2282168c55b0d9e 0x85c2ad82d1109a 0x122c33a4217913e)) (q (w 0xe7475287331006 0x1a410382e7031e 0x225c45282931aee 0xb462bc85731122) (w 0x2154209c17d1a49 0x65c03482070522 0x225c44788a11132 0xa44103466f9122))) (q (q (w 0x354c284866e8cfb 0x156c367857d05a2 0x1a1e1ed843a8cdf 0x226c10b866f113d) (w 0xe7a10bc56b01ea 0x4bc6d2466f82d2 0x1de606680d301de 0x108c21083c1135d)) (q (w 0x13ac6e3841e8f07 0x122c219876307e2 0x4cc0bc88a10f06 0x33406984e502b6) (w 0x1d7a0bcc899114a 0x5e4671813500ae 0x22642bc87790ae6 0x22942be888f0a12)))) (q (q (q (w 0x369c06680d3112e 0xc320bcc6cf01ea 0x5e444a47798096 0x1d420bcc2170ea2) (w 0x33dc0bc821705a2 0x5e439e889e82f3 0x5c20bcc56b042e 0x85e44a83430afa)) (q (w 0x5cc223829516a9 0x4d43ad819514fe 0x3a2450c84e907e2 0x15f40b8859708fe) (w 0x15e403483910ae6 0x227c45288991b4e 0x85c2e480f51122 0x654284889e832b))) (q (q (w 0x6560bc80cd01a6 0x15e40b88d590f05 0x3c02168c5730afa 0x1a416847838eae) (w 0x14246a988991142 0x3d4448889f1b4e 0x85c06680d30d9e 0x226c2b58179032a)) (q (w 0x1d0444f419581ea 0x108a0bcc179032a 0x1fbc1e941958266 0x224c2b58178842f) (w 0xb460778cca82f3 0x16c241fc0f115c9 0x238472e801d0036 0x17cc34f82cb1bb6))))) (q (q (q (q (w 0xc1414587030ae6 0x36bc2bc83f10602 0xda44ac85c91826 0x236a2d8c1f501e2) (w 0x3d446e85b1168e 0x21360e48bc68b63 0xa4c182828b1dfa 0x3d447285b11186)) (q (w 0x36ba2d8c36901e2 0x1f0246ec3690bf2 0x196403488411cea 0xb2c0e188db11c2) (w 0x14e42bc85f70bda 0x230c6d78301060a 0xda42d8866911ba 0x3c42e4883f11b2))) (q (q (w 0x107444c45b182f2 0x1b3c2718509077a 0x369c2cb847f1136 0x15ac0ad889f0e82) (w 0xcc01e84bf026a 0x3d40fa8ddb013a 0xddc16280f10606 0x63c6c2409d9c12)) (q (w 0xccc1748891032e 0x1d0456445f7858a 0x17dc2b5889f0b06 0xd7c1bb8371013a) (w 0x3340698e0912ba 0x224c0bc85b10b92 0x16c628581fc82f3 0x394c103417982f2)))) (q (q (q (w 0x20fe593800e8bef 0x5e607a81791135 0x2f0a46ec3bd14b1 0x25761d1839f06c6) (w 0x21c24d7c0f114d9 0x189c74c417982f2 0x3c8424586770cea 0x70c4fd4a6d94fe)) (q (w 0x143444f4ac986ee 0x216258fc17915cb 0x1e42593c293052e 0x11ec0274107820e) (w 0x2142027c4090bd6 0x3f4614440995ae 0x1e460c28b1881fb 0x21463678b931065))) (q (q (w 0x226a5a3cef91061 0x313a58fc0f5163e 0xb145c64b938d9a 0x31a61ab8c689853) (w 0x332e16281cb0605 0x92e31985ed0495 0x2ddc58b86af1e19 0x33361aa89991b92)) (q (w 0x1a1a69ac6b71645 0x74e66d81d30df2 0x138434386f919b5 0x18cc6808cf90cb6) (w 0x138c1de8a1089c3 0x3362508c6b90c36 0x2e3435c869f1b1a 0x65c2ad86cf10a2)))))) (q (q (q (q (q (w 0x3444508872490a3 0x156c36788510666 0x2862508c8a110a3 0x238c5c18dc5148e) (w 0x236c47088c30c2a 0x284650888909187 0x2db2523c6cf09c5 0x329425386910cbe)) (q (w 0x32942e34d53869e 0x2d626acc34f16da 0x1e641094d858396 0x156c18f4d8d8afa) (w 0x1df42dc84e29b37 0x16e64cc86b90d9e 0x33626cfc09b02b1 0x17ac35b859919c2))) (q (q (w 0x24140f4865d0dc2 0x23ec52c83ef07d2 0x1b3c2718509077a 0x26c4584da58ab6) (w 0x13ac2be83e908fa 0x22c463e8d9e8137 0x197c04d80df01d6 0x336431c843b094e)) (q (w 0x1ae425f84cf0192 0x26e115855b0d9e 0x8b2064cb6d13e5 0x1bec28e876b1aa2) (w 0x3ae30286330d6e 0x1b942fc81e10bc9 0x166416f840d0d86 0xf942d6800b0012)))) (q (q (q (w 0x336430d84e3077a 0x1b3c21b86f9099e 0x1a4216fc22b0ab6 0xb7c21d8639095e) (w 0x363a16fc2b70966 0x1b3c37c8cd90cf2 0x371443e43e58ab6 0x331404e447d910e)) (q (w 0x11f470480cd06e2 0xccc174819d0336 0x18e46858d110c22 0x197413a83e50876) (w 0x139416282df0c92 0x32412b850d056e 0x228417b86cf0ab6 0x2d4c3f3409d9126))) (q (q (w 0x7744d2861115b6 0x8945c88ef90416 0x22520cec227056e 0x156c064819d013a) (w 0x276272850d0d9e 0x1c94192863b06b5 0x1be4267853f19b2 0x74a0cec55b0d9e)) (q (w 0x3c471540eb81d6 0x22fa105c1cb07de 0x1aec17642df844a 0xc961aa8999035a) (w 0x221a1adc20b1231 0x372458b43e58a1a 0x12fe1f78eac8967 0x133e59d843507c5))))) (q (q (q (q (w 0x2c6228ec2a716d9 0xb0c5c6453f8302 0xa041d046398666 0x19f6033867c8cf3) (w 0x19e2372c163111d 0xfbc694467986d6 0xf5c34388c91ab2 0x92c27188d3077a)) (q (w 0x262c35c86f906aa 0x92e31986cf19b6 0x16f23b5cba71125 0x17c444c47e78c36) (w 0x26960e58dee9233 0x166c0e385730931 0x269632589a48933 0xe8c1cf828f0481))) (q (q (w 0x2d4e39f889693e7 0x2e8a5d3c22916b5 0x2642694c061078e 0xfd44b54d51851a) (w 0x2e9c41843f58c9a 0x167c30b464d870a 0x186c0c685c50b82 0x2ccc33b8207077a)) (q (w 0x2cce208829500ce 0x2154447810d1a59 0x1cfc69d4ba7912a 0x106c00b83d29a5b) (w 0x3343b140178842 0x139c2e94d3b81a6 0x11342de44e78d3a 0x157c25e444d88a2)))) (q (q (q (w 0x14fc346847303a6 0x18cc15b873f1a5a 0x2e3c1bf8b8a83a7 0x2214428887686ff) (w 0x1146798850d10ea 0x143425ecd9b10f5 0x14fe2b581fd08a2 0x3241538a111185)) (q (w 0x3cc40fe855b0d9e 0x157e29f86e70ad6 0x231c481885111b1 0x15ac79881fd0abe) (w 0x1a4c32f8c868abf 0x164e1538d0b0b26 0xedc13c8d270d25 0xa9c37c8d0b0b26))) (q (q (w 0x1a762ad83551332 0x23a4482820b11f5 0x157c259869d118e 0x3cc40fe855b0a7e) (w 0x2144442453f8ad6 0x244a34ec73d10ea 0x284639e88c910a2 0x23c448883ef0fe1)) (q (w 0x2e2e2b58939119e 0x21e44438d851109 0x304a643c87d10ea 0x231446483ef06d2) (w 0x38dc4514d0b91a6 0x14346438d0b112a 0x7f229fc53f1716 0x14fe29f8b8b8a12)))))))) (q (q (q (q (q (q (w 0x185234ec69d10ed 0x14fe373853f1716 0x7f2643cd9b11d1 0x12fc43a4d0b8a1a) (w 0x342c43b887d07ca 0x231a1f2c1fd0a12 0x82c45e424b8496 0x332c46c44bf9166)) (q (w 0x84c3434d27920a 0x12fc693817f09c6 0x15f41f280f10496 0x336435c85090df2) (w 0x14fc2ad86cf0c66 0x138a125c1fd0e7a 0x23a41f2cd530d0e 0x1be439e8d110496))) (q (q (w 0x1b3c3198cd90d72 0x92e0fe855b0a7e 0x241447d820b10f5 0xd5428688c711d2) (w 0x142439e8d110496 0x92e0fe853f0c66 0x56c1098f190b2d 0x34441998369073e)) (q (w 0x18cc66c86f90e7a 0x21e225fc55b0d9e 0xfbc2868a4711ba 0x12fc46288f511d6) (w 0x18cc66c86b90a12 0x7f42ad853f0d9e 0xfbc52c424b8496 0xf4c1488e46897f)))) (q (q (q (w 0x29fc40887f30942 0x107c210843f0fb6 0xf9229fc5790ae6 0x356c35386b90df2) (w 0x1b3c228887b0c66 0x114639e855b0ad6 0x18cc39e86cf07c9 0x1a9c37c86b91ab6)) (q (w 0x325c52343e58ab6 0xf9447d83ef00d2 0x22442af86a70d72 0x7f42ad850d08a2) (w 0x1b3c62c889688a3 0x157a228c24b08a2 0x7f4228890507ca 0xf941aa8c1a87cb))) (q (q (w 0x114448280c9054e 0x1cf42ad824b0d9e 0x1a429f40c983fa 0x3d44288a1107de) (w 0xf9639e86690ad6 0xf1c1ce8363175d 0x2d5c73a8a5904fe 0x238446180691b76)) (q (w 0x1b9c1f288db1706 0x143434e88910e7a 0x114619981fd0192 0x1cf44718851127d) (w 0x8b41358cc88abf 0x15f41f288c3115a 0x18ec35786bb0df6 0x157c2288d110e4a))))) (q (q (q (q (w 0x156c36788910d3a 0x32428686e70e7a 0x21621f2c1fd0496 0x107c109806502fa) (w 0xfbc52383bd0d0e 0x234c46488751156 0x156c35386f90d72 0x157e0be89d888a3)) (q (w 0xfbc29f86870426 0x21f44438873148e 0x19a42b580f510ee 0x15f437c86b90b46) (w 0x218229fc55b0d4e 0x56c0be83a30522 0x1a1c25f88b30426 0x1be46ad8333077a))) (q (q (w 0x1a76451855b0d4e 0x15f4228853f09c6 0x14341f286a70d72 0x3240fe855b0d9e) (w 0x1146286887087cb 0x331c737453f83fa 0x10fc2cd8e7b078e 0x12fc50c88a110a3)) (q (w 0x228c44c83ef1b76 0x1a4242cc8910a7e 0x31f4691865f04d6 0x37244558cfb0966) (w 0x84c2af841e90eb 0x21f4443887307de 0x1a1c25388750d3a 0x291c2be83bd07c2)))) (q (q (q (w 0x18cc35386b90df2 0x3241f2850d10b2 0x7f439e855b0496 0x92e57388c68193) (w 0x3260fe85090191 0xf9646a8e5911a1 0x166423f8c2b1b81 0x370c125855f8b2e)) (q (w 0x1d041f2864b0afa 0x234c46488c711aa 0x1b9c06486170d9e 0x2212125c1fd0ab6) (w 0xf9628688891cb2 0x1a764838e591205 0x39642be8bed0b2d 0x286423f88a5092e))) (q (q (w 0x156c1f7869d07ca 0x7f406488a31132 0x1e642af43e58496 0x2224325857d1b86) (w 0x156c2b586cf0a1a 0x157c286887c8abf 0x10cc4128b3a8abf 0x370c2ec8599039a)) (q (w 0x28641de843f0af2 0x15cc1f784bf1b76 0x31a4688469d8c96 0x165c23f86710c36) (w 0x1a742be88b302fe 0x1b3c2af88a50c96 0x1a7443d455f8ab6 0x241c47d869d8a1a)))))) (q (q (q (q (w 0x185c1f288a30abe 0x92c0fe86e70192 0x396434e890287cb 0x1d04482890711f6) (w 0x32430b824b07ca 0xe6a125c1fd0dce 0x92e12581fd0ab6 0x15f4458817d0b2d)) (q (w 0x286423f849710be 0x23ec1f7850d10f6 0x92c4638905120e 0x92e0fe855b0192) (w 0x1a5c0e08b4d0e69 0x2b2c6e185d901be 0x192c1f78af911d2 0x231c482890711f6))) (q (q (w 0x7f4064824b0e82 0x1fdc72c83d28497 0x81c0e6801f0ec6 0x157e68387f687cb) (w 0x1a7646a8afb11a1 0x1ccc5df8f391875 0x312c1e08dd90ae6 0x25040cb89fd1b8a)) (q (w 0x1434442482591ca 0x216638088251cb2 0x10fc14983e514cd 0x1a425f8a19104a) (w 0xfbc34e88591b76 0x32412580f50e02 0x192c74143e583fa 0x28240cb83f50932)))) (q (q (w 0x245c46d89130526 0x92c06483e51192 0x12fc4288a1887cb 0x22fc07d88891b76) (w 0x25046c2857d11ee 0x221207dc3ef0d3a 0x2fdc28682391ca2 0x2bf46a785730886)) (q (w 0xa4c3258e590af2 0x1c041f7869d01f6 0x7f412580c90d9e 0x33a42ea40fb87ca) (w 0x2f74310861f15f6 0x245c489859b0c96 0x92c06480fb1192 0x1f7)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(3,220453289377796),(11,97926681115946059326627910),(16,62871669684270893737582734),(22,8265100717857529208985),(27,8412530502476195242009),(35,1035941177416278159),(36,74357424264358147099312296),(39,609136323133350497794323972231),(46,68725181653069),(49,33853944789827131569438764),(53,88521356869648),(57,1040442026183917703),(60,8523301078498788278405),(62,614085967227608350223638904977),(64,616563963369094323335022846103),(68,33853944789827131569438781),(69,1080973868241920017),(75,7637807818416556523665),(76,932333094467477639),(77,2821372337204693669248115555899989974112010265),(78,2854839792378200246457136837319452661984338007),(85,8892344059559182409887),(86,9003096605238333579460),(92,62870636590030026458628232),(95,74357793388417197140197542),(100,76473450457213846862897239),(117,633901773933556344464890044585),(122,16979255381),(124,100615448584222),(125,5132019151058574824006663971594327),(126,391843407506776071),(127,4169459613248057319486),(130,418877101442629640),(131,1040432130579177619),(133,62129655259183),(149,123155906297943),(157,62127776063527),(160,7748474781955536371859),(161,307043285955912527111399260236),(169,65893504545896808691417230),(184,106113677393950),(186,88521357598736),(188,1139537711398584407),(193,7010586989207562256392),(202,360328106927726617),(206,633901773564549399898633011380),(209,508966136890007593),(221,9187550532977523703905),(233,344405803023448817908491684650981153644697),(252,9003096601389706879145),(254,1835095),(260,1040433780048076967),(261,3800421132487614603289),(262,9335137974922853712048),(265,9335137992517053178016),(267,14315123807345938309124),(273,5192923328738372644510174840881296),(274,9335065917328345866399),(285,633901768398830479986183807017),(287,106113677860894),(288,1819489987813892140),(293,626467180972244047969343168576),(298,123159664394271),(304,30239925592079),(306,35737819283488),(311,131957435982001),(315,7047444454062500708488),(317,131957435982015),(321,8264902508340929019956),(325,47832917008403),(344,7121298999746791473297),(349,77380144655278989489987729),(351,418877101442646084),(359,9335065917328211648672),(360,391835709717291015),(367,626470203729483425363476217886),(373,12617949348),(378,1153060605781254304),(389,92914571714612),(390,104465886920854),(394,1107989974220185750),(398,441397847553171511),(399,1139534415548391605),(402,633901773675247879287813349545),(406,9076897086833086128283),(407,563017031214342189),(408,75564874335441879278280851),(417,9445872482560169549984),(418,4501446951832817950759),(420,9002875904114224939182),(421,10773389486384832880644),(429,614078710204211844093059604505),(432,9445872482559229943961),(434,508942495712141344),(435,436884901674221599),(447,70126220802705890685010056),(454,9076897068139576467606),(458,9003051565391755419781),(461,1153060607593291957),(466,77682560577619534850367654),(469,1801487135586017298),(470,596757225156310956348273844374),(485,1108019661034135702),(486,1819489987679658030),(487,247720521641435143),(488,7010587002960048545924),(490,76473561146694288360972489),(492,9445602261084432228505),(494,563017029805154349),(506,508963389520404559),(511,8523328117690751852689),(515,9076766473647597731975),(516,8855301951524279926928),(521,9335137992517052784785),(522,824246153117745284),(523,1008905282778824789),(524,508967237945114662),(530,954878033323925636),(532,626472924403044530714580517032),(533,5213203265182361028333447765467305),(534,391858252457369607),(535,14905478179344817471538),(536,2662693),(537,224306412503116),(544,9187518997881305768086),(549,79169199546393),(550,9003056068993060839629),(552,15101239320),(554,1153060606586691772),(558,1744440747103489872843257378029572),(559,1040432131183337631),(563,62129655373872),(565,62129655373895),(567,4021678471983831351342),(570,563003834994483255),(574,69520614010078284644802584),(578,33853944789827131770781740),(589,1153058410180960425),(593,77380587593330981982445756),(594,88520953937936),(598,77380144848956864352297136),(601,9445872508950931742894),(603,167681563672652),(606,76472860084824701231693848),(607,3800421132488487018521),(613,14351972260597132320786),(615,42041541452770861791985488834793373828),(624,633901773859769369270167445601),(627,60480052453459),(654,1139543209829441713),(656,1157557610485874752),(657,74357830281905344559308966),(663,441403896880578610),(668,60477300727830),(669,3542193746401240399948),(671,14294900760),(681,1080962876816883797),(682,307037240588845604125068541956),(683,139103322218702),(687,1463717709329129476),(689,34156249905595844747378692),(701,391859901523484697),(713,5192923332063693587369925564293281),(718,213861857525859),(720,9445800442560800989344),(723,563017030409134125),(728,16711852119),(732,5192923326622752550267012565532840),(733,73753219784628593227350181),(736,1062977070777794724),(739,77380144848943670346776751),(742,463909798443147286),(750,1753185),(751,131404995559591),(754,1071984270166769830),(756,55531042119757),(763,2398315446753523138568),(769,1139543212782469326),(771,9445602263833748168857),(774,62870636653088118829883534),(791,13429734148748914294845),(792,13429788191944442880044),(796,851278742642139177),(803,391854952915779628),(806,69822587372734632657338513),(807,508963389318815791),(823,436884902144081945),(828,35737282355232),(830,328798509677707281),(834,37783101318059662709833774),(835,1031444175731146949),(837,139100369043625),(851,9335178533710396661980),(856,9335174030110769184968),(862,124809335447748),(882,86867928686625),(894,74357940935341591244529842),(897,67077793103919),(898,1139534413736255647),(902,68726725247036),(903,906208985126926689974234890300),(904,8388993063),(915,1153060608667254972),(917,9445602263832808644761),(918,9335137994713458876569),(919,68727060865116),(937,213856219611140),(938,14351814601070975533060),(939,216055242866692),(940,222855504085979434330626260996),(941,218254266122244),(942,213858904293420),(943,222652312633348),(944,562985691710447648),(945,224851335888900),(946,959366236768223379),(947,1040457421158785193),(948,53199193144132843315757192),(949,139100905013300),(950,7121262956101197283358),(951,88859848225856477404135430),(952,2751774725),(953,10219933115482406223945),(954,391853304319385607),(956,896320791733649543),(957,1294423),(958,9445872497404247711908),(959,3252501),(960,67074571862063),(961,252556090025577527100190015492),(962,3350805),(964,3252503),(966,1153060608666992819),(967,3350807),(968,9335137992515241042073),(969,508963388110798895),(971,1040432131384615062),(972,869283245211238424),(973,3350811),(977,12483657775),(978,3318049),(979,3350817),(981,8892344059559316725920),(982,3252517),(983,17531453764973553806098438),(984,1098981675319541929),(985,3350821),(986,3186983),(988,3252519),(990,3350823),(991,9445746381770133381279),(992,216057927548972),(993,217707194990636),(994,4949482416688578056022604863799428),(995,222105241501740),(996,224854020571180),(1000,761192459464155270),(1002,1040435979809603753),(1003,213861052039244),(1004,16711360599),(1005,216060075294796),(1006,2515268884362967553689804870402126),(1008,9076843046387410321519),(1009,210467337800197694562903515161),(1011,9003056068993060733037),(1013,4575080794195117875246),(1014,136901815623861),(1016,463909248888660009),(1017,3252549),(1018,3318085),(1020,3187015),(1022,3252551),(1023,3318087),(1025,222657145061452),(1026,14647120165776485146642),(1027,130300517253180),(1028,391848903789715464),(1029,15052948535398095282194),(1030,218259904036963),(1033,12684599388),(1034,3318097),(1035,508963389319077961),(1036,216060880781411),(1037,222108194734179),(1038,3187055),(1040,391843405828792327),(1041,3318109),(1043,192970331111500),(1044,1153060604975915181),(1046,56631425687559),(1047,3285359),(1048,1040435979809554582),(1049,454900949786730537),(1050,9003038028203050729609),(1052,9335151480223573590180),(1055,74357498236005664011919492),(1058,8560329705973257527462),(1059,8560329705973257527465),(1062,25389471587965043948535812),(1063,2292162375397589002213763412508716),(1076,16577372324),(1077,11342110805),(1079,27203967239142594794635270),(1139,224855832338438),(1164,128108608659528),(1190,563009333223923780),(1191,4612194980716322824228),(1192,463909248217432086),(1193,1071984270166614182),(1194,67077793439806),(1195,328780366661992465),(1196,67624126308374),(1197,34088551882774),(1198,1819489987612450848),(1199,8389361724),(1200,3800421139085892444185),(1201,8485894133808118554649),(1202,1139547611097506012),(1203,67077793480751),(1204,106115691282591),(1205,60480052568134),(1206,292766963879641105),(1207,67074370428967),(1208,30829748429675369062522886),(1209,84119082680392),(1210,454910297179234340),(1211,74357498236005668642955430),(1212,279805279438555332391464910852),(1213,8389509182),(1214,2875675),(1215,16980074677),(1216,16577429685),(1217,106115355779241),(1218,41875631369449486008200261808541991044),(1219,114912320364612),(1220,7382482995),(1221,9445872508951536042172),(1222,139104663273524),(1223,508963387641036817),(1224,3320765255823988736044),(1225,134153036538003),(1226,117657945514008),(1227,9335178524913699397813),(1228,9445872513898734166197),(1229,8560081976655522971782),(1230,77380587606836832189685934),(1231,134153036554421),(1232,4612194980716322824252),(1233,8781695141206178586793),(1234,508963386433019926),(1235,62129655570512),(1236,9297843613625530097688),(1237,609136625549358410579149946928),(1238,56631627382820),(1239,819741999438700567),(1240,968382783818088607),(1241,1040442026653720711),(1242,1153060608667254963),(1243,968374537145335958),(1244,9076694401208206639236),(1245,100615582834820),(1246,1040445326731427912),(1247,35738154885152),(1248,508942495712092192),(1249,97317584117820),(1250,8389492796),(1251,15905824828),(1252,35737819299878),(1253,35737819324454),(1254,486444291267928132),(1255,138555311210671),(1256,711652310518341665),(1257,201766424133708),(1258,33854018585810625662386222),(1259,35737349390367),(1260,900803498021822473),(1261,1035927981732978822),(1262,623995533130310267332200071364),(1263,76171182140357687318487176),(1264,436895898602676292),(1265,118209782145156),(1266,139100905971886),(1267,105559626096665),(1268,1153027620096696465),(1269,623994323909329235074650570885),(1270,32989040255012),(1271,508963388580765718),(1272,37782363340203724858834988),(1273,14905478154053365456928),(1274,30239120154649),(1275,508960090381033489),(1276,56628540219439),(1277,34088551882790),(1279,508960088569397265),(1280,8523220018653901873302),(1281,16711950360),(1282,37782953708079925550268453),(1283,623996137740766995190654582939),(1284,454892702644117542),(1285,100617327853740),(1286,8389492828),(1287,76473634987712128990462130),(1289,508960089911697440),(1290,8187682863),(1291,508960090381426720),(1292,360328107062009881),(1293,4169401049959085973529),(1294,563017031214440493),(1295,508942494772543496),(1296,4612235519708495314993),(1297,563000536661000252),(1298,9445872508951535780027),(1299,454914145604223049),(1300,16712114228),(1301,1153058409173934249),(1302,1153058410315186405),(1303,1153058410315186357),(1304,130300517498972),(1305,9076622340864584392851),(1306,563003285440045109),(1307,2140029502323630850052),(1308,9187541525778134745284),(1309,1121521665970045012),(1310,10201243701),(1311,633901471333153050184327233708),(1312,247715573369208839),(1313,7121298999746992791697),(1314,454910296508121096),(1316,1139547611433148585),(1317,9335097462319832473764),(1318,563012082607071317),(1319,14362591329),(1320,75868987556423631027691686),(1321,4169401049959085973511),(1322,1098981675453816996),(1323,604186074354943536044875022504),(1324,328801260268757017),(1325,123158187925568),(1326,201764276387884),(1327,277332120254906584634660798468),(1328,8412616117598292582454),(1329,563017029805252677),(1330,30239858483222),(1331,328789163828887577),(1332,995412079304810661),(1333,16710893592),(1334,119687825511375798970826793),(1335,12080291865),(1336,12080840789),(1337,9003042535651304448173),(1338,8523413686082799534249),(1339,508960089106333764),(1340,68726725247027),(1341,16711753824),(1342,141303956250688),(1343,217709342736460),(1344,106115557138606),(1345,88255274414892394825711620),(1346,16711852118),(1347,109961766772808),(1348,134152566751405),(1349,900799097895395409),(1350,3800308532600386084889),(1351,105007722922016),(1352,30240126844950),(1353,9445854496202494361654),(1354,116558836539476),(1355,139103053717710),(1356,16711852129),(1357,8560320698775009263749),(1358,47833453846550),(1359,594271667546310231512334934025),(1360,108312969494662),(1361,328785314934104086),(1362,2515298598551167508531403343396908),(1363,454892702174330888),(1364,3726571094801937383449),(1365,75566940623001156706558099),(1366,131945757810729),(1367,62870046267194771252543621),(1368,4868332964281059952614886513688712),(1369,1294433),(1370,563017030140862524),(1371,33854018585804027250196524),(1372,116556621946973),(1373,16711360598),(1374,16711360596),(1375,9298257997024627957938),(1376,138551351550127),(1377,73753035317191154129739940),(1378,9003056068993060470893),(1379,626470505961059861332341784601),(1380,30240126918697),(1381,495452589698629654),(1382,1153027619626934417),(1383,35738154696735),(1384,30829748465705265861550086),(1385,1121496369216421942),(1386,1121530463808970977),(1387,105565935476894),(1388,1121523316177813670),(1389,963857191877664901),(1390,1076465326785740958),(1391,5192923329948073421049376833667134),(1392,30225285519868054475153412),(1393,68726255394893),(1394,14295441504),(1396,4169428079253633032233),(1397,60480052568102),(1398,1107994922022486151),(1399,12617949221),(1400,131957435981998),(1401,4095641104608263618604),(1402,2292073234949162710815533139550214),(1403,8486452634044358377606),(1404,495452588557656105),(1405,62129320009798),(1406,62129655570480),(1407,508967237945180222),(1408,9445818439364976574623),(1409,77380587606836832525320352),(1410,9076870067985173766183),(1411,563012082606833700),(1412,77380440032886435764535392),(1413,508946894630821896),(1414,508946894631018513),(1415,9445602264932722991264),(1416,563003284902903825),(1417,250093509938992619872183500836),(1418,56631627227183),(1419,9445872497403442348204),(1420,1139543209829392544),(1421,53198639737299335484866695),(1422,9445602263833748177041),(1423,1139537711398125655),(1424,103366240837765),(1425,9445872513900143747260),(1426,463918595878494230),(1427,756683909819277361),(1428,41211057936378048911392574108870181030),(1429,436889300593090577),(1430,4169401049959085973521),(1431,15235195044),(1432,8892371100950437871782),(1433,41211017371556119126371890979502628881),(1434,1085473625753428145),(1435,77380329122715877623849120),(1436,1040432131183132807),(1438,869299744128032949),(1439,139101174472756),(1440,125906229543045),(1441,1108016912255041711),(1442,1107986125795221654),(1443,1040437629076996246),(1444,1040435979809603759),(1445,1040435979809628310),(1447,139103321989301),(1448,8560320698774204096645),(1449,141304224686144),(1450,508966136420106257),(1451,56631627399206),(1452,463926292795432998),(1453,7121298999747663880337),(1454,9335151509363249086587),(1455,8855301943827497287845),(1456,9445872497403912102053),(1457,8855391997672062066729),(1458,9445746381770133438623),(1459,1121500773102297223),(1460,8855337958878606925848),(1461,139101174423604),(1462,139101174472878),(1463,98966650413108),(1464,9076870068535266418886),(1465,869295344537821334),(1466,9445818439364506919072),(1467,1153060608063275196),(1468,9298185943824139460677),(1469,125355601207437),(1470,1121500773102297238),(1471,136901480063140),(1472,1153058409375260853),(1473,8486403092793753395252),(1474,14647106647829904506884),(1475,9335137996365948010660),(1476,959367338091946117),(1477,14295834711),(1478,454896551270432809),(1479,8560158547195238596744),(1480,1139534413736370321),(1481,9335137998565105508516),(1482,68723839295520),(1483,1130530513351917630),(1484,604171565363247440832281976857),(1485,4169401060404647960601),(1486,68725651152941),(1487,508942496047636512),(1488,3136320334185749331972),(1489,508960089106317320),(1490,6678284360167790911561),(1491,761192453289263120),(1492,609136625549358428175966994566),(1493,508960090381459488),(1494,68727060881470),(1495,31131979875570177766735876),(1496,626466575771387917061055053854),(1497,1153060607593250997),(1498,74355948493304303291072553),(1499,463924642386993193),(1500,134153036587189),(1501,106115355779217),(1502,1787959290313760772),(1504,5192923329041194570895914067009712),(1505,1819489987478298665),(1506,1837530776884428881),(1507,378330957209452548),(1508,1270064574955216919),(1509,508967237811044429),(1510,68726725025851),(1511,68725651243067),(1512,2361457992901419450412),(1513,8892371093253319286929),(1514,77380587593330981445533873),(1515,68726255427661),(1516,42540427923887284501318277863484915895),(1517,968378385771700374),(1519,62127776194608),(1520,4575067281746565644332),(1521,8892375605650314944687),(1522,7382483003),(1523,26575904844),(1524,968361341193601156),(1525,53332421550148),(1527,508950742452011053),(1528,25993897505195122300600324),(1529,14430150728),(1530,279253416822448153),(1531,37480722248671019093557292),(1532,8781695141205171814550),(1533,27808430148951558582222852),(1534,15089819488501457166344),(1535,283744370790965256),(1536,15089819488502061203481),(1537,13221855373),(1538,609123930057148844314129145864),(1539,218258762571782),(1540,9445818463007429484711),(1541,34088551653395),(1542,9076766464300138512543),(1543,968380035039142047),(1544,16711950408),(1545,391851654649405465),(1546,68725651284027),(1547,4575211414528975290444),(1548,558497486722416716),(1549,9445602263833748308143),(1550,3691388975),(1551,68727060865084),(1552,131957436063918),(1553,33853465129440271045066768),(1554,77380144848956864553672879),(1555,3726625152843020312601),(1556,454896551404675113),(1558,2662705),(1559,1044962120431427623),(1560,62127776325680),(1561,1071983720276877513),(1562,14646962519995230396420),(1563,14647097623035846582297),(1564,56631627014151),(1565,37480832969667857997201452),(1566,279253416822431769),(1567,626473529050466816413817823404),(1568,35737349513248),(1569,277317913642401565425711497232),(1570,167679415926828),(1571,33852284393686771224117264),(1572,59380406231045),(1573,59380540940324),(1574,106115020210340),(1575,9003096605238333579428),(1576,1098999269787607236),(1577,6913015887),(1578,3579010654109580845060),(1579,106115557138556),(1580,1139544859096834229),(1581,19647295310230786880356356),(1582,18610672678221916912980718385530798089),(1583,59380540940356),(1584,9335151479123860635812),(1585,58035007166108944424239156),(1586,55531578957860),(1587,3320765255824458637356),(1589,378330957544996868),(1590,6107603012),(1591,436889300592959505),(1592,3579073716051450904620),(1593,74356870862035935812698271),(1594,74357461157846294518218887),(1595,1117015867118518345),(1596,134153036537910),(1597,1837521980522930254),(1598,105015642783903),(1599,9335151509363249086651),(1600,454903699236519941),(1601,463901000940683272),(1602,15053002578593220976646),(1603,76472860084825252933664822),(1604,1819488887765319724),(1605,116004651442244),(1606,179774043832364),(1607,9224493560170953719986),(1608,16711868500),(1609,1108003719927218247),(1610,138549069316193),(1612,27179884620),(1613,27203708975711765798461486),(1614,1121514517600829504),(1615,67624327634982),(1616,34088820334630),(1617,436895898267099168),(1618,132504104681649),(1619,7822068058931142991945),(1620,1108003719926571031),(1621,126447528517671),(1622,6936790978778857381961),(1623,5302198340),(1624,9297978721614351212598),(1625,53331616145476),(1626,3800484178484821090336),(1627,563005485335814217),(1628,292764215704543257),(1629,1067478469435760772),(1630,12027664488512367419431),(1631,463904850171019311),(1632,463906499438460975),(1633,463901001544548359),(1634,2089231806845254059076751080964100),(1635,56631426162767),(1637,463901001746030614),(1638,5192923329041010049393839501123750),(1639,563017030878896181),(1640,33853944789819433645621292),(1641,42041541452770861791971978035911262340),(1642,563012083211083824),(1643,1139534413736353952),(1644,76473782561672966145056988),(1645,9445872513900143747292),(1646,9445872482560639352992),(1647,8855477612801408032937),(1648,130298906689604),(1649,1819516376227160096),(1650,508963389319012425),(1651,270245118056177705),(1653,8412674663849934520452),(1654,9003038028203050729604),(1655,117110606307506),(1656,73753367372096930460377261),(1657,1153058410181042407),(1658,328789163828887559),(1659,16980279383),(1660,1121526065091354820),(1661,100615985488004),(1662,9187519006128649724039),(1663,125906363785349),(1664,1121527164602982497),(1665,1153058410180960485),(1666,37480832969667857997201445),(1667,1842020078028251140),(1668,454917444139032612),(1669,14295441495),(1670,65893467769502251583946894),(1671,508946894630887441),(1673,7010586994713040175239),(1674,7382458423),(1675,563000535318634528),(1676,2535548814156867580247910194921476),(1677,9335178538107838931125),(1678,35737819299862),(1679,75264709109552351511199879),(1680,8117526774614171492486),(1682,9335137992517052792977),(1684,4169419077551936315397),(1685,30240126787609),(1687,83569393803297),(1688,10847144912193109417993),(1689,9076838533990616129671),(1690,9445872508951536099516),(1691,7121289985950399848601),(1692,35738154688537),(1693,224853684854790),(1694,16711852128),(1695,968373436022988947),(1696,1783455692431409196),(1697,35738154885168),(1698,35737819324438),(1699,391848905400557593),(1700,508967235931734033),(1701,508967235931873297),(1702,1135039063399170237),(1703,508967236401635369),(1704,279801652587471652243129090089),(1706,14905261979071758606377),(1707,8560329682331811217544),(1709,9335137994716412084412),(1710,7932955736241568268438),(1711,1040432131183288470),(1712,117110136520868),(1713,125906363785380),(1714,98967322140813),(1715,125906363785385),(1716,4612122903329531928601),(1717,1040433780786299047),(1718,1040435979809603750),(1719,1013427027032211520),(1720,88859811120683203371794438),(1721,1013427026226905140),(1722,3320765255824324354092),(1723,15101239368),(1724,1040457421293019305),(1725,224855832567814),(1726,563003285440069692),(1727,563017029805056045),(1728,309521884936805635531355602950),(1729,14294974536),(1731,563000534513369133),(1732,62127776047141),(1733,463918596079820822),(1734,5132046384833003023617711414108184),(1736,105015844151468),(1737,131957435777167),(1738,490936345016475718),(1739,27204004159657838140555282),(1740,9003056070092773425261),(1742,103908211154969),(1744,761196308224721031),(1745,9335174031760170688681),(1746,23112682186380850518198153030280727688404793630745),(1748,574474000741979680196294533256),(1749,123159664902174),(1750,8523220018653901873287),(1751,8560329629548071542809),(1752,463893304023654407),(1753,1153058410180968631),(1754,633901773675279406685503455420),(1755,16711950420),(1756,47833453633555),(1757,463918595274121235),(1758,1139547611097129129),(1759,33539064520742),(1761,495452590436966473),(1762,495452590638293065),(1764,9445872508950931742893),(1766,8560113501852780404871),(1769,563017029335531597),(1770,234200375970807812),(1773,30829305680793252013326340),(1774,53330676514847),(1775,255045268767824442580340498436),(1778,68723436593188),(1779,247606143699950350403966746630),(1780,17531416839961858464342022),(1781,508967237542551600),(1783,495452587550883862),(1784,1044931881915957381),(1785,14227513369),(1786,7584186447),(1791,234200376306352132),(1793,13503521126143398363185),(1796,391847256133115929),(1797,1071983720276615337),(1798,963883583378350217),(1799,454892702644117512),(1800,9076870068535266394247),(1802,9076766458802244731033),(1803,463904850171043881),(1804,508963389251854384),(1806,36876037869833034429464607),(1807,139625333820366856),(1809,463901001410486280),(1810,14905532195049400811564),(1811,61026586640406),(1815,35737349382169),(1816,1121520016099434630),(1818,1107989974220185766),(1821,55531914371117),(1822,1842007985816510510),(1823,1108020211259728038),(1824,179771359150084),(1826,3800484189480675614761),(1828,436884902143983641),(1829,161082346160172),(1830,68726725238869),(1831,135802303979684),(1832,328789163828871193),(1834,563012082741026871),(1835,255045269358156281734655688708),(1836,508963389520404553),(1837,743134073912107033),(1838,34156176249234388490338350),(1839,17531453733450004876681220),(1840,6678284360168126455881),(1841,88255311515560969450618884),(1842,27203708975707365537005572),(1844,14647174208971610841094),(1845,378340305340129286),(1846,30226244885681618611650564),(1848,68725584339012),(1849,563005484866117705),(1850,454899299512557576),(1852,454917444138770437),(1855,436891499951816712),(1856,3726683708984293662752),(1857,7382507579),(1858,563017030879060045),(1859,7583948848),(1860,360328106927792153),(1861,283753167957860360),(1862,14646962515047495122948),(1863,143617668984422448746939432964),(1864,508942496182009897),(1865,8389492827),(1866,68726724976693),(1867,309517654139239919536151314476),(1869,309519165997544756920166375479),(1870,508942496182009901),(1871,563012080190865453),(1872,62129789599789),(1873,563017031214809165),(1874,222105711403052),(1876,563017029469773901),(1877,62129319690299),(1879,91813382119446),(1881,67627347927078),(1882,4575080794195117850668),(1883,309514329703916443748513726508),(1884,56631426015279),(1885,19647332235249081842548777),(1886,1787975784867184646),(1887,67077591801911),(1889,508942496181723153),(1890,319784162456428548),(1894,37936372719621),(1895,47834259382294),(1898,123616465476733266517180420),(1902,1819484489450373164),(1907,68725651497020),(1909,68725584339004),(1915,74357498236005667501957255),(1916,106115691372716),(1917,9076667379610442629270),(1918,3221561349),(1924,490917101146767368),(1925,1040432130780553366),(1927,123314603001751481291939888),(1930,76473561133181838197891236),(1931,59847953106111429574983815),(1933,3763586205431351590988),(1937,1783494178157273166),(1944,1157564208629153856),(1946,37480722248671019093499948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bf433a84430fb5 0x37a40eb828f0f6e 0x25541b1836b06d2 0x17642b986970072) (w 0x15e43258dc31596 0x39b21f2c3ef11aa 0x81c24581cd003e 0x1a425f8a1914ce)) (q (w 0xe8a24cc3ef1b76 0x2fdc3d3823d02de 0x15cc6a784430866 0x192c57e84991a96) (w 0x15f445282930af2 0x15ac07a870107ca 0x28c103416f8b46 0x8f411c849d0746))) (q (q (w 0x11943ed8bf71022 0x15cc57e8d4f0886 0x232448b864b0526 0x1c0407d85a302de) (w 0x228c12580c90ad6 0x2044761849c8147 0x187c40187db1d4a 0x32633986750c42)) (q (w 0xc5a051cb8b0145 0x363404e40fb823a 0x5be2ad856b0dce 0x2ac125c57d10e5) (w 0x21ec2b58f3102de 0x5be0fe80a30a1a 0x2224325850908f9 0x7f40b78d0b110a)))) (q (q (q (w 0x129c0b8859682df 0x15ac373857d013a 0x223a04ec2e10ab6 0x2742be88930156) (w 0x15ac79881fd0146 0x1ccc6e2409d912e 0x229472c88988157 0x23cc0788aca87cb)) (q (w 0x192c1f7857d1762 0x15ac1f289411226 0x14e4398834487cb 0x1edc1648756868b) (w 0x3ae439881d70d46 0x28c5c583e48593 0x27644b809d02de 0x5be34b84e90ba5))) (q (q (w 0x2bf20cec73d0339 0xfdc6f48e5d051e 0x2bec1fa8aeb0ae6 0xf961b583630c96) (w 0x3c41b485cd1825 0xfdc06982c888fb 0x1ccc575896b09ce 0x4d2164c47d0b36)) (q (w 0x12660b280651bbe 0x2c5419a82e71625 0x12762cd83a1073e 0x165c257819d0875) (w 0x15cc24e815b0426 0x1cf42ad83910af2 0x2c5a0cec2c905c2 0x23ac4598b8907a2))))) (q (q (q (q (w 0xf4602f8c808593 0x19424c801d083d 0x195c209885b0933 0x236c5c18dc516b2) (w 0xb2224ec59b115a 0xb2647588b318fa 0x223c209849910a9 0xfbc6e28b590cae)) (q (w 0x1cf424e8dc90592 0x7d40ce859b0ab6 0x2740fe857d08fa 0x7f428480a30a7e) (w 0x36ec72b419d9142 0x142448b42c987de 0x2ac1f2893b0933 0x2ae23e81f50ad6))) (q (q (w 0xfdc0648b1515e9 0x39642b98aeb17ca 0x229432583f515f6 0x11f40fa856b0156) (w 0x3bc1fb8aca8157 0x28c05588a08193 0x27629f819d013a 0x2ae2ad80eb0d4d)) (q (w 0x3ae56582fd0bb1 0xd8439f893b0c96 0x74a0cec3791172 0x2dcc45c41d38c0a) (w 0x17642be80df0382 0x74c49d864b1596 0x74e2b5891107de 0x192c39a86971b85)))) (q (q (q (w 0xd8439f893b07cb 0x23c42be819d1172 0x144448883ef03a6 0x28c2b589011106) (w 0x1c14125419d813a 0x28c0ce850d10f6 0x2ae39e80aa833b 0xda46a2816f12a9)) (q (w 0x189c57e416f8c96 0x37a43db828f0fb6 0x2b2c2ec803903ae 0x192c2b983ef0af2) (w 0x25540e9c36b06c6 0x142443e8dc30d2e 0x342c444864b02de 0x7d40ce81fd0156))) (q (q (w 0x3fa0b7c09d0146 0xa0c07fc64b06d2 0xb4488893b1202 0x220c46f85110e5a) (w 0x28c04e816f0b46 0x74c1f2419d8ad6 0xa0e286819c83a7 0x2222192c7410649)) (q (w 0x359c43c40ff81fe 0x21ec284887d01fe 0x2ac1418877064a 0x1b3c0b7819d0ab6) (w 0x2b2a07fc09d0146 0x3c4704816f8e66 0xb7c47b419d87de 0x17c2104283920e)))))) (q (q (q (q (q (w 0x1edc3ed87570916 0x1a5c39a825f03ae 0x3242b98dc30bb2 0x674141864b0af2) (w 0x7d41f78dbb0afa 0x12620cec1fd0156 0x139c1a242838156 0xa0c32580eb0b9e)) (q (w 0x3c41628e090606 0x23aa075c1fd033a 0x89445942838a12 0x15f46b782830a12) (w 0x3ae0fe819d01d6 0x5be078816f1825 0xc9446b822516dd 0x23646b388e8833b))) (q (q (w 0x1b3c1f7816f033a 0x67607581fd0ab6 0x6746b783251ae5 0x7f42ad86cf01d6) (w 0x3ae051809d01fe 0x87c1438aa50215 0x22940e98d76833b 0x7f405581f508fa)) (q (w 0x3fc07580a3013a 0x552051c8a3013b 0x7041af85eb08f6 0xb541818301028e) (w 0x1ad416186bf05ae 0x15ac58f80a28157 0x3fe1b48dae81d7 0x265c1538593076d)))) (q (q (q (w 0x225c39e855b06aa 0x12cc0518daf06be 0x342c25e855b0e7a 0x225a0aac0eb03fa) (w 0x1cf46e481550b72 0x55607581fd0ab6 0x231c481809b1b49 0x12cc0aa8c8718b2)) (q (w 0x156c39e8dc90d9e 0x3ac0fe8d0b097a 0xda456388708137 0x342c2ad8bb30666) (w 0x26c07581fd0e7a 0x1a4c4e1859682ab 0x32ec004840d094e 0x179466c86bd0666))) (q (q (w 0x139461f8be317b2 0x1b8439e855b0d9e 0x22ca0e9c1e90cba 0x37c0a8813500d2) (w 0xe7c1af831704fa 0xccc448859702b6 0x336439286810d06 0x7a432e86e10e7a)) (q (w 0x296444c41518afa 0x138c1f483bd1122 0x54435b86b90bd6 0x19740f4853f03a6) (w 0x1b846e486cf0966 0x55444a82d30146 0x7f42ad873d0136 0x33ec500409b81d6))))) (q (q (q (q (w 0x117c44741519156 0x1154271415585a6 0x1c9c12786b90c86 0x1d041aa877d132e) (w 0x74e44b855b0d9e 0x225a10fcb61162d 0x7f4075855b063e 0x20240af8a9e844b)) (q (w 0x87e4f2821e84fb 0x27941ce8257109d 0x229473a82930af2 0x226419980691142) (w 0x1a455682068507 0xbac0c6889905bf 0x3ac29f88910506 0x3ea04dc2250136))) (q (q (w 0x142404d40fb83da 0x15f43cc409b83fa 0x15ac685887b059e 0xa0e04d80eb03fa) (w 0x20a18fc22b0965 0x33340c38df10086 0x225c16782b7171e 0x1cf46e4831f0412)) (q (w 0x7f42ad80a30bf2 0xa0c096809b01d6 0x14240fe80eb03a6 0xa3c32c41d383fa) (w 0x1ef46a187c11096 0xbbc0ec83330f6e 0xf416182cb04c6 0xc1418085390af2)))) (q (q (q (w 0x1b3c07883691826 0x7d407580a30b92 0x74e29f81d30136 0x223a141c6e11c69) (w 0x82444a828318fa 0x31e42be835906a2 0x3ac05186cf03a6 0x794141409b8136)) (q (w 0x1b042dd872883a7 0x82617582ef0d76 0x2942141c3e10b89 0x1a9c2f686331812) (w 0x2ab46a1431f8b3e 0xc7a1a2c2251122 0xccc4f283450e7a 0x3ac2ad809b0146))) (q (q (w 0x156c367820903fa 0x82604d81fd01d6 0x14fc13e81551129 0x26c2ad831f1122) (w 0x279419982090146 0x5560fe822501d6 0x542141c1b70505 0x546462857d05a6)) (q (w 0x223a18fcdad10e5 0xb4c555800f1b5a 0x21c413e88950dc2 0x1c6c38b828302a2) (w 0xccc4f281550e7a 0x3ac286859f0d9e 0x28c04d81fd044a 0x31d400741558412))))))) (q (q (q (q (q (q (w 0x1bec1c48cfb1556 0x1b84169822d1156 0x1b3c46281510afa 0x546051809b0b3e) (w 0x2ec007857d063d 0x95c69887b70eae 0x26aa13ec8790b92 0x1bec394861b0b6e)) (q (w 0x1640e0827d045a 0xb4c10381ff00c2 0x222443c82930dc2 0x356c051859f0d9e) (w 0x6dc0a8818d0ab6 0xb7c075809b0366 0x6340d981b702a2 0x8240aa8d5b05d6))) (q (q (w 0x894075850d0ab6 0x54644c809b03fa 0x1b3c2ad8325112d 0x26c0fe815101d6) (w 0x17cc07f887082ab 0x5542868d67112a 0x26c0a880eb03fa 0x229c04dcb8b0146)) (q (w 0x3ae622829a8147 0x81a0a8c50b0145 0xa4c5d181a30b56 0x5ac42a41558926) (w 0x89619983a28413 0x138213ec65b16e1 0x540ff42df8e6e 0xc7e0e18e8e802b)))) (q (q (q (w 0x1032192c4470c59 0xc4c32d84f115da 0x30d21a2c5e30bce 0xb1406680d3063e) (w 0x178402681ee86a3 0x2cd45b243618bc6 0x2c3a1c4cb751602 0xa5c132427184e2)) (q (w 0x3d404d889a852f 0xfde07a889c87eb 0x115647e809b11fd 0x11f609a8ca90841) (w 0xc5a24ec4f51135 0xd5c393404d809a 0x1a9471f44af8c76 0x12f66db88a68967))) (q (q (w 0x22720a8c1511135 0x54444d84e189ea 0x2a9c12c820682a3 0x86a273c19700d2) (w 0x317a274cdf10106 0x3acc39a45118786 0x164e23b86908a7f 0x2ca22dcc3f702a1)) (q (w 0x29c22ddc3e90c92 0x17aa2e6c151169e 0x1732313c59f1ad6 0x2d544b945178a2e) (w 0x1a0607a893110ca 0x2474341c57d1169 0x1c843578b368d3b 0x1a74340861b136a))))) (q (q (q (q (w 0x9c41dc84b304fe 0x140411183d90706 0x160c3c883431722 0x14342e681850e82) (w 0x1b3459942238b9a 0x19c58583c3125a 0x24c4432890f092e 0x145c28c80f5119a)) (q (w 0x1d041a18b910f22 0x248a1ecc5cd030a 0x2d8c4318b1f131e 0x3d448689251196) (w 0x1a041ec891c8d03 0x1d041a18b91169e 0x145c111855b0f22 0x14042c185cd030a))) (q (q (w 0xde418242238b9a 0xf6600981348687 0x145e144833f0745 0x173619f83370c8d) (w 0x1a0668b8c150f85 0xcc234ec35712d1 0x339a198c6fb069e 0x2cbc54d46a78682)) (q (w 0xd42eb46b5836e 0x1aee61c81350066 0x135416d811b0195 0x1af653283a08197) (w 0x4d41658033146d 0x1af4180830507b2 0x3d447640339816 0xc47f46bd91de)))) (q (q (q (w 0x2cca38bc4550e0b 0x123c5e5471b892e 0x1c862f785c2891f 0x7a4418827917f1) (w 0xcf46ee472d844e 0x1e6619e839c8f23 0x31f2404c5fd1aad 0x277a412cdf1055e)) (q (w 0x37343e8484f804a 0x1f4608381e50432 0x214607a809b123d 0x28b242cc33d05d1) (w 0x32341fc485b8c02 0x312c11a81fe90c7 0x18cc5c948658326 0xafe22282be90eb))) (q (q (w 0x160243bc4490a75 0xfb420d4827904e 0x18fc2e24879998e 0x34406c845c9157) (w 0x11a44c8445d858a 0x230e0688ebc915b 0x23160ea83f30bb1 0x103a464c14d0b19)) (q (w 0x311414c440f88e2 0xefc311894c91a3 0x175465e85d291a7 0x235e0e58a6691ab) (w 0x30f246cc61b1419 0x28846a148db86f2 0x154246ec6ef06d2 0x237e41180d70ae6)))))) (q (q (q (q (q (w 0x1b8c0908385062d 0x234e2a788d291c3 0x238e06780d50ebd 0x179c2f082750cc9) (w 0x23ce3fe88d491cb 0x14f421d48f594fe 0x24fe2cf84050d86 0x13463b284d10659)) (q (w 0x2f1a4a6c0cd0ead 0x32d2145c28b1c12 0x25b24b9c59b1d72 0x25d426f496d82d6) (w 0x17c02b82c8931f 0x265e345874e8593 0x12244d5c54d0b19 0x9f6202827c9387))) (q (q (w 0x277e36e874510b5 0x320a4feca0b1df5 0xe409a4a0180d2 0x1a423e4a0b80ae) (w 0x8f411a83a29423 0x28b602b8a409443 0x34c520c339063d 0xc0c4f686a7019a)) (q (w 0x119424f4a47858a 0x10fc1e9449f8b1a 0x1b1c2cf872094a3 0x29961aa8d4c8e43) (w 0x29c62a5805d0b19 0xc12256c63d0959 0x314c47a463d86d2 0x23cc3e148f59426)))) (q (q (q (w 0x2a7e1498e2e91e7 0x13c43968af117f1 0x1a142a88706954b 0x2bf41188c4a958f) (w 0x115c4274ae78c42 0x213e0d785bf0b86 0xc7a575c05f0845 0xddc5e84af58596)) (q (w 0x124c3384afb86e2 0x2c3e36e8c0c95fb 0x340a589c28d0ced 0xcb45034b178d8e) (w 0x53e0a7897a865b 0xa9e1538b6d17a9 0x2b213ec6df04f9 0x1b8c2794a078c6a))) (q (q (w 0x15c3ad4b1f8242 0xda457d4b2980be 0x16c00c80a895f7 0x2a63258afe8033) (w 0xa9a57fc82d1985 0xc2427942a78e7e 0x9d42f34b358d82 0x1b7c200859f0be2)) (q (w 0x3afa13ac6630cca 0x159c47a440192b2 0xac615888308cc7 0x9f247ac3bf13c1) (w 0xff420f427d8bda 0x108c01a83fc93c3 0x3545fd4b378836 0x14c40608d969677))))) (q (q (q (q (w 0x2d660b489be969b 0x1b8c16d811b0625 0x2d8e302868e96c3 0xe822dac2370b69) (w 0xcc5ac8b658466 0x255a5b7c16906d2 0xf84628495782ce 0x9e43324b718da6)) (q (w 0x2c5435d8a3696e7 0x11641f14b158b36 0x34c4a644598052 0xc8c1228d90929b) (w 0x2e0e0d58b7e96eb 0x2e2e50e869b0d4d 0x357a3f0c1c10fc1 0x39c3ad4b918242))) (q (q (w 0x100c77b40e181c2 0xc8c4cf4b938dc2 0x2ec40638b4a9763 0xc9c4cf40c78daa) (w 0x167c37080c70d86 0xbca063c6d505a6 0x94e0d985bf04a6 0xb4c2cf81e9045a)) (q (w 0x94a5d8c0c70daa 0x2d0c11642538daa 0x31c5d885e304a6 0x31e169859f0dc2) (w 0x21125d8ca711321 0x167c37081ed15da 0x2d04063800f05a6 0x1b5467840c785a6)))) (q (q (q (w 0x1b842058ef6908b 0x31c2f688a4977f 0xcac31f86fe9797 0x134c507432b886e) (w 0x10ec1ef88aa89a7 0x3a31fc6d5036e 0x2d044dc48ab96c2 0x176c16986e116c2)) (q (w 0xe140934a0f818e 0x1b846b68aed0626 0x131c2754aed85a6 0x1fbc3fb87d71a0e) (w 0x7c528848b0906 0xa4c52c8e511432 0x35b45448ef8898f 0xb4c43f84c711fa))) (q (q (w 0xc4a275c91d07d2 0x24342758cff1376 0xb4c37085a31196 0x176c2f985f10daa) (w 0x26e2275ca0f018e 0x28ce1698cff1466 0x229c5eac0031139 0x2204728890e97b3)) (q (w 0x2f625eec003119a 0x13ac50780c70bde 0x220452c890e89d7 0xc4a44bed919a) (w 0x283c27589251262 0x13ae06385ef0bda 0x31f418b804b0829 0x252616981b70366)))))))) (q (q (q (q (q (q (q (w 0x2bb44c98b3d1ad9 0x131c4384a0f85a6 0x13641f485a31132 0x28cc5e584eb1122) (w 0x17cc2f886e10bb6 0x1406e44c7818e 0x1e14339826303b6 0x1fbc3fb861b0f6a)) (q (w 0x63400f8a510b8a 0xef45338e511432 0x22044878bed0526 0x168c17b84c7119a) (w 0x17c4170859f0b92 0x13ac26c83e90be6 0x31c2ed86e11466 0x35c2002cbcb0daa))) (q (q (w 0x1fbc1e98001003e 0x131e3ed87d70f6e 0x186c45889490b89 0x120c2638e930aea) (w 0x29641de8a190916 0x23ec47f890b00d2 0x21ec48488c708aa 0xbdc5078bcb000a)) (q (w 0x1b542cf85c90b46 0xfa42f985ef0be2 0x1b8406385db1466 0x10ea002c4eb09b2) (w 0x2dc4141853708b6 0x25240a244c78daa 0x14f41ed832b0b8a 0x1d942688d5d127e)))) (q (q (q (w 0x1b0c263800f0236 0x142058405099a 0x167c37085db09d6 0x1606386d505a6) (w 0x140a2c11b09e5 0x3532195c6e1099a 0xa0c179871908b6 0xa0e36a8b71036e)) (q (w 0x116e370812309e5 0x116c141832b001d 0x167c37084cd0d86 0x31c2f686d505a6) (w 0xd641794283800a 0x189a195c6d50366 0xd34540845b9686 0xb4c370899f1512))) (q (q (w 0x8b21a6c0050daa 0x264c544832708b6 0x1b54555800505a6 0x1992193c59f0dc2) (w 0x229a22dc6ff0872 0x3ea263c0c70bde 0x287c49840fb8dc2 0x2a0453944d1919a)) (q (w 0x242a275c6d51df2 0x1924484871712f6 0x25ec454453786be 0x1ee40ed84d08a7b) (w 0x24c45368069033a 0x14f404d88cd121e 0x25ec74187350dea 0x14dc5b98461114e))))) (q (q (q (q (w 0xbdc1af827909d6 0x17b42f985c90b46 0x7b42f58649005e 0xa0c002859f0dc2) (w 0x67606385f10bde 0xc3a0edc15f111d 0x1b840f682d3033a 0xd7c07d824a833b)) (q (w 0x220404d888d12f6 0x31c2f7819d1116 0x7b42f586490506 0x1b842cf82d3000a) (w 0x6760888b3881f7 0x3a07dc2d301f6 0x3ee19380fb19fe 0x3c141c1231671))) (q (q (w 0x135419680ca864f 0xc16986e1113a 0x3a065c6d50b3e 0x6761698cff033a) (w 0x634007812317b9 0x1b5416982f11682 0x17cc5e582930be2 0xcb6065819d018e)) (q (w 0x35740e08a6710e1 0xbcc199839d06be 0x134614986d505a6 0xc5e2f58b73062d) (w 0x3c02881c1009e 0x6340db820703fe 0x17b4169859f0dc2 0x2f62027c005018e)))) (q (q (q (w 0x674196804f09a2 0xa4c06385ef0196 0x2464063404f9796 0x17cc448404f809e) (w 0x226c02780c70197 0xd3444b404f81f6 0x26ec1c6404f809e 0xd3436a86e119fe)) (q (w 0x17bc02788a6833b 0x7a441c404f818e 0x17ac3308c60865b 0x3c0db863f065a) (w 0x167c37084d30246 0x13c00286d505a6 0x21fc07a8880865b 0x13461fb889a869b))) (q (q (w 0xcb602780fb065a 0x3ec196811b09a1 0x2f5444d432d809e 0x14dc26a84f28a6f) (w 0x1407d84c7065a 0x7b418b453d8dc2 0x14dc269863f001e 0x1407d84c7065a)) (q (w 0x1b5402780c70bda 0x14f4370859f05a6 0x1b540d98f14862f 0x1c8c2c7872889a7) (w 0x14f42db82f28a7b 0x1ae4169866113ca 0x14dc18b86e109e6 0x1b5407d804f065a)))))) (q (q (q (q (q (w 0xc5e26380c7000a 0x17ac0f489e505dd 0x1b540278005062e 0x149c370859f05a6) (w 0x17c42f780fb033a 0x273c5784005818e 0x31e1e189cc809f 0x19b4236852b13a9)) (q (w 0x11241ce873504ba 0xcf44af86ef199e 0x1c2c18c846e81f7 0x29a443a419d8e0e) (w 0x274a18bc633015a 0x257c384870f0892 0x1bbc385852b0dde 0x10b2196c97b08da))) (q (q (w 0x4bc1cf442d8d42 0x131e6038f2288df 0x14f67018c1d14b9 0xcfc1ce82350e11) (w 0x28342218d948aeb 0x3c4182458f857e 0x176e3628da28b8b 0x264a04ec5c90139)) (q (w 0x1b341ea45eb8dae 0xcc61c0833087ab 0x13aa1c0c6e318e5 0x1cfc25144eb8706) (w 0x17ce086864c8947 0x263a1c4c7490711 0x1b5417946278786 0xd1637083448c7f)))) (q (q (q (w 0x2aa164c0690591 0x7d438d40ab8872 0xb6c1ca800e8c9b 0x1b1677c87d4872b) (w 0x1a3c2f1826b06c1 0x1c5e19989c68e1f 0x1f1238ccf1b0d45 0x167c36a8767035a)) (q (w 0x271411c89ec8e37 0x1bbc56342398682 0x28ba391c7d7103e 0x14ac38547658e8a) (w 0x15c2aa46f18de2 0x5a42198bfd00be 0x15562a485430a96 0x1e165fe805711cd))) (q (q (w 0x23f23dacef9061d 0xc02382c9090e0a 0x25da18dc31b0632 0x1f1636f859f0be2) (w 0x6dc0d684250e1d 0x313c2cf86df0bc2 0x109636a85ed015a 0x1c3e07a809b1245)) (q (w 0x1afc16c81f90459 0x226c04e88a883f3 0x97c13385d8813b 0x1084528841e8bb3) (w 0x4a46d487d48fdf 0xa5a094c00b15b6 0x1034472429782ca 0x79453a83449073))))) (q (q (q (q (w 0x29d45528e0c868b 0x211c4c18b8f08ee 0x79435f82d912a6 0x10d4004898488ef) (w 0x22362cf88e51752 0x232463c2d3136d 0x34c62d490988a6 0x2e5c4de843a9233)) (q (w 0x150415f87250df2 0x2f143a8898d0b1a 0xff470186691426 0x1f6c3ff884b087a) (w 0x7643db87bb0f7a 0x36fc741856f0382 0x1b9c2c188a917c2 0x159c2b583330722))) (q (q (w 0x2dbc07689190466 0xda46058265183a 0xafe2e4816916b2 0x2644342854d0e0d) (w 0x25ec19b856f0a7a 0x30742e482bf0dde 0x99411983690ace 0xafe4518b5902d2)) (q (w 0x14f62a3854f1845 0xdfa392c8e71909 0x2f144d5437f83ca 0x15a62b485650866) (w 0x1eee3158e3b1389 0x30da3dec6291d09 0x2b8c211415d82ba 0x2a74180484b8782)))) (q (q (q (w 0x24fe47187c69233 0x2eda4a4c9f10e0d 0x19246a749778d3e 0x10ca4c1c4931a02) (w 0x18b472647858f0a 0x1e24c6c83d0866 0x28844e24079834e 0x676377819c834f)) (q (w 0x7e24c7c6d3189d 0x29c25041f98d5a 0xf409a82050b12 0x1ff440783fd0076) (w 0x29642318a7f0fae 0xf0c0348c271ce6 0x18dc5b143fd97ae 0x203e2a088d88d5b))) (q (q (w 0x2c4a4c9c7c91319 0x1a6447a49ab8c4a 0x26f62b38684936f 0x387a0f9c04103e5) (w 0x8d446849c780ca 0x389a468c6710cea 0x11e402349cd81e2 0x114c04c84ba808f)) (q (w 0x24403680b7015e 0x9dc48480b68133 0xed2057c227054a 0x3292152c3550e76) (w 0x114e1aa86d11772 0x174a484ca811125 0x111453145d388d2 0x72c64f8734939f))))))) (q (q (q (q (q (q (w 0xfbc0b749d386d2 0x283e04d88a882df 0x37ba509c3c70b59 0x6cc1754a1f939a) (w 0x28ce1c389691502 0x29b2528c4e5006d 0x1dc45e34a5d8eb6 0x167c2f6884494c7)) (q (w 0xb2c1b88320908b 0x10b407e4a698dee 0x10b60b483a281fb 0x29b60f28cdf1ad9) (w 0x3582539c2cd15e9 0x4ac4954a9d85a6 0x114c1dd412b949e 0x33dc454435586aa))) (q (q (w 0x2b8e28185dc958f 0x22621fbc3f71151 0x29ee44c8a7b15c6 0x80a576c5031139) (w 0x38c07687af0262 0x72c4fd8ccb06e2 0x2c4e1bb8cbe95eb 0x2f3a134cc1d04d1)) (q (w 0x65c5234b3d8672 0x2d8e537889a948f 0x2dbe28484fd0a6d 0x224a5b8c0d71239) (w 0xfc18647ab8f56 0x18d430a4b8f8082 0x22625cbc6930d22 0xacc1d84b6f96de)))) (q (q (q (w 0xace1c2810d1e16 0x15ac4478c0f1139 0xbaa5d4c8930ae2 0x2ea444f41b18362) (w 0xb8420b4ba996de 0x15c443944178a0a 0x2ee62b888ba976f 0x24aa387c70f125d)) (q (w 0x5e444e4bcb90a2 0x2f661fa889c979f 0x2f763e087e906f9 0x19925f6c50b0e9d) (w 0xf6c3224bfb8e8a 0x167c36387210b7e 0x28ba1edc1b90bde 0xc5c4b24c078e76))) (q (q (w 0x16fc0db8a5692cb 0x10d44ee864507c6 0x178411381eb081a 0x7ae2cf83610bc6) (w 0x167c3b3842b0e35 0x34c732442b8bde 0x1d9e36389648e37 0x257216fc2df0852)) (q (w 0xd12214c679079a 0x2f8c515867f03f2 0x33f20fcc59f0bde 0x21621a2c1ed0ef2) (w 0x63400288930586 0x257636c8d1e8ef3 0x3e4188835f1ad1 0x1e443bc895d001e))))) (q (q (q (q (w 0x19ec51c85bf0056 0x167c0dd86c70db2 0x2c5c00288930bde 0x15ac55d88a910e2) (w 0x1de64c188cc81f3 0x2c5a4aec0cd1bcd 0xe442c189658e9e 0x20422040f981f2)) (q (w 0x1b6422d8aaa8103 0x8a4113859f0d8e 0x295a1edc00507b6 0x364c0dd4a2b8c8a) (w 0x12ea51cc5ef0b3e 0x28e405944bb88e6 0x17bc2cf81bb0976 0x5e457644bb8b06))) (q (q (w 0x20251cc00501f2 0x167c0f28d79154a 0x177c5524be38bde 0x20c44e88a8e8bbf) (w 0x12ec2778b271e16 0x1c4c15e84bb991e 0x9401485bf1496 0x2c5c1c886c71542)) (q (w 0x2c2c1851f177e 0x3e45f1800519a6 0x12ea014c59f0bde 0x1c4c6b2802316be) (w 0xa467c87210c82 0x7a421a8cd3166a 0x147c2ef85e711ca 0x6ec2c186d9162e)))) (q (q (q (w 0x3e41c885ef0b3e 0xa651c800517c6 0x2224492800514dd 0x133a014c8950052) (w 0x1cb45258665036a 0x15c445b810d1e16 0x141c44d8be301ea 0x6ec00280290a36)) (q (w 0x225407c85ef0b3e 0x2f8c3bc890e8053 0x1407c81791262 0xa4289850f09f2) (w 0x36f416f4029912a 0x225400280f90052 0x22544ef8029912e 0x27ac1ed800e81f3))) (q (q (w 0x2fec578843519fa 0x2c5c39d85ef0b3e 0x2b641a2840c836b 0x6d40f4866104f2) (w 0x2d8c0dac4f90a1e 0x17bc2cf81bb000a 0x7a6014889501f2 0xaf62f7847714d9)) (q (w 0xb7e2838b0f176d 0x26141a2c51b1329 0x1b0c16f84d70016 0x10e4515822908b6) (w 0x1b645a18bfb086a 0x6ec15e81b5000a 0x17bc58b873b0b3e 0x2441c42df8d8e)))))) (q (q (q (q (q (w 0x277412781b9086a 0x1b1c36c8cf90e42 0x293a0dcc5ef0b3e 0x179c18483071a1a) (w 0x2fec578843908f6 0x1b641ef8a2b044e 0x167c0dd80050d8e 0xaf458b873b0bde)) (q (w 0x199216cc2d905b6 0x26144dd84350e5a 0xd1428f81b905b2 0xaf40da8583000a) (w 0x2c5c39d859f0376 0x6d616f86c70bde 0x6d42ef8b350bcd 0xa415e81e905be))) (q (q (w 0x167c36c81bb01f2 0x227a014c8950bde 0x394207ccb170e8e 0x35c48f41b58526) (w 0x224c28384ff1106 0x2254014800509f2 0x24ac0bc874e83d3 0x92c06b8682857b)) (q (w 0xc1c58b859502ae 0x135c37f86c30612 0xf8c515800b0452 0x6e421a843908f2) (w 0x1b1c28585151c62 0x7b42f080051126 0x167c36c85ef0bc6 0x2c3445241ed913e)))) (q (q (q (w 0x2cc44c88551122 0xac01285bf0492 0x11cc23d8a2b130a 0x1b1c36c88e5086a) (w 0x11641de85ef0b3e 0x145428580050372 0x295c22b8a2a8493 0x6e41248af1044e)) (q (w 0x17bc2cf86c70a2a 0x1d3c58441b9800a 0x168c2e481ed0372 0xa40f480f90d8e) (w 0x142c5b841b9912a 0x224c0dc88811256 0xa444a81e9000a 0x6e428c89648373))) (q (q (w 0x24aa07cc02901f2 0x144c0dcc89b01ea 0x7a407c8bcf0a32 0x3e644a8029000a) (w 0x3e444f86c715a9 0x2e4c1ca40298052 0x382c0fc8be314da 0x167c2f788950052)) (q (w 0x9bc53a40298d8e 0x17f436c88470bc6 0x1cc20a40f983ca 0x79403c824315ae) (w 0xffa039c6bf0faa 0x31f41608adb07ce 0x10d40f283a500e6 0x1afc5a187d50cca))))) (q (q (q (q (w 0x1b144cb81be80e7 0x3c08b812a80f3 0x7940398df11366 0x145428d86d90a1e) (w 0x3e428184411b66 0x9b403c40738bfa 0x4a4404821b0486 0x1cc4d18403084e)) (q (w 0x110407c86bf0faa 0x36cc28d85150a06 0x178a039c1e50bfa 0x1aa4259884704f6) (w 0x17f436c807300f3 0x1b6403c407383ca 0x20203cc1e50bfa 0xc3435f884709e2))) (q (q (w 0x17f40f286d9061e 0x190c2b087288103 0xe945ba8ad70e9e 0x13fc4d889e31be2) (w 0x36cc0f286d909f2 0x1adc5b98439086a 0x2bc442386bf1abe 0x1cc03c808104f2)) (q (w 0x243a07cc5fd0052 0xaf40bc89311bd6 0x9fc3a7868b0e9e 0x24b42be88ba8253) (w 0x243c2be88b28257 0x23fa095c12b1a12 0x31f409541e990d6 0x226c176818d0486)))) (q (q (q (w 0x2dd4094850b0b32 0x3e436c81e5074a 0x9e457888470d7e 0x1e46d980810c92) (w 0x4ae2fe802900e6 0x9fc040835f0f31 0x1e46d987391152 0x7b644985fd00e6)) (q (w 0x4ac0f681e911f9 0x1b641d281290a16 0x9e43248db303ca 0xa403980790102) (w 0x2d207cc0f90bfa 0x4a656b824d074e 0x8b40df83230f61 0x20c00781170252))) (q (q (w 0x37c410a821b007e 0x30846d981e501f2 0x1afc6af8b7308f6 0x20413c8af1108e) (w 0x17f4014807300f2 0x10240138aae807f 0x4441bf821b001e 0x41c08681370272)) (q (w 0x1afc6af803f0fa2 0x2bc4610847b108e 0x17f40f2827916e6 0xfe01480730102) (w 0x86c01380b10811 0x4dc09c89b906fe 0x7943e88107021a 0x7b45e7874e81f3))))))))) (q (q (q (q (q (q (q (q (w 0x17f403c8db3074a 0x2fb2083c6d903ca 0x7a447f88fd02f2 0x36cc1d2899f020e) (w 0x2dd436c81e50bfa 0x3e403980790102 0x13c4206847108f2 0x17f403980810096)) (q (w 0x16540c441078db2 0x45c09486c50042 0x37c410a84e9001e 0x79436c80f9020e) (w 0x11c421a80811b66 0x1e4278840d08f2 0x254c02580730bfa 0x79401f89a317f2))) (q (q (w 0x8644a85fd0052 0x224201fcc9919c5 0xcfc3e440738042 0x23ec4a788fc80f3) (w 0x117c54040f99206 0x241e580f9024e 0xbbc676818d0016 0x8436c84ff16fe)) (q (w 0xa41698a03025a 0x142c36588950a2a 0x2dfc55f8bb481f3 0xe4416986cb0e02) (w 0x225436c80f90526 0x37ca010c0211122 0x280c01088930a16 0x22a427f84d08043)))) (q (q (q (w 0x86452850b0042 0x2f9a07cc3831691 0x141c43841078eb6 0x2484554890c8223) (w 0x224c18681c101ae 0x13e42818c0f070a 0x225403981111566 0x55447e41278052)) (q (w 0xdc449412980d2 0x4de01b8a6e8257 0x1cc014811109ca 0x2484094890c82ab) (w 0x140c09384f902aa 0x44403988a50052 0x65c0da8c9c824f 0x294444988991476))) (q (q (w 0xa42818111114a 0x444272813700e6 0x2a02039c0730052 0x4a616987ed01f2) (w 0x48427c80d71529 0x1cc09488930222 0x1ce2ee8895024e 0x860398021113d)) (q (w 0x1464039ca3d1135 0x142c44a8b811126 0x227c01085f50e86 0x1ca094c5dd024f) (w 0x22545c088930a0e 0x4a401086c90bea 0x4a6281812882ab 0x1a45538a0b0f05))))) (q (q (q (q (w 0x10a20c4c0cd01a6 0x55467941b59006 0x8453e81558042 0x196c20285e4837f) (w 0x2efc33f899a83d3 0x49c01085f50376 0x6ee44a8b6102aa 0x49c014813710e1)) (q (w 0x2e0c19341ed9122 0x22540f28b6105a6 0x2e4435f81ba83f3 0x1e4406b88730377) (w 0x49c0f281f91126 0x22740f681bf112a 0x13e448641ed9576 0x6220fcc1ed121e))) (q (q (w 0x9260b48189832e 0x172401b88931476 0x49c0df81ed0052 0x92e0fc88711122) (w 0x220446682490255 0xa42e4824b125a 0xa60fc81bf024e 0x1b2c1698abf03a5)) (q (w 0x5543a287371126 0x3a0e9c8950042 0x45c08e8081104a 0x842fa8441116e) (w 0x22d2040c89503ca 0x1e4404084f90376 0x225409381e503a6 0xa2040c1ed037e)))) (q (q (q (w 0xa60f68081157a 0x840aa87371151 0x15ac09340218052 0x2642010c1290042) (w 0x17d43b2402980ba 0xb5c179405d8db2 0x49e33d85be8103 0x17f42cf884f0855)) (q (w 0xcbc74b41298dd2 0x6ee2ee8a6a82ab 0x6ea0dfc03908b9 0x6fc17f41bb8222) (w 0x227a0dfc2c50602 0x29cc18241d389fe 0xb1475d41ed8602 0x9261a08a4083f3))) (q (q (w 0x2702125cac30e41 0x3afa126c8891a5e 0xa54103426d8dde 0x2c4123808c84df) (w 0x3c8c51340b1816e 0x107c1f583f10eb6 0xa2a123c0d5019e 0x9e601081bb06d2)) (q (w 0x9ee30e8c490eea 0x18f213cc3c704f1 0x3c413d82790392 0x2b1c49081bb0042) (w 0x8ac1b04279924a 0x10dc647804f0dfe 0x167c007898505ae 0x8417b86cb111a)))))) (q (q (q (q (q (w 0x1bd4413404f8db2 0xa2e75f802084f7 0x2b5215ec649112e 0x147c160c8930d96) (w 0x92a16cc1bb025a 0x23fa125c5ef0b3e 0x7aa16fc8fd01ea 0x22a409486ef057a)) (q (w 0x147c16c8b170e72 0x4b401082f70db2 0x17bc44986cb0376 0xa2e377828a83d7) (w 0x19242f181c10b89 0x6e445483690516 0x7ac28a89011256 0x167c0dd80210db2))) (q (q (w 0x28da0f5c1d30bde 0x19e460583cf01aa 0x1792145c369172a 0xfa41b486491d5e) (w 0x17ec377857b1d7e 0x24ac01080f11152 0x240428f81b90376 0x6e60e981bb025a)) (q (w 0xfac26084c7144d 0x15ec60881bb07e2 0x2bba15ec0210376 0xf0c4d08b070666) (w 0xfdc15e889c85b3 0x74c0f581b91142 0x9e4160891e8373 0x247c28a890d123a)))) (q (q (q (w 0x1ecc50e819e84f3 0x1a7c65b85af0866 0x1874509861d0dde 0x15e42b983010d3e) (w 0x1ce449288a906d2 0x232c2fe8a2f15aa 0x1454078890d04f2 0x23f448f891d1242)) (q (w 0x1b640f581d30372 0x224c36581bb0042 0x240427f88fe833f 0x67e69e819e8373) (w 0x92c2df8d4d05d5 0x13b4205804f036e 0x2c5c450404f911a 0x1a412341d38e8e))) (q (q (w 0x74c1e184c10376 0x67c44f8b4f1152 0x1b2c24d88911126 0x224c0cf889f0e8e) (w 0x226c44f85151132 0x13fc44e889f0a16 0x13c28f419f913e 0x4b401082f70db2)) (q (w 0x67c2c186cb0376 0x1cec2f7859f00ba 0x19c2027c893162e 0xddc2b785670d0a) (w 0x1bbc24987351a2a 0x13c27c88a91262 0x2c5c680873b0c92 0x6ec01081f5006e))))) (q (q (q (q (w 0x224c02e8411033e 0x2934452404f9122 0x22a4449805d033e 0x4a444d88a10bb6) (w 0x1b2c02e85db0936 0x13e0278a851126 0x13c02ec56b033d 0x22e045886c809f)) (q (w 0x15bc0b48555142d 0x6b40938d008253 0x28bc0cf86cb0b3e 0x49e2fe86d91126) (w 0x67c02789e71545 0x224401081bb01e2 0x9b445441d3913a 0x67c68086490042))) (q (q (w 0x7ac3b388a483d7 0xdc4c184f90822 0x224c0dd81d309ca 0x22440278897033e) (w 0x1ec412b87c6806f 0xccc19b833f1932 0x225c45489bf17ae 0x226a0e9c8a113ce)) (q (w 0x49c52481d31532 0x6ec02786cb0042 0xdc36c8893033e 0x226c09488a4806f) (w 0x67c01b85dd09f2 0x13c44b80210376 0x17457688988043 0x189453c40218042)))) (q (q (q (w 0x1a1201bc30103da 0x140c44c404f8ca2 0xb845b181ba80bb 0x49e27c80218042) (w 0xb1417482490605 0x67e39788a08253 0x22720e9c3410f85 0xd443e14127824e)) (q (w 0x3c418181c303d7 0x1f5c10b4247858a 0x49e2b58126842f 0x91a010c50b0041) (w 0x7aa123c2c50d4e 0x227a0f5c2c50d4e 0x228c010c1270042 0x228c72a88a4824f))) (q (q (w 0x27c43974249912a 0x187431180168497 0x6cc1a982ec84db 0x23240a5895a84f3) (w 0xb061778892857b 0x24fa177c0e9138d 0xed2179c1d103aa 0x1cba183c3b90a3a)) (q (w 0xddc39143098a76 0x25ec68a8ea30af2 0x2832191c6ef0ae6 0x152c2c78ab50112) (w 0x2262b785670dde 0x10020d3c1a71d49 0x2df4449432786d2 0xb5e16b8892868b))))))) (q (q (q (q (q (q (w 0x19d21a8c7ed1125 0x25721b0c653142a 0xcbc19c82c7183e 0x2f7c1d0437f8dde) (w 0xe9639f84ae872b 0x108a1d3c1cb143d 0x224a1dac9cf0916 0xbb444941a5834a)) (q (w 0xbc6178889285db 0x224a18ac3151125 0xbac449435386a6 0xf6e368889285d7) (w 0x224a1efc6d71125 0x6ac44943e78daa 0xb4e16988928357 0x224a16ac2d51125))) (q (q (w 0x6cc44941ad835a 0x6de0db88928367 0x224a1acc3591125 0x2dfc44943eb94aa) (w 0xffe5c0889287ef 0x224a200cb211125 0x2a2444944039052 0x103655f88928813)) (q (w 0x224a20ac9e51125 0x2d14449438d871a 0x10a65a08892884f 0x224a215cb2f1125) (w 0x2e6444942f585ea 0x110641a88928873 0x224a22dcbdb1125 0x303c449445d933e)))) (q (q (q (w 0x11de62b889288bf 0x224a23cc77d1125 0x2d9c449449b959a 0x12ce6908892895f) (w 0x224a25dc9991125 0x34fc44944c19a36 0x133e6b18892898f 0x224a016c02d1125)) (q (w 0x33ac44944d7974a 0x13b65c4889289d3 0x224a277ce4f1125 0xf2c44944f19cc2) (w 0x143e5a588928797 0x224a28dc7971125 0xd24449451d989a 0x154e17085528693))) (q (q (w 0x224a167c2cf1125 0xe6c449455599ae 0x15864c088928737 0x224a2bdc8691125) (w 0x2d44449459592fe 0x177e67788928bb7 0x224a2f2c63f1125 0x87c44940ab8156)) (q (w 0x17be35a8892843f 0x5e21c4c3891125 0x2994449417985c2 0x17ae2f5889285c3) (w 0x224a275c4eb1125 0xcac449425384a6 0x134e26988928657 0x224a002c0051125))))) (q (q (q (q (w 0x231c4494425884a 0x17ee54e88928beb 0x224a1aac3551125 0x28cc44945fd8eca) (w 0xa9615288928c7b 0x224a040c0811125 0x114c44941b18362 0x18fe5d9889288a7)) (q (w 0x224a32dc8451125 0xb644494665995a 0x19ee603889285b3 0x248a13cc2791125) (w 0x209a33fc9270042 0x1a0e377873508da 0x1a2e23284690841 0x4041b783750f8d))) (q (q (w 0xdbe003875f0f16 0x1aa40e085bb0b81 0x63430d86750842 0x125c3268205077a) (w 0x19c585826f16aa 0x104433486e7052a 0x2c14210426f83ea 0xdc43d74375840a)) (q (w 0xc6450a8c9a892f 0x27146fa86731d26 0x16ee3778ea312f6 0x1aa633f80f5125d) (w 0x1e235ac42b0b85 0x392c1a54079866e 0x16ea1a5c61d0c4a 0xc9a361c64b0c3a)))) (q (q (q (w 0x1bbc70e46c58c96 0xf4431646c98596 0x1f1c74988370ebe 0xb2c2c78af30eba) (w 0xc1418085d103aa 0x1b2e605897b0cae 0xc8a368c7331b5d 0x25dc17f43238ad6)) (q (w 0x1b5e6ba897a8dab 0x26c35e822308a9 0x24d236cc4e510a2 0x1ba6494893d09ea) (w 0x88c47e84f508a9 0x23b427a88ee88ab 0x1156374889f08aa 0x115622a86d91151))) (q (q (w 0x337236cc0f51151 0x1ba611187410eda 0x219c5ad822913f9 0x2442114c20500ce) (w 0x48422d8229082e 0x23c44678b6d0dc6 0x1b64374892b1172 0xaac0b883b08453)) (q (w 0x2db4371812113fa 0x105e49588b911e2 0x217427e8d4911d5 0xedc15b82b511ee) (w 0x88c3a0876d16da 0x1b641148417113a 0x21ea114c4551152 0xc54480850101ae)))))) (q (q (q (q (q (w 0x22a416f81210dc6 0x8a445888e909b2 0x96c12f826708aa 0x95c1b5837b06ee) (w 0x9d4619422986be 0x9d60e586d484b7 0x189a16fc537114d 0x63c784437b832e)) (q (w 0x115639f8306882f 0x6236ac57f156d 0x1d8c14d808f0922 0x202c3e5877717ce) (w 0x18b200cc4cb100a 0xd844de408f8892 0xc1c34e8b008c5b 0xb0c17843078e7e))) (q (q (w 0x98c13389fa8d3b 0xec166810084cf 0x72c13a89c9060a 0xda43e18ab70f12) (w 0x3a540cb808e84eb 0xe22047c2211bca 0x26c44e438982fe 0x1bfe14287928dd3)) (q (w 0x142444f84f70bb9 0x12e025804c8e27 0x1702026c0f1074d 0x309420a43a7900e) (w 0x1a142dd45c18e3a 0x69e0d3839e8d0b 0x31c238ec0350ec5 0x15342a28235172a)))) (q (q (q (w 0x333c0b487810746 0x8d6377833d12be 0xa3c339823d0739 0x26444f88ee6873b) (w 0x1c8606b81be8ce7 0x3aca396c7fb166d 0x1cde32583610276 0x1d161df84890835)) (q (w 0x37523a7cb65073d 0x4c099875f1c4a 0x374c6518423098a 0x8f403183bf0912) (w 0x2ad40448a0d07e6 0x1bbc2b3856f0a96 0x1a5c3fd88d48ecb 0x1d9e5f287350f82))) (q (q (w 0x1db650a82591d65 0x5123bac1b705d9 0x2f420a2c6e309aa 0x3b418d8305039e) (w 0x27ec01c895a839f 0xd406c8e4089ab 0x1d145d18b37098a 0x1dde24983bf11ea)) (q (w 0x92a331c64b0cc5 0x28745e6810b1bea 0x1cb23bcc61d0dde 0x3384394472d8fb6) (w 0x16d2394c6ed0d2e 0x161459b45b5847a 0x30ec3ed85110ff6 0x29123bec56f0a92))))) (q (q (q (q (w 0x21c2231c42308c6 0x13f426847818a02 0x28c44e47838a12 0x14da051c4f50a16) (w 0x13ca3c5c0a30a02 0x1e2c4384791880a 0xd3427f888a8f17 0x13421a6c78b0146)) (q (w 0xd36051834d0a02 0x5461a680d702a1 0xd362ae85a10e4d 0x6160a881850aa9) (w 0x54459f87410c7d 0xb022aac89b0ab6 0xb5c2adc3db167e 0x16860d582ea8abb))) (q (q (w 0x108c32683c31109 0x21f4444885316d2 0x223a3c5c9d907b6 0x27643c5813501d2) (w 0xb3c2c8839a8f27 0xbd2167c1510e82 0xbd60a887410b22 0x1c9c25d86f90c05)) (q (w 0x223a1cdcb3f0e82 0x5fc3c9459186f2 0xd34301c15b030e 0x61427f839b0876) (w 0x12ec37c8b3f0f06 0x15543a0815105ea 0x18521a6c2cf1122 0x5fc34981250f22)))) (q (q (q (w 0x329432f800b0012 0x190c0de8213094e 0x2e12784350e82 0x15540c287830c05) (w 0xb3c448815109fe 0x6f650088a2824b 0x11cc238878b0bc2 0x16dc09285970952)) (q (w 0x63410f800b0c66 0x6143c182f708f2 0x2cfc5bb872709fe 0x12ec37d86b90d5e) (w 0x15543a0815105ea 0x22641a682cf1122 0x155426c84d10f06 0x49628584d08017))) (q (q (w 0x27ea0c2c0f113dd 0x9ba109c37712de 0x7d43738b330d4a 0x3a0c1b58646843f) (w 0x28743258bad1d46 0x192c20c424f8dde 0xbd65e68948859f 0x108c20d80130e39)) (q (w 0x4c01a8dd4869b 0x3ea1cdc4230836 0x38c3aa441986d2 0xddc11c8c88886b) (w 0x12a665888ec88f3 0x2fc225dcab91151 0x5ec1dc44d18076 0x88c47743b99776)))))))) (q (q (q (q (q (q (q (w 0x285462045558016 0x200c21981a700f2 0x1bbc0b58b110ace 0x87610e8890834f) (w 0x165e44e8501113d 0x22422dbcdd31325 0x2ae44af4603835a 0x196230ac4010666)) (q (w 0xa740e587cb103a 0x63439a86690406 0xeec175835f0e96 0x257c2b783330762) (w 0x1b9c2c18391173a 0x3074377827f0e02 0x144042809f1572 0x27e44884fb0c2a))) (q (q (w 0x13cc35586c10581 0x12ec4af83330ac2 0x4e404f80430e02 0x15c411f404389f6) (w 0x215a021c043013f 0x141402141398ae2 0xbaa021c597113a 0x185655c83bb9026)) (q (w 0x10c103818d09f6 0x22440288597113a 0x81e16b82f08087 0x285445d862913a9) (w 0x15bc2b88735141a 0x63410086ef0ace 0x1d2c33484bb0a3a 0x177c0428181163a)))) (q (q (q (w 0x13ac1a985c90802 0xe0c0e081f106be 0x4542fa845b1df2 0x160c44a82d308be) (w 0x14438088910dce 0x1042fa8894810b 0x22ba042c0850226 0x141404242018ae2)) (q (w 0x10e2cb889d0086 0x2272042c3530361 0x329c2c641b18a0a 0x2a5216bc15b0302) (w 0x12ec16b813d021e 0xb5e38084fb121a 0x3c5dc81b70775 0x44c543854b09e2))) (q (q (w 0xb5c09e810f0212 0x22e545808a8213 0x163409c8495150d 0x4240ad81770302) (w 0x10c0d882d70a96 0x2152021c597113a 0x228444c83c31656 0x2292084c5971122)) (q (w 0x224444c8855043e 0x4e62cb808b0212 0x2e5a0d8cef908b5 0x2dac18b844f15ba) (w 0x18fc6da83b302ee 0x114c3198355144a 0x160c08481390e7e 0x2cfc1ed86e70b2e))))) (q (q (q (q (w 0x42626c80431152 0x116a09cc73f06a9 0x24c057421f89d6 0x240368099071e) (w 0x9dc116406d8302 0x100404282eb004e 0xec422e806d001e 0x165c2c185951776)) (q (w 0x4e42ae8b3f07b6 0x10c45481090302 0x227427d889a804f 0x10c28280268087) (w 0x22c2c64027913a 0x1b626b88a08087 0x160c013802d0c29 0x1b454a40858b2e))) (q (q (w 0x257c1998d371132 0x2140d281ad1572 0x160c0168505056e 0x22a42cb8027113a) (w 0x1b62cb809f0272 0x168400781131b41 0x12ec042c55d167e 0xb604f8583005a)) (q (w 0xb40ad81810085 0x2aca021c0850a0a 0xb44af83330e56 0x22a437385830e96) (w 0x2274013806d0086 0x141c45340278b2e 0x109a013c89d004e 0x144c453402d822a)))) (q (q (q (w 0x227c2b580268087 0x146428682de80db 0x2442013c02709ca 0x1b2042c91f0e26) (w 0xddc3424027804e 0x15cc5d68d150af2 0x1c4448406d8c96 0x22e3ec8aba80e3)) (q (w 0x2f92049c2191121 0xa243e440998632 0x38f41cf83a306c6 0x11b455b409f8cf2) (w 0x1a6c084cebf015f 0x4e611487028227 0x3924717844304f5 0xa1c085813b0e6a))) (q (q (w 0x11a401e8de904be 0x6b631189a68303 0x12210cc021125d 0x12616982c11582) (w 0x227a0edc1db10e1 0x140416f425f9a5e 0x9ee28682778a32 0x10240c68c7d0305)) (q (w 0x60e16983e7099e 0x31f418986a50811 0xb5e1698b8f0082 0x95218cc163113d) (w 0x36ac13d811502c6 0x43613d8115021a 0x4f403a8209113d 0x1d6086827b02b6)))))) (q (q (q (q (q (w 0x95651486dd0795 0x257a1aac27b113d 0xe641c1c8a90976 0xe340e0820507b6) (w 0x14403e86e316c2 0xe4437282d7001e 0x82412a827b00ea 0x1f60ad810d027a)) (q (w 0x224403e818309d1 0xb4c17b86e5174e 0x4f4028816b00ea 0xc64086835502b6) (w 0x340a9407584f6 0x1832006c091023a 0x10418984ef0486 0xb4c00684370162))) (q (q (w 0x24463e811d0012 0x3a0c6a78180801b 0x192c1f280a9059e 0x12e425a88a51132) (w 0x94405a407d88fe 0x24403e800d048a 0x56c17b844b1146 0x31f4117835f04be)) (q (w 0x76c08e82d31672 0x344c03a887100ea 0x1d40ed815b023a 0x14dc56084b2801b) (w 0xc3457b86e303e2 0x396c44c40b5862a 0xf7c28480490af6 0x150405a81210a6e)))) (q (q (q (w 0x1c041c881f512be 0x14dc276800e816b 0xd72086c121022e 0x10242b0800f0282) (w 0x1acc371853709da 0xb4c08683150d4a 0x7c45608560821b 0x2d208ec315061a)) (q (w 0xccc25c80b904fe 0x1242bd844116f6 0xf7c21482c1114a 0x227429b800f049e) (w 0x228c08e8121022e 0x1c04086889105a6 0xe5c19640b58722 0xccc0c68c1f03fe))) (q (q (w 0x14dc1ef82c105e2 0x35b445081210382 0x2d42e480050a1e 0xb4c380810d1122) (w 0x1d412f81db0722 0xc5205ac44b001a 0x22a45ec86e30242 0x2d603a81db016a)) (q (w 0x2e616983db0691 0xff4086c4fd1131 0x172400288a10ef2 0x45e272889103e2) (w 0x18444138e731131 0x186c450868f17ae 0x195c45282f50d5a 0xab4451807d175a))))) (q (q (q (q (w 0x192423681170a36 0x2e445486ef12f6 0x139427a85f51136 0xd7c0a4839105ee) (w 0x1f663e822f0716 0x14dc5ec83df0819 0x2e4090807c8173 0xe44169844b016a)) (q (w 0x1d412f81db1a5e 0x3603a8871001a 0xb040248ac10691 0x28a4010839105a6) (w 0xc2c6db40498dba 0x13fc44e81250092 0x1d412f800d114e 0x1261de8e70801b))) (q (q (w 0x1d6477809b0d79 0x1f63678a9709c5 0x224205ac6111121 0xb7419840b99492) (w 0x2061ef8080822f 0x225a08ec70f0d51 0x1b6404e4125804e 0x5061f38278813b)) (q (w 0xc5a0a9cea90db1 0xb4c3da416b8d9a 0x60e0bb82b28303 0x1db2121c3e70d69) (w 0x194c027424584ba 0x93e2a5853c809f 0x1aea128c71f0b81 0x183c44842558b36)))) (q (q (q (w 0x9e6155889084bb 0x224213dc2af1121 0xa7c44841a5834a 0xaae15a8890853f) (w 0x2242156c2b71121 0x181444842af8c12 0xad630588908567 0x224215bc5f91121)) (q (w 0xae444842d78bfe 0xa8e15188908573 0x2242150c2a11121 0x1ec448420f841e) (w 0x1fe03f889080f7 0x224203bc0771121 0x6ac448406f80de 0x7760ee88908357))) (q (q (w 0x22420efc1df1121 0x79c44841e183c2 0x7960f2889083cf 0x22420d4c1a91121) (w 0x84444841af835e 0x78e0f188908423 0x224210ac2151121 0x7d40f7421b8436)) (q (w 0x7c60fa81f083df 0x185a16ec1f50c31 0x7d404342f583ea 0x7d60018322810f) (w 0xca185c6690c99 0x38bc69c80338466 0xc5e1b480e902be 0xce1d08033073d))))))) (q (q (q (q (q (w 0x271218cc4eb0629 0x170a191c341082e 0x86a198c3e70c06 0x7942f34349855a) (w 0xd7616985de86ab 0xe6a1c5c2b30661 0x66406080db0ee6 0xf0c3138e73144e)) (q (w 0x35f2060cbd70a96 0xf0c2a5862705ce 0xd5637083548333 0x3aa1c7c12f148d) (w 0x98c08940eb942a 0x44e18083050596 0x9544b9875b0d01 0x3afc2d381128777))) (q (q (w 0x812089c6ef06d2 0x376a1f2cefd109a 0xff601e83ef01a6 0x3852011c0231155) (w 0xf7c17644018dc6 0x16141b089908813 0x1036377854d0ade 0x109e010808b110d)) (q (w 0xa8e13d82a30459 0x5a21bc7f70fdd 0x1d8c53f87f70906 0x5e02f80571652) (w 0x13940bc809b0239 0x3a720bcc8a9023b 0x79420044418676 0x113e0d585fa8803)))) (q (q (q (w 0x32c2cf81af1535 0xde44c48c3c835f 0x116e131897088a7 0xf2a23fc1ab05d5) (w 0x276c04943cb87be 0x9ec10e44b3843a 0x10fe21f8c22896b 0xcb2267c603099d)) (q (w 0x86a271c36911ba 0x282210dc1e5056e 0x13a61428cd504c6 0x3282276c7f307a5) (w 0x143e1448bc30482 0x2c6a289c44919a1 0x195c4bd451b80de 0x36ec594451d86d6))) (q (q (w 0x25ac75c88ac8a7b 0x1bbc2cd8af30e6a 0x11c623885928abb 0xd4c48481dd0301) (w 0x26b443c8d048303 0x5aa1a9c59b0a22 0x18cc5e0898b0946 0x65c4ba823a8a23)) (q (w 0xa9c2f685108477 0x158659f82ea8a23 0x148a238c47109e5 0x23aa291c2b703c2) (w 0x23b22c9c00b0446 0x165647e800b0446 0x10922cbcd35170d 0x263a2d0c633000a))))) (q (q (q (w 0x20a2e0c1a90c6e 0x87410a802503ce 0xadc2cf86030716 0x19040d485be8107) (w 0x1dc00741a98d9a 0x6941f545df80e2 0x78c09185f487d7 0xf6c1ac83ea83c7)) (q (w 0x34426e834c86b3 0x179e1198bee87d7 0x14ba15ec2bd0b19 0xbcc182452f8a5a) (w 0x7544a842f3825e 0x2e8a0eac3f301ee 0x12d2009c01d0026 0xa433b44b5834a))) (q (q (w 0xbb2014ce4d08ce 0xf9c233c5bf0d7e 0xe9a2fcc61b0beb 0x2b121d3ca23077a) (w 0x1fc10e45fb8b32 0xccc2fc407f8556 0x4c24989788bf3 0x100616984008bff)) (w 0x170c22b8d4d05d5 0x32c30183e70b7e 0x6058b3e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8120885333),(2,127008962437172),(3,220453289377796),(5,139103321989175),(6,100609676443681),(9,62128917127173),(10,216195324652363781),(11,18777373904276899189622926607334391817),(12,5624877830530173885526855480922579717995100754189778556174342),(16,2040039),(17,7932924201697455186054),(19,12953264180),(20,309519165960628739777614954540),(22,9076766458802043297844),(25,2398355982997856133142),(27,309519165370229344977742381060),(31,4169401051608017969184),(33,14295441528),(35,126457260597391),(36,108310284689493),(37,9076694405056833142919),(38,463918594066292761),(39,4612194986215491715130),(46,16711868488),(49,33853944789827131569438764),(53,88521356869648),(54,563012082741207095),(55,79723788034088),(56,84121834545192),(57,14228324405),(58,1139528365683712054),(59,84121834528808),(60,1842040971433844782),(61,84122371432488),(62,1139527817807642820),(63,8560194579840212541480),(64,959370085729984564),(65,4888632711996585081142401992917032),(66,123151745450056),(67,7379382251952721133609),(68,37783064384042967404978246),(69,2039961),(71,110016861775403971802210345),(73,1044926384022028328),(75,7637807818416556523665),(76,7382474811),(77,139102516093015),(78,68177841938519),(79,1842007985279541280),(81,16980386005),(84,62129319755838),(85,4685749185468232741331510697033750),(86,9003096605238333579460),(87,4132570628148563394604),(88,62871669612198455084646532),(90,132506789158952),(92,1139547611433148456),(95,74357793388417197140197542),(96,309515538777341534515086303256),(99,486444291267928137),(100,495452589698260999),(101,128108608659496),(112,1787946096174227460),(117,36876369830154420143587344),(122,16979255381),(124,1040437629077045423),(125,563006032876912693),(126,391853303446970375),(127,8560329629548272869401),(130,418877101442629640),(131,436890946504802308),(132,302091223272010553594334265388),(133,62129655259183),(134,15101255752),(136,16711868440),(137,37783064393052364340650006),(139,1139516821147476115),(142,9334737114967692730421),(146,10268180532),(147,2039910),(148,309501634506904309066553769988),(149,8412152194057900466201),(155,8412152194060115058713),(156,4575342035962545569839),(157,62127776063527),(160,1031430429486719028),(161,307043285955912527111399260236),(162,118210789040275),(167,68726858965015),(168,16980385845),(169,67076048461901),(170,2535603291982183741980529763196974),(174,14647097623035779424273),(181,76473450461726246140805320),(183,463918595274367001),(184,106113677393950),(186,88521357598736),(188,5608368711288796930101),(192,9076667382909312073768),(193,72846303896841556046635161),(194,4169428079253633032217),(196,252570296084630703747365077017),(202,360328106927726617),(204,4612140935321771122741),(206,4612100384781706362926),(207,125352715100252),(209,508966136890007593),(210,95118829191208),(211,563003284970283025),(212,9335097462319832473640),(213,90718635196456),(214,563012082741149773),(215,1040457422299242536),(216,7932969247040047595572),(217,125905692565556),(218,27203708975713964486107168),(219,125905155432500),(220,1121501866774675520),(221,2039832),(222,8485831066918513311769),(223,25995041347460474903707672),(231,158475065629483205501621837831),(233,14610384289870383587374),(234,463910897484816391),(237,86871619674145),(238,100617059360808),(239,96218475716648),(240,127005338427432),(241,968374534258720808),(242,127005875298344),(243,127004801294376),(244,8892375605649576943782),(245,37781071932996831668412441),(246,2287643987311497232388),(247,819750800901324841),(248,1035923583015108649),(249,1035927981531652233),(250,4612231016112089391159),(252,2398355985748178935849),(254,1835095),(256,100066162122806),(259,134151425646644),(260,79171347292193),(261,3800421132487614603289),(262,9335137974922853712048),(263,97317853143080),(264,128104178720808),(265,67073900716079),(266,1044931881714614312),(267,30226466282644251840389124),(268,136903559790678),(269,8892371075659052679208),(270,1044931881580167208),(271,8449577165794013528116),(273,139103321989303),(274,103908211294240),(276,558512880690389039),(282,563003284097769497),(284,68723168157741),(285,77380586962747860722294825),(287,106113677860894),(288,1819489987813892140),(289,1044961020786016308),(290,6912614447),(291,37782141857665005685907481),(292,1080990366620950593),(293,309519165702374333741468598316),(294,72541157423961059860226072),(295,37783064352511172675223568),(296,626470506219318860588716105780),(297,8560320698772660527156),(298,463926289104052231),(301,8855477612803018834121),(302,136905372803112),(303,123155503390753),(304,30239925592079),(306,35737819283488),(307,61026586763311),(308,4058562949632722518030),(310,802222928558244474498941788230),(311,74357387060083135437152273),(312,1153027619224346784),(314,1248992830779410936190444986435887475871432728),(315,15101231257),(316,106114751766568),(317,132503030833192),(318,1085494519158989007),(321,1040449723704950919),(325,309510701893336331348498186265),(331,508942495711961105),(335,106114751782952),(336,97318524297256),(337,132503634845736),(338,9335174003719872446516),(339,1139543212245393585),(341,106114751537192),(342,132504104607784),(343,136904835899432),(344,571986635831251618216702820497),(345,132506789388328),(346,128108474212392),(347,132506789404712),(348,132503030603816),(349,77380144655278989489987729),(350,3579082725449527631903),(351,36573769616018470957547545),(352,134153036513332),(356,31133455808768451700531209),(359,62129319690278),(360,391835709717291015),(361,12282388532),(362,12550823988),(363,128108608430120),(364,4612194980716322824244),(366,9150666052578913615913),(367,16644751572),(368,8855504620655411175476),(373,12617809972),(374,1098981675118133300),(375,328793011448389649),(376,134152365310004),(377,255041340054112651657076809753),(378,9150666052579047833641),(387,1139543209829204127),(388,309519165702423879936184533068),(389,74962403858601421067067409),(390,104465886920854),(394,1107989974219931700),(395,35737819144217),(396,9076829514694921470004),(397,33539064520726),(398,441397847553171511),(399,17531453724441157293981700),(401,562979093499682824),(402,13429734148748914237484),(403,60477502054422),(405,1139536611752910900),(406,4612190477665109000252),(407,563017031214342189),(408,8560320698773867495464),(417,30239120154646),(418,1121500773102043188),(420,8892375584755567099944),(421,309519165997400627436425879556),(422,1842016232959148050),(424,136901815623732),(425,2515296120555173560501327949799492),(426,8560329705973257527336),(428,1139511322648936488),(429,614078710204211844093059604505),(430,117110606323764),(432,67077793251375),(434,508942495712141344),(435,436884901674221599),(439,1744443222983347055652775141621764),(442,4990062091780815136696132941717512),(445,3726656680789191073833),(447,37783101092859337825787910),(448,7932955736241568268447),(449,138552692973628),(452,1085491218207727668),(453,8892362092100639424552),(454,9076897068139576213556),(455,37782658352987170354241561),(458,508950742720446496),(461,2951807851953211506706),(462,508967235394977837),(466,1139543211641413805),(467,70126146885093315647807548),(469,1801487135586017298),(470,596757225156310956348273844374),(474,4612235519709502054408),(476,9445602264933461123217),(477,2535556246633323030260554492166148),(485,1108002618603651124),(486,1819489987679658030),(487,247720521641435143),(488,454903699236659205),(490,9335097462319832735945),(492,17593863946245),(493,16980549684),(494,563017029805154349),(495,16443416628),(498,25389471587968892373450760),(499,16443547700),(501,15089855533794372165685),(506,16979533911),(507,136901479923764),(510,1764750396223819852622602906574866),(511,1153058409375260724),(512,8523364136589279526952),(513,1153060604707446836),(515,9076766473647597731975),(516,959370086669647924),(518,37783101264018117254135852),(519,1035942826683719814),(521,9335137992517052784785),(522,139100905914420),(523,490921499461754888),(524,563006032876855349),(530,4888650045273899197649841059971124),(531,16710942744),(532,125906027847732),(533,15235055668),(534,436884902009765913),(535,14905478179344817471538),(536,2662693),(537,224306412503116),(538,1751930493294796804),(539,123314123327849423301574660),(540,604171564735598771315673407513),(543,33853465129440271045009424),(544,508942496181952557),(549,79169199546393),(550,9003056068993060839629),(551,959367334869762088),(552,15101239320),(553,60476830769177),(554,1139543209829449888),(556,116561655931021),(557,33551454891329966674599942),(558,134153036554292),(559,968380035038961716),(561,3726625152293264719880),(563,73753182904656190814584884),(565,62129655373895),(567,292768064666279959),(568,5192905997880644498999327881298070),(570,563003834994483255),(571,106115556671540),(572,1819522973162725429),(574,609131486839204220631032995848),(575,103363018915880),(578,33853944789827131770781740),(583,508967237811183693),(587,19042611039491840274481158),(588,1080987619922149448),(589,1153027618150424628),(590,15101255764),(591,831929559901807477600748306448),(593,9335137994714801250492),(594,88520953937936),(596,9298113876332685008950),(598,77380144830927622167199917),(599,1121500773101920308),(601,70126183859667699789512744),(602,8892375573758436868136),(603,167681563672652),(605,138552692973661),(606,15100477524),(607,3800421132488487018521),(608,9335178538107838930996),(611,968358592548855860),(613,14351972260597132320786),(615,125906362728488),(616,25994524802583868108587012),(617,9335083949869669654580),(618,34088551882759),(619,4612140932572992053300),(624,15101239382),(625,563006032876896311),(627,3726571094802340061209),(628,4612194980714175127593),(629,1031430430359216180),(630,14647165200672710238212),(631,135802303840308),(632,4612140935321771122740),(647,14905261975772955222054),(648,77380587593332083373277377),(649,33853944789828779494457388),(651,562985690569449504),(653,53198639737299335484858408),(654,68726389481519),(656,1157557610485874752),(657,9076883578784056729640),(663,53882311630898),(667,14363033721),(668,60477300727830),(669,3542193746401240399948),(670,14647178713120658104329),(671,60480052248614),(681,1080947480969519157),(682,1139534415145738326),(683,139103322218702),(685,139101174382644),(686,37782732347149391365619756),(687,1463717709329129476),(688,139101174267956),(689,34156249905595844747378692),(692,15053106176229332672544),(698,563017027993190445),(701,16577232948),(711,68724644716614),(712,10603716663),(713,1139534414206214216),(714,1139534415010627648),(715,77380587593332633128894628),(718,213861857525859),(720,626470506440724837014913581108),(723,563017030409134125),(728,16711852119),(730,55529901105197),(731,20771662165439751099645084773223088172),(732,16980386006),(733,68727060938860),(736,8892371100950303449128),(738,391847256132993049),(739,77380144848943670346776751),(742,4612077873380773568558),(745,60480052543567),(748,56629546967087),(749,8560320698774203703348),(750,1753185),(751,84122438541352),(754,1031427680707575860),(755,62127776178221),(756,55531042119757),(757,117110606028852),(759,1044961021926613044),(761,69822587372734632657363089),(762,8707908163811157508148),(763,2398315446753523138568),(764,8560320664683168636980),(765,9003056068988899270755),(766,9187586566722411831348),(767,279805280065893250236458090502),(769,125905154768936),(770,9298240004069144297512),(771,9445602263833748168857),(790,309521886228298421264034938938),(791,13429734148748914294845),(792,13429788191944442880044),(796,851278742642139177),(798,1031430430359019572),(803,391854952915779628),(807,508963389318815791),(813,1085494519158644788),(817,279805582334349753724082651168),(818,6936430685860395556916),(823,436884902144081945),(825,309510702373046261654355296300),(828,35737282355232),(829,9335174032859749425204),(830,328798509677707281),(831,116556286443604),(833,37782474043190564507598878),(835,1031444175731146949),(837,5302198280),(846,134151424868403),(851,562979093835259945),(856,9335174030110769184968),(865,68727060881509),(866,508963387104223254),(868,309516142465384498046771232799),(869,2535578530157792087139863077527574),(872,8560329642743888797721),(874,33854018585793031328595999),(875,37782990552020230328475692),(876,8322211925),(884,139102583955577),(888,8389353532),(894,74357940935341591244529842),(895,508963388110790697),(897,67077793103919),(898,1117010369560707136),(902,68726725247036),(903,1139537163924217958),(904,8388993063),(905,1745097),(907,15906349181),(908,302088200883787143912926838834),(909,3320765255823653019654),(912,3173222820734921252894),(913,2535581003922877761965156278419502),(914,30830781623002576042795014),(915,1153060608667254972),(916,76473561092628545931092036),(918,252566972018359216770139103300),(919,68727060865116),(923,62129319837743),(930,436895898267099206),(935,35738289020960),(937,213856219611140),(939,216055242866692),(940,222855504085979434330626260996),(941,218254266122244),(942,213858904293420),(943,222652312633348),(944,562985691710447648),(945,224851335888900),(946,309518863544773970820596310062),(947,272377941655830038214613516332),(948,53199193144132843315757192),(949,139100905013300),(951,88859848225856477404135430),(952,2751774725),(954,9003042535650968510516),(955,2292164854300277323966408794120245),(957,1294423),(958,168798665233490025147340642506701896450092),(959,3252501),(960,15101255704),(962,222854899623069649558040739865),(964,3252503),(966,1153060608666992819),(967,3350807),(973,3350811),(977,12483657775),(978,3318049),(979,3350817),(981,8892344059559316553780),(982,3252517),(985,3350821),(988,3252519),(989,68726255534125),(990,563017030409297997),(991,9445746381770133381279),(993,217707194990636),(994,1040457422434017446),(995,222105241501740),(996,224854020571180),(1003,213861052039244),(1005,216060075294796),(1006,2515268884362967553689804870402126),(1008,9076843046387409870887),(1009,210467337800197694562903515161),(1011,9003056068993060733037),(1013,4575080794195117875246),(1015,97926681115942210632744964),(1016,463909248888660009),(1017,3252549),(1018,3318085),(1020,3187015),(1022,3252551),(1023,3318087),(1025,222657145061452),(1030,218259904036963),(1031,15906611325),(1034,3318097),(1035,508963389319077961),(1036,216060880781411),(1037,222108194734179),(1040,391843405828792327),(1041,3318109),(1043,3542180233402932363294),(1046,56631425687559),(1047,3285359),(1048,1040435979809554582),(1049,454900949786730537),(1055,74357498236005664011919492),(1061,563005483926495240),(1064,1139533859148005463),(1068,562985691106394148),(1069,1153058410315260133),(1073,212949263467218826628199448582),(1074,463926289976598566),(1079,27203967239142594794635270),(1082,1139543212379906212),(1083,4021822604766240997454),(1121,218258762801158),(1122,495452588758982663),(1128,279807697290302658488111005712),(1129,563012081533165641),(1131,3800358072196757004313),(1132,15905824860),(1133,30239925461017),(1134,563012080190849079),(1135,122407281429725955374882841),(1136,7932969247040450379935),(1137,222656809082886),(1139,224855832338438),(1145,2231320101671632306830276930420780),(1156,106115557081140),(1164,391851654649405462),(1190,216057591832582),(1194,67077793439806),(1195,436889297707253777),(1196,67624126308374),(1197,34088551882774),(1198,247606143699950350403966803974),(1199,8389361724),(1200,3800421139085892444185),(1201,8485894133808118554649),(1203,67077793480751),(1204,106115691282591),(1206,436884902009708561),(1208,30829748429675369062522886),(1213,8389509182),(1214,2875675),(1219,114912320364612),(1221,9445872508951536042172),(1222,1010196855121254340687550840876),(1223,8892393620049025999012),(1224,3320765255823988736044),(1230,77380587606836832189685934),(1234,508963386433019926),(1235,62129655570512),(1236,9297843613625530097688),(1237,563012081197359145),(1239,819741999438700567),(1242,1153060608667254963),(1243,553996086185402441),(1245,100615582834820),(1247,35738154885152),(1248,508942495712092192),(1249,563003284903239712),(1250,8389492796),(1251,328779816906178577),(1252,35737819299878),(1253,35737819324454),(1254,499947391085232153),(1255,68727664648261),(1257,495452588222111785),(1258,33854018585810625662386222),(1259,35737349390367),(1260,900803498021822473),(1264,807167736395659413863899660294),(1265,118209782145156),(1267,105559626096665),(1268,1153027620096696465),(1270,32989040255012),(1272,37782363340203724858834988),(1273,14905478154053365456928),(1274,30239120154649),(1275,508960090381033489),(1276,56628540219439),(1277,34088551882790),(1279,508960088569397265),(1280,3800358072196287201305),(1282,37782953708079925550268453),(1283,9003096602489420095684),(1285,328784215422476295),(1286,8389492828),(1287,117106310848599),(1288,609131486839204220631637032985),(1290,8187682863),(1291,508960090381426720),(1292,360328107062009881),(1293,4169401049959085973529),(1294,563017031214440493),(1296,59927746158624),(1298,9445872508951535780027),(1299,454914145604223049),(1300,16712114228),(1302,328793011515498503),(1304,130300517498972),(1306,563003285440045109),(1310,10201243701),(1311,633901471333153050184327233708),(1313,7121298999746992791697),(1314,454910296508121096),(1321,4169401049959085973511),(1324,328801260268757017),(1325,123158187925568),(1326,2292135137996457094706871322853380),(1327,277332120254906584634660798468),(1328,8412616117598292582454),(1329,3099287214106366590982),(1331,328789163828887577),(1332,32989308706842),(1336,563003285440143392),(1339,508960089106333764),(1341,2039880),(1343,217709342736460),(1345,88255274414892394825711620),(1346,16711852118),(1350,3800308532600386084889),(1352,30240126844950),(1353,9445854496202494361654),(1354,116558836539476),(1355,139103053717710),(1359,508942494772486169),(1361,328785314934104086),(1364,3726571094801937383449),(1365,75566940623001156706558099),(1366,131945757810729),(1368,4868332964281059952614886513688712),(1369,1294433),(1370,563017030140862524),(1371,33854018585804027250196524),(1372,116556621946973),(1380,30240126918697),(1381,495452589698629654),(1383,35738154696735),(1384,30829748465705265861550086),(1385,1121496369216421942),(1391,5192923329948073421049376833667134),(1392,30225285519868054475153412),(1393,16711753825),(1394,14295441504),(1395,62129320009773),(1396,4169428079253633032233),(1397,360328106927661061),(1402,463901001746030617),(1404,495452588557656105),(1405,283760315320401964),(1406,508967238280945737),(1407,463924641380319239),(1409,77380587606836832525320352),(1415,9187446928742395822239),(1417,56628540227631),(1418,2089338270595290063989420543066116),(1420,1139543209829392544),(1423,968389381894627487),(1425,9445872513900143747260),(1426,463918595878494230),(1428,1787969185918369801),(1429,436889300593090577),(1430,4169401049959085973521),(1432,8892371100950437871782),(1435,98531217821736868141146180),(1437,27808430148951558582378502),(1438,68725651234869),(1439,139101174472756),(1443,1040437629076996246),(1446,387355753012904012),(1449,141304224686144),(1451,56631627399206),(1452,436884902009823257),(1454,9335151509363249086587),(1461,139101174423604),(1462,139101174472878),(1463,15100485704),(1468,9298185943824139460677),(1474,14647106647829904506884),(1475,9335137996365948010660),(1477,4612194960922965811241),(1478,454896551270432809),(1482,68723839295520),(1485,4169401060404647960601),(1486,68725651152941),(1487,508942496047636512),(1488,3136320334185749331972),(1489,508960089106317320),(1492,869295341517209652),(1493,508960090381459488),(1494,68727060881470),(1495,31131979875570177766735876),(1496,2535541388028047405901083754987552),(1499,86871619936280),(1500,125354929586273),(1502,1787959290313760772),(1503,8560329705974398378119),(1505,1819489987478298665),(1506,1837530776884428881),(1507,378330957209452548),(1508,1270064574955216919),(1509,1139533865389334624),(1510,68726725025851),(1512,2361457992901419450412),(1513,8892371093253319286929),(1514,14362288213),(1515,68726255427661),(1518,19345137664825822487609374),(1520,4575067281746565644332),(1522,7382483003),(1523,26575904844),(1524,968361341193601156),(1525,53332421550148),(1528,25993897505195122300600324),(1529,14430150728),(1530,279253416822448153),(1531,37480722248671019093557292),(1534,15089819488501457166344),(1535,283744370790965256),(1536,15089819488502061203481),(1537,13221855373),(1538,609123930057148844314129145864),(1541,34088551653395),(1545,391851654649405465),(1546,68725651284027),(1547,4575211414528975290444),(1548,558497486722416716),(1549,9445602263833748308143),(1550,3691388975),(1551,68727060865084),(1553,33853465129440271045066768),(1555,3726625152843020312601),(1556,454896551404675113),(1558,2662705),(1559,1044962120431427623),(1560,62127776325680),(1561,1071983720276877513),(1563,14647097623035846582297),(1565,37480832969667857997201452),(1566,279253416822431769),(1569,277317913642401565425711497232),(1571,33852284393686771224117264),(1572,59380406231045),(1573,59380540940324),(1575,9003096605238333579428),(1576,1098999269787607236),(1577,6913015887),(1578,3579010654109580845060),(1581,19647295310230786880356356),(1582,18610672678221916912980718385530798089),(1583,59380540940356),(1585,58035007166108944424239156),(1586,55531578957860),(1587,3320765255824458637356),(1589,378330957544996868),(1590,6107603012),(1591,436889300592959505),(1595,1117015867118518345),(1597,1837521980522930254),(1598,105015642783903),(1599,9335151509363249086651),(1605,116004651442244),(1608,16711868500),(1609,1108003719927218247),(1610,138549069316193),(1612,27179884620),(1617,436895898267099168),(1621,126447528517671),(1623,5302198340),(1625,53331616145476),(1628,292764215704543257),(1632,463906499438460975),(1634,2089231806845254059076751080964100),(1635,56631426162767),(1637,463901001746030614),(1639,563017030878896181),(1640,33853944789819433645621292),(1645,9445872513900143747292),(1649,1819516376227160096),(1650,508963389319012425),(1658,328789163828887559),(1661,100615985488004),(1671,508946894630887441),(1674,7382458423),(1676,2535548814156867580247910194921476),(1678,35737819299862),(1682,9335137992517052792977),(1684,4169419077551936315397),(1685,30240126787609),(1689,9076838533990616129671),(1692,35738154688537),(1693,224853684854790),(1696,1783455692431409196),(1697,35738154885168),(1699,391848905400557593),(1702,1135039063399170237),(1703,508967236401635369),(1704,279801652587471652243129090089),(1706,14905261979071758606377),(1710,7932955736241568268438),(1720,88859811120683203371794438),(1722,3320765255824324354092),(1723,15101239368),(1725,224855832567814),(1726,563003285440069692),(1727,563017029805056045),(1728,309521884936805635531355602950),(1729,14294974536),(1731,563000534513369133),(1732,62127776047141),(1733,463918596079820822),(1739,27204004159657838140555282),(1740,9003056070092773425261),(1742,103908211154969),(1751,8560329629548071542809),(1752,463893304023654407),(1754,633901773675279406685503455420),(1755,16711950420),(1756,47833453633555),(1757,463918595274121235),(1759,33539064520742),(1769,563017029335531597),(1778,68723436593188),(1779,247606143699950350403966746630),(1781,508967237542551600),(1785,14227513369),(1786,7584186447),(1791,234200376306352132),(1793,13503521126143398363185),(1796,391847256133115929),(1799,454892702644117512),(1800,9076870068535266394247),(1803,463904850171043881),(1804,508963389251854384),(1809,463901001410486280),(1815,35737349382169),(1826,3800484189480675614761),(1828,436884902143983641),(1830,68726725238869),(1832,328789163828871193),(1834,563012082741026871),(1836,508963389520404553),(1839,17531453733450004876681220),(1841,88255311515560969450618884),(1844,14647174208971610841094),(1845,378340305340129286),(1849,563005484866117705),(1850,454899299512557576),(1852,454917444138770437),(1855,436891499951816712),(1856,3726683708984293662752),(1857,7382507579),(1859,7583948848),(1860,360328106927792153),(1861,283753167957860360),(1862,14646962515047495122948),(1864,508942496182009897),(1865,8389492827),(1866,68726724976693),(1869,309519165997544756920166375479),(1871,563012080190865453),(1872,62129789599789),(1873,563017031214809165),(1874,222105711403052),(1877,62129319690299),(1882,4575080794195117850668),(1883,309514329703916443748513726508),(1887,67077591801911),(1890,319784162456428548),(1894,37936372719621),(1895,47834259382294),(1898,123616465476733266517180420),(1902,1819484489450373164),(1909,68725584339004),(1917,9076667379610442629270),(1918,3221561349),(1927,123314603001751481291939888),(1931,59847953106111429574983815),(1937,1783494178157273166),(1946,37480722248671019093499948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8b4304c2d505e1 0x196c30183e70a46 0xb54176460b8b3e 0x90405283a08c1b) (w 0x121c219880317fa 0xbaa052c49102d2 0x16fc2e1845705c2 0x167c065860307ce)) (q (w 0x1bc08f8f1685c3 0x35320f3c40b03ce 0x35541cf440b88ae 0x73467a44878742) (w 0x183e1f98a528923 0x385c307801306dd 0x20b45f846119996 0x9ce13981f08c2b))) (q (q (w 0x185e19c86f31569 0xf562cf85f107a9 0x246a30cc0590405 0x1bf2313c94711ae) (w 0x1314351463785aa 0x1dd44f1463f859a 0x2eaa320c3e705a6 0x1ea454146438a9a)) (q (w 0x10d63b884350262 0x13a430e846b02a9 0x116022827288d7 0x2e7a00ac0150409) (w 0x9ce5c5833f001a 0x1c32274c1150629 0xc962a58d7d064a 0x36401880d706dd)))) (q (q (q (w 0x81416286a701a2 0x344353831f1522 0x193606c82c50c2e 0x1a0616680bd0605) (w 0x221a342c01d1af9 0x241445e802701d2 0x1a4e02c886e8d1f 0x8f6385823d0e0d)) (q (w 0x163424f84811319 0x20dc192839914e2 0x1f1c3ae87c9102a 0xa44140854b182a) (w 0x7b2192c54b173a 0xe6434280db017a 0x4dc060849f072e 0x168c5eb877f102a))) (q (q (w 0xc9460a87c30f8e 0x2e7400182910502 0x47c20340c18a96 0x47e0328c5c81b7) (w 0x302c4fd84d50bfd 0x101e594841e826f 0x22e2240cc190b19 0x3a5224fc8f1062e)) (q (w 0x17da342c22100c6 0x90424345f780d2 0xf3c14480e30ebe 0x34c0b485f71546) (w 0x28346bf806281c7 0x121e1f58c7a8483 0x16342b7889b0926 0x512352c8a50926))))) (q (q (q (q (w 0x1442ef842107d2 0x177e1f5858c828b 0x4f2352c6a51131 0xda40df46a7822a) (w 0x2e540d380ea837f 0x15bc2ef84328d53 0x1a9a2efcca30ace 0x21c442a84a500f6)) (q (w 0x15c427281bf112a 0x5de0bb8306837f 0x223c2528307112d 0x1bbc0cc82408d57) (w 0x22a2120c5670ade 0x90443885710d56 0x177c24a8585037e 0x35c3528ca30cd2))) (q (q (w 0x1a9a0dfc8991136 0xefc5d14145828a 0x19d44688d750142 0x2861b883771d42) (w 0xefc1e184db0e31 0xb146bd834d118a 0xefc3ff8b3689b7 0x9040cc84790eca)) (q (w 0x21ca0ccc3770ade 0x11044b842418242 0x255406185fe8bbf 0xda437b833514d2) (w 0xb1468e89cb0072 0xdc432581368073 0x7745b640c39a2a 0x1b9c0a285268bff)))) (q (q (q (w 0x162444a815b0b06 0x1c820a2c899037e 0x6fc272816306d2 0x161c0df4163828a) (w 0x325422a88be8ceb 0x22940bb88a888ab 0x1394050819908aa 0x159c2b7858902b6)) (q (w 0x2264399835f0ae2 0x19d444b85710e42 0x13940df814502c6 0x28644d8df310e2) (w 0x2e8421983eb09bd 0x108c21e83ed00c2 0xef41f18beb0836 0x5162df85bd0056))) (q (q (w 0x108c1df856717ed 0x166467285d503f6 0x2bf4750861b028a 0x168c307864b1bd6) (w 0x124c31641458926 0x181c2a941638dde 0x58c48388f7117e 0x28342b88a350ade)) (q (w 0x152c4af83330c2e 0x1c04366814482ef 0x1d2c0bb88a8828b 0x228c2c186e7028a) (w 0x226445286e705ea 0x391445041458142 0x2840a288a31132 0x6663d38432828b)))))) (q (q (q (q (q (w 0x1640b6829306e9 0x1f5c46186490f3a 0x1ddc2b38be70286 0x168c2e4856f0b1a) (w 0x194424384930b3e 0xfa4617820482db 0xa5459680671bd6 0x15c40b68d4e80cf)) (q (w 0x17da0b6c26f0926 0x5dc149816d13ce 0x160c3738751112e 0x223a0b6c4e50dbe) (w 0x22a42b883570be6 0x1c043a58176837f 0x2d1a0bbc5830dce 0x149c0dfc115037e))) (q (q (w 0x1b9c137885502da 0x5dc44a86df0b06 0x1d420b6c0a1028a 0x21c411d8855037e) (w 0xb7406b88a100ce 0x22540bb88a902da 0x51405085830dce 0x19f2033c899114a)) (q (w 0x31ea0a2c96d05ce 0x27e2b78587013e 0x108c21083f310dd 0x5b6068813d00a2) (w 0x159c24485890369 0x106c3498420836b 0x7ee4378c8a837f 0x15bc2b381b502d9)))) (q (q (q (w 0x5160a28571094a 0x16602c81cd0405 0xfa41f981fb09e5 0x8c4122829c82db) (w 0x1f4c461849100b2 0x6fc64c8be7092a 0x15bc2b3816d0e8a 0x16d4419405981a2)) (q (w 0x150c2a583c30efa 0x1b8c08a8efa82db 0x1cfc1d289b5147a 0x2284319809f112e) (w 0x150425d889502da 0x19c33484e50142 0x10cc0da834c813f 0xac5f583e3087a))) (q (q (w 0x228c0568875077a 0x18cc3668121028a 0x2254450888f10e2 0x15c451a80d71152) (w 0x19c2b7837b01a2 0x2c62015c0a1013e 0x5162b88897047e 0xccc02c81831145)) (q (w 0x15c44af8897111e 0x19a408a81451152 0xac51e88950dc6 0x22640508067013e) (w 0x1d8c0e486188057 0x150c6ba8c7b031e 0x1c8426e8cb30a92 0x18443bb405981a2))))) (q (q (q (q (w 0x1c843998ea10286 0x15bc1bd80d101ae 0x19e2498567057a 0x19c5068b3d02c5) (w 0x136c21940678ade 0x15bc2b387330e62 0x27e5958495077e 0xda40fc84d518b5)) (q (w 0x15c402c41459592 0x28401580d909ca 0x58e03388a480b3 0x63c24b8c4719e9) (w 0xccc45189ed0396 0x2b2439f82bb0a22 0x21541b8835f112e 0x8e4623864c82db))) (q (q (w 0xdc404f816d1152 0x223c033837b1142 0x3440a2857102c6 0x15c43908ac901b2) (w 0x28401584e500b2 0xa146f5402b9132 0x15bc03140598ca6 0xb1c74a8339171a)) (q (w 0x19e2a2854d0442 0x10ea04fc1150481 0x1a3435b865f089a 0x32c2df40d18d2a) (w 0x1b1c15786ea81b3 0x5b664888a6828b 0x229c0b685071479 0x336c31980d082db)))) (q (q (q (w 0x60e150876881a3 0x6d64a5854b1249 0x1c6a0dfc9a910fd 0x3420fcc3ed07e6) (w 0x6bc00740d18df2 0x7ee26686df1a66 0xf4a11dc6df1a65 0xf14575423f81a6)) (q (w 0x22e04588a68483 0x25c11680951561 0x6a40078969022e 0xaac065859f035e) (w 0x98409d8268812b 0x193c479411786ee 0xc342ff83b284c3 0x74a134c121070a))) (q (q (w 0x311c10241d38672 0xa8601e842084df 0x2c7c36080451ab9 0x55e0ab8045808e) (w 0x1d6a14ac2951c31 0x2342079c0f701e6 0x4840ab40f79a2a 0x71c122820482af)) (q (w 0x48471788b88577 0x8540f9821c857b 0xb7627c88a683e7 0x25521bdc4f5126d) (w 0x1b4c06c43a586be 0xfae30d80d98b3e 0x167c0f280cb0bc5 0x11360cd89ec8847))))))) (q (q (q (q (q (q (w 0x1bbc4af88770e11 0x121e0f283ac88ab 0xebc14f83a91339 0xebe13c822c8753) (w 0x1912252c5e71d69 0x8742df827984f2 0x227c0b685dc89b7 0x1376111889482db)) (q (w 0x7e44d387f304d9 0x124c0d6856717ce 0x14462b381f884db 0x5b22a9c54d1d6d) (w 0x2e1a0b6c0d7097a 0x336a25eccdb0d6e 0x5b443840d181a2 0x16e4454408b8116))) (q (q (w 0x14408c809482db 0x7ec11d806b10aa 0x170c1de8c6f1746 0x15c4065859f111e) (w 0x104445288971146 0x22a404ac6d3099a 0x379a2dcc8a1113e 0x7ec01a82310176)) (q (w 0x186c5d18a770cee 0x170c2df8873077a 0x32c2cf85710da6 0x221c44188850926) (w 0x1b9c29285b91112 0x27b40c682c50822 0x32c6cc40358116 0x27b40c688a3138a)))) (q (q (q (w 0xddc57040bb8da6 0x24dc06181370472 0xfac4e241fb9282 0xd21f5c887110a) (w 0xd41f581fb0176 0xd64f6818d0036 0x2ca43ad82a10605 0x4dc1bb87c3177a)) (q (w 0x2ee16280c30926 0x3344f6801b114a 0x227c01a89ed0336 0x179c05d403590e2) (w 0x229406680d30926 0x4de1d586a28177 0x227a0cdc03d0fdd 0x99c08b40bb8176))) (q (q (w 0x2ec4384117858a 0x22c3738527006a 0x13544b840358822 0xda44e58265183a) (w 0x26fc19d833502d2 0x122c41340bb82d2 0x307409d85331d0e 0x11bc19a89710272)) (q (w 0x272c20c84d50882 0x24ec1b48d1d1a8e 0x22c1628cb90176 0x45c26a85de8177) (w 0x124c1b480391396 0xd405d88891106 0x192c7508cc4806b 0x6c58984930186))))) (q (q (q (q (w 0xe616280cd13da 0x256c09f8bbd0f29 0x1bdc1b883210ace 0x3344f6801b0ae2) (w 0xe445240bb858a 0x124c06184a48073 0x30e1628b1304da 0x2f9a08bc58f1931)) (q (w 0x229209ccbbd1cfe 0xe601c84d90186 0xe40508bd51239 0xe6045841102de) (w 0x28b43af83cd16b1 0x30e0b480d3019a 0x227c16280391982 0x3c3a01ac871006a))) (q (q (w 0x39fc5d181670532 0x15bc40180cd1652 0x1f243ae87cb0ace 0x19da01cc7c30f8e) (w 0x2fc42d589570532 0x1fec3e68493166e 0xba400d895d0eae 0x14c4265413b819a)) (q (w 0x6843d4859d0d46 0xa6429884b68343 0x16ac2d486770d46 0x108401d89570782) (w 0x15c409d80571746 0xba400d80cd0342 0xe437b82c701ae 0x4ee2b7856b0926)))) (q (q (q (w 0x1d8c4ae848f0865 0x68606682e90036 0x15c5d185ab1e69 0x1a6c37782e90342) (w 0xd8457e85670ade 0x4ee249813b0ca6 0x228444a86e10845 0x18842d741fb9146)) (q (w 0x3624174869f03f6 0x124c09d8ea10c92 0x17c00f8ba28277 0x25ec1b08bdc80bf) (w 0x1f3c14c42678dde 0x11240328b290cee 0x124c50b84811cfe 0xa642d2867684db))) (q (q (w 0x200c5a687d30d46 0x59c0fd8ba30782 0x1bdc2b3826d0266 0x124c2f3856b1d6a) (w 0x4ec17180cd01ae 0x7ee32886530c92 0x2ca42b383b51321 0x7ec377833903a6)) (q (w 0x4ec2f386530ca2 0x2cda0fdc0cd0926 0x15bc64c87f9088e 0x15ac1a387df0fca) (w 0x26413384930bce 0x4ec2f381fb15fa 0xd445284930ae2 0x1ffc2228b368277)))))) (q (q (q (q (q (w 0x15ac671803f0ade 0x22940b484931736 0x15c210413b8276 0x159c0d041fb87e6) (w 0x1cdc01c82c70ade 0x124c0fd864b1d42 0x3ad45ee8bac8073 0x1cdc75080390132)) (q (w 0x2294249864b0ae2 0x2bf4224803e8073 0x22940b4864b1736 0x227c01a813b0072) (w 0x4e4551403590e2 0x25a41dc403980d2 0xfe4f4834f06ae 0x1ccc0668ea1063d))) (q (q (w 0x37c181830106e2 0x58c44d84cd09e6 0x286c1f484930b0e 0x1b7c0098039058a) (w 0x227404583f51146 0xd4454808b07ea 0x2ee05d81ea8273 0x2ec0e980d709d9)) (q (w 0x4e437783b5071e 0x1a45d180130072 0x2842009c03500b2 0x4c44a40bb8926) (w 0x159c2b78c168027 0x1a450b8e7f01ae 0x22c015889a8273 0x20c41ab82b08057)))) (q (q (q (w 0x223c42a83850242 0x59c0ad85711146 0x22c08e889d0272 0x47600980351152) (w 0x159c23580d3042d 0x1bbc0bb83b508d2 0x286c00982f7023a 0x22c01a80691746)) (q (w 0x34c01c4013912e 0x4e00988a4823b 0x4c0b48aad0bed 0x2645c64013806a) (w 0x159c4c88bf7058e 0x192c57e8ea1088e 0x1a424986ff1746 0x144204cca1b07da))) (q (q (w 0x2642498a1b035a 0x227c45280350026 0x1d7c0cd82028027 0x1c2c3e382e70fea) (w 0x3a2c3814035967a 0x4c4384099850a 0x2cdc1a688008027 0x4ee38789468273)) (q (w 0x4a0b1c6e91151 0x35c494417789ea 0x5de0bb8df28337 0x68644b84dd1151) (w 0x23fa0bbc1771139 0x13846f941d38aaa 0x99e27a8df283d7 0xc0409481c9092d))))) (q (q (q (q (w 0x34c066812f1522 0xb942974129858a 0x1fbc01e85510406 0x1fcc406875b1046) (w 0x33403487c30f8e 0x1a41da832f006a 0x1654494426d819a 0x24d2150c4f50533)) (q (w 0xac615081d383a6 0xb8e045817902ed 0x5ca14fc29f075d 0x4c421b41998332) (w 0x39640648acb1a76 0xc17183ef0c96 0x326069808b02ee 0x85c53f8b85083d))) (q (q (w 0x22c00183b505c7 0x1f0c3118966863f 0x15c594837f14fe 0xc7a1a3c6ef065e) (w 0x15cc1a383b50612 0x22c2bc86ef0006 0xb1c40d852e8613 0xd418f826d11be)) (q (w 0x15e406680d30006 0x1a41da8099065e 0x552136c08b0dde 0xed4136861d1d26) (w 0x34c18480690132 0x160c2bc86ef019a 0x4e0bb80c90026 0x15cc2c78017063d)))) (q (q (q (w 0xc37785791cb2 0x1fba00bc08b07de 0x5c00941558abe 0x5dc06980cd0192) (w 0x5e09881548027 0x3a009c0131149 0x2bc4bd40c98476 0x123420e413197ba)) (q (w 0x23a0aac9cf02e6 0x91c69d8b3d107a 0x7146c040fd81fa 0x394410282e705ca) (w 0x3340348a150af2 0x237c41d41778dde 0x71674a808f0892 0xd40e2857d0261))) (q (q (w 0x33406980fd00d2 0x191a01ac1770dde 0xd40cb884b1bca 0xd603481770646) (w 0x1a8459e8d870ab9 0x14f476a853b05c6 0x163c53f843301a6 0x36ec1f785790ae6)) (q (w 0x4e009887082ef 0x1604245834d1055 0x7166578c6d104e 0x91e0b3849508f9) (w 0x227444f84cd0dbe 0x1cfc01f426d80ca 0x9b442a88a9111e 0xfe00988a31a56)))))))) (q (q (q (q (q (q (q (w 0xfc44b82bf113d 0x28448e403f8116 0xfc06b808b123e 0x1cc27088950822) (w 0x2efc35f8282807f 0xab41a482150046 0x225c011c1e5056e 0x4d4268841e84db)) (q (w 0xa0c5948be68507 0xef465981390912 0x5a406980cd00fa 0x1334136889f05ee) (w 0x1f615b81e503d2 0x1f409cc571113d 0xfc00988a91146 0xfc050889e807f))) (q (q (w 0x99c44e808b0822 0xfe0458179113a 0x29640e083e91661 0x2b40c683bd0406) (w 0x1a4366863310ea 0x7a6183888e80fb 0x383c097831b0fd5 0x56c0f489031852)) (q (w 0x2b24034811d01c6 0x4c44f88951a56 0x18e44f440e3807e 0x1cfc447885511c2) (w 0x6240b0816713ce 0x1f44508aa90382 0x38c44f82f70026 0x228c01f801300fa)))) (q (q (q (w 0x5e445481eb113a 0x159c36b403f8116 0x38e4e1856f0cb2 0x38c516894d1081) (w 0x38e37782130472 0x11e44b8803d022d 0x4bc4ad8a9106e2 0x1bbc109823901c6)) (q (w 0x4c334803f113e 0x5866cb8a04823b 0x5e61a0862b1389 0x227208ec11d1129) (w 0x62611a88a304da 0x334434a85ab130d 0x8bc13d885906aa 0xe0424382c30d7e))) (q (q (w 0x22e430d84490242 0xd8c667895f06be 0xcf407d836d06d6 0x794011874d1202) (w 0x62449c892b056e 0x4c33486e7023a 0x22c01f86ef0e02 0x38e09480e28047)) (q (w 0x65c2738de50261 0x225208ec0690646 0xfc009866901c6 0x812071c89f0046) (w 0x4a63778a150e22 0x8d409880671679 0x1a409483230ae2 0x186c4c7891e80cf))))) (q (q (q (q (w 0x379474a80d7031a 0xc8c08e8131126e 0x19c49c80690252 0x19c44f411d8cd2) (w 0x19a401180e305ee 0x1ca011c03f0026 0x8e44e802309ea 0x552071c6f10aa1)) (q (w 0x15e46ba87a500ae 0x11e43af8a0b07fa 0x34c06685731522 0x8e40788e090426) (w 0xfc44a86ef0ad6 0x4a6011857d0046 0x223a098c1fd0045 0xadc0f282150f7e))) (q (q (w 0x225c3a482ad1146 0x8c09481310afa 0x3f408e41298026 0xd207ec6690afa) (w 0x3f42c1808b0006 0x19a4011803f0252 0x8d447840358026 0x24dc0d78cfa81fb)) (q (w 0x79411785a7075a 0x22e448f8ea5056e 0x3ec11a88df1272 0x333c19e895f0892) (w 0x15f46a380fd0dde 0x15e422a40fb81ae 0x160c07ec33d0ae6 0x3f207dc0d701f6)))) (q (q (q (w 0x351c07d80670006 0x4c3348023006a 0x91a011c03f0116 0x344333403580ca) (w 0x1a3434a8473152e 0xfe36782b30c66 0x34c74080cd020d 0x196162859b15fe)) (q (w 0xedc66283330899 0x4bc4ad835f06e2 0x1940ad80d3019a 0x22a439f803f1142) (w 0xab41628b130b92 0x4c20880a1112e 0x227c44e808b0046 0x1cfc1348894807f))) (q (q (w 0x223c44e88a9055a 0xacc2cb40658026 0xfc032889680cf 0x13840cd403f8272) (w 0x45a01fc03f02a2 0x1963e3875f07e6 0x12244e189cf0329 0x25ec28885d88143)) (q (w 0x34637780a10cae 0x2cf42a281610d09 0x3ee1638de51d2a 0x7e453f8217080d) (w 0x15bc0bc8d7f0a8a 0x28406680d301ae 0x34407d80650dde 0x33406980d70ade)))))) (q (q (q (q (q (w 0xfc032c6ef0142 0x227c00986690046 0xdac724403f83d6 0x127444f40a1848a) (w 0x76c20988a881a3 0x28406140fb8896 0x2c543fa83d28187 0xd8c7528e7f0506)) (q (w 0x35c216866f023e 0x2840b480cd01a6 0x1fba07ec0c30ae2 0x1d7c59483f304aa) (w 0xf34083c7c30fea 0x34c06b80fd066a 0x3f60508169019a 0x1edc0eb87330ba9))) (q (q (w 0x4d202bc057129a 0xba434f80570c2a 0xcec3a7842d0462 0x34c2b880c301fa) (w 0x15e0508169019a 0x1d7c050c3f30fdd 0x47c58a80c38fea 0xe8c11483631d4a)) (q (w 0x41c3e340fd873e 0x91411483a0820f 0x41e19a808b020e 0x15c06b80d11139) (w 0x4c3348023007e 0x15e428893c807f 0x22c02b8a0f0531 0x22c001856b02ee)))) (q (q (q (w 0x1d603a88f880af 0x346045810701f9 0x312c35080171649 0x28841d1823105d2) (w 0x34c6dd80d10676 0xfbc001856b02ee 0x15e421f40d18116 0x594099841f0842)) (q (w 0x15cc02b856b01a2 0x4c01f83ef0cd2 0x17444bd403f8046 0x3462c48a1880af) (w 0x95411f8c2d0539 0x2fc414184950922 0x2a8c73f85710902 0x15bc57a80690576))) (q (q (w 0x41e5d7826e81fb 0xa7410285cf026d 0xfcc4a680070f9a 0x41c37b82c701ae) (w 0x1a406980cd0576 0x19407e816701a2 0x1e06680d301ae 0x2ebc3e38aa90185)) (q (w 0x33406980d700d2 0x35c158889e80cb 0x282003c669000e 0x20dc41d87530fea) (w 0xce459e8b8d011e 0x19a403282c7000e 0xaec06680d301ae 0x5345ff400780d2))))) (q (q (q (q (w 0x1fbc2e8873506fa 0xba43fb87e90d36 0x312c1198d3b129a 0x105c7288db10406) (w 0x35c0038221031e 0x1a415d8af501a6 0x16044be813e800f 0x19bc19086550a6a)) (q (w 0xd8c37b8e831a72 0x3942047c335058e 0x23c032818f0512 0x33403482bb000e) (w 0x1e01f80230026 0xc2b581770139 0x21c401180070116 0x46c16d8efa800f))) (q (q (w 0x74c49540138dc6 0xfe5f9889c8047 0x227a032c073000e 0x31f41c0407389ea) (w 0x57c33c87e2811f 0x23ec2c989108143 0xc04d82988187 0x14fa011cbcb0046)) (q (w 0x33632b81c70452 0x3afc3b386970ba5 0x103450640d186d2 0x34e4bd8567009e) (w 0x2272032c56b00c9 0x1b440fa40d789fa 0x1c5b7889e81fb 0x317a003c08b00ca)))) (q (q (q (w 0x1a032c9cf0c52 0x227c44e81078a02 0x14dc5728006822f 0x15ac045811709ca) (w 0x45e27d81628117 0x227208dc26313a9 0xfd4454408b8116 0x153c2a38682823b)) (q (w 0x13ec282802a8253 0x22c083889f000e 0xae08a83ca800f 0x1e1c14480150ead) (w 0xb2c062810104ea 0x195c4e4830507e6 0x274c32a81cb0fe2 0x45c021401586d2))) (q (q (w 0x22e00386368087 0x148c1c58687045a 0x1b7c2cf865b04fa 0x2f82062c00707ce) (w 0xda45ac82bf1d56 0x29742b14107800e 0xc14328831b007a 0x350c2b98c131816)) (q (w 0x3bf40788369064e 0x7400b403d8526 0x1a425f83ef026a 0x45e103800e802f) (w 0x353426d85eb107d 0x3640d7833108ae 0xf9c36f859f0196 0x21c2098c0070c06))))))) (q (q (q (q (q (q (w 0x1c20441338086 0xda412f839e829b 0x53419984f50ed6 0x180c1598b870d7e) (w 0x41c452414d800e 0xafc724874f13f2 0x534039836902d2 0x54609988a90086)) (q (w 0x192c589849301ed 0xb0c01a8095114a 0x225c59f82ed09de 0x133430183e70b06) (w 0x15844804095800e 0x225a07bc0070c06 0x53404a80f70016 0x4cc5f988a90086))) (q (q (w 0x1c267409582a2 0x227404a889501ef 0x226204ac8a90136 0x31544d2409b8e26) (w 0x13341f080c8829b 0x25c11d8be88193 0x300c059818a82a3 0x103c04381f104d6)) (q (w 0x2c7c0ab80450096 0x48437184cd07c2 0x1c169808f18fa 0x11c438a8aaa808b) (w 0x8ac1358599028e 0x11c0f885d702b2 0x2a5c58f80db07d2 0x7040228c510ab2)))) (q (q (q (w 0xf9c1958c7d011e 0x18cc16986e3099a 0x52022c0070242 0x32ac21a40158ae2) (w 0x11e00381691546 0x1e342f2818d0379 0x11c44b873f167e 0x11e00386330b46)) (q (w 0x10440218045111d 0xe44454807d0b06 0x228c04a8bf30266 0x1f40238571112a) (w 0x22a404a8bf30266 0x1a44255885c8087 0x6cc116865f1836 0x1abc54b80350bca))) (q (q (w 0x2894591878d0e4e 0x133439f82a7167e 0x225a022c0070c66 0x1f402380450086) (w 0x22a45f980950266 0x5a455682648087 0x2bf4223814c808b 0x22943258ba300be)) (q (w 0x1022023c0691402 0x25c0db80df0156 0xf9c6288a9702a2 0x134c4b48007099a) (w 0x2e8c0bd83e9077a 0x229444788551436 0x228c36f859f006a 0x11444b876b008e))))) (q (q (q (q (w 0x1c03484cd0ae2 0x1b8c05d88a4806b 0xd4266889502d2 0x1b8c4f380ba808b) (w 0x11e266890711d2 0x1c44a8641043d 0xd40228047167e 0x4cc4548043000e)) (q (w 0xd6039809517e6 0x32452c81191925 0x10e36f84cd077a 0x158201ac03502c5) (w 0xd416e4045800e 0xd601a88a6808f 0x180c39e82b30979 0x16c444e404b800e))) (q (q (w 0x19ea01ac035008e 0x11e0038b3f09de 0x227402fc4fb10e1 0x114444f40878ad6) (w 0x186c2334087810e 0x9c43840958666 0x102c2e14097800e 0x1c041f380cb01b2)) (q (w 0x2ae0038603006a 0xc1418081c31db9 0x69c3b080ea8167 0xda472481690aea) (w 0x20406440db8dde 0xd406d88968103 0x77c08b40c9810e 0xab42f7821503e6)))) (q (q (q (w 0xbdc1f382b30192 0x15bc45280070c06 0x228a064c89f0b92 0x241a06dc0c9018a) (w 0x36c4a282bf0262 0x32404380350e02 0x24e4062893a81b7 0x31644e80c901b6)) (q (w 0x15d42b786a91c91 0x326377836902d2 0x1c6378e6b12ad 0xda41b888d101b7) (w 0xd845d6864b03f6 0x22c2075c6ef0926 0x32c05583310102 0xafc451859f0262))) (q (q (w 0x1c0426c857101d6 0x1c33480350c06 0x31444e809b113e 0x290c0414081810e) (w 0x25a44e282ad0666 0x3fc2e0861b1202 0x2140b7893901b2 0x24ec45c87130566)) (q (w 0x4b426c857d0ad6 0x20e00380350c06 0x8540e0869d0605 0x180c1f382b3055a) (w 0x21a042c00701e2 0x27ca041c0810106 0x3b3c2b4880300f2 0xf644108bc70992)))))) (q (q (q (q (q (w 0x5a41b28643026a 0x1e600380f10aca 0x22641eb82b50485 0x126a062c0070c06) (w 0x296c44788550e96 0x1e406289570ada 0x3c401a870109b2 0x20c33480870102)) (q (w 0x138403cc89f000e 0xc142e889148103 0xda475f80ff1232 0x23ec041c0f10dde) (w 0xd438982b3010a 0xfc422d40c58932 0x24642ba83050596 0x5bc1b48ebf1a3a))) (q (q (w 0x314075c0f10dde 0x22940428897006a 0x20603c80870102 0x1b1404180cb1229) (w 0x138428480f101d6 0x9e41d84085806a 0x2ac198845706be 0x167c06580d91b5e)) (q (w 0x22cc0bf806d122a 0x1424301870111f6 0xd42be80850cd2 0x3f2036c00709c2) (w 0x5bc01a88a30196 0x1e404084e100da 0x218a036c8a7010e 0x1fc433c8b9508d2)))) (q (q (q (w 0x1a2c55b4079922a 0x70c17e897b0ec2 0x1a409a84350396 0x1c1e7851700f2) (w 0x19e45ca810880f3 0x172428b80818dde 0xd42d1871300f2 0x1c2c289870880f3)) (q (w 0xe6417f869b0596 0x388c1188281072e 0x228c03481cb1402 0x70c53340859132) (w 0x15d419b8399156e 0xda42718ebf0d16 0x172444c80690dde 0xd42d18713010a))) (q (q (w 0x227a03cc9c100f2 0x1e40b4808589c2 0x245203cc08700da 0x1c4c02680830bda) (w 0xf44524083806a 0x82c45140838106 0x2ac2f680fe8157 0x1e401e88a50106)) (q (w 0x4da01ec06d010e 0x1964420882f1032 0x70c377868b12f6 0x10d417e82fb0396) (w 0x1c0348135017a 0xaec1188c4280f3 0x1a40e58a011c46 0x2a0c21883d28107))))) (q (q (q (q (w 0x29c744801f139e 0x72c5008e230106 0x228c00386ef00d2 0x136401a809b00f2) (w 0x203c628401f8b46 0xf9c4478043015a 0x15c444e8007006a 0x229404d801f010a)) (q (w 0x16ec2fd85d4803f 0x72c500864b031a 0x228c021c00707ce 0x19a417a8035003e) (w 0xf400f803f0822 0x2f9a03cc08700da 0x257c0ce81cf1cd2 0x286c4d58587000e))) (q (q (w 0x26434580bb0926 0x20e03486ef076a 0xf9416585771aa1 0x2641bc8c3d1816) (w 0x1ca042c0070dde 0x7c26686df0106 0xf9200fc5c9006a 0x25ec3418e930cda)) (q (w 0x2f4074843505fa 0x1a437783b5026a 0x7c44e4083800e 0x1b401e803f00f2) (w 0x273c082401f810e 0x273c74440798a76 0x283411e80630886 0x1a2c2b580790dde)))) (q (q (q (w 0x13642d1809b00d2 0x1e601a85730dde 0x35dc48885f101f9 0x13403c856b1146) (w 0x15ac0cc404d806a 0x1a41858135076a 0x15cc03c8579009a 0x1b41f386ef0afa)) (q (w 0x21c00f80f1007a 0x298a00fc007006a 0x35d4059403d800e 0x7c453404d9006) (w 0x1b6091800e803f 0xae00386e30055 0x7c44e889510e2 0x21e00f889480f3))) (q (q (w 0x1e622881fd00f1 0xef42dd85990fcd 0x12fc325881705ea 0x1c20883e70b92) (w 0x35c42e8814e8137 0x6c3b8810314b2 0x1ee406e8001003a 0x1f0c05e877f0f12)) (q (w 0x145c33c8b95026a 0x6e0038069001a 0x6c4009842900d9 0xb4c44e88970282) (w 0x136401f801b000e 0x1e404380f7006a 0x144c4e2401d803e 0x15ac6c1403f92be))))))))) (q (q (q (q (q (q (q (q (w 0x2e54568406d803a 0x2f1c01e8efd04b2 0x5c0728007001a 0x341688517026a) (w 0x72053c00700d2 0x56c3d540ad8ad6 0x227c44b88a5002e 0x13642d180071146)) (q (w 0x228a00bc007000a 0x1c33480050136 0x136405380ad002e 0x3dc00e806d0b46) (w 0xd403c8087003e 0x7644e84f9002f 0x5e00e85b1002d 0x761d385f91419))) (q (q (w 0xacc301842b170d 0x1824151401f800e 0x180c1f38071043a 0x12ca01ac0070566) (w 0xd4036c00f00ee 0xf9c103857b0c16 0xd600382b30c06 0x6fc5068095074d)) (q (w 0x5c1f3803510fe 0x7c45482b30c06 0x1834116401f800e 0x24c20181df082a) (w 0xd60038071043a 0x11fc04981e10829 0xd4007806d00ee 0x50a01ac007040e)))) (q (q (q (w 0x15bc3258955136e 0x226445288a30926 0x226c44a83690ace 0xd406580170b46) (w 0x180c1f388a90a0a 0xe4400f8751113a 0x7201ac0070b06 0x23740da401d800e)) (q (w 0x1b6380895f0952 0xd438086050491 0x7e4388007003e 0xd648680151245) (w 0x14741ee856f04e9 0x152c60a86ef13a6 0x22a401a80c106ce 0x1c600380170cd2))) (q (q (w 0x1de0448ec503d9 0x138c1b48efd067e 0xd40608071122a 0x5c45486690b46) (w 0x161c46c4035800e 0x15d43248081084a 0x5c37783691d7e 0xd400385c90cd2)) (q (w 0x1e3c40040359152 0xb3441683f90202 0x272418286550b96 0x72c4e980150fe2) (w 0x19a4451801586d2 0x31fc11640718ae2 0xd6282803480f3 0x1c200ac5710029))))) (q (q (q (q (w 0x1c31983e7189e 0x20600a88a280e3 0x168432e841500f1 0x1c40d9808102d6) (w 0x19a41f380350c66 0x22540038505002e 0x21c444e801f114e 0x7c282824c806b)) (q (w 0x30540274071806a 0x13e2a58a0d12f6 0x1da038c0711139 0x249419289171dfa) (w 0x1b42ba833701a6 0x22a42d183690dde 0x226a036c007002e 0x3bf47624077802e))) (q (q (w 0x2fdc5f087450636 0x124c02c81a30bce 0x16600382930e02 0x22644528e910ade) (w 0x159c03685a300ee 0xd400f807106d2 0x1c092401f912a 0x7e438801f006b)) (q (w 0x192c2b785850285 0x1dc4340875680db 0x15bc01d83f90ff6 0x192c0e589a515f2) (w 0x7e2b5801e8077 0x34540e5856f1c05 0x5a41328bc30a1e 0x192c14d40719092)))) (q (q (q (w 0x1f4c5fe81d900b6 0x326463d87b90eb6 0x34546df856f17ce 0x8cc2a5854917c2) (w 0x1f4c14d405b800e 0x29447388e3178a 0x8cc076805b0b1a 0xcc1cf8c0b183a)) (q (w 0x5a41b482650ace 0x1c203cc07700b7 0x238c0b482650526 0x5a403b8079079e) (w 0x12ea038c01f112a 0x159c2424079802e 0x262a040c56f0b1a 0x150403c876b16a6))) (q (q (w 0x2fd203cc00700e2 0x15bc0318dd30d42 0x283457d80810ace 0x22a43778ab5047a) (w 0x7c03b86690b46 0x225a031c00700f2 0x128c293407980e2 0x160c0318079167e)) (q (w 0x1c00b801f025a 0x1c30182ea80c7 0x18e031889480f3 0x1bbc55a833300f1) (w 0x1d6a040c0771152 0x19b453f8b3b1d9a 0x15bc0e788a50c46 0x2bec605856712f6)))))) (q (q (q (q (q (w 0x1bbc4af8a0d047a 0x18c03888a91572 0x20400b801f00ee 0x1dac1754081800e) (w 0x50a043c0070c06 0x30cc12d864908c2 0x161c01c40898b46 0x2f1201cc4930482)) (q (w 0x228c044858b1802 0x227401c889900da 0x168c2a18549114a 0x1e1201cc0f50e02) (w 0x1040f7406d8ace 0x11cc33085db0162 0x1f141ea85f108f6 0x228c2cf8c3304b6))) (q (q (w 0x3d444e803b1132 0x21540358c77000e 0x15c4096888f0b06 0x21c01c88a513ee) (w 0x18c03b80170102 0x7e44a801f00e2 0xccc0038a310be9 0x180c0b489bf0073)) (q (w 0xa2a01dc0070dde 0x1060b489bf067e 0x18e383862f0e15 0x21c400f85070bb9) (w 0x206571801e80e3 0x20400b86b11151 0x152c01d4087803e 0x1dc02080770c02)))) (q (q (q (w 0x1b6c28f403b912e 0x21a020c0070bfa 0x180404080410076 0x160c00f8071025a) (w 0xee4528895002e 0x2272020c00705d5 0x2d6403840818222 0x5a44e080790666)) (q (w 0x21e44a80710076 0x257c044c00708ed 0xccc44b80470976 0x5c157860300f2) (w 0x11e00f8087000e 0x3a6a03cc13f14d1 0x15bc0d686710ace 0x2152049c64b0926))) (q (q (w 0x223c14a873b13d2 0x152c44c84bb08ee 0x1ac1524095800e 0x27dc447863d1152) (w 0x5c44b8571012a 0x256003807715c6 0x1bbc39a80931131 0x228c571864b012a)) (q (w 0xec00f80470042 0x7e44a808700e2 0xbc201dc00705d9 0x1c18a4047800e) (w 0x21e0038a2880e3 0xf7a049c00707b5 0x1c1f34095800e 0x29600382d28137))))) (q (q (q (q (w 0x2cfa053c00705a9 0x1c1a240ad800e 0x2ce00383f68163 0x242205dc00706a1) (w 0x1c1ff40c5800e 0x376003841481b3 0x10e2075c0070851 0x1c5b540f5800e)) (q (w 0x406003845c81fb 0x31aa081c00717c1 0x1c0954105800e 0x44600384ae8213) (w 0x130208bc0070581 0x1c2634119800e 0x4ae00384d6824b 0x13c2098c0071bfd))) (q (q (w 0x1c5414133800e 0x4fe0038c62826f 0x2f420a1c0070f55 0x1c2bd4147800e) (w 0x53e0038afa829b 0x13aa0a8c0070bd5 0x1c1c64155800e 0x5660038e6282af)) (q (w 0x120b0c00704a5 0x1c2124005800e 0x5be003819c82c7 0x2ea20bbc0070bf9) (w 0x1c32d4179800e 0x626003866482f7 0x117a0a0c0070281 0x1c24d418b800e)))) (q (q (q (w 0x65600382d8831f 0xd2a0cbc0070711 0x1c1284199800e 0x67600381ce8337) (w 0x180a0d1c0070661 0x1c01341ad800e 0x6be0038318804f 0x156a0d8c0070735)) (q (w 0x1c0d541b3800e 0x36003800c8357 0xb20d2c0070349 0x1c2d0402d800e) (w 0x6de003835c836b 0xd620dec00708fd 0x1c25a41bf800e 0x73e00381e2838f))) (q (q (w 0x113a0c0c0070301 0x1c17041d3800e 0x766003868e83af 0x10020edc0070869) (w 0x1c06041df800e 0x1e00384e88183 0x7c00b8277113d 0x7c44f41e190e2)) (q (w 0x1a8416585b683c7 0x272428e84690aea 0x1bbc0e587f106d2 0x1cd406e8b5c83d3) (w 0x6d40b586490cba 0x5ae00b809b0c66 0x2ba0dac08b0f45 0xcb44bd8337067e))))))) (q (q (q (q (q (q (w 0x7ae28081e2815f 0x26420fac01705bd 0x2f3421d854f036a 0x18d42368a0d1c9a) (w 0x19240b185750c36 0x5c04d836912f6 0x9f4377817b0b3e 0x53c01f41b58dbe)) (q (w 0x76c182403f86e2 0x36fc11b814683f3 0x7bc4e2820304ae 0x38442f1861b0382) (w 0x17b42cf801702c6 0x129c0cd41638dbe 0x1cf402580670aae 0x22a4025c2b3035a))) (q (q (w 0x4a400e406783c6 0x7c00b889b062e 0x13940f0812986d2 0x19e03382b3035a) (w 0x72c1b485a303f1 0x228c0b588a88337 0x5ae0cd84fd06d2 0x226c0da81e91145)) (q (w 0x19c0b580170b46 0x14da033c1e103c6 0x66e033816b802e 0x6b43a1814d0289) (w 0x78c0cd88a7036b 0x7be0e585c483d3 0x22720cdc19b114d 0x84451836903de)))) (q (q (q (w 0x7a40f080670336 0x8f4127841a80cf 0x754365886f0ba2 0x3a4177857713ea) (w 0x302c37788fb1162 0x1a320cdc97b0caa 0x1d2415680410e2e 0x6b44bd86490336)) (q (w 0x66e2c880770566 0xe62a380391dd5 0x66c0eac197112d 0x19c02584fd1152) (w 0x27d20cdc1e103c6 0x25ec341846d0236 0xde40ea888e8237 0x742a7819b0236))) (q (q (w 0x139400f86ef0072 0x22a403b82b3035a 0x7840f180670096 0x230400588b0803b) (w 0x12e27e81e28073 0x2241db835f03f1 0x2c0bf862704fe 0x72c4fa8039112e)) (q (w 0x78c29085a30b92 0x297a08dc1e100ce 0x302c0e481c30afe 0xde44fa80d50a72) (w 0x1f447d417f81d2 0x22a203ec9051216 0x46c03e800b8016 0x12c00e806703c6))))) (q (q (q (q (w 0xfc0fc407d83c2 0x280471182bb0462 0x168c44c81cb00d2 0x1f40f0801d0096) (w 0x281c0248826807f 0x8b4045843b087a 0x2262024c1630cba 0x26c024408b8096)) (q (w 0x5ec2cf84e5003e 0x1a434586df04fa 0x1dc0bf88a30116 0x19c00e807d007e) (w 0x6d416f401d83c2 0x29ec16f403f802e 0x24ca024c0170822 0x634500407d86b6))) (q (q (w 0x18040bb8a7b029a 0x225c01f804900fa 0x78c033801d02d6 0x84382403f83c2) (w 0x49c0fa4049920a 0x76452801d007e 0x5bc2a78547104d 0x1d8c0e68136807f)) (q (w 0x151c03140678f66 0x19a031c83d0866 0x2252033c0d5019e 0x54c031401d803a) (w 0x72c0ed89a480c7 0x11b41658a5c80fb 0x15dc06a8c0b0392 0xde44fa8c3d08a6)))) (q (q (q (w 0x19c431884de8237 0x1d7424583bf106e 0x1bd41f681d11322 0x255405482cf0d32) (w 0x192c68a8369073a 0x49e0f588708153 0x34209bc00b112d 0xe7444d81d10152)) (q (w 0x168c1b48e55059e 0x2a600e864b002e 0x2a409bc13703c5 0x207c071415389ca) (w 0x18943ae814f02de 0x3a8c68a801f0b76 0x2eb41bb864b0dde 0x231447140e3803a))) (q (q (w 0x16ec31288990f8e 0x2eb41bb864b1a2a 0x1394054815301c6 0x228c093804b003a) (w 0x1e6c5e48d1c8097 0x10cc165833714d2 0x29c01d40a99322 0x5f40c180dd045a)) (q (w 0xa5c18b88611166 0x7447d891b0352 0xf8c012845903c6 0x26c0d685bf08ae) (w 0x27d201dc0170346 0x209a071c4530fc2 0x106c21d848b0a52 0x19442f083e9080a)))))) (q (q (q (q (q (w 0x54e36f84e50c92 0xe741938d151cbd 0x54e1b4810b02a6 0x60c11680a7027d) (w 0x242c42f817d0352 0x343c07181530072 0x1b7c093801f0076 0x11641de861b03ae)) (q (w 0x115c1f180250022 0x5c04d81ad0b7e 0x7433481e309fa 0x12c2cf80cb0346) (w 0x37d46ba82fe8023 0x283447e854f0a8e 0x70400e80170252 0x8bc0b080bf0586))) (q (q (w 0x443808645044e 0x16fc0d1861b08ae 0x167c36f80cb03ae 0x26c0d681270096) (w 0x46272801d0cd2 0x434728818d01e9 0x26c74883a10666 0x74149836903c6)) (q (w 0x246a012c011024e 0x18fc746403b8186 0x20340798959060a 0x2fe2418c308097) (w 0x238a061c025026d 0x32e3d28173145a 0x38e14682850f8d 0x5cc35182fb0269)))) (q (q (q (w 0x2e8453f87a10dea 0x36240c8848b0eb6 0x299c0e481c30f8e 0x1a407180bf1ca2) (w 0x346205fc11b0196 0xb346e9811b01aa 0xc0444381c90d42 0x24140ec80270686)) (q (w 0xde45d6857f1246 0x1bbc00b85a30292 0x44061801d004a 0x3d627e887c81e7) (w 0x168c07a807d1145 0x740f180110a02 0x21fc021892281eb 0x1b9c20882f5002e))) (q (q (w 0x18941b740438cd2 0x16ec46287710d02 0x72c3258bad134a 0xbec0ed410d910e) (w 0x14c40658037085e 0x25ec34180d50a8e 0x206c05f403791a6 0xdc1b880bf8196)) (q (w 0x10c086807d019e 0x3cc28080f50616 0x139400f809b0b46 0x30c00e86e7004a) (w 0xdd201bc1e30022 0x1924749866b0cda 0x1bbc1da897b0d06 0x1a8c17c82048087))))) (q (q (q (q (w 0x1e7c3d2881901c6 0x2640b781730a5a 0xdc439183710dde 0xed434580850086) (w 0xc2c03480830132 0x168c47e802710fe 0x139400f80170136 0x30c37380250dde)) (q (w 0x1b7c2cf85c90022 0x1f6045801d006e 0x403083c513c1 0x15dc53f87fd0096) (w 0x2fa000c3790afe 0x1a40218371019e 0xc2c46980010f02 0x167c36f808b00fa))) (q (q (w 0x168c37380370b92 0x44272801f0136 0x9400e80c303c6 0x60f184ff114e) (w 0x24ca008c8a702d6 0x145400840258432 0x21ea01bc89903c6 0x6e2021c8871caa)) (q (w 0x9637380251caa 0x10c01281851145 0x146439c87471152 0x44010814d028a) (w 0x78c00e801f035a 0x109a00fc0370002 0x7c008889d15d2 0x2ac00e8001006e)))) (q (q (q (w 0x7c0088021113a 0x644a80370002 0x278c0ab401181ee 0x29404d80eb003b) (w 0x238a00fc0010dc6 0xd8c081402580aa 0xe040e081ff046e 0xe4400f403786be)) (q (w 0x2272021c1f5003f 0x19c031401f803e 0x15e400885a300d2 0x7f2025c6d90dde) (w 0x10c36e885b0e86 0x222202ac01f0002 0x145448b804b0a32 0x1544a2856b1276))) (q (q (w 0x1dc0008043000a 0x89405d401f803e 0x10c0088293001a 0x225c00fc01f0002) (w 0x48c075800e8087 0x2940a08013035e 0x1b8c00f88970002 0xdcc5f240138002)) (q (w 0x12e11188a8803f 0x229c00b80130a6d 0x5e09c888e8027 0x4c00b84ff1139) (w 0x5c587889c802f 0x405280130086 0x2764101401783fa 0x14543a38271030e)))))))) (q (q (q (q (q (q (w 0x9c059818d002e 0x1b7418781f10382 0x4440088005014a 0x4009804302aa) (w 0x227427d8bb68003 0x2a5448f4005913e 0x127c4804005800a 0x226a002c0051566)) (q (w 0xc72008c89d00be 0x39fc2cd8c53169a 0x246c08f82bf0206 0x307411980c91286) (w 0x424724839f1816 0x4e000836902d2 0x3a042b78d970639 0x228444c81030b36))) (q (q (w 0x302c60e8567057e 0x4245ac82650e9e 0x1c04000836902d2 0x229c44a84f70026) (w 0x42400c40138022 0xafa00bc00102d2 0x15bc00b831d0b36 0x159c07682330206)) (q (w 0xcc1cf8c0b183a 0x4c44d40179c92 0xda406480168027 0x4c4778933125a) (w 0x440a4810902d2 0x227c44b8001000a 0x460158bb6800b 0x55a009c095022d)))) (q (q (q (w 0x5e09086e3012a 0x11a00ccab31136 0x74013c0950356 0x1600c8004803b) (w 0xc340ee80dd0025 0x6605281bf18fa 0x72002c0051139 0x763718095014a)) (q (w 0x3a2422185771875 0xf441e38c4908d2 0xbdc073801b020a 0x1a473a800d026a) (w 0x16002889e8067 0x34a021c10910f5 0x11e30e8e9f179a 0x3924325828f01a1))) (q (q (w 0x4241b482bf06ca 0x15644a800102d2 0x22540838e55057d 0x124c1ca828f050e) (w 0x17c084816900aa 0x226c4538001000a 0x15644b889f113a 0x7408480170021)) (q (w 0xd7c60240118002 0xe844888069057a 0x29400884f71106 0x3400e802b0dc6) (w 0x1402a801d0526 0x4402189008023 0x402a802b003a 0x248c14981de8023))))) (q (q (q (q (w 0xd7c00682cf0742 0x45418981c1000e 0x248a00bc6e3014a 0xd7c0e081e5059e) (w 0x22d409083110626 0x5c43f81090ae2 0x1b8c00888fd123e 0x402a80a5000a)) (q (w 0x22dc4dd80188023 0x307c56781d31152 0x22040db8333173e 0x5e000892d001a) (w 0x2e542b7836b0aa5 0x1bbc023872f143a 0x22dc67d8019126a 0x5c08480270ae2))) (q (q (w 0x2474496892b001a 0x154052801111fe 0x3452002c001000a 0x6c2008c10313aa) (w 0x5e51384c50b12 0x4200cc0011141 0x328c6598c1d06a6 0x159c1d0839f0e9e)) (q (w 0x4f2008c3c306d2 0x56c104802780f6 0x6428288990022 0x84451f402b821e) (w 0x10409e81a5041e 0xccc32481a702ea 0x257c4bd874d0ade 0xda401587010a96)))) (q (q (q (w 0x40028ab3021e 0xae44a8871114a 0xc1410280310261 0x30405781c31dfa) (w 0x5a00ac01506d2 0x22641e180110b0e 0x5443885050032 0x4644a802b000a)) (q (w 0x567398bd70d05 0x2152008c011113d 0x2acc0878175004e 0x244a00bc36913fe) (w 0x6c2013c00100b2 0xf0c2f381ed017a 0x9c44c84931a52 0x3a4402788a90a0a))) (q (q (w 0x159c008856f002e 0x2254438800506d2 0x16c44a4011913e 0x4444f80010212) (w 0x17443924011800a 0x29142318dbf1a2a 0x28b460e811f0206 0x302c132839f0e9e)) (q (w 0x229a00bc3c306d2 0x1d6a008c8970022 0x8f40a78be7033a 0x354377895f17ae) (w 0x9c0a78c0a804f 0x9e377895f047a 0x15bc2a4858700d9 0xca40d2822c8057)))))) (q (q (q (q (w 0x6f400781250082 0xccc06e83828063 0x21c4003802d0062 0x1e37184d9039e) (w 0x145c4af83371761 0x1b8c0ab402d8a96 0x15bc01688a90126 0x15c404f86790ace)) (q (w 0x102003c00d000e 0x31f41cf81a50666 0x2acc090831106be 0x1b8c05280070212) (w 0x4008800d000a 0xdb43a780a0800b 0x460128204800f 0x7dc40083f916ad))) (q (q (w 0x9542d98c270ec6 0x19641e485e90b36 0x15dc4218a7f003e 0x33c61b80070afe) (w 0x19e406a8a9f1c5e 0x225c002889e800f 0xab41064005913a 0x6944b4401f815a)) (q (w 0xb6022801f004b 0x4a007c1bd001d 0x4e05286e30302 0xe1c4b481a503e5) (w 0x79c1d886130063 0x36c03588550556 0x444c8391005e 0x544454802d001e)))) (w 0x2acc27b80130112 0xb644d8005012e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229),(1,8120885333),(2,136354475802710),(3,250089882977007779105418240025),(5,123708011151415),(6,12281454625),(7,103363892002856),(8,14942245532064094142489),(9,968391030826524712),(10,309515538740452556565773795358),(11,168798665233462788047997441020802577465369),(12,100),(13,3711990468473081536168492777414681),(14,968391030759415848),(15,1139543209829449768),(16,2040039),(17,9335016339795132284992),(18,869299742517223464),(19,309515538777373066310353084441),(20,309519165960628739777614954540),(21,3579087231799142047769),(22,614085967264105486964736294952),(24,574473698584347788778824523816),(25,30408362283545442519912401545818529817),(26,1253440),(27,292673245253073270390683691911254733340713),(28,8301746470084439105566),(29,900788101638062144),(30,378324911237775366),(31,2535538910939043015529204457783326),(32,1540260),(36,963886881375567936),(37,123708011634812),(38,27203708975708466323988502),(43,563006583035379751),(46,16711868488),(50,563017030543646797),(53,88521356869648),(55,79723788034088),(56,135252682399894),(57,14430150752),(58,963870384137904182),(60,85232590967013041462558738),(63,8560194579840212541480),(64,16710811672),(67,2040053),(71,7932924208294994952351),(73,2072821),(74,2007253),(75,1581080),(78,68177841938519),(81,16980386005),(82,1499315),(83,1532083),(84,2535524053240387851791576447942686),(86,16980123837),(87,4612190477665109000238),(88,136901949841558),(90,132506789158952),(92,1139547611433148456),(98,12953559214),(99,486444291267928137),(102,4575337522466172297257),(107,15101141078),(108,140754200363191),(109,3579046692802204409862),(110,16980091054),(112,1787946096174227460),(124,1040437629077045423),(125,596755109130158623142101393433),(126,16980123831),(127,8560329629548272869401),(128,16376103095),(132,1026874047126118425),(133,62129655259183),(137,37783064393052364340650006),(140,1139548161390117057),(142,8322490455),(149,563005484933226569),(153,563005485268770889),(157,1035945570361876582),(161,1085491218207924384),(163,288263915149049900),(168,14295728275),(172,10773353456489376055300),(174,14647097623035779424273),(182,15101247612),(184,106113677393950),(187,1121531563320606913),(188,106115153993800),(196,846732261457567817),(197,118210453495967),(199,140750441668753),(202,563012082606973001),(203,132506252222623),(204,37783101318042068376133636),(207,125352715100252),(208,123703380148278),(210,11611185192),(217,16980123826),(219,14295728311),(221,2039832),(223,139100503253032),(226,279803466271389520010502455314),(227,1085495065156059176),(234,132506251944000),(238,100617059360808),(242,127005875298344),(256,100066162122806),(269,8892371075659052679208),(286,68727664771117),(288,382849953690755077),(293,309519165702374333741468598316),(298,463926289104052231),(302,136905372803112),(304,18777576760563608337073105003390361644),(306,35737819283488),(313,6752071343057886617641),(321,14290681738965079227760131378832801796),(335,106115355779112),(336,1013428121980534848),(341,106114751537192),(342,132504104607784),(347,132506789404712),(348,132503030603816),(356,31133455808768451700531209),(360,391835709717291015),(363,128108608430120),(367,16644751572),(377,255041340054112651657076809753),(395,35737819144217),(397,33539064520726),(403,60477502054422),(445,1026938926835466336),(448,7932955736241568268447),(466,105011548659815),(468,76473561092631298334531624),(477,2535556246633323030260554492166148),(488,454903699236659205),(537,224306412503116),(549,79169199546393),(553,60476830769177),(561,3726625152293264719880),(570,563003834994483255),(590,15101255764),(598,77380144830927622167199917),(605,138552692973661),(607,3800421132488487018521),(653,53198639737299335484858408),(654,68726389481519),(667,14363033721),(668,60477300727830),(669,3542193746401240399948),(683,139103322218702),(698,563017027993190445),(723,563017030409134125),(730,55529901105197),(739,77380144848943670346776751),(742,4612077873380773568558),(756,55531042119757),(803,391854952915779628),(807,508963389318815791),(817,279805582334349753724082651168),(825,309510702373046261654355296300),(828,35737282355232),(831,116556286443604),(837,5302198280),(865,68727060881509),(868,309516142465384498046771232799),(874,33854018585793031328595999),(876,8322211925),(913,2535581003922877761965156278419502),(916,76473561092628545931092036),(918,252566972018359216770139103300),(919,68727060865116),(940,222855504085979434330626260996),(951,88859848225856477404135430),(957,1294423),(973,3350811),(982,3252517),(988,3252519),(989,68726255534125),(990,563017030409297997),(995,222105241501740),(996,224854020571180),(1005,216060075294796),(1006,2515268884362967553689804870402126),(1025,222657145061452),(1061,563005483926495240),(1074,463926289976598566),(1128,279807697290302658488111005712),(1133,30239925461017),(1137,222656809082886),(1139,224855832338438),(1164,391851654649405462),(1200,3800421139085892444185),(1201,8485894133808118554649),(1203,67077793480751),(1204,106115691282591),(1213,8389509182),(1224,3320765255823988736044),(1239,819741999438700567),(1250,8389492796),(1251,328779816906178577),(1252,35737819299878),(1254,499947391085232153),(1255,68727664648261),(1259,35737349390367),(1272,37782363340203724858834988),(1273,14905478154053365456928),(1274,30239120154649),(1275,508960090381033489),(1286,8389492828),(1290,8187682863),(1291,508960090381426720),(1294,563017031214440493),(1299,454914145604223049),(1328,8412616117598292582454),(1341,2039880),(1343,217709342736460),(1346,16711852118),(1350,3800308532600386084889),(1353,9445854496202494361654),(1354,116558836539476),(1359,508942494772486169),(1369,1294433),(1371,33854018585804027250196524),(1384,30829748465705265861550086),(1385,1121496369216421942),(1391,5192923329948073421049376833667134),(1395,62129320009773),(1409,77380587606836832525320352),(1463,15100485704),(1468,9298185943824139460677),(1482,68723839295520),(1487,508942496047636512),(1500,125354929586273),(1502,1787959290313760772),(1513,8892371093253319286929),(1515,68726255427661),(1534,15089819488501457166344),(1541,34088551653395),(1545,391851654649405465),(1550,3691388975),(1553,33853465129440271045066768),(1555,3726625152843020312601),(1586,55531578957860),(1587,3320765255824458637356),(1590,6107603012),(1597,1837521980522930254),(1598,105015642783903),(1623,5302198340),(1635,56631426162767),(1674,7382458423),(1682,9335137992517052792977),(1692,35738154688537),(1696,1783455692431409196),(1722,3320765255824324354092),(1733,463918596079820822),(1742,103908211154969),(1754,633901773675279406685503455420),(1755,16711950420),(1756,47833453633555),(1786,7584186447),(1815,35737349382169),(1832,328789163828871193),(1849,563005484866117705),(1852,454917444138770437),(1859,7583948848),(1887,67077591801911),(1895,47834259382294),(1937,1783494178157273166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696052 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1a2425881c70119 0x1bc28d874b016e 0x21540c782ab0122 0x2401780db00d6) (w 0x54400740098722 0x1e6c6058078801f 0x15bc2198d751322 0x95c2a2854d0c56)) (q (w 0xccc062870b138a 0x13dc44c8009001e 0x4c37788a1112a 0x43808ab30292) (w 0x1404b802d1136 0x42404b4009913e 0x21c2009c005001f 0x4c004402d8212))) (q (q (w 0xc2004c89f0002 0x4e156801f016a 0xbe1308cc711a1 0xaac03f80250761) (w 0xc604b8004804b 0xba013c54b004d 0x193c5738d1502ce 0x2282017c64b0cc6)) (q (w 0x41c888a9004e 0x228c2cd802e804f 0xe4400988a50032 0x36d2009c41105ee) (w 0x7c4b4863b095a 0x2b404982ad0e7e 0x2ff402988e6803f 0x59c4fb856f18f6)))) (q (q (q (w 0x21540358024805f 0x7c4528391005e 0x9c056801305ae 0x136401880051566) (w 0xac0c440138012 0x9c05680191132 0x1400480310026 0x7e0bc82008027)) (q (w 0x445d81331181 0x225200fc01f0ae2 0x225200fc01f01fa 0x24009801f0316) (w 0x29c0d94009800a 0x26004889e8027 0x1444f8001001d 0x1ca2002c89d0012))) (q (q (w 0x229a004c3c30126 0x31f40584005800a 0x226c0998898801f 0x13e445485030032) (w 0x7e44f889d000a 0x1cd2012ca850009 0x192c50b85410012 0x9e04080048013)) (q (w 0x3e0df8121001d 0x200c4f983330011 0x5a41b4856f0ace 0x166c1e185ad0c3e) (w 0x2400788948013 0x1742b8889b111e 0x1b6c05c8019114a 0x8401388a3113a))))) (q (q (q (q (w 0x225c002801f004a 0x9740bb4009913e 0x7e36d88a5001f 0x22a2012c4f90009) (w 0x7c01284bb033e 0x227c00080050012 0xea41d283b2803f 0x21c08c8b030dda)) (q (w 0x2ee2012c73b015a 0x62454a40278002 0x2b40128541004e 0x942b888bc804b) (w 0x69402040258042 0x4c14f83b312d2 0x2262009c73b015a 0x2294009889f004a))) (q (q (w 0x140c007801f09f2 0x227400480050db6 0x4283802c8013 0x227444f80050012) (w 0xfea002c89f0ad6 0x36e409a8ecf00d2 0x2616880e50992 0x98c1d0812f0609)) (q (w 0x1bbc75f8369183a 0x4e06a80e0801f 0x1443885011139 0x2f4c2ab8d24803f) (w 0x24c56f402582fa 0x52013c0050e7a 0x1944c8402b86be 0x11b42bb80af005b)))) (q (q (q (w 0xdb44eb897b142a 0x6437785a7172a 0xc0403286c8805f 0x169c017814b0226) (w 0xc600c83690dde 0x155c38f84a70b8d 0x37415480dd0e7a 0x11627e80048087)) (q (w 0x11e00280a31151 0xae4063861b004d 0x112c2a080430972 0x22a444c801701f6) (w 0x1402280471136 0xda400c801f025a 0xa2418d86d4802f 0x38bc2298d390cf2))) (q (q (w 0xda4546815f01d2 0x10e27a8004804f 0xc144328bbd1a81 0x72c0668e791392) (w 0xda400285830b36 0x5941488264808f 0x17a46368c22809f 0x1a4613805388c6)) (q (w 0x142c1891b16f2 0x218202ac0010032 0x14a012c8b3004a 0x940348c270786) (w 0x11c451804f00aa 0x11401380431136 0x7c0028583002e 0xbcc1dd40178032)))))) (q (q (q (q (q (w 0x14ac2cd80d508ea 0x2f5c05480af0986 0x25ec018846d001e 0x6460586ef0aea) (w 0x1424e8369003e 0x57c003400f802e 0x5e0498100800f 0x34e419988a9112a)) (q (w 0x9e27a88ec804b 0x5c04781dd01b9 0xc605281bf111e 0x3c01288a9112a) (w 0xcc4864025803e 0x1427a800711da 0x6400f800f008a 0x33c1414007804a))) (q (q (w 0x35444c80690786 0x1c24e8895001a 0x7c0028045004a 0xba003c00f0032) (w 0x9c002402582be 0x9c00e889a804f 0x32bc633402f8722 0x23ac53080151ce6)) (q (w 0x1bbc2d380050b06 0x2642019c00117ae 0xf0c739836b195e 0x142c188b3002a) (w 0x10e5eb86ef0b4e 0x484038802b1131 0x343718b950086 0x160c022802f0066)))) (q (q (q (w 0x1c0128019000a 0x238a015c01f001e 0x6c486402f84aa 0x7c002802709ea) (w 0x11946138898804f 0x70400883930ce6 0xbc057835f0702 0x2e5433c87c70086)) (q (w 0x2f5c01980a5001a 0x940158045004e 0x3c00c801f0b4e 0x12003c0070dde) (w 0x1f74513400f8542 0x1a7c350857f0aee 0x46002858311b6 0x3c00881d50071))) (q (q (w 0x7c00285830076 0x3e0228019000e 0xb2c3dd802d156d 0x15fc2bb82630d3e) (w 0x6422989f511b6 0x127400240118dde 0x23ec0cb88b2804b 0xddc657803e804f)) (q (w 0x160c01380150786 0x6400f8011000a 0x1c022800f004a 0x1c0d08004801f) (w 0x166c0ac4011801e 0x225a00ac2410e5a 0x4c4e34007800e 0x204400a84a1111e))))) (q (q (q (q (w 0x32bc79187db0f5a 0x2dbc1e18e730256 0x2f5c0028583032e 0x1c00c801f0022) (w 0x50c44a4013804a 0x29fc611815d02e2 0xf0c7398c27195e 0x2f5c003801316de)) (q (w 0x142c180250022 0x22740078019003e 0x14413f821a800f 0x37c00681350742) (w 0x794187835f0626 0x2292007c0a50dc2 0x12003c8a7000e 0x1e44e800709fe))) (q (q (w 0x14272850d0a6d 0x229c008c871000e 0x44c2e88c128027 0x561938369139a) (w 0x174409d82b701fd 0xda429c83051826 0x9e272807501e2 0x6400380f10029)) (q (w 0x4ea015c895002b 0x1394013800f013a 0x14743234027800e 0x2e5437785a700ca) (w 0x3c4518019000e 0x3e013802b001a 0x13942c180231151 0x9e3bd80068047)))) (q (q (q (w 0x15cc0ad83d10eb1 0x2dbc0a182c907de 0x1c002857d1162 0x15e400c859b05ee) (w 0x1c00c86ef00ca 0xb62be80068057 0x3c00281d5004d 0xc12007c8a70026)) (q (w 0xda4078891900ae 0x1a013c0070027 0x194323402f823a 0xce00386ef0032) (w 0xcc0048ad10079 0xb4400187c91002 0x3433c8b95000e 0x5400c86ef0b4e))) (q (q (w 0xbc0088015112a 0x8c0024009801e 0x21c2008c009000e 0x8e0048015806a) (w 0x1a4425868b0099 0x15cc00285091132 0xbe003801901e2 0x8f463285790a75)) (q (w 0xc2c1802f0326 0x642b986ef000a 0x402017c895000e 0x22c445e80f9018a) (w 0x29404a802b005a 0x14dc00281d5005e 0x139400480110046 0x26453800f000e))))))) (q (q (q (q (q (w 0x13940b6400f8376 0x23b46c588ea8023 0x8e06c80871526 0x15f445a8d8b1179) (w 0x142c01089af14f6 0x3c3a1825d01b2 0xae00280070012 0x1c47680130cfd)) (q (w 0x2b4c01389148027 0x9e01080050b06 0xb6003802112c5 0x29fc07787b90edd) (w 0xb4549802307de 0x15cc00980270f7a 0x142c28a86e70af2 0x1d0c12e80d9010e))) (q (q (w 0x2400886ef001e 0x4600c8005000e 0x12447e896111d1 0xac0cb801114f6) (w 0x97406c850b001e 0x243a1800709ca 0x12fc003400f800a 0x21c445180190786)) (q (w 0x1464285889b14f6 0x140048021001e 0xc5c0e24007914a 0x7c00380050b06) (w 0x2264039889b0786 0xda400c8c0b008a 0x225400f80050b06 0x5c6ce80308013)))) (q (q (q (w 0x223a007c01f1152 0x19e45cf83a1006e 0x1c0078293153e 0x2400680a5003e) (w 0x4606b8004801f 0x37d408589f11135 0x287400c861d0e5e 0x1c1c8801d172a)) (q (w 0x3c3778009001a 0x3540cc8e508027 0xdec49089130052 0x400380050b06) (w 0x92c00d8898802f 0xcdc33c8011002e 0xa4c74383a304e6 0x3400f80070026))) (q (q (w 0x2274007800905ee 0x1400588970013 0x12c44b400b912a 0x2600480050016) (w 0x11401281951131 0x22740048019000e 0x1732005c11d0013 0x1874377896718ca)) (q (w 0x3600380090016 0xccc006818d0081 0x6430e8a0d138a 0x16d2006c00b000e) (w 0x160c3918147139e 0x259c6fa80050006 0x24005861d0dde 0x3c42b9831b000e))))) (q (q (w 0x1c30e89c5001a 0x6400a80090016 0xb7a001c895001a 0x18744e28333036e) (w 0x1b9c27280070032 0x229c001800b0012 0x1436c8db68007 0x1a002c0030012)) (w 0x445080050d86 0x180211146 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h10 h14 h28 h44 h47 h52 h58 h59 h63 h64 h78 h92 h108 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2696052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1012 u52 52) u148 148),Z1799,Z2684⟩,⟨⟨Z187,Z3930,Z187,Z187⟩,Z1187,Z2016,Z2897⟩,⟨⟨Z534,Z4070,Z534,Z534⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u108 Z2256 108),Z3158⟩,⟨Z820,Z1582,(R u47 Z2404 47),Z3417⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3746,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1046 21),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2766⟩,⟨⟨Z370,(R (R Z3953 u14 14) u78 78),Z370,Z370⟩,Z1214,Z2035,(R u57 Z2928 57)⟩,⟨⟨Z557,Z4116,Z557,Z557⟩,(R Z1470 u157 157),(R u108 Z2272 108),Z3205⟩,⟨(R Z906 u17 17),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3471⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3820,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1102 u150 150),(R u37 Z1907 37),Z2797⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3979,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,Z1232,(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨⟨Z656,Z4144,Z656,Z656⟩,Z1518,Z2329,Z3306⟩,⟨Z936,Z1724,Z2590,Z3519⟩⟩,⟨⟨⟨Z157,Z3906,Z157,Z157⟩,(R u21 Z1141 21),Z1958,Z2851⟩,⟨⟨Z513,Z4042,Z513,Z513⟩,Z1288,(R u108 Z2154 108),(R u121 Z3040 121)⟩,⟨Z784,Z1554,(R Z2377 u78 78),Z3326⟩,⟨Z969,Z1758,Z2641,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1016,Z1810,Z2688⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z3936,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1193,Z2022,Z2902⟩,⟨⟨Z542,Z4076,Z542,Z542⟩,Z1381,(R u108 Z2260 108),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z826 u78 78),Z1591,(R u47 Z2444 47),Z3425⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1062 85),(R u108 Z1855 108),Z2770⟩,⟨⟨(R Z375 u136 136),(R (R Z3959 u14 14) u78 78),(R Z375 u136 136),(R Z375 u136 136)⟩,Z1218,Z2046,(R u121 Z2932 121)⟩,⟨⟨Z562,Z4122,Z562,Z562⟩,(R u85 Z1487 85),Z2276,Z3209⟩,⟨Z922,Z1646,Z2551,Z3488⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3824,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1106 85),(R u37 Z1913 37),Z2806⟩,⟨⟨(R u65 Z450 65),Z4022,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1245 57),(R u57 Z2080 57),(R u121 Z2975 121)⟩,⟨⟨Z724,Z4162,Z724,Z724⟩,(R Z1525 u14 14),Z2340,Z3310⟩,⟨Z944,Z1729,Z2594,Z3525⟩⟩,⟨⟨⟨Z161,Z3910,Z161,Z161⟩,(R Z1154 u151 151),(R u47 (R u37 Z1969 37) 47),Z2859⟩,⟨⟨Z518,Z4050,Z518,Z518⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u47 Z2188 47),(R u108 Z3090 108)⟩,⟨Z796,(R u63 Z1560 63),(R u47 Z2387 47),Z3352⟩,⟨Z980,Z1765,Z2645,Z3608⟩⟩⟩,⟨⟨⟨⟨Z35,Z3690,Z35,Z35⟩,Z1031,Z1818,Z2692⟩,⟨⟨Z331,(R (R Z3943 u14 14) u78 78),Z331,Z331⟩,Z1199,Z2026,Z2909⟩,⟨⟨Z546,Z4105,Z546,Z546⟩,(R Z1390 u92 92),(R u108 Z2264 108),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z895,Z1606,(R u108 Z2474 108),Z3441⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3769,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1077 21),(R u37 Z1879 37),(R Z2778 u53 53)⟩,⟨⟨Z401,Z3966,Z401,Z401⟩,Z1222,Z2053,(R u121 Z2936 121)⟩,⟨⟨(R u10 Z567 10),Z4129,(R u10 Z567 10),(R u10 Z567 10)⟩,Z1496,(R u47 (R u37 Z2287 37) 47),(R u63 (R u47 Z3227 47) 63)⟩,⟨Z926,(R Z1653 u92 92),(R (R Z2564 u52 52) u178 178),Z3495⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,(R u85 Z1110 85),(R u101 Z1934 101),(R u63 Z2814 63)⟩,⟨⟨(R u10 Z469 10),Z4026,(R u10 Z469 10),(R u10 Z469 10)⟩,(R Z1256 u17 17),(R u121 Z2100 121),(R u121 Z2979 121)⟩,⟨Z755,Z1533,(R Z2351 u14 14),(R Z3315 u127 127)⟩,⟨Z954,(R Z1735 u33 33),Z2613,Z3548⟩⟩,⟨⟨⟨Z175,(R (R Z3918 u14 14) u78 78),Z175,Z175⟩,(R u85 Z1166 85),(R u101 Z1985 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z522,Z4056,Z522,Z522⟩,(R (R Z1338 u74 74) u92 92),(R u108 Z2205 108),(R u57 Z3111 57)⟩,⟨(R Z800 u14 14),(R u63 Z1566 63),(R u63 (R u47 Z2392 47) 63),Z3372⟩,⟨(R Z985 u81 81),Z1774,Z2676,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3701,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R Z1039 u92 92),Z1831,Z2699⟩,⟨⟨Z344,(R (R Z3949 u14 14) u78 78),Z344,Z344⟩,Z1203,Z2031,(R u57 Z2924 57)⟩,⟨⟨Z551,Z4111,Z551,Z551⟩,(R u21 Z1449 21),(R u108 Z2268 108),Z3192⟩,⟨Z899,Z1620,Z2488,Z3447⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3811,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1083 21),(R u101 Z1895 101),Z2793⟩,⟨⟨Z405,Z3972,Z405,Z405⟩,Z1227,Z2057,(R u121 Z2940 121)⟩,⟨⟨(R u108 Z600 108),Z4134,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1507,(R u101 Z2311 101),Z3302⟩,⟨(R Z930 u81 81),(R Z1657 u92 92),Z2583,Z3501⟩⟩,⟨⟨⟨Z151,Z3900,Z151,Z151⟩,(R u21 Z1130 21),(R u101 Z1938 101),(R Z2829 u53 53)⟩,⟨⟨(R u10 Z479 10),Z4035,(R u10 Z479 10),(R u10 Z479 10)⟩,(R u121 Z1274 121),Z2117,(R u121 Z3027 121)⟩,⟨(R Z776 u111 111),Z1544,Z2361,Z3321⟩,⟨(R Z959 u17 17),Z1754,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3555⟩⟩,⟨⟨⟨Z183,Z3924,Z183,Z183⟩,(R u85 Z1170 85),(R u101 Z1997 101),Z2886⟩,⟨⟨Z530,Z4063,Z530,Z530⟩,Z1352,(R u108 Z2252 108),(R u121 Z3137 121)⟩,⟨Z810,(R u63 Z1572 63),(R u63 (R u47 Z2399 47) 63),Z3390⟩,⟨Z992,(R Z1787 u33 33),Z2680,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),Z1801,Z2685⟩,⟨⟨Z189,Z3931,Z189,Z189⟩,Z1188,Z2017,Z2898⟩,⟨⟨Z538,Z4071,Z538,Z538⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u108 Z2257 108),Z3166⟩,⟨Z821,Z1584,Z2435,Z3418⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3747,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1050 21),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2767⟩,⟨⟨Z371,(R (R Z3954 u14 14) u78 78),Z371,Z371⟩,Z1215,Z2043,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z558,Z4117,Z558,Z558⟩,(R u85 Z1475 85),(R u108 Z2273 108),Z3206⟩,⟨(R Z908 u17 17),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2541,Z3472⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3821,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1103 85),(R u37 Z1908 37),(R Z2802 u117 117)⟩,⟨⟨(R u1 Z417 1),Z4017,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1235,(R u57 Z2070 57),(R u121 Z2945 121)⟩,⟨⟨Z657,Z4146,Z657,Z657⟩,(R Z1521 u14 14),Z2330,Z3307⟩,⟨Z941,Z1726,Z2591,Z3521⟩⟩,⟨⟨⟨Z158,Z3907,Z158,Z158⟩,(R u21 Z1142 21),(R u37 Z1959 37),(R (R Z2853 u117 117) u127 127)⟩,⟨⟨Z515,Z4043,Z515,Z515⟩,(R u10 Z1294 10),(R Z2168 u74 74),(R u121 Z3041 121)⟩,⟨Z787,(R u63 Z1557 63),(R Z2379 u78 78),Z3327⟩,⟨Z970,(R Z1760 u97 97),Z2642,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1018,Z1811,Z2689⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z3937,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1194,Z2023,Z2906⟩,⟨⟨Z543,Z4077,Z543,Z543⟩,Z1384,(R u108 Z2261 108),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z829 u78 78),Z1596,Z2450,Z3427⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3757,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1066 85),(R u108 Z1859 108),Z2771⟩,⟨⟨(R Z377 u136 136),Z3963,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1219,Z2047,(R u121 Z2933 121)⟩,⟨⟨Z564,Z4124,Z564,Z564⟩,(R u85 Z1488 85),(R u47 (R u37 Z2278 37) 47),Z3210⟩,⟨Z923,Z1647,Z2560,Z3489⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3825,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1107 85),(R u37 Z1914 37),(R u63 Z2811 63)⟩,⟨⟨(R Z455 u74 74),Z4023,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u57 Z1248 57),(R Z2086 u33 33),(R u121 Z2976 121)⟩,⟨⟨(R u47 Z731 47),Z4163,(R u47 Z731 47),(R u47 Z731 47)⟩,(R Z1526 u14 14),Z2341,(R Z3311 u127 127)⟩,⟨Z945,Z1730,Z2606,Z3545⟩⟩,⟨⟨⟨Z163,Z3911,Z163,Z163⟩,(R u85 Z1156 85),(R u37 Z1970 37),Z2862⟩,⟨⟨Z519,Z4053,Z519,Z519⟩,(R (R Z1335 u74 74) u92 92),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3100 u92 92)⟩,⟨Z797,(R u63 Z1562 63),(R u63 (R u47 Z2388 47) 63),Z3353⟩,⟨Z981,Z1770,Z2646,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3691,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R Z1036 u92 92),Z1819,Z2694⟩,⟨⟨Z332,(R (R Z3944 u14 14) u78 78),Z332,Z332⟩,Z1200,Z2028,Z2910⟩,⟨⟨Z547,Z4106,Z547,Z547⟩,(R Z1391 u92 92),(R u108 Z2265 108),Z3186⟩,⟨Z896,Z1608,(R u108 Z2479 108),Z3443⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1078 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2790⟩,⟨⟨Z402,Z3969,Z402,Z402⟩,Z1223,Z2054,(R u121 Z2937 121)⟩,⟨⟨(R u10 Z576 10),Z4130,(R u10 Z576 10),(R u10 Z576 10)⟩,Z1500,(R u47 (R u37 Z2290 37) 47),(R u63 (R u47 Z3231 47) 63)⟩,⟨Z927,(R Z1654 u92 92),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3496⟩⟩,⟨⟨⟨Z146,Z3895,Z146,Z146⟩,(R u85 Z1111 85),(R u101 Z1935 101),(R u63 Z2815 63)⟩,⟨⟨(R u10 Z473 10),Z4027,(R u10 Z473 10),(R u10 Z473 10)⟩,(R u121 Z1265 121),(R u121 Z2102 121),(R u121 Z2980 121)⟩,⟨(R Z772 u111 111),Z1537,(R Z2353 u14 14),Z3317⟩,⟨Z955,(R Z1737 u33 33),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3550⟩⟩,⟨⟨⟨Z177,Z3919,Z177,Z177⟩,(R u85 Z1167 85),(R u101 Z1987 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z524,Z4057,Z524,Z524⟩,(R Z1339 u74 74),(R Z2222 u111 111),(R u57 Z3112 57)⟩,⟨(R Z801 u14 14),(R u63 Z1569 63),(R u63 (R u47 Z2394 47) 63),Z3376⟩,⟨(R Z988 u81 81),Z1775,Z2677,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3703,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R Z1040 u92 92),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2753⟩,⟨⟨Z346,(R (R Z3950 u14 14) u78 78),Z346,Z346⟩,Z1205,Z2032,(R u57 Z2925 57)⟩,⟨⟨Z554,Z4112,Z554,Z554⟩,(R u21 Z1452 21),(R u108 Z2269 108),Z3199⟩,⟨Z901,(R (R Z1627 u28 28) u160 160),(R u57 Z2490 57),Z3449⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3816,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1084 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2794⟩,⟨⟨Z406,Z3973,Z406,Z406⟩,Z1228,Z2058,(R u121 Z2941 121)⟩,⟨⟨(R u108 Z609 108),Z4137,(R u108 Z609 108),(R u108 Z609 108)⟩,Z1511,(R u101 Z2320 101),Z3303⟩,⟨(R Z931 u81 81),(R Z1658 u92 92),Z2586,Z3505⟩⟩,⟨⟨⟨Z152,Z3901,Z152,Z152⟩,(R u21 Z1131 21),(R u101 Z1939 101),Z2838⟩,⟨⟨(R (R u10 Z480 10) u14 14),Z4038,(R (R u10 Z480 10) u14 14),(R (R u10 Z480 10) u14 14)⟩,(R u121 Z1277 121),(R u10 Z2126 10),(R u121 Z3028 121)⟩,⟨Z777,(R Z1547 u78 78),Z2367,Z3322⟩,⟨(R Z962 u17 17),Z1755,Z2630,Z3559⟩⟩,⟨⟨⟨Z184,Z3925,Z184,Z184⟩,(R u85 Z1171 85),(R u101 Z2000 101),Z2887⟩,⟨⟨Z531,Z4067,Z531,Z531⟩,Z1355,(R u108 Z2253 108),(R u121 Z3138 121)⟩,⟨Z811,(R u63 Z1573 63),(R u47 Z2400 47),Z3412⟩,⟨Z995,(R Z1788 u33 33),Z2681,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3663,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),Z1808,Z2686⟩,⟨⟨Z190,Z3932,Z190,Z190⟩,Z1189,Z2019,Z2900⟩,⟨⟨Z539,Z4072,Z539,Z539⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u108 Z2258 108),Z3178⟩,⟨Z822,Z1585,(R u47 Z2437 47),Z3420⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3749,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1845,Z2768⟩,⟨⟨Z372,(R (R Z3957 u14 14) u78 78),Z372,Z372⟩,Z1216,Z2044,(R u121 Z2930 121)⟩,⟨⟨Z559,Z4120,Z559,Z559⟩,(R u85 Z1481 85),(R u108 Z2274 108),Z3207⟩,⟨Z920,Z1641,Z2547,Z3473⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3822,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1104 85),(R u37 Z1910 37),(R Z2803 u117 117)⟩,⟨⟨(R u1 Z420 1),Z4018,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1239 57),(R u57 Z2074 57),(R u121 Z2973 121)⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z4150,(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,(R Z1523 u14 14),Z2332,Z3308⟩,⟨Z942,Z1727,Z2592,Z3522⟩⟩,⟨⟨⟨Z159,Z3908,Z159,Z159⟩,(R u21 Z1143 21),(R u47 (R u37 Z1960 37) 47),(R (R Z2856 u117 117) u127 127)⟩,⟨⟨Z516,Z4046,Z516,Z516⟩,(R u10 Z1296 10),Z2170,(R Z3050 u127 127)⟩,⟨Z794,Z1558,(R u47 Z2383 47),Z3328⟩,⟨Z971,(R Z1761 u97 97),Z2643,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1021,(R Z1813 u97 97),Z2690⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z3938,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1195,Z2024,Z2907⟩,⟨⟨Z544,Z4103,Z544,Z544⟩,(R Z1388 u92 92),(R u108 Z2262 108),(R (R Z3182 u64 64) u190 190)⟩,⟨Z883,(R Z1603 u127 127),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3428⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3765,(R Z87 u74 74),(R Z87 u74 74)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1867,(R Z2776 u53 53)⟩,⟨⟨Z398,Z3964,Z398,Z398⟩,Z1220,Z2049,(R u121 Z2934 121)⟩,⟨⟨Z565,Z4125,Z565,Z565⟩,(R u85 Z1490 85),(R u37 Z2281 37),(R u63 (R u47 Z3225 47) 63)⟩,⟨Z924,Z1648,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3491⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1108 85),(R u101 Z1932 101),Z2812⟩,⟨⟨(R u10 Z462 10),Z4024,(R u10 Z462 10),(R u10 Z462 10)⟩,(R u57 Z1251 57),(R u121 Z2093 121),(R u121 Z2977 121)⟩,⟨(R u47 Z734 47),Z1527,Z2343,(R Z3313 u127 127)⟩,⟨Z946,Z1732,Z2607,Z3546⟩⟩,⟨⟨⟨Z172,Z3914,Z172,Z172⟩,(R u85 Z1157 85),(R u47 (R u37 Z1972 37) 47),Z2863⟩,⟨⟨Z520,Z4054,Z520,Z520⟩,(R Z1336 u92 92),(R u108 Z2198 108),Z3105⟩,⟨(R Z798 u14 14),(R u63 Z1563 63),(R u47 Z2389 47),Z3357⟩,⟨Z982,Z1771,Z2674,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3694,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1037 u92 92),Z1822,Z2697⟩,⟨⟨Z334,(R (R Z3945 u14 14) u78 78),Z334,Z334⟩,Z1201,Z2029,Z2911⟩,⟨⟨Z548,Z4107,Z548,Z548⟩,(R Z1392 u92 92),(R u108 Z2266 108),Z3187⟩,⟨Z897,Z1609,(R u108 Z2480 108),Z3445⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1080 21),(R u101 Z1889 101),Z2791⟩,⟨⟨Z403,Z3970,Z403,Z403⟩,Z1225,Z2055,(R u121 Z2938 121)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4131,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,Z1501,(R u47 (R u37 Z2291 37) 47),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z928,(R Z1655 u92 92),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3498⟩⟩,⟨⟨⟨Z149,(R (R Z3896 u14 14) u78 78),Z149,Z149⟩,(R u85 Z1112 85),(R u101 Z1936 101),(R u63 Z2823 63)⟩,⟨⟨(R u10 Z474 10),Z4030,(R u10 Z474 10),(R u10 Z474 10)⟩,(R u121 Z1268 121),(R u121 Z2106 121),(R u121 Z2981 121)⟩,⟨(R Z774 u111 111),Z1539,(R Z2354 u14 14),Z3318⟩,⟨Z956,Z1750,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3551⟩⟩,⟨⟨⟨Z178,Z3922,Z178,Z178⟩,(R u85 Z1168 85),(R u101 Z1988 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z528,Z4058,Z528,Z528⟩,(R (R Z1340 u74 74) u92 92),(R u108 Z2250 108),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z808,Z1570,(R u47 Z2395 47),Z3384⟩,⟨Z989,Z1782,Z2678,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3706,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R Z1041 u92 92),(R (R Z1840 u44 44) u164 164),Z2764⟩,⟨⟨(R Z349 u69 69),(R (R Z3951 u14 14) u78 78),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1206,Z2033,(R u57 Z2926 57)⟩,⟨⟨Z555,Z4114,Z555,Z555⟩,(R u21 Z1456 21),(R u108 Z2270 108),Z3200⟩,⟨Z903,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3469⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3817,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1085 21),Z1905,Z2795⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3974,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,Z1230,Z2059,(R u121 Z2942 121)⟩,⟨⟨(R (R Z612 u74 74) u92 92),Z4139,(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,Z1513,(R u101 Z2322 101),Z3304⟩,⟨(R Z932 u81 81),Z1712,Z2588,Z3506⟩⟩,⟨⟨⟨Z155,Z3902,Z155,Z155⟩,(R u21 Z1133 21),(R u101 Z1940 101),Z2839⟩,⟨⟨(R (R u10 Z484 10) u14 14),Z4039,(R (R u10 Z484 10) u14 14),(R (R u10 Z484 10) u14 14)⟩,(R u121 Z1280 121),(R u10 Z2135 10),(R u121 Z3029 121)⟩,⟨Z782,(R Z1550 u78 78),Z2369,Z3323⟩,⟨Z967,Z1756,Z2636,Z3560⟩⟩,⟨⟨⟨Z185,Z3928,Z185,Z185⟩,Z1180,(R Z2009 u111 111),Z2888⟩,⟨⟨Z532,Z4068,Z532,Z532⟩,Z1358,(R u108 Z2254 108),(R u121 Z3150 121)⟩,⟨Z812,Z1574,(R u63 (R u47 Z2401 47) 63),Z3413⟩,⟨Z1001,(R Z1791 u33 33),Z2682,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3665,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z1809,Z2687⟩,⟨⟨Z191,Z3933,Z191,Z191⟩,Z1191,Z2020,Z2901⟩,⟨⟨Z541,Z4075,Z541,Z541⟩,Z1378,(R u108 Z2259 108),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z823,Z1587,(R u47 Z2439 47),Z3424⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3752,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1060 85),(R u108 Z1853 108),Z2769⟩,⟨⟨Z373,(R (R Z3958 u14 14) u78 78),Z373,Z373⟩,Z1217,Z2045,(R u121 Z2931 121)⟩,⟨⟨Z560,Z4121,Z560,Z560⟩,(R u85 Z1482 85),(R u108 Z2275 108),Z3208⟩,⟨Z921,Z1642,Z2548,Z3475⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1105 85),(R u37 Z1911 37),(R Z2804 u117 117)⟩,⟨⟨(R u65 Z447 65),Z4019,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1242 57),(R u57 Z2076 57),(R u121 Z2974 121)⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4152,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,(R Z1524 u14 14),Z2335,Z3309⟩,⟨Z943,Z1728,Z2593,Z3524⟩⟩,⟨⟨⟨Z160,Z3909,Z160,Z160⟩,(R u21 Z1144 21),(R u37 Z1961 37),(R (R Z2858 u117 117) u127 127)⟩,⟨⟨Z517,Z4048,Z517,Z517⟩,(R u10 Z1305 10),(R u47 Z2181 47),Z3052⟩,⟨Z795,Z1559,(R u63 (R u47 Z2385 47) 63),Z3351⟩,⟨Z972,(R Z1763 u97 97),Z2644,Z3604⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3689,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1027,(R Z1814 u97 97),Z2691⟩,⟨⟨(R Z326 u5 5),(R (R Z3940 u14 14) u78 78),(R Z326 u5 5),(R Z326 u5 5)⟩,Z1197,Z2025,Z2908⟩,⟨⟨Z545,Z4104,Z545,Z545⟩,(R Z1389 u92 92),(R u108 Z2263 108),(R (R Z3183 u58 58) u190 190)⟩,⟨Z894,(R Z1605 u127 127),(R u108 Z2473 108),Z3430⟩⟩,⟨⟨⟨Z88,Z3767,Z88,Z88⟩,Z1076,(R u37 Z1873 37),(R Z2777 u53 53)⟩,⟨⟨Z400,Z3965,Z400,Z400⟩,Z1221,Z2051,(R u121 Z2935 121)⟩,⟨⟨(R u10 Z566 10),Z4126,(R u10 Z566 10),(R u10 Z566 10)⟩,(R u85 Z1493 85),(R u37 Z2284 37),(R u63 Z3226 63)⟩,⟨Z925,Z1652,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3493⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,(R u85 Z1109 85),(R u101 Z1933 101),Z2813⟩,⟨⟨(R u10 Z463 10),Z4025,(R u10 Z463 10),(R u10 Z463 10)⟩,(R u57 Z1254 57),(R u121 Z2096 121),(R u121 Z2978 121)⟩,⟨(R u47 Z743 47),Z1530,Z2346,(R Z3314 u127 127)⟩,⟨Z953,(R Z1734 u33 33),Z2610,Z3547⟩⟩,⟨⟨⟨Z173,Z3916,Z173,Z173⟩,(R u85 Z1159 85),(R u47 (R u37 Z1973 37) 47),Z2869⟩,⟨⟨Z521,Z4055,Z521,Z521⟩,(R (R Z1337 u74 74) u92 92),(R u108 Z2200 108),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R Z799 u14 14),Z1565,(R u63 (R u47 Z2390 47) 63),Z3359⟩,⟨(R Z983 u81 81),Z1773,Z2675,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3697,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1038,Z1825,Z2698⟩,⟨⟨Z335,(R (R Z3946 u14 14) u78 78),Z335,Z335⟩,Z1202,Z2030,(R u57 Z2923 57)⟩,⟨⟨Z550,Z4110,Z550,Z550⟩,Z1393,(R u108 Z2267 108),Z3188⟩,⟨Z898,Z1614,(R Z2485 u111 111),Z3446⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3810,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1081 21),(R u101 Z1891 101),Z2792⟩,⟨⟨Z404,Z3971,Z404,Z404⟩,Z1226,Z2056,(R u121 Z2939 121)⟩,⟨⟨(R u108 Z598 108),Z4133,(R u108 Z598 108),(R u108 Z598 108)⟩,Z1504,(R u101 Z2310 101),Z3301⟩,⟨Z929,Z1656,Z2580,Z3500⟩⟩,⟨⟨⟨Z150,Z3897,Z150,Z150⟩,Z1129,(R u101 Z1937 101),(R u63 Z2824 63)⟩,⟨⟨(R u10 Z475 10),Z4034,(R u10 Z475 10),(R u10 Z475 10)⟩,(R u121 Z1271 121),(R Z2112 u97 97),(R u121 Z2982 121)⟩,⟨(R Z775 u111 111),Z1541,Z2358,Z3319⟩,⟨(R Z957 u17 17),Z1752,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3553⟩⟩,⟨⟨⟨Z181,Z3923,Z181,Z181⟩,(R u85 Z1169 85),(R u101 Z1996 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z529,Z4061,Z529,Z529⟩,Z1341,(R u108 Z2251 108),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z809,(R u63 Z1571 63),(R u63 (R u47 Z2398 47) 63),Z3385⟩,⟨Z990,Z1785,Z2679,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3742,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1044 21),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2765⟩,⟨⟨Z353,(R (R Z3952 u14 14) u78 78),Z353,Z353⟩,Z1213,Z2034,(R u57 Z2927 57)⟩,⟨⟨Z556,Z4115,Z556,Z556⟩,(R u21 Z1458 21),(R u108 Z2271 108),Z3204⟩,⟨(R Z904 u17 17),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3470⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3818,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1086 21),(R u37 Z1906 37),Z2796⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z3977,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,Z1231,Z2064,(R u121 Z2943 121)⟩,⟨⟨(R (R Z640 u5 5) u14 14),Z4141,(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,Z1515,(R Z2325 u111 111),Z3305⟩,⟨(R Z934 u81 81),Z1723,Z2589,Z3517⟩⟩,⟨⟨⟨Z156,Z3903,Z156,Z156⟩,(R u21 Z1140 21),(R u101 Z1941 101),Z2842⟩,⟨⟨Z512,Z4041,Z512,Z512⟩,(R Z1282 u81 81),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3039 121)⟩,⟨Z783,Z1553,Z2372,Z3325⟩,⟨Z968,Z1757,Z2639,Z3598⟩⟩,⟨⟨⟨Z186,Z3929,Z186,Z186⟩,Z1182,Z2011,Z2894⟩,⟨⟨Z533,Z4069,Z533,Z533⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u108 Z2255 108),(R (R Z3155 u117 117) u127 127)⟩,⟨Z813,Z1580,(R u63 (R u47 Z2402 47) 63),Z3415⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1797,Z2683,Z3649⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
