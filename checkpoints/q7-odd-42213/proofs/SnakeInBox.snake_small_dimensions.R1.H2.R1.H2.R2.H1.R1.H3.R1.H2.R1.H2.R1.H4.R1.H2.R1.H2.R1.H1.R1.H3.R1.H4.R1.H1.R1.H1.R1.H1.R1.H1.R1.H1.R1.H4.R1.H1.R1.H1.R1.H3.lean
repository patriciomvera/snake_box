import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2674835 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 15906218125) (lf 68725718556701) (lf 2064508)) (node (lf 95117487743109) (lf 35738222026781) (lf 16980484325) (lf 95117487743109)) (node (lf 1253401) (lf 55531042086981) (lf 3178773) (lf 1253401)) (node (lf 123705863905425) (lf 14966972615) (lf 3473751) (lf 123705863905425))) (node (node (lf 13221798021) (lf 1450033) (lf 9298154428528259072156) (lf 13221798021)) (node (lf 1543675923) (lf 103916399665309) (lf 129757943038128) (lf 1543675923)) (node (lf 972865490711134356) (lf 647239) (lf 3375401) (lf 972865490711134356)) (node (lf 99517145063557) (lf 14027399313) (lf 3457381) (lf 99517145063557))) (node (node (lf 22541666164743) (lf 106114751766673) (lf 59930430971973) (lf 22541666164743)) (node (lf 46732801155093) (lf 4362592315) (lf 1711436586065690716) (lf 46732801155093)) (node (lf 8117414157133615939732) (lf 8560262142083443753096) (lf 3473717) (lf 8117414157133615939732)) (node (lf 1384489) (lf 22951903302) (lf 3252619) (lf 1384489))) (node (node (lf 110510650499205) (lf 103915996881045) (lf 1612349146718289958) (lf 110510650499205)) (node (lf 117108257235077) (lf 1441187619047604256) (lf 3187075) (lf 117108257235077)) (node (lf 4362346513) (lf 14832738501) (lf 3162443) (lf 4362346513)) (node (lf 1532079) (lf 14832853147) (lf 3539327) (lf 1532079)))) (node (node (node (lf 9798992004) (lf 7449468967) (lf 139103322218715) (lf 9798992004)) (node (lf 3154255887) (lf 35738221977629) (lf 16980484269) (lf 3154255887)) (node (lf 1261025489527685140) (lf 125907840344261) (lf 3473689) (lf 1261025489527685140)) (node (lf 1008894837687255184) (lf 53331750412361) (lf 3391835) (lf 1008894837687255184))) (node (node (lf 1543626759) (lf 35737416605737) (lf 1585320401323032608) (lf 1543626759)) (node (lf 1220629) (lf 106115557138589) (lf 811091) (lf 1220629)) (node (lf 1269787) (lf 1646665) (lf 3522857) (lf 1269787)) (node (lf 1026915284316102788) (lf 679955) (lf 3408231) (lf 1026915284316102788))) (node (node (lf 40133852209157) (lf 11879653521) (lf 13134568224772871192612) (lf 40133852209157)) (node (lf 46732801122309) (lf 532543) (lf 1711436585126035516) (lf 46732801122309)) (node (lf 1288047087359016974) (lf 1794255) (lf 3277117) (lf 1288047087359016974)) (node (lf 10920940888539839889416) (lf 188021991850006) (lf 3375485) (lf 10920940888539839889416))) (node (node (lf 92919001391241) (lf 103366241058964) (lf 7047258153) (lf 92919001391241)) (node (lf 117110136283269) (lf 869299194305052832) (lf 3260675) (lf 117110136283269)) (node (lf 35736342732825) (lf 15906480269) (lf 3342667) (lf 35736342732825)) (node (lf 4094009381) (lf 53332555816989) (lf 1245208) (lf 4094009381)))) (node (node (node (lf 2483200005) (lf 11879702695) (lf 139103322218709) (lf 2483200005)) (node (lf 113261375774854) (lf 68723839311901) (lf 909359) (lf 113261375774854)) (node (lf 88520954929301) (lf 125908377247941) (lf 3277083) (lf 88520954929301)) (node (lf 29140078370853) (lf 53331750363153) (lf 3375457) (lf 29140078370853))) (node (node (lf 9597689991) (lf 11215908654132681342992) (lf 1585320401323032608) (lf 9597689991)) (node (lf 29139004465171) (lf 139101174472861) (lf 1024123) (lf 29139004465171)) (node (lf 10404369013426366930962) (lf 12101532526851584983048) (lf 3326251) (lf 10404369013426366930962)) (node (lf 3154452519) (lf 1531270608053633044) (lf 3309933) (lf 3154452519))) (node (node (lf 40134926082057) (lf 1378133375302656018) (lf 129757943210148) (lf 40134926082057)) (node (lf 117108257235091) (lf 12953575599) (lf 16980345020) (lf 117108257235091)) (node (lf 1318945) (lf 7315529805) (lf 3440961) (lf 1318945)) (node (lf 1044931881915957412) (lf 123709622395033) (lf 3506557) (lf 1044931881915957412))) (node (node (lf 6198790635083801870468) (lf 4094124083) (lf 15638241449) (lf 6198790635083801870468)) (node (lf 1677910035) (lf 106115624206496) (lf 3416479) (lf 1677910035)) (node (lf 53328528744465) (lf 5436465167) (lf 3391829) (lf 53328528744465)) (node (lf 11879686309) (lf 53332555767885) (lf 1376296) (lf 11879686309)))) (node (node (node (lf 13221568645) (lf 12819226767) (lf 139103053717709) (lf 13221568645)) (node (lf 7674638247921714299016) (lf 95509714816837451367415836) (lf 130857723297968) (lf 7674638247921714299016)) (node (lf 88520954912905) (lf 1630279) (lf 3359007) (lf 88520954912905)) (node (lf 55528894308389) (lf 14027432137) (lf 3514795) (lf 55528894308389))) (node (node (lf 10134610055) (lf 12953460911) (lf 1013431976446263456) (lf 10134610055)) (node (lf 29139004497941) (lf 139100905906333) (lf 1007675) (lf 29139004497941)) (node (lf 33537319477269) (lf 8560262142083443769540) (lf 3309875) (lf 33537319477269)) (node (lf 96218610196615) (lf 120960776315028) (lf 3359091) (lf 96218610196615))) (node (node (lf 92919001325703) (lf 1387141674136125476) (lf 7047012391) (lf 92919001325703)) (node (lf 86321931657349) (lf 11806208975238779502624) (lf 25636585534) (lf 86321931657349)) (node (lf 6509830173) (lf 100344827939109294114897932) (lf 3342661) (lf 6509830173)) (node (lf 483373) (lf 123159866572952) (lf 3408255) (lf 483373))) (node (node (lf 24740152582149) (lf 12685107355) (lf 68726792429645) (lf 24740152582149)) (node (lf 188423) (lf 55530505183301) (lf 3383707) (lf 188423)) (node (lf 123705863938201) (lf 14027448519) (lf 3539285) (lf 123705863938201)) (node (lf 11611185293) (lf 53332555702301) (lf 1638472) (lf 11611185293))))) (node (node (node (node (lf 1106053) (lf 8707709976289488437388) (lf 68725718491165) (lf 1106053)) (node (lf 95118293082253) (lf 68723839311931) (lf 15906676941) (lf 95118293082253)) (node (lf 18143619768341) (lf 55531042021381) (lf 3375385) (lf 18143619768341)) (node (lf 123708011454617) (lf 16040714439) (lf 3490135) (lf 123708011454617))) (node (node (lf 1105927) (lf 35737416622121) (lf 14967062734) (lf 1105927)) (node (lf 10134659219) (lf 139100906021045) (lf 1007715) (lf 10134659219)) (node (lf 972861642219094152) (lf 581639) (lf 3408169) (lf 972861642219094152)) (node (lf 125906229469349) (lf 15101206673) (lf 3506533) (lf 125906229469349))) (node (node (lf 40133852209159) (lf 12953460909) (lf 13134568226422340206660) (lf 40133852209159)) (node (lf 29139004465157) (lf 4362592315) (lf 1711436586065690684) (lf 29139004465157)) (node (lf 8117414157133615890572) (lf 181425459019852) (lf 3506485) (lf 8117414157133615890572)) (node (lf 22542605918217) (lf 22951903254) (lf 3449251) (lf 22542605918217))) (node (node (lf 92919001325701) (lf 12617949348) (lf 1612345847780524070) (lf 92919001325701)) (node (lf 117110136316053) (lf 1441187618913386528) (lf 3195139) (lf 117110136316053)) (node (lf 6509830161) (lf 15906480325) (lf 3244363) (lf 6509830161)) (node (lf 12483674284) (lf 1810525) (lf 85771570872336) (lf 12483674284)))) (node (node (node (lf 1089541) (lf 4228243471) (lf 139103053766869) (lf 1089541)) (node (lf 5301739535) (lf 68723839311925) (lf 1135037413527748780) (lf 5301739535)) (node (lf 1261021641035644936) (lf 125908377215173) (lf 3490073) (lf 1261021641035644936)) (node (lf 1008911880453062808) (lf 53331750395977) (lf 3178845) (lf 1008911880453062808))) (node (node (lf 2617434119) (lf 26941055115281) (lf 193520556802080) (lf 2617434119)) (node (lf 15944596496403) (lf 139101174472885) (lf 811059) (lf 15944596496403)) (node (lf 1946378259) (lf 44535120453641) (lf 3244331) (lf 1946378259)) (node (lf 1026919682362613892) (lf 1744981) (lf 3424615) (lf 1026919682362613892))) (node (node (lf 22541666230281) (lf 12953460881) (lf 13134568226422339960868) (lf 22541666230281)) (node (lf 83417800140907063963435012) (lf 516155) (lf 139104127525053) (lf 83417800140907063963435012)) (node (lf 1288063580436119574) (lf 14631420108) (lf 3350935) (lf 1288063580436119574)) (node (lf 10920940892388331913224) (lf 123709622493385) (lf 3391869) (lf 10920940892388331913224))) (node (node (lf 110511187435657) (lf 103366241058964) (lf 7047028777) (lf 110511187435657)) (node (lf 6641530511650192507012) (lf 106115624304816) (lf 3293443) (lf 6641530511650192507012)) (node (lf 53328528777241) (lf 1695823) (lf 3391821) (lf 53328528777241)) (node (lf 7315234853) (lf 68725718605909) (lf 98966515908636) (lf 7315234853)))) (node (node (node (lf 4630683653) (lf 12819243183) (lf 123709890928797) (lf 4630683653)) (node (lf 1187857) (lf 68723570810925) (lf 16040714415) (lf 1187857)) (node (lf 88520954929289) (lf 954875284611965060) (lf 3326235) (lf 88520954929289)) (node (lf 24741763391493) (lf 14027448521) (lf 3408225) (lf 24741763391493))) (node (node (lf 10134560903) (lf 106114751783081) (lf 123709890961569) (lf 10134560903)) (node (lf 46731190509587) (lf 103915996946589) (lf 8389615707) (lf 46731190509587)) (node (lf 119859250954395) (lf 12101532530700077023240) (lf 3391789) (lf 119859250954395)) (node (lf 2751782919) (lf 121510599237781) (lf 3342701) (lf 2751782919))) (node (node (lf 79791760533807327459983364) (lf 1482805) (lf 127558718357668) (lf 79791760533807327459983364)) (node (lf 99516339626131) (lf 105565935583406) (lf 139104060407996) (lf 99516339626131)) (node (lf 2214830105) (lf 5436448781) (lf 3506497) (lf 2214830105)) (node (lf 1044928033423917192) (lf 123159866671304) (lf 3539325) (lf 1044928033423917192))) (node (node (lf 7379382255801213173892) (lf 4228341811) (lf 15638012073) (lf 7379382255801213173892)) (node (lf 204823) (lf 106115489988768) (lf 3449251) (lf 204823)) (node (lf 53330676293657) (lf 7449731143) (lf 3424597) (lf 53330676293657)) (node (lf 12685025453) (lf 68725987057749) (lf 116560312827956) (lf 12685025453)))) (node (node (node (lf 13221601413) (lf 16040583343) (lf 121510330736797) (lf 13221601413)) (node (lf 7674638256168252850316) (lf 106115557187765) (lf 1071986469257216176) (lf 7674638256168252850316)) (node (lf 119307817394325) (lf 5302198343) (lf 3440927) (lf 119307817394325)) (node (lf 55528088969221) (lf 15101206733) (lf 3539297) (lf 55528088969221))) (node (node (lf 13355901063) (lf 11879702673) (lf 1013430876934635680) (lf 13355901063)) (node (lf 46731190542357) (lf 7084401006900703232156) (lf 2072701) (lf 46731190542357)) (node (lf 85837127663781805736280084) (lf 7969930299079227113608) (lf 3375413) (lf 85837127663781805736280084)) (node (lf 11342766215) (lf 118761551593620) (lf 3391859) (lf 11342766215))) (node (node (lf 110511187370119) (lf 1387141674136125460) (lf 7449894983) (lf 110511187370119)) (node (lf 99516339658901) (lf 1441187619047702576) (lf 25636487230) (lf 99516339658901)) (node (lf 2214797329) (lf 14027432133) (lf 3375433) (lf 2214797329)) (node (lf 163831125229612) (lf 6241869851) (lf 3441023) (lf 163831125229612))) (node (node (lf 24740957921293) (lf 104466222637210) (lf 68726792429613) (lf 24740957921293)) (node (lf 10268893331) (lf 55531042054213) (lf 3178761) (lf 10268893331)) (node (lf 106113677893777) (lf 14966989007) (lf 3359063) (lf 106113677893777)) (node (lf 15906218149) (lf 68725987057693) (lf 1736788) (lf 15906218149))))) (node (node (node (node (lf 1204357) (lf 1433647) (lf 105181121517887267174711324) (lf 1204357)) (node (lf 918828892453707908) (lf 68723570860085) (lf 15906676909) (lf 918828892453707908)) (node (lf 10330320810210796666888) (lf 11953868503918762827780) (lf 3408153) (lf 10330320810210796666888)) (node (lf 123708011454609) (lf 16040714383) (lf 3539287) (lf 123708011454609))) (node (node (lf 1006706695) (lf 26941189333009) (lf 1843297) (lf 1006706695)) (node (lf 10403094675) (lf 139100906021021) (lf 1007699) (lf 10403094675)) (node (lf 972865490711134344) (lf 113812943986823) (lf 3424553) (lf 972865490711134344)) (node (lf 125906229436549) (lf 696403) (lf 3539301) (lf 125906229436549))) (node (node (lf 13745036271621) (lf 11879686289) (lf 13134568226422340206628) (lf 13745036271621)) (node (lf 46731190509573) (lf 4362592303) (lf 1711436586065559612) (lf 46731190509573)) (node (lf 4228128791) (lf 1695949) (lf 3522869) (lf 4228128791)) (node (lf 10920940892388331929636) (lf 188021991850006) (lf 3187075) (lf 10920940892388331929636))) (node (node (lf 110511187370117) (lf 12617949332) (lf 1908841) (lf 110511187370117)) (node (lf 99516339626117) (lf 106115691421857) (lf 3227907) (lf 99516339626117)) (node (lf 6510092321) (lf 13758931085) (lf 3260747) (lf 6510092321)) (node (lf 1417261) (lf 53332555817045) (lf 1179664) (lf 1417261)))) (node (node (node (lf 2483101701) (lf 7449600047) (lf 121510733455517) (lf 2483101701)) (node (lf 9961593105863934074886) (lf 35738221912093) (lf 1957999) (lf 9961593105863934074886)) (node (lf 1261025489527685128) (lf 117111478853765) (lf 3522841) (lf 1261025489527685128)) (node (lf 1008911880453062800) (lf 44535388905489) (lf 3277149) (lf 1008911880453062800))) (node (node (lf 4764917767) (lf 35737416605713) (lf 1585320401323032608) (lf 4764917767)) (node (lf 29138736029715) (lf 106115557073053) (lf 679987) (lf 29138736029715)) (node (lf 3959660571) (lf 44535120437257) (lf 3260715) (lf 3959660571)) (node (lf 1026919682631049348) (lf 1531274456545771588) (lf 3457383) (lf 1026919682631049348))) (node (node (lf 40133852274697) (lf 3959857203) (lf 128108474179749) (lf 40133852274697)) (node (lf 86321931657363) (lf 516143) (lf 16980476124) (lf 86321931657363)) (node (lf 1288063580436119566) (lf 1679437) (lf 3375425) (lf 1288063580436119566)) (node (lf 97318121808009) (lf 123709622493337) (lf 3416479) (lf 97318121808009))) (node (node (lf 110512261177481) (lf 12752044182) (lf 57731139051561) (lf 110512261177481)) (node (lf 7822122132367603810436) (lf 106115624304800) (lf 3326211) (lf 7822122132367603810436)) (node (lf 35736342732817) (lf 5436465223) (lf 3457359) (lf 35736342732817)) (node (lf 7315365933) (lf 51133398294557) (lf 116558702215196) (lf 7315365933)))) (node (node (node (lf 10000343173) (lf 16040468655) (lf 139103322218701) (lf 10000343173)) (node (lf 82209907356971112272592904) (lf 68723570810909) (lf 16040706222) (lf 82209907356971112272592904)) (node (lf 119307817394327) (lf 1026932878649892996) (lf 3375389) (lf 119307817394327)) (node (lf 55528357437477) (lf 15101206735) (lf 3440993) (lf 55528357437477))) (node (node (lf 11208302727) (lf 11879702697) (lf 1013431976714764496) (lf 11208302727)) (node (lf 46732801122323) (lf 139100905971885) (lf 8389615675) (lf 46732801122323)) (node (lf 1286173) (lf 114912455614601) (lf 3178801) (lf 1286173)) (node (lf 1324083581899038726) (lf 121510330671253) (lf 3285391) (lf 1324083581899038726))) (node (node (lf 79791760605864921497911300) (lf 33538661834773) (lf 129757741613220) (lf 79791760605864921497911300)) (node (lf 117108525670547) (lf 1581121) (lf 139104060407996) (lf 117108525670547)) (node (lf 2214830097) (lf 7315497029) (lf 3522881) (lf 2214830097)) (node (lf 1044931881915957384) (lf 123159866671256) (lf 3359103) (lf 1044931881915957384))) (node (node (lf 7379454313395251101828) (lf 94905178124558541550665754) (lf 128108407095464) (lf 7379454313395251101828)) (node (lf 1677910023) (lf 1613893) (lf 3514795) (lf 1677910023)) (node (lf 88521223381137) (lf 7449731087) (lf 3473749) (lf 88521223381137)) (node (lf 15906250925) (lf 53332555767837) (lf 1474612) (lf 15906250925)))) (node (node (node (lf 11074183301) (lf 16040452239) (lf 139103053717661) (lf 11074183301)) (node (lf 7674638256168252850312) (lf 106115557187741) (lf 130857723101360) (lf 7674638256168252850312)) (node (lf 720660063086346376) (lf 598087) (lf 3522847) (lf 720660063086346376)) (node (lf 99517413531813) (lf 15101206729) (lf 3375461) (lf 99517413531813))) (node (node (lf 1122313) (lf 106114751766697) (lf 827491) (lf 1122313)) (node (lf 29138736029701) (lf 9298023808194401632412) (lf 68727732019293) (lf 29138736029701)) (node (lf 85837127663781805736230924) (lf 8560262138234951729288) (lf 3391797) (lf 85837127663781805736230924)) (node (lf 11745419399) (lf 120960574849172) (lf 3424627) (lf 11745419399))) (node (node (lf 110512261111943) (lf 1387137825643986964) (lf 7449665575) (lf 110512261111943)) (node (lf 117108525703317) (lf 1441187619047702560) (lf 210014909087806) (lf 117108525703317)) (node (lf 4362346521) (lf 14832771277) (lf 3424585) (lf 4362346521)) (node (lf 1433773) (lf 12765696388745191374874) (lf 3473791) (lf 1433773))) (node (node (lf 42333143965709) (lf 1548349) (lf 1639370194458083372) (lf 42333143965709)) (node (lf 10268893319) (lf 46734143692805) (lf 3211535) (lf 10268893319)) (node (lf 123708011454621) (lf 16040730831) (lf 3408215) (lf 123708011454621)) (node (lf 12684992653) (lf 68725718556749) (lf 1835104) (lf 12684992653))))) (node (node (node (node (lf 1204359) (lf 3288719399) (lf 123709890978005) (lf 1204359)) (node (lf 1140973575) (lf 35738221977645) (lf 16980484301) (lf 1140973575)) (node (lf 10330320810210796666888) (lf 117111747322053) (lf 3424537) (lf 10330320810210796666888)) (node (lf 864779649611399312) (lf 1712209) (lf 3359067) (lf 864779649611399312))) (node (node (lf 4764803079) (lf 35737416622097) (lf 193520556802128) (lf 4764803079)) (node (lf 84672462880915) (lf 106115557138605) (lf 1007667) (lf 84672462880915)) (node (lf 972865490711117960) (lf 13826056326) (lf 3457321) (lf 972865490711117960)) (node (lf 810742502202318980) (lf 745555) (lf 3359079) (lf 810742502202318980))) (node (node (lf 22541666164741) (lf 12953460905) (lf 13134550210374361710628) (lf 22541666164741)) (node (lf 46732801187861) (lf 4362592303) (lf 14020088513050138345532) (lf 46732801187861)) (node (lf 4228046863) (lf 1794253) (lf 3391803) (lf 4228046863)) (node (lf 89464347790445215167578120) (lf 22951804950) (lf 3219847) (lf 89464347790445215167578120))) (node (node (lf 110512261111941) (lf 12148048020) (lf 7047258185) (lf 110512261111941)) (node (lf 117110136348821) (lf 106115557105825) (lf 3252619) (lf 117110136348821)) (node (lf 18143888220177) (lf 15906611405) (lf 3293515) (lf 18143888220177)) (node (lf 7315267629) (lf 68725987057755) (lf 85772107743256) (lf 7315267629)))) (node (node (node (lf 4630585349) (lf 7449468943) (lf 123709890928845) (lf 4630585349)) (node (lf 96216999387271) (lf 68723839311917) (lf 909391) (lf 96216999387271)) (node (lf 1261025489527668744) (lf 125907571875973) (lf 3244315) (lf 1261025489527668744)) (node (lf 1351717) (lf 53331750395921) (lf 3318163) (lf 1351717))) (node (node (lf 4765048839) (lf 35737416572945) (lf 193520556703776) (lf 4765048839)) (node (lf 46730922074131) (lf 139101174472877) (lf 1666398938913718322) (lf 46730922074131)) (node (lf 6107144219) (lf 57729796874249) (lf 3309867) (lf 6107144219)) (node (lf 1368103) (lf 1531274456545771540) (lf 3178861) (lf 1368103))) (node (node (lf 40134926016521) (lf 3557187603) (lf 129757943210180) (lf 40134926016521)) (node (lf 99516071190675) (lf 12953575611) (lf 16980476092) (lf 99516071190675)) (node (lf 1288063580436086798) (lf 6241787981) (lf 3408193) (lf 1288063580436086798)) (node (lf 792726454291169416) (lf 119311307448473) (lf 3441021) (lf 792726454291169416))) (node (node (lf 110512261243017) (lf 4228358203) (lf 15638241481) (lf 110512261243017)) (node (lf 1237015) (lf 869299194305052832) (lf 3350935) (lf 1237015)) (node (lf 53330676293661) (lf 7449747535) (lf 3375445) (lf 53330676293661)) (node (lf 90673421238059478307602444) (lf 68725718605853) (lf 1277980) (lf 90673421238059478307602444)))) (node (node (node (lf 11074084997) (lf 12819226791) (lf 139103322218653) (lf 11074084997)) (node (lf 6493974569610265067656) (lf 68723570745373) (lf 130857723298000) (lf 6493974569610265067656)) (node (lf 119307280507017) (lf 1026937276964839556) (lf 3522845) (lf 119307280507017)) (node (lf 29139809902597) (lf 14027448465) (lf 3490145) (lf 29139809902597))) (node (node (lf 13355786375) (lf 106114751783057) (lf 1013431976714764448) (lf 13355786375)) (node (lf 15944596496389) (lf 139100905971869) (lf 1007707) (lf 15944596496389)) (node (lf 51129237069845) (lf 119310502109321) (lf 3227955) (lf 51129237069845)) (node (lf 11745435815) (lf 120960776315076) (lf 3482023) (lf 11745435815))) (node (node (lf 110510650499207) (lf 33538661720085) (lf 1062977070777794724) (lf 110510650499207)) (node (lf 117110136283283) (lf 35738356260897) (lf 25636585582) (lf 117110136283283)) (node (lf 4362346525) (lf 7315628109) (lf 3547567) (lf 4362346525)) (node (lf 1044931881915941000) (lf 119311240331416) (lf 3383707) (lf 1044931881915941000))) (node (node (lf 1155085) (lf 12819341499) (lf 1941613) (lf 1155085)) (node (lf 188435) (lf 46734412161093) (lf 3547567) (lf 188435)) (node (lf 106113677893785) (lf 12322920481182758518798) (lf 3490133) (lf 106113677893785)) (node (lf 12684992677) (lf 68725987057741) (lf 1572928) (lf 12684992677)))) (node (node (node (lf 13221666949) (lf 8781505959783715618958) (lf 9298167940976811278492) (lf 13221666949)) (node (lf 7674638256168252833928) (lf 139101174472891) (lf 130857454665904) (lf 7674638256168252833928)) (node (lf 7969714099905612644488) (lf 4899528711) (lf 3309863) (lf 7969714099905612644488)) (node (lf 125905692598437) (lf 123709085524113) (lf 3391845) (lf 125905692598437))) (node (node (lf 13745036271623) (lf 11879686313) (lf 1876069) (lf 13745036271623)) (node (lf 46730922074117) (lf 1564735) (lf 68726792364093) (lf 46730922074117)) (node (lf 103914654638229) (lf 8560262142083443769480) (lf 3424565) (lf 103914654638229)) (node (lf 95668787273862) (lf 990910679573102740) (lf 3506547) (lf 95668787273862))) (node (node (lf 84122371432581) (lf 1387141674136010772) (lf 1612349146718289990) (lf 84122371432581)) (node (lf 99516071190661) (lf 11806208975238779502624) (lf 3162371) (lf 99516071190661)) (node (lf 6509830169) (lf 14027432077) (lf 3457353) (lf 6509830169)) (node (lf 1532077) (lf 14967087323) (lf 3506559) (lf 1532077))) (node (node (lf 86321394720901) (lf 35738222026805) (lf 1639378441399271468) (lf 86321394720901)) (node (lf 83573018345606) (lf 55530236715013) (lf 3522833) (lf 83573018345606)) (node (lf 106113677861009) (lf 14027448463) (lf 3424599) (lf 106113677861009)) (node (lf 15906349229) (lf 51132995575837) (lf 1867876) (lf 15906349229))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf02301c31d0781 0x170c2ca46058642 0x68413546078a0e 0x12c426c426b81ca) (w 0x182e1d283c28c13 0x167a306c4a509b1 0x15ec1e3459f8b9a 0x434307c50309f2)) (q (w 0x184e15482648c23 0x156c30ac5d70af5 0x11ac19883c70ab7 0x17342e54617863a) (w 0x130430dc5930c33 0x11e41fb861d8856 0x120400f83148c3f 0x188626683b70772))) (q (q (w 0xf0c311c6150a05 0x189e25683c28c4b 0x1752314c3a5075d 0x18b62e4862b8bae) (w 0x18be25884c509b2 0x18c6074830d0775 0xa24319c0b904b5 0x3cc1e34635895a)) (q (w 0x18e621e845e8c6f 0x18ee2fc83cf0bf5 0xf442fc463d8bd2 0x19062f4863f8bfa) (w 0x15ba321c0e30771 0x153a322c57b0bae 0x175c2c846478b9a 0x10bc325c5d50c93)))) (q (q (q (w 0x13e42dc84ae8c9b 0x193e2e1853e8b73 0x15c2328c4a9088d 0x194e2c985718b9a) (w 0xf04324c6490af5 0x165e2cc85968cab 0x191c29e46578aa6 0x10b62c9842c8cb3)) (q (w 0x10a22b9c5c30ae5 0xc1c1db465b8ca6 0x197e2eb854c8cbb 0xb642a8864f04bd) (w 0x17ac07185ec8cc3 0x199611e81e28cc7 0x10ea333c24705e5 0x38c2fd4669873a))) (q (q (w 0x120426a466b8bea 0x14bc2c785668cdb 0x992337c1db0686 0xaac268467181ae) (w 0x76c27785308ce7 0x19d60dd826c8a63 0x134233bc4ab088d 0x3742f94679856e)) (q (w 0xee22f9c66301b6 0xd6c19f4663883a 0x7c40f1435b867a 0x19f62e6853c8cf7) (w 0x150a243c48709a9 0x97433fc5770b32 0x16842db85748d03 0x1a1622383b10d07))))) (q (q (q (q (w 0x9b2343c2b704c9 0x197c2ea4689836e 0x15da346c2e10d17 0x11dc26a468f8b32) (w 0x169e2eb85a68d23 0x76a349c4b709b1 0x105c33c452f8a5e 0xf7c1b0834a8d2b)) (q (w 0x1a5e21c843b0702 0x8f611e819d03ad 0x15ec2ea860d0785 0x91c0ea45d589f2) (w 0xac4179469988e6 0x193c2e7469b82ee 0x1a761fd84c48c9f 0x126a34fc06b0249))) (q (q (w 0x18b426146a188ee 0x1a8e2a682dc8c5b 0x49a323c6470b95 0x170c2a846a581b2) (w 0xc2c22946a78a4a 0x1aae0b2842a8d53 0x176c356c5c30afd 0x59416482e08d5f)) (q (w 0x15762e1855c8d63 0x10bc199c3330b2a 0x1ace2e084e48b2b 0x78a35ac0010a56) (w 0x170c29246b7856a 0x1ade15186b68a4b 0xd0c00086b30ac5 0x186e30d84c48d67)))) (q (q (q (w 0xa9615282b903c5 0x136215cc199088d 0xb2421786b98c96 0x13b627784ec8d77) (w 0x160a277c6150b91 0xb5c30445838b32 0x17242ed842b098a 0x15fc27c84f30b22)) (q (w 0x12c41d283c10af6 0x31c1d742d787e6 0x12c426244f987ea 0x1afe16782ec8d7b) (w 0x1b06215865705b9 0xb7232ac6550855 0x10aa361c25b0cb2 0x7d424b46c58c36))) (q (q (w 0x192421546c7893e 0x125c363848a8d93 0xb8c32384c28d8f 0x3cc30846cb8516) (w 0x1432367c15f0d9b 0xbec1d6450d89ee 0x17ae05d85ea8da3 0xeba2b9c5730b9d)) (q (w 0x173c2bb84c5094a 0x14fc2a184f309ea 0x139c272800089e7 0x139e32283c089cb) (w 0x14a227ac3a5075e 0x13dc2a2452989ee 0x14fe35a81da89ef 0x76a279c4f304b5)))))) (q (q (q (q (q (w 0x158c1a1452b8a56 0x158e14d81e28a8b 0xa8615982a103c5 0xace29e85cd0a09) (w 0x9922bbc01d04c9 0x30412e45cf83ee 0x157e2db855e8d6b 0x10c22f5c0c10bd5)) (q (w 0x129c26c46078c0e 0x1b562b885048da7 0x137e27084df0001 0x422270c5b70a4d) (w 0xfd4215452781e6 0x1b660b5842a8daf 0x1b6e1d786d50211 0x141a36ac6d5075d))) (q (q (w 0xe941e045078b86 0x1b7e024810e8dbb 0x43a32fc65f0af5 0x129c26246e1817a) (w 0x13c429e85cb04b6 0xf1c324842e89e3 0x31c1fa84f48a7b 0xa5406384f28b97)) (q (w 0xa540ac86c489e7 0x1b9635683c08dc7 0x158a373c06f024d 0x7dc15e4563854e) (w 0xaf617a83be83ef 0x13ca374c5290389 0xb2426c44f38802 0x97425584448dd7)))) (q (q (q (w 0x18a42b984c48ddb 0x1bbe14a80c70802 0x1bc622f84a309b9 0x18a2379c31d078d) (w 0x133a37ac0bb0802 0x8e417846f783ea 0x1bee20083ae8df3 0x1bf6096812f0cdd)) (q (w 0xb4e0ee81df05a5 0x1bfe002800301fd 0xeba2bbc57704c5 0x78a322c60b0c8a) (w 0x78a14ec29d055a 0x1b5408342ad8486 0x77c0d482628dab 0x123c248866e8e03))) (q (q (w 0x1c1625484628e07 0xcc2383c39d0681 0x5c133455b8ab6 0xa72384c0df024e) (w 0x1c2e17882f305a2 0x8e40f1829d0d7d 0x158a35fc70b0486 0x4bc1ee470d8472)) (q (w 0x131e2b984c68e1f 0x1452341c6830885 0x1c3c09d85870bae 0x16b228ac3a7025e) (w 0x19435245ad8b6e 0x1c3e04486fc8d4b 0x4ac04380890a7d 0x5540a5814f025a))))) (q (q (q (q (w 0x16862db85a0810f 0x99c132827703ed 0xb3c16882ac83ef 0x78a156c2ed05e6) (w 0xbd419d4711859e 0x1c5624084ce8e27 0xeea33dc2130cf5 0x13b4000471781c6)) (q (w 0x4f403d86fc89db 0x158a37ec1550276 0x1c6617982f105a2 0x99a38dc2c90c5d) (w 0x4dc0a5471d834a 0x15bc28d83b1075a 0x15ec2bf85d70b86 0x146e1d282fb0786))) (q (q (w 0x99a2bdc43d08c1 0x1c4c2fc457f8b9e 0xa44200871a8b9f 0x15562ab85548e27) (w 0x9b238fc5e105be 0x10f423142118422 0x1abc1e14721863a 0x1c9625887238dd6)) (q (w 0xee22d5c5c30b55 0xb4437c47278822 0x1ca6157829f03c6 0x1cae157829f03c5) (w 0xbc2396c0c70df5 0x1912397c2d10422 0x641dd4645874a 0x176a398c0e1024e)))) (q (q (q (w 0x1c7c37546e58dca 0x147238fc2c90962 0x18b4304451d8aae 0x1cce25886ea8c5b) (w 0x1a3639982c90d19 0x1c3638c870d0559 0x184a38cc2ab04c9 0x119c390473581b6)) (q (w 0x1cde07986f28e43 0x1b8a37bc2b50ded 0x13ac00046e387f6 0x138e271800089d7) (w 0x76a000c4e90001 0x14cc0f741db8a5a 0x13a629b825083df 0x9d2128c53904a1))) (q (q (w 0x15841a142758a8e 0x14ce2b283428a5b 0xd0a29bc5670685 0x15ac1ac43438ad2) (w 0xdde2b6837686b3 0xf7229cc58707b9 0x16ec25743dd8b12 0x15862de84ae8a8f)) (q (w 0x1462257c5bf095d 0x175c29c45198bae 0x7be2e681ee8a73 0xd6213ac5cd04e9) (w 0x17341ee43598b9a 0x151e2e6854687bb 0x15821bbc5b706ed 0x166428545618b86))))))) (q (q (q (q (q (q (w 0x145e2ab85168a17 0x14b227fc55709fd 0x171c271452d8b8a 0x13a62e084e889c7) (w 0x76a000c5b50001 0x16d429941db8b6a 0x13ae2c784ea8a67 0x144a29bc58f0a6d)) (q (w 0xd1c31045138a96 0x155e0b286ba8a97 0x9622b2c1990dd9 0x14fa2b3c1990cee) (w 0x96c0cb824f049a 0xc2c1a0456984be 0x6a22b5c39d08de 0x15b6133857f002e))) (q (q (w 0x159e33e859f0acd 0x161e07e80fb0011 0xc741d284e70e59 0xe74239833e89cf) (w 0x79c1aa866e8b13 0x13921aac445088e 0xf0c1e383a9063e 0x1f41c683588b1f)) (q (w 0x1f623c840305f2 0x53a1acc1a104cd 0x53c045814b0e1e 0x8dc1208710871b) (w 0xbc22ccc2f305da 0x1cac11b85b585a2 0x86404b45b78b32 0x7413145bb8426)))) (q (q (q (w 0x84c0f185bd8e02 0x1c6417982ed0dee 0x6c40d9853e8b7f 0x16fe15585be8b83) (w 0x78a2dec5bd04c9 0x43a2e1c241046e 0x192c21545c5816e 0x17361f286930b8f)) (q (w 0x1a422ebc3e50855 0x18341d7462187c6 0x164c2c885710c56 0x76c2a446778856) (w 0xfa421541db8532 0xd961b280848533 0xee22a4c3250675 0x1bb620e86bb81ce))) (q (q (w 0xee237bc4190cb9 0x2ac275470181d2 0x1fc030809e8e1f 0x1ce616584d880ff) (w 0x52a39dc62b0a05 0x11fa39ec5e10a3a 0x156239fc52d0b5e 0x4e009830509da)) (q (w 0x9ce13984e90a55 0xc16015802d08c5 0x15122acc43d0885 0xaac13147418712) (w 0xb0c25c84d88e87 0xd5e1ab84428e8b 0x13323a3c43d0609 0xdbc26b474988ee))))) (q (q (q (q (w 0x12fc225474b885e 0x1d3624481a88897 0x1d3e0cd80470395 0x4223a8c2c505c1) (w 0x16c423e450b8a16 0xe1c19f447d8a6e 0x88c114852e8b63 0xaa407382648ea7)) (q (w 0x1d5e16882ea8eab 0x1d662a6862b09b1 0x10c23adc55505b9 0x1d6416e43338666) (w 0x19ba3aec2810eb3 0x18ac26d47458e8a 0xb8434584da8ebf 0xd2a3b1c2c90ec3))) (q (q (w 0xc523b2c3930732 0x1d9e1dc83bb06c2 0x1302002c00501ae 0x1822220c3ad0882) (w 0x12c436245c78b8e 0x1d7e3af85908ed3 0x10aa32bc6570855 0xfcc33b476b87e6)) (q (w 0x90c11c81e28edb 0x1dc607480088edf 0xcf2323c64705c5 0x1dc21adc35b062e) (w 0x35c1dd477181ae 0x1dd632983ae8ee7 0x9f436247778856 0x10ac32584d68ef3)))) (q (q (q (w 0x1dee25884d68c97 0xa8607382a104c9 0x133c2bb874d04c5 0x1d4611387508e9b) (w 0xbe617c84790885 0x10ba1b1c3630629 0x1a3c1d6477d8712 0x5bc36b45a38b46)) (q (w 0xe061c083268daf 0x13321dfc411077d 0x1ca4156477f8902 0x1e0625283c28e53) (w 0x1e0e21586490785 0x9b2371c4b10dc5 0x122426a4785837a 0x1e2602f81268f0f))) (q (q (w 0x1e2e36284a50f05 0x10ba382c7050c05 0x18541e1478d82ca 0x10bc2ab8591094a) (w 0x1ae635c842a8aaf 0x1e3e07880f509d9 0x1e462a283430b1e 0xeda3c9c2fb0d09)) (q (w 0x1e5e1e587958616 0x16da3ccc39d0941 0xe9c3c145b7830a 0x10e23cec3e70f37) (w 0x142c2a1479f873a 0x1e8605c81088a17 0x1e0a3d1c67f04b5 0xf3432147a582b2)))))) (q (q (q (q (q (w 0x1ea6063825a8f4f 0x1a6a3d5c2b109a9 0xc2c1dd47ad848e 0x1ec620e84d28f5f) (w 0x96a374c6e90b49 0xeea2dcc5b90a76 0x4323d9c3b906c2 0x37433147b582ba)) (q (w 0x1ede0ae82dc8cc7 0x15b23dcc64d09b5 0xadc33647bb80de 0x12841be84988f7b) (w 0x11d60e084748f7f 0x1eba3e0c16f05b9 0x121422b47c381a2 0x110c1f1874888af))) (q (q (w 0x1f1e20883b68f8b 0x48a3e4c0e304cd 0x49200cc019003e 0x48a3e5c3d100de) (w 0x68c13347bb8f76 0x1f3e0d182628f9b 0xc9a332c2330cc9 0xce41a08383006e)) (q (w 0x7c1da83168fa3 0xc740e18330876b 0x12c430e41c38e42 0x69a3eac3f30fa7) (w 0x8240da47d78042 0x192a0dac45f08c6 0x13b2104c3f30962 0x29a3ecc0b50192)))) (q (q (q (w 0x54c3d047db81ae 0x12c414a869c8f43 0xe440b1842e8d3b 0x103e207865c8fbb) (w 0x19761fd82910d89 0x1b3a3efc0df0e39 0xd623f0c051063a 0x12c087435981be)) (q (w 0x18a61f986288fc7 0x43a14dc29b0f9d 0xc2c1de47e582ce 0x19a61e886688fcf) (w 0x1b9a348c27d0d21 0x1bc1e946e787a2 0xaf23f4c121023a 0x1bc08f42bd8152))) (q (q (w 0xdee1bd843a8fd7 0xf023f6c34f0809 0x1d2e3a5836d094a 0x12523f7c67f075d) (w 0xdf624c84a106fa 0x1f0a1b0c3610769 0xf2c2b543b5879e 0x1266205854a892b)) (q (w 0x1d422a5c3cb0e4d 0x5943b1456b82c2 0xcf400f835a8ea3 0xd6e0ce8742803f) (w 0x1c3a15cc43d0571 0x105c3de40b7816e 0x19e620e86788e1f 0x6ce0d980410391))))) (q (q (q (q (w 0x1d0e24482450941 0x9f41d7867f04bd 0x19fe26684cf07c6 0x157c2d081c3088d) (w 0x1b442b785750b4e 0x182a0e1c43d074a 0xc522afc1090c46 0x117a226c021089a)) (q (w 0x1ef621e8763863a 0x1f0e24482b509a9 0x10d61ce83cb0869 0x43c08680a10025) (w 0x1fce07883c28fe3 0xf2c209817d0875 0x6ec0e947f5873a 0xc8435947f780b2))) (q (q (w 0x182c1e080f10ff3 0x1ff618e83c48ff7 0x32e26f85010195 0x49a280c0df0f11) (w 0x1da23c4c3cd0306 0x18042f7815907f6 0x1ffe15482ab04fa 0x992324c649078d)) (q (w 0x1ffe2fe80e30ffe 0x178a400c0e304c9 0x11fa401c15902c6 0xdec21b41eb83d6) (w 0x10de07983c286f7 0x10aa3dac0f30f69 0x1282402c42f069e 0xb243db4807870e)))) (q (q (q (w 0x202616981ac8f6f 0x202e06680d90011 0xb2436981650d85 0x203e4028342901b) (w 0x1fb4299c5330b19 0x53401484ec8b1b 0x30c09b80b10296 0x52c014814c8163)) (q (w 0x1fb405a87d90262 0x14b4289858b0162 0x10bc402836f0686 0x165c2a685190856) (w 0x136c0b282dd0aa6 0x136425c86930c12 0xf0a014c80d0592 0x1d6c2f040b181f2))) (q (q (w 0x59416480290187 0x7ec0f8849a8053 0xdbe26f84fa826f 0xf943bb405580aa) (w 0x144e21e879289f7 0x1282177c17b05dd 0x66412e458b8902 0x75400b81d08eb7)) (q (w 0x1bbc25384f2802f 0x170c040809689e7 0x3cc2af45c380be 0x32a3ecc15d0f27) (w 0xa243d447ed8142 0x203607483bc8f53 0x204609280a3024d 0x42a409c15b0219)))))))) (q (q (q (q (q (q (q (w 0x1ba422248158182 0x1e2607087888dd3 0x113a40bc0e1024d 0x4723ebc4510fae) (w 0x1443da40d981b2 0x206607b84ec8f6b 0x7a60f481ed0889 0x180a40dc20d0cdd)) (q (w 0x183630a862b0c1a 0x196416d481d8a9a 0x93412785c08cb3 0x2086248852a903f) (w 0x1c12411c2fb0571 0xdbc0294705863a 0xdbe0b982e080a7 0x1c12412c15d0d99))) (q (q (w 0x1fea382c6150b4e 0xa2c01447fb8606 0x20a630a87fc904f 0x1d8a415c3e70e05) (w 0x1ab42d586030952 0x4823b1c77b0bb6 0x195c171482d81ba 0x15ce2b986d08caf)) (q (w 0x72a417c19904b1 0xec2353c2e30d4e 0x1c0c26b483185f6 0x20d624784d69067) (w 0x20de18e83a70781 0x111a41cc5c108c5 0x139241dc19b0606 0xa14261483d8752)))) (q (q (q (w 0xfec36c44b5896a 0x9d612682748db3 0x20fe16382c30a5d 0x12722c4c06f0b11) (w 0x18c06c48418746 0x210e070812281b3 0x20b2422c4710359 0xbec328482d82ee)) (q (w 0x13b419183c48ca3 0xd5c1d648478f1e 0x11ec26143578602 0xbe01781c89093) (w 0x11fa425c2290a55 0x9420f6c25f03da 0xa3c424425189d6 0x21363a982d888ff))) (q (q (w 0x213e240846f0941 0x1aca428c0db0d0d 0x19ba17ec2fd0636 0x14aa0d8c3210362) (w 0x2a438c4225844a 0x644143825e90a7 0x1ce625c873890ab 0x13641b984b70685)) (q (w 0x79c0e5485789b6 0x6640f685648397 0x12e413784d883db 0x216e0bc866890b3) (w 0x21761fe83eb0a89 0x722112c22b0449 0x14ac112820700a6 0xb14295405389ca))))) (q (q (q (q (w 0x14c0e241c98582 0x16cc0f640538b82 0xbdc18f82fc838b 0x81e1e8879e83db) (w 0xba112c41710b5 0x9e07c83c5004e 0xbe18f80f90789 0x1c1a160c0f90fd9)) (q (w 0x158a162c06f08e6 0x67c22b42f7836e 0x19942da419f88e2 0xbf6333829f0e56) (w 0x13221e2c43d0889 0x129c12c44458516 0x115e1e887ea84b3 0x16ce13f82870a5d))) (q (q (w 0x162212cc2590989 0xf44162458987a2 0x16d621e8446858b 0x1e7e03783d10245) (w 0x19d23f5c3190b11 0x8fc0f1467581fa 0x3cc3d0423f846a 0x216e21e81b48f43)) (q (w 0xf7242fc0f30c89 0xbd416243dd8966 0xe74239849e90c3 0x219639582ea90c7) (w 0x178e0bc81810bc5 0x1cbe333872f0e55 0xd0a3f5c7eb0781 0x175c402878f06da)))) (q (q (q (w 0x2fe08180bf085e 0x91c23987d110c5 0xb4616887108207 0x175e0e7884503a9) (w 0x1c4635b8213039d 0x167c2b8843d06ad 0x324272885c86af 0x21161d883ad016a)) (q (w 0x156e18e855b0781 0x5e00b81ad03a1 0x115a42ec1770e51 0x5f435f445782f2) (w 0x1c2c119829c90cf 0x131a333c1770cce 0x131e3968401052a 0x1f3435e85730bfd))) (q (q (w 0x17bc2fa84010522 0x17a22b9c1010c82 0x16d2385c5ef0176 0x176418180110b3e) (w 0x1c9437580f30582 0x4d43e685ff074a 0x2a434386010962 0xb061ac8586826b)) (q (w 0x10cc22187490c01 0x474091859f0ae6 0x156c1e0803d0afa 0x1e7c2fc831d05f6) (w 0xe94160843d084a 0x215a1acc7cd0bfe 0xd5c31584ed0592 0x164c2c88655005a)))))) (q (q (q (q (q (w 0x54436b83f50f06 0xb041ac87e90bfa 0x17bc38580c50166 0xe941d585ff026a) (w 0x1c9209ac0a90f9a 0x3bc3924357874a 0x4d609a85f48867 0x165c30580bf0781)) (q (w 0x1e0a05fc3a50b06 0x60c386444382ca 0x16d607787a48ae7 0x1fa40a8877904c9) (w 0x10042b985fd0b6a 0x12c430985ef0e16 0xeac2fb87190c02 0x4d42fa80a9074a))) (q (q (w 0xf417d855a826b 0x5e4373811d0bf2 0x15ce3e685ff074a 0xfcc0a882c90ced) (w 0xb042b985fd0fd2 0xb0634386010756 0x17a42b9c0f30e49 0xe9434386010582)) (q (w 0x1a5430042c1826a 0x173a2dac3a50ae6 0xe1c08383b1065a 0x15f42ab850d0ae2) (w 0xcc01d860b0b0a 0xee0b983a501de 0x17fc0c7859f0789 0x1f3c13184770afa)))) (q (q (q (w 0x3cc15b84d30c16 0x1db433b860107c6 0x5cc01d826d057e 0x6ec2da85fd07aa) (w 0x34c07285e90012 0x4d41d582c101b6 0x1b5c1fa87748077 0x128c1aa40e5874a)) (q (w 0x1bac39c84db06ea 0x167c2ef82df029e 0x63c10285550a3a 0x16142be858304fa) (w 0x99413386b707da 0x3cc30086450c16 0x17a40b482c90e26 0x17f43e685ff06b2))) (q (q (w 0x1c42160c5ef01ca 0x21842fc426184c2 0x63c21e85130d0a 0x9843e782630bfe) (w 0x19d40dd87130c02 0x37c067800900b2 0x98607285fd074a 0x4ac1ba80250d65)) (q (w 0x53c1d884db001e 0x15c42ef81070296 0x15f42c1850d0a3a 0x182c1ff83ed0b0a) (w 0x5a416480f30c8a 0x17bc16082610bd2 0x3e09a83a50076 0x3b201dc0df0dfd))))) (q (q (q (q (w 0x3b6051800301fa 0x5a613286b703ed 0xec417d86990bf1 0xcc305857d0ae2) (w 0x184c06980090376 0x17fc13583a501de 0xb420fbc2a90f9e 0x6ec1368263033a)) (q (w 0x7dc13280d30012 0x4d42fb82a904d6 0x9f435e40d3801e 0x1bec34785d104ca) (w 0x7de38c86010802 0x28c076803b0011 0x17dc2f781f70756 0xb44344403b874a))) (q (q (w 0x22051c2a70ac6 0x78c0dd827b014a 0x674168868904da 0xec051857704c6) (w 0xe942fb85ef03ee 0x3e09a800f01a6 0x17d201dc3f30c89 0x1b94399400f801e)) (q (w 0x29600584ea8147 0x1e0a069c4930939 0x11c422840ed82be 0xd1c21141358902) (w 0x9862d1844683ef 0xfd436b86530da1 0x9ee34183ac84d7 0x1bc2160c7c50759)))) (q (q (q (w 0x16042c185ad0bbe 0xcb6190848f0782 0x16240c1839d0d2d 0x68c09a4347858a) (w 0x5e438985ee826b 0xde419343598f96 0x15ca19ec33d0682 0x115c2f74375874a)) (q (w 0x182a1bcc0a9018e 0x39222bc6bd09de 0xc6427a44d3818e 0xe94051401f803e) (w 0x7b442244ef863a 0x15c435683c10636 0x3e42ec85db07d6 0x1c94399871b01ee))) (q (q (w 0x10cc1ac85f903db 0x3c300828b074a 0x209c2fb85e90bfa 0xd6600786010bee) (w 0x19f430a862704b5 0x10ce08485050a06 0x3cc060828b02ba 0x17dc1ac8601001e)) (q (w 0x15bc30a860286b3 0x1bbc33385ee8a27 0x196a2b9c5e90962 0x17bc2f284f90722) (w 0x168e0a8817702fe 0x17a42fe8641068d 0x86417843478bf2 0x18042b9800e8b6b))))))) (q (q (q (q (q (q (w 0x56c2f2457386b2 0x5f421d83a30abe 0x19141f184010bde 0xca41eb80c101e6) (w 0x1b6a1ebc3ab0202 0x10a2200c40102a6 0x57c31b86d50656 0x15c430a859301e6)) (q (w 0x17f41f983af0ade 0x3c06083a507ae 0x137415f82f08657 0x3cc30585830bbe) (w 0x12c426385ef02fa 0x123423b8247074a 0x11cc12388630f32 0xc6401e85b087af))) (q (q (w 0x57c31b86d50852 0x15c430a859301e6 0xf541f983af0ade 0x17e423983d70bfa) (w 0x18041d283ab0656 0x15cc060810106b2 0x574084432b801e 0xf5619187f886b3)) (q (w 0x1d12006c00d0661 0x53c26d8371041e 0x16142c1851d0bbe 0x155c221860b069e) (w 0xb240b285cd074a 0x19d440487f68663 0x1fa406c80cd0012 0xf5e113876086e3)))) (q (q (q (w 0x110e20484150695 0xb022adc03d0ab5 0xbec19586eb0946 0x177c37383a50bf2) (w 0x15f42c185710b3e 0x17bc0bc80a90c16 0x17a42fe800f018e 0xbec16285f88947)) (q (w 0x15f42b883b105ea 0x17f425183a50c16 0x1eb42f742c58bd2 0xd1a2b9c0c70947) (w 0x15c42b983b105f6 0xb142fb860b0afa 0x17a4195800f074a 0xe942ad811c858b))) (q (q (w 0x31c2f781790152 0x3bc1bc85f905f6 0x3c2f485fd058a 0xbec28983b0858b) (w 0x18543f54379874a 0x21841d283b10ade 0x156e1bc85f90a27 0xb1616285fd0bd2)) (q (w 0xcc601482870661 0x13e42514573801e 0xe94305857d0ae2 0xcac00785730bee) (w 0x532251c2c50bd2 0x4c6098854d0a32 0x14bc28780890ad6 0x9fc2e684eb09ca))))) (q (q (q (q (w 0xa416480f9050e 0x17bc0a881750bca 0x1fa406480b509a6 0xeac287c0a902eb) (w 0x15ae00780ef084a 0x10fc129847306e1 0x16409283d305aa 0x3643f480cd0012)) (q (w 0x109400784d30bde 0xf8c26840cd8756 0xb2413e867701b3 0x15ac06681510052) (w 0x336077832b001e 0x127c0d7848d0af5 0xe1c123869908e6 0x164c2fc842900de))) (q (q (w 0x15bc2b885a30b4e 0x17bc0a884f907ea 0x17dc1d286670e5e 0xb1425180ef019a) (w 0x3362f4832b001e 0x15c41d783e30efd 0x105c3bf42c58afa 0xf0418e85f885ab)) (q (w 0x15bc1c186150b12 0x31c1ca83af092e 0x102420a85ef0696 0x12043bf83e3082e) (w 0x17f42f483a508e2 0x31c3f787a886e3 0x128e1f184170bde 0x3342ff8371001d)))) (q (q (q (w 0x3bc28743718656 0x19b41f187830cee 0x59401482c904fa 0xcac00783a50756) (w 0xdc421280cd0bfe 0x91c2c5450f8bd2 0x164c214838708e2 0x54427c83f50ae2)) (q (w 0xe9433382fd0bde 0x17fc1b8850f0bee 0xcac00785e9019a 0x33406087d8819b) (w 0x5443c94371801e 0x334060832b05fa 0x3361b885f7001e 0x91c24482d105d5))) (q (q (w 0xcae079835885fb 0x14e21acc681075d 0x3dc1ea84b7025e 0x5c43f143718602) (w 0x3cc0a9855e8a1f 0x15922b5c0bb0a73 0x135427b859f08ee 0xf0c1f185850afa)) (q (w 0x97a2b9c3a50c8a 0x182c13e858509ee 0x15922b9c1990ae6 0x42a2bdc25f0d22) (w 0xfd42f742b38566 0x17ba2c4c5a302ee 0x60c394458b844a 0x16c62f485fd0b47)))))) (q (q (q (q (q (w 0x2a408d8119003d 0x16c004401f8e32 0xc3c0d284528237 0x19141818370834b) (w 0x172c1fa86850ade 0x21742f780c709f2 0x17a41d281990b62 0xc3e21e80cd0be2)) (q (w 0x16fc26883e3003d 0x17a41d5830f0bea 0x17e438a85ff019a 0x11bc18785fe803f) (w 0x17d2187c5f9003e 0x7c237830f0e9a 0x17fa00fc0cd0bf2 0xdc6234830f8e2a))) (q (q (w 0x164c21482fd100d 0x5441d284f90ae2 0x1a6c2f783f505e6 0x8f416842fd848e) (w 0x91c17582fd0bea 0x17a42fc806f068e 0x7c23283710be2 0x17941c786fc803f)) (q (w 0x1ca40a8817f0852 0x15c419085170b26 0xfd427c85cb0af2 0x31c2f483a50b62) (w 0x17bc395827d040a 0x7c15585f50562 0x60c2c485fc803f 0x7c156823d874a)))) (q (q (q (w 0xf8c0e142ad8bd2 0xc3c23582fb09a2 0x119c09a85fe8387 0x17d40e185f1001e) (w 0x1be2007c01f055a 0x1cac2fa823d05a2 0x7c00782af0556 0x18842b2400f8bd2)) (q (w 0x19f42b8859f075e 0x13441f1885e803f 0x17bc2f585388387 0x191211ec2ab0562) (w 0x3cc2fa80c101b2 0x214c0e140d9801e 0xb4206cc0d9001e 0x70e12382eb06b6))) (q (q (w 0x3a156c39d109d 0x1ca007c0d9047a 0x6dc00b40738066 0x36623385fe802f) (w 0x1f64007c00f0bed 0xbf6014800e847b 0x83c098430f84fa 0x14bc28887510d62)) (q (w 0x3e427580010ea6 0xcc4143827f0b9a 0x134c164802902ca 0x46a000c0b50192) (w 0x9f4014413180ca 0x3040b98776841f 0x168442381c48643 0x15e42ba824f09ee))))) (q (q (q (q (w 0xc0418183af06b2 0xe940cc843d0d0a 0xf120e2c4690182 0x124c24b434788d2) (w 0xdc634586d286b7 0x15f43fd438f85ba 0x1a1427d80f507e2 0x5cc2af8321003e)) (q (w 0x66400783a50182 0xd1a190c43d08d2 0x15041f285a10e7e 0x14c127825d06b2) (w 0xc04181828704fe 0x11a421e81990d0a 0x16a4182860505fa 0x7c2b985230afa))) (q (q (w 0x10f423484bb074a 0x3c000800f0642 0x17043a986e880a7 0x1ad413f824f09d6) (w 0x169427b825f10aa 0xf8c26a8477068e 0x1a1418184bb038a 0x6642be8027087a)) (q (w 0xe94007801f0a46 0x12dc28a402788d2 0xf0407b83d507da 0x17bc14481570ae6) (w 0xc0401385e9044a 0x7c342857d0606 0x66400785f9074a 0x7e2fe843d08d2)))) (q (q (q (w 0x304063858b0bd1 0x14c2fe801f004f 0x8bc330401f8bf2 0x5440c082c90bca) (w 0xf8c11e85e90cd2 0x97c2a1868f075e 0x66400785f9074a 0x7c18785fd04fa)) (q (w 0x17f401385f50bfe 0x17e42fa801f061e 0x83c38a401f8bfe 0x1142013c5f5001e) (w 0x17f415687d703e2 0x9c2fc846f0902 0x1c0a00fc5f1003e 0x9e26c84d70586))) (q (q (w 0x208c2ce86150781 0x14e1d2846d063a 0x19b41f1800109e9 0x17f402985ff001e) (w 0xbf42fe4001863a 0x17d42f8800104fa 0xb542ff4001803e 0x17d42f8800100a6)) (q (w 0xc7441c41c5803e 0x6440cb85a708d6 0x93c126867f0ade 0xf8c25183af0956) (w 0x17fc240800f074a 0x14c2ff877f00a6 0x7142fa85ef018e 0x600f85f10002))))))))) (q (q (q (q (q (q (q (q (w 0xaea00fc0410219 0xdc4361404184ee 0x6e00d836480a7 0x10da0e2c4690571) (w 0x5942ab420f874e 0xaee1d384fa8573 0x1ef216ac1550719 0x5fc2e142fd88ce)) (q (w 0x3b607980ec860b 0xc3e17a83190671 0x118a152c2a509a1 0x8f42f4432187aa) (w 0xf0418183d4847b 0x176c2b886ad0762 0x3dc38184db0bb2 0xa1c15d82c90662))) (q (q (w 0x1ddc1f8802904fe 0x17d42fe83a502ca 0x411e855b001e 0x9f41f1866c8577) (w 0x17f40b280290cee 0x3c15d85ff0592 0xb1430143598bea 0x8f41d285130bf2)) (q (w 0xd6415d85ff0002 0x214407285ee8577 0x17f411e800f0576 0xb160ae85e881cb) (w 0x2418c805b067d 0x185406780df0782 0xebc077856f0f76 0xec21acc3a50c8a)))) (q (q (q (w 0x18542b883c1061e 0x8bc16c854d0a9e 0x13440c0827d0bca 0xe941ac83e30cd2) (w 0xf441ce82bb001e 0x7aa187c5130be2 0xc5c13d8261069a 0x16c2d7833b05ea)) (q (w 0x20ec004831909be 0x168406780df0782 0x15bc2ba87bb0c2a 0xebc07780f701f2) (w 0x10fc1d283ab0c8a 0xf0c41d8818819f 0x153c30a859f0162 0x179411782d90a9a))) (q (q (w 0x13441a1818104fa 0xf8c1ff83ed0cd2 0x119421e832d019e 0x55c28985f1061e) (w 0x21441e885ef0592 0xe9425d843f047a 0x3941ce82bb001e 0x85435b87148163)) (q (w 0x120423780cf892e 0xe7405885ff055a 0x17e2058c0e50576 0x8420f5c0b106f2) (w 0xe54249849d0cf6 0x1024189834b08aa 0x1adc151877f082a 0x8f43ef85870e2a))))) (q (q (q (q (w 0x2c40f585ff0902 0x2c607282bb0756 0xf22072c3a50eed 0x8bc18c82d90cbe) (w 0x60401085e50676 0x15dc384826704fa 0x37e2f8806501be 0x49c0f5c3610675)) (q (w 0x14e02982dc8423 0x88c114885903b5 0xb240b9836f05ba 0x2ec05f85530bbe) (w 0x2c425d85e90182 0x213205dc00f0be2 0xb427582c90e72 0x19543c185550c56))) (q (q (w 0xfd413e859b0b22 0x31405986d702de 0xe9442885ef04ca 0x400780b10152) (w 0x2ce2fe85f10176 0xb0205dc0010d2a 0x15f42b8859f087a 0x18fc23682fb0c06)) (q (w 0x17c40598425074a 0x2c405d870b0bfe 0x6a407780de818b 0xb24133857f0f76) (w 0xe942fc839d02ae 0x1c2c00080b30152 0x3c05880bb0bde 0x15b409140df818a)))) (q (q (q (w 0x55c164851b01de 0x17fc05480c501be 0x2ec38585ef0002 0x1c8a05dc00f0162) (w 0xe7406740c581e6 0x12042fc846f055a 0x110c1ca849c819f 0x9f416c877f0442)) (q (w 0x1bc4246848104ca 0x160c2aa85ad0bbe 0xc7430185850b02 0x55c16480cf08d6) (w 0x2a41d2870f0bde 0x2ec2f880b30162 0x5d2000c00f0002 0x17a405483ab01de))) (q (q (w 0x2ce19885fd0182 0x17d42fe8001001e 0x1a1c38540bb8162 0x752067c0b10152) (w 0xa8c35b823f036e 0x33c06fc06f04ca 0x33423280b10152 0x2ee05d85f90002)) (q (w 0x2c400780b30bf9 0x9ac2f740b38002 0xe9409a85ff0d0e 0x400780b10152) (w 0x2cc2fa80bb0bfa 0x119c3bf85fe801f 0x5e437385f9082e 0x3c06385ef019a)))))) (q (q (q (q (q (w 0x3042f480a90002 0x1a1a007c5f50162 0x2ce00780b10152 0x119423380df0bf1) (w 0x4d42ff80cd0152 0x2c4059870b0002 0x1adc2684001801e 0x2c61448028801f)) (q (w 0x1892029c2c900a5 0x15ea059c32b01e6 0x2ee0cc867d0b3e 0x972067c6250211) (w 0x37e12780f10a16 0x33e1d480f1019d 0x206a078c60f0211 0x10641a5410986e6))) (q (q (w 0x84c0f141358816 0xa04146852e82eb 0x84e3c086ea83b7 0x1e5a10ac24d04b5) (w 0xa7c3b7423d8822 0x7de1a281f6847f 0x1842126c3110695 0x7a12dc043063e)) (q (w 0x3d412d401f81ea 0xb74161875284b7 0xe9c1e1425d85c6 0x139407c858e84c3) (w 0x10bc14c874084d7 0x3bc109427b900a 0x12641cd834a8427 0x1044334843b06f6)))) (q (q (q (w 0xaf412f42ad879a 0x8c2b442bb8ace 0xb0632c882e857b 0xbc417982170e55) (w 0xc3e06883b8842f 0xb9639582e50f09 0x18d2188c40b076d 0x1e8405985050cfa)) (q (w 0x1412189c0b90167 0x1342fc40bb8176 0x185431343178bca 0x142c3ad431f8a06) (w 0x34a195c0b902d6 0x34e14f872b0ede 0x26214fc7b50bf1 0xbfc223408f811e))) (q (q (w 0x134204cc46d0336 0x1cc2eb432d8e56 0x6dc34484730dfe 0x91c2db82d1002e) (w 0x3cc219401783ba 0x1ca2198c0a900e7 0x54c086433b82fe 0xe2c1fc8430869b)) (q (w 0xb8611182e086b3 0xb821b2c30d1019 0xf3c1db42e1858e 0xf3c3d7436f8616) (w 0xdce07183bc86e3 0x9ae2c780f704d5 0x17121bcc5330809 0x11c370438d808e))))) (q (q (q (q (w 0x18543a5842e872b 0x4c3ad439b8c56 0xa3411482e28763 0x2f405684ec878b) (w 0x70e15581c28793 0x185437584a50c05 0xf2c37b43e58c56 0xfc605b81da87db)) (q (w 0xde1a080370671 0xf1a00bc0170659 0x1fca07ac0f50646 0x3cc1a643a98752) (w 0x2dc36f84ea869b 0xffe028882487eb 0x210a0edc1db05b9 0x3a438e42dd80ca))) (q (q (w 0xfec14a86c4880b 0x1e8c396440982d6 0xabc3c34417818e 0x10440e18016855f) (w 0x13418e8610802f 0x70e2f4823d0bf2 0x17c429384690175 0x10442fa80b9002e)) (q (w 0x70c2ff817d0bde 0x6142f285e901e6 0x1044339872902a2 0x204a00bc0010bf6) (w 0x168c00b40bb8096 0x8a414786a6802f 0x91404f417d82e6 0x17cc13241c38742)))) (q (q (q (w 0x8f6129827d0522 0x1a72122c3910b29 0x14440a44198c9e 0xf8c3b883bc8863) (w 0x11460b0868c8887 0x138a22ac0e10775 0x11341dd4493815a 0x186412c43bb8f66)) (q (w 0xa5420b42598cfa 0x167c32883ac882f 0x7ec1be444d8ae2 0x25a1bec1dd03e2) (w 0x25e0bd809f06fe 0x14f224bc7650681 0xa5412f44998712 0x16f43b744a38172))) (q (q (w 0xa440b682e28957 0x1156186845485c7 0x131a25bc0d70771 0xee2253c4a7095a) (w 0xd2420f44d38826 0x87404844d5868a 0x1146117845089af 0x392075c00301d5)) (q (w 0x186c21340e587e6 0x3b61d280ec89b7 0x8e611c872b0e29 0xbba26bc38509ad) (w 0xfcc07642ef8496 0x137e125884081db 0x123c301883d0a89 0x1e00380ea89c7))))))) (q (q (q (q (q (q (w 0x5d2075c0bd0925 0x19720bac27703e6 0x1d1c27141f382de 0x180c1e382ff074e) (w 0x1ab42d582f9088e 0x10f42ec85db0b3e 0x9de2338763063a 0xe9c27182ff0019)) (q (w 0xbf41e382f90056 0x9dc23387210c06 0x1ab42ec859f063a 0x10f42ed85ab0aba) (w 0xae36e863c801b 0x94213bc6ad08ba 0x95c00880a104e2 0xc8c1d78561098a))) (q (q (w 0x117c1d2860b07e6 0x18642b884b10c7a 0x9dc2d586ad0bb2 0x116401542578bb6) (w 0x9c412a82508057 0x158426283030142 0xfcc1918447075e 0x117c12b83a50c16)) (q (w 0x12c413b802b0c7a 0x176430c859f0ae2 0x10f42ed85ab0d5a 0xc0c09c80ca8057) (w 0xeb426280a104aa 0xfcc19183af0ac2 0x118c1d2876b0c16 0x176430c85710c7a)))) (q (q (q (w 0x165c2ed85ab0d5a 0x1102065c43d0bbe 0x32c31e83a507e6 0x18642b884b10056) (w 0x113a006c00d0bb2 0x42fd402b849a 0x4e611782e28197 0x1f92126c3cf05b9)) (q (w 0x7c27242518172 0x79c2614255871a 0x1dea12bc28f05b6 0xc12138c609041a) (w 0xf2c20741df83be 0xb7618d849884ef 0x37a171c2fb0899 0xd3c2c640df815a))) (q (q (w 0x81e0c1820685f3 0x19a217ec4a7082d 0xbfe0c1820707be 0xc16399868b0f6d) (w 0x20c21a7c2950c65 0x188c21843ad874a 0x1c1a1efc3a50ffa 0x101c3cb440f8d2e)) (q (w 0xa6c33281d0880f 0x166c1cd429b8346 0x1e4a20bc5030a1a 0x11bc10844318182) (w 0x8041b4848a8423 0xda60bf869e8403 0x1ae2062c3a50189 0x2ea220c2c902ca))))) (q (q (q (q (w 0x191c23f44478a1a 0xb82226c28f0452 0x165c1cd44598d16 0x5f21cdc54d0aa6) (w 0x1924355417d8326 0x11061f984408327 0x130222ec3a70ca9 0xd461fb842706a2)) (q (w 0x16ec04e835f0109 0x12aa11bc1dd046e 0x8e612382ab0472 0x17d2069c0d3099d) (w 0xe74081435f8ac6 0x8ac03d81ee8207 0x167c23d81e9032a 0x65615585f480f7))) (q (q (w 0x18b20f4c00d0c11 0x30432241ef8962 0x4160ad81048457 0x14fa0adc1990945) (w 0xa4c142820d005a 0x1e0c05a80c90d72 0x195425887690412 0xb61f983a501ca)) (q (w 0x2d63c184a50d71 0xce2064c4190945 0xbdc14d4325864a 0xbde1b3848a8537) (w 0x1e62128c04b04a1 0x1c342fa436788de 0xd4019826c8833 0x109e3aa85f48067)))) (q (q (q (w 0x19ba14dc29b0f9d 0xfec2f642cd859a 0x20141bc445f87e6 0x11fe1fb882a88c7) (w 0x97617085b304b9 0x96621582590b25 0xc12249c0c10c51 0x1b241e344998516)) (q (w 0x129e1d48254878f 0xaea255c28f0a61 0x180215dc1990cfa 0xaae13e82ab0ed2) (w 0x14a207c39d081d 0x7fc245405382ba 0xf9c25984da89c7 0x99613285f48967))) (q (q (w 0x10aa26dc3e90f35 0xacc1a744ed8ebe 0x12c436542b38172 0x13d6186833c869f) (w 0x17d2154c2a90be9 0x8fc17644438886 0x1234350423f85e2 0x39e07385f485db)) (q (w 0x17d222ec3e708b9 0x183435140db81b6 0x6760ce85f489f3 0x17d2131c2630be9) (w 0xa9c2fa426784ce 0x38e07185f4854f 0x17d2134c2690be9 0x3a42fa40d781ae)))))) (q (q (q (q (q (w 0x6860d085f481d3 0x17d2151c2a30be9 0x94c0d341a38346 0x6ae12981aa834f) (w 0x17d20d6c2530359 0xad42fa42b7856e 0x13ee32185f4856b 0x17d2285c7170be9)) (q (w 0x1adc2fa45118afe 0x145637685f48a27 0x17d2002c0050be9 0xa842fa451b8c62) (w 0x148e3d385f48543 0x17d2293c7db0be9 0x1f0c2fa45318f9a 0x14e63ff85f48a67))) (q (q (w 0x17d2280c5010be9 0x21442fa453f8cf2 0x156e39a85f48aaf 0x17d20b4c1690be9) (w 0x6942fa455d8f9e 0x157e40085f4834b 0x17d2020c2530081 0x8f42fa400f801e)) (q (w 0x12de25b85f4847b 0x17d21b9c3730be9 0x19c42fa45618ee6 0x1e12980068ac7) (w 0x17d2129c4050be9 0xa6c2fa44058f92 0xd961b285f48537 0x17d211cc2390be9)))) (q (q (q (w 0xaac2fa45658ce6 0x159e38085f48557 0xcfa2b4c6bb0be9 0x60c1ce86690422) (w 0xcfe0c8825e8423 0x134a099c3e10265 0xa0c25543e1879a 0x185428384a68957)) (q (w 0x20fa253c54d0aa2 0x151425387c1078a 0xfe41f4816f0a6e 0x139405b80ce89a7) (w 0xb0c41f852b003e 0x1f041e282e1071a 0x5bc269839b082e 0xa644028744816f))) (q (q (w 0x143420b862b0b36 0xe3617083c50a06 0x952055c0ab019d 0x33e05584a7071a) (w 0x84e31586150425 0x992000c0010c01 0x1c2c249838d8552 0x129e05480010bd2)) (q (w 0x9942f781590555 0x17c2f242ab8ab6 0x48409385870fba 0xaac06385ef02ee) (w 0x164431480a9094e 0x180c2be86150ae2 0xeac21283f307a6 0x31e00083a50652))))) (q (q (q (q (w 0xf4e06388670bf9 0x41e984e70bdd 0x17f40c1841907a7 0x60c20c40c7818e) (w 0x119414d80d8894f 0xe3438540cd819a 0x1614286810b0152 0x3342f880510ffa)) (q (w 0x31c2f480f307a6 0x202c08e40c7874a 0x3660c881ca819b 0xd141a4842106f5) (w 0x167c22582e28323 0x11bc22741cb85f6 0x125a14dc3090906 0x9f413242e388de))) (q (q (w 0xc2606e837085f7 0xd1614a83fb09e1 0x18041a281590859 0xd021a2c5fd0bde) (w 0x2a41a2411b8236 0xc24285834b0816 0xd741c383e30f5e 0x46c1c9839d06de)) (q (w 0xed41e7845508de 0x1204015411b8616 0xa543b4402b883e 0x18042fe85ef02d6) (w 0x102c1ce811b0bd2 0xd741ce83930056 0xf8c237830b0672 0x1ebc00a80708057)))) (q (q (q (w 0xe040818439030a 0x12541ce811b0616 0x5600a87ae80e3 0x1112081c1cd034d) (w 0x13dc24d85d308ee 0x17dc0d384a3039a 0x13541c18071026e 0xcf41938335002a)) (q (w 0xac1f1846f0616 0x63c2f7811b0bd2 0x40c24d40718c02 0x741c1833d026e) (w 0x1ebc24081350eca 0x11bc18580710622 0x11bc18584530056 0xac00387ae8057))) (q (q (w 0x1e18583b70236 0xae1a583930649 0xac3d780d50011 0x1c3ca841b081a) (w 0xb8a038c30b08de 0x1e542068071002a 0x1eba003c30b000e 0x2200ac00701ce)) (q (w 0x1c618580070ac2 0x1c40158399006d 0x11bc00381a50616 0x17a4303850e8057) (w 0x17f42f285f102d6 0x1aa40d185ef0bd2 0xf8c01b83870742 0x243d783b70152)))))))) (q (q (q (q (q (q (q (w 0x540d2802b080e 0x46c18580070ac2 0xbb430e400788de 0x114a00ac4b10c96) (w 0x1322015c30b08de 0x1b642c9861905f6 0xde1f1840d0bde 0x17dc038c1730fa5)) (q (w 0xecc01b841f084e 0xeac194863d07c6 0xde25d83cb0bfa 0xeac19480710c79) (w 0xc2c237844f08ee 0x1c600383cb0bfa 0xfec2f780e70fcd 0xdc1e585fd00e2))) (q (q (w 0x1c14d844f08ee 0x1f4a01bc30b08de 0x109c2f783fb02d6 0x113c23b80370bee) (w 0xca431e846f0616 0x1c1e585fd0756 0x1c61ad8512806f 0x180406ac481089d)) (q (w 0x11bc18580370207 0x11bc18580d4806f 0x3d406f80a481ab 0x83429781a70c2a) (w 0xa1414982470b22 0x5421586b90c96 0x12c40c7815f0ed2 0x26c2f240a58eca)))) (q (q (q (w 0x541c2815102e2 0x2940f8813703f2 0x103420d87650696 0xf8c25884090bde) (w 0xeac194863d08de 0x180401b83cb0bfa 0x56015800701aa 0x17dc145817304b1)) (q (w 0x1804015818f002a 0xca431e83e301aa 0x1c1e585fd0756 0xcc43f34015806e) (w 0x17f431e8173002a 0x17dc01b828b0796 0x40c19480070756 0x17ba015c46f0616))) (q (q (w 0xbac178813f0192 0xca431e87e705a2 0x63c1e585fd0756 0x1c00a877f0c02) (w 0x91c185819f006e 0x121422740078056 0xc2c2378007034e 0x743f34007806e)) (q (w 0x11bc3548015000e 0x1ccc16480c2800f 0xae3898000802b 0x121a01bc4f30001) (w 0x1bcc2fc40a5882a 0x32615680ca8187 0x3561ca84eb04b9 0x17c2081c51f10b5))))) (q (q (q (q (w 0xd5c2fd41378aba 0xa2c0f6413f879a 0x6cc06a4171874a 0x3562aa850d0a52) (w 0x13620a6c08b0299 0x75c2f8419f8e7a 0x69e12385f0834b 0x17920d1c1a30be1)) (q (w 0x147404341b38a02 0x17f422f82aa810f 0x99415481950c02 0x3920e6c4a70a72) (w 0x17bc335860102b2 0x36c05485fd0196 0x73625381cd01c6 0x24202cc0590be1))) (q (q (w 0x9040ef809f06fe 0x24602f817f03ba 0x17c20ebc0dd07c1 0x4d426841d383a6) (w 0x6ce0d9800883bb 0x179a0efc0fd0011 0x17ba0aec15702ba 0x13bc2fd41ed82ae)) (q (w 0x4841e684250c7e 0x155c30080db02a2 0x5840d941f183da 0x3f407d811702a2) (w 0x3bc09f40fd83e2 0x180407e811d024e 0x5440f6855701b6 0x3f40b285fc81fb)))) (q (q (q (w 0x14c42f840fd858a 0x49e23985f0822f 0x209fc6f50001 0x124c00041b385ae) (w 0x396072800083db 0x20f8c3cf08a9 0x3b4000420d8ed6 0x24600180908483)) (q (w 0x8da11ec28b0479 0xb400042198432 0x1c62658070805b 0x17c20cec19d0be1) (w 0x11c42f842338466 0x91e12485f0846f 0x17c211ac2350be1 0x1b42f8406980d2))) (q (q (w 0x1be03785f080db 0x17c2031c0630be1 0x6842f8405d80ba 0x6de0db85f08343) (w 0x17c20dcc1b90be1 0x6ec2f8406780ce 0x7460e885f08377 0x17c20e7c1cf0be1)) (q (w 0x7040df41d583aa 0x6a60e081a8837f 0x1d20d5c1c10355 0x5cc06740758382) (w 0x7060d381d4819f 0x74a124c06f03a9 0x6ec004425980de 0xa6e11b849a84bb)))))) (q (q (q (q (q (w 0xaa600183cf09e9 0x1cda155c7370bf1 0xc404d42d78c2a 0x3440904031813e) (w 0xbb6031878885c7 0x49640881df0249 0x220efc0fb05c5 0x22171c1250066)) (q (w 0x101217dc12500b2 0x1a40c643098342 0x210a0c6c1230242 0x205c092430b80c6) (w 0x20604080908623 0x73a048c2850429 0x207c19042158776 0xfac25e85b9049e))) (q (q (w 0x1a3c1a383af08f6 0x15042a185a70b42 0x97c18083030a76 0x10f423481990d0a) (w 0x1a6a127c001074a 0x6ec0e0425f834e 0x692180c05d024e 0x6e401a81e3033a)) (q (w 0xc0e0ca84ce806b 0x74204cc0990f21 0x1cc41714035806a 0xbb417d42e383be) (w 0xbb61e6818303be 0x16602c80630011 0x18e0fa81fb0349 0x67615a819d04c5)))) (q (q (q (w 0x1bc092c6a50249 0x8420fac3d102f2 0x1bc1e88183081e 0x11f425a41fb824e) (w 0x38400441d983b2 0x84611b81ac81c3 0x1caa15ac2b105dd 0x5dc17442fb836e)) (q (w 0xe2424787b88643 0x1061698040864b 0x1d5a193c293067d 0x193441a42338466) (w 0xc5c12243318712 0x4d2122c5f90bca 0x1dfc11b84810f7e 0xbec1754335834e))) (q (q (w 0xb4443242fb84da 0x1b40e08743036e 0x1b60d381270742 0x70620d840d0695) (w 0x137a082c04b0209 0x7fc018809b09ae 0x166417882d103fa 0x86204dc3a3030a)) (q (w 0x4740e7872b003a 0x1a410b823f05e6 0x17ea00ec1a702fe 0x59c08341fd818e) (w 0x10ca0b3c5e5062e 0x96c16e83430792 0x140c256882883ff 0x17e418b81670566))))) (q (q (q (q (w 0x92c04d42178172 0x85e2f482170433 0x1792159c1a705f5 0x17fc1b3824b04a2) (w 0x15e423b824f0a1a 0x180409f82fd052a 0x17a41d280c1002e 0x14dc1978102827f)) (q (w 0xb7429e84db0bfe 0x40e18e833506b2 0x4ac1a983890d65 0x4ec09e8429025e) (w 0x40c300829507f6 0x2e408380430092 0x17a40af80f30bee 0x107411982a48087))) (q (q (w 0xa6c2ff41038562 0xa4c261847708f6 0x1ce4246847f070e 0x10ac3bd853d0962) (w 0x10c2f781030c02 0x57c07985f7034e 0x1f842fd831d0bd2 0x16b42c885df03da)) (q (w 0x143428b85710c32 0x15f42c086150b06 0x17e42f482ab0b0a 0x1ca403681888087) (w 0x17dc30080cb0206 0x127c246877a80db 0x18ac2cd842f070e 0x17a40af85030a1a)))) (q (q (q (w 0x1b42fb81a7024e 0x17ba081c4250086 0x109403685e90812 0x7e40e1412b8086) (w 0x6942f281ad02f6 0x2f4083803d008a 0x4ac30f83d50016 0x83c1d483c3094a)) (q (w 0x17a40af80f30c6e 0x1b42fb81a7024e 0x1c08185ff084a 0xa4c42441038086) (w 0x12c43bd87390e06 0x16442ef879d100a 0x15f430a85830c32 0x3cc00385ff0206))) (q (q (w 0x10c03685e902be 0x30401d4103884a 0x3cc03681030bf6 0xee02185e9084a) (w 0x3cc195831f0f41 0x169422385e480db 0x11dc1688347056a 0x40e20e87ab055e)) (q (w 0x3d431384790761 0x167c30a81c5068e 0x66428285030cfa 0x127410e829c8257) (w 0x804168824b05de 0x5ec04f809d0106 0xf42f283a10496 0x1804095810d0176))))))) (q (q (q (q (q (q (w 0x37c03685ef0206 0x17ec00385ff0332 0x57c07985f70862 0xec02183290bd2) (w 0x10e16b85028077 0x26c2f780b902ce 0x17f42f480f310ce 0x17dc0d385f90076)) (q (w 0x2a420983bc80db 0x161417a850d0216 0x17ec02887370c2e 0x85c2f785f907be) (w 0xec2fe80170c02 0x17dc2f480f300da 0x27e1d284c680db 0xafc083873b09b9))) (q (q (w 0x138c03182eb007a 0xf2c3e883070916 0x12c404f85fb000e 0x11dc00b860101e6) (w 0x49c24f848d0f32 0x2e40d3806d073a 0x17dc43385ef02a6 0x18e2f4803b0bfa)) (q (w 0x1c33e815b0bfd 0x4fc3d085fb0a0a 0x17f400b86010bd2 0x18c03685f70076) (w 0xc9c0488832813f 0x16142c184f70bbe 0x8ac21b83fd07d6 0x3041d280f30962)))) (q (q (q (w 0x27c2f787f50bf6 0x5c30085e900c6 0x1b42fb803b0bfa 0x52c105808c8077) (w 0x20141bc83db0292 0x7fa031c2dd0326 0x18c145879d100a 0x3ac28e859109fa)) (q (w 0x3c42c28615009a 0x18dc367825b0862 0x17e418e80f30626 0x17a401d85fd02e6) (w 0x8142d987b6809b 0x2b4152855509d6 0x3c42f785850092 0xc4c155825b0c22))) (q (q (w 0x17a401d82c501e6 0xc7402680cb0822 0x52024c5f90c02 0xec024828b058a) (w 0x32c20884348093 0x2e4059803a809b 0xf5a031c5e90bde 0x13ac295883f0922)) (q (w 0x1342022c04509ca 0x32c20e805304fa 0x18c2f4803b0c02 0x17a4162807280a7) (w 0x14e01d80530516 0x166c1e48261101d 0x143420b83230c2a 0x18e08686110a06))))) (q (q (q (q (w 0x71201fc03f0089 0x169407a88050026 0x11a406a85850b36 0x5cc05680c10332) (w 0x161428e814e8027 0xfc02a80f5004a 0xa4031828704fe 0xca400980f30592)) (q (w 0x1c2ff80ad017a 0x12402980c10bf6 0x4e01d85e902e6 0x17ea012c4990c01) (w 0x4c2fe80250a96 0x30405480490076 0x472009c5e900a6 0x16d404e40258b0e))) (q (q (w 0x17941c3806902fe 0xf8c3ee842f065a 0x69c2ea80b50b22 0x17e412f85ef02b2) (w 0x44410a81d48077 0xacc0db81150226 0xafc11f82eb0e56 0xee2fb81a70076)) (q (w 0x694154837d0359 0x69c01d806f024e 0x32c2fb83350026 0xe4418e853c8077) (w 0x1ca419d81510bca 0x152201fc0130bf2 0x13440ee83610726 0x48c068800905ca)))) (q (q (q (w 0xf3c00381f10b0e 0x11600980cb0e52 0x78416781bf04d9 0x2405383b90266) (w 0x19402d81190226 0x5dc06583cf008a 0xfc022c0130e52 0xfe2fb86010076)) (q (w 0x1a742e486150185 0x14e37185ee8093 0x17ba02ac3f308ad 0x16e2fd863b105a) (w 0x18e2f781770d7d 0x20b2024c0130092 0x17bc0bb86a50b0e 0x15437185fb0c76))) (q (q (w 0xfc02483290026 0xafc306403f8bee 0x17943ee82b30b22 0x17dc300825f003a) (w 0x17e4009803f01de 0x19bc03c8094803b 0x7641358271028e 0x186430a862b0c1a)) (q (w 0xfdc2a2846709fe 0x16542cd85930b22 0x1f7425987690662 0x1a42f2839102c6) (w 0x5dc06e811d007a 0x3bc25886e30bde 0xc7400980c70bf6 0xfc2fb85f9003a)))))) (q (q (q (q (q (w 0x3441808008803b 0x32c31d824d0246 0xca407786010002 0x332024c01300de) (w 0x124180805302ee 0x17dc009801d00de 0x165200ec03f01de 0xe44029c31d08d6)) (q (w 0x5442f28055809e 0x17dc30087290676 0x71c0f3823080cb 0x24c2e485210986) (w 0xcc0d780750e0a 0xf6235803d04da 0x7bc0f2800d08f9 0xf415f82d10c12))) (q (q (w 0x139429a800b032e 0x123c24885450a5a 0x3e4258846b0ec6 0x374416811d01ee) (w 0xfec2fd85ef02ee 0x4041f383f707e6 0x742fc85f700ca 0x36009803f01de)) (q (w 0x9b40d7846b0e09 0x17243158609057e 0x194258800d098a 0x742fc80ef0026) (w 0xc3c004400d807e 0xfcc1fd805a807b 0x9b40de803c80b7 0xf6157832d05a2)))) (q (q (q (w 0x167c1a3847701a5 0x4d41c9842b0b26 0x200c0cc803d07c6 0x9341b4882d0bfe) (w 0x4065863b000e 0xca407780130c02 0x20b44018768807b 0xca402d83cf06d2)) (q (w 0xb2036c01301de 0x182403685fb028a 0x16c26285c90c56 0x17dc009803d0962) (w 0xca400e803f01de 0x1224267400d801a 0x69c30082eb05a2 0x204012401d8bee))) (q (q (w 0x1f7406e85e500d2 0x177c06385970bf6 0xc8415f82d10c12 0x7414a85ef02ee) (w 0x9f42fb8013034e 0x17e200ec5f9001a 0xb44174402580ca 0x67a01ec24b0106)) (q (w 0x182201fc2dd059a 0x13fc3158095028e 0x1f742cd8591007e 0x1794027839102c6) (w 0x50c0948077007a 0xfdc2fd80dd0282 0x17e41f183f307ce 0x14a01fc1770962))))) (q (q (q (w 0x14e027839102c6 0x3740a1803d0bca 0x5dc2fc80c70bf6 0x7401282950bde) (w 0x4c2fb800d04fa 0x10fc41b847c80b7 0x130423b82030356 0x1864356859706a2)) (q (w 0x18242ec85db0bbe 0x25c15f82d100be 0x1794125803d05d2 0x17ec0e0836b00a6) (w 0x5dc01f805b018e 0xa5414282930bde 0x4c00e80250962 0x17e4006827d0bee))) (q (q (w 0x9614a8062803b 0x742fb80490075 0x180400e80450c02 0x4c4188401d8bee) (w 0x7201dc3cf03be 0x4c2fb800d004a 0x7640e87c0801b 0x32012c0d101c1)) (q (w 0xa4006403d8162 0x20dc35786928053 0x1644215878d05f2 0x59416483e5064a) (w 0xf4014828b0002 0x14c00d0bf2 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1015893),(2,8412688192242478899252),(3,15369674953),(6,6510084149),(7,139102986289204),(9,1245237),(10,68723839303712),(11,16980385985),(12,972885831676248197),(13,108313439338637),(14,3578997148810740203549),(15,1261030437799796743),(18,117108257235078),(19,14093861960951760691244),(20,13422567477),(21,5704785949),(22,53332018634784),(23,188021991874567),(24,7674638256168252833927),(25,12751806599),(26,70124560519167615516966952),(27,5704687645),(29,117111478550681),(32,864796144500441141),(33,18858188825),(38,139103322226889),(42,436889298781077521),(44,84122438541352),(46,110510113611816),(51,110510113595432),(52,84122371432488),(55,110511187370024),(56,76473118375285377283366964),(61,8458074321168365905515481684746257),(62,126035128835749417312296977),(63,62871559003799854209179781),(67,130868507567723076145782788),(71,62870636662084321626095751),(76,59157582646606715154497033911813873689),(77,123708011577489),(81,68724980236353),(82,139103322087612),(85,17594132406291),(88,53330676457501),(90,436899745550827542),(91,29319882512819431342841881),(93,1261030437330010129),(95,1932097572160348181),(97,22952869910),(98,67075914080281),(99,12952707145),(100,139103321718937),(101,2072788),(103,14647151679426118524953),(107,117107988783156),(108,89464532510094128935411720),(109,86321931657268),(113,117108257234996),(114,53332018462740),(115,117108525670452),(116,117107988668468),(118,68725986992153),(126,4362502177),(130,10330361342607443001361),(132,33551012250551835888664620),(139,125904013918248),(141,125908377215129),(146,7969898751339095335048),(147,15638011944),(154,139103053717710),(155,125906698272808),(156,11806479192864413949969),(166,10551893428619433951249),(174,85772108046369),(180,7084410007501277397044),(184,562996687564972085),(186,12819341489),(190,2535558721303479567159450054754309),(198,554662426678361923099286470696),(200,76170628643448888942133404),(202,139101174472756),(206,139099831173160),(208,90718635196456),(209,125905154768936),(211,12953460776),(212,1026915284114505769),(214,1026915284114505781),(216,27203635166215822616371239),(217,53332018774081),(218,108209708009452894366793734),(219,11745419304),(220,96218475716648),(221,11208286248),(228,217707664891948),(229,1032479775533247784055673954340),(230,12953264180),(231,792724804889280552),(232,1044931881714614312),(233,1044926384022028328),(234,1044931881714384936),(235,123709353599129),(237,122113313990052784485171229),(244,8006449933475213983768),(245,564567459035597412695129890952),(248,117111478493317),(249,563017030140698653),(250,1013420427614298152),(251,1827021),(253,1013420430030217256),(254,14228660297),(259,1013431975439507609),(260,563010433071095840),(262,193520556744736),(264,8596957448203126874152),(265,27717197889),(268,15101075601),(274,1139534414273028249),(282,11879702568),(283,15638241320),(284,139101174374452),(286,689119468102099005),(288,6510256153),(290,60451604111452379344535577),(291,11879456808),(292,8560194570494497988648),(297,125908376657972),(298,119996217958098401793089554),(299,114859759342613973703311405),(300,8560194564996805632040),(301,40134322102279),(302,91819019894824),(305,12617809972),(306,12617678900),(307,11007066164),(308,103365100077108),(312,25636610095),(313,2324523968508660645906),(314,126035017979635242799374362),(315,123709353992393),(317,14611406626778012450845),(332,1585320401255530525),(335,1261117851188928537),(336,117109666586676),(337,139100906020916),(339,106115557072948),(342,1139534415078359193),(347,139100905775156),(348,53331683188758),(349,8458309563629885174702225714749481),(350,762611867660054247989624250388),(352,250083535267882063511752671273),(360,12953575596),(361,12886466733),(362,86441000286792557942456337),(368,1441187618040913952),(369,972894630252380313),(374,1013427027099983912),(379,1135037413527888044),(383,1013430326172065945),(384,110513871708200),(385,139104060186676),(386,68723839303705),(388,959350842195345448),(389,7969952790685863157800),(392,972894628239057032),(395,109960826658825),(408,549492486155345952),(409,257520848017045989606123896840),(417,224306412503116),(422,153933574250504),(423,4612172442924828983328),(426,59152755433121046056936124568792580132),(428,12986944719391476154397),(431,106115557081140),(433,1067478469435760772),(434,990909029499838516),(441,990909029164458036),(442,68725181521945),(443,15680227902597896912910),(455,292768064666492960),(461,176478126465056),(468,22951436307),(470,1531279404348022804),(479,9335065929974743072916),(482,11806208965891655467037),(483,436899746087698454),(494,15385147558010829815834),(498,27716558913),(502,1139534415078727881),(504,19647295278696244109811718),(506,1002816059321899812604786917382),(511,328801260067430425),(512,37782068178760806374227988),(514,117108995465268),(524,12953321524),(531,117110941655092),(538,1013431976714739913),(544,563017030140862529),(545,959374481762787380),(550,37783433323410446352719904),(552,68723839148049),(556,1724914394565255200),(558,563003285842739232),(561,7139715218935013388960226085175324),(570,128108407095337),(574,4021840617514677665836),(597,1842040971433844782),(599,1927607717301207090),(603,990910679572701236),(621,436899193781723158),(624,3481897),(626,218254266122244),(628,1787960941393371154),(629,222652312633348),(630,495449291499225120),(635,3547445),(636,328798511087190048),(637,990910679572750388),(643,3449113),(646,3547417),(648,11611045940),(649,139100905914420),(650,1139529467276009524),(652,3383583),(653,972894630990356532),(654,3547423),(657,1013430876732858420),(658,3449129),(659,959351393092788276),(661,217707194990636),(663,222105241501740),(665,139102986281012),(667,222657145061452),(671,139102516387892),(674,217709342736460),(675,1878068121400131634),(677,1139534415078695060),(682,3547457),(683,139098758258740),(684,1603340847951945796),(687,117110606078004),(689,117110606028852),(690,139102986444852),(691,990910679572586548),(692,990910679572783156),(693,5704491033),(696,3416405),(707,10268893316),(715,3514721),(719,3416421),(723,3383655),(726,3481959),(739,563003285909782560),(746,27716468758),(753,1013398437112283152),(772,25636610110),(773,22951927830),(774,27716558910),(776,315269567779880968),(778,3383639),(780,3416445),(783,4612235513113774497824),(789,3383679),(791,68725651259452),(796,1612349146718314566),(797,119307279958088),(800,119303454654488),(805,549499634189041696),(811,3579082717203525926944),(817,1139529467276009625),(821,84122639433780),(823,3320765255823988736044),(841,25636331582),(854,3449175),(862,208915598639164),(864,3579082717203660242976),(867,9298230997419579539660),(870,38485054660616),(897,499949041762123820),(899,8560302678878136598664),(901,85772108210197),(909,68725651284028),(911,562985691576139808),(915,1139534415280119956),(916,16980123808),(921,25636610113),(935,89464348029139843910148101),(940,549474892828344352),(942,4501298322049729822749),(944,495431697299800096),(945,68726859563081),(947,8412688192242478907524),(948,563003285909766176),(958,1585320400450560032),(959,16980418780),(961,436899746893004822),(963,139102986404013),(965,4612122918172804513814),(967,224851805790212),(984,1139540462392541341),(995,1139534415280120004),(1002,563009333559468064),(1014,15717068780757343856017412),(1016,5679282685921314877181950060199942),(1026,193520556679200),(1029,86321931657350),(1040,217710751858732),(1043,68725986828341),(1055,222105711403052),(1061,14610114072242869878825),(1075,15101075613)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2674835,get4 s2674835 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2674835 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x17bc2fd863b0cc5 0x209c058802d0c02 0xca4006801302ca 0x4bc1ee400d8052) (w 0x4c17681fc8053 0xc52016c00d0bfa 0x1f1c0208237014a 0x940dd826d03aa)) (q (w 0xc440bc830b0246 0x21c2c2403d879a 0x3bc2c380c30016 0xb7c110822d007a) (w 0x544164860d0a9a 0x17bc14481810bca 0x17f41e6831102f2 0xb42fb8013001a))) (q (q (w 0x8440ea400b8bf2 0xb4c38f8221039e 0x940dd826d0bee 0xa240a8830b0246) (w 0xf3418881790bde 0x17dc009800d0bfa 0x147416a403d805a 0x1c7c2f08403045a)) (q (w 0x3bc16487330e36 0xa240058601007a 0x6040bc85e50bde 0xb42fb831102a2) (w 0x342fe83cd0bf2 0x9d4337400b8026 0x89c116851d029a 0x17842ec83ef0806)))) (q (q (q (w 0x1ccc38d84b10e3e 0x17bc14581610592 0x484300812902f2 0x3ec2f28727014e) (w 0x2c02c806901a2 0x4c00685fd079a 0x2e2fc802d0bee 0xe9401680a30bed)) (q (w 0xc7400585fb0002 0xb4c0d6400b8bf2 0x940dd825904da 0x17bc01585fb000e) (w 0x48c0fd85f703ea 0x1bc1e887070032 0x49c00685fd0026 0xac2fd40198016))) (q (q (w 0x17dc00c8587061a 0x7d438385ef03f6 0x2c1e8806f024e 0x2e00685fd0026) (w 0x17e406381710bed 0xdc2fd40198002 0x342fe8013079a 0xb641f2854c804b)) (q (w 0x179414482c9045e 0x5440c181810bee 0x342fe800b0026 0x22c2478376805b) (w 0x10ec261838708fa 0xfbc20186190576 0x7942ec85dd07c6 0xafc16886090c5e))))) (q (q (q (q (w 0x11ac18e802505c6 0xab430084b1052a 0xb400580370bf6 0x342fe85f90bde) (w 0x100c01340258026 0x149435e80d907de 0x153c2a8862b0c32 0x5b409c834f0a9a)) (q (w 0x12c401285f7045e 0x17ec1568601052a 0x342fe8013006e 0x13c2f7802d08d6) (w 0x962f285f90016 0xa54013c1570029 0xdc2fd82ad0c02 0x17dc2fc85ef005a))) (q (q (w 0x342fe80250432 0x642fd40258026 0x86401385f68033 0xde20880ca805b) (w 0xee201ec4510c01 0x4c01280dd079a 0x6600c800d0bfa 0xa2c00c83e30e35)) (q (w 0x17dc0bc80c90c02 0x342fe802510ce 0xf42fb40198026 0xb02012c207009a) (w 0xa2411782c9071e 0x5c00385f70bfe 0x342fe800b0196 0x17942f781550032)))) (q (q (q (w 0x108c01d8190807b 0x11442fb818305fe 0x2c012803d0c02 0x17f4009801907a2) (w 0x17da012c5e5001a 0x894300845110ce 0x2c00985e5004a 0x9600c800d0bfa)) (q (w 0x18042f782950059 0x17f401281810192 0x202a016c013001a 0x161c08f80a9057a) (w 0x95c110822300fe 0x155427b861905b6 0x1ccc16485e10bb2 0xb443385f70516))) (q (q (w 0x60406486010962 0x2c012839f00d6 0x17f4009801907a2 0x118c215400b801a) (w 0x19c02e8008801b 0xfdc1c583328027 0x961ba80008033 0xd6414c877d0a6d)) (q (w 0xadc3d8402d82de 0xb2400e403b8016 0x155c2af85ef04fa 0x76005811b0bf2) (w 0x742fe84110a45 0x73430085f70016 0x2c28a401d8016 0xfe0058426807b)))))) (q (q (q (q (q (w 0x35c11a80350011 0x8dc12985130546 0x2c0d18137022e 0x12e43ac40358c02) (w 0xfd429583f1107e 0x14341e282e1021e 0x2ac13d859b0aaa 0x5cc028825b019e)) (q (w 0x17e4240803b0bde 0x180400e85e9000e 0x1dfa00ec0350bee 0x180400e85fd0822) (w 0x2c2408302803b 0x9a00ec601003a 0xfbc01440358522 0x35c1334029874e))) (q (q (w 0x5d4019403b8016 0x8dc0dd81d103a6 0x9f400a801c8083 0x7342fb80fd0abe) (w 0x2200ec00b0bd2 0x4dc01d82530082 0xffc01dc00b0346 0x1c2fc831d003a)) (q (w 0x10640a886cc8083 0x10c1a640458016 0x1042fb84270bde 0x1c2fc803b00a2) (w 0x15a2003c00b003a 0x20fa00ec00b0826 0x1e3c255875902fa 0x184424885370686)))) (q (q (q (w 0x1d8c198845d0032 0x11ac18e805102e6 0x9cc25740198962 0x2fc147845b058e) (w 0x6cc2e38209015e 0x5cc25880e50ed2 0x2201dc00b074a 0x98a020c05700c2)) (q (w 0x2c13340438016 0x13600582648093 0x9a2027c00b054d 0x2c07340518016) (w 0x15e00580d680a7 0x65202cc00b01d1 0x2c27d405b8016 0x186005866a80bf))) (q (q (w 0x1062031c00b06bd 0x2c28840658016 0x1a6005851280cf 0x12036c00b09d1) (w 0x2c13940058016 0x1ce005851a80df 0x149a03ac00b0541 0x2c29940778016)) (q (w 0x1fe005853e80f3 0x155a040c00b0fd9 0x2c0b440838016 0x3e005800e810f) (w 0xdca046c00b096d 0x2c22140918016 0x25600585628127 0xd9204bc00b0809))))) (q (q (q (q (w 0x2c11c409d8016 0x28e0058564813f 0x38a052c00b01b5 0x2c2b340a78016) (w 0x1c60058070815b 0x682057c00b0399 0x2c07e40b18016 0x2e600585228167)) (q (w 0x67205ec00b0abd 0x2c18440bf8016 0x30606586008017 0x4042f7870b0801) (w 0x302063c3a50182 0x1c2fd40c1800e 0x30407685fc8193 0x29402640cd8192))) (q (q (w 0xac00a85ef04fa 0x30406485e90166 0x3041ba85fa8193 0x17da060c0c9000e) (w 0x3262f480c1015e 0x322068c0af0bd1 0x219c06340cd819a 0x3342fb85fb01e6)) (q (w 0x1e06480c1000e 0x22038c39700e1 0x12202bc05700b2 0x142060c0590162) (w 0x25400480590162 0x17e1e7805e80b3 0x63416484f90c75 0x2c05e858704fa)))) (q (q (q (w 0x17ec03080830166 0x180400085f70bd2 0x25609382488107 0x25415f81e90ecd) (w 0x2c0db823504da 0x97204ac007014e 0x21c13c826d00ee 0x161c04a81e300ea)) (q (w 0x29c00580bd00ce 0x11ec03785468017 0x1e0c05085930922 0x83410487d50b8e) (w 0x17ec1d283f301ca 0x17a4258843d0016 0x1c2fb80b30bfe 0x86c24f400b8106))) (q (q (w 0x1be093800f046a 0x6c12282470061 0xedc18e84670012 0x1bc1ec85f9000a) (w 0x1fc2ff810104da 0x1c05f80cb0182 0x6ec03480588037 0xf8c00d4031836e)) (q (w 0x3cc15c80b5070e 0x404136818b057e 0xc403f85f702e6 0xcdc1de401b8196) (w 0x1740098057011a 0x49c007823503aa 0x16b401181b48027 0xb42c080ff0a3e))))))) (q (q (q (q (q (q (w 0x30c002831d08ce 0xf8c00983d90bf2 0x3bc10985910856 0x17fc080843d0036) (w 0x1fc2f785f702e6 0x180400380cb0062 0xcdc04940058016 0x49c0ea805d0772)) (q (w 0x6e1f18235036e 0xf8c00d83d90771 0x1d4026827d0ed2 0xfcc01d401b80a6) (w 0x7cc2f7801b0bf6 0x1425885f702e6 0x4d2002c00b0202 0x11d42f2809100e2))) (q (q (w 0x1c2fc80bd00aa 0x19c0d4802103e2 0x17a403080b3012e 0x400286010bee) (w 0x9542a2400b800e 0x5cc4028001001a 0x195c161884a801b 0x1a405b82050d82)) (q (w 0x1e1c00dc17304fa 0x2740d4402d819e 0x195a016c007005a 0x5cc114828d016e) (w 0x13b414088208063 0xb41f1803b8d82 0x72401880cf02e6 0x33c00d80510062)))) (q (q (q (w 0x1d8200dc07f0bde 0xa04381852b0446 0x5cc1fc80b707d2 0x72401881730076) (w 0x14c2f780cf0062 0x12e43ae401b8036 0x165c349800c805b 0x154c1cd862b0a0e)) (q (w 0x14ac170854d0aa2 0xc40b980ab005a 0x3606780310392 0x17bc00d83d90079) (w 0x17dc0808601001a 0x42fd80050016 0xc01080928017 0x19c11e81a90ed2))) (q (q (w 0x17a403080b3012e 0x142fb80070756 0x1fc4224400d8016 0x13941e080470952) (w 0xea4217836d031e 0x19bc028852b003e 0x14342cf86ad0b2e 0xf9c13e8283097e)) (q (w 0x17842ec85db0bbe 0xeac30485c70eb2 0x12c40b9844d0c3e 0x7cc2f780530592) (w 0x1c19484b10bfe 0x7e22c82708037 0x7c00d80190bf1 0x1400685f702e6))))) (q (q (q (q (w 0x11042fd40058016 0x2c00285f70962 0x2e03381a8800b 0xbac15f80f30169) (w 0x28c04f815107c6 0x17a4300805b0e52 0x422006c005015e 0x192c1e3826f052e)) (q (w 0x136c3c5861f0b8e 0x3cc258816b07f6 0x3442ff803f0bde 0x360038005001a) (w 0x3406882410bf5 0xe9c1aa4005800a 0x1b40cd874f0a8e 0x17f2006c59f09d6))) (q (q (w 0x1c2ff4005800a 0x6e02b854a8033 0xd8a00fc1a90085 0xefc26680ad00be) (w 0x1c05383cd006e 0x8401a86008043 0x17dc00281d70bde 0x72a010c5e9015e)) (q (w 0x5401780810022 0x17e405983ad0c16 0x176c0fa85710d5a 0xac39985ef0bb2) (w 0x2bc2fb8019000a 0x17ec1d280010bd2 0x119c2fc40018042 0x1401585ef03ea)))) (q (q (q (w 0x17a405785f70032 0x601085fb0002 0x3c00d81b90025 0x140c1fa81da8023) (w 0x1754055825b0a9a 0x442fc80f30592 0x1fc10285ef02ba 0xdc06585f7001e)) (q (w 0x4040028601002e 0x13402985ee8023 0xc14009c27d0522 0x17ea010c0010022) (w 0x442588021018a 0x7dc21a40218002 0x49c25082f70916 0xb60038005073a))) (q (q (w 0xc04016804f00b1 0xc74022402d834e 0x26c01685f9062e 0x69c2f7856b0bf6) (w 0x12ec01085f710ce 0x600280010022 0x1401b80b90195 0x4c01385ee8023)) (q (w 0x2bc2fb800503ae 0x190403581248027 0x72a010c5e90bf2 0x1440c7802108da) (w 0x178c2ec827d014a 0x1ccc00a85e50bde 0x1421284510056 0x2bc2fb80b30032)))))) (q (q (q (q (w 0x18042f480130bf6 0x4600085e90022 0x90c17380ad003d 0x1040474013800e) (w 0xc0c3823b010a 0x10ec0078079011a 0xe7401b83ed0036 0x180414883048007)) (q (w 0x72001c5ef0006 0x1752007c0050796 0x3c00140158592 0x54281829f0796) (w 0x17dc0798101000a 0xc01285fa8007 0x2c02440038bee 0x6c431c400b800e))) (q (q (w 0x1564246847908c2 0xedc01c82f5043e 0x1ec2cf80290b4e 0x11a4282850304da) (w 0x18c08281bd087a 0x2400582eb0152 0x3cc04680ad0026 0x34297400980ca)) (q (w 0x1b1c232807b0a56 0x4b40458089091a 0x12c40a5814f09ba 0x2ac00c80170c02) (w 0x18ac28c850502a2 0xe74254850909c2 0x2c02b802304ee 0x18541e183cb00e6)))) (q (q (q (w 0x6142f280bb0a06 0x15ac2fd80f300ca 0x400188670bde 0x360038011000a) (w 0xb2c01981eb0011 0x2c02b800d057e 0x641ce83cb00e6 0x15ac2fd80170c02)) (q (w 0x11418c88670bde 0x1940c285e50096 0x440008003000a 0x1f404c4007800e) (w 0x12a400385f90636 0x167c01486150786 0x2ec02285050a06 0x17bc0c285e50096))) (q (w 0x5c43380650c02 0x6400280f30006 0x110002 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h44 h58 h59 h64 h91 h92 h120 h122 h123 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u43 := (R (R (R Z4130 u60 60) u107 107) u124 124)
  have u51 := (R (R (R Z4151 u60 60) u115 115) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u63 := (R (R (R Z4166 u60 60) u124 124) u127 127)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have good : Claims4 f s2674835 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1112 85),Z2348,(R (R Z4165 u60 60) u124 124)⟩,⟨Z285,Z1503,(R u120 Z2790 120),Z285⟩,⟨Z565,Z1729,Z3412,Z565⟩,⟨Z821,(R u101 Z1995 101),Z3721,Z821⟩⟩,⟨⟨(R u65 Z71 65),Z1182,Z2380,(R u65 Z71 65)⟩,⟨(R u1 Z408 1),Z1532,(R (R u120 Z2911 120) u128 128),(R u1 Z408 1)⟩,⟨(R Z614 u92 92),(R u51 (R u43 Z1782 43) 51),Z3508,(R Z614 u92 92)⟩,⟨Z923,(R u120 Z2056 120),Z3780,Z923⟩⟩,⟨⟨Z149,Z1222,Z2553,Z149⟩,⟨Z475,(R u15 Z1556 15),(R (R Z3179 u58 58) u64 64),Z475⟩,⟨Z720,Z1870,Z3568,Z720⟩,⟨Z989,(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),Z3854,Z989⟩⟩,⟨⟨Z180,Z1331,(R (R u51 Z2616 51) u59 59),Z180⟩,⟨Z500,(R (R Z1631 u28 28) u64 64),Z3318,Z500⟩,⟨(R u15 Z785 15),(R u101 Z1936 101),Z3661,(R u15 Z785 15)⟩,⟨(R u85 Z1066 85),(R u101 Z2311 101),Z3886,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1142 21),Z2358,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u15 Z308 15),Z1512,(R u120 Z2794 120),(R u15 Z308 15)⟩,⟨(R (R Z588 u28 28) u44 44),Z1750,Z3436,(R (R Z588 u28 28) u44 44)⟩,⟨(R Z825 u79 79),Z2016,Z3735,(R Z825 u79 79)⟩⟩,⟨⟨(R u1 Z99 1),Z1193,(R (R Z2457 u44 44) u47 47),(R u1 Z99 1)⟩,⟨Z459,Z1538,(R u57 Z2926 57),Z459⟩,⟨Z618,Z1818,Z3515,Z618⟩,⟨(R Z932 u81 81),(R u57 (R u43 Z2080 43) 57),Z3786,(R Z932 u81 81)⟩⟩,⟨⟨Z156,(R u120 Z1227 120),(R Z2566 u58 58),Z156⟩,⟨Z479,(R u63 (R u15 Z1563 15) 63),(R (R Z3184 u58 58) u64 64),Z479⟩,⟨(R (R u15 Z746 15) u47 47),(R u101 Z1895 101),Z3602,(R (R u15 Z746 15) u47 47)⟩,⟨(R Z1013 u28 28),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3873,(R Z1013 u28 28)⟩⟩,⟨⟨Z184,(R (R Z1339 u89 89) u122 122),(R u51 Z2651 51),Z184⟩,⟨Z505,(R Z1653 u92 92),Z3323,Z505⟩,⟨Z789,(R u101 Z1941 101),Z3670,Z789⟩,⟨(R u21 Z1081 21),Z2333,(R (R Z3937 u60 60) u124 124),(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1156 85),Z2367,(R u1 Z43 1)⟩,⟨(R (R Z352 u69 69) u79 79),Z1516,(R u63 (R u51 Z2824 51) 63),(R (R Z352 u69 69) u79 79)⟩,⟨Z592,Z1755,Z3446,Z592⟩,⟨Z894,Z2029,Z3758,Z894⟩⟩,⟨⟨(R u65 Z115 65),(R Z1206 u56 56),(R (R Z2461 u44 44) u64 64),(R u65 Z115 65)⟩,⟨Z465,Z1542,(R u63 (R u57 Z3106 57) 63),Z465⟩,⟨(R Z643 u5 5),(R Z1842 u44 44),Z3525,(R Z643 u5 5)⟩,⟨(R u51 Z943 51),(R (R Z2141 u44 44) u58 58),Z3816,(R u51 Z943 51)⟩⟩,⟨⟨Z161,(R (R Z1256 u17 17) u27 27),(R (R Z2589 u113 113) u122 122),Z161⟩,⟨Z489,(R u91 Z1584 91),(R (R (R Z3207 u122 122) u125 125) u128 128),Z489⟩,⟨Z777,(R u37 Z1908 37),Z3616,Z777⟩,⟨(R Z1037 u92 92),Z2267,Z3878,(R Z1037 u92 92)⟩⟩,⟨⟨Z188,(R u21 Z1452 21),(R u120 Z2686 120),Z188⟩,⟨(R u43 Z516 43),(R (R Z1657 u92 92) u128 128),Z3331,(R u43 Z516 43)⟩,⟨Z795,(R u37 Z1962 37),Z3708,Z795⟩,⟨(R u85 Z1103 85),Z2340,(R (R Z4031 u60 60) u124 124),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1169 85),Z2372,(R u65 Z65 65)⟩,⟨Z402,Z1525,(R (R u120 Z2907 120) u128 128),Z402⟩,⟨Z602,Z1765,Z3460,Z602⟩,⟨Z898,(R u120 Z2049 120),Z3763,Z898⟩⟩,⟨⟨(R u65 Z125 65),(R u120 Z1217 120),(R Z2486 u128 128),(R u65 Z125 65)⟩,⟨Z471,Z1546,(R u63 (R u57 Z3118 57) 63),Z471⟩,⟨Z683,Z1865,Z3560,Z683⟩,⟨Z968,(R (R Z2166 u105 105) u122 122),Z3833,Z968⟩⟩,⟨⟨Z175,(R (R Z1310 u28 28) u58 58),(R u51 Z2604 51),Z175⟩,⟨Z496,(R Z1627 u28 28),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),Z496⟩,⟨(R u15 Z781 15),Z1931,Z3641,(R u15 Z781 15)⟩,⟨(R u21 Z1046 21),(R (R Z2274 u107 107) u124 124),Z3882,(R u21 Z1046 21)⟩⟩,⟨⟨Z259,(R u85 Z1481 85),Z2770,Z259⟩,⟨(R u43 (R u15 Z530 15) 43),Z1724,Z3341,(R u43 (R u15 Z530 15) 43)⟩,⟨Z816,(R u101 Z1985 101),Z3715,Z816⟩,⟨(R u85 Z1108 85),Z2344,(R (R Z4111 u60 60) u124 124),(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1128,Z2349,(R u65 Z19 65)⟩,⟨Z287,Z1504,(R u120 Z2791 120),Z287⟩,⟨Z566,Z1732,Z3432,Z566⟩,⟨Z822,(R u101 Z1996 101),Z3722,Z822⟩⟩,⟨⟨Z88,Z1187,(R (R (R Z2434 u79 79) u107 107) u127 127),Z88⟩,⟨(R u65 Z434 65),Z1533,(R u57 Z2923 57),(R u65 Z434 65)⟩,⟨(R Z615 u92 92),(R u51 (R u43 Z1785 43) 51),Z3509,(R Z615 u92 92)⟩,⟨Z924,(R u120 Z2057 120),Z3782,Z924⟩⟩,⟨⟨Z150,(R u120 Z1223 120),(R Z2562 u58 58),Z150⟩,⟨Z476,(R u63 Z1557 63),(R (R Z3180 u58 58) u64 64),Z476⟩,⟨Z723,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3569,Z723⟩,⟨Z992,(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59),Z3861,Z992⟩⟩,⟨⟨Z181,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R u51 Z2618 51) u59 59),Z181⟩,⟨Z501,(R (R Z1632 u28 28) u64 64),Z3319,Z501⟩,⟨(R u15 Z786 15),(R u101 Z1937 101),Z3665,(R u15 Z786 15)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2329,Z3896,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1143 21),Z2361,Z35⟩,⟨(R u15 Z309 15),Z1513,(R Z2804 u117 117),(R u15 Z309 15)⟩,⟨(R (R Z589 u28 28) u44 44),Z1752,Z3437,(R (R Z589 u28 28) u44 44)⟩,⟨(R Z826 u79 79),Z2022,Z3742,(R Z826 u79 79)⟩⟩,⟨⟨(R u1 Z102 1),Z1194,(R (R (R Z2458 u44 44) u47 47) u64 64),(R u1 Z102 1)⟩,⟨Z460,Z1539,(R u57 Z2927 57),Z460⟩,⟨(R u15 Z619 15),Z1825,Z3521,(R u15 Z619 15)⟩,⟨(R Z933 u81 81),Z2117,Z3787,(R Z933 u81 81)⟩⟩,⟨⟨Z158,(R u120 Z1228 120),(R Z2567 u58 58),Z158⟩,⟨Z480,(R u63 (R u15 Z1569 15) 63),Z3204,Z480⟩,⟨(R (R u15 Z747 15) u47 47),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3613,(R (R u15 Z747 15) u47 47)⟩,⟨(R Z1015 u28 28),Z2260,Z3874,(R Z1015 u28 28)⟩⟩,⟨⟨Z185,(R (R Z1340 u92 92) u122 122),(R u51 Z2657 51),Z185⟩,⟨Z506,(R (R Z1654 u92 92) u128 128),Z3325,Z506⟩,⟨Z790,Z1958,Z3672,Z790⟩,⟨(R u21 Z1083 21),Z2335,Z3944,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1157 85),Z2368,(R u1 Z44 1)⟩,⟨Z353,Z1518,(R u120 Z2842 120),Z353⟩,⟨Z596,(R Z1760 u97 97),Z3449,Z596⟩,⟨Z895,(R u120 Z2043 120),Z3759,Z895⟩⟩,⟨⟨(R u65 Z116 65),Z1213,Z2474,(R u65 Z116 65)⟩,⟨Z466,Z1543,(R u57 Z3111 57),Z466⟩,⟨(R (R Z668 u69 69) u79 79),(R Z1843 u44 44),Z3528,(R (R Z668 u69 69) u79 79)⟩,⟨(R u51 Z946 51),Z2156,Z3817,(R u51 Z946 51)⟩⟩,⟨⟨Z163,Z1288,(R (R Z2591 u113 113) u122 122),Z163⟩,⟨Z491,(R (R Z1603 u79 79) u127 127),(R (R Z3209 u122 122) u125 125),Z491⟩,⟨(R u15 Z778 15),(R u37 Z1909 37),Z3618,(R u15 Z778 15)⟩,⟨(R Z1039 u92 92),(R (R Z2270 u107 107) u124 124),Z3879,(R Z1039 u92 92)⟩⟩,⟨⟨Z189,(R u21 Z1458 21),(R u120 Z2692 120),Z189⟩,⟨(R u43 (R u15 Z519 15) 43),(R (R Z1658 u92 92) u128 128),Z3333,(R u43 (R u15 Z519 15) 43)⟩,⟨Z796,(R u37 Z1970 37),Z3710,Z796⟩,⟨(R u85 Z1104 85),Z2341,Z4039,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u85 Z1170 85),Z2373,(R u65 Z68 65)⟩,⟨Z403,Z1527,(R u120 Z2908 120),Z403⟩,⟨Z604,(R u43 Z1770 43),Z3463,Z604⟩,⟨Z899,(R u120 Z2051 120),Z3764,Z899⟩⟩,⟨⟨(R u65 Z129 65),(R u120 Z1218 120),(R Z2487 u128 128),(R u65 Z129 65)⟩,⟨Z472,Z1547,Z3158,Z472⟩,⟨Z694,Z1866,Z3563,Z694⟩,⟨(R u91 Z970 91),(R (R Z2167 u105 105) u122 122),Z3835,(R u91 Z970 91)⟩⟩,⟨⟨Z176,(R (R Z1311 u28 28) u58 58),(R u51 Z2606 51),Z176⟩,⟨Z497,(R (R Z1628 u28 28) u64 64),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64),Z497⟩,⟨(R u15 Z782 15),(R u101 Z1932 101),Z3652,(R u15 Z782 15)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z2285 37),Z3883,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z261,(R (R Z1496 u89 89) u125 125),Z2771,Z261⟩,⟨(R u91 Z541 91),Z1726,Z3351,(R u91 Z541 91)⟩,⟨Z817,(R u101 Z1986 101),Z3716,Z817⟩,⟨(R u85 Z1109 85),Z2345,(R (R Z4121 u60 60) u124 124),(R u85 Z1109 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1129,Z2354,(R u65 Z21 65)⟩,⟨(R Z298 u69 69),Z1507,(R u120 Z2792 120),(R Z298 u69 69)⟩,⟨(R Z586 u28 28),(R Z1734 u33 33),Z3433,(R Z586 u28 28)⟩,⟨Z823,(R u101 Z2000 101),Z3724,Z823⟩⟩,⟨⟨(R u1 Z89 1),Z1188,Z2435,(R u1 Z89 1)⟩,⟨(R u65 Z437 65),Z1536,(R u57 Z2924 57),(R u65 Z437 65)⟩,⟨(R Z616 u92 92),Z1798,Z3510,(R Z616 u92 92)⟩,⟨Z929,(R u57 (R u43 Z2067 43) 57),Z3783,Z929⟩⟩,⟨⟨Z152,(R u120 Z1224 120),(R Z2563 u58 58),Z152⟩,⟨Z477,(R u15 Z1561 15),(R (R Z3181 u58 58) u64 64),Z477⟩,⟨(R u15 Z730 15),(R u101 Z1889 101),Z3570,(R u15 Z730 15)⟩,⟨(R Z1011 u28 28),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3866,(R Z1011 u28 28)⟩⟩,⟨⟨Z182,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2647,Z182⟩,⟨Z502,Z1635,Z3321,Z502⟩,⟨(R u15 Z787 15),(R u101 Z1938 101),Z3666,(R u15 Z787 15)⟩,⟨Z1076,Z2330,(R (R Z3915 u60 60) u124 124),Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1144 21),Z2362,(R u1 Z38 1)⟩,⟨(R Z323 u5 5),Z1514,Z2806,(R Z323 u5 5)⟩,⟨(R (R Z590 u28 28) u44 44),Z1753,Z3439,(R (R Z590 u28 28) u44 44)⟩,⟨(R Z827 u79 79),Z2024,Z3746,(R Z827 u79 79)⟩⟩,⟨⟨(R u1 Z103 1),Z1196,(R (R Z2459 u47 47) u64 64),(R u1 Z103 1)⟩,⟨Z462,Z1540,(R u57 Z2928 57),Z462⟩,⟨(R u15 Z621 15),Z1831,Z3522,(R u15 Z621 15)⟩,⟨(R Z934 u81 81),(R (R Z2138 u44 44) u58 58),Z3789,(R Z934 u81 81)⟩⟩,⟨⟨Z159,(R u57 Z1242 57),Z2583,Z159⟩,⟨Z486,(R u63 (R u15 Z1573 15) 63),(R (R (R Z3205 u122 122) u125 125) u128 128),Z486⟩,⟨(R (R u15 Z748 15) u47 47),Z1905,Z3614,(R (R u15 Z748 15) u47 47)⟩,⟨Z1027,Z2262,Z3875,Z1027⟩⟩,⟨⟨Z186,(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2663,Z186⟩,⟨Z507,(R (R Z1655 u92 92) u128 128),Z3327,Z507⟩,⟨Z791,(R u37 Z1959 37),Z3684,Z791⟩,⟨(R u21 Z1085 21),Z2336,Z3950,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1159 85),Z2369,(R u65 Z63 65)⟩,⟨Z375,Z1519,(R (R (R Z2858 u115 115) u117 117) u127 127),Z375⟩,⟨Z598,(R Z1761 u97 97),Z3451,Z598⟩,⟨Z896,(R u120 Z2045 120),Z3760,Z896⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1215 120),(R Z2482 u128 128),(R u65 Z117 65)⟩,⟨Z469,Z1544,(R u57 Z3112 57),Z469⟩,⟨Z671,Z1851,Z3545,Z671⟩,⟨(R (R Z957 u17 17) u27 27),Z2161,Z3823,(R (R Z957 u17 17) u27 27)⟩⟩,⟨⟨Z164,Z1294,(R (R Z2592 u113 113) u122 122),Z164⟩,⟨Z492,Z1606,(R (R Z3210 u122 122) u128 128),Z492⟩,⟨(R u15 Z779 15),(R u37 Z1911 37),Z3619,(R u15 Z779 15)⟩,⟨(R Z1040 u92 92),(R (R Z2272 u107 107) u124 124),Z3880,(R Z1040 u92 92)⟩⟩,⟨⟨Z190,Z1470,(R (R Z2697 u115 115) u124 124),Z190⟩,⟨(R u43 Z521 43),Z1712,Z3337,(R u43 Z521 43)⟩,⟨Z814,(R u37 Z1974 37),Z3712,Z814⟩,⟨(R u85 Z1106 85),Z2342,(R (R Z4047 u60 60) u124 124),(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u85 Z1171 85),Z2374,(R u65 Z69 65)⟩,⟨Z404,Z1529,(R (R u120 Z2909 120) u128 128),Z404⟩,⟨(R Z612 u92 92),(R u51 (R u43 Z1773 43) 51),Z3467,(R Z612 u92 92)⟩,⟨Z920,(R u120 Z2054 120),Z3775,Z920⟩⟩,⟨⟨Z141,Z1219,(R u57 (R u51 Z2490 51) 57),Z141⟩,⟨Z473,Z1550,Z3166,Z473⟩,⟨Z697,Z1868,Z3564,Z697⟩,⟨(R u91 Z979 91),(R (R Z2168 u105 105) u122 122),Z3837,(R u91 Z979 91)⟩⟩,⟨⟨Z177,(R (R Z1312 u28 28) u58 58),(R u51 Z2613 51),Z177⟩,⟨Z498,(R (R Z1629 u28 28) u64 64),(R u63 (R (R Z3237 u47 47) u59 59) 63),Z498⟩,⟨(R u15 Z783 15),(R u101 Z1933 101),Z3654,(R u15 Z783 15)⟩,⟨(R u85 Z1060 85),(R Z2299 u47 47),Z3884,(R u85 Z1060 85)⟩⟩,⟨⟨Z262,Z1500,(R (R Z2776 u53 53) u56 56),Z262⟩,⟨(R u91 Z546 91),Z1727,Z3384,(R u91 Z546 91)⟩,⟨Z819,(R u101 Z1987 101),Z3718,Z819⟩,⟨(R u85 Z1110 85),Z2346,(R (R Z4138 u60 60) u124 124),(R u85 Z1110 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u21 Z1130 21),Z2356,(R u65 Z25 65)⟩,⟨(R u15 Z305 15),Z1511,(R u120 Z2793 120),(R u15 Z305 15)⟩,⟨(R Z587 u44 44),Z1749,Z3434,(R Z587 u44 44)⟩,⟨(R Z824 u79 79),Z2011,Z3733,(R Z824 u79 79)⟩⟩,⟨⟨(R u1 Z92 1),Z1190,(R (R (R Z2456 u44 44) u47 47) u64 64),(R u1 Z92 1)⟩,⟨(R (R Z455 u89 89) u105 105),Z1537,(R u57 Z2925 57),(R (R Z455 u89 89) u105 105)⟩,⟨(R Z617 u92 92),(R (R (R Z1817 u97 97) u107 107) u115 115),Z3512,(R Z617 u92 92)⟩,⟨(R Z930 u81 81),(R u57 (R u43 Z2076 43) 57),Z3784,(R Z930 u81 81)⟩⟩,⟨⟨Z155,(R u120 Z1226 120),(R Z2565 u58 58),Z155⟩,⟨Z478,(R u63 Z1562 63),(R Z3183 u58 58),Z478⟩,⟨(R u15 Z741 15),(R u101 Z1891 101),Z3591,(R u15 Z741 15)⟩,⟨Z1012,(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59),Z3868,Z1012⟩⟩,⟨⟨Z183,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u51 Z2650 51),Z183⟩,⟨Z504,Z1646,Z3322,Z504⟩,⟨Z788,(R u101 Z1939 101),Z3668,Z788⟩,⟨(R u21 Z1080 21),Z2332,Z3918,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1145 21),Z2366,(R u1 Z39 1)⟩,⟨Z332,Z1515,(R u63 (R u51 Z2823 51) 63),Z332⟩,⟨(R (R Z591 u28 28) u44 44),Z1754,Z3445,(R (R Z591 u28 28) u44 44)⟩,⟨Z883,Z2026,Z3756,Z883⟩⟩,⟨⟨(R u1 Z104 1),Z1199,(R (R (R Z2460 u44 44) u47 47) u64 64),(R u1 Z104 1)⟩,⟨Z463,Z1541,(R (R (R u57 Z2929 57) u58 58) u59 59),Z463⟩,⟨(R u15 Z622 15),Z1837,Z3524,(R u15 Z622 15)⟩,⟨Z936,(R (R Z2140 u44 44) u58 58),Z3810,Z936⟩⟩,⟨⟨Z160,(R u57 Z1245 57),(R (R Z2588 u113 113) u122 122),Z160⟩,⟨Z488,(R u91 Z1580 91),(R (R (R Z3206 u122 122) u125 125) u128 128),Z488⟩,⟨(R (R u15 Z749 15) u47 47),(R u37 Z1907 37),Z3615,(R (R u15 Z749 15) u47 47)⟩,⟨(R Z1036 u92 92),Z2264,Z3876,(R Z1036 u92 92)⟩⟩,⟨⟨Z187,(R u21 Z1449 21),(R u120 Z2685 120),Z187⟩,⟨Z512,(R Z1656 u128 128),Z3328,Z512⟩,⟨Z793,(R u37 Z1961 37),Z3707,Z793⟩,⟨Z1102,Z2339,(R (R Z3958 u60 60) u124 124),Z1102⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1166 85),Z2371,(R u65 Z64 65)⟩,⟨Z400,Z1520,(R (R u120 Z2906 120) u128 128),Z400⟩,⟨Z600,(R Z1763 u97 97),Z3458,Z600⟩,⟨Z897,(R u120 Z2047 120),Z3762,Z897⟩⟩,⟨⟨(R u65 Z118 65),Z1216,(R Z2484 u128 128),(R u65 Z118 65)⟩,⟨Z470,Z1545,(R u63 (R u57 Z3117 57) 63),Z470⟩,⟨Z678,Z1859,Z3557,Z678⟩,⟨(R u91 Z967 91),(R (R Z2164 u105 105) u122 122),Z3830,(R u91 Z967 91)⟩⟩,⟨⟨Z174,Z1305,(R Z2593 u122 122),Z174⟩,⟨Z495,Z1609,(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),Z495⟩,⟨(R u15 Z780 15),(R u37 Z1913 37),Z3620,(R u15 Z780 15)⟩,⟨(R Z1041 u92 92),(R (R Z2273 u107 107) u124 124),Z3881,(R Z1041 u92 92)⟩⟩,⟨⟨Z247,(R u85 Z1475 85),Z2753,Z247⟩,⟨(R u43 (R u15 Z525 15) 43),Z1723,Z3339,(R u43 (R u15 Z525 15) 43)⟩,⟨Z815,(R Z1983 u47 47),Z3713,Z815⟩,⟨(R u85 Z1107 85),Z2343,(R (R Z4076 u60 60) u124 124),(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1180,Z2379,(R u65 Z70 65)⟩,⟨Z405,Z1530,(R (R u120 Z2910 120) u128 128),Z405⟩,⟨Z613,(R u43 Z1774 43),Z3505,Z613⟩,⟨Z922,Z2055,Z3776,Z922⟩⟩,⟨⟨Z146,(R u120 Z1221 120),Z2541,Z146⟩,⟨Z474,Z1553,Z3178,Z474⟩,⟨Z709,Z1869,Z3566,Z709⟩,⟨(R (R Z985 u81 81) u115 115),(R Z2169 u122 122),Z3840,(R (R Z985 u81 81) u115 115)⟩⟩,⟨⟨Z178,(R (R Z1314 u28 28) u58 58),(R (R u51 Z2615 51) u59 59),Z178⟩,⟨Z499,(R Z1630 u64 64),Z3317,Z499⟩,⟨(R u15 Z784 15),(R u101 Z1935 101),Z3656,(R u15 Z784 15)⟩,⟨(R u85 Z1062 85),(R u101 Z2304 101),Z3885,(R u85 Z1062 85)⟩⟩,⟨⟨Z284,Z1501,(R (R Z2777 u53 53) u56 56),Z284⟩,⟨(R (R Z560 u79 79) u107 107),Z1728,Z3399,(R (R Z560 u79 79) u107 107)⟩,⟨Z820,(R u101 Z1988 101),Z3719,Z820⟩,⟨(R u85 Z1111 85),Z2347,(R (R Z4145 u60 60) u124 124),(R u85 Z1111 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
