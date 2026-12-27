import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2696908 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125357748158536) (lf 57349) (lf 57349)) (lf 3154436111) (lf 1695823) (lf 1957999)) (node (lf 1187857) (lf 3557072917) (lf 51132995510293) (lf 1728691)) (node (lf 1946378261) (lf 69823350956079) (lf 15101305045) (lf 3293467)) (node (lf 30239321546759) (lf 56630687948871) (lf 15436906723) (lf 3252619))) (node (node (node (lf 10000343173) (lf 131956831289446) (lf 10000343173) (lf 10000343173)) (lf 26941189333009) (lf 16040714439) (lf 132507191861423)) (node (lf 10403094675) (lf 105015777091751) (lf 51682885648454) (lf 8523833403)) (node (lf 6375612439) (lf 140200551833775) (lf 69825498701903) (lf 3309867)) (node (lf 127005875298439) (lf 1035941177416278150) (lf 61029808365639) (lf 1835104))) (node (node (lf 11208302727) (lf 106114751783081) (lf 101553901283135817486237712) (lf 62129789599792)) (node (lf 10182981046450943836164) (lf 105565532897448) (lf 119311374647496) (lf 69827176546398)) (node (lf 106113677893777) (lf 106115624206496) (lf 140202699579599) (lf 3342661)) (node (lf 8560118009301034123428) (lf 119310502109321) (lf 132506789404901) (lf 98967321215016))) (node (node (lf 110510650499205) (lf 3691421747) (lf 1728595) (lf 1007715)) (node (lf 3691175943) (lf 4362559517) (lf 16846119067) (lf 3195139)) (node (lf 10773348927599370608644) (lf 125908377215173) (lf 123710025212121) (lf 3244381)) (node (lf 7315267629) (lf 5436448837) (lf 62129722662989) (lf 109963377180726)))) (node (node (node (node (lf 1106053) (lf 117661971955796) (lf 1106053) (lf 1106053)) (lf 4058562945784431820814) (lf 5436465167) (lf 69826572574799)) (node (lf 2951695242168969052172) (lf 101167217918100) (lf 522468140014665748) (lf 958517)) (node (lf 51129505521685) (lf 8523341883) (lf 14832804045) (lf 3227941)) (node (lf 56628540137479) (lf 12027736550504854511622) (lf 522476937181675556) (lf 3309947))) (node (node (lf 11074117765) (lf 35737416605737) (lf 8781650092566125265038) (lf 1144046262788341966)) (node (lf 14161207443) (lf 7010591510958326464662) (lf 122609976533143) (lf 2056411)) (node (lf 423372451980984334) (lf 1581121) (lf 6376087639) (lf 3244337)) (node (lf 1384489) (lf 40136939708425) (lf 60480052543526) (lf 2080894))) (node (node (lf 11208417415) (lf 106114751766697) (lf 114912858284177) (lf 132507192107185)) (node (lf 99516339626117) (lf 483379) (lf 6376104027) (lf 140204578824415)) (node (lf 105563922071696) (lf 46734412161093) (lf 1144037465621446862) (lf 3293511)) (node (lf 8560118009301034107016) (lf 8560262138234951729288) (lf 132506789404841) (lf 123156577386536))) (node (node (lf 9887797121271134789636) (lf 3691405331) (lf 6107619411) (lf 811059)) (node (lf 118209782145171) (lf 4362444829) (lf 53332555816989) (lf 3293443)) (node (lf 99517145063557) (lf 125907840311429) (lf 123709890961569) (lf 3162467)) (node (lf 11879686309) (lf 7315497029) (lf 1639370194458083372) (lf 131953610063926)))) (node (node (node (node (lf 1089541) (lf 131955757547606) (lf 1089541) (lf 1089541)) (lf 12819226791) (lf 7449862223) (lf 13503521126143398363182)) (node (lf 7674638256168252850312) (lf 1499191) (lf 990910679573217476) (lf 17114783975)) (node (lf 6241361941) (lf 8523341871) (lf 8265136760400524181660) (lf 3211559)) (node (lf 100617059377319) (lf 127008023060679) (lf 130307766132901) (lf 1277980))) (node (node (lf 13221798021) (lf 62126769446957) (lf 62128917192783) (lf 1974385)) (node (lf 29139004465171) (lf 9076653869361651826838) (lf 9076770979996205891734) (lf 16846119099)) (node (lf 4362346513) (lf 4362477601) (lf 8523604055) (lf 3277117)) (node (lf 26391030841380) (lf 40136872591368) (lf 128108608413863) (lf 109961632350236))) (node (node (lf 22541129293831) (lf 132504104607917) (lf 132505178579145) (lf 1085498367919587504)) (node (lf 810733704834072708) (lf 8254906427) (lf 6376087635) (lf 1148555360443678942)) (node (lf 55528357437477) (lf 55530236715013) (lf 53332690051105) (lf 3244363)) (node (lf 163831125229612) (lf 745549) (lf 128108474212521) (lf 105565196386356))) (node (node (lf 774704907479523460) (lf 12148170899) (lf 14295916691) (lf 2023651)) (node (lf 1946378259) (lf 1564735) (lf 53332555702301) (lf 3211529)) (node (lf 125906229436549) (lf 1026937276964839556) (lf 1013431976714764448) (lf 3244397)) (node (lf 15906218125) (lf 14832771277) (lf 16175177933) (lf 117660629778496)))) (node (node (node (node (lf 2483200005) (lf 139653010145376) (lf 2483200005) (lf 2483200005)) (lf 16040452239) (lf 14966989007) (lf 132507192058063)) (node (lf 3422740499) (lf 34088551858198) (lf 990910679573102740) (lf 16577781943)) (node (lf 990878240020267148) (lf 106115691372719) (lf 6510338139) (lf 3162411)) (node (lf 127005875314855) (lf 118211393151111) (lf 1044961022799544484) (lf 1572928))) (node (node (lf 2617434119) (lf 62126769446929) (lf 62128917192777) (lf 62129722499121)) (node (lf 46731190509573) (lf 106115288719529) (lf 119311441764553) (lf 2048220)) (node (lf 53328528777233) (lf 106115288670369) (lf 123710025162959) (lf 3178821)) (node (lf 101716705222821) (lf 119311039013063) (lf 8781695141208057757862) (lf 125354795368476))) (node (node (lf 9740061023700435124228) (lf 132504104607889) (lf 123709085524113) (lf 1085497268139327664)) (node (lf 1237015) (lf 12550824091) (lf 16846135515) (lf 1148553160883421374)) (node (lf 55528894341157) (lf 11953868503918762827780) (lf 436900847076114464) (lf 3178833)) (node (lf 12483674284) (lf 1794253) (lf 1049465172316979368) (lf 126455917625396))) (node (node (lf 9961593105863934074886) (lf 1482805) (lf 981902380739747986) (lf 2056403)) (node (lf 119857237680274) (lf 35738356211759) (lf 15101305051) (lf 3293455)) (node (lf 1368103) (lf 43435608825863) (lf 1859683) (lf 3244399)) (node (lf 4228259887) (lf 13758931085) (lf 15906676909) (lf 131954281152576))))) (node (node (node (node (node (lf 155653) (lf 126457259802696) (lf 155653) (lf 155653)) (lf 7449468967) (lf 5436465223) (lf 69826572574823)) (node (lf 26939175854089) (lf 522446697188851732) (lf 522468140014780484) (lf 1126035161941164210)) (node (lf 51129237069845) (lf 8523358271) (lf 123709890928797) (lf 3244321)) (node (lf 56628540153895) (lf 56630687883271) (lf 1876069) (lf 3187075))) (node (node (node (lf 11074084997) (lf 139653412798566) (lf 11074084997) (lf 11074084997)) (lf 62125695688745) (lf 16040845519) (lf 140203773452495)) (node (lf 12013707411) (lf 105015777091735) (lf 51682885648406) (lf 8255135803)) (node (lf 6375858209) (lf 864796144299327662) (lf 6510338127) (lf 3326251)) (node (lf 819750800968704134) (lf 1035945575865442438) (lf 56631493189671) (lf 1867876))) (node (node (lf 13355786375) (lf 132503030849705) (lf 101553901350691461298487312) (lf 62129655382064)) (node (lf 99516339626131) (lf 105565532881064) (lf 123159866687688) (lf 69827176546366)) (node (lf 123705863938193) (lf 869299194036617376) (lf 1008928926708973774) (lf 3162439)) (node (lf 8560081976655523119240) (lf 8560262142083443769540) (lf 128108608659657) (lf 100066832859176))) (node (node (lf 110512261111941) (lf 3959857203) (lf 5839167571) (lf 1007699)) (node (lf 5838659591) (lf 3959857181) (lf 9224371956933029675162) (lf 3227907)) (node (lf 99517413531813) (lf 117111478853765) (lf 123710025212065) (lf 3277149)) (node (lf 368677) (lf 6241787981) (lf 62129722662957) (lf 117659958689846)))) (node (node (node (node (lf 1204357) (lf 126458065109076) (lf 1204357) (lf 1204357)) (lf 11879702695) (lf 6375989319) (lf 69826572574767)) (node (lf 6493974569610265067656) (lf 828761849185206420) (lf 117112149942421) (lf 7852564565)) (node (lf 2214830093) (lf 4228309039) (lf 121510330736797) (lf 3309861)) (node (lf 10846928735012546469894) (lf 118211393167559) (lf 522473088689405988) (lf 3342715))) (node (node (lf 13221601413) (lf 26941055115281) (lf 1712209) (lf 1080995317645164718)) (node (lf 14161240211) (lf 9076653869361651925158) (lf 9076798002144061571270) (lf 2056379)) (node (lf 1318945) (lf 4362592305) (lf 8523604059) (lf 3309875)) (node (lf 26940786663461) (lf 44535120453641) (lf 56631426072614) (lf 92369446043676))) (node (node (lf 13355901063) (lf 97318390276241) (lf 132506252353743) (lf 132507057856689)) (node (lf 117108525670533) (lf 483355) (lf 6241869907) (lf 140204578824383)) (node (lf 123156108116112) (lf 55530505183301) (lf 1144036915530088654) (lf 3342663)) (node (lf 385069) (lf 8560262142083443769480) (lf 128108608430249) (lf 126455112319016))) (node (node (lf 86321394720901) (lf 11289668611578937106450) (lf 5839151123) (lf 679987)) (node (lf 118209782145159) (lf 3557138461) (lf 51133398294557) (lf 3326211)) (node (lf 125906229469349) (lf 125908377182341) (lf 123709890896033) (lf 3309923)) (node (lf 15906250925) (lf 7315628109) (lf 16175177957) (lf 139650191573046)))) (node (node (node (node (lf 1409359877) (lf 139652339056726) (lf 1409359877) (lf 1409359877)) (lf 11745419407) (lf 7449731087) (lf 13503584177088541343790)) (node (lf 7674638256168252833928) (lf 30239992635415) (lf 990910679573217428) (lf 17114783959)) (node (lf 121506840682651) (lf 96114251527134608856891438) (lf 1826911) (lf 3227943)) (node (lf 96218610196615) (lf 118210990497927) (lf 130307497435301) (lf 1376296))) (node (node (lf 1543577607) (lf 35737416572945) (lf 53331750395977) (lf 62129856946257)) (node (lf 46731190509587) (lf 9076653868811560468630) (lf 9076798002144061472918) (lf 16846266589)) (node (lf 6509830161) (lf 35738289045536) (lf 8523604047) (lf 3326269)) (node (lf 22542538801160) (lf 43985364631560) (lf 131407143297191) (lf 116558702215196))) (node (node (lf 40134925950983) (lf 106114751733905) (lf 114912724066449) (lf 8892402629997261095088)) (node (lf 954848892909928580) (lf 8254873627) (lf 8255135771) (lf 1148555360443678910)) (node (lf 29139809902597) (lf 55531042086981) (lf 53332689952801) (lf 3260747)) (node (lf 1433773) (lf 745551) (lf 132506789159081) (lf 109963242962996))) (node (node (lf 918828891648401540) (lf 12550856883) (lf 14698602707) (lf 2023635)) (node (lf 6107144219) (lf 35738356244535) (lf 51132995575837) (lf 3326217)) (node (lf 810742502202318980) (lf 1630279) (lf 1013431976714698912) (lf 3309933)) (node (lf 1062946280693858444) (lf 15906513101) (lf 16175177901) (lf 123158187999296)))) (node (node (node (node (lf 4630683653) (lf 126459138850916) (lf 4630683653) (lf 4630683653)) (lf 8781505959783715618958) (lf 16040730831) (lf 132507192058031)) (node (lf 5570224147) (lf 30239925518358) (lf 1761367) (lf 16577650871)) (node (lf 990879889489035404) (lf 140200686117047) (lf 53332690001999) (lf 3195179)) (node (lf 127004935774343) (lf 127007486173319) (lf 1062975421309026468) (lf 1638472))) (node (node (lf 4764917767) (lf 91880723694654925561987088) (lf 53331750363153) (lf 62129789829200)) (node (lf 46732801187861) (lf 106115288703145) (lf 123709622509769) (lf 16779149532)) (node (lf 53330676293661) (lf 869299194036617376) (lf 140202833862871) (lf 3227973)) (node (lf 101716168319113) (lf 119310502125705) (lf 9076843046387410583718) (lf 126454307012636))) (node (node (lf 9740205138888510980100) (lf 8855301943827497320616) (lf 132505178546321) (lf 1007733)) (node (lf 3691175955) (lf 16845856923) (lf 14832853147) (lf 9408965512754617893054)) (node (lf 55528894275589) (lf 11953940561512800755716) (lf 53332622934048) (lf 3293521)) (node (lf 1417261) (lf 1794255) (lf 1080992019110232232) (lf 131953475846196))) (node (node (lf 113811198713999) (lf 3557187621) (lf 1744981) (lf 2056371)) (node (lf 119859250954395) (lf 4362592311) (lf 14832853205) (lf 3178773)) (node (lf 30239724216359) (lf 56630687899719) (lf 6913040483) (lf 3285391)) (node (lf 3288719375) (lf 15906611405) (lf 130307497500845) (lf 139650862661696))))) (node (node (node (node (node (lf 155655) (lf 131954818023496) (lf 155655) (lf 155655)) (lf 4228243471) (lf 6376005711) (lf 62129856897103)) (node (lf 26940249612297) (lf 101716973625493) (lf 522468140014780436) (lf 958565)) (node (lf 6241361947) (lf 4228341815) (lf 15101305037) (lf 3178789)) (node (lf 56627600613383) (lf 12027664488512367419398) (lf 55531981545509) (lf 3219847))) (node (node (node (lf 13221568645) (lf 139654083887216) (lf 13221568645) (lf 13221568645)) (lf 35737416622097) (lf 14966972559) (lf 131407143362735)) (node (lf 14161191059) (lf 101717107859607) (lf 47834259308566) (lf 1702429936633724986)) (node (lf 4228079639) (lf 1144019871287689390) (lf 8523620447) (lf 3178801)) (node (lf 1035923583082487942) (lf 1646665) (lf 61029808136231) (lf 1884262))) (node (node (lf 10134610055) (lf 106114751783057) (lf 123709085573321) (lf 132507192107241)) (node (lf 117108525670547) (lf 1531963) (lf 123159866671304) (lf 69827176415294)) (node (lf 123708011454621) (lf 106115221553312) (lf 1144037465621479638) (lf 3211591)) (node (lf 8560118005452542083208) (lf 7969930299079227113608) (lf 128108608659625) (lf 109962437656616))) (node (node (lf 110512261177481) (lf 3557187603) (lf 6107603027) (lf 1007667)) (node (lf 5838921751) (lf 4362510381) (lf 1810525) (lf 3252619)) (node (lf 95119098552453) (lf 125907571875973) (lf 123710025179297) (lf 3342685)) (node (lf 7315234853) (lf 7315529805) (lf 62129722466349) (lf 123157516910646)))) (node (node (node (node (lf 1204359) (lf 131955623329876) (lf 1204359) (lf 1204359)) (lf 12819243183) (lf 7449731143) (lf 69826438291535)) (node (lf 7674638247921714299016) (lf 99517749035156) (lf 121510599237781) (lf 7852564533)) (node (lf 6241394717) (lf 69823216672815) (lf 14832803997) (lf 3326245)) (node (lf 10847144907794660253702) (lf 127007486189767) (lf 522476937181429796) (lf 1179664))) (node (node (lf 11074183301) (lf 62125695672361) (lf 53331750412361) (lf 1144046262788145326)) (node (lf 7748434236364146507923) (lf 9076653869361651925142) (lf 8191327264458147414166) (lf 17114816731)) (node (lf 4362346525) (lf 4362592289) (lf 69825364418639) (lf 3178813)) (node (lf 22542605918217) (lf 44535120437257) (lf 60480052314150) (lf 100066027552796))) (node (node (lf 13356032135) (lf 132503030833321) (lf 123709085573265) (lf 132507057660081)) (node (lf 117110136348821) (lf 1007675) (lf 8255152219) (lf 140204310388927)) (node (lf 1351717) (lf 55531042054213) (lf 1843297) (lf 3162443)) (node (lf 483373) (lf 8560262142083443753096) (lf 132506789388489) (lf 139649252048936))) (node (node (lf 95118293082253) (lf 12282405043) (lf 14430150867) (lf 549502932790951986)) (node (lf 100065692762246) (lf 1423172670513840156) (lf 53332555767885) (lf 3350935)) (node (lf 125905424130181) (lf 954875284611965060) (lf 1013431976714764496) (lf 3342691)) (node (lf 11611185293) (lf 3984911095072614285324) (lf 132507057823949) (lf 109964048269376)))) (node (node (node (node (lf 2483101701) (lf 125359358771296) (lf 2483101701) (lf 2483101701)) (lf 16040452263) (lf 4058707078566841466894) (lf 13503584176538181550126)) (node (lf 1204243) (lf 34638307581975) (lf 972894631594852500) (lf 17114783927)) (node (lf 121506840682645) (lf 106115691405495) (lf 53332690034775) (lf 3309863)) (node (lf 127005338443943) (lf 127007083520135) (lf 1062977070778040516) (lf 1474612))) (node (node (lf 2617319431) (lf 62126769446953) (lf 62127843418185) (lf 62129856946225)) (node (lf 46732801122323) (lf 106115288719541) (lf 9076798001593970114710) (lf 16779149532)) (node (lf 6510092321) (lf 106115691389089) (lf 123710025195735) (lf 3244351)) (node (lf 26391030841352) (lf 43985364615176) (lf 9076870068535266394310) (lf 117658213859356))) (node (node (lf 40134925950981) (lf 132504104607913) (lf 132506252353741) (lf 1085498367919390896)) (node (lf 954862087519248530) (lf 12819325083) (lf 4501428942933745877018) (lf 1148555360443547838)) (node (lf 55528894308389) (lf 46734412128261) (lf 53332555735073) (lf 3293515)) (node (lf 1532077) (lf 181425459019852) (lf 1080992019110461640) (lf 123157382692916))) (node (node (lf 918828892453707908) (lf 12282388627) (lf 14430134419) (lf 2023603)) (node (lf 10404369013426366930962) (lf 4362592315) (lf 12839366271999406604316) (lf 3244301)) (node (lf 1026915284316102788) (lf 47834058006599) (lf 1013431976446263456) (lf 3342701)) (node (lf 1433647) (lf 14832738501) (lf 132507057627309) (lf 125357211287616)))) (node (node (node (node (lf 4630814725) (lf 131956697071716) (lf 4630814725) (lf 4630814725)) (lf 1450033) (lf 14027448463) (lf 140203907735759)) (node (lf 3025491222364862709779) (lf 34088551759894) (lf 47834326425623) (lf 2056315)) (node (lf 2214780943) (lf 140200686117039) (lf 69825498701911) (lf 3244331)) (node (lf 127005875364007) (lf 127008023044231) (lf 1062977070777794724) (lf 1736788))) (node (node (lf 4765048839) (lf 91882494582086001678942224) (lf 62127843385361) (lf 62129789829168)) (node (lf 46732801122309) (lf 105565532897460) (lf 123709622493385) (lf 1933532)) (node (lf 53330676293649) (lf 106115624272048) (lf 140202833862863) (lf 3260741)) (node (lf 128105521160357) (lf 119311039013061) (lf 9076870068535266164902) (lf 131951865233436))) (node (node (lf 110510650499207) (lf 8855234388183685070992) (lf 132506252353681) (lf 958563)) (node (lf 5838659603) (lf 1126004372998078618) (lf 16846151899) (lf 3162371)) (node (lf 10773132750418941878276) (lf 117111747322053) (lf 53332622835744) (lf 3342673)) (node (lf 3288703013) (lf 14631420108) (lf 1080992018976014504) (lf 139650057355316))) (node (node (lf 113259362508934) (lf 3557187605) (lf 51132995625029) (lf 1859795)) (node (lf 119859250946194) (lf 69823350956087) (lf 14832853149) (lf 3227925)) (node (lf 25841275035655) (lf 47833655336967) (lf 194620404039779) (lf 3309935)) (node (lf 7449485359) (lf 15906480269) (lf 15906480301) (lf 116561655005256))))) (node (node (node (node (node (lf 141838207991812) (lf 139651399532616) (lf 141838207991812) (lf 141838207991812)) (lf 7449600047) (lf 7449747535) (lf 62129856897071)) (node (lf 2951695233922430500872) (lf 101167217918116) (lf 522464291522641940) (lf 958549)) (node (lf 2214830101) (lf 69823216705591) (lf 15101304989) (lf 3195173)) (node (lf 56628540203047) (lf 12027736546106405347334) (lf 522476937181675588) (lf 3277179))) (node (node (lf 10000375941) (lf 62126769446959) (lf 16040714383) (lf 140203773255855)) (node (lf 10403111059) (lf 105015642742935) (lf 51682885550102) (lf 2089211)) (node (lf 6375858199) (lf 1144019321196298414) (lf 69825364451415) (lf 3211569)) (node (lf 1035927981531652230) (lf 44535120453701) (lf 60480052543558) (lf 1966192))) (node (node (lf 11208351879) (lf 132504104607919) (lf 132505178595529) (lf 132507192107217)) (node (lf 117110136283283) (lf 516155) (lf 1794139) (lf 69826371108926)) (node (lf 123708011454609) (lf 1613893) (lf 1144037465621479630) (lf 3227975)) (node (lf 8560118009301034123400) (lf 8560226109437932765320) (lf 132506789404873) (lf 117659019165736))) (node (node (lf 900799099506311300) (lf 3959873587) (lf 5704933395) (lf 811091)) (node (lf 47832446984199) (lf 4362510365) (lf 53332555817045) (lf 3260675)) (node (lf 125905692598437) (lf 125908377247941) (lf 123709890961617) (lf 3318163)) (node (lf 892973) (lf 6241755205) (lf 1639371844329504812) (lf 125356540198966)))) (node (node (node (node (lf 9798992004) (lf 139652204838996) (lf 9798992004) (lf 9798992004)) (lf 16040468655) (lf 5302181903) (lf 69826438291503)) (node (lf 7674638256168252850316) (lf 101167217803412) (lf 121510330671253) (lf 7852433461)) (node (lf 51129237020685) (lf 8523341879) (lf 14832738461) (lf 3162407)) (node (lf 10847144912193109417990) (lf 113812943986823) (lf 130307766132933) (lf 123154966773776))) (node (node (lf 13221666949) (lf 35737416605713) (lf 62127843434569) (lf 1144045712428351662)) (node (lf 1220629) (lf 9076626847213796245654) (lf 9076798002144061571222) (lf 17114816699)) (node (lf 6509830173) (lf 35738356162593) (lf 6376054863) (lf 3244349)) (node (lf 26940786663433) (lf 43985364631620) (lf 131407277777063) (lf 105563585773596))) (node (node (lf 1122313) (lf 106114751766673) (lf 123709085556937) (lf 1085498367919587536)) (node (lf 117110136283269) (lf 4228341787) (lf 6241869851) (lf 140203773386943)) (node (lf 29140078370853) (lf 46734143692805) (lf 53332690051153) (lf 3195211)) (node (lf 483375) (lf 647245) (lf 132506789388457) (lf 100067638165556))) (node (node (lf 112710479126669) (lf 12550840499) (lf 14698586323) (lf 2056439)) (node (lf 117657878806662) (lf 1423169371576303644) (lf 53332555767837) (lf 3178761)) (node (lf 125906229502117) (lf 1026932878649892996) (lf 8302034753247350751392) (lf 3178861)) (node (lf 15906218149) (lf 14027432133) (lf 132507057823917) (lf 116561118134336)))) (node (node (node (node (lf 4630585349) (lf 126458870415456) (lf 4630585349) (lf 4630585349)) (lf 16040583343) (lf 14027448519) (lf 140203907735783)) (node (lf 1543675923) (lf 34088551858214) (lf 990909030104334484) (lf 16577781975)) (node (lf 990879889489084564) (lf 140200686117051) (lf 69825498701915) (lf 3326247)) (node (lf 100616656707719) (lf 127008023109831) (lf 1062977070778040484) (lf 1490998))) (node (node (lf 4764803079) (lf 62125695639569) (lf 62128917192781) (lf 62129856716849)) (node (lf 29139004465157) (lf 101717107974313) (lf 123709622509781) (lf 2048236)) (node (lf 35736342732817) (lf 106115691323553) (lf 140202833862875) (lf 3350935)) (node (lf 26391030824968) (lf 114912455614661) (lf 9076870068535266394278) (lf 123155772080156))) (node (node (lf 40134926016521) (lf 132503030800529) (lf 132506252353737) (lf 1085498367650955440)) (node (lf 954862087519248516) (lf 16845889723) (lf 14967087323) (lf 1148555359906676926)) (node (lf 55528088969221) (lf 55531042021381) (lf 53332622934096) (lf 3342667)) (node (lf 1532079) (lf 1695949) (lf 1080992019110461608) (lf 125356405981236))) (node (node (lf 3154255887) (lf 12550824083) (lf 14698569875) (lf 2056419)) (node (lf 120407060603027) (lf 69823350956091) (lf 12839352759550854397980) (lf 3244303)) (node (lf 1026919682631049348) (lf 56630151028807) (lf 1013430876934635680) (lf 3211631)) (node (lf 3288719399) (lf 15906480325) (lf 15906676941) (lf 126456722931776)))) (node (node (node (node (lf 9463472261) (lf 139653278580836) (lf 9463472261) (lf 9463472261)) (lf 35737416622121) (lf 14966972615) (lf 140203907735727)) (node (lf 10134659219) (lf 279253416822489110) (lf 52232641372183) (lf 8523833435)) (node (lf 4228128791) (lf 140200551866551) (lf 6510338135) (lf 3260715)) (node (lf 127005338427527) (lf 963883583378350214) (lf 1892455) (lf 1753174))) (node (node (lf 10134560903) (lf 91882494649641645491191824) (lf 62128917192721) (lf 508967238280806448)) (node (lf 10182836931262867980292) (lf 101717040857256) (lf 123159866687700) (lf 2089087)) (node (lf 10625756967207516209168) (lf 106115624272032) (lf 140202699612375) (lf 3293509)) (node (lf 6789194545579406164104) (lf 128107668906181) (lf 9076870067985174806694) (lf 139648446742556))) (node (node (lf 110512261111943) (lf 1466419) (lf 8855446076609906966672) (lf 958547)) (node (lf 47832446984211) (lf 4362559541) (lf 14698569883) (lf 3187075)) (node (lf 10773348923201055662084) (lf 125907840344261) (lf 53332488618016) (lf 3178845)) (node (lf 401453) (lf 1679437) (lf 1941613) (lf 105565330604086))) (node (node (lf 113261375774854) (lf 29140480991253) (lf 51132995624981) (lf 1859763)) (node (lf 1286173) (lf 4362592303) (lf 123709890928845) (lf 3244315)) (node (lf 56628003282983) (lf 56629748359175) (lf 15504023779) (lf 3342703)) (node (lf 4228243495) (lf 8707854109071898083468) (lf 1080994217999302828) (lf 123158724870216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1282413c37b0941 0xac2414c3810a36 0xab2154c2a90cea 0x118c25142b184da) (w 0xc5c18e81d89057 0x20be33186c4905b 0x12aa039c3f900e5 0x129a418c6930a82)) (q (w 0x5ec14b483386f6 0x1c740af81d1061a 0x1b8c36f86e50e0a 0x16da41ac0070dba) (w 0x1b0a41bc6750cfe 0x199414c48398c06 0x128a41ec6c51077 0x98414c483f8cd6))) (q (q (w 0x1ad2421c0e51083 0x118c24248458d4e 0x212634984ae908f 0x12ca425c0e50949) (w 0xe2c256c4ad0ce6 0xd8c24a44b38a72 0x169a427c0cf109b 0x1a9c35c48518af6)) (q (w 0x21562f5884490a7 0x1ea242bc7850e9d 0x199c2c5485990a6 0x21762e887a290b7) (w 0x1e5c3c982b90f31 0x1a5c0cc85ba90bf 0xe442dd48618722 0x1e6c430879290c7)))) (q (q (q (w 0x172c3cb87a50f3e 0x21863d2879b0f26 0xa0a432c3910961 0x198c360486784c2) (w 0x1222435c4a110d3 0xaec3cc44898d0e 0xd74248486d8f26 0x21c635386b690df)) (q (w 0xb72439c2fd0d89 0x9240ec48758d56 0x219e344886690ef 0xa5a43cc0150026) (w 0xd12102c2050402 0xbc4199487b84aa 0x13942ef86ba90fb 0x22062f586bc90ff))) (q (q (w 0x1d52441c69d0d89 0x7441ea87210ece 0x221e0cb82ae910b 0x31c444c2710511) (w 0x103c209886a9117 0x21ae12a833c8827 0x1c8a446c393001d 0x124a391c1d10dda)) (q (w 0x1a54156488f88da 0x224e23184869123 0x162a44ac2750559 0x1aac0ec48978cd2) (w 0x226e28684929133 0x22761e483ef0795 0x1af244fc1e903b1 0x228e28788a18be2))))) (q (q (q (q (w 0x762452c1910551 0x15ec2c5431f863e 0x22a62ef86bc914f 0x1b12449c6871125) (w 0x1a0415748ab8d3e 0x1aa427148ad8ce6 0x22c6282856c915f 0x742459c66b090d)) (q (w 0x180c36347218e42 0x22de28386b8916b 0x3de23b80f709c5 0x22e62bd86030b4d) (w 0x22ee2f9824d0cb1 0xaba45ec82f0945 0x9b414448bf8d36 0x174c12a81c69183))) (q (q (w 0x231617e82969187 0x1a0a463c3610b31 0x215c3bb46b18d62 0x2326308885787aa) (w 0x4d4465c3030665 0x233e35386d0919b 0x1b8a468c0570f19 0x1c38e88d38f02)) (q (w 0x1c469875091ab 0x1e043a848d387aa 0x236628e84a091af 0x165a46dc5f70b29) (w 0x1aac34148dd8bee 0xa5a13bc27711bf 0x1bb437548e184c2 0x1bb613880ac8dd7)))) (q (q (q (w 0x120c471c6670b0d 0x239e139868291cb 0x2302444c0c31111 0x5540d848e98186) (w 0x23b613981d891d7 0x2382477c0c91181 0x199c24348f185fa 0x23d6354868291e7)) (q (w 0x1a3c27780bb0909 0x23e618786c491ef 0xcfa47dc1550b15 0xd343f648fd862a) (w 0x118c25048ff8fea 0x195c0f5864e9203 0x1abe35781d89207 0x120a482c43f0ab9))) (q (q (w 0x10ac2af4907869a 0x1b9437180069213 0x844105833c8dc7 0xa0c33584848dcb) (w 0x84410583409217 0x1ac623986b0921b 0x1f82487c7230efd 0xab2488c7e7069a)) (q (w 0xa1a489c19d11da 0xb5c341491584da 0x6740ec891304e6 0x246621c83b2922f) (w 0x245246ac8d503a1 0x1c740e8491b82de 0x247633482968e3b 0xf5248fc2f10db5)))))) (q (q (q (q (q (w 0xd341d747518ea2 0x248e11a88ea9243 0x249634788b30505 0x1b12493c5f90b2d) (w 0x1b7400349298cca 0x13bc24246dd8dbe 0x24ae277855a8dbf 0xb72496c0d9094d)) (q (w 0xbec14e492f84e6 0x24ce35386d29263 0x166249ac2f10539 0x14743e6493786d6) (w 0x9d434147c78f8e 0xbec470493988e2 0x24f605784849277 0x12ba49fc12f0ab5))) (q (q (w 0xb64341494188da 0x11b424a42d985b6 0x14c418186c485b7 0xa0c33485889287) (w 0x195c1f98650928b 0x84e109807e928f 0x1adc33d81e9050d 0x180c36041e983d6)) (q (w 0x74c0ea83249293 0xc5418c81d89297 0x2c00480ee929b 0x254629c84aa929f) (w 0x254e23985350955 0x3a44aac4750961 0x216c24349578d36 0x46a4acc68b069a)))) (q (q (q (w 0x14ec36a495b828a 0x12c24aec69b0636 0x121a2b2c4b50aca 0x1fd447f895f8d16) (w 0x25862bd85a891ff 0x7541378175050d 0x12c02682ae92c7 0x259e210862c92cb)) (q (w 0x25a6306860f1109 0x25824b5c57f0b6d 0x23f40ec496d8c06 0x23f61a28251048e) (w 0x15da4b7c6610b4d 0x1ada4b8c505089e 0x14e42ba49738bbe 0xdcc2df49758896))) (q (q (w 0x25e621e83b492ef 0x15a42ff81eb0689 0x25ee35b86b907f6 0x25f62bd837b0b55) (w 0x34a4bfc6010d81 0x260635c85010a0e 0xaaa4c1c31503b1 0x25024c2c6950636)) (q (w 0xd1c2c54941896e 0x84011828e930f 0x262e2f586b69313 0x227a4c6c37b0949) (w 0x10c2dd489f841a 0xa3c137889e931f 0x20aa44fc3450512 0x19fc14349918a62))))) (q (q (q (q (w 0x265610786d29327 0x12b2375c6eb000d 0x14ec25649978a6a 0x266e02b83b49333) (w 0xc7a4cec1a1055d 0x844157431f8642 0x1aac0ec826d0562 0x1a6415843218cde)) (q (w 0x26861ca83ca933f 0x268e0bc82f10551 0x46a4d2c6030c79 0x15ec2d549a78052) (w 0x177c34e86ba9353 0x26b60f786bc9357 0x26be3c682370f4d 0x26c618d86950561))) (q (q (w 0x5d24d9c6af0da5 0x171c1e549b586c2 0x10f43c649b788ae 0x26ee28084929373) (w 0x26f62f6835f0b29 0x26da4dfc57f0b69 0x187c35749b7872a 0x1cea4e0c6d90daa)) (q (w 0x235e1ad83d511ae 0x1ad44e1c6770b35 0x227e44f833e938b 0x1b5e36b866f0db1) (w 0x1b6601481ed02e9 0x84a039c02b00e5 0x12ec2594047808e 0x12ce15a89b08427)))) (q (q (q (w 0x24c247dc68d11f5 0x1a64489493181ca 0x104e29684129227 0x1a48bc699122d) (w 0x1b8400346e98dd2 0x1e37380068dc3 0x742373c71903a1 0x1c7c0e847198e36)) (q (w 0x9ae395826a83a3 0xf5238dc74d07a9 0x1d4c1ea471f8e9e 0x1d363aa83d48e57) (w 0x15f21eac75707a9 0x1dac2be474f8eda 0x15f63b4857c8ea7 0x1a923aac7870d49))) (q (q (w 0x1e2435247578f16 0x1c3e3c1870e8d4b 0x1b9a3a1c7830e85 0x1e0c38d46e78f06) (w 0x15f63c1857c8e37 0x1b82383c7850e0d 0x1e1438c46e18f0a 0x1c7e3c2871e8e33)) (q (w 0x1c2237ec7810df9 0x1e0438947098f02 0x1cee3c0873a8e27 0x1cf23a3c7810e8d) (w 0x1dec003473d8ef6 0x7463bd81d0800f 0x1be2395c77b0e55 0x1d9c38046f98ece))))))) (q (q (q (q (q (q (w 0x1cfe3b3873e8e03 0x1d6a3a4c7670e91 0x1d9c374475b8ece 0x1d363b3874c8dd3) (w 0x1c5a386c7370e19 0x1cdc37947178e6e 0x1cce39b87328de7 0xa0a39bc9130551)) (q (w 0x5544a247678cd2 0x1dae17d88428ed3 0xf723b6c1550b19 0xd8c007477b8a7a) (w 0x1404249849908e2 0xbec07282988f03 0x1e1634c85ba8f07 0x19e435c47878332))) (q (q (w 0x210a3c4c5010926 0xc7c448478b861e 0x1b5410b83229123 0x1b8a191c6a7119e) (w 0x128c253846b06fa 0x14bc294874c9227 0x1f6c30187d8928b 0x26c611c83328fb3)) (q (w 0x3a4e3c1690515 0x15b24e4c8ad032e 0xbec3f049cb8896 0x1a1434487d68fc3) (w 0x91412789828faf 0x125a4c1c345067e 0x180436149cd868e 0x273e33b869d0b7e)))) (q (q (q (w 0x9bc4e8c02d050d 0x8340ec896392c6 0x227c1a2833f03d2 0x119c23288d2913f) (w 0x275621c83b493a7 0x162a4ebc4370abd 0x2bc333828f029a 0x276634584890906)) (q (w 0xa1c1fd81ef0bfd 0x19bc33a86b70d72 0x1ae40f5889893b7 0x61446a48998d7a) (w 0x1a9c36a49dd82fe 0xb40f7817493bf 0x1ae433d82870512 0x258c14449e18d7a))) (q (q (w 0x9140ec496384de 0x60c2d4424f849e 0x22aa4f1c57b0c06 0x10dc1ea49e58a2e) (w 0x30c00749e78862 0x27a633c84b08187 0x190a4f5c18312c1 0x156a43fc55f10fe)) (q (w 0x1dcc2f449ed8a32 0x9a414c47738e9a 0x27b627389ec93df 0x156a4f8c4e70905) (w 0x27d627389f38a2e 0x277a4fbc18f0361 0x139445449f98d26 0x27f615a891493f7))))) (q (q (q (q (w 0xa324ffc3fb0bfd 0x1ae2500c0af029a 0x7443984a038d56 0x275a177c2ef03a3) (w 0x13a44f949d789da 0x28161fc807493e7 0x1b12503c2fb0665 0x282e34e8a098a26)) (q (w 0x1b1a506c1830b55 0xf12507c30f0a4a 0xe2c4184a11871e 0x284e284886e9063) (w 0x157a50ac1510b11 0x26ac3604a178862 0x286e33282969433 0x24a50ec1810535))) (q (q (w 0x121250fc06b00c2 0xad41564a2189ca 0xc2618486c49447 0x18ea512c6a10a4a) (w 0x1a142c64a278c06 0x28ae291855c9453 0x12e42494a2d93ce 0x28c6133866c945f)) (q (w 0x1b6a519c2ff0665 0x5fc2d44a358d26 0x7f43614a378c0e 0x7f43634a3983f2) (w 0x180432a4a3b83f2 0x1dbc2f34a3d8d86 0x7841f28a3f8e36 0x290e0f08a3e9483)))) (q (q (q (w 0x28e2522c14d0365 0x286e0fc81f71436 0x8fc392c6e70e49 0x110438d8758948f) (w 0x1a5c1c884aa9493 0x29360f085e69497 0x6c1ac86eb0e81 0x9b415a8288949f)) (q (w 0x294e33485aa94a3 0x295607580e9001d 0x19b252bc1f9052d 0xec2d54a598af6) (w 0x7f40fb896094b7 0x297e2bd858894bb 0xd4c4e94a618d0a 0x169a531c4850912))) (q (q (w 0x296a532c40b0822 0xf841ac4a5b8072 0x29a61f28a4c94cf 0x195a535c2f1052d) (w 0x15ec2c34a6d8c2e 0x29c6216875094df 0x1632539c54107b9 0x28ba53ac3e707d6)) (q (w 0x19ec35c4a2f88da 0xfac5214a77851a 0x29e635086c49487 0xfac2c34a7b85ee) (w 0x29fe1c885b494fb 0x1b02540c46d092d 0x2a0e290855d080e 0x1572511c26d1445)))))) (q (q (q (q (q (w 0xc400744098812 0x2a1e2f98174950b 0x2192544c0190365 0x288a545c46d0972) (w 0x33c0074a8d8d36 0x46400580fc951f 0x125a07ec6d902ea 0x1b1208cc46d019a)) (q (w 0x36425646d985e2 0x2a4e28984ac9523 0x5342c64a9581b2 0xf841f288e4952f) (w 0x2a4e1b98a929533 0x1de43084a9b81b2 0x2a7635086c28ef3 0x21c254fc61d119d))) (q (q (w 0x1d1c3a84aa18be6 0x87c11487209547 0x2a9e1808332954b 0x2aa630d819d0b6d) (w 0x1a6c1c980eb0961 0x2a8418f86d49557 0x29ec4424aad8d4e 0x2ac62328482955f)) (q (w 0x21ca559c6ab0d75 0x270255ac2990cca 0x20b44d94ab7905a 0x18424d9c251048e) (w 0x10342d54ab98efa 0x2aee0c1857b13d6 0x292e25c846d1495 0x1ada55ec3910795)))) (q (q (q (w 0x17cc35b4abf8d56 0x12c0764ac183b2 0x145c3a64ac38956 0x11944f84ac58a42) (w 0x2b1e30086c693e3 0x762564c4e50ab5 0x1572565c251048e 0x2a844164acd8876)) (q (w 0x2b4608a80d2959f 0x364569c3730969 0x12d433e85ba95ab 0x2b6612c834495af) (w 0x3a56dc38b07b9 0x11b44274add818e 0x22741b883c8909f 0x2a3e0638a8e913b))) (q (q (w 0xf0a55ac2fd1569 0xf0a56fc3cb004a 0x27441444ae186e2 0x2b8e10b862a93a3) (w 0x2122572c9f9119e 0x36414e48499586 0x3ac2564ac3895a 0x11d40074ae78726)) (q (w 0x17c4284884495d3 0x2744543828695d7 0x2bb633786750d6e 0x10b41d7840b0ab9) (w 0x8961128a3295df 0xdba519ca5d0665 0x10b45154af187ee 0x2996532855c95e7))))) (q (q (q (q (w 0xa5a57ac03d0709 0xa6a57bc2f9030e 0x100c2d34af98312 0x29965328afb880e) (w 0x28ca57ec373075d 0x14fc2554a3385fe 0x7960f2815c95ff 0x156a580c4210741)) (q (w 0x7c03a4b038a3e 0x24aa582c08f0122 0x198c4134b078276 0x2c2e22285749613) (w 0x24ca586c04500fd 0x158c35c4b0f8d2a 0x2c4e2f586b49623 0x267258ac34d13b1))) (q (q (w 0x185c4d9499d8d32 0xd342c649b38d22 0x2c661a683b0962f 0x19624c7c041131d) (w 0x177c2c34b1b8bda 0x2c7e21c855c963b 0x2c86257841f0741 0x2c8e30283770b4d)) (q (w 0x2c9618185251169 0x20aa593c51f1055 0x2bb44ed4b2981ca 0x26d61b189b495db) (w 0x2cae36e873906b5 0x2692596c0af108d 0x4bc2ae4b2f8bbe 0x149458f4b318a4a)))) (q (q (q (w 0x165a59ac12f1667 0x155a59bc5ef02de 0x147c2ae4b398872 0x1a2c4834b3b826a) (w 0x2cf62bf8596920f 0x214a59fc46d0961 0x87431e4b418a1a 0x2d1656486bc9687)) (q (w 0xcf25a3c6090d81 0x104c20a4b4983d6 0x1242209c60906ea 0x24241e34b4b88da) (w 0x2d361a6858a9213 0x2d3e25e83610921 0x1af2447c4b7111d 0x115c32c4b518a02))) (q (q (w 0x2d560a3898296a7 0x15d2061c0c90185 0x12125abc4bb08ae 0x21ea268c4c909a2) (w 0xbc249487b8576 0x9c45424b598922 0x2d6e24b828f0512 0x24fa5aec1331209)) (q (w 0x12ec2b64b5f8a3e 0xd8c24c4b6188ae 0x11742b94b638196 0x2d9e17d884096cb) (w 0x188c1c6c38d0b69 0x185c3684b698d22 0xb345184b6b8d22 0x2db634b8a7e9463)))))))) (q (q (q (q (q (q (q (w 0x1b5a5b7c1311195 0x12c25b8c61d0a7a 0x7bc0b94b738d2e 0x219634b886496eb) (w 0x2dde0b582bb051d 0x12525bcc593092d 0x143435d4b7b86c2 0x2b8656f8ae096fb)) (q (w 0x22da5bfc5f910e1 0x11342ba4b818d4e 0x12bc20f84b09707 0x124c1fa8494883f) (w 0x2e1609a855a892b 0x12ba5c3c2330665 0xcca5c4c4ab0096 0x2e3617d8b8b826a))) (q (q (w 0x15b25c7c5eb0b2d 0xdba5c8c42b0a26 0x1b525c9c5eb0be2 0x284a571c6d115c6) (w 0x2e225cac46d0972 0x281a5cbc66f0cf2 0x19625ccc1310472 0x17ac55f4b9b84aa)) (q (w 0x22be29a88ae957f 0x2e7620c841b0dad 0x1ad25cfcb89001d 0xe442de4ba18cf2) (w 0xbf414c4ba38d2e 0x19025d3c261174b 0x2e225d4c239087a 0x8d43204bab88e6)))) (q (q (q (w 0x2ebe353898a975b 0x19425d8c4470cad 0xf0a5d9c6590836 0xe2c22385cd06c2) (w 0x2ede3108650976b 0x12aa5dcc4190789 0xd845a54bbb8742 0x2ef623984ae9697)) (q (w 0x16525dfc6a712b9 0x190a5bac59916ea 0xaca5e0c6bb0bbe 0x1b641544bc38d36) (w 0x2f1e2808490978b 0x151a5e4c199055d 0x2d2443843d987b2 0xa2e136828a9693))) (q (q (w 0x63a54fc53d153d 0x1d6c38a4bcb8e26 0xadc14444438886 0x2f3603083c48eb7) (w 0xf0c56f83f706e1 0x2f4641f829a979f 0x12b4257839d15d1 0x9bc1434ae98d2e)) (q (w 0x90443b4bd382d6 0x2f5634c82aa90ef 0xf3421080430745 0x123c1b843a38786) (w 0x1a442da448f805e 0xfac26483d497af 0x2a2e34b8a8a97b3 0x2212473c69911cd))))) (q (q (q (q (w 0x62a5edc307061a 0x2f762d385ab0406 0x7625efc57f0f0d 0x2f43754ab39566) (w 0x31c3764be1816a 0x11cc4574be388e2 0x113c1ee48af89f2 0xc7c5874be5888a)) (q (w 0xa3c08a8344961f 0xa400f81be97cf 0x1a4c2398afe803f 0x10ec099855c95ff) (w 0x17ee2fd859a97d3 0x21ba5efc5c517bd 0x28740af44ff89fe 0x1c74374870901ce))) (q (q (w 0x109c315486f8e42 0xf42524beb8432 0xe1a5f6c0e70536 0x1d343524bef8806) (w 0x14c418188bc97e3 0x2fd6215808c97e7 0x221a4e3c0cf138d 0x12e4427488781d6)) (q (w 0x65c05380ee909f 0x25aa077c2ab05ba 0x1a1c423496b833a 0x2fde277893e908f) (w 0x13bc5fcc525127d 0x21a643484a297f7 0x2ff628285ff0d6d 0x20f25ffc16f124d)))) (q (q (q (w 0x12e45bd483d861e 0x1a444994b7b88da 0x21fa601c6171803 0x8e611c843f027a) (w 0x155a53fc57f14fd 0x144c36b4c0589ca 0xfdc1b64c078c02 0x302e33c84b49813)) (q (w 0x2f4a606c5131291 0xe9c2ab4c0f8576 0x304e1b084969823 0x2ec260ac4e51605) (w 0x9cc1554bb18c3a 0xff40f885fe982f 0xd6c39e87309833 0x19e424b473185da))) (q (q (w 0x307628686b89837 0x13da60fc69f0cd9 0x198c46c4c2187c6 0x25aa611ca830806) (w 0x10ac2ae496b8d32 0x1a5418d8932984b 0x30a6018836c984f 0x17cc615c617161d)) (q (w 0x17c422a8658985b 0x11b425b89ba985f 0x123e1fa848e9863 0x2d2a534c63914d1) (w 0x1a6c4434b4b8972 0x2ed625c8bb4910f 0x1db23c0c4bd0f01 0x18e4520476d8d1a)))))) (q (q (q (q (q (w 0x89609882248c73 0x2ab2520c2b511f9 0x1a2c4724aad8d2a 0x2a663458a9891cb) (w 0x1da2572c69315c9 0x19bc4e747698d1a 0x104e2968412939f 0x35606a800b01ad)) (q (w 0x35e2a283db0a91 0x15162dc86710b79 0x104a2a4c3e31531 0x27c4aa4413885e) (w 0x16f60aa88668b73 0x2b42338c16313f9 0xf524aac009001a 0x23ea54cc4e709da))) (q (q (w 0x141c4404ad18af6 0x29dc33c8b789867 0x14345bcc6b90d7a 0x18841ee4c35819a) (w 0x6f40dc83bd0cae 0xfdc0ba85ff06de 0x125c14481d90062 0x1aac35481ef0926)) (q (w 0x29dc35e86790cf6 0x6e628680cd0d72 0x1db20dec8d10f35 0x234648383bd93f6) (w 0x1af44fdcc190235 0x25c52d88d4986f 0x6c414181f9058e 0x60c13088e10536)))) (q (q (q (w 0x30e60ef81b091ab 0xa0a46ac18311aa 0x6cc13088d50026 0x15ec0c1868d11ab) (w 0x56c1414c3b82aa 0x30fe0c1829a987b 0x1ae23d7c5070f5d 0x1a0a620c6a909fa)) (q (w 0xfdc35e4c438b02 0x15de22c8576988b 0x1302614c3f51851 0x311e2b8857308ae) (w 0x312616382c9052d 0x7e448ec91d0b51 0xdec2d34c4b83fa 0x11844e64c4d8af6))) (q (q (w 0x1a0a627c4a1075e 0x1af2628c6a70d2a 0x14141ee4c538be6 0x1d9a62bc4f918ab) (w 0x13942af465d8cba 0x31662f085868ecf 0x197e333865f0696 0x316e34984730969)) (q (w 0x37c62ec2690535 0x1b7437d80be98bf 0x240420283b298c3 0x7740b0490186ea) (w 0x149428f881298c7 0x22f618788bc98cb 0x3182633c0e50a62 0x1902634c0df01ce))))) (q (q (q (q (w 0x2d1a635c1f70406 0x12dc5e34b478cc6 0x19040f0877298db 0x9b43ad4c6f8c76) (w 0xfc02184ac8eb7 0xfa42f1888498e3 0x254a639c58b0b12 0x2f324a9c6970722)) (q (w 0x149c3604bcd86c6 0x20ec3614c758d3e 0x31e63a5838698ef 0x31ee2ae83e30ab5) (w 0x63263ec42d1109 0x1d8a63fc6e90e2a 0x320e6108c818e56 0x221253fc5c314fd))) (q (q (w 0x4a2117ca49045e 0x17142db407980f2 0xf52642c57f0332 0xfa42f34c8797c2) (w 0x1a342bd8ad10b12 0x6441574c8982aa 0x1aec559866f0cf6 0xabc0c881d89917)) (q (w 0x3236337867b0d56 0x62a647c6dd0ddd 0x1b1a0c5c71d0e26 0x10e43204c918a5a) (w 0x298c2668bf09927 0x14743634bf18cda 0x2d3264ac66d0eaa 0x13f41ee4b4d8af6)))) (q (q (q (w 0x1ae464cc50f192f 0x2624138800e9937 0x21b44354c9d850e 0x156264fc3290f26) (w 0x158c39c87a114ce 0x1b5c36e8a630a26 0x16ac4be86010706 0x2bc62f89eb1576)) (q (w 0x19d4349828d0f3e 0x1a14095857b09ca 0x108c1ee4a678306 0x2adc4998ca189ae) (w 0x2b3c438885307f6 0x12341e14ca39542 0x298c325864d0f3a 0xdcc1c1879b0682))) (q (q (w 0x2aec2d5897d14ce 0xa34057848f0b0e 0x60c530814d02ae 0x1a4c3cb879f0d0a) (w 0x15ec65186750d2a 0x2b3c6018c9f0f4a 0x21c42ef885309ca 0x135c1ee464b8f46)) (q (w 0x1a4449989df0c46 0x1936438885307f6 0xfec4998ca113bd 0x235a4bec87110a6) (w 0x20a421b8a638872 0x160c095855f0906 0x211c2ff83410172 0x1e9c31581d3041e))))))) (q (q (q (q (q (q (w 0x1a1c1ee84c70f4a 0x262c3254a6788c6 0x299c3ce464b8d4e 0x13e427d87910f42) (w 0xfec27283dd1936 0x326e0a0834094cf 0x18f4436821d135e 0x144442380af0512)) (q (w 0x1e9c27283290a9a 0x19a42d44c9f88f6 0x21b4650c1830536 0x972651c329067a) (w 0x7ac4ed81d9181e 0x51c0728ca30672 0x6c4500848493b7 0xd04436821d0306))) (q (q (w 0x327c3d089db067e 0x1394194868708c6 0x276e33a85df07f6 0x28063d385df1685) (w 0x156c334849f0535 0x4ac0c185a90b5a 0x280419e834110da 0x276c3ce85010f42)) (q (w 0x180453383db0c4e 0x21c427286a70652 0x1a4c3cf86950f2e 0x1e944be864b10a6) (w 0x24fc3c846278c9a 0x20ac3ce8b410c9b 0x14f43d080e5127f 0x1b5c28984d707ba)))) (q (q (q (w 0x1a4c3cb879f0c4e 0xfec272897d0d2a 0x1e42313c87110a6 0x147c49f497d9682) (w 0x1e5c072885309ca 0xa3249fc6270636 0x24f62318675127a 0x24f427c877b119d)) (q (w 0x24fc3d085010f3a 0x7bc42983fb09ca 0x2dfc3d1868510e2 0x29ca3bdc627105a) (w 0x135e34988cf09ae 0xfec26b877b0f3d 0xa3a26bc87110a6 0x14043ce84e5165a))) (q (q (w 0x1dec4f5886c8ef7 0x1e94342893f0f42 0xfec19483dd0c46 0x1e8c43881ef10a6) (w 0x135c300882d16fe 0x1dee313831b0f2e 0x1dec27c893f0f41 0x2fd42af477b90a6)) (q (w 0x25541ed807f193a 0x12343d0814b0a22 0x1a04138884912f6 0xa1c5f3828f0256) (w 0xfec27286a7068a 0x1e7c0f8831d10a6 0x135c36686cf0ef6 0xc6c43881eb03de))))) (q (q (q (q (w 0x189c4168b7f0c96 0x23c58684b49093 0x10fc3cd878d0722 0x4bc2af842b0872) (w 0x310457287a10f22 0x13941ed84f908e6 0x27ac3d2493d8f4e 0xcd449e83dd0c46)) (q (w 0x1dec3cf884910da 0x135c30086cd0d9e 0x2dfc0f581f10f46 0xc6c416831d0f2e) (w 0x21c41fd864b0c4e 0x1e5a26bc32910a6 0x189e178831b1086 0x11d434d80e9095d))) (q (q (w 0x1b362f586588c97 0x31123bdc4e50d75 0x1aa4288484987ea 0xa0a49ec6b70d7a) (w 0xfc41e2493f82aa 0x12545ac802107e3 0x8c0e0495586ba 0x26e43cd497b838e)) (q (w 0x7c408d49b98f4e 0x276e140858c83e3 0x14b629683750941 0xdec1be8be10e9d) (w 0x299e15b89149403 0x3182539c39d0b75 0x14543a84b0d812e 0x7f43084b2d8a36)))) (q (q (q (w 0x22440c888ec9687 0xd244694be78552 0x2f2634c8bc897eb 0x16da4e3c2b7138d) (w 0x1a646424c4582f2 0x1d443a38386990b 0x328e0c18296993f 0x328a652c1830369)) (q (w 0x14942ab4ca384c2 0x31e63758c78994f 0x24b615983731259 0xdb2654c6990b7e) (w 0x37c2514cab805e 0x32be09688ca995b 0x2ad2658c0e5094d 0x2840074ab581ca))) (q (q (w 0x24a414b40a1805e 0x31b62368c6c9967 0x32d6280846d16b1 0x125a456c8ad095d) (w 0xa042444987930e 0x32e624f829c996f 0x32ee0f181e70b11 0x1c8a65ec2071109)) (q (w 0x277265fc2df05ca 0x2312660c26304ca 0x2b42529c18314a6 0x54c0db4cc3869a) (w 0x323e647805a998b 0x6c2663c675050d 0x32e46594cc993ba 0x294e0c182fd14a6)))))) (q (q (q (q (q (w 0x155a65cc15514bd 0x2212665c4390a3a 0x1212666c5e30bc2 0x7942c34ccf88c2) (w 0x183436041e58b16 0x16940da4cd18a42 0x55c1ab858a99a7 0x6141c189a899ab)) (q (w 0x336617b8a9c99af 0x1b8a66dc4590add 0x2f4266ec71d0302 0x182c38e4bd18306) (w 0x19040f0863a99bf 0x338e1a583ae99c3 0x1baa672c4ed0abd 0x1c643884ce7807a))) (q (q (w 0x33ae1f1864299d3 0x33b6202840b075d 0x1c82674cce90319 0x20e217bc30105ee) (w 0x2ad2677c60312de 0x10341ea4ab58a62 0x33ce28386bc99e3 0x195267ac2f11085)) (q (w 0x8d44664cf788ba 0x87c63d8c7c99f3 0x19842d44c7d8452 0x33f6301894919f7) (w 0x1e0a67fc4071109 0x340628f80e5107e 0x16a2593c0e5164d 0x23ea681c1ff040e)))) (q (q (q (w 0x19760aa834d0cba 0x2352682c1e70c85 0x216a46ac1550af6 0x2f4371485b869a) (w 0x342620686409a0f 0xe1c01b803d0369 0x104420286409a17 0x343e17482f69a1b)) (q (w 0x20ac250803b1619 0x2fbc6844d1188c6 0xec375874b1a16 0x3426231882b0942) (w 0x3242689c1070665 0xd6c46b873f05ee 0xd4c53e84829a2b 0x26a4206861294fb))) (q (q (w 0x293453081ab12c2 0x6ae52e87750efe 0x25a2309c4cd0cd9 0x29364b081b102a2) (w 0x2976395876309e9 0x1d4268bc3d309e9 0x31ec2ad840309ce 0x3466231855d0942)) (q (w 0x152654c85490abd 0x234a68dc3530905 0x63a62fc18318be 0x34760d981b703ee) (w 0x29444fe802d01a5 0x348601e81b29a3f 0x5142838c47186d 0x5840e6826a988f))))) (q (q (q (q (w 0x1aec34e86c09a47 0x1b362e686cc9a4b 0x207c40c8c331049 0x6d40e5818e9a4f) (w 0x34a668e8c6302c2 0xd02695c7171a39 0x1a943364d2d843a 0x1c443858d288d4b)) (q (w 0x6ca697c6e10dd2 0x1c2c0c18ca518c6 0x1efa652c6e918f2 0x318c0da4d279a4e) (w 0xea45954d318366 0x343c1994d33802e 0x29ec69acaa51a1f 0x7460e882ec9a6f))) (q (q (w 0x16943634d3983be 0x130422283dc9a77 0x15cc2b885f70d52 0x5142838cf30d72) (w 0x1b1c2668cf08983 0x33c637482f70d8a 0x19bc44c890d0565 0xbb2486c6b90682)) (q (w 0x250c3cc4d3d8396 0x1a7445b4d3f899a 0x1d7c38d840d0d82 0x12841f3879109ea) (w 0x43469b4d418f42 0x139435c4d438e9a 0x1a1c23184851a8b 0x350c20686c10d3a)))) (q (q (q (w 0x128424283e71a82 0x1e643438463090e 0x1a1c23184851a7e 0x35065c087909a7f) (w 0x1e5a6a1c7a10f52 0x139442c4d479652 0x1a1c2428d3f1a93 0x115c1e14d3f88c6)) (q (w 0x99c3904d4b8b8e 0x27ac33681510c1e 0x1e9a4f5c57b14c2 0x103431d83dd0be2) (w 0x27ac63c8bef0802 0x37c37086e90e8a 0x1aa415a85df0f2e 0x27843d486bd0d3a))) (q (q (w 0xec3ca84d70d72 0x128441586870b06 0x27ae1a6835708c6 0x35363d484b31a8d) (w 0x121427289eb1a7d 0x27ae3438463090e 0x31d41c385a10cd9 0x16a2d0c3d3099a)) (q (w 0xe0469b8d29026e 0x1d842d088d709ea 0x1c3c3a1870d0de6 0x1ce43a0873f0e76) (w 0xf9c595835b0132 0x250a2d0c4a10076 0x1c4c694470f899a 0x1cee38d87510e0a))))))))) (q (q (q (q (q (q (q (q (w 0xdd41d4837b0e1e 0x128401d83e70b42 0x133448087508b43 0x21cc3718d331656) (w 0xf9c34385a101be 0x20ac23184a10076 0x1e9c22c86cc8b43 0x87411982350f1a)) (q (w 0x5c00e879b036e 0x1e8c3d085a1069e 0x1c3e27288528b43 0x2caa2d0c5a11a91) (w 0x1684243476181ba 0x16862318687090a 0x1b141788a231a8d 0x36435c866f0d3a))) (q (q (w 0x1e54480c82b09ca 0x1e542d087991a9a 0x1a1c242882b01b2 0xa4c69845a188c6) (w 0x1c5c69442938cda 0x34fe2be874f0e0a 0x1cea563cac70a89 0x26469f866d099a)) (q (w 0x1334149473b9a5e 0x1d3a149c74f0e16 0x34ae0d985a31a56 0x60c595801d0365) (w 0x234a69fcd3306f6 0x18ea6a3c34f06ea 0xa4a6a6c22d0bd2 0xd3c6a386eb0dd2)))) (q (q (q (w 0x37c69f8d3308c6 0x1682149c3e70076 0x1bac67845a193d6 0x2a942d28a4c93d7) (w 0x1b04206874d193e 0x139c53d8d450d3a 0xec27288590f32 0x293641584630942)) (q (w 0x10342ae832f1921 0x29ec10f88850806 0xe040bf888499e3 0x2f2e5e5871c9a9f) (w 0x2cea678c22919e1 0xb343364d518806 0xf9c1a68a4c9aa7 0xea4149873a949b))) (q (q (w 0x118c413834f06ea 0x2332149c03b07ce 0x1e6427383e719e2 0x327c0278cd28e77) (w 0x18f42158403078a 0x1e9c2ef82350c86 0x1ea43538baf0ef6 0x12fc3cc879b0e76)) (q (w 0xd1c24d847b0f46 0x153401d837307ce 0x118c250829309ce 0x324239dc6871056) (w 0x7420681b3052a 0x34fc6998b2b193e 0x11023bdc03b01be 0x2cec0db8233046a))))) (q (q (q (q (w 0x235c3ac8017003a 0x1d6627383e70e36 0x278239dca4d0e75 0x334e2c18a4d856a) (w 0x19842ef8a150e41 0x1b046928307061a 0x1ba454c840d1922 0x334c3cb80df0dd6)) (q (w 0x1a1c01d84e50f2a 0x285641584630942 0x32463ca84d70f51 0x285639d8357142a) (w 0x6cc0bc894d0551 0x246c0a68761002e 0x1e8c3cb82b513fa 0xec3bd80d90f2a))) (q (q (w 0x28541498c910942 0x128441586870e76 0x168427383e708c6 0x118c3438485090e) (w 0x33f44d188b48527 0x1cee64887988b43 0xab23b0c1a10b75 0x1dee337869d0db2)) (q (w 0x2a5a48dc94d0559 0x268e35e8a770bbe 0x2e427584f311a5 0x10346a68640942b) (w 0x2a260098a88952f 0x334e0098019036d 0x8d4114890f1685 0x80c50a8d1119a6)))) (q (q (q (w 0xbf43638cb3081a 0x128401d809714a6 0x243e53d882b08c6 0x1c4c68e83031a75) (w 0x6cc10f82290e3a 0xec009801919a6 0x33c60888b0c94a7 0x1e6453d890f14a6)) (q (w 0x118c250803b0526 0x7c432a490f9056 0x2d9415986cf063e 0x9b434a845d0286) (w 0x1e5c3c8878d0f4e 0x8d40bc87a10f52 0x334c0d9821d0466 0x2bc68880130032))) (q (q (w 0x294e41580d909ca 0x2a940da808900b5 0x4a417f82f5031e 0x100c20783750702) (w 0x1ba43788711142a 0x42408781030dc2 0xec04b8a530172 0x22641584630942)) (q (w 0xa4c48787991652 0x43e3888d1c8207 0x40e13c89010205 0x2406201840d0c75) (w 0x1ba43cc812d1a6d 0x120c00d8b0d012e 0x118c250803b0206 0x1a1c13c82931056)))))) (q (q (q (q (q (w 0x243e52887968207 0x243a110c2210e39 0x9e414980af1652 0xa5445541038206) (w 0xd341a48d311a8e 0x128401d86e90e16 0x27aa529c82b08c6 0xcac4944d3781ba)) (q (w 0x5c00e8283036e 0xf9c1728d371a77 0x128401d8687090e 0x34de3ca882b08c6) (w 0xb940d882030e39 0x2a9418186c70502 0x2f405a86e30dd2 0x353469b84849a9b))) (q (q (w 0x118c250803b0d0e 0x34de53d87951056 0xb941f38d3b13d5 0x1e624f5c687090e) (w 0xc2269bc1031a6e 0x28ec38e43098d42 0x1a7c1ea4d3b83be 0x353636386c5081a)) (q (w 0x6dc3348cbb1a65 0xc4438e814f0506 0xf9c1848d3b1a9a 0x1b8c3438485090e) (w 0x118c250803b0dd6 0x103452e4d3b9056 0x355636286c70d3e 0x20d46a383071155)))) (q (q (q (w 0x219c0aa814f1656 0x128401d826101be 0x121424383e71056 0x34726abc4630d0e) (w 0x79c1764d599292 0x280460f4d5b8b1a 0x118c1a683491a8e 0x29a40db4c1f816a)) (q (w 0x6c1a68d2e94d3 0x12841d48a529a5f 0x40c3ca4a5388c6 0x1da40f385e68207) (w 0x1e9c3888d589abb 0x77c0fb88810e32 0x6cc3d1866504c6 0xd5c00b8283036e))) (q (q (w 0xec06e8d3b02a6 0x1394243882b0942 0x35662318687090a 0x355e43381531aad) (w 0x1b644864d599ab2 0x1e5c35c867b0d3a 0x2ec3c88507028a 0x20ac06c8d591652)) (q (w 0x35661de8482921b 0x34726afc60b0d8d 0x23426b0c3a906f6 0xc1c53c48d1869a) (w 0x9840a7883494f3 0x40c4868d36906b 0xa0c1328d3a8207 0x118c243815506ae))))) (q (q (q (q (w 0x17e42cd490d8d0e 0x20d60aa88349a6f 0xbb2081c1030f41 0x1cb468e8d4f09d6) (w 0x77c38e86e70e26 0x6dc131872d83ee 0x54c00b82830366 0xf9c41584a10076)) (q (w 0x118c3438485090e 0x359648787949ac7 0x1c746a787131a39 0x47c2ae4d678366) (w 0x169452486c71ad3 0x35a2524c829104e 0x1c7c6b4cd4d0806 0x292468e87110e2e))) (q (q (w 0xc246b3822d0456 0x120c4f88a3b09da 0x6c00c8cd30366 0xec5fb8d110026) (w 0x20ac23186870942 0x2fbc4f184409493 0x294c20183e11656 0x1d7424185570272)) (q (w 0x1bac277892b0e96 0x1a1c250803b161a 0x2924415809708c6 0x8b43be8b4294a7) (w 0x103435087230e9a 0x13b436386c51a9a 0x27c451d82950306 0x6466981b30906)))) (q (q (q (w 0x292452980130036 0x118c250882b0526 0x235a3bec1030d0e 0x1b1a524c829104e) (w 0xbb40da82f70406 0x221439983a91476 0x139c54c8c9f0e9a 0x1cc2529c30909da)) (q (w 0x294c20683751a2a 0x54c0a78a490612 0x23dc41584a10076 0x243427684e7090e) (w 0x1cc63438463090a 0x9944f58d631a75 0xec24287310506 0x20ac23186870942))) (q (q (w 0x13b46b48a988e63 0x47c1f08d4c921b 0x2434241855b0aae 0x128401d873117c2) (w 0x1cc641584630d0e 0xbf414a8c3905d9 0x13b46658c78852b 0x35340bd840d0c22)) (q (w 0xa5465188e10d8e 0x1dfc3978a79106a 0x355c05e8be10dc6 0x1df447b873101be) (w 0x20ac23184a10076 0x21543f441038206 0x211214ac7eb1222 0x207c40d881d185a))))))) (q (q (q (q (q (q (w 0x17ac42988248e63 0xd1c14a8731138a 0x6d4101863e852b 0x9ec336463f8446) (w 0x351c3a984cd04f7 0x5543748b2b06f6 0xec1f3846302a6 0x358464781b68e63)) (q (w 0x1c743888aa5044a 0xec37186e10dd2 0xf4c26780788efb 0xcac1988d670df2) (w 0x6dc0fb8aa50466 0x98c3be80170366 0xf9c17287310506 0x18fc14a43d38076))) (q (q (w 0x19b42f482630e3a 0x351c1d38753099a 0x2cac3ba83a506f6 0x1bac37186e91a66) (w 0x5340a98155029e 0xa561f384e508c6 0x13ac0d88d4f1a11 0x179c38e82ed0446)) (q (w 0x358459587691976 0x1b843ba872f0e22 0x121c1f386eb0dc6 0x118c250803b090a) (w 0xa0c13186691056 0x1cb40db463f8d0e 0x98c31f80170366 0xf9c1e982950506)))) (q (q (q (w 0xec3438485090e 0xa5641584630942 0x1c6c39e837506b5 0xf9c27a875f0ec6) (w 0x1be63a687528c7f 0x1a92396c37506f6 0x1a961ba872d0e9a 0xa4c41580dd0529)) (q (w 0x21543d442958206 0x13343ab47318f46 0x1c723f5c66d05be 0x17a2488c22d0446) (w 0x8ac11049eb87d6 0x205428387b88443 0x17ac2e6859c8457 0x1ebe3d787f294a7))) (q (q (w 0x6ca3f9c13f00f1 0x1c7411081f7191e 0x29640c74b438dc6 0x347252cc1cf059a) (w 0xbfc38e4c2d991e 0x323c0da4c3985ea 0x1c7409480770402 0x30e409682e10202)) (q (w 0xea469740778dc6 0x12cc3cb410186f6 0x1faa259c7990f2a 0x28045f0846304fa) (w 0x34261e78d168fd7 0x332268ac2df1549 0x1ba417282df154a 0xa04664cd0918f2))))) (q (q (q (q (w 0x1d9405d86870fd6 0x25c01d80bd17c2 0xeac63589228fd7 0xb7c66485e70e3a) (w 0x2b4453a8d1d05ca 0x12043f581550eda 0x1d9437180bb0d0e 0x1b843888be10eea)) (q (w 0xeae04b803b017a 0xa0417282df0ef9 0xeac2418097017a 0x1fca1d5c68708c6) (w 0xb441f183b500ae 0x1d5c16984f5039e 0x4a23bec765099a 0x4a2100c1ff0402))) (q (q (w 0x8040d881fb03f2 0x1fac18980788fd7 0x1e426780f480f3 0x9fc68e8057027e) (w 0x28043be866d04c6 0x118c250837506f6 0x1bfc37b873517c2 0x1b8438886e30e06)) (q (w 0x1e624080bb017a 0x7ec0fc813f0251 0x47404341fb8442 0x2d0c0d84087827e) (w 0xb1c094413f93ba 0x6c404280830442 0x19b469585a3191e 0x13d426684cf04fa)))) (q (q (q (w 0xc4e6848c790dc6 0x77c33685a30361 0x4a239ac2ed0eae 0x6c4041c0850106) (w 0x19b469585a3191e 0x21616682c70596 0xc4c1e8827d0e6a 0x1d946848c790502)) (q (w 0xec04b86e30e5e 0x21e04382008627 0x2f45f080790625 0x12841d5803b012e) (w 0x2ec41584630d0e 0x7ec04381b480f3 0x19b426986a30e3a 0x351c0a7827f00d2))) (q (q (w 0xe9c50083491ac2 0x1bd405d84630752 0x1b8438886e30e06 0x1a604b803b017a) (w 0x214371872f0e69 0xf4463c828104fa 0x120c0348b2b079e 0xec05e8be100f2)) (q (w 0x1a1c25083ab012e 0x1a605d882b08c6 0x133c0e782c70fe5 0x29d427a8d5b00ae) (w 0xdec1a689071a3a 0x1c0c37b846306ea 0x63a03cc1550e5e 0x323c11081b11a7a)))))) (q (q (q (q (q (w 0x1e40aa872f1a3a 0x1d9437087110756 0x2ec05e86e317c2 0x128401d810300d2) (w 0x118c14a882b012e 0x79c09f40858d0e 0xeac03c815514c2 0x2f843b286e10e22)) (q (w 0x1a405d80bd0dc6 0x25c250803b0206 0x1a1c23182951056 0x20c6474085810a) (w 0xb1c16588eb0366 0x1e4042826314b2 0x1c441d5806902aa 0x2f8437186e10eca))) (q (q (w 0x25c08180bb017a 0x1a1c250803b052a 0x110a034c82b08c6 0x3474119823507c6) (w 0x4c00c8cd3076a 0x4042418a151a22 0x118c343837506f6 0x20e1708aa480f3)) (q (w 0x344417486e900ee 0x118c250803b012e 0x2243ca40779056 0x1e403b801b0906) (w 0xec14a80970206 0x20ac23186870942 0x18ec11f407780d2 0x36425987a880f3)))) (q (q (q (w 0x1dc03481031056 0x351c3a9861280d3 0x1214243815507ce 0x1a1c231826110ce) (w 0x6b41da407786f6 0x814104408591c2 0x121c1f38b2a810f 0xb343ab4089890a)) (q (w 0x54c43341ad899a 0x1dc04441fb817a 0x1ba423186870b7a 0xb44042420183f6) (w 0x133427a875707c6 0x21605d87650902 0x5ec47081f90369 0xd241ea86a310de))) (q (q (w 0x53c04284830752 0x2161ba826108c6 0x120c0ef83a9036d 0x21416681ad05da) (w 0x280433680bb08c6 0x216397846304c2 0x120a034cb2900d1 0x354c35241f99822)) (q (w 0x118c3968d4704ca 0x2a645f084870467 0xdd423184e709da 0x128401d868703f2) (w 0x32520fcc4631056 0x1cf416f832d0afa 0x10341ad855d0e72 0xc13288290806))))) (q (q (q (q (w 0x128434383d30eb2 0x13b4273882b08c6 0x37c100423f8902 0x1284415823f0076) (w 0x80624081f908c6 0x8fe5958d331989 0xb343368a490ea5 0x1cfc0a7873305da)) (q (w 0x9941ad82830e82 0x7dc6b3427d8006 0x77c14181b304c6 0x34cc11f815303f6) (w 0x1204100827d1656 0x128401d88f70d0e 0x139c0fc882b08c6 0x4d468c420189da))) (q (q (w 0xec04b80bd0dc6 0x121c41584630942 0x8fe34384630402 0x3d40d887eb031d) (w 0x4a213ec26304fe 0x19b43ab82d305a2 0x73c64a427d84fa 0x6d40db818f04fe)) (q (w 0x9f408f8133191e 0x1c4437186ff000e 0x1d4c07280970dc2 0x1ba4414840d081e) (w 0x9f6250803b012e 0x98c13f82211859 0x88637087110dc6 0x4a44f5813300f1)))) (q (q (q (w 0xb4c16881cd039e 0x1dd4110866d0eae 0x1ba43a986e30e52 0x6b43364079812e) (w 0x9f43a9807904c2 0x20a4201840d081e 0x2f84374823f1532 0x8042438097017a)) (q (w 0xec47b868709ce 0x7e441584630942 0x2cac1f0855680f3 0x12142418097017a) (w 0x128401d868700f2 0x1a40fc882b08c6 0x40c42c40798206 0xf842ac41ad89ca))) (q (q (w 0x25c0808b2b025e 0x323a080c03b0036 0xf8465285590272 0x4046088b2b079e) (w 0x128400d803b1a22 0x1a1c41580970906 0x1e4149806908c6 0x31ac6ae4079835a)) (q (w 0x1d2c3ba88eb17de 0x1ba409f87211686 0x79c13282630dd6 0xa0c2768357069a) (w 0x55424284870ed2 0x39468e41018d0e 0x179c3208237191e 0x100c206837503ce)))))))) (q (q (q (q (q (q (q (w 0x120454c876d15a2 0x1c445f0877509da 0x40405e80b50dc2 0x118c250882b0076) (w 0x6ac68e413f82aa 0x79c64441ab836e 0x4cc2ac8bef14c2 0x1d2c0aa81ab191e)) (q (w 0xec37087110eea 0x2d45f0810301ca 0x20ac01d8101017a 0x120c1a989070942) (w 0x1a1c2318069027e 0x29a4530410380f2 0x155c21f8bef191e 0x55409f89070206))) (q (q (w 0x1dd43a580b5017a 0x1a403c810117c2 0x20ac23184a10076 0xd5c5fb8d108203) (w 0x1a434381ad0906 0x118c080829300f2 0x1a5418f89de80d3 0x2c4c35a87e90bf2)) (q (w 0xdf411940798d4e 0x40e03c87a28203 0x4fe1a4837d1a8d 0xf5425280e317c1) (w 0x2d42318349027e 0x34820d5c52f0a52 0x6b607184a5006e 0x14bc29483d517c2)))) (q (q (q (w 0x35640e7c35308c6 0x7e6343815508c6 0x2092100c8810f45 0x1394100881d00f2) (w 0x1e62898463090a 0x1cc41158baf0f51 0x1e428f87a70176 0x1e4426087a280f3)) (q (w 0x1e629880788443 0x3574115c6e30ee1 0xa0c53a835704ca 0x7e40aa8485090e) (w 0x1a403c8155035a 0x297203cc68708c6 0x1dcc321854f05ce 0x121c26882e507ce))) (q (q (w 0x8d46868687090a 0x8ce1f4864283f3 0x6ac46b823f87c2 0x98e29480bd1a1a) (w 0x9f652e83eb19d5 0x118c29482630906 0x9f2131c0bb1a1a 0xf5213ecd0d0992)) (q (w 0x6b2119c9e70466 0x8cc13fcbe10502 0x118c0fc82351a1a 0x9fc54c42338a2a) (w 0x343434382330906 0x98c23181f9046a 0x118c343823503f2 0x277a0fcc07900d2))))) (q (q (q (q (w 0x1fd4119c6950636 0x38c25242638fce 0x1d4c13d81b084ff 0x88c31e86070406) (w 0xbac39187550ee6 0xf5452e872b05c6 0xf9c231852f128a 0x118c242848709a2)) (q (w 0xc6c3d786b884f7 0xa4e353869513be 0x1eb442985070fc9 0x9ec05d87a90526) (w 0x1a4343851f0a26 0xeca03cc1f900f2 0x8843d041f980a6 0x1a429880788443))) (q (q (w 0x2f6413286ea80f3 0x121c3b4828306ae 0x118c2978155090a 0x6b434381cf04f7) (w 0x13d20e7c46302aa 0x120c53a84c9165a 0x2f843718765039e 0x9ec05d80bd016a)) (q (w 0x1a1c03c8155035a 0x1b7203cc06908c6 0x18fc3af84a501be 0x2720e7c3e709ea) (w 0x16b43a9427b81be 0xf540bd866d0822 0x20d4437875500ee 0x1c37480890dd6)))) (q (q (q (w 0x7ec171810504f6 0xf9c13084d117da 0x118c3438485090e 0x129203bc867029e) (w 0x235c371810101be 0x73c28d851d165a 0x121c26883e700ee 0x2fb434381fb090a)) (q (w 0x31e203bc46304c2 0x129414d80898306 0x118c072852f0356 0x222080c0b504c2) (w 0x394252829b010a 0x1b8c5f0826108c6 0x120c6848531016a 0x2ec343876b0202))) (q (q (w 0x1a403b8be10eca 0x118c1308bed03f6 0x1de034851f00f2 0x21653a84c909e9) (w 0x118c04281010905 0x2f843b280bb02aa 0x2cb454c8d1a810b 0x2f8437180850a36)) (q (w 0x1dc0aa8867016a 0x1e413081fb17da 0x1de03484630d0e 0x1e61be80530761) (w 0x34a2042c1830b59 0x226252898d0752 0x2661ad86eb0132 0x9aa080c5310e75)))))) (q (q (q (q (q (w 0x1ce404c80030592 0x1c6c1ea870b0e2a 0x121c1f384d10e9a 0x14bc2318687090a) (w 0x4163858d228133 0xd6c205840503f1 0x6b4082873f0e9a 0xf9c04c80050002)) (q (w 0x1a1c242848709a2 0x26603b806908c6 0x27607880dd0139 0x7400b8083036d) (w 0xf5452e809d0dd6 0x26429783e70e9a 0x1214243806909a2 0x9fa00bc4630d0e))) (q (q (w 0x1cfc385408386fa 0xe41d98d3106b6 0x102c20284a50066 0xe425240338002) (w 0x1c2c1be80531a62 0x4019874d11ae 0xcc00b81008067 0x121c268848507ce)) (q (w 0x118c03480770d0e 0x344a00bc0690a3e 0xe0c685409985e2 0x1e40718c63094a) (w 0x2cc05c8a15035a 0x1c7c52e870b0e8a 0x1e624084630e9a 0x1e2078c1031a4d)))) (q (q (q (w 0x139428980f109e6 0x9f2078c52f0992 0x3c411a807909e6 0x1dca03cc4c90a5e) (w 0xcc46940f183ce 0x222081c5290a5e 0x235c04b870b0e2a 0x6c08189450066)) (q (w 0x1e9a044c5290a5e 0x2ebc3f44105955a 0x144c3d481050fce 0x8d411f8088820b) (w 0x118c03c8483020a 0x8cc3e840798d0e 0x1e62044c7dd0f9e 0x1e40448105921e))) (q (q (w 0x165203cc0af0a26 0x2cc50a40898cee 0x1a429880788357 0x1a428f801700ee) (w 0x9a46a38c9e802f 0x24c43c184a50306 0x1e623180e50a5e 0x27608182690139)) (q (w 0xc1a78d3f070d 0x297438f809d0e8a 0x39429784a50066 0x121424383e709a2) (w 0x1652019c4630d0e 0x37c4f7409d8b82 0x334c6898c608207 0x4fc63c41cf846a))))) (q (q (q (q (w 0x4c1da41f98036 0x6ac4298d26847f 0x73c0fc848309ca 0x24c408181810306) (w 0x394252868705f6 0x14bc294873b08c6 0x190a019c0330a62 0xcc00b41cf846a)) (q (w 0x27200bc06900ee 0x6a400b40338afe 0x5e0d480690a3e 0x1a204ec1e313ed) (w 0x1e5a0fcc1a90a3e 0x4143ca426b856a 0x9ee0c08930820b 0x1a213fc6690f05))) (q (q (w 0x1de0d480770202 0x317a080c1ab090d 0x2aec66b8a7d19aa 0x5c34384630af6) (w 0x277c11a80988357 0x1e5c55686950f4e 0x1a42898d430f52 0x6a403b848503f2)) (q (w 0x2eb204cc68708c6 0x14c404c42938c06 0x14c46a481a900d2 0x327a04cc1a900d2) (w 0x241c04c81ab04f6 0x118c03b848306a6 0x1a420580170d0e 0x9fc53e41ab8352)))) (q (q (q (w 0x5c343846314ba 0x132404c81f900ee 0x129200bc1a900d2 0x118c07285290356) (w 0x6ae04c81a900d2 0x13cc50a8079090d 0x24c400b81030302 0x1a1c231852f05f6)) (q (w 0x6ac264809900ee 0x1e4c00bc1a900d2 0x1de35683dc80d3 0x1e62af89d714c5) (w 0x26634a831f1381 0x2ec3d08c470f21 0x126c23d80af1922 0x147c24285830a26))) (q (q (w 0x32420d5c68708c6 0x121423d82210176 0x1a1c231849b0a3e 0x2ff20d5c1ab0a26) (w 0x21dc44c8c0f0d56 0xd1443d824103d2 0xcfc18a887683d3 0x6ac3cc41f9868a)) (q (w 0x19d413783228357 0x76413980ee8443 0x2f72077c69517ce 0xcb4081427b94b6) (w 0x6c59686fd017e 0xadc03440bf8276 0x40c67384a484ff 0xf5417d80e51262))))))) (q (q (q (q (q (q (w 0xa5629785290207 0xb2e16f82e50e41 0x233c3118c550d71 0x6c14a42cd8d22) (w 0x6ac242848306a6 0x277a14ac4630d0e 0x31e4348803d126a 0x1a9c16642d18f4a)) (q (w 0xa5614a8796859b 0xfa414c832f0c85 0x31a414680bf04be 0x9e403c813b0aa6) (w 0x1a414a87a302d6 0x120c242801b015e 0x146c34384630f2e 0x167203cc1ab0a2a))) (q (q (w 0x24c205fc5cf0bd6 0xfa4168863b0b4a 0x144c081813f07c2 0x118c24184850036) (w 0x127c3d481ab0d0e 0xe0c4c68b2a8207 0xf4426382cd0f4a 0x1ea4289849f0206)) (q (w 0x118c24184850036 0xf72081c7a10d0e 0x40c42542d18bee 0x1e9c03c8d430166) (w 0x5ac2418347017e 0x121403482950f46 0x40e23186870f2e 0x8c4073822b0bd1)))) (q (q (q (w 0x104468684a50c76 0x40c1e7840b080a 0x1e9c03c8d430166 0x120c00d8347017e) (w 0x1e5c3d1816b090a 0x1a40d5868708c6 0x2bc3ad4079852a 0x1e603c8069108e)) (q (w 0x2fe3c880bb0f29 0x1aec036806f0bfd 0x180436b41038236 0x50c4d8878c8357) (w 0x2e043d0422b8256 0x2d4a14ac847017e 0x147c14a42d38ba6 0xaaa03cc7a900f2))) (q (q (w 0x58c18f800f032e 0x9b447488ef14ce 0x4c43c643138d2a 0x1e66a48078865f) (w 0xeae121824d03b1 0x1b8c13282df17e1 0xece24383570af6 0x299a1e8cbdf0fed)) (q (w 0x5140fc43d382d6 0xaec3ef440f8572 0x2e1439d441184fe 0x1f3c15c87d08887) (w 0xc4c3c844118822 0x1e543cb827f0f2e 0x1e422184ef00d2 0x90412480ee8627))))) (q (q (q (q (w 0x3be353831b067a 0x1e6442f849b0f2e 0x2172120c069002e 0x1e6c64f83c30766) (w 0x2f844498347074e 0x346421584031532 0x126c25f86870aba 0x12841b9854d08f6)) (q (w 0x4d427684e708c6 0x128401d8069170a 0xc4c120882b08c6 0x92603c8b2900f2) (w 0x277c49984230a85 0xece2f988448627 0xc7a221c13d1209 0x1d6c3cb449f9206))) (q (q (w 0x211c259c0af00d2 0x131e06187908983 0x2ca43ca870f0981 0x87443e44c180f2) (w 0xdd409f8100899b 0x406275868708c6 0x1c8209fc2490f41 0x2ca4120437585be)) (q (w 0x8ac3d3424180f2 0x76c1d981f11872 0x1e8a115c507108a 0x14dc1ee85f713b6) (w 0x8ac18f89df0a7a 0x21142ef82950902 0x2fc37186950a0e 0x2bc04b80bd0f2e)))) (q (q (q (w 0xec09f82790d0e 0x1e441584630942 0x4fe12484c10482 0x118c09f870f0909) (w 0x1e603c8b290d0e 0x194209fc2250595 0x8ae2e48617049a 0x1efa03cc0790f51)) (q (w 0xd5c469424189de 0xa5630386408493 0xcca1d9c26d1791 0x133e17c84c1844e) (w 0x13465e4867f0f0d 0x412269c53100f1 0x1e428e80af1652 0x14562ef858889eb))) (q (q (w 0x19c4645857b029a 0xecc3d287a313fa 0x20ac06c879707a6 0x139428e87990d0e) (w 0x1e423184f5090a 0x1e5403484110d0e 0x104603c851d1652 0x145227ac0e51321)) (q (w 0x1e9435b85298af6 0x27c3d183b3191a 0x19c468f83d3029a 0x1e843cb840f13fa) (w 0x1a1c08282bb08f6 0x1e8a208c41100d2 0x13d420842498492 0x10463ca879900f2)))))) (q (q (q (q (q (w 0x6fc0e385cf02ed 0x14be1a78bf489eb 0x8fa2a1c3e314b9 0xe1c3088487086a) (w 0x1b843a4877f06aa 0x1c4438a87170e3e 0x10342d28203031a 0x37c3638cb30d3e)) (q (w 0xec00b82fd10e6 0x20ac34384630942 0x289c3d240df80f2 0x294c2bf823f8f4e) (w 0x1e8c0b585d10b32 0xf541a983e107d2 0x6c29786eb0f36 0x2f7c3d14355868e))) (q (q (w 0x182c361457d8f4a 0x1e9413f83b28c0f 0x15ec53e427f8f2e 0x118c25984868c27) (w 0xe041aa44b38d0e 0x1e44a1827f0d3e 0xec06c8069012e 0x104441584630942)) (q (w 0x1e8a1aac4d30966 0x1bac3d383571626 0x9fc34e8d4d116a 0x36403489430606) (w 0x20ac23184a10076 0x211c1f384e509a6 0x12cc03c841106aa 0x37c269882b01ba)))) (q (q (q (w 0x5da06fc41109a6 0x70c50f809303da 0x37e06f879483db 0x7b6032845903d9) (w 0x18f213fc44b0ae5 0x103c3fb43558c16 0x1342208c1990f76 0x183c1ba44b38b92)) (q (w 0xf8c1da838705ca 0x4fc3638d4d00b2 0x1d7c3cc8d090606 0x1bac20786f10e8a) (w 0xec37086dd0dd2 0x2d405d80bd017e 0x118c41584870942 0x9e403c80170d0e))) (q (q (w 0xdd62a684d301be 0x9e405f840f0f31 0xec375890c89a3 0x121c25080b5017a) (w 0x1e434384631056 0x1e5a351c4d301be 0xdd635187a106ea 0xf9c17383031aa9)) (q (w 0x1a7c5e246a38a9a 0x10462a6863f0822 0x40620880dd0201 0x2c4c2e785eb0111) (w 0x37c35180788113 0x104626984630942 0x4021e8c3d111fd 0xd341bd83d10572))))) (q (q (q (w 0x36424083a5069e 0x118c250803b06e6 0xf4620787908203 0xe04124440f8f32) (w 0x2d4c3d280dd0bd6 0x1e6c12a84b30ba6 0xec1b980d90f4e 0x118c25087990572)) (q (w 0xaa40cc87a48493 0x327c20686c705e2 0x9243cc82b90b42 0x1044080840f09d6) (w 0x20ac06c84a10076 0xf9c269807908c6 0x5dc0e0410186ea 0x25a4363417792f6))) (q (w 0xf9c3a682e505ee 0x103e34f89428493 0x15f2124c3810491 0x118c250837306f6) (w 0x411869a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(11,5839167529),(15,6789194545579405975685),(25,1085497268072390852),(35,13825794191),(52,11275001941),(57,108313439240333),(59,140204578554060),(60,8456429653),(65,47834259333127),(66,495452588557656105),(67,33247747683392912806502438),(68,1085493419043225769),(76,1148550411030290604),(78,727939572700668332719173083142),(80,108312298430598),(95,98966516178965),(97,99516339626118),(106,116560313417877),(107,139653010940118),(111,5839167540),(119,9408803354027350220969),(120,490947341005209676),(123,9224371956933029240979),(126,4624934149143186556485144841265300),(128,68008829622813338928586806),(129,619042563604573192701089054865),(130,81368155865140),(135,118478493701241618152095750),(140,8117535783463230546077),(159,222105711321105),(187,574473093789347045242760929446),(197,17531416839961858464342022),(213,140202632265839),(214,391858250309730311),(220,125358621237405),(222,109960826789897),(231,508966136890007593),(232,288262265076285468),(242,722992045518114597826852093956),(244,8301904129064598577312),(246,315819924064550631321963860228405730713745),(248,8744747577974843482260),(252,869295895434567840),(253,382836208453361669),(256,16175038564),(258,30239925592079),(265,1013428127551529110),(272,9408839382274479136947),(274,4362461201),(277,9408924974859943256233),(279,18611017558423014092934938014148599854),(281,140202632290487),(284,1125962035759685649),(287,1080990362929823824),(288,9371648620262064889941),(292,172880558113059257025863032264905168732213),(295,106115355779217),(305,9408866420359413891126),(309,106115288703030),(315,1108009767241474195),(317,88859848212345678522023959),(318,4169396558455630069788),(319,8892344075504718569632),(325,828762948898160788),(329,4685981958110337048617),(330,508963388110798895),(340,855785096552431766),(344,9076653869361651949718),(357,222105711321134),(358,1148544913673797850),(360,130307497607374),(361,8892393616748611764393),(364,1108009767241474203),(365,972895731307806868),(375,261237368777179164),(379,1819524072808636460),(388,8523595835),(393,9408947486260138262718),(399,140200551833772),(400,9261094287951093137558),(401,9408947485158881575094),(407,9664208929),(426,572019282331172911),(442,6235418379513634521142),(454,74357719601440902302261449),(465,591805464962424588981524570308),(469,132503634845865),(473,8523224525002711048342),(478,454914694218948649),(488,1013416031312748572),(489,125906363785385),(490,224306412503116),(492,1144037465621381325),(504,66801121450496542247518344),(516,436900846203305999),(519,69825095983169),(520,55314591670252398004740165),(521,572019280922140745),(527,9076770979996205965462),(545,508960090515578897),(580,50583239688212),(583,125359158239381),(586,972894631594926228),(591,77077913403060406514606263),(598,999917878962077846),(608,508942496181903392),(611,99515802632220),(614,105015239254048),(615,508942495712141344),(616,68008829622808939338309653),(617,6376054869),(619,17114341557),(634,4888516330822665503396764843049092),(639,8302007727800893153481),(650,1067416890140016676),(660,1067416890274258980),(662,572004986935435337),(663,27203967239142594794635270),(673,3542193746401039073308),(674,1071984270166769830),(676,123314160279890963483697184),(690,74357239909522245437104278),(699,8302025743848065728657),(720,55617339886213690410459230),(732,9076770979995400183955),(734,454893802491289620),(765,8449626711987856973988),(771,572024230469156911),(777,4280108551393277263949),(787,1148524020670062645),(796,490941842843090993),(805,999917878961954963),(806,85768417296476),(814,3726625148993387438100),(815,508962288800735305),(824,869295345544569001),(855,140204578291884),(856,9076816018191838306482),(870,1085493418237960368),(875,140203706269886),(876,105011884277854),(878,213856219611140),(879,4280081520999218257940),(880,216055242866692),(881,218254266122244),(882,106115221545127),(883,213858904293420),(884,222652312633348),(885,224851335888900),(886,7748447747163028619411),(889,3350793),(892,3763586205431351590988),(896,3318043),(899,3219749),(900,3252517),(902,3350821),(905,3252519),(907,3350823),(908,216057927548972),(909,213861052039244),(910,217707194990636),(911,216060075294796),(912,222105241501740),(913,224854020571180),(914,167679415926828),(921,3350845),(923,8523251547150365327510),(925,8456241204),(929,3187015),(931,3252551),(932,3318087),(934,222657145061452),(935,224307217989731),(936,217709342736460),(937,222108194734179),(944,74357498236005667501957255),(947,121502545084448),(948,486444288650321940),(949,47833118335029),(950,486444289657053225),(953,4021840617514677665836),(956,14610325770565971460142),(957,75866884406893704238850142),(960,1013427027636813958),(961,47833118335026),(962,8560329705973257527462),(963,8560329705973257527465),(964,123709555384468),(965,69824827285557),(995,9371909852130196578344),(1003,15302295669),(1004,8855473082259450224692),(1008,900819985864597567),(1043,463922444504809545),(1045,51682885672982),(1046,140200686117036),(1047,69825297276990),(1048,9408812373322977894601),(1049,463922444504735766),(1051,1071984270166614182),(1052,572024230469492798),(1053,67624126308374),(1054,69825297047574),(1055,51682885394454),(1056,34088551882774),(1057,47832917008437),(1059,50583374045204),(1060,1679557),(1062,7969952822025367224453),(1063,968391031363379333),(1064,60480052568134),(1065,2089180),(1066,140203907653852),(1067,201766424133708),(1068,1802366),(1069,4280099535397795209252),(1071,101709120978984),(1072,8338387735762541396008),(1073,74357498236005668642955430),(1074,8523368657784919367830),(1075,30240126828564),(1076,572017632124526614),(1077,1085473625820561577),(1078,101716972797992),(1080,2089196),(1081,572024229194113079),(1082,104466155454618),(1083,106115355779241),(1084,30240126607365),(1086,105007722922016),(1087,9223880996944351723552),(1088,16175112412),(1089,137997232881726),(1090,3320765255823988736044),(1091,7932928714643804070023),(1092,101167217746067),(1093,117110337872019),(1094,968384434159108228),(1095,1013430876867567764),(1096,9408668240540568223894),(1098,9076653869361651695763),(1099,522473086676000804),(1100,14765400238),(1101,972894631594533012),(1102,574473094970082794893887996036),(1103,8412584593506855878816),(1104,16175038669),(1105,16174915741),(1106,7010591510958125162646),(1107,522474188402360356),(1108,1802349),(1109,69825297342526),(1110,609133602681357522099328303254),(1111,123709756727450),(1112,1013431976446263501),(1113,522464290582978580),(1114,572019281996005438),(1115,16779059357),(1116,572019281996062790),(1117,1085495067505172649),(1118,572008835561480214),(1119,7932928714643804045462),(1120,101167352160404),(1121,72845197092194933510815880),(1122,571992890495352870),(1123,8560320698775009566884),(1124,33854018585810625662386222),(1125,69823350833184),(1126,69825498456112),(1127,140204243271902),(1128,3726625153942532038697),(1129,3320765255821304053764),(1130,35062649252997232725401638),(1132,572010484829143110),(1133,1044961022799618244),(1134,1044961022799618212),(1135,1108009767241474226),(1136,34088551882790),(1137,522476937181552708),(1138,486444291267928132),(1139,9224412492627606724791),(1141,454892702644117542),(1142,100617327853740),(1144,571992890495377446),(1145,522471988305362964),(1146,1108009767845642418),(1147,436895898602479645),(1148,69827176415287),(1149,454917442998018089),(1150,1085473625417900192),(1152,62129655373895),(1153,1085498367650955437),(1155,454914145604223049),(1156,574464934056645516158470684704),(1157,4280059002999135305748),(1160,1783487578738401321),(1161,14647138180724011745284),(1162,101167352160420),(1163,571996610207115187458072174742),(1164,508960089106333704),(1165,74356059178275094828253334),(1166,495452588020785190),(1167,9408965512754617892927),(1168,454910296977907782),(1170,382843355278901268),(1171,1044961022799356068),(1172,69825297104947),(1173,436900846605959197),(1174,609126650398519927660924878935),(1175,1126004372998119578),(1177,140204243271870),(1179,8560320698775009263749),(1180,9224480046622218576019),(1181,35737819324454),(1182,1062972671590498460),(1183,4280099517803394310164),(1184,9076811516241478590614),(1185,69827176357953),(1187,1085498367650930864),(1188,572024230469492830),(1189,139650863194285),(1190,106115691372716),(1191,14362534021),(1192,74357239914028594649227462),(1193,8523409192380991725769),(1194,65289853518034010883276933),(1195,972895730301067411),(1196,454910296507842580),(1197,8302025731200729120908),(1198,9408965501208202059959),(1199,454910297112084500),(1200,60480052568102),(1201,1026923531727184040),(1202,9076694401758298259591),(1203,1144046262788087982),(1204,38387490413869084560539692),(1205,8781695141208258961583),(1206,572019281996062758),(1207,67627347927110),(1208,1013428677173125280),(1209,2048109),(1210,8892344072205848141984),(1211,9076870067985174544455),(1212,508946894630821896),(1214,17114505244),(1215,131400163344478),(1216,1126023611901165700),(1217,869295895434494097),(1218,9408708773487305965734),(1219,544758000333760907440483483684),(1220,101167217582213),(1221,16779190501),(1223,9076843046387410083975),(1225,124806919266468),(1226,9408965512751396298927),(1227,8302021240249378193558),(1228,9408852906269715513494),(1229,360328106927792145),(1230,8523224525002509566087),(1231,8523251547150365401238),(1232,70126220906302428157116551),(1233,8117382625336402681924),(1234,572019282331623472),(1235,8117310574342186369157),(1236,56631627399206),(1237,14764957805),(1238,14765367461),(1239,131951059410985),(1240,508942496181780497),(1241,1148550411634352305),(1242,7859218307238809895077),(1243,72846304040972138493051015),(1244,131954818285649),(1245,1013428677710069908),(1246,8892375604550803497161),(1247,9076870068535266418886),(1249,1130533264211607716),(1250,1062975420906373284),(1251,7859137233649826865285),(1252,63777626210742464689619076),(1253,8892344075504718643407),(1254,990909030103941189),(1255,9261305965378909757502),(1256,101167217918085),(1257,3136320334185749331972),(1258,508960089106317320),(1259,508960089911697440),(1260,6789217026189180969028),(1262,31131979875570177766735876),(1263,140204243140798),(1264,1026941673669042344),(1265,4685981958111746252841),(1266,69825498669118),(1267,1837530776884428881),(1268,9261373529272213880982),(1269,1639370194458222636),(1270,53332421550112),(1272,522470889196527684),(1273,572010485097168925),(1274,572010485097603104),(1276,140202632470718),(1277,72544293960510360868069524),(1278,106115154485412),(1279,1080994217999442092),(1281,1802427),(1282,887303695062114436),(1283,35737819283488),(1284,122604070322238),(1285,138003675603006),(1286,463924642386993193),(1287,69826371133495),(1288,65289669037080275546341511),(1289,972894631594926281),(1291,508960090381475872),(1292,990861744392740958),(1293,69822679752751),(1294,247725470047715335),(1296,995359295028215828),(1297,9076667383459068944534),(1298,8523620411),(1299,572019282331623504),(1300,59380406452260),(1301,53331683303456),(1302,15053052124237241376800),(1303,990910129817329812),(1304,522471438348148791),(1305,463926291318824992),(1306,9408965508355497582782),(1307,508963389318750249),(1308,69827176046639),(1309,69825296998447),(1310,72846488431829686724542526),(1311,4132561614353581309996),(1312,1085473625350774944),(1313,4132561616003654074417),(1314,90712461066248),(1315,33852284393686771224117264),(1317,1040453574143418569),(1318,8412706195644731531432),(1319,25390246441303524251942918),(1320,106115154485396),(1322,118209782145156),(1323,247725470584791078),(1325,56631425687559),(1326,3542193746400837730332),(1327,522476937315917860),(1328,59380540940324),(1330,463924644199129120),(1331,100617462030500),(1333,105007051849766),(1334,9408924972660920287408),(1335,522476937315917892),(1336,14610258205025279508553),(1337,74357498236005668642668679),(1339,120958427103380),(1340,69825297080375),(1341,69825297129531),(1342,4280099542544755081293),(1343,9076870067985376272585),(1344,990910129817288852),(1345,572024229395554336),(1346,108312969494662),(1347,8892398121995291893892),(1348,22542538678277),(1349,1040449725718405270),(1350,7932969250889076744342),(1351,117110136283270),(1352,999917878962077719),(1353,972895727079120967),(1354,972895730300346391),(1355,901254504443870099548657999913),(1356,1837521980522930254),(1357,972895723387936791),(1358,69826370846779),(1359,1148553161084772559),(1360,17114734765),(1361,179776191578188),(1363,571992890025566240),(1364,74357830281905344559374511),(1365,7969961829224622252167),(1366,140203907596471),(1367,314465183056012789434441646124),(1368,522468140417458244),(1369,129757137453228),(1370,69824827367479),(1371,9408947495606255362220),(1372,14905473675745324285998),(1374,70126220906306276918108296),(1375,16175112379),(1376,137455128232110),(1377,67103352950434537419497510),(1378,1824027674583752780),(1379,70126220825214540153864254),(1380,121502545199136),(1381,132504104681649),(1382,436900845800652817),(1383,140203907358911),(1384,463926291520200745),(1385,9076798001593969721415),(1386,9076798001593969074199),(1387,609136625549340423124380074134),(1388,1085473625417711761),(1389,981902929958609095),(1390,959366236432547972),(1391,8560262142083443769477),(1392,574473094970082798742581878982),(1393,77078245480486929828659406),(1394,9408920467961177366734),(1395,8191327264457543311495),(1396,8523395679932774531204),(1397,140203907522765),(1398,1112514464635592872),(1399,436892599463739424),(1400,1067478469435760772),(1401,53331616145440),(1402,12027664488512367419431),(1403,463906499438460975),(1404,463901001544548359),(1405,56631426162767),(1406,109406776270916),(1407,1148538315999994054),(1408,1076486768202145926),(1409,53332488675360),(1410,515044718053547161499015979150),(1411,436900846606229533),(1412,553999385324347465),(1413,8302034751047723458720),(1414,1918587497101152796676),(1415,140203705950380),(1416,137454054793377),(1417,137455128584412),(1418,6789217026189180969033),(1419,4280131069391414042660),(1420,454910296508121096),(1421,8892375604549595537584),(1422,1067416890140016708),(1423,508960090515644448),(1424,4990042280206309504225034221305990),(1425,508963389319012425),(1426,572019281996030017),(1427,53332153114679),(1429,30225949719762040749342724),(1431,1067422938259316784),(1432,69825498578973),(1433,572019281593180192),(1434,572019281593180189),(1435,8892375604550803300525),(1436,508960090515800137),(1437,53332153073729),(1438,1062977070912282788),(1439,9076770979996407218326),(1440,17114505373),(1442,129748882407456),(1443,572019281391935567),(1444,1148524020603748525),(1445,1031445275377049801),(1446,4280108551393277190180),(1447,8449622216635707965641),(1448,15839535317),(1449,8892393620598513279152),(1450,1013416031379972241),(1451,8892344075504382976160),(1452,990910679573217413),(1453,66498779337637093843304582),(1454,62128917299217),(1455,53332488675357),(1456,8892344075504718635209),(1457,8117540287063193264261),(1458,8892344075504718184593),(1459,35737819324438),(1460,9408884439714182586569),(1461,1148555360108077278),(1462,8781695141208057897161),(1463,69823350833169),(1464,1148550411231813822),(1465,8523368657784919343254),(1466,70126147164355531113824388),(1467,1031430429688012948),(1468,1031445275242569876),(1469,1031442526463664276),(1470,137454792908957),(1471,17114636461),(1472,17114603677),(1473,8302034751047723122833),(1474,53332622934081),(1475,292768063391268881),(1476,9076798002144061571207),(1477,53330676531248),(1478,53330676473904),(1479,1085495068914892964),(1480,1013430876933709905),(1481,1085497815747567748),(1482,118211795853513),(1483,1130525566757953671),(1484,62126769496081),(1485,8892393620597372362921),(1486,140201759989950),(1487,74357129233564152391417988),(1488,15839494355),(1489,8781695141207319584934),(1490,571992890495352854),(1491,571992890495377430),(1492,508967235931873297),(1493,9076798003793396162695),(1494,508967236401635369),(1495,17114734821),(1496,9408924972659309617328),(1497,1085497268139319472),(1498,8892362086054467592393),(1499,8892393620597305114799),(1500,67405584369311056089612424),(1501,4990042282019735149658621567631494),(1502,9076798003793396162710),(1503,1148541614467588279),(1504,1126020860705636400),(1505,7932955736241568268438),(1507,1013428677710069956),(1509,30829748465705265861550086),(1510,65289853509024612403519621),(1511,586853704731496090487578239174),(1512,3800452665381587591190),(1513,1031427131354554537),(1514,8523251547150365376678),(1515,9408911461862038323398),(1516,1837528577726980174),(1517,38386715538020300621275180),(1519,1040457421293019305),(1520,1842018980395655174),(1521,959366236768223379),(1522,123709689569481),(1524,53332622778385),(1525,131957436235919),(1527,12027736547755672788998),(1529,69824827367446),(1531,53332622876701),(1532,69825498677277),(1533,69825498619933),(1535,1044961022799421613),(1536,140203706343614),(1537,140203907670206),(1538,121502545199184),(1539,140200484135007),(1540,1067469673342738564),(1541,9261373532570748764310),(1542,1004372544080191591),(1543,1031430430090764457),(1545,8449599694789079015572),(1546,121502545141792),(1547,9076653871010986516646),(1548,131957302001805),(1549,1130524467044843668),(1550,16778961053),(1551,172882717966555728109441203710819926450182),(1552,12839352759550854438940),(1553,4685909891720273322016),(1554,114905475432480),(1555,140203706032311),(1556,995412079304810661),(1557,1148550411634270380),(1559,1085495068646285488),(1560,123709488275604),(1561,132506520920221),(1562,125908377051293),(1563,8855464097052643008660),(1565,463926290647785513),(1566,4280099517803394138117),(1567,463901001544704022),(1568,1794205),(1569,9224480048822248685746),(1570,9076870068535266394151),(1572,3959873574),(1573,463901001477644326),(1574,495452590638293065),(1575,544757998046121431976292982854),(1576,1148542163887775922),(1577,16175038637),(1578,123709890969806),(1579,15101305038),(1580,4280153587390423343172),(1581,9408839397120100843670),(1582,30239120080915),(1584,1918587496001439842308),(1586,139652338819167),(1587,8523538487),(1589,62127776063527),(1590,123709488275652),(1591,34156213138218936416452684),(1592,999917878961578119),(1593,2353039319001465177594693394219044),(1594,69826371084375),(1595,572017629976780822),(1596,30830486416546749686530052),(1597,53332622811168),(1598,16118796218248538728711557996649717792),(1599,30829305680793252013326340),(1600,191870819483724),(1601,28110846098320300186370076),(1602,1071983720276615337),(1603,27203967239144242988359686),(1607,2656412220204165152772),(1608,12953042996),(1609,508967237542551600),(1611,121509860966557),(1612,14832746653),(1613,869299193499590801),(1614,828761848245461126),(1615,30830929165428868883472390),(1616,495452587550908438),(1617,463904850171043881),(1619,69825498677328),(1620,4827785482278566801817606686490711),(1621,954875284611965077),(1622,423386199232012307),(1623,69823350833181),(1624,51682885550135),(1625,572008833883758630),(1626,1013428677844312197),(1627,414377899526103077),(1628,4280131070491999248425),(1629,63778453209133),(1630,33551012259561783922475052),(1631,224854490390574),(1632,31131795439656287464644612),(1633,3800484189480675614761),(1635,135802035544228),(1637,4685981954812607651913),(1638,34156176249234388490338350),(1639,950323299224297492),(1640,572024229798355023),(1641,26391030702085),(1642,4280099542544754745349),(1644,69826370871355),(1645,68010268698602296885641361),(1646,143617668984422448746939432964),(1647,14610393325660497461292),(1648,62129789599789),(1649,454907547997511750),(1650,436895898468458528),(1652,30829748429675369062522886),(1654,52232104517700),(1655,572019281995808830),(1656,3431328597536392921092),(1657,15839535261),(1658,105009199374389),(1659,8892402629996791070865),(1660,572019281593114665),(1661,67627347927078),(1662,572019281996005414),(1663,33551012273072582468943916),(1664,53332152950839),(1665,56631426015279),(1666,62127776071725),(1667,14647097629632178044934),(1668,1567305453124837404),(1671,14905541204447343149085),(1674,1819489987142754345),(1678,88859811120683203371794438),(1679,7822288782598394314898),(1682,1062970466862219358),(1686,106115624075313),(1690,122106193546838133239447581),(1691,1031448572636536996),(1692,288262265277628444),(1696,17114603548),(1697,8456503324),(1698,2048093),(1701,72846304040972138493558980),(1702,15053115172981817532478),(1704,436896997912928321),(1711,572019281391763503),(1714,106112804634676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696908,get4 s2696908 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696908 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x139c1248d51193d 0xec1f38a7b0f42 0x92641584630942 0x17ac5e7812b1849) (w 0x1e9c35e85d311fa 0x1e843cd879909ca 0x92423184a106e6 0x126c25f80790822)) (q (w 0x134c1ba810108f6 0x9243cc82b901be 0x40406f83750822 0xd0a259c07909a6) (w 0x190409582f1043a 0x100c206855d0d8e 0x1e6415c85a1193e 0x9243d084e70966))) (q (q (w 0x128401d80d907ce 0x37c208882b08c6 0x1e426983750202 0x49426a41018f2e) (w 0x307c2978d4d0cca 0x2d424183490a5a 0x1214250803b17c2 0xf1a092c4630d0e)) (q (w 0x116403287a30ba2 0x4fc6a6878d06a6 0xdcc1a384d10606 0x2fbc2d08440827f) (w 0x217c099840307c2 0x1e845c2855b0aae 0x1d74092879b027e 0xec5f086e90e96)))) (q (q (q (w 0x2d405e84830942 0x1a1c415884701b2 0x4042698079002e 0x1a43cb846301be) (w 0x1a61f183ae802f 0x5c06f878b00f1 0x1e65658340802f 0x297206fc9670b6d)) (q (w 0x15e42dd410187ce 0x4fe0b38926824b 0x2e12124c61b0b6d 0x64c0e343438a3e) (w 0xfcc2b943758486 0x1046301896e87c7 0x762220c5f903b1 0x82c5e98993124e))) (q (q (w 0xcea231c1c50392 0x5ac231433b8282 0x165c0178c0888c7 0x58c0ec44b38b32) (w 0x12fe144828f04de 0x31ca268c1870b51 0x180463744d38cc2 0x15f66358c7e8a5b)) (q (w 0x18fe3118691119d 0x1a8e5bb89930965 0xd52352c16b198d 0xdec45c4355844e) (w 0x1bde4b2800e8deb 0x221237ec4510cb1 0x198436246ff82b2 0x1c2e21f86408e07))))) (q (q (q (q (w 0x57a387c43507a9 0x1bc2394c28305ca 0x40424247078e0e 0xc0c45a4101890e) (w 0x2afc1d58bb28e57 0xf72396c5cf0bd6 0x78c0e8472f88aa 0x17cc4a6833c8e63)) (q (w 0x3ba39ac2b904aa 0x10d452e40ef8572 0xb3427c86b88e7b 0x83444c42cd8d4e) (w 0x128c06c85a0841b 0x1cfe0aa85888b43 0x1b543aacb7f1059 0x1b4c21189de8eaf))) (q (q (w 0x15a44f047598d4e 0x1c4c488475b913e 0x1da23aecd1d036e 0xdc41e347659152) (w 0x1dfe2f9882c8efb 0x195a3d7cacf1805 0x21241b647cf8c32 0x17042ca85970062)) (q (w 0x134a3e8c57f0bd6 0x1b1c362860b0c12 0x1dfc32844d38612 0x1dfe4d986171806) (w 0x1f9e1b281710b31 0xd7c1ee84470cb1 0x19dc2ca86a91596 0x1fa62f5898b157e)))) (q (q (q (w 0x15143f5c601141d 0x1fd6107862a8fe7 0x16ea414c6ab125d 0x25345ea40df81be) (w 0xaec13681990ce2 0x1fa62e687e89057 0x1b3241ac6711299 0xfc03346cd88ae)) (q (w 0xae40c8817680cf 0x211655f8aca82ef 0x1a8e15d816b0d45 0x236a115c5f30455) (w 0x111c3e7484786be 0x21762f981d89097 0x19dc3558aa90d7a 0x18641c6486f8d72))) (q (q (w 0x21ee30f8b0e871b 0x224e35484fd0d75 0x19dc3558aa903b1 0x235e35483dc913f) (w 0x24ca46dc5c11679 0x1ba416548e98c56 0x1106355844091df 0x23fe2fb850f0d69)) (q (w 0x110635c84410d79 0x1af2474c75911d1 0x24160ec85fd8bfa 0x2462486c5f90d79) (w 0x89c165490f80a6 0x248e28384409233 0x143c229806f07fd 0x11e2493c5f706be)))))) (q (q (q (q (q (w 0x239c16e80ab09be 0x14c0da40ab84e6 0x137e0158a0488f3 0x316a473c4bb12a5) (w 0x9b44e349318a7e 0x251634b8a7e926b 0xeca4a9c4b71969 0x1a6455443b3856e)) (q (w 0xe362e3838c92cb 0x2b5a4bdc68d1879 0x1a6c456498d8d2e 0x26463458cd4915b) (w 0x7e20f4c2bb03d1 0x14945ae41f98572 0x242e347890a9383 0x312a110c26d0441))) (q (q (w 0x1a2c2c549c7830e 0x1dee33d877a93b7 0x7b24f7c68b14f9 0xdd42ff41ed8286) (w 0xfdc1b783c1077e 0x5d413781d90926 0x164c5ad800903de 0x19ec35d8681092e)) (q (w 0x334147850d0512 0x6e661a81b886eb 0x234a1dfc34d12bd 0x21721e0c43500aa) (w 0x164e35c86bd0d56 0x217622386210cad 0x215654f8c5710a9 0x193a469c5310e55)))) (q (q (q (w 0x79c31e43a38746 0xebc1e083b08c9f 0x257e09d87908783 0x29dc35581ef01f9) (w 0x15ca07ecc410d7a 0x2ec3e949f7889a 0x3f435c4a018f62 0x33342c340fd8a0e)) (q (w 0x28565508c2a940b 0xdb250fc69d1285 0x1b1a1dbc3b707de 0x224c1ee4a498606) (w 0x294e1ca800e9127 0x8ae601822b063d 0x180415982f10d8d 0x3642dd85450cfe))) (q (q (w 0x1a6446c84a306e6 0x13941a14a598a3a 0x298e26388c08687 0x1ae2501ca0303b1) (w 0x3645d34a698cee 0x2fbc26584a094eb 0x63a265c7490e9a 0x14241ee4a7d806a)) (q (w 0x11c444d4a7f89f6 0xc6c3ac4aa1818a 0x147411987a8954b 0x260c3c64aa98a26) (w 0x1af255dc12b0266 0xb44d34acf8a1a 0x170c1b088c716ea 0x21ba4d3c57f0a1a))))) (q (q (q (q (w 0x226256bc6990b8e 0x1dea122c341048a 0x1bac4f348998a3a 0x10c463c88d908d2) (w 0xd024f3c51d0aba 0x2072587c593048e 0x1e8a594c7db0ed2 0x35142ad4b2d82aa)) (q (w 0x1ea428e8899167b 0x2b2656488529133 0x2d0e3538b6b0a26 0x2d6e1738c1d0f21) (w 0x2dd635380170f3a 0x22625bfc7690f45 0x1e6409a879916ea 0x20bc2068cbc9133))) (q (q (w 0x128c253886908d2 0x2e1628e8a7b18f6 0x4d45c28b750f51 0xb0c172889901b2) (w 0x2dfa44cc7950f32 0x1e4c35e88810bbe 0x2dfe0ce81d896eb 0xbc43d182b30bf2)) (q (w 0x1aac2ef86c50ed2 0x1ae435e867b0d3a 0x34925d9c6990f26 0x1ea2319c5df0c66) (w 0x156c27288531766 0x2f163ca88991552 0x2f26286812f0f21 0x2f245d94bd396ea)))) (q (q (q (w 0x2ece00b879d1552 0x2f264298aa514fd 0x1e7434c8bb30f52 0x3645e28bb3802e) (w 0x2f163cb88990f2a 0x21a441783091979 0x139420188530f52 0x11a42ad8c7b0aba)) (q (w 0x324c3cd4bdd8946 0xd042e18601043a 0xa8c3d385bb0b7e 0x2aec5e98bb3054a) (w 0x15fc34c80170f3a 0x5543d18bdd0256 0x20fc1b98283029e 0x22645548bc5094e))) (q (q (w 0x1e543c987970d12 0x2a9e10f8aa69133 0xbdc48cc9190665 0x10ac0e78b289767) (w 0x245c2b985f30bf2 0x19ec3bd82af0a26 0x29a435c85df0cf2 0x1dee280869916a2)) (q (w 0x231a2bbc4bd0aed 0xd12463c57f0b86 0x1ea2106c33f041a 0x14043c988530ef6) (w 0x1e843cb82c30f32 0x36400b879d1132 0xab411a887c867f 0x1ae45ba867b0f4e))))))) (q (q (q (q (q (q (w 0x1e6434c87930f2a 0x36419f812b0586 0x5c3ce85010f2e 0x1ea219fc8990f42) (w 0xcfc3bdc85317e6 0x5c3ce85010f32 0x32a219fc8990f42 0xf740ce86250a62)) (q (w 0x17e42fb894d03b2 0x1aac35487690f46 0x29a435c85df0cf6 0x1ea43c9879516a2) (w 0x1e743d0850110a6 0x22643cb833f002e 0x1e1c5ac8a52867f 0x1e1e33f868104ea))) (q (q (w 0x21f6280869910dd 0x22662bf816d126d 0x18042a288371259 0x198c41786c105e2) (w 0x20de34c851d14b2 0x245e17082e90e41 0x17841a5843507d9 0xb8c175872087db)) (q (w 0x25ec1a88896925b 0x197c3a8415b82b6 0x104c251891308d2 0x72c16548978a3a) (w 0x10c42654a599766 0x1e42594c51d14b2 0x11c40074b75825a 0x22662e58899169e)))) (q (q (q (w 0xf341e5836314a5 0x1e4422c80651542 0x172c098812d0f1a 0x22621e6c79b097a) (w 0x1e6244ccbdf072a 0x5c3ce85010ef6 0x1e8c0ad86e88ef7 0x18043058c850596)) (q (w 0x37408f81210d8e 0xf343d3868901c6 0x1e8a1e6c0170f3a 0x1b1c0ad8601190a) (w 0x37418185310dd2 0x1e9c3448a5901c6 0x1e4206ec797079a 0xccc173821d03da))) (q (q (w 0xacc17889b10f1a 0x172c25e88990f0e 0x1e9c1e680dd0f36 0xcfc3cb81990d32) (w 0x5c3ce85010f2a 0x172443740dd81b2 0xcfc3cb869901ba 0x216400b879d0a02)) (q (w 0x5c3ce85010ef6 0x25ec44b40dd8f32 0x20fc3d3879b0f46 0x14742e485cb0b8a) (w 0x2f020adc199106e 0x10e459d41ed8662 0x1d7c61043cd8f42 0x10c4234871b05ce))))) (q (q (q (q (w 0x2cec251855b18f6 0x8ac3d381350a3e 0x5c3cb815b0f52 0x220c0f6415b8f42) (w 0x10e458f84e5065a 0x172c3d3879b1996 0x66441b851d0b92 0x8ac1e687a6865b)) (q (w 0xbfc26043cd8f52 0x31ec21884cb0596 0x38c28f8b3b0ab6 0x8ac3d383cd026a) (w 0x1e840ad832d0f52 0xcfc2cf879901ba 0x2f5206ec7950f2e 0x180417885bf0cfe))) (q (q (w 0x129c434882f06e6 0x14c40adc6990946 0x1ea415c81990457 0x1282196c49b01de) (w 0x1b1c417860112ee 0xabc178867f0a62 0x1ea419680d90552 0x126c06e82b901de)) (q (w 0xcfc3cb81990d32 0x24fa196cc6701bb 0x1dac3cc433f8d1a 0xf7206ec79501ba) (w 0x1d6453f43cd92e2 0x1a44260c62710a6 0x5c3ce832d0f52 0x30ba06ec79501ba)))) (q (q (q (w 0x16dc30c83dd0756 0x19bc33b86ab0d52 0x25fc654432d8b92 0x1b6433b867b0d3a) (w 0x50c5b246278d3a 0x56e06c815a8db3 0x20da3afc36707b9 0x1dee2e4876b8332)) (q (w 0x21a4489840d0ef1 0xbc46a64779894e 0x20fe0a2820c8f0f 0x912087c6e1021d) (w 0x46c0f88073129a 0x7c62e5876a80e7 0x33cc35c80731835 0x189a039c50d028a))) (q (q (w 0x27ec0818ab3033a 0x50408d89a700da 0x128c103882e8207 0xcb23b5c77910d2) (w 0x14042c986b9032a 0x1de611a8d0e865b 0x1cc19682bf107d 0x19cc33e898e865b)) (q (w 0x1e042e38493136e 0x302339c79b097a 0x1e4a060c6dd0df6 0x1d743d186fb97be) (w 0x30400c801309a6 0x25c07184a106e6 0xc0c5f986630d3e 0xc242cf894305ce)))))) (q (q (q (q (q (w 0x1a243c587970a62 0x179466f475d8f2a 0x244421a86430c82 0x38c48945e58ea2) (w 0x189c35c47818dc6 0x104c2f287930332 0x53c0d846278f4e 0x63c39b885f1222)) (q (w 0xbc438e871103b6 0x1b1430586e101b2 0x1a7c63a80830946 0x2c43c0862708d2) (w 0x1e640398791016e 0x1e2c18487970eba 0x1e5406e80af0b3e 0x14c400b879d0a02))) (q (q (w 0x12f43c440738f4e 0x37405780730f36 0x2d6a039c0170f3a 0x5c3ce89430d3a) (w 0x1404196418f8f2a 0x189e2e4887c865b 0x1ad424b85f309bd 0x10942a586a908de)) (q (w 0x9642b980930122 0x13c0de845d028e 0x38c08740918a02 0x1e8c0aa80910ed6) (w 0xa4431387931102 0x1404057859f0936 0x18c429880170f3a 0x1ea4039818f0f32)))) (q (q (q (w 0x3743c880b1016e 0x1daa048c3a50f2a 0x167c048879701ca 0x1ea403986310a62) (w 0x1e5406e8791016e 0x63c3cc832d0ce6 0x2bc3d0850100e6 0x1ea400b879d01ba)) (q (w 0x25c00980c080e7 0x11841a384a313aa 0x313c249849906fa 0x130c66584e50212) (w 0x126c1d28439163e 0x14742a6879d015e 0x304c59681b28123 0x129c230803d006e))) (q (q (w 0x231c3d141098946 0x32b2087c14d02aa 0x1434081418f88d6 0x5c3ce80dd015e) (w 0x139407181088207 0x2c4097855b13ce 0x1e640818791016e 0x1e4c4e0875d0f1a)) (q (w 0x374057859f03e2 0x14743ca80170f3a 0x1e9c048879b0f4e 0x5c06e87a900e6) (w 0x38e3c587968123 0x2463ca87a90122 0x10cc38b87870565 0x2a241da8d1d02f2))))) (q (q (q (q (w 0x25c06080190026 0x236404184a301b2 0x12643408461068e 0x2bc3c8850d1136) (w 0xa4428e80170f3a 0x15744f98a708033 0x2c4097878118f6 0xe942618019016e)) (q (w 0x14742a6859f0936 0x212c1ee40198d32 0x2b5c10e84fb0a12 0x1e4c08785c70362) (w 0x171c41b81790f2a 0x1dec3c980190f36 0x1e5400b879d01ba 0x1ea4039809101c6))) (q (q (w 0x5ec47040198f2a 0x14044294073861a 0x6400b879d0107 0x5c5a0879c8123) (w 0x2aa460240e38032 0x1e44173879910a6 0x1e8400c843901c6 0x1e42071c7950122)) (q (w 0x1e645a0810385ce 0x5c3ce849b01de 0x129428d83868213 0x11ac04b87430946) (w 0xd402d8c8f0dde 0x8d466981b1036e 0x1a445e4405b8472 0x1e4c087805a83e3)))) (q (q (q (w 0x1e9c071879b0212 0x1e5435380dd0b3e 0x7c43cc80910f42 0x16e00b879d0032) (w 0x16c06ec1351685 0x5c3ce81f10f32 0x16e04887a10032 0x1e72048c4f11109)) (q (w 0x38e34880170982 0x98407187830f31 0x643ca805b0f2e 0x38e06c8bf280b7) (w 0x2872084c0d90455 0x287c35c40e781ce 0x7c605789cc821f 0x8ae05880b70dd1))) (q (q (w 0x24b2196c36f178d 0x1a54552422b8456 0x2de05b897a86fb 0xe1e27d846f0921) (w 0x129c2ac83a70f35 0x2e7432b85d30b0e 0xf742bd882d0c3a 0x13ec3d185df0be6)) (q (w 0x214c4c5887109ca 0x9543d28aeb0d4e 0x2f443c944258d12 0x147c09780e5084a) (w 0x10965a087a50f22 0x1e62235c261187d 0x1a543cb4425884a 0x13ec2f9882d0626)))))))) (q (q (q (q (q (q (q (w 0x153424d885310e2 0x177c1a38a6e8627 0x1e6421283128933 0xc4c67a8c028627) (w 0x1296057889a884b 0x1d92260c0e517a1 0x7c43b644df815e 0x146e2198ce283e3)) (q (w 0x152e2308667130d 0xcf216ec0f905b9 0xa1a2acc2550576 0x1242313c2bb02c6) (w 0x19dc4c5467395e2 0x224354875e8ddf 0x13ec1ee40899626 0x125c1a3876c8e23))) (q (q (w 0x1af43a1c6790bbe 0x1d763b280af0d72 0x1cc43380e70455 0x1d0c35c476b84c2) (w 0x14043b280af16a2 0x1e0633c84908e87 0x22f229bc53716d5 0x27440ba478381ca)) (q (w 0x1e1e13689fd056a 0x14044f08c6704d5 0x19e44e689a28f13 0x20c3d448378d72) (w 0x1e5c43d8a0290df 0x21ee2808c530f52 0x4fc1d58bb703b1 0x173c2f586770d56)))) (q (q (q (w 0x1e94626879a827f 0x253c03384f48757 0x5dc0c888a50ba6 0x95415c8b55129a) (w 0x319c3cb406783a6 0x14045ac832c8323 0x4fe09f808883a7 0x1e8a196c2bb0d49)) (q (w 0x16fa27ac7931972 0x67e312819f0736 0x1ae40b5867b050d 0x11142b6439b8576) (w 0x21f604f80d08d4b 0x19ec31385ff16a1 0x1242313c5010d72 0x1ae433c81d31092))) (q (q (w 0x18bc32a41d38a02 0xb445d08bc6912f 0xf72168c5010ebe 0x32ec51f489991fe) (w 0x5545688a610696 0x14f431f48bd8af6 0x18fe0c188d48a7b 0x1ebc19483130f91)) (q (w 0xca41898816918f 0x177c43848d58f5e 0x1a242bd81550b12 0x162418988148b13) (w 0x1ebc19488c711aa 0x1e6435f83290e76 0x147c09a8b3c8b13 0x16243d088c78d4e))))) (q (q (q (q (w 0x30469c8cd28b13 0x1cc3b58309031e 0x30613080e70a3a 0x3134234860d1179) (w 0xd62073c689104e 0x290c39c876519a6 0x156c532871b09ca 0x2b3c3d8812f13e6)) (q (w 0x177c2bd801701ce 0x2b440aa8a6107d2 0x126c63287930f52 0x643d2418f8c62) (w 0x22f20c7c18f04f2 0x100440b80e70a4e 0x1d7453f881900b6 0x18c40c787c90ffe))) (q (q (w 0x39e34482790b12 0x1e8a0c7c0191035 0x279463e40e781ce 0xc0c09a8b3b119a) (w 0xd6628e8a7b0a3a 0x19ca1f4cc910ff5 0x20dc35e8679019e 0x6e432684e50d72)) (q (w 0x147424d87950986 0x1624073868507d2 0x149e272864c87d3 0x157a1f4c3e90f41) (w 0x19ce21984f189e2 0x1c6e4f9874d1a69 0x1ce63e083590fb9 0x314c50181f5122d)))) (q (q (q (w 0x10b4272875d8e9a 0x27cc339855d0ab6 0x1f343e387ab0276 0x13a43ae476b8936) (w 0x15742ad842d09ca 0x1efc632813b0ce6 0x1dac1ac81b90936 0x39c1f487390372)) (q (w 0x308c38d43598b12 0x1ec409d8c7b0aba 0x201c0dc851d14f6 0x16241ac87c50fa6) (w 0x1e8c3d083e901ce 0x156c52783bc81cf 0x1e921acc01718f6 0x1a1431f83bd80b6))) (q (q (w 0x185c24f87de87d3 0xc4c2e387af1806 0x214c27285570856 0x6b404b83588627) (w 0x1d94057854b0946 0x554342855b09ca 0x147c18987a8835b 0xc4e3c9873b07d2)) (q (w 0x39c18982790e75 0x5c06085bc8627 0xc6458740c182aa 0xd6609585930f2e) (w 0xfa6272850d0c99 0xe9428e81ad06b2 0x2782060c0c10f32 0x156c272879504d6)))))) (q (q (q (q (q (w 0x3343c843598a3a 0xd6409781050f2a 0x1e6463387930182 0x1e0a060c0e70626) (w 0x3043d140e78a3a 0x231c3e640c18f42 0x30446387a88627 0x1c6c2078c8286b3)) (q (w 0x15742ad8c7b1846 0x1e4c28e8a7b002e 0x1e840608359026a 0xd662e3884a8183) (w 0x2202207c12d0f6d 0x4bc3df449f982a 0x22042868baf0a97 0x211432a449f893e))) (q (q (w 0x262c34e86c10c02 0x10ac3cc851d0bd6 0x147444084e50aae 0x220224fc0c1093e) (w 0x1e84060849f0686 0x6dc53e81b08183 0x127e00c87d88687 0x214c3d584e516bd)) (q (w 0x7c43b245899682 0x177c33c873b03e3 0x214c35e86b9103e 0x1ce428f83e88e73) (w 0x25240c747398f26 0x1a7428e86bf103a 0x7c424f418f8d72 0x1af42ef86bf031e)))) (q (q (q (w 0x1a7428e86c10cf2 0x1e0c135418f8d72 0x26d4261449f8a3a 0x29dc249849703de) (w 0x63c24f89e08987 0xfa406087390f26 0x63e3cc87390a3a 0x1ef224fcc750e99)) (q (w 0xec46c47398372 0xbdc44284cb08d2 0x6740ec81db170a 0x18043e587c31952) (w 0x1b044a4887305e2 0x19ec34e86ab0d8a 0x308c35c8a6906aa 0x31ec58f84e50c66))) (q (q (w 0x76e53d855b0aba 0x245a319c8c71049 0x6e43df84e90e9a 0x207c10381ad0fba) (w 0x1ae42ef86a70c7a 0x2c7c27284310d7a 0xccc2ad855d18f6 0x1e4c319851f046a)) (q (w 0x1ce43ed41ad826a 0x7c640e81f10e36 0x31ec3bc89f30e99 0xbbc38a809c8e37) (w 0x128c01d8b290996 0x1c6c641846911b2 0xcac0f88b1f1292 0x19e434e86c510e6))))) (q (q (q (q (w 0x308c35e86b90bbe 0x156c2ae8c7b09ca 0x29ec3c98017154e 0x63c09a81ad0a3a) (w 0x16243e6409d8182 0x1eec2a984c0831f 0x1d6410e86910c86 0xdf43aa87ad0682)) (q (w 0x21c42ef812f14fe 0x4ac35386b90a1a 0x63c58187a70f32 0x1ae4272809d0182) (w 0x323a0c7c7a90d4e 0x198c2d041ad806a 0x2c244a441f19292 0x132e0d08bd48983))) (q (q (w 0x1eb22a9c7810d71 0x25243d24589825e 0xfa438dc6b90d3a 0xfa628e86bf0032) (w 0x33c007819f07b9 0x280c261819f818e 0x17dc33786790d52 0x1ae4534871b0bf2)) (q (w 0xfa428e849b0d7a 0x2740c780c10f4e 0x130e0c18cfc813b 0xfa40dc85270139) (w 0x63c28e80c10f4e 0x156c272810e813b 0x27406086330a3a 0x156a0c7c09d026a)))) (q (q (q (w 0x177c272863d180e 0x1ea435388710d72 0x4d411a833305e2 0xc4e0c7809d0626) (w 0x76e09a851d03b5 0x280c33786a9033d 0x67e2bf86b916f2 0x63c1898cf903b5)) (q (w 0x269204ec7a1013a 0x32820c7c9491356 0x127443441db8c06 0xc4e30188b90b42) (w 0x13da1f4c43709e1 0x153404e449d9902 0x18141c0885089e3 0x13de611855c8703))) (q (q (w 0x147636082070c21 0x166c2ce857f0bb5 0x6dc1a385df029a 0x8dc02b899b0c86) (w 0x9ec2534527874a 0x9ee413837b0cce 0x1d421bdc3110d8d 0x198c234871319a2)) (q (w 0x8ba13dc82704f6 0xc0c46689e51476 0x133c48b422f8612 0x1d9c04444a78e9a) (w 0x2e6c328842b0836 0x2262f585cf04aa 0x129a2cec0d90945 0x10943d345a187d2))))))) (q (q (q (q (q (q (w 0x100c1758884884b 0x1574185830509d2 0x147c4218cb10c9a 0x109621283e901fe) (w 0x128c20184690939 0x32c42ae855b18f6 0x5c212851f01ca 0x394097897c81cb)) (q (w 0x39668086bf0e76 0x39607280e70f51 0x1e64278849b01dd 0x164c45d817681cf) (w 0x22604482550ba6 0x224077c1f10f4d 0x10ac272827b0f36 0x1e942ae855b18f6))) (q (q (w 0x1e6455482790032 0x6a442f80e70f52 0x226072879709e2 0xc4c3cd88c30f4d) (w 0xaa406c803f1066 0xf4c00787a3032e 0x20d449a80c70f4a 0x2aa43ca8d651056)) (q (w 0x217c07387a90f32 0x3943cb84f10352 0x1e9447e80ee82ef 0x9e404480190256) (w 0x2aa407387a902ee 0x13c40d4885f0f32 0x157200cc0e50f2e 0x22627b8c7b045e)))) (q (q (q (w 0x22452c8603093d 0x2b243d484f704f6 0x9e402d87a518f6 0x6407284f10352) (w 0x39e2e884628113 0x3144230859d1391 0x1a9c27885811272 0x3be07287970d2a)) (q (w 0x58c0cc831f17a9 0xadc1e98a6701de 0x1e5c13684f1126a 0x2b7425f40ef81ca) (w 0xadc15488a5032e 0x25a2071c0e3126a 0x27943638c7b05d2 0x6453d80e305e2))) (q (q (w 0x13c415b83750f22 0x3bc3d480e50f2e 0x1e92071c0890f2a 0x13c43d380e30ef6) (w 0x3bc3d480e50f2e 0x1e8a071c0890f2a 0x1e3403280e70626 0xadc260879b0886)) (q (w 0xecc0cc815a81cf 0x1ea407180e70f4a 0x2243ca82b701de 0x64072879709e2) (w 0x6600c81350a3e 0x1652044c8350ab1 0x1e52071c3f307de 0x3963c987a30e86))))) (q (q (q (q (w 0x1f9440a863f0fa9 0x302073c8170f92 0x39407340c181ca 0x2782072c0190fae) (w 0x3be28080e78582 0x9e43cc87890e75 0x5de04e80c102b7 0x5dc072832901dd)) (q (w 0x17ac5a840e5813a 0x2c2204ec09d01ca 0x1e82072c9430a62 0x22040bb40198032) (w 0x21ea077c0190a02 0xa443cd87a501ca 0x3be00c809d01de 0x17ac1b085cd0745))) (q (q (w 0x314c3c3879882ef 0x5dc280809d0182 0x6407784bd08ae 0x43c43d40c18936) (w 0xa4400c80c10a02 0x51c1a0409d813a 0x1b0c10e89af05e2 0x1e4c42c8603134a)) (q (w 0x2d442ef869d0f4e 0x27400c85010d72 0x2162060c7990f4a 0x1e8c3d3879b0dea) (w 0x3be00c8501013a 0x2eb463a83e501e1 0x21bc3018413134a 0x160c3c987a7046a)))) (q (q (q (w 0x6404e80ef0f36 0x63a060c7a50182 0x140404187a90a62 0x26bc0a3857681df) (w 0x1e9c280879901de 0x63c5c88bac81df 0x8d442987a90c06 0x3bc28084bd0f4e)) (q (w 0x27406087930032 0x564639409d8f4a 0xc241c181ff0316 0x22e44b08c75116a) (w 0x1a1430185310f16 0x319c43740c18af6 0x164c24d80670f2e 0x64442c40678a02))) (q (q (w 0x1e6428080670112 0x302033c019013a 0x1e9c3d181a90702 0x154a060c0830f52) (w 0x3043ca862706ba 0x1ea430183ab097a 0x1e8c3d387990106 0x27400c850100ce)) (q (w 0xdcc24c83c280cf 0x12f42e984570d6a 0x20bc3cd869d0942 0xc0c29880e51286) (w 0x21bc3d186850a02 0x20e00c8067013a 0x1e9a060c86f0031 0x20c06080e591a6)))))) (q (q (q (q (q (w 0x11441ee406780ce 0x50c66d4083888e 0x140409f8b1281df 0x4fe18780c081e3) (w 0x1e9c3cb853103e1 0x3040d4813f10be 0x274033801901e2 0x1e9c29888b4827f)) (q (w 0x27400c80f1027e 0x39209fc0c100ce 0x27409f801901e2 0x19e3d280c100ce) (w 0xbba04ec315125d 0x16c03340e59976 0x3c40ad801881e3 0x140414880e6827f))) (q (q (w 0x4fc19480f10032 0x50e43d801881cf 0x50c00c8501021d 0x280a073c13f01ce) (w 0x32bc3c8410f935a 0x1e9c43782350372 0x39c00c80f10f26 0xfdc35d40e7827e)) (q (w 0x1e644158190827f 0x64280806710b2 0x30455a80e701e2 0x66408483b28287) (w 0x3c40338797056e 0x3060a180c101ce 0x67a073c12d140d 0x140435e85f70bf2)))) (q (q (q (w 0x19c060801901e2 0x5c41b5859a8033 0x30609e8acc80cf 0x134a078c2f117a9) (w 0xd344ed41099156 0x11b425b84aa827b 0x56e30c89be8287 0x33720bbc4610969)) (q (w 0x1340d1418f82f6 0x1ae2026c5b70b6a 0x1e7a0c8c4f90d52 0x643ce419f802e) (w 0x1ea20f8c79f0347 0x5c0d1422f847e 0x260213dc79f047f 0xaac154866f013e))) (q (q (w 0xcf4422825d0dca 0xb4136816f129a 0xad45aa8a5113fa 0x9763258d1e805b) (w 0x3a154c38b0955 0x2e545558adb12ae 0x11b425b895303a6 0x9fa0e9c79f0322)) (q (w 0x74c3ce43138a72 0x17dc35e41d38346 0xe0e29c86a48703 0xb4429c864b173d) (w 0x1a6c23684b712a6 0x74c3ce81910f3e 0x21241ee41d38346 0x347c074891a85a3))))) (q (q (q (q (w 0x1a6c15c826d0ce2 0x2b418a80fa8747 0x9d423a80e9055a 0xd344bc40ad8d36) (w 0xece1a68a6e8757 0xcde19b882910ed 0x17e43cd83ab0f45 0x6fc0f9804f00c6)) (q (w 0x1b0a1d5c165003e 0x104e30183ef99f6 0xeac0bc81990f4a 0xae419e82f1129a) (w 0x15a445644258f4e 0x65c33d8b110d72 0x7e415c80eb110e 0x1cd41d587a68887))) (q (q (w 0x59415c801f03e6 0x59621287a8803f 0x12b41d5c4210ca9 0x158c2b4856b07ba) (w 0xcdc39a86bd0a0a 0xe8c06a80ad01f2 0x3fc15c81d308f6 0x5940fc819107a2)) (q (w 0xcf44a6801f054e 0xcdc5aa878d177e 0x110c00781f901f2 0x11ec1d180d5015a) (w 0xae41e880ff03a6 0xecc3d2401f8322 0x1e7a056c79b0f46 0x7e0e98017003e)))) (q (q (q (w 0xaa206ac19f03a5 0x29320b2c5390976 0x2b7c00741f9805a 0xe2c573864b054f) (w 0xaa629c84bb088a 0x11ec15a875b04b9 0x97606a801f03a6 0x1e4c3d181551215)) (q (w 0x14e412e8795017e 0x139406a801f03a6 0x64428283dd0a0e 0x1e8c3b2879484bb) (w 0x2fc1d1c793066f 0x7c12e8a4d03a6 0x97452683a287a3 0xc4c1ee43a3803e))) (q (q (w 0x2bc08d8c3707fa 0xf4467981450746 0x97606a819104ba 0x8321d1c19107b9) (w 0x12d411785bf054a 0x29a435c85df0cf2 0x16fa106c69b0d7a 0x832117c57f16fe)) (q (w 0x15cc215841b082e 0x35429c8bbf0626 0x1e9c4dc8526841b 0xc4e3c9879b0f1a) (w 0x97410681471102 0xe041ee420d803e 0x83612e8191041a 0x7c12e802d0f29))))))))) (q (q (q (q (q (q (q (q (w 0xff6188860687a3 0x1e9c2d487d10f49 0x5f40da822303fa 0x274c3a68053125a) (w 0x12141a4866708ca 0x100448581530912 0x1e4c3cd83dd0f22 0x2fc1e8847b0d0e)) (q (w 0x83427285050a0e 0x7c0c8825d005a 0x14141c0402d83a6 0x12ec29c8b0a82fb) (w 0x2fc0be8336836b 0x5140fc85050f26 0x74c00f850512e2 0x5f606a802d0976))) (q (q (w 0x166a0fcc9730ed1 0x26bc1e28023165e 0x17341b287a50f4e 0x1e540fc87a30b86) (w 0x3c0a38d1f017e 0x192c28386790cfa 0x5940da82a915ce 0x14e41c184450716)) (q (w 0x1ea43c9817d07ba 0x1a6c5df802d0976 0x74c23d801f01aa 0x1a4c467401f8322) (w 0x35620b83dc805b 0x21020bec5391705 0x163c35b41d3861e 0x31c41e283cb06e2)))) (q (q (q (w 0xe0c29c8501172e 0x2b6c0078be507ba 0xf120fcc4bb0322 0x12ec227803f1092) (w 0x19bc4f4420d8726 0x1ae2154c6b504bb 0xe4c25d850504ba 0x7e60fc800f041a)) (q (w 0x7e4106c00901d9 0x148430486c6866f 0x188c1cb8bd68703 0x1a4c29d89de87a3) (w 0x1a7450484ae884b 0x223a221c66f0cf2 0x1a0425540cd819a 0x10f429344638cea))) (q (q (w 0x1c8c3ba85e8887b 0x21dc60785d488d3 0xaec0df81c504aa 0x127e33383be8933) (w 0x1504250c53f07b9 0x12fe2f588da8947 0xb2034c3e700d1 0xbf463b43e78a76)) (q (w 0x2bec1bb83ae8983 0x13c634386de89a7 0x341a27bc5f70b35 0xdfc2d6451f816a) (w 0x119c24245278312 0x155c091855e8a63 0x8ee392823a8247 0x283a2a9c3071539))))) (q (q (q (q (w 0x2a8c1c2456b8c06 0x16a457a85a68aef 0x16b629d89408b3b 0x3322eac30f1945) (w 0x22a42c340cd8a06 0x122433384e50bd3 0x2a5463b4611877e 0x1672313c603116a)) (q (w 0x2e22319c7510e8e 0x14d45c4464d8a72 0x1a0c27083dc8ce3 0xb6233ec57f072e) (w 0x1c8216ccbe308e2 0x29f2352c2f71abe 0x79c0db81b1134a 0x73a0e5c1cb03c6))) (q (q (w 0x21cc0f3869f0a86 0x342453d86a50396 0x32bc3cc871504fa 0xfd409f41cb8f32) (w 0x216c241413f8cee 0xe5c0ad41cf8d16 0x24c20e808a82b7 0x10762f685948117)) (q (w 0x12b22a1c8ed1235 0x2542352c4210846 0x1cf235ac697072e 0x14d45de46df885e) (w 0x1c6e1c88d4a8deb 0x1c9623880c70925 0x1bf239ac131170d 0x106422f46fd8bea)))) (q (q (q (w 0x1fe10c807e88bf 0x18ca10cc17912d9 0x342319c9d714ca 0x50456c47398012) (w 0x1d0e58e86508e7b 0x178c4d281dd14bd 0x1fd419e41dd8d0a 0x99c0c7475b8da6)) (q (w 0x1d9e2288b1a8ebb 0x28c25784dd0d05 0x1a5c0ad40a3813e 0x13762f6803282b7) (w 0x17b657f8bab0741 0x122203fc42700fd 0xbf436147698692 0x1dd652d8af88ed7))) (q (q (w 0x16723bcc5251491 0x1d543ac459d8c02 0x1a4c3ab47558d26 0x1dee1b985a68eaf) (w 0x1e0623086670956 0x15fc2e182150b75 0x18a431686970722 0x1e0e29d8ae48c53)) (q (w 0xf62319c9f50c65 0x30bc56d43d987ae 0x1e2612c8c9a8f0f 0x187630e85410059) (w 0x1b120adc5c102b5 0x10341d7451d8a3a 0x148421686c10f17 0xed401b83888f57)))))) (q (q (q (q (q (w 0x10b42ab47af875e 0x1a4c55b47b78a42 0x1f0629784828f7b 0xaba3e1c39d16e5) (w 0x1f1634d827501d2 0x16323bdc77b0959 0x340c361458d83c6 0x1ce600687388f8f)) (q (w 0x28624880a109c5 0x138e29a853907b9 0xbde17b8a3b0665 0x2b8a3e4c1df0665) (w 0xdac54047cb8d5a 0x1f3617e841286d7 0x2a2a316c2170c59 0xdb23e9c36314aa))) (q (q (w 0xefa015c02b07f2 0x11d407647d591c6 0x1a4c29d84ab1332 0x1a641ca87608faf) (w 0xc7c31685b6872b 0x1a6405582890542 0x85c15947d984da 0x1a640ce896b0fb7)) (q (w 0xe7c4de87d88fbb 0x15fc3c2842107ba 0x11c433c81d5001a 0x75623b80a508ea) (w 0x11de13682a10511 0x11c433c857f0155 0x7542db40ab88ea 0x1a6405280ab08ee)))) (q (q (q (w 0x15fc34c88df0afe 0x2ffc0ec40ab84da 0x756055857f033a 0x1b2c2cb85ef0c59) (w 0xabc34181d9050a 0x27c05287dd0566 0x1e1421080ab04da 0x1a642bf81d50b6e)) (q (w 0x11c60b7828c855f 0xe7c341884711ad 0x7643ee80e90152 0x16dc21082af08e2) (w 0x3405581d50f0a 0x2a6136857f0d32 0x1e7c055c0170f39 0x1d7c20e83dc83ab))) (q (q (w 0xacc16b868308de 0x9b42d9839f0096 0x15fc4b28b3703b2 0xabe30c869903aa) (w 0x6841cfc171001d 0x11be49b800e883b 0x16ec20ec1a1083a 0x7542bf80a9055e)) (q (w 0x5c423742af8d32 0x10742db446f801e 0x1a640ea80a90afe 0x11c42458598883b) (w 0x1b2c18f868302de 0x12c3ee82b312ce 0x15fc23781a10f0a 0x1a640ea80a904da))))) (q (q (q (q (w 0x1f9c007404b883a 0x107402582af072a 0x1d82025c0a90afe 0xa32157c699073a) (w 0xe56007802f150a 0x9b41ca839f0b31 0x15fc02582af0152 0x12c2e087a68097)) (q (w 0xe5623988f48153 0x5c41ee836909ed 0x8d43b181ca86d3 0x1ea400386e91562) (w 0x15402983c10f32 0x10bc21c87930d0e 0xd1c3cd83b1075e 0x143c35e4007812a))) (q (q (w 0x166c14286ed01f6 0x31442fb82d7000e 0xf7415a8bc30d06 0x3c3e280e908ea) (w 0x15fc34c839506d2 0xdcc2e285c304da 0xe5c1ce804b0b62 0x1e740cf879d0152)) (q (w 0x2563cf8019000f 0x19c26c83fb07b9 0x142c07d406786d6 0x1384054c367092e) (w 0x3a45f182d90cfa 0x2a3c3418067001e 0x2541ce839708da 0x9b42bf8699000e)))) (q (q (q (w 0x138423680a8800f 0x3ec2fc8ace80cf 0x19c1ee8423045e 0x2f8c16c84b509c2) (w 0x11b4341800701d2 0x19e34c857f04da 0x18b204ac1710519 0x16fc5e184230d92)) (q (w 0x1a6407581a1096a 0x25606780948153 0x25400780c700cd 0x1a6423686830152) (w 0x12c2e0826d0afe 0x6743ed4067800e 0x9b434c81d9045e 0x142435d4095800e))) (q (q (w 0x3ee00c879e8153 0x5bc2fd406780ce 0x8be11a863c8397 0xa164a6816f13f9) (w 0xb5e13682b50996 0xb6615a8285133d 0xb6404f89d1001d 0x9b415a8a5105ae)) (q (w 0xb66075899c85af 0x762152c2a51229 0x3e42cd85f910ea 0xa1c061802f0546) (w 0xa942df8625051a 0x3ac007817106d2 0x9b42bf8699072a 0xbe03381d5000e))))))) (q (q (q (q (q (q (w 0x19c01780e903a9 0xf7442481ca805f 0x13143558539012a 0x11d44ab8683096a) (w 0x19c01781d5072a 0x9b402585c3000e 0xaca0e5c6990afe 0x3c0d085bf0c5a)) (q (w 0xbc0ea839506d2 0x12c2e0800700ce 0x72c34c857f04da 0xa960b78d368547) (w 0xe7e3fd822f1049 0x404406822f0fdd 0xe7c361865b0d3e 0xc4c013808c845f))) (q (q (w 0x8bc07f80d30042 0xa3412d80af0f26 0x1adc2ef85910bf2 0x109c20d82b305e2) (w 0x9b430085af0c4a 0x19e42a684010396 0x14e434c84b508c2 0xb5c01781d50546)) (q (w 0x1c2e185c100ce 0xb72013c04b0b8a 0xa3415080950186 0x1adc0b889d10bf2) (w 0x9c2df81a1001e 0xe5429c84b50cf2 0x1c033802f03aa 0x72c34c857f04da)))) (q (q (q (w 0x30c14640278546 0x1ae4007851102e2 0x97435285bf0342 0xa8c1eb8027098a) (w 0x19c01781d5072a 0x9b402585c3000e 0x9e0e586990afe 0x6842df86cf0565)) (q (w 0xe542a08369001e 0x1c033802f03aa 0x72c34c857f04da 0x34c2384095804e) (w 0x14f445b831f06d2 0x25425684c5084a 0xe540e580270d4e 0x1c033802f03aa))) (q (q (w 0x1a64136804b0b86 0x4c43c740078afe 0xbe3af8594804f 0x5f2025c34d11c9) (w 0x30a425f4067828e 0x231204ac5eb0066 0x1a4c2d6417d8cca 0x8be28386d88397)) (q (w 0xe0a12dc4bd09fd 0x11cc338425d8976 0xa8e2e687668543 0x241216bc4bb0e35) (w 0x141c41f42dd8a1e 0xda634583b28627 0x227a1c1c68b0c25 0xd340e7439f8cde))))) (q (q (q (q (w 0xec60d4843c839f 0x1321d9c35f09b9 0x13632985b70416 0xf1a1e0c6ad0a6d) (w 0xc7c60b441d86ca 0x109e4d98a6c863f 0x19dc357820b0b6d 0x1be4336420b8d22)) (q (w 0x239c1af83dc887b 0x33921afc2d702b6 0x295c0d8446f8866 0x170c1b2859888ef) (w 0xb24163829886cb 0x15fc2e188628593 0x270c4c5448b8d2e 0x14ec5c444978bd6))) (q (q (w 0xedc02644bd8d26 0x1a5c2da817102d6 0x170401988db0afe 0x4de09b8b86809b) (w 0x2e5c255844f0741 0x19e433783d70ada 0xede0c187cc8743 0x132e1e183f515c1)) (q (w 0x6cc0d88237191d 0x13661158866846f 0x13764738be515bd 0x121423284670a5d) (w 0x9b445f44e18912 0x466286811889ef 0x29ba1c7c38f0795 0xfac4e943cb8d0a)))) (q (q (q (w 0x13fe1a68489077e 0x2212285c42d0ab9 0xac0f9450f99b2 0x14de2bd80e48057) (w 0x1be229806f011d 0x329a047c52517d1 0xdcc0bb45918872 0x1f2a2cdc921077e)) (q (w 0x78411d45ad87b6 0x2f6a0f0c63b0c82 0x20bc36082eb080e 0x1224331846507c2) (w 0x13bc2ab80bb11ee 0x21144b18aca8477 0x22044f043e184aa 0x15740ef8cfe8b5f))) (q (q (w 0x28ec4f2830918f6 0xc0c09a83330ef2 0x11de0bd84768b63 0x30722d9c8450d99) (w 0x171c21345cd9836 0x5f4361442788ae 0xf720bec2fd0306 0x2cda150c2a10c9a)) (q (w 0x3a2fdc57f0b82 0x10444a446138f86 0x18b6134875c8823 0x16b21a2c3e10689) (w 0x32c426464d8a7e 0x19c610881a68ca7 0x82233ecbd90795 0x8143078187138e)))))) (q (q (q (q (q (w 0x286c1044683861a 0x51428185708413 0xb240ff87308a07 0x74a0ffc29b0532) (w 0x14fc5de457181b2 0x10142af46af8d26 0x1b0615a8794880b 0xe2e1c585390851)) (q (w 0x1e52214c2510df9 0x1bd456d46c99482 0x1a6c25d80e912ae 0x2b2c2fa88968d97) (w 0xf5c18a894d0632 0x17d62f98b448633 0x16be15a80890b5d 0xc62366c2b910d5))) (q (q (w 0xc6c22886fd0b8e 0xf1402e800e8633 0x12340a586f708b6 0x17cc18c893d1116) (w 0x4542478aed02ea 0x16bc4e887e9067a 0x27f4528834507c2 0x1e5415a826d0112)) (q (w 0x2263cd801f0f4e 0x195430086c30f51 0x1adc34e86a90106 0x17cc18a8acb05e2) (w 0x20e3d3879b129a 0x139435e85df09e9 0x9643c641158d12 0x156c09581330682)))) (q (q (q (w 0x1b3404481150a4a 0x1e9c3cd87e90106 0x1ea400f87a10f4a 0x19245b681d4822b) (w 0x1cfc3d142598b8e 0x9642bc86890f26 0x1fa428881130682 0x17c42ef84db0d9a)) (q (w 0x143405380f88227 0x1ada053c4db1516 0x164c3cf80a70226 0x16e13c805b013a) (w 0x196422d8c970295 0xd642f984290d7a 0x16c565807903b2 0x10a41ee405b8b8e))) (q (q (w 0x19dc354839f071a 0x4542e3869900b6 0x1e6c0418089003e 0x116c03e405b8f4e) (w 0x86c32b82b3008a 0x186c0ce83590cfe 0x1f62e3869912ca 0x27634484f50f49)) (q (w 0x1ea4053cbf90f21 0x7c3c484e50f42 0x27207cc7a70106 0x188432a809d8bbe) (w 0x91c0a58c99088e 0x22400f80f90f4e 0x91c0eb807900fa 0x1fa404186cd00b6))))) (q (q (q (q (w 0x1af203cc7a70f36 0x91c03e8079013a 0x1e6c36687e900b6 0x16e04187a70112) (w 0x2d2203cca550c25 0x1394534407d8636 0x18641cb85448107 0x9c4063828c813b)) (q (w 0x3640bc898c81f3 0xa72089cba711e2 0x1e5208ac2990c5a 0x263c4d0414b93b2) (w 0x1aa427d86ba833b 0x188c2a088ce83af 0x96616f8ce88437 0xe3a159ca7f10a5))) (q (q (w 0x16b215ac3dd17ca 0x28424943158d26 0x124218cc6a909f6 0xddc20a43458ebe) (w 0x48c0908840871b 0x27443ca41238abe 0xe7e4368794871f 0x10563058a3b0c81)) (q (w 0x153c38f87770a39 0x14942d84447885a 0x25542dc800e88a3 0xfc222dc46d092a) (w 0xd7422d8491007e 0x20c434983dd167e 0x12e457f846d0972 0x336066879486bb)))) (q (q (q (w 0x17b21f8c4551161 0x1e5222ac3db0a7e 0x28e4320427184e2 0x4ac696445b8c16) (w 0x125609787b2891f 0x1e5226dc5c50d45 0xa1c3ca416382c6 0xac61588794850f)) (q (w 0x1e52144c2890f29 0xa3c3ca428d851a 0x34613c80d0851f 0x1e52064c0c90f29) (w 0x33c3ca40c7818e 0xaee15d8794819f 0x1e520b4c1690f29 0x9b43ca42b7856e))) (q (q (w 0x9be137879484db 0x1e520b5c16b0f29 0x5c43ca416f82de 0xb0e13c82c282e3) (w 0xaf215fc279057d 0x9e40b942bd84f2 0x13d6460879482e7 0x1e5228ec9150f29)) (q (w 0x264c3ca45ad9312 0x16c651187948b5f 0x1e522f6ca8d0f29 0x29dc3ca461393fa) (w 0x192654787948c33 0x1e52351cb770f29 0xa2c3ca46cd909e 0x1b6658a87948517)))))))) (q (q (q (q (q (q (q (w 0x1e520dcc1b90f29 0x135c3ca46ed993a 0x1bde663879489af 0x1e52190c3210f29) (w 0x8843ca426b84d6 0x2fe13c80be8443 0x1e52263c4c70f29 0x7a43ca43d387a6)) (q (w 0x1be6444879483d3 0x1e521bac3750f29 0x9e450040fd81fa 0x1c6e3f387948dfb) (w 0x1e52196c32d0f29 0x298c3ca439b8736 0x15662ac87948e7f 0x1e521dec2790779))) (q (q (w 0x9e443e44998932 0x1c9639287948ebb 0x1e523b0c88b0f29 0x11c43ca4285850a) (w 0x30e061879488e3 0x1e5213cc2790e71 0x1c3ca42a5854a 0x1360268794800f)) (q (w 0x1e5227bc4f70f29 0x3e43ca41198232 0xf861f0879481f3 0x1e522fdc5fb0f29) (w 0x22cc4bd44db89b6 0x15fc1b2473986ae 0x4244f786fe86cb 0x1b14330882f0d0e)))) (q (q (q (w 0x1bfe363860b0c12 0xf141b8858f10e1 0x1f5c0048c71056a 0x11141eb81910a76) (w 0xf9c25d87830842 0x111625d8abc856b 0x2d5c5f288e70629 0xd1218ac53b0aea)) (q (w 0x2e7a1a2c4b708da 0x11b44a989bb013e 0x12dc0e5853b0d26 0x63c23c86e88397) (w 0x96e236825a8aeb 0x11b45558b59001d 0x96c365458f8976 0x2841ee458f8b1e))) (q (q (w 0x19bc5ac875d0426 0x28612d846d0976 0x3b437a8adb0961 0xf72258c4bb0542) (w 0xe4c25d8213132e 0x12ec5ac81f88ec7 0x2845de41f988da 0x27c10983dd0a6a)) (q (w 0x96c25d800d0e4a 0x74c3d440a183f2 0x1d8c0e9c0d90f2e 0x284066869304b6) (w 0x12ec5b1800f0b1e 0x31425880a1018a 0x96c2c7846d0142 0x28623684bb0926))))) (q (q (q (q (w 0x282062c25505a5 0x141456d40a18a02 0x319c40441f989f2 0xa5c3348a0c84b7) (w 0x84c23a833685a7 0x1b4219bc4bb0d6a 0x163e34986ad0a7e 0xfd433d8cab0519)) (q (w 0x22044c587e9092e 0x1a0413884b087eb 0x2e4c63644b18cea 0x19d60508b5112a6) (w 0x31b420f86f50ebd 0x3b2340c46d096e 0x18a44a246d18016 0xdcc2d28ac28deb))) (q (q (w 0xb4e0c182d28ebf 0xb4c17881ab0109 0x604070829a8357 0x2e9c16482ee8ec7) (w 0x1dde0c188f08ecf 0x2382123c2470679 0xa523c2c203040e 0x13a404842958446)) (q (w 0x13a62248a108123 0xd845ca838707b9 0x1e3e00c879f176a 0x1e3e3c784b901f5) (w 0x13a23cac4510f51 0x29542f644e980ba 0x1b34063800e8bdb 0xdc37546cd96f6)))) (q (q (q (w 0x1f0e2728bf88f67 0xe4c56d853f0631 0x2321aeca1306ba 0x2f942b6408d843a) (w 0x62e01e818a8f97 0x357a3e6c2310c9d 0xbc442043018602 0x1f6621c863a8faf)) (q (w 0x33ea3edc42f0c75 0x116e301845b18d6 0x12ac2b683a101a9 0x14cc1ea43a18cf2) (w 0x7dc67d47dd8a56 0x3a425a47df9472 0x21023f2c69b08ea 0x1e023f3c8e10072))) (q (q (w 0x1e063018663181a 0x18ca3fac0af0519 0x10e436f46338c06 0x33b406080588dbf) (w 0x147c37087510de2 0xcc432040c1816a 0xebc27f840d15de 0x1a2c4f880c10872)) (q (w 0x10e41d780370bc2 0x30605e8738806f 0x1a743308b1d0d75 0x16360f3858c8663) (w 0x1eba2f0ccb7039d 0x161c3a28661088e 0x1a2c51f871f06d2 0x147c3b8444789da)))))) (q (q (q (q (q (w 0xebc2c383790bce 0x111c3d5842d0cc2 0x2c62223c4ed0d16 0x79400080150712) (w 0xf5438f870d0e8a 0x199c09e84650d16 0xed42018b188713 0x16043588c548807)) (q (w 0x88430b832310a6 0x1a4c54f83e7155a 0x6443e543238a76 0x2d1a28fc4bb0a76) (w 0x282c35c464199da 0xcdc1ee85050ada 0x2f943d389e30f4a 0x7c3cb84bb0322))) (q (q (w 0xffc01480708d63 0x17dc2fe8147138a 0x1e92014c50512e2 0xf7456d83370c4e) (w 0xc3c35887a30052 0x7c3d38be50f2e 0xa625d819101fe 0x258465985130ebd)) (q (w 0x16cc0c182d30f46 0x1e4c3cb87a5061e 0xa416b84bb003e 0x2912014c3470f26) (w 0x328c16983f50752 0x17ac01987a50306 0x1e6c187834d0f46 0x1c623d83470f2e)))) (q (q (q (w 0x10041ee42d38f26 0x139428284f909c2 0xf7428989f68753 0x1a7435485f70d8a) (w 0xffe0a386b90d7a 0xea4242866b0ec5 0xec43c683ff09ca 0x1e6c187834d0f46)) (q (w 0xa416987970f4e 0xa6343801f0f26 0x1aa41f980d50969 0x1af42b9866f0cf2) (w 0x19ac24284e50d72 0x1e5c14e829701b2 0x141445040d5803e 0x141431183dc85a7))) (q (q (w 0x28428f83e7056a 0x187445883dc8753 0x14ec0c883a908ae 0xa443d4827b0976) (w 0x6440da83cc8753 0x7e454841b58976 0x144c332856d0532 0x180c25d88b50d86)) (q (w 0xea43d38be5061e 0x2f3a1e6c27b0322 0x174c06282550f0e 0x115c25d81910142) (w 0x7e445040c58b66 0x12aa0fcc19115b6 0x1af433786790ac6 0x5d414643ff8d6e))))) (q (q (q (q (w 0x114076800b013e 0x12c432282130716 0x17cc2f88bcf07ba 0x1e4c65181f907fe) (w 0xf3422b85b3018a 0x12ec0c880a10522 0xea413d81b5061e 0x5e44e786b8808b)) (q (w 0x14142b685131966 0xe4419b83dd089e 0x64418780450f4a 0xea4148827b0976) (w 0x316005820c808b 0x124c20b875d0959 0x11b425b85030ada 0x643cf853912a6))) (q (q (w 0xa424341b58a02 0x11841898791017e 0xe5c25a40298d12 0x328c0fcc7a50d2e) (w 0xc3c42080d90052 0x6d40ea85390f3a 0xa614882bf0f26 0x1d543d28c3b0f45)) (q (w 0x1e4c01487a90a7a 0x2fa014c1b503aa 0x8362ef84ff19e6 0xd3453780c10fce) (w 0x27e43d287a305e2 0x1a24200853d0eaa 0x14e43ce80450f36 0x832109c1b503aa)))) (q (q (q (w 0x15ec06083690eea 0x13cc442420d84c2 0x57c00084e109d6 0xb8c17586e70e0a) (w 0x1a243c880bf10ce 0x1e9c2158a268627 0x33cc39685730bbe 0x1e8c1898507028a)) (q (w 0x10041308683041a 0x6a40ea85390d12 0x1e7410987a90052 0x836022879b036a) (w 0x248c14b83110625 0x16d42dd862502f2 0x9843d1857f0b8a 0x1842189c1a90802))) (q (q (w 0x127a19bc34d017e 0x177c4fd8587015e 0x141c0a28cf304fe 0xc4c2c1834d066e) (w 0x8343d28697072e 0x1a2401482130f52 0x14e43ce80450f36 0x1e72014c1b503aa)) (q (w 0xa41d141b5817e 0x19d43cf420d85a6 0x64416842138032 0x643cf802918da) (w 0x27ec05783be85a3 0xcdc2c38667028a 0x177c2fb87a3069a 0x1e6c10685050d7a))))))) (q (q (q (q (w 0x1a2402282d10f3a 0x1af2014c0290746 0x3a0a2c50507c6 0x12dc42487250542) (w 0x19e40f88c6d12a6 0x1e7428086b90cde 0x1ad41d041f18052 0x83633c866f0a72)) (q (w 0x15b428988f91921 0x1ae434e83dd07e6 0xf72150c0290d7a 0x83415042d18be2) (w 0x138a106c1910d72 0x1ada150c20d0a0a 0x12aa189c98b150e 0xc4c33786b30756))) (q (q (w 0xa2414682bb0672 0x2b219bc27108ea 0x262c35b85df0d0e 0xcdc04f84af0cde) (w 0x7c401484750d6a 0xa841ee89750896 0x1140c8820d0a0a 0xa3415d8312813f)) (q (w 0x2e5c1cc84630512 0xa404f80d3001e 0xf7428381f108f6 0x64410685050542) (w 0x2b619c83e0813f 0x5a42d686710931 0x17ac2ec82bb0ab2 0xe5c05686570caa)))) (q (q (q (w 0x2406284ad0d4a 0xf742258975013e 0xa402282910542 0x27e10685050322) (w 0xec4056c34d0f45 0x1e9c3c689b9076a 0x1e4c062c1bd0f36 0xf7403381f1008a)) (q (w 0x8342828191013e 0x2bc3c0848480cf 0x136c351832d0f4a 0x1e9c64886d90f46) (w 0x19c15d86870f36 0x11ec10684e5013e 0x19e02281f10052 0x1a1c3cd8b170f45))) (q (w 0x19ec2ef8287029a 0x15a435c86bd0736 0x7c401481e90576 0x76204fc067008a) (w 0x1ee1eb8b0500f6 0x1ec0b7802b0549 0x1adc33b86ab049e 0x57)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,127008962437172),(11,712789),(12,1744983),(15,15101075639),(19,1008885487811174433),(20,123708010586165),(21,321264607825131134326075080933108119380020),(22,140203706269911),(23,71335183677961896652873934),(25,1085497268072390852),(27,1260140483612428787654827304947730550752354308),(34,123708548587575),(35,13825794191),(37,486444291267928137),(38,4888650045273899197649841059971124),(45,1144020420506026056),(51,1013428677844148279),(52,51132458672198),(55,61964864639088882328150158),(56,596747552347796961368874721321),(57,571987392802971689),(59,140204578554060),(60,69823436044574058253271172),(61,515045625116864774940935815313),(62,1148524020201087149),(63,16040190086),(65,1859677),(66,495452588557656105),(67,33247747683392912806502438),(68,869295340913229876),(69,7637744768020833730696),(70,7674498634683864121393),(71,69825498521617),(72,29319882571365127322697757),(74,8892371100950840639688),(76,1148550411030290604),(78,8892375605649576943782),(79,1013428126611742775),(80,123709488275657),(81,609134811717862121814629720211),(83,85770430586972),(84,137454792909005),(85,1736791),(86,125350030417989),(91,454892702778236933),(95,85767611654165),(96,522473087816867845),(97,86321663098932),(98,1080973871396069417),(99,117107988783156),(100,86321663090740),(102,1013428127953821748),(103,117107988668468),(104,702643465285042229),(106,37389040608755323063244181801709912084),(107,139653010940118),(110,1148550411633565761),(111,628947897750361596845895303334),(113,1044961022799651021),(114,35062575452511788205457436),(115,35737819283485),(119,68010268698602296885616785),(120,8523224525002509697087),(123,9224371956933029240979),(124,117108995416116),(125,1753301),(126,8412728699897227935796),(128,287231106654675759198047010836),(129,10469515317),(130,81368155865140),(132,38387674926351866451705892),(135,14765375653),(137,4706091023448653364388929567383605),(138,2287643987311497232388),(140,968391031027638324),(145,3579096242847157248053),(146,9076843046385531273315),(155,292768063391244305),(158,454917444139032612),(159,15235391685),(161,9076811516241478590662),(162,123709957972128),(165,6788856733270719103028),(173,1085494519158989007),(177,95119098552372),(178,9076811512392852299977),(180,92919806599220),(181,125905424130100),(184,125905155432500),(185,774711505958502453),(187,9076798001593164415059),(190,4685968447310448222249),(197,21460573363691889757585447),(199,17531453724441157293981700),(200,1843419),(206,609136625549358438073316745351),(207,1753173),(209,712788),(213,9408839333338694475817),(214,2656506796896321347588),(218,116558701961237),(220,14295474228),(222,109960826789897),(229,140202833797333),(231,454914145604149284),(232,288262265076285468),(233,139650191777845),(234,1753300),(235,15839486165),(237,4685981958108659130390),(238,572019281996062765),(240,279807697290302658488111005712),(242,722992045518114597826852093956),(246,9224362890900573528097),(248,123708010823735),(252,8191322758109539254374),(253,382836208453361669),(255,2361430966904601935894),(256,16175038564),(258,30239925592079),(260,38387453335714109019439118),(261,77078282337941882249027756),(265,16175079637),(268,752170964343382117),(269,1148553160413601999),(272,1148539963656527924),(274,4362461201),(277,238716070964404230),(279,1085491220153868433),(281,140202632290487),(283,279796211056053176074787405828),(284,1125962035759685649),(285,38386973864499873858363421),(287,87),(288,9371648620262064889941),(290,990898033645584529),(291,1085473625820561583),(292,74357830281905344559308966),(295,106115355779217),(300,252559415014348375391522316294),(301,963886877013344311),(302,1013430876867518665),(305,9408866420359413891126),(309,106115287662644),(310,12282388532),(311,12550823988),(312,12013690932),(315,1108009767241474195),(316,85771907293237),(317,214),(318,4169396558455630069788),(319,8892344075504718569632),(322,1031430430359216180),(323,101167016476724),(324,101167016345652),(325,828762947757178932),(326,97867541938228),(327,101166076821556),(329,4685981958110337048617),(330,508963388110790697),(337,1085493418036633776),(339,70125667467947571359662214),(340,8707854113470615699606),(343,8560329705974398378119),(344,9076653869361651695668),(345,17114505422),(346,631421964071236519983316541622),(347,101717107875892),(349,106115288604724),(350,105565532897333),(351,101717040758837),(353,105565532782645),(356,3959873558),(357,222105711321134),(358,140203236532446),(360,132507057733838),(361,16175079629),(363,8892371098751414640836),(364,8523364137141049639047),(365,972895731307806868),(366,112712425521309),(375,261237368777179164),(379,122106193677446371126640672),(384,572019281391788079),(388,8523595835),(394,9408852906269715538080),(396,8191340775806986764422),(399,77078097640791172657283238),(400,9261094287950488977460),(401,77077913358020562419974196),(407,9664208929),(408,990859545772073028),(413,7121298997547969519761),(415,454892702778335252),(417,88859811120687052333850660),(418,69219305198682468769243342),(426,572019282331312175),(428,1085494517682479280),(430,9408812373323179245769),(431,8892371100951109099721),(434,1040457421494190213),(436,486445391383535689),(437,8449599695888791535749),(442,117110337675316),(445,69826371108911),(446,140201625657527),(448,572019281593229374),(449,463926292661289037),(451,120411020501188),(452,138851988951687378464763212895256414945320),(454,33249260492063837212188686),(455,101167016222772),(458,1108009767845683378),(463,101709120962600),(473,1085494519158907081),(475,4685981958109330333737),(478,6845816885),(479,454910297112125460),(480,1148550411634614491),(485,59380540940356),(488,9408884439714182652111),(489,125906363686964),(490,224306412503116),(492,139653010940109),(499,140203706294487),(500,508960089374457885),(502,4169419074803425943564),(503,572017632728301606),(504,1085491220154351821),(506,8892362084403857621044),(510,69827176570927),(513,3726625152293264719880),(514,436901396831920160),(516,436900846203305999),(519,1008892084880941089),(520,572019281996005446),(521,572019281995743270),(522,572019281391910959),(526,70126147083293487807922309),(527,9076770979996205965462),(530,140202833797310),(531,9408924972110761763009),(532,8892375591354986143917),(542,2474741204565916154302178794242098),(544,15369732270),(545,9261238420729274294334),(546,70126220946838673564442760),(547,11601918225535354640132654045789179723597398507541),(552,8523620417),(554,77078097834465200302645448),(557,572019281995890735),(559,8855446084306689687696),(564,4021840609816753848364),(565,463901001746030614),(567,436895898267099168),(568,1031422182813761588),(571,247725470450524196),(572,328789163828887559),(580,50583239688212),(581,1040457422434017446),(583,106115623165985),(586,954848889419759649),(587,132506520682660),(590,3431499767861163425820),(592,1148540514956067020),(593,140202699579596),(594,972894631594532885),(595,279801652587471656091822325789),(598,999917878962077846),(601,70126147164364328548991125),(606,9408852906269715611783),(607,132506655170724),(608,572017630178107414),(609,4685981958111276490793),(611,81922609283100),(613,574473095154568256077478568134),(614,105015239254048),(615,508942495712141344),(616,495452590436704303),(617,463924642991120452),(619,17114341428),(620,2029380564179484909574),(622,574474001996506921287833665669),(623,990873838416207913),(624,35062243352582662803062790),(625,123710025162956),(628,7969925795479465107591),(632,436895898602283028),(634,101167351889972),(635,7932928714642998607924),(645,436900846203641888),(647,314470018759291247951140470828),(650,1067416890140016676),(653,454916893846347846),(654,101167352021044),(655,1148541614803312841),(659,495452588758982663),(660,1067416890274258980),(662,72237487136544197677006924),(663,27203967239142594794635270),(664,522468140014272531),(667,35062649252998881925775388),(670,140203236532431),(673,74356059178275094559817878),(674,1071984270166769830),(676,123314160279890963483697184),(677,1144000075715584033),(681,69826370822199),(690,74357239909522245437104278),(693,572019281996030007),(696,83021651173429),(698,8214556646256115929675977248096260),(699,27204004132632391682940934),(702,279805279438555332391464910852),(708,819740900598399009),(710,63778452963373),(711,140203706245335),(712,572019281593335881),(713,16175038638),(717,4990022472861050915551807011364884),(718,98536272306184154365149256),(720,279803768650386846661162041373),(727,124806919127092),(728,9076667383459068690484),(732,9076770979995400183955),(734,454893802491289620),(742,990909029164490900),(746,572013781216305193),(752,3726656680789191196725),(754,980486898678163469707078221865),(756,990855696474718276),(758,7932969250889076342836),(762,1085462624462422048),(765,1085494519158644788),(771,572024230469156911),(777,106115154346036),(780,120957286121524),(782,140203907539151),(788,76775645059170552631640265),(790,2029371555881054167044),(793,2576145825246096493595024995975200),(796,490941842843090993),(799,4280108551391263760425),(800,4685981947115153727556),(804,117107988676660),(805,999917878961954963),(806,9408947495057036632279),(807,62129789337645),(809,7969952822025367298181),(814,3726625148993387438100),(815,508962288800735305),(825,436891499951816733),(826,132506252402901),(830,123314234084887155396165700),(832,9076829532289255514262),(855,1148538315999994006),(864,106115288719412),(868,1085473625350602804),(869,8302003219252859297939),(870,8449577176790337634356),(872,100065692663941),(875,140203706269886),(878,213856219611140),(879,4169383044907163787292),(880,216055242866692),(881,218254266122244),(882,106115221545127),(883,213858904293420),(884,222652312633348),(885,224851335888900),(886,828752500584661044),(887,16175112419),(889,3350793),(890,76775645023141755612676297),(891,135802035404852),(892,101165607051316),(893,1040457421293019176),(894,7379400237759766896661),(895,2576145824641485978309372041183285),(896,3318043),(897,69825632911422),(899,2400521),(900,3252517),(901,508967237542346769),(903,15053052120388346691657),(904,121510330745036),(905,3252519),(907,3350823),(908,216057927548972),(909,8560320698774203703348),(910,217707194990636),(911,216060075294796),(912,222105241501740),(913,224854020571180),(916,5922750836580945777829956307550212),(917,572019281996005441),(919,1085491219885859022),(920,288262265076228124),(921,3350845),(922,35738288988177),(923,8523251547150365327510),(925,8456241204),(926,1085473625417687185),(927,828762945743126556),(929,596759038581902310451375259716),(931,3252551),(932,3318087),(934,222657145061452),(935,224307217989731),(936,217709342736460),(937,222108194734179),(938,1148543813490958529),(939,9408965503407695257793),(940,140204243017918),(941,5172633493308612027640250415694008),(942,702644564997996597),(944,117110337593396),(945,30239925542919),(946,990847446915817492),(947,38385793097217329764466710),(948,414377900130246676),(949,572024230267854903),(950,486444289657053225),(953,4021840617514677665836),(954,463924641380319239),(955,4685936901221664596009),(956,69826371133505),(957,67103352950408152362049634),(958,4706083592785844875715963922743428),(959,1148550411701772481),(961,9408920467961378693326),(962,61026586763311),(964,1085473625820340369),(965,499943544405434436),(967,132506520821961),(970,17046446145),(983,98531217821736868141146180),(985,1842011281465352196),(987,572010485164662857),(990,9408924967162288283820),(992,2352987322194789536308204939657222),(993,121504558489629),(994,968375087236694163),(995,4686022494356817854511),(996,35738289020960),(998,62129789476909),(999,8892375605649107181744),(1000,1085494519158964424),(1001,8523364153085176357047),(1002,35062833720454463837732884),(1003,105007051874326),(1004,508967238280945737),(1005,508967238280798281),(1006,224308895670348),(1007,572017632728195119),(1008,900819985864597567),(1010,999917328065290387),(1011,34088551882759),(1012,132506520723649),(1013,131400163139639),(1017,70126220825214540153888823),(1018,97867541151765),(1046,140200686117036),(1047,69825297276990),(1052,572024230469492798),(1053,67624126308374),(1054,69825297047574),(1056,34088551882774),(1058,132506520658097),(1059,1044961022799618249),(1060,1679557),(1064,60480052568134),(1065,2089180),(1066,1148553161084805345),(1067,201766424133708),(1070,8892375592454497632431),(1071,101709120978984),(1072,8338387735762541396008),(1074,8523368657784919367830),(1075,30240126828564),(1080,2089196),(1081,572024229194113079),(1084,30240126607365),(1087,9223880996944351723552),(1088,16175112412),(1089,137997232881726),(1090,3320765255823988736044),(1094,968384434159108228),(1096,9408668240540568223894),(1097,129756198174877),(1098,9076653869361651695763),(1100,1126025815555424413),(1101,972894631594533012),(1102,574473094970082794893887996036),(1105,16174915741),(1107,522474188402360356),(1108,1802349),(1111,123709756727450),(1114,572019281996005438),(1115,16779059357),(1116,572019281996062790),(1121,72845197092194933510815880),(1122,571992890495352870),(1124,33854018585810625662386222),(1125,69823350833184),(1127,140204243271902),(1128,3726625153942532038697),(1134,1044961022799618212),(1136,34088551882790),(1139,1040455223679312073),(1140,9408947495057036394670),(1141,454892702644117542),(1143,2398315445652467793924),(1144,571992890495377446),(1145,522471988305362964),(1147,436895898602479645),(1148,69827176415287),(1149,454917442998018089),(1150,1085473625417900192),(1152,62129655373895),(1153,1085498367650955437),(1155,454914145604223049),(1156,574464934056645516158470684704),(1157,414377898519330836),(1158,15369732269),(1159,4169401049959085973511),(1163,222105711263773),(1164,14905478154053499658272),(1165,74356059178275094828253334),(1166,495452588020785190),(1167,9408965512754617892927),(1168,454910296977907782),(1170,382843355278901268),(1171,1031437028099858577),(1172,69825297104947),(1173,436900846605959197),(1174,222104905957405),(1176,1148538315932745878),(1177,140204243271870),(1181,35737819324454),(1182,1062972671590498460),(1186,1071983720276877513),(1187,1085498367650930864),(1189,139650863194285),(1190,106115691372716),(1193,123709488275589),(1195,972895730301067411),(1196,454910296507842580),(1197,8302025731200729120908),(1198,9408965501208202059959),(1199,85768417058849),(1200,60480052568102),(1204,38387490413869084560539692),(1207,67627347927110),(1210,8892344072205848141984),(1213,454892702778163205),(1217,869295895434494097),(1218,9408708773487305965734),(1221,16779190501),(1222,70126220933327874010955926),(1224,454917444138770437),(1226,9408965512751396298927),(1234,572019282331623472),(1236,56631627399206),(1237,14764957805),(1239,131951059410985),(1240,508942496181780497),(1248,69826572460049),(1251,56628540219439),(1253,8892344075504718643407),(1257,3136320334185749331972),(1258,508960089106317320),(1259,508960089911697440),(1262,31131979875570177766735876),(1263,140204243140798),(1266,69825498669118),(1269,1639370194458222636),(1270,53332421550112),(1271,454917444139106381),(1272,522470889196527684),(1273,572010485097168925),(1274,572010485097603104),(1276,140202632470718),(1279,1080994217999442092),(1282,2353039319001465177594694065405998),(1286,463924642386993193),(1287,69826371133495),(1290,140203907670199),(1291,508960090381475872),(1292,990861744392740958),(1293,69822679752751),(1296,995359295028215828),(1298,8523620411),(1300,59380406452260),(1301,53331683303456),(1302,15053052124237241376800),(1303,990910129817329812),(1304,522471438348148791),(1305,463926291318824992),(1306,9408965508355497582782),(1307,508963389318750249),(1310,72846488431829686724542526),(1311,4132561614353581309996),(1315,33852284393686771224117264),(1317,1040453574143418569),(1322,118209782145156),(1326,3542193746400837730332),(1327,522476937315917860),(1328,59380540940324),(1332,1859804),(1333,105007051849766),(1334,9408924972660920287408),(1335,522476937315917892),(1337,74357498236005668642668679),(1338,680113367083835445),(1340,69825297080375),(1341,69825297129531),(1343,14832804046),(1344,990910129817288852),(1345,572024229395554336),(1348,22542538678277),(1349,1040449725718405270),(1353,972895727079120967),(1355,901254504443870099548657999913),(1356,1837521980522930254),(1357,972895723387936791),(1358,69826370846779),(1360,118761551274131),(1363,571992889958408224),(1365,7969961829224622252167),(1367,314465183056012789434441646124),(1371,9408947495606255362220),(1372,14905473675745324285998),(1373,869295895433977889),(1375,16175112379),(1376,137455128232110),(1378,1824027674583752780),(1379,70126220825214540153864254),(1381,132504104681649),(1383,15839436957),(1384,463926291520200745),(1385,9076798001593969721415),(1386,9076798001593969074199),(1389,981902929958609095),(1392,574473094970082798742581878982),(1396,8523395679932774531204),(1397,140203907522765),(1401,53331616145440),(1403,463906499438460975),(1406,109406776270916),(1408,1076486768202145926),(1411,436900846606229533),(1414,1918587497101152796676),(1417,137455128584412),(1423,508960090515644448),(1424,4990042280206309504225034221305990),(1425,508963389319012425),(1426,572019281996030017),(1427,53332153114679),(1429,30225949719762040749342724),(1432,69825498578973),(1433,572019281593180192),(1434,572019281593180189),(1436,508960090515800137),(1439,9076770979996407218326),(1445,1031445275377049801),(1446,4280108551393277190180),(1449,8892393620598513279152),(1452,990910679573217413),(1454,62128917299217),(1456,8892344075504718635209),(1459,35737819324438),(1460,9408884439714182586569),(1461,1148555360108077278),(1462,8781695141208057897161),(1463,69823350833169),(1464,1148550411231813822),(1466,10469515297),(1469,1031442526463664276),(1470,137454792908957),(1472,17114603677),(1476,9076798002144061571207),(1477,53330676531248),(1478,53330676473904),(1479,1085495068914892964),(1482,118211795853513),(1483,1130525566757953671),(1484,62126769496081),(1489,8781695141207319584934),(1490,571992890495352854),(1492,508967235931873297),(1493,9076798003793396162695),(1494,508967236401635369),(1495,17114734821),(1496,9408924972659309617328),(1500,67405584369311056089612424),(1501,4990042282019735149658621567631494),(1502,9076798003793396162710),(1507,1013428677710069956),(1509,30829748465705265861550086),(1510,65289853509024612403519621),(1511,586853704731496090487578239174),(1516,1837528577726980174),(1522,123709689569481),(1525,131957436235919),(1531,53332622876701),(1532,69825498677277),(1533,69825498619933),(1536,140203706343614),(1537,140203907670206),(1541,9261373532570748764310),(1548,131957302001805),(1555,140203706032311),(1560,123709488275604),(1561,132506520920221),(1563,8855464097052643008660),(1568,1794205),(1569,9224480048822248685746),(1570,9076870068535266394151),(1572,3959873574),(1577,16175038637),(1579,15101305038),(1580,4280153587390423343172),(1582,30239120080915),(1584,1918587496001439842308),(1589,62127776063527),(1590,123709488275652),(1591,34156213138218936416452684),(1597,53332622811168),(1599,30829305680793252013326340),(1603,27203967239144242988359686),(1608,12953042996),(1609,508967237542551600),(1612,14832746653),(1617,463904850171043881),(1623,69823350833181),(1625,572008833883758630),(1629,63778453209133),(1631,224854490390574),(1632,31131795439656287464644612),(1633,3800484189480675614761),(1638,34156176249234388490338350),(1639,950323299224297492),(1640,572024229798355023),(1641,26391030702085),(1644,69826370871355),(1648,62129789599789),(1652,30829748429675369062522886),(1655,572019281995808830),(1656,3431328597536392921092),(1657,15839535261),(1659,8892402629996791070865),(1662,572019281996005414),(1666,62127776071725),(1674,1819489987142754345),(1696,17114603548),(1697,8456503324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696908 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7e2069c9070f45 0xa6414b80d90306 0x5be069866b08c2 0x13943c982f10f36) (w 0x7c404f80670ac2 0x2b424441e9808a 0x7e62ba8720815b 0x7e43d18151039d)) (q (w 0x1ea4669830d060e 0x34c0b78467015a 0x10941a0821d0f36 0x27c3c9804503d2) (w 0x15842b484e503e2 0xc3c3d440ad80ce 0x1f02069c0ad0eaa 0x20f433581810a56))) (q (q (w 0x13520a8c299053a 0x1194079869f0a56 0x3843c886e30bca 0x21143d3815182a2) (w 0x1e4c20084e50d0e 0x1d543d481cd013e 0x5be0f88507015a 0xc9a0a8c68702a1)) (q (w 0x17ac55f8655042e 0xd040a881e98f4e 0xa443d480d302de 0x15a4272809f0f26) (w 0x1d5420080670ace 0x7340f88507015a 0x5460c0847881a7 0x1a1c270818101a9)))) (q (q (q (w 0x19c2b0856909ca 0x35604f879303e2 0x87411681e90681 0x15a404f87930522) (w 0x2b43aa80670ace 0x1384059879082df 0x93c03d4005800a 0x63c01582c50bf2)) (q (w 0xae0db81b1037a 0x58438281510db9 0x15a423d80d30056 0x2b42c180670ace) (w 0x100404f8793000a 0xa434384e50a0e 0x6f2015c1f1008a 0x6cc03a804f0126))) (q (q (w 0xa34238814d02e2 0x19b2027c29704be 0xe5c34b874f02ee 0x18b43d286eb0d42) (w 0x13c0c18181031e 0x3642c180af0f52 0xd0417880d5022a 0x1414015821d02de)) (q (w 0x19c2b385610ad2 0x1e4c00280ad0eaa 0x13942838401013e 0x7c402280290d0e) (w 0x138405c8790800b 0x139434380050002 0x1e6c0f884010a0e 0x141427c83dd008a))))) (q (q (q (q (w 0x1ae435482d08003 0x144c47c40058d7a 0x13e0a380c48057 0xf743d4802b028a) (w 0x1a744298045000a 0x7c400086b90d52 0x1592002c09f0f26 0x195c07685d9072e)) (q (w 0x2b2c310800b0012 0x17fc0ba827f0896 0x2e0f7853907ae 0x1e4c0f88045009d) (w 0x1134062402b813e 0x17ac015c02b0ae6 0x2bc30c810f0016 0x19bc35e80450522))) (q (q (w 0x435c86ab0cf2 0x27c3c981f10052 0xaa005c0050a72 0x1e4c0f88001008a) (w 0x160028539013e 0x32443d180710fa9 0xa4400580051102 0x1a1c04f8793008a)) (q (w 0x435e85df03e2 0x67c022879b0052 0x27fc35c400183e2 0x1c3d140058d6e) (w 0x1b143d2866101ca 0x2e1808a7b116a 0x2ba44c684bb0bb9 0x324075839d0342)))) (q (q (q (w 0x1e4400380fd098e 0x26944d588388053 0x2c28980290f4a 0x1e640d482350606) (w 0x2e3c885070c62 0x149417888830d6d 0xc6c3d4801f0f42 0xb6a014c94d0bf2)) (q (w 0xd8c1e280218042 0x107c2558a550832 0x2cd43cd84b915b6 0x142427d8a7f0f22) (w 0x11b434d87a70a1a 0x1e92015c0190f3e 0x3c3e987c50432 0x12e4555849116b2))) (q (q (w 0xd2c198404588da 0xe043628557093a 0x1e6c21c8b3513ca 0x643cf802b008a) (w 0x1a143d3852508f6 0x1bfc0a686128057 0x1e9c51289e50212 0x1e843d1868b0a4a)) (q (w 0x23ec42f4045803e 0x4ac55d86610d92 0x13941a6855b0d8a 0x1143188c5300b6) (w 0x1e8429283290522 0x1e8c3ce87a9003e 0x14942fa802a808b 0x2aec3d1801f0f42)))))) (q (q (q (q (q (w 0xae00f87a10f52 0x1a7433085150d6d 0x217c34681550d8a 0xca4148802b0d82) (w 0x1ea400f87a10a4a 0xbc401480450f46 0x3ba014c94d0636 0xf4c3c9402b8976)) (q (w 0xebc00987b2808b 0x26bc3854013876a 0x1e42027c7a70f1a 0xe4678406789de) (w 0x198c46284870906 0xe6260876b0cca 0x1c61eb83db0a21 0x1d6000801f0fc5))) (q (q (w 0xc0c51e821d1195 0x1a743da844b025a 0x22044c5850718ae 0x1fc45d785eb1026) (w 0x7243c9407580ea 0x24e14285ec80f7 0x27e42983fb10e1 0x1e4a056c67f0511)) (q (w 0x13bc3d840b382d6 0x117c1e240b98ffa 0xcf2062c4a907b2 0x34e41681d9132a) (w 0x1e4a06ac1c50f25 0x32414640e59186 0x1b4c26689468193 0x3f61638a9c81df)))) (q (q (q (w 0x74414186691975 0x11fc2f0410f8e62 0x516468834d0cba 0x11b45ca831915b5) (w 0x1afc6a141478726 0x1e820a8c12d026a 0x4d42074161826a 0x9e09a802682d7)) (q (w 0xac44a58321116d 0x1a6c27a84c701d6 0xca40b0823f0f3e 0x5be5ba80ff02a2) (w 0x1e4a0b8c9590f35 0x1a1c09682b70016 0xca413d80cd0f3a 0x5443d4816116ea))) (q (q (w 0x228c271400b82de 0x2c3d38151845e 0x58413d81310f1a 0x1804327400b96ea) (w 0x144c28c86db110a 0x157c21884370ab6 0x32fc51688848263 0x17320b7c13505ca)) (q (w 0x174c3c941758a1a 0x716349864c82ef 0x11520e4c6910435 0x12ec18a41cd8d26) (w 0x7c618e824683d3 0x1d5a0fcc1411305 0x294051420d8d4e 0x29634780c08147))))) (q (q (q (q (w 0x1f7a060c0bd12f5 0x196c19841fd83fa 0x8661258792842f 0x1e4a10dc24d0f25) (w 0x94c3c9416382c6 0x91e12a8792845f 0x1e4a125c5cf0f25 0x17443c9424d8b8a)) (q (w 0x94e2e48792849f 0x1e4a12ac5cb0f25 0xaec3c9427f8572 0x95e12b87928533) (w 0x1e4a121c2430f25 0x17c3c9406580ca 0x5a60b4879280bf 0x1e4a14ec2b70f25))) (q (q (w 0x6543c941938326 0x66e0cd8792832b 0x1e4a0ccc1990f25 0x5b43c9416782ce) (w 0x18e031879282db 0x1e4a0ddc1bb0f25 0x7043c94197832e 0x6fe0df87928383)) (q (w 0x1e4a0e3c1c70f25 0x6a40d241c38386 0x5ce0d48172834b 0x1772150c1a90581) (w 0x6a42ed42a58352 0xade0d485d68563 0xafa15cc1a90585 0x31406b41a98352)))) (q (q (q (w 0x35e14285b0818b 0x71a142c0b30b31 0x6642dd41c7848e 0xafe30787c68577) (w 0xaea160c78509a1 0x1a1c29842bb8d32 0x6ec3e2800e8587 0x9fc0e340238046)) (q (w 0x71e29981008377 0xb46331869f0d8e 0x261216dc2990679 0x1f6a189c19904fe) (w 0x19843bd43158c0a 0x22d436180d90a26 0xc66301830f1082 0x1e5a193c0bd18fd))) (q (q (w 0x364420432d803e 0x106c0ce82a68663 0x25142e1857f0c52 0x30da0cec3910d2e) (w 0xd0464c820f0882 0x28d2153c9330eb2 0x2834300866914d6 0x2cfa19bc183010a)) (q (w 0x2d643ae43399642 0x9e12b80268717 0xe5e45a8a9319dd 0xce21ccc0db11dd) (w 0x10c59f433988da 0x8601280208087 0xa2a012c03f0085 0x6c43340438166))))))) (q (q (q (q (q (q (w 0x1a5418f401b803a 0x56c0eb802e803b 0x22043f480950b82 0x291a0ebc5eb0afe) (w 0x63c47581b300a2 0xbac17184d90162 0x2dc0aa833f08ee 0x1240d2405184c2)) (q (w 0x2b2c128801d0a86 0xc6c19e81f1048e 0x12627e8852803b 0x55405d84ef1215) (w 0x7613f801c8163 0x63e35783b91261 0x94640d8ca304c5 0xb8c37182c10e39))) (q (q (w 0x219c06081590586 0x30605d857b04c2 0x1df2131c1631059 0x24c43de803f0bde) (w 0x2444683dd0a7e 0x363238645001a 0x1d142d583cf0709 0x1b8433389dd1656)) (q (w 0x54c47b84890586 0x2ec17582e31216 0xa2e2c783dc807f 0x25644087e90129) (w 0x53449e8849092d 0x2ec40f85eb1216 0xb0623d80b109de 0x64c2468025037d)))) (q (q (q (w 0x9bc00786b91582 0xa3c14380cf0cf6 0x91c14c80f90dee 0x94c0ca8248804b) (w 0x6fe0e482b281f3 0x2cc27082210fe9 0x139419482e70a4e 0x60c48e424990a6)) (q (w 0xc7e29c89ca8567 0x3e412185790e85 0x2e3a121c2530c36 0x92c059839b8dde) (w 0x243401881728743 0x17bc10d865882e7 0x12f45dd421b8496 0x82a1d1c6930a76))) (q (q (w 0x82e30b8a6d1206 0xda21d4c0150769 0x1b521d5c7a30bbe 0x1a4c29d8b7100ee) (w 0xec64ba83dc80ef 0x1dc0d383350381 0x1ef421481ef001a 0x2ec45a984270a76)) (q (w 0x115c12386570c3e 0x49c48c400d82ee 0x11bc4f68b1f0e9a 0x246203bc13515e6) (w 0x2c7c3a68513123e 0x4d423789ed15e6 0x1b410c81f2824f 0x59c2cb41ef82ce))))) (q (q (q (q (w 0x58c28e41678bf2 0x2bcc4f6852c83e7 0x1e9c21c846f024e 0x2752093c1350f36) (w 0x1e941a68369006e 0x49a01bc79b0f4e 0xda093c5830d4e 0x1e7409387a3014a)) (q (w 0x3ac27b40378f32 0x7ca093c29d032e 0x1140024197853a 0x1a5401b4005832e) (w 0x1201bc7970f42 0x1e5c01b80058d4e 0x2bcc65f83d4806f 0x11bc1308af713da))) (q (q (w 0x208403b8b6683e7 0xb7c0b7407783e6 0x201457b89d713da 0x4d413080771006) (w 0x12742d2806880ef 0x32fc5ec85190c76 0x2bcc58f855f05ce 0x98457b893b026a)) (q (w 0x202c40681f38872 0x4a03bc0770ffa 0x275210cc0b50902 0xcd6375852f002a) (w 0x219c0ff80e101b6 0x2bcc2778a990432 0x10e4130855f13da 0xe36302838c83ff)))) (q (q (q (w 0x7421dcc1df1a09 0x2a62182c3050616 0x249219ac4e7066a 0x2a6429783350432) (w 0x36c2ab84e7071a 0x21043f3811d0242 0x7fc09783b9060a 0x1fb43fc811d8872)) (q (w 0xdc03b87ef0fee 0x14bc57e40778f42 0x62406c80db095a 0x8c41778c490592) (w 0x133c5c68af30f4a 0x13bc58f84c90a26 0x1dc26284390abe 0x58400b879f006e))) (q (q (w 0x214201bc79b0f4e 0xfac23488850816 0x1b6c300863b19c2 0x144c17882f305f2) (w 0xdc3ce40778992 0x2c0425540378f32 0x1b5436b8679172e 0xdc3d041898d26)) (q (w 0xf744518790806f 0xbce04f83dc8463 0x1e7c0e6c61d039a 0x1e7400b84c5006e) (w 0x48e0918556806f 0xbe60818b81006d 0x9241d543058f32 0x100430086b70f2e)))))) (q (q (q (q (q (w 0x1a9c3c183e7000a 0x14ec2a686bf1a86 0x5c3cf87a50d0e 0x1e6c3cc8305006e) (w 0x315c35e40058f3a 0x22ba124c61d0be6 0x187c1ee81d905aa 0xf9c30e82d30492)) (q (w 0x21541914249884a 0xbe400280370d26 0x95c1978332800b 0x5c002879e806f) (w 0x1d6a002c7990f3a 0x95e18d86a706fa 0x143cb827f0d26 0x1e8408e87a685f3))) (q (q (w 0x1e6c19486bf1922 0xbe600282f90f4a 0x76349801d0f2d 0x73617c84c50399) (w 0x73417cc0010659 0x21e44ea4005800a 0x143ce401b8036 0xf72002c79d033e)) (q (w 0x12630e80491146 0x5ba0e6c4311455 0x1d3448c82ff05ea 0x5be4f689d7039a) (w 0x1e640b082f58f4e 0x17cc04c43058f42 0x32641ee86bd0a7e 0xbd204cc8a30c3a)))) (q (q (q (w 0x1243c842f5826a 0x1e843cc82f505ce 0x139405f8cce8647 0x1e0c28f850702ca) (w 0x315a197c6890d26 0x14ec1978b610c3a 0xc8e3ce80050646 0x67a0b7c13502dd)) (q (w 0x17e40f743238646 0xc8e191879c83df 0x84410a84a31469 0x70c49381ef03b2) (w 0x194353824f0166 0x22441c78a5483df 0x846136829d032e 0xcbe19182158f2e))) (q (q (w 0x14fc110c2210729 0x2ebc04f858107ba 0x161a19ac6930c3a 0x15ec1ab85a70c6a) (w 0x3843d186eb070a 0xb1416481ef01b6 0x1d4444287910e8e 0x89c4eb84a707aa)) (q (w 0x7343c6821d03be 0xe945c6813513da 0x1a9c3438239002e 0x1e841978323000a) (w 0xcd43d341ef8f4a 0x1cea0f7c32303de 0xd4c62c42c58d7e 0x67c0f78798865f))))) (q (q (q (q (w 0x1410882b483df 0x1e7c0f78323066a 0x22620f7c79d002e 0xc8e3538755038a) (w 0x7bc3aa81c505e5 0x233c3a3859c85e7 0x7344f685130ea2 0x22a19ac13316ba)) (q (w 0x1b416e83dd00ca 0xd044168317063a 0xcd2045c22f0282 0x1e8c3c6857b065e) (w 0xe943d381c50116 0x1e94349849b0d0e 0x1dd4060408b8f42 0x1e443d184ef0af6))) (q (q (w 0x1e843d280c184c2 0x7bc17987970116 0x1e7a045c19f000a 0x140458017056a) (w 0x8be117833a8117 0x7bc34a827f04ad 0x1e740f784d70116 0x95e29f8ab68117)) (q (w 0x86c1788331031d 0x14fc35687bd0daa 0x91c5d882a307ba 0x95a10dc69302ee) (w 0x228c64c83dd18a6 0x86c06082578d26 0x2ec43cb87a10f4a 0x22c0028177048e)))) (q (q (q (w 0x2c9c3d040c183de 0x306060879f0f2e 0x1ec0e0805f034d 0x69e123817703e2) (w 0x22c0cf82910039 0x7a200ec1ef0182 0x740cf801f001a 0x1e740f7808b000a)) (q (w 0xb6c13181a6801b 0x18c40448299048e 0x7bc045800d074a 0xe7403f4005800a) (w 0x3602385b70b76 0x7dc3f387c904b1 0x24ec09a82fb171a 0x11e17a87a0803b))) (q (q (w 0x1e6418282e71a81 0x3c0b6836480ff 0xf740ec847304ee 0x15fc12a884702ce) (w 0x22624581950336 0xf744a3802701dd 0x1a44353861d0b1e 0x1fc00282530c2e)) (q (w 0x187404f828a804f 0x67c01387988117 0x82c1e8872e804f 0xf0429d8b6b0cee) (w 0x1fc1298027033e 0x1f40694027800a 0xc4c33d82730d22 0x9c002879704fe)))))))) (q (q (q (q (q (q (q (w 0x6c21c857c80fb 0x238408f81fe80ff 0x1fa060c2610536 0x23843f3884101b6) (w 0x326428840d385e2 0x834429809f0a7e 0x123c58f40ef8392 0x277c30085131926)) (q (w 0x167c06986911802 0x1e9c03e8027000a 0xaea069c7a10f36 0xe443cb83130cfe) (w 0x1401380d304aa 0x14077802682db 0xd040a0878c832b 0xa5c21f821d05e2))) (q (q (w 0x18040bc863b0c7a 0x29a42ef8b6d0b76 0xe443488c990d7a 0x69e0e482610f4e) (w 0x274c442830b0fcd 0x78c1718a1713da 0x4bc05b84f107d2 0x1e4443387a309de)) (q (w 0x9843d381a7017e 0x9c12a816d032a 0x67c3d0800501a6 0x34c129877e81a7) (w 0x1f2069c027000a 0x9e01380d30002 0x2da4044407d842a 0x22612a86910afe)))) (q (q (q (w 0x18f4006842b0119 0x1af42ef8c190c76 0x2db45b486011932 0x22403282550d22) (w 0x2cc259828e801b 0x162046c57f049a 0x178c5d4815d0e0e 0x24844808379081a)) (q (w 0xd34201842f002a 0x34e42b8614802b 0x190c31d8901044e 0x139427686bd0bbe) (w 0x197c00a838882bb 0x5741a68907039e 0x10e41a6892113e2 0x167c00ac79b0d0e))) (q (q (w 0x1afc12687a30936 0x1e8435f873b0f4e 0x2eac3688bbc82bb 0x23741ee836d0a7e) (w 0x15fc059859907a2 0x1afc00a416d8d22 0x1e8c3d3849b0b3e 0x5b43d086bf0e76)) (q (w 0x1f4262815d0522 0x70a00ac005004e 0x7ac07681630336 0x14fc0c780f70bfe) (w 0x114c64c83dd0d7a 0x19435382550892 0xdc40a680c881db 0xf1c1a3813f0b16))))) (q (q (q (q (w 0x3433f857901da 0x1f4148868700ca 0x54044839104aa 0x3a006c027000a) (w 0x1e32064c05f00c6 0x1a9c11c87a3001a 0x3600a80050112 0x1e3427780651211)) (q (w 0x129a044c3470f22 0x275c2778b07080a 0x257c04489f10f22 0x8e41c88255001a) (w 0x5400286870d4e 0x1afc39d87a700fa 0x22a006c7a1004e 0x1400680158c2e))) (q (q (w 0xa64046400d833e 0x1429d82cc804f 0x163ce819f001a 0x1b52006cd150665) (w 0xbc406c83731816 0x1a4c651846b0356 0x2261bf890e80fb 0x330c3c883230f45)) (q (w 0x8cc2898bf70f36 0x1402387970f32 0x3b61198796811b 0x1e443c6814100dd) (w 0x309c4748beb041e 0x2d741ee87970636 0x3b4289854117ee 0x11c0468799038a)))) (q (q (q (w 0x15da037c7a50d26 0x47408f81cd13da 0x18041ef80850076 0xbc42a0893307ba) (w 0x1a4c651846b00fa 0x1e9400b879f038a 0x11c00b879f00de 0x192a023c7a7000a)) (q (w 0x17400787e50776 0x2d4161406f80c2 0x11e02387a0811b 0xccc2ef8cf316e9) (w 0x109430082f10c7a 0x8d429d8693119e 0x11c3cc800501db 0x3dc196804681ef))) (q (q (w 0x14023853b00fa 0x11e0cf87a50f4e 0x275c0a984391655 0x219c244808d0246) (w 0x2ec277812f0162 0x21a03ec2610ec6 0x5ec3c282230616 0x11f41d7408784c2)) (q (w 0x3de3a98a971462 0xa9409e83730249 0x3dc2c181551242 0x1b8c374876f0ea2) (w 0x74416480db0dba 0x48c0bc84e70772 0x1a1c1d284390182 0x9843b181fb0b3e)))))) (q (q (q (q (q (w 0xa9a043c08700fa 0x1e440a08c9909be 0x18045fb87a3009e 0x8cc613831b0a26) (w 0x1e6407787970392 0x14023869102de 0x3de0b08b1e8183 0x13a060c0c10f41)) (q (w 0xe440a085bf0c02 0x1e6c5348c3702f2 0x326405780b5046e 0x7242de8155028a) (w 0x5bc3cc80ef0f46 0x1a443b1807d0f22 0x3040fd8261008e 0x2102060c7a1000a))) (q (q (w 0x24ec17d817b0732 0x1e9a077c2610ec6 0x22a431e40c18182 0x43cb411f846a) (w 0x180408f879912ba 0x1a9c29e83e718ae 0x1e9c00280c1008e 0xbfc1774047833e)) (q (w 0x28d4300863d03ce 0x58419982f1058e 0x1a9c0238005046a 0x18ac0fa81308183) (w 0x18f42ef86bb00e2 0xb841788a350c02 0x3fc277813b0666 0x1411a86930182)))) (q (q (q (w 0x1e92038c7a10d4e 0x18f43d182070a6e 0x139435e85df0bee 0x8d419982c70ab6) (w 0x128c0b087a1160e 0x11c34380710a26 0x11c1624071800a 0xbfc098407180e2)) (q (w 0x30619982f1058e 0x30208fc1ad036d 0x18f42ef86bb09ca 0xccc17886d70c02) (w 0x1a9c00282350d26 0x11c35f873b02c2 0x18f410380d28183 0x139427386bd0bbe))) (q (q (w 0x21fc199855b0862 0x1cec1ef823502c2 0x1afc06085130946 0x1c42cf8047000a) (w 0x3172038c7a10d4e 0x1cea060cc61161a 0x11c00286bf01da 0x5c3cf87a700e2)) (q (w 0x2bcc3a640478f3a 0xd6a038c9ed08de 0x994243833f09da 0xc05a8467011a) (w 0x2fdc11840038d0e 0x27e430e85130a7e 0x1e8400b80470f3e 0x187404f84a081a7))))) (q (q (q (q (w 0x5c3cf80ed93f2 0xa6a092c2f1008e 0x1e6a098c269012e 0x1e8209ec7a506d2) (w 0x506092813f9716 0x314a0a9c0ed008d 0xc6c3de87ad1932 0x2dac12887990162)) (q (w 0x14353861d175e 0x1eb20aec2c5008e 0x1e6418d88a317ee 0x574289853f07ba) (w 0x5763d080470c3a 0x5b606981250282 0x94402882570f75 0x18c43fb861d175e))) (q (q (w 0x5be0028ca3008e 0x1a4c0b78617119d 0x1804159416f808e 0x1afc64887f7005a) (w 0x11c0b78015000a 0xb4367808a805b 0x34c092802d808e 0x5c3cf814102da)) (q (w 0x1e7c0168152824b 0x924023402d802e 0x5c3cf81250283 0x5c50a87e2824b) (w 0x14038800c82a7 0x148c2048128801b 0x4a65d7804680e3 0x34e06982f102b9)))) (q (q (q (w 0x1ee2024c0490f59 0x15243a640998132 0x1c044f680f500e2 0xb9c09a800d0006) (w 0x1d0416582df0656 0x494002821f197e 0x11c17380490132 0xf7436782208007)) (q (w 0x1874076809f0116 0x11c3d08003001b 0xca409485810d26 0xe00b879f01a6) (w 0x14024c1fb01dd 0x1a4c0948581001a 0xc0cf8329008e 0xb417880ec800b))) (q (q (w 0x11c002879f0006 0x11c00a8003802e 0x16023800302a6 0x3600180dd008d) (w 0x3401682f11805 0x1e8400280470006 0xe3ce827b0282 0x142424883f70151)) (q (w 0x12bc06c87d6800b 0xc23686930312 0x740f987a6801b 0x1e6c3d0800308f6) (w 0x312200ac7970f32 0x127417780690b4a 0x177c18a863b0b42 0x1f2419982270d7a))))))) (q (q (q (q (q (q (w 0x157c27284c900ee 0xc353847b163e 0x1e9c3d281610872 0x563cb80150d26) (w 0x1e6a00ec9c7122d 0x563cc87a1002a 0xb625c846d06b9 0x5600a80718006)) (q (w 0x127452a8ad300d1 0x11b423d80ff0196 0x1bcc33e40698206 0x441b580590f46) (w 0xdcc1bf84b514aa 0x2a041a389d5075e 0x2c7c264846d00d2 0x1e9c21c855f09ca))) (q (q (w 0x1e6c3d28693039a 0x1a9c00187a70472 0x1e6a02cc1610422 0x1a628987a701ee) (w 0x1e8403480590029 0x56001802d0f32 0x2bac30e871110a5 0x50c21088ce80b3)) (q (w 0x1a4c00a84b70746 0x48a00ac00308da 0x1e9c3d084e50872 0x1e5c35386b90f36) (w 0x12dc006879680d3 0x52006c00300d2 0x54648800d0466 0x6fc001802d0d7e)))) (q (q (q (w 0x66c539400d8006 0xc02c800c802b 0x11ac56a8336801b 0x1a9c3cb87a50d26) (w 0xb6006800308da 0xb601681bf0005 0x180451a82f1027d 0x1a9c21c8235175a)) (q (w 0x8cc006879b0f32 0x1c43d087a7005a 0x21fa016c00300b2 0x10e411a837502d6) (w 0x1a9c3d382a10e76 0x34001802d0d7e 0x2e2a034c00300b2 0x16440282350fc2))) (q (q (w 0x3400180690fda 0x8d4005887e80d3 0x1e9c39d86a70872 0xc02c800d0d7e) (w 0x324401680690f36 0x12aa006c02d0d7e 0x1a4c00684b9028e 0x72c3d0800308da)) (q (w 0x1424429400d8006 0xc2a0853f07ba 0x8bc3c6400d801a 0x2254007402d8266) (w 0x2e543cd405994aa 0x1c609a879880d3 0x208a03bcac5163d 0x203a045c80f023a))))) (q (q (q (q (w 0x2ccc3d340998482 0x2fe204fc00d0f52 0x1e6a054c7b10172 0x343d4409f813e) (w 0x2aba069c5250197 0x10b4172874d05ee 0x37623789f50aba 0x161a076c73110cd)) (q (w 0x1e8c178834d0e06 0x1af444087890bbe 0x139406e87990f1a 0x34c2ae855b0876) (w 0x27e34480cb013e 0x37637180970e51 0x27e3cd809f0f39 0x27c069892b0f21))) (q (q (w 0x34e09a809f8f3a 0x86443381e305d9 0x1e1436340ef8e66 0x3de07680f5861a) (w 0x1f9c06d832701d9 0x20f43c2860d1966 0x2a6453c8a0f061e 0x321a077ca7901de)) (q (w 0xc3c07689e50fce 0x3d4092c433023b 0x4a6292855714f2 0x217c3cb80290059) (w 0x1544077802d8f32 0xb209fc0ff0aaa 0x34c09f87b70252 0x1e6c07f809f0196)))) (q (q (q (w 0x154453c80f68253 0x4fe1728ce881ef 0x1d243a785850f5d 0x1c5438b866d0506) (w 0x1fc0c6809b012e 0x98435085530c06 0x1e7203fc68918d6 0x342a540978252)) (q (w 0x27c04b85250137 0x1c447e87a68253 0x19c2ab84390256 0x4d442f81290b12) (w 0x1c63cd809f012e 0x4342aa855101dd 0x1c404d80d30172 0x492077c09f012e))) (q (q (w 0x3d42ab87b1085a 0x3bc094823b14f2 0x25c03880d30136 0x27c04b8495013e) (w 0x25e22880ca80e3 0xc3c3008c451965 0x121a04dc525141e 0x274c1ea84830432)) (q (w 0xed41ef837700aa 0xd1c1b689f1075e 0x34e21c8292813f 0x165c2ca8031013d) (w 0x145c27384d48063 0x274c3508a9d059e 0xd241a784690ee6 0x2c8c2d481af076a)))))) (q (q (q (q (q (w 0x33842ef80310af2 0x180c14a8c930fb2 0x10e42c186890112 0xac43d380710f4a) (w 0xc63cd80cb00e2 0x201c4118cc3103d 0x27e07e81d08113 0x3be3d28cc30f45)) (q (w 0xcfc05a80fd13b9 0x77405289611982 0x201440188010c06 0x1c4018808901de) (w 0x6142d44031801a 0x28643ec40898cce 0x8b40a7834281df 0x18242f288850e26))) (q (q (w 0x139427384ed01de 0x14945128557082a 0x32c018859f0872 0xc63cd87a700e2) (w 0x201a07ec5250211 0x5540e740a98152 0x18341bb896e8253 0xdec442414199a2)) (q (w 0x6140d9414392d2 0x1634223405380a6 0x804273834d0cba 0x51e318868909ca) (w 0x1e643c680290f11 0x14942ab843b02a7 0x32c3cb814708a2 0x1e6c018849b00e2)))) (q (q (q (w 0x1efa033c067028f 0x125a0aec54d0582 0x1e8a0b0c347029a 0x242c1a3814d092e) (w 0x19c09480bf0912 0x19e0388031028e 0x122448581611001 0x1ec405c86fd0162)) (q (w 0x1c4018814700ce 0x19e03880490063 0xc40458697010d 0x13b4006882500e2) (w 0x10b43c5408780ce 0x2894076811d0902 0x10f2045c4ed141e 0x2a0c65187e713a6))) (q (q (w 0x3b407b86a1060e 0x139c0fd82610d12 0x22a05cc07309da 0x1c4043808b80e6) (w 0x21e03380ff0062 0x22c0a28881103d 0x342728067010e 0x19e07f803100e2)) (q (w 0x1edc51281250245 0x3fc0658073010f 0xc403880670092 0x2894304811c80cf) (w 0x12440280f7941e 0x34403807309da 0x16f405c411d81fe 0x17ac3b688008173))))) (q (q (q (q (w 0x120408e86bd0bbe 0x3fc27280490172 0x23ba05cc00d100e 0x47603982fd0fce) (w 0x2014091843701ed 0x23408e807301fe 0x7ec00688070172 0x328c2038ab881ef)) (q (w 0x283c18781230dd2 0x18c403982610ec6 0x201c05c808d01ee 0xc40fd800d00ce) (w 0x124045406780e2 0xc4006809909de 0x2092045c06700e2 0x1f63df815d00fa))) (q (q (w 0x4740398bf9010d 0x22c03e81fb011a 0x19c0388031001a 0xc600680670152) (w 0x19dc31080e307b9 0x28a033c6590ca2 0x2e545a583dd0b02 0x9e40688339083e)) (q (w 0x224a03ec46d0eba 0xe5a043c5eb0766 0xf72045c2fd14ea 0x2361f88191063e) (w 0x19a04cc38b0925 0x1f2033cb130bd6 0x28bc2488b590fa6 0x1f634d846d0972)))) (q (q (q (w 0xd12033c6a900cd 0x822051c5350a72 0x2a6186820518d6 0x12dc28080a30119) (w 0x2e61c884dc811b 0x1b8a068c7691109 0x73a071c0e101b6 0x9342db40f78502)) (q (w 0xa0a091c57f0332 0x13a41ee41258456 0x11241ee4129870e 0x19e0338b12828f) (w 0x5763cd878f0f45 0x58608881070abd 0x68c3cf86970135 0x1e8c2bf824d08f6))) (q (q (w 0x5b63d087a90f4a 0x2b1203bc67300ed 0x4340858b3907da 0x1e14054407780ee) (w 0x1dc49640a984c2 0xe043f3807e80ef 0x74416382c91892 0x5b405480770346)) (q (w 0x1e843d484390772 0x1e7a03fc47b0f4e 0x1e843ce80170062 0x33a203fc3a500fe) (w 0x1f9c09f410b8fce 0xbf416f88f10152 0x1e9c3d087a90872 0x271c649407f80fe))))))))) (q (q (q (q (q (q (q (q (w 0x77c32740a98f0a 0x57c03b810e821b 0x6c13086890506 0x74203bc71d0e12) (w 0x10e4670807702c2 0x333406e40778aa6 0xbf45d289e50702 0x154c38e870900ee)) (q (w 0x2a4670863b0a4e 0x1ea421c801b0c06 0x98403f87a70f42 0x7e43c840778d12) (w 0x1e644e08b350f1a 0x1ea43d087a710be 0x1e8422880770f2e 0xc43ce40778f52))) (q (q (w 0xe0407185e48063 0xc3c512883d13ca 0x1e5c00d807f8a4a 0x1e3427282448037) (w 0x14944e080291672 0x4ac00d81350f32 0x1dc3d087a91666 0x4c3a5401b8f4e)) (q (w 0x3407d40138f5e 0x16a200dc01b008e 0x432023c5a70316 0x2a8403c40778c06) (w 0x2a625b846d12a6 0x3d207dc2f90035 0x1f9c12c84cf0242 0x231417e8ba505ca)))) (q (q (q (w 0x2a408140f584c2 0x198c34f81c68153 0xc0c16886c2821b 0x1a24091860105ce) (w 0x343d486970a9a 0x3ec3cc80a90f3a 0x297209ac01b0f4a 0x119417384890c82)) (q (w 0x1e8c1df834d0cbe 0x1ea43d3854d026a 0x1e64054879d001a 0x4d600d87a501f6) (w 0x221421a8349075d 0x1b0c363869f0a66 0x7d466c830305ca 0x1bec06f860106e6))) (q (q (w 0x1e9c2bf824d0246 0x66400687a90d2e 0x3ec3cc80a90f3a 0x143a06fc01b0f4a) (w 0x14cc00984350c6e 0x1bfa091c2270a56 0xc0c18486c50d3e 0x48c13e80f6827f)) (q (w 0x1e8c1a682e5027e 0x4d405a80bb01be 0x3d43cb80a90f3a 0x1e643d2801b0a9a) (w 0x343d487a701f6 0x40205dc3bd0f3e 0x1e7406e82e7017a 0x198c34f87090a66))))) (q (q (q (q (w 0xb9438e88b5096e 0x2e9404585270ed6 0x15341308af705fa 0x6c17c879919b2) (w 0x343d486030d12 0x37605d87a70f3e 0x1a6c4a98a550d01 0x1cac086883881bf)) (q (w 0x1e642a682e70606 0x343d4868905f2 0x1c3c22d40f58f4e 0x14cc01e818b0dd6) (w 0xb942098cef0a56 0x2d405e83030e56 0x1e5c06f879d01ea 0x1e6466c87a301ba))) (q (q (w 0x1ea4301801b05f2 0x1e9c05d879f001a 0x1d341c1879c807b 0x1c8425b86630d3e) (w 0x98457b808b0ed6 0x1ea40ee860319b2 0x2df43ce408b801a 0x198c2ef8b750906)) (q (w 0xe9c173827d0d3a 0xff41aa83011466 0x22c023845b03fa 0x7742bd88b91646) (w 0xbe43cc8cd9007a 0x180c344801b0a9a 0x1e9c3cf800d0f52 0xdba01ec23f0176)))) (q (q (q (w 0x254c3408443000a 0xbf45d280d9178e 0x11b413082f90f32 0x343d487a50d2e) (w 0x1243ce4005896e 0xbe43cc83a5000a 0x342002c03d0036 0x1b14295853304fa)) (q (w 0x1b7c242404787fa 0x1a74331869f03da 0xb94173854d008e 0x8d44658b750a0e) (w 0xf418182df0d12 0x6c17c87990f4e 0xb540fa8324808f 0xd452a87371796))) (q (q (w 0x6dc0d8806b00da 0x2bc140811b022e 0x1e3428382df008e 0x2dbc5ba82e50256) (w 0x1e5c054879d1196 0x1e6415c8235000a 0xf43d3801b05f2 0x1e7c00687a90f4a)) (q (w 0x5fc3914005877a 0xc0c3ee82e50826 0x2eb466c84350e56 0x1e7c00687a90c06) (w 0x1e64002803d0f4e 0x1611f801b05f2 0x8c157867f05b1 0x91c13f81bb0382)))))) (q (q (q (q (q (w 0x1200dc19904a6 0x19c31740238cea 0x194432c841b14fe 0xe6a01ac24b0bd6) (w 0x142c3a6403d8496 0x11e33989f3158a 0x1260768721025e 0x13ec0bc809d07b9)) (q (w 0xc342c982970a12 0x2894024406783ea 0x1e5c130825300ce 0x1e6400d800d0f52) (w 0x1263d2879f000a 0x124035c2f90f41 0x1c403540498f32 0x1e7c3cc83a50092))) (q (q (w 0x1240f188668093 0x143cc801b0f2e 0xda024c79f0f4a 0x53467481c11436) (w 0xaf43f382df02f2 0xa4417e88f110ce 0xca400287a504a6 0x11a01bc00d0f52)) (q (w 0x199c2f4406b8276 0x1f443d183bf069a 0xe9462b80230f3a 0x94c0cc809d0d12) (w 0x25c3d04023800a 0xdc3cb802300db 0xb943cf80490f4a 0x13ec2c940238092)))) (q (q (q (w 0x15fc2f580f9005e 0xbe34b825302b6 0x984187810b052d 0x1e840188067144a) (w 0x98412983a505f2 0x6c00687a90f2e 0x1e7c3cc80050f4a 0xde01780948037)) (q (w 0x16343c8834702e9 0x1e843d1803105d6 0xe9434482f9006e 0x1e943cc801b000a) (w 0x6e01180af0f3e 0x30c401bc4510f41 0x2bc3cf800d0f52 0x164a00dc01b0046))) (q (q (w 0x141c3d1834d0486 0x1c40da87a10fa2 0x141d2801b0f3a 0x1a2401187a50d2e) (w 0x1e8a00dc3bd0f3e 0x6c2cf8005006a 0x169428d81428047 0x149447089e50c1a)) (q (w 0x8c512830f141e 0x1e840188005048e 0x1e6417c801b074a 0x8e3cf800d0f52) (w 0x1e5c42f80290679 0x143cc82470046 0x1e8c45483688047 0x1e843c885071866))))) (q (q (q (q (w 0x1263ce807105ce 0x124002867500d9 0x8c3cf8005074a 0xf43d140238036) (w 0xf6002814d02b2 0x79c01a8a610f45 0x3400d859f000a 0xc401e80230f3e)) (q (w 0x1e7c1d282f90f42 0x143cc82470046 0x3a413a891a806b 0x19d401b403d8d36) (w 0x343d48035000a 0x5645a640498f3e 0xb9c3c88c330f46 0x1243ce80710f42))) (q (q (w 0x8c3cf8005074a 0x8fc00d8689006a 0x8e27280a68037 0xcc44083670e21) (w 0x74201ac15b0bd6 0x18c40398051144a 0xbe43d0801b000a 0x11c49640498f32)) (q (w 0x1d942c9810703ea 0x1e8c00687a90f86 0xe9400d8031006a 0x23c0a94067800a) (w 0x1243cb80670f22 0x1e8401880350f46 0x141d2879905f2 0x5ca01ac00d0f52)))) (q (q (q (w 0x12fc2f5803318ae 0x137c618403382b6 0x1e8c0a2879d0a02 0xce00d80050066) (w 0xd63d2803500da 0x7d4512809117f1 0x2b3c3c887c30b26 0xe9401880050bd6)) (q (w 0x343d480350282 0x99409240498f3e 0x1a7c3c886dd057e 0x179c51f8acf0ede) (w 0x297c1a583510bbe 0x554568857b00a6 0xc40a080490f46 0x18c41d282f90f42))) (q (q (w 0x1a2400687a9000a 0x1263cf80350036 0xb9c3d18c330f21 0x1e8433a879d1986) (w 0x6c01a8005012e 0xd63cf80490f32 0x6f439e81530351 0xbac0db879100ae)) (q (w 0x1e8404b879903be 0x1e7c00283a50066 0xce00d8035029e 0x802024c2eb0069) (w 0x1e442868acf0a52 0xbe43d080310092 0x1e7c00283a50f32 0x6c01a814f0d12))))))) (q (q (q (q (q (q (w 0xd2002c0330f4a 0x1611f800505ca 0x2e8a00dc52506f5 0x1164222403184aa) (w 0x2092019c25500ca 0x67201ac811001a 0x144c563404992ae 0xbf4478811302f2)) (q (w 0x196229814680af 0x3a033c15b010d 0x12e43298aab1542 0xc441f7407188da) (w 0x27a039c60f02fe 0x12203bc60300ee 0xb4c1ee40498722 0x40c0c88507063e))) (q (q (w 0xbe4043c4bb0f32 0x262045c0050f36 0x12e4545835914fe 0x23e23680050f36) (w 0x31042c9885d07b9 0x1c72048c8a30a1a 0x61c42080b701c6 0x1e7404787a51966)) (q (w 0x984292830f17ee 0x16c3f487970f46 0xb9c1758799048e 0x143cd879105c6) (w 0x22c3d0800d0f52 0x1b2047c79f0f4e 0xe0c1ea406d8116 0x80c63f86eb0c1a)))) (q (q (q (w 0x283c41789e501b6 0x32cc3f38841014a 0x1e5c3d1879d061e 0x91c02d87e90122) (w 0x23c292806d0f32 0x1e9c0bb808b0f42 0x343d480050f36 0xb9c3cc406d8f3e)) (q (w 0x312045c79105f2 0x107c1e284ab00ca 0x29fc031836315b6 0x1f4555805909f6) (w 0x18c434d802904fe 0x12e4173879900da 0x1e74034846d0f36 0x22c3d0852517ee))) (q (q (w 0x1e7c3c8800d0f52 0x15c43cb4059800a 0x1a600681d280c7 0x1a454583190f49) (w 0x1e7425c80590f2e 0x1b4002879b17ee 0x22c3d085250f22 0x1663cf800d0f52)) (q (w 0x11d44ab806310c9 0xe445f284450192 0x343d4825511ce 0x1e7c002879b0976) (w 0xac112878c80c7 0x33bc20985130316 0xc0c66c82e50e56 0xc6417c85070f32))))) (q (q (q (q (w 0x12ec03187a50c06 0x343d480050f36 0x18e02c806d0f3e 0x1de4363885f01e1) (w 0x66433f85450c02 0x1e84292879710c2 0x167c00687a900c6 0x1e6c3cf839104aa)) (q (w 0x1fac4a24069800a 0x32cc0bc87f280fb 0x9541c88069061e 0x1e8429280050f36) (w 0x1e7c00687a900c6 0x1e742d1863280d3 0x33f40388411005a 0x22d4181830f0f2e))) (q (q (w 0x1e8429280690f4a 0x1ea4002879b00c6 0x164036879f001a 0x7c043402d847e) (w 0x7e002879b0f4e 0x4243c685130055 0x40c28383030e6a 0x1ea4016868902aa)) (q (w 0x7c17c8799001a 0x11a2015c0050f36 0x2eb466c83e505ca 0x1e943018073134a) (w 0x8d401587a30092 0x7c31882f90f32 0x1e6c3d084bb005a 0x7e00687a9000a)))) (q (q (q (w 0x132c1fc895b0f31 0x2bc05f8ae100ae 0x16f41c885c705ae 0x1a243d1863f0f4a) (w 0x2843ce84bb005a 0x1e6c22b800d0f52 0x17543d2402b800a 0x1e6c015835f0093)) (q (w 0x343d4802d000a 0x2f408e87988057 0xb42de82f9016a 0x67423a816480b3) (w 0x18e25d86970dea 0x130c2358a9b0109 0x1e8c03187a50c06 0x1e5c01587a700b2))) (q (q (w 0x12ec3d4879d003e 0x143cd800d0142 0x7e13d87a1005a 0x24a43c884a50505) (w 0x1e64181852505ce 0x1ea400f868900b6 0x143cd84b9001a 0x1443c8402b88da)) (q (w 0xe442e3889b00ae 0x18fc43387a5015e 0x12e4236802b0f2e 0x5543d380050f36) (w 0x343d4802d0d12 0x14622887988057 0x343d4800500b6 0x20c2ad4057803e)))))) (q (q (q (q (q (w 0x1e34292809b0266 0x171c08e87990e7a 0x219c3d280b50d2e 0x15c3cb81a90c7e) (w 0x1e7405880a50f22 0x1a243d181550056 0x7c01680050f36 0x1e7c00687a90f4e)) (q (w 0x15e02b879e8057 0x40c3bb80670f49 0x1ea401680050f36 0x1fa43cc4059801a) (w 0x15c3cb805900b7 0x143cd879f0056 0x3a015c23f0f4e 0x13c3f2806f083a))) (q (q (w 0x180420d81a10846 0x170c4a2848b0dea 0x7c002879b0722 0xb4015800d0c62) (w 0x151c0108bb880af 0x292c4ab8079070e 0xe4425c846d0fa6 0x1ea4228801e8043)) (q (w 0x47c4754059801a 0x744087822d016a 0x289408489c10622 0x2c405280590a4a) (w 0x143cd80210f3a 0x343d4801f0a9a 0xb40aa802b0d12 0xe1c03283c28043)))) (q (q (q (w 0x2c404f40678972 0x13c033879d00b2 0x180c51b834706e6 0x15ec0ee8ad11172) (w 0x1e8c01087a5056e 0x18c400f80050f36 0xb4015800d0f52 0x1945e6800e8043)) (q (w 0xe1c0948adb0b72 0x12e45ca8b7b06c2 0x23dc044803e80b3 0x1643ce858309de) (w 0x15c3d28603009e 0xac00687a90c62 0x1e7c34d8021005a 0xfe00f80050f36))) (q (q (w 0xfc592801b00ed 0x8402b87a50c06 0xac00687a9003e 0xc3c07e401b8f3e) (w 0x343d4801f02aa 0xb401586890f3e 0x1e8a010c01b0f2e 0x143cd802100fa)) (q (w 0x1e7c00687a9003e 0x1e5c024801b0f2e 0x1e7c00687a90036 0x11a002c23f005a) (w 0x17c1e4401b8272 0x1b3425c824f0726 0xcca00fc00506c2 0xbf40b5806b003a))))) (q (q (q (q (w 0x740128798803b 0x1e9433b8b7d0f22 0x92c0178b8f0f42 0x1ea4059808d0bd6) (w 0x1e7c00f879b001a 0xe5a00ec0050032 0x180c17e84c101b2 0x5ac33984a68043)) (q (w 0xe044f281b90f22 0x1e6417e87a70f42 0x643cf800d0f52 0x1a5c3d24025800a) (w 0x192405180211712 0x946188501096e 0x343d4846d0f32 0x143d380190f3e))) (q (q (w 0x1c8400d81e0804b 0x180c22d855319c2 0x93400a401b8872 0x19243c8801b0f4a) (w 0xa3c1ba85af0dee 0xca417c82990f42 0x2cc00e87a7004a 0x7c3cd800d0f52)) (q (w 0x5600280190f3e 0xa7409386490085 0x643cf80150f2e 0x140224015800a) (w 0x762b587a48037 0x1e9c3d080c7033a 0x5740508b7b0972 0x342c187a90f36)))) (q (q (q (w 0x12e4555401f800a 0x11b43cd87970d9a 0x33c049402b800a 0x7e00f802a805b) (w 0x1ea40dc80231101 0x1fa011c005001a 0xae1a389d500aa 0xac08c8b310f21)) (q (w 0x1ea401187a70872 0xcf2011c005001a 0x1e5c014884504d6 0x343d48051000a) (w 0xb4082402b8046 0xac3d380d30f32 0x8c3cb80070f4a 0x343d48015003e))) (q (q (w 0x943cb400d800a 0x1e8417c80df011a 0x643cf801f001a 0x5602887a0801b) (w 0x7e00680030f29 0x1ec0e080410dd9 0x92c0598799048e 0x302011c005073e)) (q (w 0x14c0d984e100aa 0x33445fc80050306 0x22043d2869d09ca 0xfd40eb814d0d6e) (w 0x1e743cd87990d0e 0xc3d4805b0bd6 0x143cb8023001a 0x7640c980d48047)))))))) (q (q (q (q (q (q (w 0x59c38d80c9001e 0xa1c2d7827104de 0x9600280b3049e 0xe7c01280270039) (w 0x1e9c00187a90f2e 0x7c3cc879f0046 0x31ba00ec005001a 0x180c26185210a9e)) (q (w 0x9e03e87a4804b 0x160c27384ed004a 0xae3d3800d0f3a 0x1d1454481310dc1) (w 0xec3338385090a 0x76c04285a90a42 0x1a1c30181830986 0x1ea41d2802b004e))) (q (q (w 0x1e5c3cf80230f4e 0x9e006879d0006 0x1d143d7834f00fd 0x13b427384390e3e) (w 0x148430480ee8057 0x139c27680250056 0xc3d4858309ca 0x1e6c2c8800d0f3a)) (q (w 0x8c3d3801d004e 0x1e5c00680030f52 0x2aa00ec01f0f3e 0x7600e801f801a) (w 0x8e02e8061001d 0xe82012c00d0f39 0x141444027800a 0xb600286c08057)))) (q (q (q (w 0xa3a017c0050519 0x14136403b800a 0x106002851c807f 0x184a021c0050295) (w 0x141774045800a 0x126002838e808f 0x2c32027c0050371 0x141904051800a)) (q (w 0x15e002826a80a7 0x131a02cc0050209 0x1437c405b800a 0x17e002873e80bb) (w 0x1d82030c0050199 0x140f24065800a 0x1a6002864880cf 0x132003c005000d))) (q (q (w 0x142fd404d800a 0x1b6002837480d7 0xa12037c0050185 0x140594071800a) (w 0x1de002829880e7 0xe203cc00501ad 0x140564039800a 0x1f6002816880f7)) (q (w 0xa72005c0050015 0x140b1407f800a 0x21600281968107 0x1e9a002c005024d) (w 0x30cc3d04027804e 0x87467b4087803a 0x180409b8caf0f1a 0xbe43cc82fd02fa))))) (q (q (q (q (w 0x17ac04387a10f22 0x9e3d38027003a 0x1e840ea82490f51 0xd4013801d001a) (w 0x9e0128017004e 0x76200ec01d0f41 0x34035804d0c36 0x17ac03a8abf0f4a)) (q (w 0x740138025002e 0x9e0718114802f 0x1b1200bc0170f4d 0x1e5a01ac69f0992) (w 0x4841644017802e 0x144510404d94f6 0x1a74331883b0d72 0x1e92028c0ff0d0e))) (q (q (w 0x5c3cc84bb0042 0x120a035c01d0002 0xd243b7863b13d6 0x61c44286e7086a) (w 0x104c331869f06ee 0xbf43e6883919de 0x1e6434386030aa6 0x7400085830f36)) (q (w 0x1e94012801700d6 0x231412f802e80d7 0xe430085b702f2 0xd1c1b687990022) (w 0x93403884b311ba 0x1ac2bf869700c6 0x1afc00b8631001a 0x1a1c00e800100e6)))) (q (q (q (w 0x18c3cd4011804a 0x5c318801d0d7e 0x120c01a86de804b 0xee421a83ad13a6) (w 0x1a1c3058609008e 0x130409086c6805f 0xbc3ce403585fa 0x6c40db818100aa)) (q (w 0xd4305804703c6 0x34199804d025a 0x4400b823505fa 0x1352008c06b004a) (w 0x14ac275846501e6 0x43cc40178d3e 0x96a000c011003a 0x6000819f001a))) (q (q (w 0x34001c0030f51 0x63cb8001001b 0xdc00640118036 0x7634e8a3c8037) (w 0x8743c6898b08ba 0x2c18188cb0e6a 0x1e9c00880010bd6 0x232a00dc00d0036)) (q (w 0x4411a80010016 0x232a006c00d0036 0x1b940d2401b846a 0xb403c82ab01d6) (w 0x1c01f87990052 0x434d800d0022 0x21ca000c01f0f3e 0x1dc03640078fba)))))) (w 0x4603b80e4801b 0x149427288830d71 0x1e5c18785250ab6 0x360068791025e))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229),(1,1736830),(2,118209782013992),(3,15053115188374980272183),(5,12281454625),(6,7859182270192433242152),(8,8892235973167118614568),(9,252565762871169663307878670354),(10,15033958527),(11,69825095966749),(12,1744983),(13,572019279445434400),(14,75868987574425381797617726),(16,65289926931160952537096247),(17,110510717673609),(19,14646994047941803843588),(20,12953575607),(21,12349489300),(24,8781690628810659381288),(25,8523409190180961263656),(29,12349374612),(30,7932969247590541787283),(31,1499315),(32,12349530276),(33,828717862948085828),(34,12953510052),(36,12349489285),(37,486444291267928137),(39,1745053),(40,47454876701756384534904836),(41,1130504673822081174),(43,12953526326),(44,9932636214),(45,10000318492),(46,12349317267),(47,101167351775260),(48,123709488275613),(50,14295695507),(51,88255864931410473367437316),(52,14295408774),(55,10537312390),(59,12953526312),(61,15235219604),(62,11074052136),(63,12416639016),(65,11611185192),(66,12282339368),(80,123709488275657),(85,1736791),(92,70126220946839223790018693),(100,110510717607976),(101,1761406),(115,35737819283485),(124,9076883578784056729640),(158,1035937872706576469),(168,1085491219684106385),(184,900775456515850260),(200,1843419),(204,127005875298344),(205,127004801294376),(265,16175079637),(267,120954534273092),(287,87),(289,609139345632222832425200812072),(297,132506789404712),(298,128108608430120),(302,1013430876867518665),(317,214),(336,105565532897321),(340,8707854113470615699606),(361,16175079629),(380,1843393),(399,8892344074404938571983),(468,360328106927759365),(472,72846082648518057526919328),(475,4685981958109330333737),(485,59380540940356),(613,574473095154568256077478568134),(617,463924642991120452),(699,27204004132632391682940934),(713,16175038638),(717,4990022472861050915551807011364884),(771,572024230469156911),(796,490941842843090993),(815,508962288800735305),(869,8302003219252859297939),(900,3252517),(908,216057927548972),(910,217707194990636),(913,224854020571180),(922,35738288988177),(947,38385793097217329764466710),(949,572024230267854903),(994,968375087236694163),(996,35738289020960),(999,8892375605649107181744),(1006,224308895670348),(1047,69825297276990),(1052,572024230469492798),(1054,69825297047574),(1081,572024229194113079),(1090,3320765255823988736044),(1102,574473094970082794893887996036),(1105,16174915741),(1107,522474188402360356),(1115,16779059357),(1124,33854018585810625662386222),(1125,69823350833184),(1139,1040455223679312073),(1145,522471988305362964),(1172,69825297104947),(1193,123709488275589),(1224,454917444138770437),(1236,56631627399206),(1240,508942496181780497),(1266,69825498669118),(1271,454917444139106381),(1282,2353039319001465177594694065405998),(1287,69826371133495),(1293,69822679752751),(1300,59380406452260),(1310,72846488431829686724542526),(1322,118209782145156),(1332,1859804),(1335,522476937315917892),(1349,1040449725718405270),(1363,571992889958408224),(1401,53331616145440),(1434,572019281593180189),(1462,8781695141208057897161),(1463,69823350833169),(1484,62126769496081),(1490,571992890495352854),(1511,586853704731496090487578239174),(1522,123709689569481),(1531,53332622876701),(1533,69825498619933),(1568,1794205),(1569,9224480048822248685746),(1579,15101305038),(1590,123709488275652),(1597,53332622811168),(1623,69823350833181),(1625,572008833883758630),(1657,15839535261)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696908 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x7e007807d0075 0x32012c06500d2 0x1e7403b8025000a 0x7e037801e801b) (w 0x20c03e803d001d 0x52012c00500ee 0x1e42006c7a1001a 0x2bcc464402d809e)) (q (w 0x2a2c3cd8c7b166a 0x3640c1817b0f4a 0x283c41e89e51966 0xb4292812f061e) (w 0x3ac0348058805b 0xfc34d8029055a 0x1e74016879700ae 0x1e8400680150652))) (q (q (w 0x180c01887a4801b 0x4630080110f4e 0xb630685771351 0x9545b6805b00f5) (w 0x38401687a50336 0x27bc0088179053e 0x24a441786010cc2 0x1dc50789e50d8a)) (q (w 0xe9418785250f46 0x1dc02e80c90002 0x462928bf70f22 0x1b1402184e5042d) (w 0xc3c008879b069a 0x43d180770a4a 0x112008c015001a 0x540088797004a)))) (q (q (q (w 0x264402840118f42 0x20f436280e10cc2 0x43d18525061e 0x945fd8790804b) (w 0x3ac5fd805e804b 0xfc34d8029055a 0x1e8401280570f2e 0x1e7c00a800d0022)) (q (w 0x1e8a008c019001b 0x4405540158002 0x2954154400d801a 0x171c05c8bcf0996) (w 0x425d84570722 0x3410987a68023 0x3e412e813c804b 0x29a433785df07ba))) (q (q (w 0x33cc62088a30b26 0xec2014c507116e 0x18e41d4402d8322 0x29bc26988a700ce) (w 0x159c3e7402f8af6 0x94c121859318ae 0xd3401787a50d2e 0x52401684bb0f36)) (q (w 0x1c24393823d0102 0xb84169871d0e32 0x39c10e8a1b05d2 0xa43c88329002e) (w 0x3400a86850f4e 0x1c72014c0250f3a 0xba4170821f004e 0x28f2013c2fd195e))))) (q (q (q (q (w 0x55c51486610bbe 0x9c10e83571322 0x54422e8791195e 0x3417e87350f1a) (w 0x5401487a70f3a 0x5c2013c79f004a 0x53400780af0d96 0xb4c02080490056)) (q (w 0x14006803f0f3a 0x543d3879700fe 0x7600e86b68053 0xf2c3cd80110f49) (w 0x221427283530096 0x6441ee8401063e 0x44447940118f3a 0x1e6c1a6804b0b0e))) (q (q (w 0x742ef80110976 0xb4c3c8801705c2 0x874114815108ba 0xc0c39a88cb0f1a) (w 0x2c553879d001a 0xa43d387970d0a 0x9400a879f004e 0x3417c87988023)) (q (w 0x310a008c011002b 0x3a43e280530332 0x214024800f08ea 0xfc34d807f000a) (w 0x8fc00840058002 0x34050879e801f 0x1e3401987a48023 0x12ec5cc80178042)))) (q (q (q (w 0x3c006879f0f2e 0x1e9200ec3290542 0x12ec44e802104aa 0x1e7c3cb80090726) (w 0x3c006801f0192 0x3a004c00100ba 0xd1c10b401f876e 0x8c28983c510e6)) (q (w 0x2f943c6812b0ade 0xe444738b6f1196 0x1e943cf87a30976 0x2411a8797003e) (w 0x34283801d00ba 0x1e440008011001e 0x12ec4d880168013 0x3c006879f0f2e))) (q (q (w 0x8d407387968023 0x4b4181800f0022 0x4c2cd40098012 0x1d9c31b80d901b6) (w 0xd3418188cb0f92 0x1e9434b800f0c12 0x19a41338a048023 0x14ac0088121174a)) (q (w 0x21cc41c86090a26 0xd3410b86070ed6 0x1a1403085070f3a 0x1e8c3cb87910f36) (w 0xc0c007800d0f3e 0x1a008c0010012 0xd1c1b7821707be 0x34280895318da)))))) (q (q (w 0x44424340078002 0x1f74417400d8906 0x1e741a6800d0cbe 0xb841138723000e) (w 0x1e6c3428caf05d2 0xc0c007827b0f46 0x2400887970002 0x1e7c00d80048003)) (q (w 0x54000800b001e 0x32c3cf4001847e 0x400180190002 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h12 h15 h28 h30 h44 h52 h59 h60 h62 h64 h76 h122 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u126 := (R (R (R Z3938 u12 12) u62 62) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2696908 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4106,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1141 21),Z1958,Z2806⟩,⟨Z353,(R u30 Z1305 30),Z2135,(R u121 Z2944 121)⟩,⟨(R u30 Z677 30),Z1562,(R u126 Z2367 126),Z3447⟩,⟨Z944,Z1782,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4150,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1188,(R u101 Z1996 101),Z2842⟩,⟨(R u65 Z437 65),Z1372,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨(R u15 Z731 15),Z1597,Z2390,Z3524⟩,⟨Z982,(R Z1814 u97 97),Z2606,(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z117 65),Z1213,Z2034,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R Z481 u12 12),(R (R Z1445 u76 76) u124 124),(R (R Z2273 u76 76) u124 124),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z817,(R (R Z1656 u94 94) u128 128),Z2425,Z3641⟩,⟨Z1037,Z1859,Z2674,Z4017⟩⟩,⟨⟨Z180,(R u57 Z1239 57),Z2064,(R u57 Z2923 57)⟩,⟨(R u15 Z529 15),(R u30 Z1503 30),(R u101 Z2322 101),Z3319⟩,⟨(R Z908 u17 17),Z1752,Z2462,Z3745⟩,⟨(R u21 Z1080 21),(R u37 Z1906 37),Z2765,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4114,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1154 u151 151),(R u37 Z1962 37),Z2814⟩,⟨(R Z377 u136 136),(R (R Z1337 u94 94) u122 122),(R (R Z2143 u44 44) u170 170),(R u60 (R u57 Z2950 57) 60)⟩,⟨Z684,(R u15 Z1569 15),(R u126 Z2372 126),Z3491⟩,⟨Z956,(R Z1791 u33 33),(R (R Z2563 u52 52) u178 178),Z3871⟩⟩,⟨⟨(R u65 Z67 65),Z1193,Z2009,(R Z2853 u117 117)⟩,⟨(R u65 Z447 65),Z1388,Z2214,(R u126 (R u121 Z3137 121) 126)⟩,⟨(R (R u15 Z748 15) u143 143),Z1606,(R u15 Z2395 15),Z3547⟩,⟨Z989,Z1822,(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R Z3939 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z128 65),Z1219,Z2044,Z2889⟩,⟨Z502,(R u30 (R u21 Z1452 21) 30),(R u37 Z2278 37),Z3251⟩,⟨(R (R Z824 u76 76) u79 79),Z1723,(R Z2433 u79 79),Z3649⟩,⟨Z1041,Z1868,Z2680,Z4025⟩⟩,⟨⟨(R Z272 u5 5),(R u57 Z1251 57),(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨Z554,(R u30 Z1514 30),Z2333,Z3325⟩,⟨Z923,Z1757,Z2474,Z3765⟩,⟨(R u85 Z1103 85),(R u37 Z1911 37),(R (R Z2778 u53 53) u62 62),Z4061⟩⟩⟩,⟨⟨⟨⟨Z35,Z4129,Z35,Z35⟩,(R u85 Z1166 85),(R u37 Z1972 37),(R Z2829 u53 53)⟩,⟨Z404,Z1341,(R Z2164 u122 122),(R u121 Z3036 121)⟩,⟨(R u30 Z690 30),(R u15 Z1573 15),Z2377,Z3500⟩,⟨Z967,Z1799,Z2580,(R (R Z3918 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z71 65),Z1197,Z2019,Z2859⟩,⟨Z465,Z1392,Z2220,(R u121 Z3150 121)⟩,⟨(R u15 Z785 15),(R u30 Z1620 30),(R u15 Z2401 15),Z3602⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2630,Z3949⟩⟩,⟨⟨Z147,Z1223,Z2049,(R Z2907 u128 128)⟩,⟨(R Z506 u76 76),(R u21 Z1462 21),(R u37 Z2287 37),(R Z3258 u128 128)⟩,⟨Z896,Z1728,Z2439,Z3665⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1875 37),Z2689,Z4035⟩⟩,⟨⟨(R Z294 u69 69),(R u121 Z1271 121),(R u121 Z2100 121),(R u121 Z2936 121)⟩,⟨(R u15 Z619 15),Z1553,Z2344,Z3352⟩,⟨Z929,(R Z1763 u97 97),(R Z2484 u128 128),Z3813⟩,⟨(R u85 Z1112 85),(R u101 Z1933 101),(R u126 Z2793 126),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4140,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1171 85),(R u101 Z1986 101),Z2838⟩,⟨(R u1 Z420 1),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2169 u122 122),(R u121 Z3040 121)⟩,⟨(R Z722 u94 94),Z1584,(R u15 Z2386 15),Z3517⟩,⟨Z971,Z1809,(R Z2591 u122 122),(R (R Z3925 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z102 1),Z1202,Z2028,Z2875⟩,⟨Z477,Z1425,Z2251,(R (R u126 (R (R Z3207 u94 94) u122 122) 126) u128 128)⟩,⟨Z792,Z1649,Z2413,Z3632⟩,⟨Z1026,Z1849,Z2643,Z3953⟩⟩,⟨⟨(R Z162 u12 12),Z1228,Z2055,(R Z2911 u128 128)⟩,⟨Z512,(R u85 Z1490 85),(R u101 Z2310 101),(R Z3262 u128 128)⟩,⟨Z901,(R Z1734 u33 33),(R (R Z2457 u44 44) u176 176),Z3689⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1891 101),(R Z2697 u124 124),Z4043⟩⟩,⟨⟨(R Z323 u5 5),Z1288,(R Z2112 u97 97),(R u121 Z2940 121)⟩,⟨(R (R Z666 u69 69) u79 79),Z1558,(R u126 Z2358 126),Z3388⟩,⟨Z936,Z1772,Z2488,Z3821⟩,⟨(R u21 Z1131 21),(R u101 Z1938 101),(R u126 Z2797 126),Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4107,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1142 21),(R u37 Z1959 37),Z2811⟩,⟨Z359,(R (R Z1312 u28 28) u154 154),(R (R Z2138 u44 44) u170 170),(R (R u121 Z2945 121) u122 122)⟩,⟨Z678,(R u15 Z1563 15),Z2368,Z3471⟩,⟨Z945,Z1785,Z2541,Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4153,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1189,(R u101 Z1998 101),Z2849⟩,⟨(R u65 Z440 65),Z1373,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3124 57)⟩,⟨(R u15 Z734 15),(R Z1600 u79 79),(R u15 Z2391 15),Z3525⟩,⟨(R Z983 u81 81),(R Z1817 u97 97),Z2610,(R (R Z3932 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z118 65),Z1215,Z2035,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z491,(R (R Z1446 u76 76) u124 124),(R (R Z2274 u76 76) u124 124),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z818,(R Z1657 u128 128),(R Z2430 u79 79),Z3642⟩,⟨Z1038,Z1865,Z2676,Z4018⟩⟩,⟨⟨Z183,(R u57 Z1242 57),(R u57 Z2067 57),(R u57 Z2924 57)⟩,⟨(R u15 Z530 15),(R u30 Z1506 30),Z2325,Z3321⟩,⟨Z920,Z1753,Z2465,Z3746⟩,⟨(R u30 (R u21 Z1081 21) 30),(R u37 Z1907 37),Z2766,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4117,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1156 85),(R u37 Z1969 37),Z2815⟩,⟨Z400,(R Z1338 u122 122),Z2152,(R u57 Z2954 57)⟩,⟨(R u30 Z685 30),(R u15 Z1570 15),Z2373,Z3495⟩,⟨(R Z957 u17 17),Z1796,(R (R Z2565 u52 52) u178 178),Z3872⟩⟩,⟨⟨(R u65 Z68 65),Z1194,Z2011,(R Z2855 u117 117)⟩,⟨(R u65 Z450 65),Z1389,Z2217,(R u126 (R u121 Z3138 121) 126)⟩,⟨Z777,(R u30 Z1608 30),(R u15 Z2398 15),Z3560⟩,⟨Z990,Z1825,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3943⟩⟩,⟨⟨(R u65 Z129 65),Z1220,Z2045,Z2898⟩,⟨Z503,(R u30 (R u21 Z1455 21) 30),(R u37 Z2281 37),Z3252⟩,⟨(R (R Z825 u76 76) u79 79),Z1724,(R Z2434 u79 79),Z3651⟩,⟨(R u21 Z1044 21),Z1869,Z2683,Z4027⟩⟩,⟨⟨Z284,(R Z1256 u17 17),(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨Z558,(R u30 Z1517 30),Z2336,Z3327⟩,⟨Z924,Z1758,Z2476,Z3773⟩,⟨(R u85 Z1106 85),(R u37 Z1913 37),(R u126 Z2790 126),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4132,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1167 85),(R u37 Z1974 37),(R Z2830 u53 53)⟩,⟨Z405,Z1355,(R Z2166 u122 122),(R u121 Z3037 121)⟩,⟨Z701,Z1575,Z2382,Z3501⟩,⟨Z968,Z1800,Z2586,(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z90 1),Z1199,Z2022,Z2862⟩,⟨Z466,Z1393,Z2221,(R u126 Z3192 126)⟩,⟨(R u15 Z786 15),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u15 Z2402 15),Z3604⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2639,Z3950⟩⟩,⟨⟨Z151,Z1225,Z2050,Z2908⟩,⟨(R Z507 u76 76),(R u21 Z1467 21),(R u37 Z2296 37),(R Z3259 u128 128)⟩,⟨Z897,Z1729,Z2444,Z3666⟩,⟨(R u85 Z1060 85),(R u37 Z1879 37),Z2692,Z4038⟩⟩,⟨⟨(R Z296 u69 69),(R u121 Z1274 121),(R u121 Z2102 121),(R u121 Z2937 121)⟩,⟨(R u15 Z622 15),Z1554,Z2347,Z3359⟩,⟨(R Z930 u81 81),Z1765,(R Z2485 u128 128),Z3816⟩,⟨(R Z1128 u94 94),(R u101 Z1934 101),(R u126 Z2794 126),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4141,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1180,(R u101 Z1987 101),Z2839⟩,⟨(R u1 Z421 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2170,(R u121 Z3041 121)⟩,⟨(R Z723 u94 94),Z1586,Z2387,Z3519⟩,⟨Z972,Z1810,(R Z2592 u122 122),(R (R Z3928 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z103 1),Z1203,Z2029,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z478,Z1431,Z2254,(R u126 (R (R Z3209 u94 94) u122 122) 126)⟩,⟨Z793,(R Z1653 u94 94),Z2414,Z3635⟩,⟨Z1029,Z1853,Z2644,Z3954⟩⟩,⟨⟨(R Z163 u12 12),Z1230,Z2056,(R u57 Z2915 57)⟩,⟨(R u15 Z524 15),(R u85 Z1493 85),(R u101 Z2311 101),Z3263⟩,⟨Z903,(R Z1735 u33 33),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3694⟩,⟨Z1076,(R u101 Z1895 101),(R Z2698 u124 124),Z4046⟩⟩,⟨⟨Z336,(R u30 Z1293 30),Z2117,(R u121 Z2941 121)⟩,⟨(R (R Z668 u69 69) u79 79),(R u15 Z1559 15),(R u126 Z2361 126),Z3412⟩,⟨Z941,Z1773,(R u57 Z2490 57),Z3823⟩,⟨(R u21 Z1132 21),(R u101 Z1939 101),Z2798,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4110,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1143 21),(R u37 Z1960 37),Z2812⟩,⟨Z370,Z1328,(R (R Z2140 u44 44) u170 170),(R u60 (R u57 Z2948 57) 60)⟩,⟨(R u30 Z681 30),(R u15 Z1565 15),(R u126 Z2369 126),Z3488⟩,⟨Z946,(R Z1787 u33 33),Z2551,Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4164,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1190,(R u101 Z1999 101),Z2851⟩,⟨(R u65 Z441 65),Z1375,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3129 u53 53) u62 62)⟩,⟨(R u15 Z736 15),(R Z1603 u79 79),(R u15 Z2392 15),Z3545⟩,⟨(R Z985 u81 81),Z1818,Z2613,(R (R Z3933 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z125 65),Z1216,Z2042,Z2886⟩,⟨Z492,Z1447,(R (R Z2275 u76 76) u124 124),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z819,(R (R Z1658 u94 94) u128 128),(R Z2431 u79 79),Z3644⟩,⟨Z1039,Z1866,Z2677,Z4022⟩⟩,⟨⟨Z186,(R u57 Z1245 57),(R u57 Z2070 57),(R u57 Z2925 57)⟩,⟨(R u15 Z531 15),(R u30 Z1511 30),Z2329,Z3322⟩,⟨Z921,Z1754,Z2468,Z3749⟩,⟨(R u21 Z1083 21),(R u37 Z1908 37),Z2769,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4120,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1157 85),(R u37 Z1970 37),Z2823⟩,⟨Z402,(R (R Z1339 u94 94) u122 122),Z2156,(R u57 Z2955 57)⟩,⟨(R u30 Z687 30),Z1571,(R u126 Z2374 126),Z3496⟩,⟨(R Z959 u17 17),Z1797,(R (R Z2567 u52 52) u178 178),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z69 65),Z1195,Z2016,(R Z2856 u117 117)⟩,⟨Z455,Z1390,Z2218,(R u121 Z3143 121)⟩,⟨(R u15 Z780 15),(R u30 Z1609 30),Z2399,Z3598⟩,⟨Z992,Z1831,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3945⟩⟩,⟨⟨(R u65 Z130 65),Z1221,Z2046,Z2901⟩,⟨Z504,(R u30 (R u21 Z1456 21) 30),(R u37 Z2284 37),Z3255⟩,⟨Z883,Z1726,Z2435,Z3661⟩,⟨(R u21 Z1046 21),Z1870,Z2685,Z4033⟩⟩,⟨⟨Z287,(R u121 Z1265 121),(R u121 Z2093 121),(R (R (R u57 Z2929 57) u59 59) u185 185)⟩,⟨(R (R Z559 u76 76) u79 79),(R (R u30 Z1524 30) u62 62),Z2340,Z3328⟩,⟨Z925,(R Z1760 u97 97),(R Z2482 u128 128),Z3774⟩,⟨(R u85 Z1108 85),(R Z1931 u166 166),Z2791,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4133,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1168 85),(R Z1983 u167 167),(R Z2832 u53 53)⟩,⟨Z406,Z1358,(R Z2167 u122 122),(R u121 Z3038 121)⟩,⟨Z710,Z1580,Z2383,Z3505⟩,⟨Z969,Z1801,(R Z2588 u122 122),(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z91 1),Z1200,Z2023,Z2863⟩,⟨Z469,Z1421,Z2222,(R (R u126 (R Z3205 u122 122) 126) u128 128)⟩,⟨(R u15 Z787 15),Z1638,Z2409,Z3609⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2641,Z3951⟩⟩,⟨⟨Z157,Z1226,Z2051,(R Z2909 u128 128)⟩,⟨(R Z508 u76 76),(R u85 Z1487 85),(R Z2299 u173 173),(R Z3260 u128 128)⟩,⟨Z898,Z1730,Z2450,Z3668⟩,⟨(R u85 Z1062 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2694 u124 124),Z4041⟩⟩,⟨⟨(R Z298 u69 69),(R u121 Z1277 121),(R u121 Z2106 121),(R u121 Z2938 121)⟩,⟨(R Z643 u5 5),(R u15 Z1556 15),(R Z2353 u62 62),Z3375⟩,⟨(R Z932 u81 81),Z1770,(R Z2486 u128 128),Z3817⟩,⟨Z1129,(R u101 Z1936 101),Z2795,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4144,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1182,(R u101 Z1988 101),Z2840⟩,⟨(R Z429 u137 137),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2185,Z3105⟩,⟨(R u15 Z729 15),Z1588,Z2388,Z3521⟩,⟨Z980,Z1811,(R Z2593 u122 122),(R (R Z3929 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z104 1),Z1205,Z2030,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z479,(R (R Z1443 u76 76) u124 124),Z2260,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩,⟨Z797,(R (R Z1654 u94 94) u128 128),Z2416,Z3637⟩,⟨Z1030,Z1855,Z2645,Z3957⟩⟩,⟨⟨Z174,Z1231,Z2057,(R u57 Z2916 57)⟩,⟨(R u15 Z525 15),(R Z1496 u94 94),(R u101 Z2316 101),Z3317⟩,⟨(R Z904 u17 17),Z1749,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3696⟩,⟨(R u21 Z1077 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2699 u124 124),Z4049⟩⟩,⟨⟨(R (R Z348 u69 69) u79 79),(R u30 Z1294 30),Z2122,(R u121 Z2942 121)⟩,⟨(R (R Z670 u69 69) u79 79),Z1560,(R u126 Z2365 126),Z3415⟩,⟨Z942,Z1774,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3824⟩,⟨(R u21 Z1133 21),(R u101 Z1941 101),(R u126 Z2799 126),Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4113,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1144 21),(R u37 Z1961 37),Z2813⟩,⟨(R Z376 u136 136),(R (R Z1336 u94 94) u122 122),(R (R Z2141 u44 44) u170 170),(R u60 (R u57 Z2949 57) 60)⟩,⟨(R u30 Z683 30),Z1566,(R u126 Z2371 126),Z3489⟩,⟨Z954,(R Z1788 u33 33),(R (R Z2562 u52 52) u178 178),Z3870⟩⟩,⟨⟨(R u65 Z66 65),Z1191,(R u101 Z2000 101),Z2852⟩,⟨(R u65 Z443 65),Z1384,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u126 (R u121 Z3132 121) 126)⟩,⟨(R u15 Z743 15),(R Z1605 u79 79),Z2394,Z3546⟩,⟨(R Z988 u81 81),Z1819,(R (R (R Z2615 u52 52) u59 59) u179 179),(R (R Z3936 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z126 65),Z1217,Z2043,Z2888⟩,⟨Z495,(R u30 (R u21 Z1449 21) 30),Z2276,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z823,Z1712,(R Z2432 u79 79),Z3645⟩,⟨Z1040,Z1867,Z2679,Z4024⟩⟩,⟨⟨(R Z189 u76 76),(R u57 Z1248 57),(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨Z532,(R u30 Z1512 30),Z2330,Z3323⟩,⟨Z922,Z1755,Z2472,Z3756⟩,⟨(R u30 (R u21 Z1085 21) 30),(R u37 Z1910 37),(R (R Z2777 u53 53) u62 62),Z4057⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4123,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1159 85),(R u37 Z1971 37),Z2824⟩,⟨Z403,(R (R Z1340 u94 94) u122 122),Z2161,(R u57 Z2956 57)⟩,⟨Z689,(R u15 Z1572 15),(R u126 Z2375 126),Z3498⟩,⟨(R Z962 u17 17),Z1798,Z2579,Z3909⟩⟩,⟨⟨(R u65 Z70 65),Z1196,Z2017,(R Z2858 u117 117)⟩,⟨Z459,Z1391,Z2219,(R u121 Z3144 121)⟩,⟨(R u15 Z781 15),Z1614,(R u15 Z2400 15),Z3601⟩,⟨Z995,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2627,Z3946⟩⟩,⟨⟨Z141,Z1222,Z2048,(R Z2906 u128 128)⟩,⟨Z505,(R u21 Z1461 21),(R u37 Z2285 37),Z3257⟩,⟨Z894,Z1727,Z2437,Z3663⟩,⟨(R u21 Z1050 21),(R u37 Z1873 37),Z2686,Z4034⟩⟩,⟨⟨Z288,(R u121 Z1268 121),(R u121 Z2096 121),(R u121 Z2935 121)⟩,⟨(R (R Z560 u76 76) u79 79),(R (R u30 Z1525 30) u62 62),Z2342,Z3351⟩,⟨Z927,(R Z1761 u97 97),Z2483,Z3810⟩,⟨(R u85 Z1109 85),(R u101 Z1932 101),Z2792,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4134,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1170 85),(R u101 Z1985 101),Z2837⟩,⟨(R u1 Z408 1),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2168 u122 122),(R u121 Z3039 121)⟩,⟨(R Z720 u94 94),Z1583,Z2385,Z3506⟩,⟨Z970,Z1808,(R Z2589 u122 122),(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z92 1),Z1201,Z2025,Z2869⟩,⟨Z476,Z1422,Z2250,(R (R u126 (R (R Z3206 u94 94) u122 122) 126) u128 128)⟩,⟨Z791,Z1640,Z2411,Z3613⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1845,Z2642,Z3952⟩⟩,⟨⟨Z160,Z1227,Z2054,(R Z2910 u128 128)⟩,⟨(R Z511 u76 76),(R u85 Z1488 85),(R u101 Z2304 101),(R Z3261 u128 128)⟩,⟨Z899,Z1732,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3670⟩,⟨(R u85 Z1066 85),(R u101 Z1889 101),(R Z2695 u124 124),Z4042⟩⟩,⟨⟨(R u15 Z308 15),(R u121 Z1280 121),(R u121 Z2109 121),(R u121 Z2939 121)⟩,⟨Z651,Z1557,(R Z2354 u62 62),Z3385⟩,⟨(R Z934 u81 81),Z1771,(R Z2487 u128 128),Z3820⟩,⟨(R u21 Z1130 21),(R u101 Z1937 101),(R u126 Z2796 126),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4147,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1187,(R u101 Z1995 101),Z2841⟩,⟨(R u65 Z434 65),(R (R Z1367 u59 59) u155 155),Z2188,(R u57 Z3117 57)⟩,⟨(R u15 Z730 15),Z1592,(R u15 Z2389 15),Z3522⟩,⟨Z981,(R Z1813 u97 97),Z2594,(R (R Z3930 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z116 65),Z1206,Z2031,(R (R Z2882 u52 52) u184 184)⟩,⟨(R Z480 u12 12),(R (R Z1444 u76 76) u124 124),(R (R Z2272 u76 76) u124 124),Z3211⟩,⟨(R Z803 u12 12),(R (R Z1655 u94 94) u128 128),Z2420,Z3639⟩,⟨Z1036,Z1858,Z2646,Z3960⟩⟩,⟨⟨Z177,Z1235,Z2061,(R u57 Z2917 57)⟩,⟨Z528,(R u30 Z1501 30),(R u101 Z2320 101),Z3318⟩,⟨(R Z906 u17 17),Z1750,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3742⟩,⟨(R u30 (R u21 Z1078 21) 30),Z1905,Z2753,Z4050⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1296,Z2124,(R u121 Z2943 121)⟩,⟨Z671,(R u15 Z1561 15),Z2366,Z3445⟩,⟨Z943,Z1775,(R u121 Z2516 121),Z3825⟩,⟨(R u21 Z1140 21),Z1957,(R Z2802 u117 117),Z4105⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
