import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2755824 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139654889193596) (lf 57349) (lf 57349)) (lf 1387141674136010772) (lf 1761493) (lf 3326247)) (node (lf 46730922074131) (lf 139100906021045) (lf 1008928926708973774) (lf 3293515)) (node (lf 29140078370853) (lf 1630279) (lf 15906676941) (lf 3391869)) (node (lf 11879686309) (lf 5436465223) (lf 1711436586065690716) (lf 100066832859176))) (node (node (lf 11074183301) (lf 12819292339) (lf 14967070931) (lf 3309873)) (node (lf 30238247673875) (lf 69823350956091) (lf 1859683) (lf 3490135)) (node (lf 30239724216359) (lf 127008023044231) (lf 16040911055) (lf 100065222246416)) (node (lf 4228243471) (lf 53331750395977) (lf 1720444884832075838) (lf 125356405981236))) (node (node (lf 13745036271623) (lf 4094124083) (lf 68725718556749) (lf 3277117)) (node (lf 1261025489527685140) (lf 1581121) (lf 130307497435301) (lf 3309923)) (node (lf 26940786663461) (lf 12101532530700077006856) (lf 1007715) (lf 117657945423896)) (node (lf 11215841098488869093392) (lf 6107603027) (lf 3326211) (lf 123158187999296))) (node (node (lf 44533509398537) (lf 68723839311931) (lf 9298154428528259072156) (lf 3342661)) (node (lf 8117414157133615939724) (lf 46734143692805) (lf 130857387704518) (lf 3342701)) (node (lf 385069) (lf 5436448781) (lf 8389615675) (lf 126454307012636)) (node (lf 3557187603) (lf 14832804051) (lf 3211543) (lf 138552693194836)))) (node (node (node (lf 1106053) (lf 12685058213) (lf 1843413) (lf 3457321)) (node (lf 29139004497941) (lf 139101174472877) (lf 53332689952801) (lf 3211601)) (node (lf 55528088969221) (lf 47833655336967) (lf 15906480301) (lf 3506557)) (node (lf 11611185293) (lf 7449731143) (lf 1711436585126035516) (lf 117659019165736))) (node (node (lf 1543577607) (lf 1499317) (lf 1810525) (lf 3424565)) (node (lf 47832447000599) (lf 69823216705591) (lf 15436906723) (lf 3178845)) (node (lf 56627600613383) (lf 44535120453701) (lf 16040714415) (lf 117657408552976)) (node (lf 12819243183) (lf 12396644407632502292496) (lf 140204511707358) (lf 105565330604086))) (node (node (lf 22541666164741) (lf 12819341499) (lf 139103322218715) (lf 3350935)) (node (lf 1270064576834273307) (lf 1441187619047702576) (lf 1062975421309026468) (lf 3424613)) (node (lf 57727112241161) (lf 936859236700815496) (lf 811059) (lf 138548666662936)) (node (lf 12953460911) (lf 6107586579) (lf 3457285) (lf 139650862661696))) (node (node (lf 1812111379) (lf 68723839311925) (lf 53332690001999) (lf 3293511)) (node (lf 35736342732825) (lf 55531042021381) (lf 1071983720075411622) (lf 3309935)) (node (lf 1433773) (lf 7315628109) (lf 17114833147) (lf 1474612)) (node (lf 12550840499) (lf 14295802005) (lf 3424537) (lf 126458199326806)))) (node (node (node (lf 4630585349) (lf 34638307680295) (lf 1843353) (lf 3195179)) (node (lf 46732801155093) (lf 139100905971869) (lf 1585320401457250336) (lf 3424597)) (node (lf 10773348923201055662084) (lf 56630687883271) (lf 139104127393965) (lf 3408255)) (node (lf 8707709976289488437388) (lf 16040730831) (lf 139105000063164) (lf 138549740404776))) (node (node (lf 4764917767) (lf 1581237) (lf 68725718605909) (lf 3359031)) (node (lf 10256777027746147745798) (lf 140200686117051) (lf 59930430971941) (lf 3318163)) (node (lf 10847144907794660253702) (lf 44535120453641) (lf 1144045712428351662) (lf 85772107743256)) (node (lf 12819226767) (lf 14027432137) (lf 3162371) (lf 123157516910646))) (node (node (lf 40133852274697) (lf 12819325107) (lf 139103322218709) (lf 3473729)) (node (lf 33537319477269) (lf 12953575613) (lf 61029808136231) (lf 3359079)) (node (lf 10920688686960707141640) (lf 1695949) (lf 2056403) (lf 98966515908636)) (node (lf 12953460909) (lf 14698569875) (lf 3383707) (lf 125357748158536))) (node (node (lf 12013707411) (lf 33538661785629) (lf 69825364418639) (lf 3424585)) (node (lf 53328528744465) (lf 125907840344261) (lf 57731139051561) (lf 3391859)) (node (lf 1417261) (lf 15906513101) (lf 17114816699) (lf 1736788)) (node (lf 1482805) (lf 1540282755446358086) (lf 3162395) (lf 126458870415456)))) (node (node (node (lf 78582687194285503361908741) (lf 1396149973036711958) (lf 6376087635) (lf 3326251)) (node (lf 83417800140907063963435012) (lf 9298023808194401697948) (lf 15101305041) (lf 3359063)) (node (lf 125906229436549) (lf 127008023060679) (lf 69826438291503) (lf 83572547584016)) (node (lf 7449485359) (lf 16040714383) (lf 2089087) (lf 109963242962996))) (node (node (lf 11208351879) (lf 1581209) (lf 53332555767837) (lf 3506487)) (node (lf 18143619768341) (lf 140200551833775) (lf 13134568226422340206628) (lf 3490145)) (node (lf 127005875364007) (lf 12101532530700077023300) (lf 15973843120) (lf 100065759117336)) (node (lf 35737416622097) (lf 15101206673) (lf 3227907) (lf 139650191573046))) (node (node (lf 79791760605864921497911300) (lf 9224227824150620029082) (lf 139103053717709) (lf 3178821)) (node (lf 103914386137229) (lf 1613893) (lf 13208364209916567142438) (lf 3539303)) (node (lf 10920940892388331913224) (lf 1679437) (lf 137454121795762) (lf 116558702215196)) (node (lf 7084346957107568115856) (lf 1531274456545771588) (lf 3522835) (lf 117661971955796))) (node (node (lf 7748434236364146507923) (lf 95509714816837451367415836) (lf 140202833862871) (lf 3162443)) (node (lf 106113677893777) (lf 125908377182341) (lf 68726792233005) (lf 3449251)) (node (lf 7315267629) (lf 15906611405) (lf 68727732019293) (lf 1884262)) (node (lf 33538661720085) (lf 14430134471) (lf 3309861) (lf 138553766936676))))) (node (node (node (node (lf 155653) (lf 12685058227) (lf 1843415) (lf 3375401)) (node (lf 46731190509587) (lf 139100906021021) (lf 1843297) (lf 3342667)) (node (lf 55528357437477) (lf 47834058006599) (lf 15906676909) (lf 3416479)) (node (lf 12685025453) (lf 6376005711) (lf 1711436586065690684) (lf 105564391079976))) (node (node (lf 13221666949) (lf 12282388647) (lf 14698569883) (lf 3277107)) (node (lf 47830433718291) (lf 35738356211759) (lf 6913040483) (lf 3539287)) (node (lf 56628003282983) (lf 963883583378350214) (lf 16040911023) (lf 105562780467216)) (node (lf 7449600047) (lf 53331750395921) (lf 1720444884831944766) (lf 126455917625396))) (node (node (lf 22541666164743) (lf 4094124059) (lf 68725718556701) (lf 3309885)) (node (lf 1261021641035644936) (lf 35738356260913) (lf 129757741859012) (lf 3342691)) (node (lf 22542605918217) (lf 13490512069) (lf 1007699) (lf 123155503644696)) (node (lf 11215908654132681342992) (lf 5704933395) (lf 3350935) (lf 125357211287616))) (node (node (lf 6493974569610265067656) (lf 68723570860085) (lf 1826911) (lf 3211591)) (node (lf 8117414155484147122316) (lf 55530236715013) (lf 130857387704486) (lf 3211631)) (node (lf 483373) (lf 6241755205) (lf 8523833435) (lf 138548935098396)) (node (lf 3959873587) (lf 14295916741) (lf 3277079) (lf 139652204838996)))) (node (node (node (lf 1204357) (lf 12148056213) (lf 1745097) (lf 3506473)) (node (lf 46731190542357) (lf 139101174472861) (lf 1585320401457348688) (lf 3342673)) (node (lf 55528894341157) (lf 56629748359175) (lf 139104127590605) (lf 3539325)) (node (lf 15906218149) (lf 7449862223) (lf 139105067049149) (lf 123156577386536))) (node (node (lf 2617319431) (lf 1581239) (lf 53332555817045) (lf 3473717)) (node (lf 47832446984211) (lf 69823216672815) (lf 1876069) (lf 3277149)) (node (lf 56628540203047) (lf 57729259987013) (lf 140203773452495) (lf 123154966773776)) (node (lf 16040468655) (lf 14027448521) (lf 140204511707326) (lf 109963377180726))) (node (node (lf 40133852209157) (lf 12685107379) (lf 123709890977949) (lf 3375425)) (node (lf 119859250946194) (lf 1441187619047702560) (lf 129757741613220) (lf 3457381)) (node (lf 26940786647049) (lf 647245) (lf 679987) (lf 139648178307096)) (node (lf 11879702673) (lf 14698586323) (lf 3482023) (lf 116561655005256))) (node (node (lf 5570224147) (lf 35738221912093) (lf 69825498701911) (lf 3342663)) (node (lf 53328528777241) (lf 11953868503918762827780) (lf 57731273498697) (lf 3342703)) (node (lf 1532077) (lf 100344827939109294114897932) (lf 16980599003) (lf 1490998)) (node (lf 12550856883) (lf 990909030104334484) (lf 3473689) (lf 138552827412566)))) (node (node (node (lf 2483200005) (lf 34638307680279) (lf 1646745) (lf 3244331)) (node (lf 46731190509573) (lf 139100905906333) (lf 1585320401323032608) (lf 3473749)) (node (lf 10773348927599370608644) (lf 12027736546106405347334) (lf 1135037413527748780) (lf 3441023)) (node (lf 1433647) (lf 14966972615) (lf 139104999932092) (lf 139649252048936))) (node (node (lf 4765048839) (lf 1482921) (lf 51133398294557) (lf 3408183)) (node (lf 10256777044238822162438) (lf 140200686117047) (lf 57731139018789) (lf 3375457)) (node (lf 10847144912193109417990) (lf 57729259986953) (lf 16040960209) (lf 1245208)) (node (lf 16040583343) (lf 15101206733) (lf 3187075) (lf 125356540198966))) (node (node (lf 40134926016521) (lf 12819325083) (lf 139103322218701) (lf 3506497)) (node (lf 51131384569877) (lf 12953575585) (lf 13208364209916567371846) (lf 3408231)) (node (lf 10920940892388331929636) (lf 1794253) (lf 2056371) (lf 100066027552796)) (node (lf 11879686289) (lf 981902380739747986) (lf 3211529) (lf 126457259802696))) (node (node (lf 10403111059) (lf 68723570810925) (lf 12913288357932669026382) (lf 3457353)) (node (lf 53330676293657) (lf 125907571875973) (lf 1941613) (lf 3506547)) (node (lf 3288703013) (lf 14832738501) (lf 16846119099) (lf 1753174)) (node (lf 33538661834789) (lf 1540282755446358038) (lf 3490077) (lf 138553498501216)))) (node (node (node (lf 13221568645) (lf 1396146124410372118) (lf 104576584825608357357961242) (lf 3457327)) (node (lf 83418980840616371454885892) (lf 9298023808193998979228) (lf 15101304993) (lf 3408215)) (node (lf 810742502202318980) (lf 127007083520135) (lf 1648378493358686254) (lf 1179664)) (node (lf 4228243495) (lf 1712209) (lf 69827243532351) (lf 116560312827956))) (node (node (lf 13355901063) (lf 1384601) (lf 68725987057741) (lf 3522871)) (node (lf 13745439023113) (lf 864796144299327662) (lf 13134550210374361710628) (lf 3514795)) (node (lf 127005875298439) (lf 12101424440460528091144) (lf 130857723101360) (lf 105563317338136)) (node (lf 35737416605737) (lf 8265082710607389065360) (lf 3252619) (lf 109964048269376))) (node (node (lf 9887797121271134814221) (lf 1548349) (lf 139103053717661) (lf 3227973)) (node (lf 6936696433977169445004) (lf 46734412161093) (lf 13208364209366475784230) (lf 3178861)) (node (lf 11342766245) (lf 5436448837) (lf 2056315) (lf 117658213859356)) (node (lf 1466419) (lf 1531274456545771540) (lf 3178773) (lf 123159530176596))) (node (node (lf 1220629) (lf 106115557187741) (lf 140202833862863) (lf 3195211)) (node (lf 123705863938193) (lf 954875284611965060) (lf 1639370194458083372) (lf 3187075)) (node (lf 4094009381) (lf 15906480269) (lf 68727732019261) (lf 2064508)) (node (lf 1387141674136125476) (lf 14967038151) (lf 3211559) (lf 139653278580836))))) (node (node (node (node (lf 155655) (lf 12148170917) (lf 1761481) (lf 3408169)) (node (lf 46732801122323) (lf 139101174472885) (lf 53332690051153) (lf 3391821)) (node (lf 29139809902597) (lf 56630151028807) (lf 16980484301) (lf 3441021)) (node (lf 15906250925) (lf 7449747535) (lf 1711436586065559612) (lf 109962437656616))) (node (node (lf 13221798021) (lf 12819292327) (lf 16846119067) (lf 3375413)) (node (lf 30238247673863) (lf 69823350956087) (lf 194620404039779) (lf 3391835)) (node (lf 30239321546759) (lf 1035941177416278150) (lf 17114718415) (lf 109960827043856)) (node (lf 91277957943850287122137102) (lf 53331750363153) (lf 1720444884026638398) (lf 138550545711156))) (node (node (lf 40133852209159) (lf 8254890043) (lf 105181121531399715726917660) (lf 3211583)) (node (lf 1261025489527685128) (lf 35738356260897) (lf 129757741858980) (lf 3375461)) (node (lf 57727112241189) (lf 14027399367) (lf 1007667) (lf 125354526933016)) (node (lf 11879702697) (lf 6107619411) (lf 3416479) (lf 126456722931776))) (node (node (lf 7674566190327676371080) (lf 35738221977645) (lf 53332690034775) (lf 3227975)) (node (lf 8117414157133615890572) (lf 55531042086981) (lf 127008761233574) (lf 3244399)) (node (lf 483375) (lf 7315497029) (lf 8523833403) (lf 139648446742556)) (node (lf 3691405331) (lf 14832804037) (lf 3375385) (lf 123159664394326)))) (node (node (node (lf 9798992004) (lf 846776247694688404) (lf 1745049) (lf 3522857)) (node (lf 29138736029701) (lf 103915996946589) (lf 12986944728738600452128) (lf 3375445)) (node (lf 55528357404677) (lf 56630687948871) (lf 139104127590573) (lf 3359103)) (node (lf 15906349229) (lf 14027448519) (lf 139104127525053) (lf 125355600674856))) (node (node (lf 4764803079) (lf 1499305) (lf 68725987057755) (lf 3506485)) (node (lf 47832446984199) (lf 11732696719620923932718) (lf 59930162520101) (lf 3342685)) (node (lf 56628540137479) (lf 40136939708425) (lf 140203773452463) (lf 126453501706256)) (node (lf 12819226791) (lf 15101206735) (lf 140204511576254) (lf 116560447045686))) (node (node (lf 40134925950981) (lf 12685107355) (lf 139103053766869) (lf 3408193)) (node (lf 1286173) (lf 1441187619047604256) (lf 1892455) (lf 3506533)) (node (lf 57727112224777) (lf 745551) (lf 1666398938913718322) (lf 1277980)) (node (lf 11879686313) (lf 14295916691) (lf 3514795) (lf 117661166649416))) (node (node (lf 82814444134824463330082835) (lf 68723839311917) (lf 69825498701903) (lf 3375433)) (node (lf 53330676293661) (lf 11953940561512800755716) (lf 57731273498665) (lf 3482023)) (node (lf 1532079) (lf 14027432133) (lf 16980598971) (lf 1572928)) (node (lf 12282388627) (lf 1761367) (lf 3490073) (lf 139652339056726)))) (node (node (node (lf 4630683653) (lf 34638307581975) (lf 1008923978503880856) (lf 3260715)) (node (lf 46732801187861) (lf 7084401006900703232156) (lf 15101321437) (lf 3490133)) (node (lf 125905692598437) (lf 12027736550504854511622) (lf 1957999) (lf 3506559)) (node (lf 3288719399) (lf 16040714439) (lf 1139548160517701820) (lf 100067638165556))) (node (node (lf 11208302727) (lf 1482905) (lf 53332555767885) (lf 3424567)) (node (lf 118209782145171) (lf 140200686117039) (lf 59930162274341) (lf 3408225)) (node (lf 127005338443943) (lf 44535120437257) (lf 16040960177) (lf 92369177608216)) (node (lf 1450033) (lf 15101206729) (lf 3195139) (lf 126456051843126))) (node (node (lf 40134926082057) (lf 12550824091) (lf 123709890863261) (lf 3522881)) (node (lf 85837127663781805736230924) (lf 12953559201) (lf 13208364209916567371814) (lf 3457383)) (node (lf 10920940888539839889416) (lf 1794255) (lf 1859795) (lf 105563585773596)) (node (lf 11879653521) (lf 1744981) (lf 3326221) (lf 138551887888456))) (node (node (lf 12013756563) (lf 68723570810909) (lf 12913288357382577635406) (lf 3490121)) (node (lf 53330676293649) (lf 125908377247941) (lf 68726792429645) (lf 3539315)) (node (lf 4094042157) (lf 15906480325) (lf 1144052860663316666) (lf 1835104)) (node (lf 33538661834773) (lf 1540278906820018198) (lf 3244321) (lf 139653010145376)))) (node (node (node (lf 11074117765) (lf 1396149973036613654) (lf 14967087323) (lf 3178801)) (node (lf 117110136348821) (lf 1564735) (lf 15101206689) (lf 3424599)) (node (lf 1026915284316102788) (lf 127008023109831) (lf 1648386740299874350) (lf 92368640737296)) (node (lf 3154436111) (lf 53331750412361) (lf 69826438225983) (lf 117659824472116))) (node (node (lf 13356032135) (lf 864791196094234776) (lf 53332555702301) (lf 3178813)) (node (lf 18143619768329) (lf 1144019871287689398) (lf 13134568224772871192612) (lf 3539297)) (node (lf 819750800968704134) (lf 12101532526851584983048) (lf 15973613744) (lf 109961363914776)) (node (lf 35737416605713) (lf 1728595) (lf 3260675) (lf 116561118134336))) (node (node (lf 95118293082253) (lf 35738222026805) (lf 139103053652125) (lf 3260741)) (node (lf 8117288054694580748428) (lf 55530505183301) (lf 127008828350631) (lf 3244397)) (node (lf 11879653543) (lf 6241787981) (lf 8523849851) (lf 123155772080156)) (node (lf 3691421747) (lf 1531270608053633044) (lf 3227925) (lf 125358553464916))) (node (node (lf 15944596496403) (lf 139101174472891) (lf 140202699612375) (lf 3244363)) (node (lf 123708011454621) (lf 1026932878649892996) (lf 1639378441399271468) (lf 3219847)) (node (lf 7315234853) (lf 8707854109071898083468) (lf 68727731888189) (lf 2080894)) (node (lf 1387141674136125460) (lf 14430036119) (lf 3227943) (lf 138553901154406))))) (node (node (node (node (lf 141838207991812) (lf 12148170901) (lf 1761433) (lf 3424553)) (node (lf 15944596496389) (lf 106115557073053) (lf 53332690051105) (lf 3178833)) (node (lf 55528894308389) (lf 56630687899719) (lf 16980484269) (lf 3473789)) (node (lf 12684992677) (lf 6375989319) (lf 14020088513050138345532) (lf 116559507521576))) (node (node (lf 1105927) (lf 855784546461073558) (lf 9224371956933029675162) (lf 3391797)) (node (lf 47830433718279) (lf 69823350956079) (lf 15504023779) (lf 3490139)) (node (lf 56628540153895) (lf 1646665) (lf 17114718383) (lf 116557896908816)) (node (lf 11879702695) (lf 12396576851988690042896) (lf 14093884496544365527102) (lf 139650057355316))) (node (node (lf 40134925950983) (lf 4228341811) (lf 105181121517887267174711324) (lf 3277119)) (node (lf 1261025489527668744) (lf 11806208975238779502624) (lf 125909249589412) (lf 3391845)) (node (lf 26940786663433) (lf 14027399365) (lf 811091) (lf 126454038577176)) (node (lf 106114751783057) (lf 5839151123) (lf 3449251) (lf 138551351017536))) (node (node (lf 1543675923) (lf 35738221977629) (lf 69825498701915) (lf 3260743)) (node (lf 1318945) (lf 46734412128261) (lf 130857387475110) (lf 3285391)) (node (lf 163831125229612) (lf 5167947789) (lf 8255135803) (lf 1376296)) (node (lf 11289668611578937106450) (lf 14832803989) (lf 3408153) (lf 125358687682646)))) (node (node (node (lf 1409359877) (lf 1499191) (lf 1843401) (lf 3162411)) (node (lf 46730922074117) (lf 139100905971885) (lf 1585320401457348640) (lf 3391829)) (node (lf 55528894275589) (lf 47834057990151) (lf 130307497500845) (lf 3383707)) (node (lf 15906218125) (lf 14966989007) (lf 139105000063196) (lf 126455112319016))) (node (node (lf 2617434119) (lf 1499289) (lf 53332555816989) (lf 3522869)) (node (lf 10256632912558071889926) (lf 11732696719070832541742) (lf 55531981545509) (lf 3211615)) (node (lf 10846928735012546469894) (lf 57729796874311) (lf 131407143362735) (lf 139647641436176)) (node (lf 16040452263) (lf 14027448465) (lf 140203706269886) (lf 117659958689846))) (node (node (lf 22541666230281) (lf 16845873339) (lf 139103053766813) (lf 3440961)) (node (lf 33537051025429) (lf 1441187618913386528) (lf 57731273482279) (lf 3539301)) (node (lf 57727649128457) (lf 181425459019852) (lf 2056419) (lf 92369446043676)) (node (lf 106114751766673) (lf 14698602707) (lf 3547567) (lf 123158724870216))) (node (node (lf 10134659219) (lf 68723839311901) (lf 69825364451415) (lf 3408201)) (node (lf 35736342700049) (lf 11953940565911115702276) (lf 57731273269289) (lf 3359091)) (node (lf 12483674284) (lf 14832771277) (lf 17114816731) (lf 1638472)) (node (lf 837769598330101906) (lf 52232641372183) (lf 3522841) (lf 125359358771296)))) (node (node (node (lf 4630814725) (lf 1396149973036711974) (lf 6376104027) (lf 3309867)) (node (lf 46732801122309) (lf 9298023808194401697964) (lf 15101321425) (lf 3539285)) (node (lf 125906229502117) (lf 127007486189767) (lf 69826438291535) (lf 3539327)) (node (lf 4228259887) (lf 16040845519) (lf 139104060407996) (lf 105565196386356))) (node (node (lf 13355786375) (lf 1581225) (lf 68725987057749) (lf 3473719)) (node (lf 1253401) (lf 140200551866551) (lf 13134568226422340206660) (lf 3440993)) (node (lf 127005875314855) (lf 57729796874249) (lf 15973843152) (lf 98966247473176)) (node (lf 35737416622121) (lf 14027399313) (lf 3219847) (lf 138550679928886))) (node (node (lf 79791760533807327459983364) (lf 16845856923) (lf 139103322218653) (lf 3547567)) (node (lf 103914654638229) (lf 869299194305052832) (lf 13208337187768711561254) (lf 3506535)) (node (lf 10920940892388331929608) (lf 14631420108) (lf 1859763) (lf 109961632350236)) (node (lf 12953460881) (lf 51132995510293) (lf 3391763) (lf 139651399532616))) (node (node (lf 14161240211) (lf 95507501207548606221221916) (lf 140202833862875) (lf 3539273)) (node (lf 10625756967207516209168) (lf 125907840311429) (lf 68726792429613) (lf 3252619)) (node (lf 3288702989) (lf 13758931085) (lf 2072701) (lf 1867876)) (node (lf 29140480991253) (lf 1540282755446259734) (lf 3178789) (lf 126459138850916)))) (node (node (node (lf 13221601413) (lf 11437260579116744491030) (lf 14832853203) (lf 3211569)) (node (lf 1237015) (lf 35738356244535) (lf 1013431976714698912) (lf 3473751)) (node (lf 1368103) (lf 127007486173319) (lf 17114718439) (lf 98965710602256)) (node (lf 7449468967) (lf 44535523123217) (lf 1720444884832075870) (lf 123157382692916))) (node (node (lf 1122313) (lf 4228358203) (lf 68725987057693) (lf 3244349)) (node (lf 18143619751945) (lf 1144019871287656622) (lf 13134568226422339960868) (lf 3228003)) (node (lf 1384489) (lf 12101532530700077023240) (lf 15839396016) (lf 116558433779736)) (node (lf 35737416572945) (lf 5839167571) (lf 3293443) (lf 117660629778496))) (node (node (lf 112710479126669) (lf 35738222026781) (lf 8265136760400524181660) (lf 3293509)) (node (lf 8117414157133615939732) (lf 55531042054213) (lf 131407143297191) (lf 3309933)) (node (lf 11879653541) (lf 7315529805) (lf 8389615707) (lf 125354795368476)) (node (lf 3959857203) (lf 1531274456545656852) (lf 3277077) (lf 126458065109076))) (node (node (lf 29138736029715) (lf 103916399665309) (lf 140202699579599) (lf 3260747)) (node (lf 1351717) (lf 1026937276964839556) (lf 16980484325) (lf 3375485)) (node (lf 7315365933) (lf 1695823) (lf 68726792364093) (lf 98967321215016)) (node (lf 1387137825643986964) (lf 999917328870719638) (lf 3309863) (lf 139653412798566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfc2401c30707e1 0x1ada402c30d08d2 0x123c403c5e90df2 0x202e2ae85a29013) (w 0xf62406c3bf07e5 0x5ba407c5810a86 0x168a158c2b1056a 0x1c0c36342b58a86)) (q (w 0x174434c83f69023 0x205606288138bca 0x77440bc09103f9 0x206e38786989033) (w 0x152410d481d8cda 0x173436a863909ae 0xfdc34f86a10b96 0x207e18384ef024e))) (q (q (w 0x1794410c70f0c61 0x77406082191047 0x1c02413c091104b 0x20ae35a88298e06) (w 0x10ec416c48f0b02 0x124003482f89ea 0x48410b48318086 0x184c08881670556)) (q (w 0x16e42d985bb0bee 0x138a419c0070b62 0x2a406048358aae 0x20e640d85e4906f) (w 0x151410c483b87e6 0x1c4c31c883d8b46 0x1a7435085c70b9a 0x21062a583f2907f)))) (q (q (q (w 0x163a421c1dd0431 0xefc1ed48458ad2 0x2126387870c908f 0x2240fe484b8dfe) (w 0x1e0a426c54b04ce 0x13fc3ee484f8476 0x128c26948518fc2 0x1e64205879a90a7)) (q (w 0x1eec20587bc90ab 0x103420987ca90af 0x1cf4205873e90b3 0x10443e7485990b2) (w 0x103c3a1485b8826 0x164a42dc85b0e7a 0x1c3c346485d8ad2 0x1932430c69910bf))) (q (q (w 0x8e442748638e06 0x219637e867a909f 0x1aca433c28510b9 0x21ae38688698e1e) (w 0x21841ee486d8922 0x1744377854c90df 0x21c637c86288ddf 0x21ce36a86ed0d3d)) (q (w 0x12ea43ac8210c49 0x1c0c34748778a8e 0x1a6243dc6b510f3 0x21f61f8886990d2) (w 0x194c35cc6bb0d71 0x2206431862690ff 0x213c39a82370e75 0x220e37c8690909f))))) (q (q (q (q (w 0x1ad2442c5430b3d 0x15a42c848878e06 0x222e15285a29113 0x2ba446c70f0c95) (w 0x208432540af8bc2 0x193c43882008bc3 0x1e62448c2c7111f 0x67410b48938826)) (q (w 0x18c410b419d8342 0x22560ee81fe8343 0x164244bc4ff0b2d 0x17342f948998aa6) (w 0x185c35886808be7 0x164a44dc167069e 0x227e214889d84b6 0x18660b385c30c31))) (q (q (w 0x12ea450c2b507e1 0xa442c948a38a92 0x229e2b6816e914b 0x165a454c7030c4d) (w 0x18b2455c45d0a0a 0x7fc456c6950d76 0x774458c3dd115f 0x1b2c37686929167)) (q (w 0x22de25d83dd116b 0x5ba45cc87b0925 0x223438642b7856e 0x22e645c83de9177) (w 0x165a45ec6bb0d29 0x1c3c36848bf89e6 0x168a461c6c51183 0x10a42c948c58ac6)))) (q (q (q (w 0x23262278356918f 0x59a465c54b07b9 0x115c45246178c2e 0x233e15a83f2919b) (w 0x23462e886990e1a 0x8c409e816d03dd 0x178416548d3846e 0x1744318821a91ab)) (q (w 0x21c6438870491af 0x1bfa46cc6f90e09 0xa942c282171042 0x8a439c48db8aba) (w 0x8d43ca48dd8e6e 0x85a46ec8dd045e 0x235410b48df854a 0x218c38048e1854a))) (q (q (w 0x1812471c2cb10c7 0x1be432748e58e06 0x15cc2ac48e78c0e 0x23ae2a581fc91d3) (w 0x146c1a788650dc5 0x2282477c2a711db 0x171c2e687130d42 0x11ac10b86350c72)) (q (w 0x1be434e48a1854a 0x222c1f8871311e3 0x11ac45085450a96 0x23ce37c86709143) (w 0x23de19f88f58d6e 0x15a42d448f98922 0x1c4c37c863491f7 0x23f62d182170c6b)))))) (q (q (q (q (q (w 0x23fe09e81a70a79 0x16e2029c0530e31 0xa3c0b749018dee 0xfc42a581fe9207) (w 0x17442e286990c4e 0x41c0a986030c0a 0x181e37c8606920b 0x19f2481c2811205)) (q (w 0x24061a780071202 0x1c2da85b7015d 0x17143808584815f 0x241e41585848b6f) (w 0x7740fd49098926 0x243637b867c9217 0x19ba487c46b07e1 0xb32488c68f0e06))) (q (q (w 0x142c2624913854a 0x245e0ee8216922b 0x2466141829302dd 0x12ea48dc45d1191) (w 0x21ac2d1491d820e 0x17062e185c0923f 0x1b1c1ec8547096d 0x19bc2e1c5c50d1e)) (q (w 0x248e0f585589243 0x18e4492c6bb0d41 0x24a60838152924f 0x1562495c2a5122d) (w 0x2541ed492d8ad6 0x14440b7492f8872 0x164c2b5856d06ae 0x24c648d89190b2e)))) (q (q (q (w 0x14e2499c4f30a6d 0xe6c29e493589e6 0x24e62828356926f 0x189a49dc55d0b09) (w 0x20ac2494887910e 0x41c27884ba9057 0x24fe1cd8932927b 0x10544a0c3450a79)) (q (w 0x25164a083229287 0x251e247887f0595 0xefc43ec87d091d 0x8dc3cb879d01e6) (w 0x10dc18083fb0466 0x152c1ec494988c6 0x6b44a4813c9297 0xb7c3dd4949807a))) (q (q (w 0xa7448b494d8f86 0x1dac34685d10c62 0x9a411b87be929f 0x18c42e886251032) (w 0x152c1df87af042e 0xa7421b894f07b6 0x4f44a483fb0122 0x252601e811f035a)) (q (w 0xfc24a7c5010985 0xfec2404951877e 0xe4c4a485ab0ade 0x252639984df0906) (w 0xb2a4a9c8e30b09 0x255e0fe89559102 0x14e41c6850906ad 0x5bc0ae89598a7a))))) (q (q (q (q (w 0x15c40d6813d12b7 0x25242d485af0ade 0x14da4a4c4df007a 0x241c24745098a12) (w 0x10541a28508920f 0x15c41ab816f07f6 0x16bc2d583930ade 0x25761ea8483044a)) (q (w 0x257e29e81850a6d 0x25724b0c869091d 0x252626f89490272 0x16a24aec2370575) (w 0xfec2d7496387f6 0xe4c2b7848092cb 0x15624b3c5af0b56 0x6b411b82bb04a2))) (q (q (w 0x14dc4af851284a3 0x1204210825092d3 0x6b409e85a90726 0x15c44ae4251807a) (w 0xf40d6813d04a2 0x10864ac816e84a3 0x9461f6848304a1 0x25760d3815d0279)) (q (w 0x16bc1c983231282 0x9461f6803d04a2 0x259a4b5c34512bd 0x120c1f68251044a) (w 0x256a128c4dd09be 0x16a409e856f0ae2 0x25941fd81ad044a 0x15c40b7495b807a)))) (q (q (q (w 0x257c2d481a712cf 0xc8c1c683930a7a 0x9444ad87d90816 0x94626f803d1292) (w 0xb3c4a4c8630b05 0x23824b6c26912b7 0x25be0ee80f304d2 0x8cc11b879d0f7e)) (q (w 0x25c608f87af027a 0xfdc4b9c9270435 0x11ac4bac0a903ba 0x25e61c6853c92ef) (w 0x25f64a0897b8646 0x8ac4bfc13d034e 0xf44bf4981807a 0x6d4279895a92ff))) (q (q (w 0xe3429e895b8a6e 0x256c4a0498389be 0x9a44c18323068a 0x256e26f803d10aa) (w 0x24ce079893312d9 0x1da449981b50a79 0x256c1938323071a 0x25fc114876d01e6)) (q (w 0x137c4c0803d0aba 0x256e35d86749267 0x260e19f89818c16 0x25f2499c9330ef9) (w 0x137c01e893302ba 0x17be2e785ee9267 0x1dc24c2c70b018e 0x1ccc49989878802))))))) (q (q (q (q (q (q (w 0x260c0aa493384a2 0xc643d5498389e2 0xf7c1df82df0f5e 0xb7c1ec498987b6) (w 0x263604587509317 0x14f435a839b0925 0x3cc2c087010b8a 0x1e9c3cb89350aba)) (q (w 0x137c119823702ba 0x220c382498f886e 0xb642c083df1107 0x264626284c709e6) (w 0xb7c4b883190f75 0x1a4410d83df0152 0x1c142e885c70c62 0x10dc01e811f0dfe))) (q (q (w 0x25c449a858092e3 0x15744b789910f86 0x10dc26e84df023e 0xf6a4b7c1dd0122) (w 0x1c1434a85850a86 0x18a431685c70b9a 0x1f24134881912e3 0x4d409b843712de)) (q (w 0x56c11b898f0122 0x22f44c4496f82ba 0x26442c287b30e12 0x1ee43d4855d04d2) (w 0x137411b815b12de 0x263c0488137086e 0x184e309816692df 0x262600385b90b76)))) (q (q (q (w 0x263e2dd85b9000d 0x1fea0d0c5d10341 0x264e07f81071322 0x25c40fe82010a8a) (w 0xf6a4cac43704d2 0x1c142a585c70d22 0x265e4b8858503fa 0x75c0a8804f0e5d)) (q (w 0x16042798539036a 0x17142e386050e0a 0x7cc1ed868f0d22 0x7ce04889970a96) (w 0x1f5c16f84c30ff5 0xb641df87ed0632 0x16041ef83db09e6 0x171c2e687050d2a))) (q (q (w 0x264c0ff86290c5a 0x15620f9c09103e6 0x105400583f911a6 0xd0c1ba82fb0456) (w 0x41c3fd84c5098e 0x173431681ff01fe 0x15142ad83db0d2a 0xd0e1ea803d0a86)) (q (w 0x234e1ef89110675 0x7ca4c9c5e7018d 0x1e4c4ca87c90686 0x137426f811f0906) (w 0x244128896f086e 0x14da0f9c9330e66 0x1c142c084f3068a 0xf6c34883438b8e))))) (q (q (q (q (w 0x26562ae84370a96 0x3fc08389910fcd 0xf6c430890e9333 0xd0c314499b877e) (w 0xc644ca899903fe 0xc044cd84dd09be 0x10521a1c4370aba 0xd0c314c3d50906)) (q (w 0x24cc399809103e6 0x554472868e932b 0x239616f84f107be 0xb5c2c080e71309) (w 0x4e429c823d09e6 0x5ba4c2c1ad034e 0xdc428183570ae6 0x130a4ccc53d0a72))) (q (q (w 0x74071835706f2 0x95c2b980250042 0x26640c0816f0236 0x8ac11187550ab2) (w 0x3e43ab4021827a 0x1541b883bb05ae 0x261429e8539047a 0x840d681a70272)) (q (w 0x137c01e899107f2 0x4f2010c31d09ba 0xb5c115899b835a 0x1eec3ab81d701f2) (w 0x267602780550e4a 0x267e3e188e50f75 0x267c4c2822b0279 0x47c2418021133a)))) (q (q (q (w 0x96c0f884df007a 0x15744cb827504d2 0x2440f98343086e 0x24cc399825112de) (w 0x152c1ed4021932a 0x189c34781ff132b 0x6b40d382d6933b 0x202640480c6933f)) (q (w 0x4f421b80551309 0x26443e887c30456 0xd0c01080ff020e 0xf44cb825b04d2) (w 0x25bc21b84dd09be 0x1ccc04881f104a2 0x860f9855d1266 0x12c419c839b0a6d))) (q (q (w 0x19bc382858109e6 0x1a3c34885c50b8e 0x26443c682df07be 0x843b341f381fe) (w 0x1ccc128893312de 0x1e621280788043 0x340b683438aea 0x82c08c813d0ab2)) (q (w 0x12c63bf8229040a 0x4642ac83430019 0x8160b682050416 0xd0e2bb813d0ed2) (w 0x172c0da860902a1 0x3cc06385eb1332 0x88c11487970ab2 0x1541a181390456)))))) (q (q (q (q (q (w 0xfe41fe831d0962 0x47c2418991082a 0x15dc26e84df007a 0x24cc4b7843707aa) (w 0xc9c010873304a2 0x15447244b18aba 0x2616114877f0f42 0x14e429e83710a25)) (q (w 0x4f40b481a71333 0x47c25889851343 0x10dc2bb84df007a 0x1ccc128893312de) (w 0xe6c46944b18042 0x814263853d05b2 0x239409e87fb034e 0x10541fc83fd0452))) (q (q (w 0x12c43c987a700aa 0xf408f84830602 0xf542bb84dd09be 0x944499896f086e) (w 0x12c619380210e66 0x8c406380f30f91 0x23963c987a700aa 0x179c472855d1321)) (q (w 0xb641ef868f0b8a 0x1f0a4c2c437098e 0xcf24d1c7a10462 0x268c16f89a589e2) (w 0x179c33780c701e6 0x8a44d049a380aa 0x7ca4d3c7a11343 0x179c4d188e50aba)))) (q (q (q (w 0xb7c1ef868f0b8a 0x12c407f8985134e 0x137426f803d0602 0x24cc4b784370aee) (w 0x7ce010873304a2 0x12c62bb89a10efd 0x151c0da8935096d 0x1b1c30583d902ae)) (q (w 0x19d42e285cd0d1e 0x154278833d0cde 0x47c4d382df0962 0x15d2258c4370aee) (w 0x156408d835302d6 0x94111822905f6 0x13cc26284c30686 0x15d62bb855d0b02))) (q (q (w 0x131c27982d9101d 0x8a409e8205098a 0x1a3c38085750f4e 0x1b1e21b83d50aee) (w 0x131c16c89370675 0xc0409e8343034e 0x8a43b44343807a 0x19bc02a834311cb)) (q (w 0xfe41fe86c70b8a 0x12c424183d5082a 0x25bc01083270602 0x137412889330e66) (w 0x87249ac03d09be 0xd0c3c182a50176 0x1e4c11482310f02 0x18cc33789350efe))))) (q (q (q (q (w 0xfe41fe86c70b8a 0x137408f8483082a 0x12c40f9832707aa 0x944499896f0042) (w 0xc0401e84df0e66 0xf44d0876883e7 0x25bc010857709be 0xd0e39982511266)) (q (w 0x23fa258c04f0189 0x1e9c3eb8229068a 0x250a47fc4df007a 0x85a49ac3d50906) (w 0x18cc16c86911296 0x1c142e284c70b8e 0x15d43638205054a 0xff41fc87bb0f56))) (q (q (w 0x4f40d389350632 0x23fc3b482290462 0x25bc01081f30686 0x94449983d5086e) (w 0x137426f803d023e 0xbea010c5770e66 0x23a20f9c02506da 0x9408d4205879e)) (q (w 0xd0e02a89a484a3 0xf3e3cc82df0f41 0xff60488269132d 0x3022bac6190dd5) (w 0x1bf42da4691813e 0x1b1e28d80070dc6 0x23fe3d982df0f55 0x1e32499c3650b01)))) (q (q (q (w 0x23fc09b878505be 0x18362e7860c926b 0x5ba4a1c5cf0c75 0x24444a494b826a) (w 0x18be2e7862e912b 0x124a4b7c37505f5 0x2444ce498591ea 0x15144b881fc933b)) (q (w 0xff4134809112e3 0x26862a4821687fb 0x268e2c0888307b5 0x1bfc1ed85430b01) (w 0x150425b49a58d1a 0x26a602a833c934f 0x5ba4d5c67d069d 0x161213fc28d04fe))) (q (q (w 0x1a3c38083d90a86 0x23d419c428d8b8a 0x24445c49ad8926 0x26be3fc87a505be) (w 0x1f544b1c56912c5 0x24dc4d749b18fae 0x5744b187c701e6 0x6b409e8233046e)) (q (w 0x1f1e01e8965044a 0x5bc09e856d1245 0x14f44af81a702ba 0xce42788792935f) (w 0x171c3d386710466 0x124c45c86b70122 0xa2c4cf467185be 0x3ac3e487651262)))))))) (q (q (q (q (q (q (q (w 0x26ba4d9c0e701e6 0xfe44d986710736 0x26c43e388010ff6 0x832338c03d0602) (w 0x1e9c14888a50aa6 0x55403d809101fe 0x17342f5860b018e 0xcf433986750b96)) (q (w 0x4d43c9805509e2 0x1d9416f89311366 0x47c18088010ff6 0xaea2e5c4390852) (w 0x5744cc867582d6 0x6b4112813d046e 0x26c42e5896512c6 0xc7418c84df007a))) (q (q (w 0xc6426e84df0ce2 0x143c26245cb863a 0x15c40ad835702de 0x8942d4813d0ade) (w 0xf44b283fb035a 0xc7426e84df1002 0x143e27f84c482b7 0x15c631387030bcd)) (q (w 0x26bc27f81f30985 0x172c0ad83f90a1e 0xf5426e84df007a 0x2044337415b8632) (w 0x172e045875683e7 0x7fa338c8110c09 0x231c24947c78122 0x26ce49b89b18aa6)))) (q (q (q (w 0x15642b5856d0841 0xb340da89b307f2 0x18c42e8864b0d66 0x77447088df04b6) (w 0x24d2210c0f3054a 0x14e41cd88b909fe 0xfe40ae89af0872 0x3cc21089310ea6)) (q (w 0xf408f80910eda 0x56c09b8135027e 0x1ccc18c831d0042 0x22e2210c4df09ba) (w 0x10e404584ff079e 0x26bc3a885390736 0x3cc49883f902ba 0x137c01e84210f2e))) (q (q (w 0x1ccc18e831909ba 0xf3e11b8233026a 0x17ac210c6ed0ce5 0x24d6048898c8ce7) (w 0xf7203ac07503dd 0x1a3c1ef498d9222 0x193c16649b38b8a 0x154028871c936b)) (q (w 0x31c4038492936f 0x26ee28684c49373 0x18ec4d885cf0d79 0x76c47088df04b6) (w 0x25640c185968b9f 0xc643b7463b86de 0xf431d89ae9363 0x15b41ab816f0a22))))) (q (q (q (q (w 0x88c288c5590ad6 0x4e418e84dd09be 0xb7c3bb463b87f2 0x24d43b3805511a6) (w 0x1d421384291236 0x4f40b683010462 0x234a03ac56b007a 0x25343aa84278116)) (q (w 0x23fc213875291a7 0x1e02213c8d30b9e 0x109c02a87830b9e 0x3cc0758754884f) (w 0x10a448d842711a7 0x1d411e82030b26 0x13fc1ab856b0ab2 0x26bc29c839b0a0a))) (q (q (w 0x137c08f830107f6 0x4f40d3831d0632 0xf3c4d8863b007a 0x1374399802102b6) (w 0x56e2a285a280eb 0x1d2101c8230189 0x21e42f3407587f2 0x109e21a83d8879f)) (q (w 0x18ee2d985b1000d 0x1d43bd49b1814a 0x1a3c1ed40758042 0x206c31249bd8b8a) (w 0x18263768608937f 0x20e41fa49c18bd6 0xefc05488371387 0x271e21c848e938b)))) (q (q (q (w 0xfd24e4c0eb091d 0x2a40ee89cb92e6 0x273e04f83f6939b 0x3024e8c62f0f8d) (w 0x3124e9c3db079e 0x20c400389d5814a 0x1dea4ebc5bb0b72 0x1be42f440218042)) (q (w 0x243a4ecc64f0bd3 0x16aa4b0c46b12c2 0x257429e49db8ad2 0x277e26f803d13bb) (w 0xf5403a8415068a 0xefc48749e18906 0x10e42e2899c93c7 0x1f9c3ad864d020e))) (q (q (w 0x278c16787890f3a 0x107c2c9825b0efa 0x24c44d783570aa2 0x14dc0da850509fe) (w 0x8a411289db0a7a 0xc044f081370272 0xd1426e84df007a 0x1d40108415062e)) (q (w 0x1ccc079848307aa 0xa7410e499d8d32 0x24c4497876493c3 0x276c3f687a7077e) (w 0x279609c8229044a 0x27724f3c4390ea5 0x15142cf49e593ca 0xd3c08383850f8e)))))) (q (q (q (q (q (w 0x1c4c32c867d05da 0x16e42e385b30b76 0x124421a842b0b62 0x12441883dd0d3a) (w 0x278c23589610146 0x1d6c3a8874f077e 0x213449745b1926a 0x10e4247846b0f3a)) (q (w 0x24d406080c70b62 0x4dc09c82291262 0xf418089e513be 0xc5c193834509be) (w 0xf5403a8021082a 0x179439980f30906 0x1744359868d0c4a 0x83c4ee45b1933a))) (q (q (w 0x1e9c11887c88b67 0x18e410e829d13b6 0x27341fa86a10b9a 0x276a2dcc3bf0152) (w 0x1efc3f682371336 0x16e608f820f0b72 0x16ee3df822b0f5d 0x4f43dc81ad13b5)) (q (w 0x276a2e3c2370456 0x171c3e487a9044a 0x24bc3aa45b98b72 0x4e411489310f2e) (w 0x8ac3b545c78f52 0x174434685c70b9b 0x16ec1df89e30d32 0xc0401e84df0b72)))) (q (q (q (w 0xd1418b85b10b66 0xf5403a8021082a 0x1ccc26f803d0906 0x1ef4200897e80eb) (w 0x16ce20583228b63 0x173c49645b98fb2 0x14e4282839b06ae 0xfe43f187ad0a7a)) (q (w 0x47c4bc85b90802 0x1d426e84df007a 0x25f22dcc73301e6 0x16c42dc85c787da) (w 0x69c09a813913b6 0x1d426f803d035a 0x146c15085748b63 0x16e62cf85a30346))) (q (q (w 0x173e26f803d0b8d 0x31c33ec57103fd 0x1e7602580c68d3b 0x11ac27880891209) (w 0x1da43be87770e9a 0xf842c989190ede 0x14dc4d784ff0aa2 0x4f411289db023e)) (q (w 0x192c16747c7836a 0x164c34c825b0ba2 0xef42a883e1121e 0xe343e38793135e) (w 0x120c18084150646 0x4f411289db07da 0xf8607981b5007a 0x243c167888d0d31))))) (q (q (q (q (w 0x26bc3ac83bd04ce 0xd1442a87e31262 0xf8419383170816 0x1ccc26e830101e6) (w 0x8944ed822900ea 0x137c01e85b1027a 0xef63b685cf036a 0xf41de815d0b8d)) (q (w 0x102c3ec43bd89be 0x99c3ac43198632 0x24c407981dd11c2 0x1ef43d6879b0fc6) (w 0x25f418e840112c6 0x47c09b823302ba 0x1d439984df007a 0xfe428843e18b62))) (q (q (w 0x137c2418415063a 0xf409e822309ba 0x171e20087728a23 0xef418c83e10a22) (w 0x86a1dec0750b62 0x10044be43e183ba 0x214408389828a23 0x1544d785390736)) (q (w 0xc643ec87cb07f2 0x1eb43cd87e312ee 0x6b44ed85110f0e 0x8c4115895d027a) (w 0x47c18083bd046e 0x1ccc26e84df007a 0x123a03ac57700ea 0x152c1fa43198d66)))) (q (q (q (w 0xb3c4ec80c4877b 0x137602a80c487f3 0x14462ae82a512a5 0x5522d8c08d018d) (w 0x16122e7c10709e2 0x1a660fe85d18a8a 0x17162e286270e02 0x12422f8c6fb0be1)) (q (w 0x312313c3f710d2 0x21a448746738ce6 0x38c3a647018922 0x20c602a874e8f8f) (w 0x22363b780550ecd 0x1e4a482c0550b9d 0x1562496c78908d6 0x821e6c3cd03da))) (q (q (w 0x10042d9402180ea 0x16ce2a281fc80eb 0x1a66384862d0d31 0x24c635d86cd097d) (w 0x180a4b1c6db09f9 0x18c6318870f8e1e 0x1dca4aac95503f5 0x15d428d4977880e)) (q (w 0x25e620983228aeb 0x95612b82550ab1 0x11d41a788650d5d 0x936126829684af) (w 0xfd214bc1bf059d 0x87e10f8475924e 0x5ae14c816b0535 0xf414cc23b0279))))))) (q (q (q (q (q (q (w 0x8bc010429b8042 0x16bc1c9897890cb 0x104c4bd497992ca 0xa6c0d3803d080e) (w 0x8626f802110ca 0xa6214dc4110fe9 0xa6c4bc81ad045e 0xe4c4a24299807a)) (q (w 0x4f40d689650b5e 0x259a14dc03d12ba 0x7f2432c56f12b2 0x103c191494590ea) (w 0x21942d4839312b3 0x137c4ae829b026a 0x25d43cf4979807a 0x25e43a187b10fca))) (q (q (w 0x47c43285a908c6 0x8cc01e895d0602 0x137c010829b026a 0x11e623c877492f3) (w 0x25e423c88650b51 0xf44ae829b026a 0xc8a14dc02109be 0x16bc4b3839312d6)) (q (w 0x4e411289650b56 0x1df426f803d0536 0xa6626f80210532 0xb7c0ab89810679) (w 0x18340a9429b80aa 0x137e2a484b888f3 0xdc429c486583fe 0xc5c20a43718a7a)))) (q (q (q (w 0x1540ab4965863a 0x134c2a085a692d7 0x25ee2a384d292f3 0x211a4bec08b0ea5) (w 0xf6a4bfc08b0886 0x129c27249818886 0x244648883409307 0x160c46cc8d90d91)) (q (w 0x203443083da9337 0x1540278724933b 0x9ec143816e935f 0xa1e38186d284f7) (w 0x226a4e6c1f30679 0x135a4eec5170a32 0x207419e49df8a8e 0x211c43083f4903b))) (q (q (w 0x135a4f2c3bf060e 0x1a842a486bb0dae 0x161a350c3f5043e 0x1be436449e99106) (w 0x1be635d86cc8d93 0x1c3245ac8b5096d 0x1bb436a470d90be 0xa1e143868e8dab)) (q (w 0x1a52347c70f0da1 0x23642c346959262 0x1bb436546d1897e 0x47c18084e48d97) (w 0x217e4ef83f48e1f 0x16aa46cc4ff0b21 0x147c2d449318a9e 0x17062e0800693bf))))) (q (q (q (q (w 0xada4f5c3070d41 0x128c26a42b78572 0x27b64c6833c8573 0x135a32ac6570ca9) (w 0x16aa4f7c3070946 0x1be42f649f192ce 0xd401c80628df3 0xa2413e816e8073)) (q (w 0x260604a898084fb 0x26724f9c4a709c1 0x1a541ec499d877e 0x16b429389668d2b) (w 0xa742d649678b5e 0x27d62a2855b0432 0xbb41a7890d0cb5 0x163c2a784c8921b))) (q (q (w 0x1f5416f87f88993 0x740c4811c93ef 0x27be27589ee803b 0x1a14dc4f10535) (w 0x16d400345bf8b7e 0x1e2de80068b6b 0x1b200cc5c90031 0x176403645bd8bae)) (q (w 0x1726307816680db 0x59a2ebc61102cd 0x186c0d241678c2a 0x79e31181e6834b) (w 0xd3a2ecc679069d 0x19fc1a7460f8cf6 0x1856340834e8c23 0xdaa1a7c683069d)))) (q (q (q (w 0x1a9420d436b8d0a 0x106e353841a8c37 0x1292311c6bf0949 0x1b0425246798d86) (w 0x19ee378854c894b 0x153233fc6f50a99 0x1c0c2de454d8de6 0xdae381836a8b7b)) (q (w 0x19ea30dc7030c35 0x1bb400c467b8e06 0x69637681a48033 0x106a2f6c6bb0bd9) (w 0x195c036441b8d76 0x172637d85c880db 0x16d22ecc6fb0bb1 0x1bf42eb45b58dfa))) (q (q (w 0x183e37e860e8baf 0x17f22eec6f70bb9 0x1bdc32d45fd8dee 0x196e37b86648caf) (w 0x1972311c6f70c45 0x1b9c333465d8dce 0x1e37380068ccb 0x18420b3c6e702cd)) (q (w 0x1ac432f46118dce 0x199e35886688cbf 0x18522dfc6b10b7d 0x192430046158d62) (w 0x175632485d48c03 0xd5a324c10710c9 0x41c25f46698a4a 0x41c45181fa8d03)))))) (q (q (q (q (q (w 0x7840ef89888d07 0x8040fe81050d0b 0x22a440886828d4b 0x1a9e4a182188d07) (w 0x6342c946b18e2e 0x5e41b2889a8d77 0xaea35fc4b90976 0x15a447d85ad0366)) (q (w 0xf1c184898e8d83 0x1f5a361c3f307ee 0x2032373c7fb05be 0x1b2c25c46ed907e) (w 0x116c2cb46f18c56 0x1bd616c83ea8de7 0x240237bc65905d5 0xf7a37dc3c30782))) (q (q (w 0x22c45c46fd8116 0xf3c1ef47038872 0x22c451c0c710cb 0x26141a049f98872) (w 0x21e446581fc930b 0x61445348cb9152 0x265a0c2c5970b26 0x4a44c4497192e2)) (q (w 0x15a42d649978246 0x73c0e3816e93f7 0x27f6050898e839f 0x23124ffc1030c2d) (w 0x21c06348c588ce 0x280e09382b89403 0x85c08481e31311 0x10ac1a74a0582aa)))) (q (q (q (w 0x178e00385e2940f 0x121c1ed40b38166 0x20405285c09413 0x282e06380c5011e) (w 0x283605080810181 0x283e02480430b81 0x123a508ca0d1416 0x10ac23388c510d6)) (q (w 0x78c05082189427 0x49409086190b82 0x5640ab81090206 0x285e0f28218942b) (w 0x283c50a4a198142 0x10ac1ec4a0f9432 0x286e233848e942b 0x10a445f4a1d8856))) (q (q (w 0x1dac159877c943f 0x212415a83da8567 0x123c35a86b310f2 0x288e2a582189443) (w 0x1902512c56d0b25 0x177a320c27902ce 0x10bc50d45df800e 0x289e09384d69437)) (q (w 0x283a514ca0f069d 0xd5a515c9430c1a 0x1f42df4a2d889a 0x28c62a28216945f) (w 0x28ce02a82df0681 0x6251ac1250435 0x424024808f05d2 0x27f605289fc946f))))) (q (q (q (q (w 0x212441e4a398436 0x20f635e86b31286 0x9da51dc4370925 0x263a31ec5c90c7a) (w 0x191a51ec08f0102 0x28fe11f82ad02ce 0x17e2520c5610b09 0x6642d045f98b7e)) (q (w 0x183c3444a43832e 0x291628382b08d13 0xe9a523c08b0e99 0x17644b146898d12) (w 0x290a524c17912c7 0x28c60cb81951462 0x1872525c51b0b3d 0x293e0e18a4d8b92))) (q (q (w 0x13f2528c015097d 0x17043304a5382f2 0x70a52ac01505d6 0x240a30ec63b0c3a) (w 0x65410e4a57835e 0x4240aa4a59832e 0x29760ba858894b7 0x170e27a82e50b85)) (q (w 0x160252fc2611481 0x269e27a835b134e 0x135a04dc5df0135 0x65415c45df8062) (w 0x23c0634a618332 0xb9437d4a638092 0x134a532c3db07be 0x1702533c3870716)))) (q (q (q (w 0x42406380c500ce 0xbc2ef4a698296 0x29ae1af8a528bbf 0x12da536c51f0a79) (w 0x4245284a6f8946 0x29c61ce89aa94a3 0x29ce1b18369097d 0x1aac040807d088d)) (q (w 0x29d64d58611131e 0x29de10685530b25 0x1b8253cc3691491 0x168a53dca530c32) (w 0x12da53ec2a10aca 0x128c2ef4a7f86d2 0x2a0e279858e9503 0x167a542c055067d))) (q (q (w 0x2a1e2368491070a 0xcfa544c2a10595 0x940064a8b873a 0x2a3e2bf82ca951b) (w 0x5524eac04313a9 0x1ac1ed4a918026 0x5e452e406b8102 0x2a4e2f680c094bb)) (q (w 0x56254ac60902ad 0x2a1a4e0c0c71382 0x2c0654a978a82 0x7600e811d01c6) (w 0x1db2065c1c902dd 0x3fc25f4a9981e6 0x2a760eb87209537 0x168a54fc6e50a35))))))))) (q (q (q (q (q (q (q (q (w 0x15942d04aa188da 0x2a9629288fa9547 0x2a9e14785071111 0x2aa630a86df09f5) (w 0x13cc29f4aab86be 0xd7c44d4aad8b02 0x2ac62938902955f 0x185a544c2611511)) (q (w 0x138a559c1b70376 0xd0255ac5230272 0x168a47ac49111ea 0xaba55bc64b1092) (w 0x218c54442af8c8e 0x239c0ab464794be 0x296c4c74ab9859a 0xa7c05082150c26))) (q (q (w 0x183416589d5018a 0x161438586550bde 0x4841518ab894b7 0x12452880189577) (w 0x263c1ad83610212 0x1ae450c89d50926 0x1c244a185ef0d92 0x160438587050e0e)) (q (w 0x6ec309889b09ea 0x13d41a74019836e 0x20a43038581141e 0x192c326864f1042) (w 0x11b42338019059a 0x6632382a50aba 0xb2a1b0c515127d 0x23dc24946478caa)))) (q (q (q (w 0x23de13586168e0f 0x97c49fcab70595 0x1aa41508565088e 0x168a507c5d91136) (w 0x29f444d4a518e2e 0x2ade1e083d894fb 0x2af62f4864f0595 0x17bc4d58a1913ad)) (q (w 0x1af417182dd1286 0x1542788493130a 0x1c5c2f78a1093af 0x6dc53e834f141e) (w 0x181c5144a0f8376 0x27640634a299042 0x2b062df8ab2957f 0x27c2561c2b112cd))) (q (q (w 0x27c60e881c90562 0x49c25d867102a9 0x275418a46718946 0x17bc4608a030cb6) (w 0x1af4359859d1356 0x261424989d705ba 0x11b402a84f10e0e 0x49c0aa459d88ce)) (q (w 0x80e101821c93af 0x13b4501838909ad 0x185a562c1270946 0x14542cf4ac78556) (w 0x13840d7816e9593 0x141c2a7856d09ca 0xd5a565c5970b26 0x4fc4464acd8a42))))) (q (q (q (q (w 0x238e471893a911b 0x123a567c56d0b21 0x208c50c4ad18706 0xd3c4c78a1115a7) (w 0x28645604a119356 0x19544a18a89059a 0x2b56152880b0e2e 0x139a37cc6f9018d)) (q (w 0x141c2c84ad78a46 0x1daa56cc16f1206 0x13dc3684adb8452 0x241a368c10304da) (w 0x153c2714add8aba 0x138256fc51f0b52 0x147c01085a90a9e 0x250c36c4adf95be))) (q (q (w 0x10fc137895295c3 0x25264a482ca92a7 0x2b8e23684670c29 0x28ac4ea8a6902a9) (w 0x2aea534c5ef0c1a 0x119c4d54abb836e 0x1c5c2d04ae588da 0xd3c3748a690a36)) (q (w 0x29a6233846d15c6 0x204425d81031409 0x1c442a489430c1a 0x28162d188fd0e2e) (w 0x27f44c78ad30189 0x21245518ab295a7 0xd0c33b866d1456 0x1ba432d851b062a)))) (q (q (q (w 0x13c45718ae5069e 0x28ae233846d054a 0x238200cc4370031 0x2b52573c5650c82) (w 0x10dc00c8a21011e 0x157c3684019854a 0x16fc2e08617069e 0xe741d08081011e)) (q (w 0x13c421b89851146 0x27f406246d185be 0x1b6430985ef15ab 0x19c415c81090206) (w 0x27ec2d787fd0a2a 0x13c4368877d15be 0xa7c152829d05be 0xf0450a4ae98546))) (q (q (w 0x2acc1ce83a10c2a 0x182421081571466 0x13c42f385eb10f2 0x27545744a1585be) (w 0x296a574c29f142a 0x10dc36882610ac2 0x28ca52dc4f11576 0x204421084b714d6)) (q (w 0x78c10b86330c6e 0x42456986dd0c26 0xb7c27884a30ce2 0x1de2535c203014a) (w 0x29ac3be8aeb95be 0x2aec55c81bb14b6 0x2bb610180a509e2 0x78c0d0c1a10c05)))))) (q (q (q (q (q (w 0x40c535861302ae 0x13c4338810915a6 0x29ae10180a505be 0x9e40ab88e7058d) (w 0x18fc5358165036e 0x19c4084810315a6 0x80c05282df09e2 0x10d41d0859c84f3)) (q (w 0xb7c2788a0514d2 0xb1e10180a50142 0x6ec163854515cd 0x6455d8ab904f2) (w 0x27e427881f115da 0x2ba410180a505be 0x2acc08181588033 0xc5433186670bae))) (q (q (w 0x1084519833d073a 0x85406285eb0c12 0x49c27882df053e 0x296a10ac1250242) (w 0x283a163c6d102c6 0x10d451588f5073a 0x167616384f105be 0xe741d0808f1421)) (q (w 0x18fe50989851146 0x192c327839d1451 0x167451582cd11ea 0xb7c509863f086a) (w 0x15ac1ab459d89e2 0x2b2c452831d0c7f 0xd0a368c2911156 0xf6418a86930842)))) (q (q (q (w 0x23c2da86fb0cc6 0x228c1ce83a10102 0x1ffc3688429130a 0x2bac2ce88010eca) (w 0x48409389f9058e 0xb7c00c8215024a 0x663bb876f09e2 0x1db22cec6ef0d19)) (q (w 0x2b6c44689870032 0x1b4628a85a48033 0x19ac18a8ab30535 0x28345318a0b0b7e) (w 0xd0a14dca1513aa 0xc54529842b1242 0xb7c33586e1069e 0x28dc2f5431589e2))) (q (q (w 0x175450585c100b6 0x2840528a5b062a 0x58c14f82031572 0xb7c27889f90536) (w 0x285456a861280b7 0x9e405282c682c7 0x40c0b1829f0406 0xe8402d86710212)) (q (w 0x23d455d83a5073a 0x1dbc16f84f113f2 0x123a02dc46303e2 0x10ac166816390fe) (w 0xb1c5058a11062a 0xb7c47a83a1073a 0x4840938a6309e2 0x12fa13cc215024a))))) (q (q (q (q (w 0x123c0a0842b14f2 0x204432786b7059a 0xb1c13c85e70bd2 0x13c410a88f5073a) (w 0x484231876f05be 0x16e3bb805b024a 0x1db210ac2911155 0x2b6c00c898700b6)) (q (w 0x10a42474019911a 0x9e621b848e80b7 0x32a14dc3a30925 0x2a9c15840cb83a2) (w 0x661188018858f 0xc5606388070921 0x6600c82311531 0x175632588210431))) (q (q (w 0x4f235bc863059d 0x6be27284e1035e 0x1562431c5e91369 0x21ec1ed487f8952) (w 0x167a4c2c48f1243 0x167a4dac48f10d6 0x101400c4a058aba 0x283629289688033)) (q (w 0x283e28284591089 0xd5a00cc0190ee5 0xdd417e4a1186fe 0x28a65338490942b) (w 0x1b7a515c51d09a5 0x28de27d82ed0cbe 0x296e36688bd07b1 0x21e427a82e5101d)))) (q (q (q (w 0x2b44249480f9052 0xa8c095821694cf 0x29ae096821a94d3 0x185c30985bf13fa) (w 0xe141c084d294f3 0xf7a514ca29070b 0x138a55dc2e9011e 0x166427082998532)) (q (w 0x2b4e134858295a3 0x2b562e486db09f5 0x1c424e3c0ed138d 0x5b415f4ae78cf6) (w 0x13fc2c742bd857a 0x161a574c56b057f 0x147c4f84aeb8a86 0x161e27a858695db))) (q (q (w 0xfca577c3b306ad 0x21a41f94af18a86 0x16dc3884869891e 0x141c2cb45b78aba) (w 0x18ec32c82ec95e7 0x20ae415858895eb 0x2bde28181170989 0x138a34ac2df0d29)) (q (w 0x262a010c4e10042 0x131257cc80310c2 0x129c2614afb894e 0x2bfe202878495fb) (w 0x1bf2580c13b1305 0x247c24746fd85be 0x2c0e2538020923f 0x2c1605180a70b81))))))) (q (q (q (q (q (q (w 0x2c1e4d5834f0d86 0xf72584c87309ad 0x240c2c84b0b916a 0x2c3e16f83de961b) (w 0x1194588c3c510d1 0x29741674b13885a 0x10641ed4a5d84da 0x2a41fa4419882e)) (q (w 0x2c5e2538558962b 0x18b258cc1dd03f9 0x2c6e0fe8a939526 0x3024fcc0eb13f1) (w 0x3ac21c886590ca 0x3cc0604b1d8116 0x22c21c83de963f 0x11ac152883e9643))) (q (q (w 0x271e23589c69647 0x1382592c8ad03f9 0x11ec2d74b27862e 0x2540fe4b298a4a) (w 0x2cb614585969657 0x1642260c4c107d5 0x2cbe28685690512 0x1b3a598c6a70d45)) (q (w 0x18bc367447988f2 0x2cd604589c49667 0x2cde377862503f9 0x2c8259cc655059d) (w 0xb2a59dc64d10f2 0x157444545d58baa 0x1b5c4ad8342967b 0x2cfe0ee867a8daf)))) (q (q (q (w 0x20625a0c62f03fd 0x147c5684b4384d2 0x2d1e10484c4968b 0x1440624b498b22) (w 0x228609388a09697 0xb5a5a6c46b1679 0x13fc5674b4f8a6a 0x2d460d4853a959f)) (q (w 0xf725a9c4a7098d 0x17c0704b55964a 0x2d5e152821881c3 0x30a5acc86d0b49) (w 0xa4444b4b5b879e 0x15a414888d896bb 0x2d861d5853c96bf 0x2d8e29f83910a71))) (q (q (w 0xb2a5b2c5290a71 0x15a415f4b6781da 0x12dc2148a8296d3 0x2db60fb867a96d7) (w 0xb2a23dc47b1549 0x24441b4aa584d2 0xd441d68a0c96df 0x2dc6420821a941b)) (q (w 0x86c14f80671311 0x23f25b9c21714d2 0x157447088db090e 0xc344f148db854a) (w 0x148c0e2853896eb 0xcf25bbc5971232 0x2de64f783070286 0x2dee1b48417069d))))) (q (q (q (q (w 0x226a5bec51f09cd 0x20b25bfc2a90556 0x942416c4370aba 0x13145c0c4c3030e) (w 0x13fc44b858f0a9e 0x135c0cf812e9707 0x15744da412f89a6 0x3cc3994b85886e)) (q (w 0x21404b85c0970f 0x2e2e21b828c9713 0x8625c6c2b713b5 0x206c41080a91082) (w 0x634124816e971f 0x7ba5c8c5930b1e 0x7f2038c071040e 0x9cc2c242078d0a))) (q (q (w 0x7ec0be85889727 0x2e5641488a904e6 0x233a5cbc3810625 0x241a5ccc2a508d6) (w 0x3025cdc43f04de 0xb7c25d4abd957a 0x221644283f2973b 0x237a5cfc04f018d)) (q (w 0x141444446318c62 0x25ce4b983f29743 0x276a5d1c1171375 0x18d42d04ba58a3e) (w 0x1574235859e974f 0x2eae21b88469753 0x124a5d6c50105f5 0x4d456b4baf874a)))) (q (q (q (w 0xffe04f83fe95af 0x138c1cac3950645 0x2d862928b609763 0x164a5d9c25b117d) (w 0xf9457e4bb588ae 0x2ee62a883ea976f 0x9f25ddc62f0db1 0x158c33d4bbd8a4e)) (q (w 0x2f061ae8446977f 0x2a1c1c08543121d 0x2f1645683da9787 0x14c25e3c43712e1) (w 0xe4629c853f0722 0x2e32298c02505f5 0x2f2e2838bc98a3e 0x203a5e6c28b1155))) (q (q (w 0x13c4519480f8882 0x254e07689529467 0x1c0a1d6c3ad15dd 0x13b4338470381d6) (w 0x280e2768a028ce3 0x269a2e1c4410b85 0x281c1ec49a786ba 0xe7402386fb1712)) (q (w 0x25c19c833d0742 0x10ac21a834e940f 0x2476251891c95df 0x2d72517c087145d) (w 0x15442604b5d88ae 0x116c2c9859714ee 0xd5a260c09d0522 0x57c1a3853d0a52)))))) (q (q (q (q (q (w 0x941ba811d05fa 0x15ac0c583eb02de 0x29dc2cb85510ada 0x116c04e8291114a) (w 0x26bc029873c813b 0x19c2ef898880a7 0x7fc0fd8197047e 0x18bc48b821b02a6)) (q (w 0x49c0ee89430c1a 0x54c0ba81fa979f 0x774306862f179e 0x6840a94bcf824e) (w 0x49c2768a610346 0x19c2df41a19406 0x12ec10d80150bbe 0x22a4408882103fe))) (q (q (w 0x128c0ee86050c06 0x280e09384ed020e 0x18bc5e7800f03fd 0xf0c33f4a6183ba) (w 0x294c2df82eb0abe 0x1afc008832d06ca 0x298436784bb0972 0x280c0aa8153005a)) (q (w 0x185c2e4865f0db6 0x49c27684d7158a 0x41c0ee81a10946 0x159c1e4867e8343) (w 0xbac37d867e8793 0x26ac4b186570ac2 0xf0437b456186ca 0x159c1e4867f0c76)))) (q (q (q (w 0xd940bc81a10ac2 0x1b3c25d84b9065a 0xb40a98ac514c2 0x49c27684d702aa) (w 0x277431143c98946 0x5fc0d1823f0c26 0x1c542c0880b0b3e 0x2494414867b0c36)) (q (w 0x2ac034880d0d36 0x184a034c3bf03ca 0x167c0bf81a3047e 0x20a438a85811016) (w 0x2b41fa869b124a 0x176c2ee863b0612 0x5fc11f8ac68ac3 0x20a438a85811016))) (q (q (w 0x184a2eec69b124a 0x1bbc37f858102fe 0x186e109823f0556 0xd3c04c80cf0835) (w 0x1c4438a867b03ea 0xc1c33c861b0b46 0x17042ee83f10606 0x2b4054898f0b7e)) (q (w 0xaac56a40cf8ac2 0x1604405817f047e 0x1a6c49288290e2a 0xefc03480cf101a) (w 0x1a616d82e105be 0x1704067c6790ddd 0xc2418380ab0426 0x21241f883f31016))))) (q (q (q (q (w 0x1a41ed41f59036 0x7d437f868d0b0a 0x1a61df82df05c2 0x8fc155817f0ae9) (w 0x16042c28303060e 0x1c241f8880b0b3e 0x1a3445e881b1092 0x1a61df806907b2)) (q (w 0xf620fac10f03fd 0x10c0aa42139222 0x74c29f441b8252 0x8022eec5070ac3) (w 0x96c1ed861b915a 0x188e2c785910852 0x8232bc0a91339 0x229233fc3570a42))) (q (q (w 0x131236dc56b089e 0x14da37bc8d90a9e 0xa1c4f74a03868e 0x1b2c5bc84ba850f) (w 0x1a3434988c10842 0x294e25183bf1316 0x28b21bac3750b2d 0x206c5b84a6188b2)) (q (w 0x20e458a4ac79042 0x2a402a83070186 0x2dc61b9853095ab 0x2e245774bcf898a) (w 0x2f4e4c583dd17a3 0xc1c1e380a307e9 0x7fc59984ba97ab 0x30441c880c9667)))) (q (q (q (w 0x8fc120821697af 0x65c4d084d48483 0xc1c26949a18332 0x30a5ecc4a309a7) (w 0x15a42ac4bdb8152 0x141c147859697bb 0x11242298356851f 0x6345c8896697bf)) (q (w 0xd5c23b88fb0a4e 0x2f7c42e858f0a0a 0xfca5f0c56908f6 0xc344804be38146) (w 0x20341f880a317cb 0x183c357847297cf 0x183e18383f488e7 0x1abe05581e50435))) (q (q (w 0x21e4220893307b1 0x176c04c49339052 0x5cc08940998c76 0x176e235877c8227) (w 0x14b42734be98ee6 0x77413488da97d7 0x2ac056809891b7 0x115424f4bed8152)) (q (w 0x20443244bef8766 0x85c01780b097e3 0x11bc2cf40b18432 0x19ac1894bf38ac6) (w 0x11bc238889a8cd7 0x205e0ef881697eb 0x123a5fbc55507d5 0x226a5fcc49106ba)))))))) (q (q (q (q (q (q (q (w 0x10343a04bfb873a 0x101c39f4bfd8802 0x17fc0984bff8fb2 0x18443554c018b7e) (w 0x1b1a5e0cbc10c23 0x200c48783890612 0x1a240de889a8d8f 0x2ff65fe8bfe837b)) (q (w 0x1e225ffc09112ad 0x1c5a601c7e7020e 0xd9427e46478c8e 0x41c251891d0972) (w 0x17e62fc8110980b 0x301e3dc88fb0f6d 0x3026232842b1309 0x22c605c0a917ad))) (q (q (w 0x14141d88536981b 0xc41c08900981f 0x122c00a82e500ce 0xf6c1ec83f1101a) (w 0x1c5443c88f10d72 0x11ac1df87110e26 0xb3c14f8ab2802b 0xc0c19c4c118596)) (q (w 0xe5c1ab4c13873a 0xde456189db083a 0xb1c142888910ce 0x3e416b42c7954e) (w 0xde62a484d481f3 0x219e4a188c10436 0x14641558ba7122d 0x13fc29f4ac38256)))) (q (q (q (w 0xdd61b98374974f 0x16442cb856b08bd 0x305e08381fe982b 0x8ac427873903ba) (w 0x2ef44ed4c198e76 0x306e2a9858e977b 0x307604880890eb1 0x12da60fc94b09cd)) (q (w 0x4c2fc49cd939a 0xa52009c1fb03fa 0xaba0b6c16902da 0x11944d5416782ce) (w 0x66428d42af88d2 0x2cae1338b2a8bf3 0x862610c2db1201 0xc8a611c1dd0152))) (q (q (w 0x196c1894037806e 0x11ac034465b9356 0x49c48b40698aba 0x309e04880c2984b) (w 0x134a614c5ef0185 0x5fc0d044d38a92 0x77461281fb0552 0x180c46088211152)) (q (w 0x41c30288110972 0x12e20d0c4ed0946 0x6840a9447988f2 0x30b60548ac69857) (w 0x19aa617c0a907ed 0xc044e7466b8b82 0x8c17d4c31844e 0x30d607f84c49867))))) (q (q (q (q (w 0x30de10d854b1629 0x30e626282510985 0x14da61dc0ab07e5 0x2c8c1fb4c3d8772) (w 0x288c58a4c3f88d6 0x256620189589883 0x1862348c691044d 0x200a621c25d04ca)) (q (w 0x311640d8849056a 0x30aa440c8810591 0x30ae2768127020e 0x265e0ef81e1132d) (w 0x2ae2623c43707f9 0x2472624c0f300aa 0x27c1134c4b85be 0x2b442f4c4d853a))) (q (q (w 0x3cc166485f8622 0x157c2188580989f 0x314e02a815898a3 0xae2529c4ef14a5) (w 0x308a62ac9290d1e 0x1ac42d248d591aa 0x2a41528b231082 0xba45f34c5788d6)) (q (w 0x16fc2ff4c5987ba 0x23f262ec12f18b7 0x2c8c61f884109a2 0x2a41528c5708d6) (w 0x315e07f820091fb 0x232a62fc3bf07b1 0x7cc19c4c618122 0x58c16741f3896e)))) (q (q (q (w 0x20fc42086b082c7 0xa940548b3d0d63 0x1604441898a98c7 0x319608381fa9107) (w 0x239e16788e702b1 0x184a633c2df07b9 0x11ac6174c6993fa 0x31ae05080c0985f)) (q (w 0x85a636c1df03f5 0x145c2cf4c6f83c6 0x10c455b4c7188da 0x11bc1f84ab785be) (w 0x562639c307078a 0x12ea081c1030376 0x124a63ac10905d2 0x31de1d0834106c6))) (q (q (w 0x263a059c06b0165 0x2a9263cc613024a 0x10fc4e44aa581e6 0x31ee21a84929393) (w 0x2a4016802b186d 0x31f62eb85fa986f 0xa8430b4c7f8262 0xefc4994c81854e)) (q (w 0x320e214858e9267 0xa6a642ca1d12c5 0x2b44c7429b8876 0xb240a08916990f) (w 0x217e096885e9913 0x21da058c5e30161 0x263a2f1c98b05be 0x29c0614877812e)))))) (q (q (q (q (q (w 0x3441644c8b8086 0x170418883f481a3 0x29fc1ec4c8d960a 0x18442224a7f85ca) (w 0xfc41c48a048c23 0x147c47d4c8f88e2 0x324e5cb83f09923 0x240264ac4f70b05)) (q (w 0x167a64bc1270d5e 0x6540994c999092 0xd5a099c15502b2 0x2bba64dc44b08aa) (w 0xcc0aa4c9d960a 0x32862ad859e993f 0x1d92651c2a50b41 0x225c15f82910ad2))) (q (q (w 0x329e237834e994b 0x44e0aa811302ad 0xe1c008832d1219 0x203420c83f50186) (w 0xefc1ed83dd06c6 0x9dc0b082ac865b 0x16d42df86450c86 0xab626885a484ef)) (q (w 0x13f2321c0910ed1 0xd3a27ec20102fe 0x11bc238855d1266 0x2436181834e8c8b) (w 0x32a6132810b0401 0x3252655c1031901 0x78c30b4c9584da 0x1e9c5b487a0995b)))) (q (q (q (w 0xc0c4804caf8f4a 0x9143774cb185c2 0x1d24163874a9967 0x4ec2724cb58e6e) (w 0x29dc2798a9a996f 0x3c5484a9b8b2e 0x32e62fd81329523 0x32ee08082650401)) (q (w 0xe2465ec563069d 0x56265fc5a50b46 0x13f43244cc182f2 0x40441944fd820e) (w 0x1242419c10703ba 0x147c4f94cc38702 0x197418182ec998b 0x111435486ab0bb2))) (q (q (w 0xa2c3d4465d86c6 0x10c44d546a98ea6 0x115c3af4cc78882 0x115c3ab4cc98fde) (w 0x98c6364ccb8f9e 0x333614e8ba498db 0x1bba667c067015d 0x2bd22b3c6130ace)) (q (w 0x33461ed83dd06c6 0x132227ec6e109f9 0x13fc44b825b18ae 0xb6c1848cb08993) (w 0x327e0168c9e98af 0xfd4017802902a9 0x18fc15f4c9f993e 0x40413882009963))))) (q (q (q (q (w 0x49c2cd80ce84e3 0x1112067c21b0432 0x13ea222ca73082e 0x334e2c48a7386ca) (w 0x3356253851f09c5 0x335e18480470679 0xd5a26cc12709b1 0x32bc224845308f6)) (q (w 0x130a657c79f0f4e 0x166c3774cd98a9e 0x336e29688fa8b37 0x166c50bc0ab142d) (w 0x11241ab459b83ca 0x15240d1821699bb 0x49c26c84d70a3a 0x32ce0f18cb299bf))) (q (q (w 0x11ca670c2a30c2d 0x27fa5bfc38716fe 0x153c2d449ff8b7e 0x339628a853c99c7) (w 0x1cca673c8610c1d 0x140c1584ce98c86 0x33b615b896699d7 0x1ce2677c4a30971)) (q (w 0x177c0974cf18122 0x33d6134858899e7 0x7ea67bc02d07e9 0x5cc1644cf98a8a) (w 0x185a009c1fb0026 0x1d3a67dc25d04ca 0x2443cf4cfd84de 0x33e42c24cff8e86)))) (q (q (q (w 0x340618483f499f3 0x1cda681c4a30975 0x341649a8731012a 0x1e84683c0910e89) (w 0x34060568d009a13 0x105c21b844108e5 0x10602080c49a17 0x7360e281cd02dd)) (q (w 0x1cea686c0fd0ed9 0xe5c2404cb5996a 0x240a687c9fb13b6 0x303c2c8853f0356) (w 0x165a607c5050762 0x257c15b4187830e 0x25f64be87389a23 0x7ea689c01719a1))) (q (q (w 0x1d9268ac2650216 0x66c0984d178872 0x346e3578a171a33 0x2fe45828381069d) (w 0x2e40478491143a 0x13cc4e64d1d88d6 0x348621888ec9a3f 0x3082691c19f0261)) (q (w 0x23c2e04c2185c2 0xb7c1964d258102 0x2a43994d2787ba 0x34ae0d1851a9a53) (w 0x29fa5dfc679177d 0x34b640888790946 0xb220bec17d03f5 0x13fc66c4d2f9486))))))) (q (q (q (q (q (q (w 0x1692699c2bf1a63 0x2efa691c9171a46 0xb8416f8c210b82 0x110c13a89e8977f) (w 0x2ec427249e99302 0x34d6439860e9763 0x34de3b2808b0e95 0x1d0a523ca470e65)) (q (w 0xfc269cc75d0116 0x249435c880d1a3a 0x5fc31e4d1d877e 0x18f61b1861082ff) (w 0xefc4e384391241 0x45608a89ba9243 0xf7269dc52309c5 0xf3c41b4b5b96b6))) (q (q (w 0x2eba69ec3bf07ba 0x2c2458a4baf81ea 0x350617286109a7f 0x21e44088a7f197d) (w 0x24c35a85410b82 0x11ac00a89610b46 0xa9449089c71426 0x29fe0768439077e)) (q (w 0x350e2358b231019 0x339e1df8ce71315 0x21e42f689250659 0x1a26a2c6330c72) (w 0x296c25d4069886e 0x351e43d898a94b7 0x1a9a439c87317b1 0x18cc10c46a78a92)))) (q (q (q (w 0x30a661486a29a93 0x352e04580e91a79 0xd3c410859b0b81 0x105c23885e50622) (w 0x302c41b89c513a6 0x166e05483bf01d2 0x274c186843308e5 0xefc0748c0b138a)) (q (w 0x8c4b744338152 0x2a8a011c4c7098a 0x25be2b281e315ce 0x3b453f80ad10d1) (w 0x11ac1df84390106 0xc440968b088107 0xefc5778a75191a 0x10ac21a808f0102))) (q (q (w 0x2b9e21b89d294ff 0x2c2a584c0a91a85 0x4ba6a6c2e506d2 0x2bbc1a486010602) (w 0x124451482d90736 0x21e436a86b307ba 0x4be34d869f1036 0x22dc585810d12c5)) (q (w 0x4bc5ba8be705d2 0xefc604846b086a 0xf62086c4a301e6 0x2dac1ec412f916a) (w 0x22d6019821c8c03 0x2072431c8630189 0x2c524b1cd010612 0x8cc3b4481d903a))))) (q (q (q (q (w 0x2dd6210833e96d7 0x249436a871512f1 0x11c428b83f10d3e 0xbc42654979861a) (w 0x240c46c4d4f8a02 0x354e23189de9aa3 0x2d126aac41d08bd 0x252c69d4d57894e)) (q (w 0x252e2a7856d02de 0x250c36a84d30431 0x145430786a30d3e 0x134e4fd88fb053a) (w 0x19ec1ee81f70975 0x22ca0fbc8791022 0xb432d4d59821e 0x30c40683f508e2))) (q (q (w 0x356e1df85e70d36 0x30a697c2a71a5d 0x21d46114d5d808a 0x139a43ac2a51032) (w 0x18bc0094d5f8a2a 0x217c5c440138caa 0x249430a81fd094a 0x191433d89330daa)) (q (w 0x18e4238846f1152 0x86437686330c6e 0x9a41df855d054a 0x22f419644a583ba) (w 0x1894316881b0bda 0x30a322c819065b 0x2a4322485f8bce 0x7ec25685828c8b)))) (q (q (q (w 0x12b645488290cf6 0x200a685c3871a15 0x254490487390e6 0x2be61df8af89243) (w 0xc244b1802b1395 0x24bc4568b2a92c7 0x206c62c48ad83ba 0x31c2f385e510f2)) (q (w 0x4fc21a810d007e 0x2f5c05383bf1812 0x3cc5b5809108d6 0x4c38b410d930a) (w 0x316608f821a8027 0x28fa6b0c94314d1 0x359610d8d638336 0x129410c84ad0c65))) (q (q (w 0x7742ae8269077e 0xecc17d44a5854a 0x24ec4258b4c895b 0x2d36649848a9097) (w 0x21ee1ed887b0915 0xb2a649c25b1031 0x2a42524abf957e 0x2d5416f832c894b)) (q (w 0x342c1ed4d679032 0x206c45e8b15101a 0x359a685c6250c5a 0x2a40ee8091077e) (w 0x35a611d87329acf 0x1dba6b5cd670ed5 0x9a46b58d6d881e 0x2dac6b4822d0eda)))))) (q (q (q (q (q (w 0x2443224d6f8ef6 0x2a41df8d0a8c8b 0x35c662387749a17 0x10526b9c23b0e71) (w 0x35d61f683d50476 0x1ec42528d0b1031 0x9a46b48091188e 0x12961168d6f16d6)) (q (w 0x342e252813f109d 0x308c10d82731ac5 0x22f423589430d32 0x2a41ed899d0d2e) (w 0x77421b8d0b0122 0x8b425287a90f82 0x1dec6b78b6b077e 0xefc235810c894b))) (q (q (w 0x4360798b6b0122 0x2f92252c2370949 0xc046af46998622 0x334400b83dc97cb) (w 0x342e454887903fe 0x10ac06485f10bed 0x16f4132825d0222 0x7fc1ed80030156)) (q (w 0x22a443c8d0b03fa 0xe1df88ad03ba 0x2cac1ee8d4107b5 0x1972088c8a910f2) (w 0xf741ed83f5002e 0x21e44928b2b03fe 0x86431986391152 0x35622dec1dd077e)))) (q (q (q (w 0x2cc4406465d85d2 0x128c09585669663 0x1ad410b8d15169a 0x21e44a1862f1036) (w 0x159e0ee86970d1a 0x278c2d284d11a45 0x24ac2fd881b1092 0x1a3408789430b6a)) (q (w 0xefc1ee88b30d2e 0x350c05580ad054a 0x159e2b383da9167 0x30a4f1c0f5059d) (w 0x29c2f3869b19ee 0xf6c1748c9c969b 0x352264ec3bf07ba 0x11c423782a50222))) (q (q (w 0x272a088c1dd077e 0x2d5a67bc12d0622 0x141c0b74b5783ba 0x33826a4c5971a83) (w 0xa942de4ce1853e 0xadc68745bd88de 0x4c4454d59889e 0xafc44b855b04b6)) (q (w 0x2d92009c2a503ba 0x2d961418919039a 0x2d9456781cd16c5 0x344c10041cd89fe) (w 0x2d8e45488791196 0x142c1788cd90b1d 0x18f61c3863c96cb 0xb14351862f1031))))) (q (q (q (q (w 0x244605880d1662 0x2dba162c0a903ba 0x7740748b2b0ae2 0x1864132881899b3) (w 0x2bbc14f82a31152 0x11a441389d30bce 0x274a689c0f3163e 0x16f26afc43901d6)) (q (w 0x16f605481118222 0x1b424dec9bd0c65 0x1d146858b030e22 0x2b5c48c8aca8da3) (w 0x342e208877495af 0x358e5b580911ad1 0x1daa6b7c22d0f69 0x246c0094d77845a))) (q (q (w 0x10a42644013839a 0xf741ed82d911fe 0x19e2264c8a910f2 0x115c5654d798b82) (w 0x35dc2de82c49af7 0x358c2bb8b6b1ad2 0x120c6ba45bd894a 0x22ca6bac3270b7a)) (q (w 0x35ca6bec46b05be 0x96c2d94d73845a 0x1c542c98c9d150e 0x15ac31788790d66) (w 0x1a8c34d881b124a 0xc0418b890f06ae 0x13fc28287b315ae 0x26142148bd716ee)))) (q (q (q (w 0x16ce11683bf08d6 0x1ecc0e68b651961 0x1d4c2d98d6f021a 0x24842bb822d0f56) (w 0x35cc07989850852 0x16f423584a51aea 0x4361df8b6b1ac6 0x520e6c23b0e8d)) (q (w 0x32fc56b834d0852 0x170423583010cd6 0x250c38a8d22802b 0x5448786a3124a) (w 0x22cc2df82e50bfe 0x8ec39886d10cba 0x248409f83bf039a 0xa9423582c503ba))) (q (q (w 0x566a180ab015a 0x198c5778567069d 0x16d42e0898f05ca 0x11ac1df865d1166) (w 0x350c05580ad054a 0x24ac1568950839b 0xc319869b0e22 0x4fc1df8979039a)) (q (w 0xa946ba846b1ac6 0x2dac2de8d43015a 0x35d40868015021a 0x358c2528b6b0b7a) (w 0x7dc2ad86008007 0x1ee200ac8791022 0x4366b7822d1922 0x14ac66d8bdf1721)))))))))) (q (q (w 0x301c3da856913f6 0x7362bb87b90f62 0x12546b5825b10b9 0x43411687b90f62) (w 0x7de48c8592821b 0x23ea156c6d310a5 0x7f21a6c4630a2a 0xefc6894567913e)) (q (w 0x16ce05482c50122 0xf6c20c863d1629 0x18e443c892507ba 0x27ec14e8c230c66) (w 0x336423185b30efa 0x35dc6b48091058a 0x15dc5b583bf0006 0x3894a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,761165517469425729),(3,220453289377796),(9,23112548305677102864530788616089720619903014289414),(10,8458391233818422962887848844886069),(12,8412530502476195242009),(14,37887460549781589250162963966414004372),(16,130857387704417),(17,8449626715836416032917),(27,963883583378350217),(28,6494006103054195196039),(32,10330320810210796642311),(41,900803498021822473),(45,1585388571379613728),(52,38388006895679902000422967),(53,12544200348019135275027),(54,130869245464505973024653331),(56,102266796662933),(58,117111814414470),(60,75868175800576053846638739),(65,21103604053777526852960808414801534997),(76,15717068780756244143063044),(77,25389360799403214108672004),(78,1139536064345972893),(87,1992356458997280194564),(88,6287759921559154487898967522721796),(89,6896247072203837765527830072967172),(101,12953534641),(103,562214267069036816479660004715971211501590),(104,96716463925149483609071637),(112,66498484090639526938230929),(124,7121298999746992775313),(129,89464348029149190027550728),(134,344393837821236860218304673704560715800601),(136,172884047377117962490721708410870633250836),(137,6004316231099598000573751083728900),(138,1139536614974136489),(151,267426484283635825972804730948),(153,6004321182859828938078344638955526),(173,1720444882952634419),(177,29319919527907518755242016),(179,4648863265240792809516),(181,1135012671898681500),(182,864795044384989340),(190,11363685274753373192237),(191,32945590042491546430193692),(194,1139531664621707438),(195,1139540462862180517),(206,1396146124410445839),(208,89767428043307229095829545),(210,128452426897000134244352014),(215,8523413684433464918150),(222,1825617434191872281639170223775790),(230,76472749264718430600953910),(231,106115355779217),(243,14757656497436332810258),(249,267426484283635819374929559620),(250,11363649242107861958661),(251,1139548159443583133),(257,18740379517029239962648584),(258,1017933926738911410),(259,762589200042650530362150666244),(265,257519336601526065335468851208),(266,139101979713693),(271,215426352397781691466688806934),(288,1396149423549374502),(294,9298023808193998979227),(296,887308094182588581),(298,124258908332187),(299,4649007398023202455628),(312,11363433064927097757716),(315,20936639163825941913905646681003704324),(316,12987070831177568526368),(317,106115557081245),(318,139101174472878),(319,103915996954781),(323,12581143384562709635110),(326,15385147558010427047996),(327,139102986346669),(331,11806208974137992675345),(332,1071983720075419774),(333,12987070831176427241489),(342,15348186522466875383878),(343,1783478785128718412),(344,140200686117036),(345,106115690905654),(346,1720444882952806462),(347,140200551833772),(348,13208364209916567396390),(350,139650863194294),(351,139105000005852),(354,28412966877254317213392921),(355,140204712665269),(394,29319919473846178935898120),(396,1855536379099578400),(406,93393209305904744159690772),(417,99135643779503741924089881),(422,140204711993439),(423,224306412503116),(432,7449976913),(437,126034501605920164077404172),(440,15973589168),(442,139101979844796),(444,13208364209916566986790),(450,13208337187768711651407),(456,1144044063160664238),(458,1076477972109123718),(470,15101280465),(478,1540278906014556182),(484,59488956659663841706005026728650768388),(486,1126024165952250003),(487,2793753),(496,1396146124611698710),(508,19647258394216945212899336),(510,4612100396326712680473),(511,999917328870719511),(524,1531276106215890964),(525,89464348038143194538647559),(528,3481929),(531,12544222866021097775172),(537,171519428685925465587278320202568968642580),(546,59157704398011392666285937046048768028),(569,4649011904371877331020),(570,1400667318371532822),(572,267426484283635801780595769380),(573,140204712927439),(598,8301989711202689261700),(600,10330361346455935041553),(608,1139536614101786781),(612,8458391262835630947630443682766868),(617,42374274364950730635866068551389863958),(620,108202919607636518030991401),(622,10330505466592283009046),(623,13134568226422339821604),(638,67797849085458154250345060816981925908),(644,130855844028589),(647,139103590695076),(648,38388006873149807557795872),(664,954875284611965093),(678,1927607717301207090),(688,129756332138641),(691,93096623288778781175988244),(696,2531609),(698,4095636594410358423596),(707,114852565098902885036040252),(717,1416237532726673724607980826461720936943091716),(718,1535794549719973938),(728,10330415389651463372805),(729,29319661241965289094422553),(730,216055242866692),(731,1724948484660625468),(732,945824577910268267328631742508),(733,117653516058678),(735,222652312633348),(736,224851335888900),(737,15385147564608570695757),(738,15385147558008749203476),(739,1744982),(740,213858904293420),(741,7379400237759766667285),(742,1581110),(743,89464237222577360865640456),(744,1711436584052031539),(746,19647332235249081641074710),(747,216057927548972),(748,213861052039244),(749,139644487065687),(750,139102180974737),(751,13208337187768711176199),(752,2629943),(753,881516070503235680685217357860),(756,3449113),(758,3514649),(759,3547417),(760,3186971),(761,3514653),(764,1648378493358686257),(766,3252519),(771,3449129),(772,3481897),(774,3547433),(775,12618036865013211799574),(776,37480242601799905253621788),(777,217707194990636),(778,222657145061452),(779,222105241501740),(780,224854020571180),(781,1535760461839237140),(782,158471136067117577456039542788),(785,626473226449374387265144651796),(787,29319919505397767626555414),(788,963880281621405781),(791,3547445),(792,10957937972673969012774),(794,3137847),(797,213856219611140),(799,139105066926284),(800,37478951172067865758367772),(801,98961750958101),(802,30226355606673512196382745),(803,1724914395572043808),(804,881506399244266231986032812052),(810,3547457),(811,28413151353713248679698452),(813,30830929165428868883472390),(814,30528513261087326856183813),(815,3318085),(818,3285319),(819,3318087),(820,140203773345996),(821,30830486416546749686530052),(824,31133566403654604560826376),(825,1481701871268839432),(826,864796144030826669),(828,224307217989731),(829,1878068121400131634),(830,1265540635704983572),(831,1040455773367926881),(832,107598382910851808959569961),(833,126034354072493372836585513),(834,1955584580685928644612),(836,3320778767723590647824),(839,2941225),(840,693303852728554711802288742420),(842,267426484283608800526548410404),(844,31133160660864922755940356),(846,16020111946448387969286152),(848,2109625640725028670359478737354774),(850,762589200042650530363560067078),(851,1950113068638199830),(852,9334903781686459678748),(855,1396163716931960851),(856,115759333124481663594061846),(859,1715907196182986784),(860,3514721),(861,1139548160584810669),(863,59152755433121046056936124568792580132),(864,9408979010356273168566),(865,119998505593084561550655492),(867,465527381693864558343302455483131960115204),(868,3449189),(869,3481957),(874,3481959),(875,108504818881517118028062745),(877,139102919237789),(883,9371972920119111884869),(886,38386863152510234679238678),(887,1860053722890649650),(888,11400574283493642354724),(889,1139540462392541341),(890,990909030103941189),(891,1139540463466283172),(892,1607802660835196936),(893,3136320334185749331972),(894,102762421323924269040902169),(896,314466089897991988692187136032),(897,3579051200253008257049),(899,257520848017045989606123896840),(902,3137877),(903,127008760193063),(974,10330505461644010881029),(995,8117414153834476961820),(1025,12618036868861838114889),(1026,12618036870511105556559),(1027,2892057),(1028,29319919527889374464344072),(1029,1720444885033271358),(1030,1540282755446382614),(1031,1878069770868924493),(1032,3416421),(1033,1265563178176659478),(1034,28412966809682178847457288),(1035,11363577188362718978073),(1036,11363577188362450542617),(1037,3383639),(1038,2109586025132282222282367259844616),(1039,31133308234815862091358230),(1040,3383607),(1041,2547993),(1042,18740379584583234373206036),(1043,25691961310803128658108438),(1044,3416445),(1045,37782916796576829731733536),(1046,38388006945224996063715360),(1047,37783433323428041827393568),(1048,6198808610442332807177),(1049,51510160846302823079829717666335080452),(1050,130857387319462),(1051,10330568524683647590420),(1052,2810137),(1053,1265563178176757782),(1054,13023973324872827199510),(1055,12655038443398636167190),(1056,1540282755446104086),(1057,1396149973036736534),(1058,140204713017564),(1059,1531274456680013844),(1060,3383679),(1061,314474552489432276284576596023),(1062,11363568183911840456729),(1063,4295295000),(1064,1067469668241670228),(1066,98961684234292),(1067,105558754000960),(1068,5637734424),(1069,6443040792),(1070,140204712886460),(1071,1873511190358032392),(1072,2810197),(1073,19647332181193240051105800),(1074,27808430103891370167156756),(1075,1072180899670766655730818007062),(1076,29319919527919614859411478),(1077,3137889),(1078,1724931989905735712),(1079,1544781406935744532),(1080,3121461),(1081,272378244514577835265767391305),(1082,314463067251302467504370524185),(1083,14647097629632178044934),(1084,3416405),(1085,29319919527918515348176916),(1086,29319919527919614859722784),(1087,1126026365982359730),(1088,1391648023146627120),(1089,309521886043794948981476966473),(1090,115465033918161135642271766),(1091,2892085),(1092,140204713017532),(1093,14093884496543291547703),(1094,109953914445833),(1095,1445688469291827220),(1096,160950945671151468505186172948),(1097,98966314745908),(1098,11363577185613537116185),(1099,139103590645948),(1100,139104060145843),(1101,3320765255823988736044),(1102,139104999931965),(1104,314467903397401868480129982505),(1105,27808430103891370167140360),(1106,1139548159443640477),(1107,139105066664108),(1108,3416373),(1109,139101979771037),(1110,29319587441478195374104605),(1111,1535756613347213332),(1112,25692699239112873404039188),(1114,11437301115362016935943),(1115,257522057164249056065618214932),(1116,29319845709414273399390228),(1117,3137857),(1118,3514709),(1119,139102986403949),(1120,3383655),(1121,2941285),(1122,1720444883154198590),(1123,139104999669853),(1124,1139532215585702045),(1125,15384967400829514850324),(1126,1139548159779184797),(1127,115465033918152339079282710),(1128,15237582613719651172374),(1129,864776896871931929),(1130,215421214167891416914290016281),(1131,1860016886029533206),(1132,139105000005820),(1133,38388006895667805359087654),(1134,3624304664),(1135,11437553318590417354790),(1136,38385793119740276106379296),(1137,38388006873149807692054560),(1138,1499188),(1139,257511175429753319072771342344),(1140,1017933926403367090),(1141,1387154318989631508),(1142,4095636601008770613294),(1143,314470321433522053673241813055),(1144,3449175),(1145,3449161),(1146,257520848090832965900827885576),(1147,14905261979072094126109),(1148,257520848090832965900962103304),(1149,140204713033950),(1150,314473646016451012195346997273),(1151,8412616117598292582454),(1152,3320765255821304053764),(1153,139100905971886),(1154,89464237222577360865640473),(1155,37783433305411993916112928),(1156,37783433305410893599178784),(1157,1387141674270367780),(1158,15052948535947314143303),(1159,12618144956902162448454),(1160,12581147876616525348872),(1161,11806488200064608370720),(1162,1139536614974398628),(1163,1396149973036736550),(1164,139100905914525),(1165,139103053660317),(1166,107598235332395619655786537),(1167,38387896215219308503482400),(1168,38386973832974677137858589),(1169,1126024165750956215),(1170,3514711),(1171,2810167),(1172,89464348029142593159110694),(1173,11437553318590417379366),(1174,9371909852130196578344),(1175,12544222866021097578525),(1176,140203706310846),(1177,15385147574503235821645),(1178,810733700538114069),(1179,15973351505),(1180,139104127500494),(1181,1711437685778513980),(1182,107598124629397786098835497),(1183,38387896201692564689485856),(1184,130855374217392),(1185,3547447),(1186,1400652473018236948),(1187,29319919527907518889558048),(1188,37783433354935644885319712),(1189,1139548709937578153),(1190,8412616123095850721344),(1191,125909249663172),(1192,1540282755446382662),(1193,4612235510912603635741),(1194,19647332235247982129479712),(1195,19647332235247982129446932),(1196,123708884181126),(1197,3514697),(1198,100067437764742),(1199,15973613741),(1200,38386973855493775927328800),(1201,2109586025132282213268020843954183),(1202,8523404684932469547160),(1203,140202632265900),(1204,1135037963283595468),(1205,89464347903039054343880729),(1206,37783433354935644281241632),(1207,38387453497858540018556983),(1208,4612100396326377136148),(1209,28412966863738020437475350),(1210,28412966809694825110355993),(1211,1253462),(1212,38387232159450403762200638),(1213,13208364209916567248966),(1214,6715317487940734992405),(1215,12544348967910376710169),(1216,12544348966810663952413),(1217,127008962560166),(1218,29319919527918515347783700),(1219,1761364),(1220,2140029502323630850052),(1221,12544240884268099321929),(1222,1481731012152557588),(1223,218254266122244),(1224,567044848352607465658708041748),(1225,1873515038850056200),(1226,1531274456545517588),(1227,31131795439656287464644612),(1228,1135037963283333292),(1229,1607853794636169276),(1230,3468402264857574031380),(1231,869298093920936096),(1232,886458763716739078921877053478),(1233,37783433354950489835978772),(1234,15200680126069894455316),(1235,114861087508177387602452557),(1236,99135754459968184181399577),(1237,217709342736460),(1238,257520848017045989606124191776),(1239,900799093062967305),(1240,14351814601070975533060),(1241,1878051627853185044),(1242,38387896273767753061204000),(1243,756683907134595081),(1244,29319845686869884097691656),(1245,1139536614974136484),(1246,1400670067352027156),(1247,2810165),(1248,257506036793989633953746812936),(1249,1265559329550417942),(1250,26297272838392927807021076),(1251,106390158035979087915786269),(1252,12987070831177568067609),(1253,26297162157928486757777430),(1254,267426484283635815526437519368),(1255,1540314091997552710),(1256,15975263202941212065817),(1257,27808430166941764950343700),(1258,10330424401798990340103),(1259,89464348038150891455676424),(1260,2629913),(1261,140204713033918),(1262,38387490413869084560539692),(1263,140204511650014),(1264,1396220891536605206),(1265,11806353092076122800145),(1266,31133234447846165530722324),(1267,6715317457704702353462),(1268,37783433354946641343717405),(1269,2109625640725028683870277619466262),(1270,257517220870620737397615394824),(1271,13208332683068834390054),(1272,140203706032305),(1273,130857387729094),(1274,11438129865658947002390),(1275,9298185943824139460677),(1276,3579051193653321211912),(1277,140204712902846),(1278,1787959290313760772),(1279,250081419057316350360830394372),(1280,10330320812410021150725),(1281,130857723044037),(1282,1720444885033402462),(1283,462838519469914276700740816795513250979861),(1284,102762273763482478850613268),(1285,123622995615113317506555912),(1286,1148556458747240655),(1287,140204712829133),(1288,14631403599),(1289,4685909893919564873760),(1290,1067478469435760772),(1291,1396163717401862163),(1292,1396149973036507155),(1293,12987079838376621506589),(1294,12987079838376621940768),(1295,139100838273117),(1296,314466089898014508338383159316),(1297,1396161518378606614),(1298,139102986404027),(1299,108202698242201285109932073),(1300,886471457437845056170932953120),(1301,7424248318089640411994315257593902),(1302,1139532216055480524),(1303,1823973793681547270),(1304,14094708658021262041135),(1305,99135643833552435346219033),(1306,11437229051169969717255),(1307,32946918275626545650696196),(1308,119997324825803115358003204),(1309,12987070831176964505632),(1310,1787975782988161030),(1311,4648867771589669011500),(1312,1711436584052031547),(1313,1720444884831576111),(1314,1148557009106772159),(1315,85772108210197),(1316,4575283472122610548785),(1317,945896811412547758550583722030),(1318,167679415926828),(1319,2361444477154332344336),(1320,1945624866200469566),(1321,255046176864326375480163336233),(1322,25390246441303524251942918),(1323,1139542110049312935),(1324,1396146124343336982),(1325,257522057164280582913217036324),(1326,114859759342597481028755488),(1327,1711436584052072507),(1328,139103053717710),(1329,10330559509787811454981),(1330,841829755485587614731245502468),(1331,1585320401323024416),(1332,11437445232199360462895),(1333,11437445226701466550279),(1334,140203236393136),(1335,13134568226422474448964),(1336,14610258205025279508553),(1337,1639370194458026028),(1338,2515249074903823188992562502352900),(1339,9335043396581295685780),(1340,51509674068472335329081600336944316420),(1341,37480722140567033904218156),(1342,7748194933777994114737284432904236),(1343,1382787776889336107236443380865083897857384469),(1344,13208337187768912502791),(1345,139104999932013),(1346,99135754491495030974652441),(1347,115465402853049207104331808),(1348,11806488233050628382752),(1349,99135754568059523376398344),(1350,108312969494662),(1351,96718677746132252401057824),(1352,10920940888539839766533),(1353,1391629878721429524),(1354,15680200863405396246536),(1355,115465402853036562720612384),(1356,105559626096665),(1357,7221164283057729943153543209590852),(1358,869294795519344656),(1359,1783486482179801134),(1360,14093884496543492988990),(1361,1720444884026376251),(1362,96718677692073663508422681),(1363,140204712566957),(1364,4021840617514677665836),(1365,4021840617514879008812),(1366,14020462341507165143132),(1367,32946549363266367393218604),(1368,1148557009240957109),(1369,1819489987478298665),(1370,127008761110703),(1371,12544348975607361216585),(1372,257511175503540295367743766536),(1373,12544240884268098854917),(1374,19647332235236435579551764),(1375,19647332235236435579535368),(1376,19647184611749197334495236),(1377,4686022490505305563183),(1378,13208332683068297371689),(1379,15237433991081509568534),(1380,1720506457818873950),(1381,1139537714083315900),(1382,131407143452876),(1383,139103590383803),(1384,140203706343650),(1385,14020088513050138124341),(1386,255041945254959775914255392788),(1387,9335092953770523697309),(1388,1139548157161939118),(1389,1482806),(1390,38388006895683750760775712),(1391,140203236507745),(1392,2941239),(1393,1824027674583752780),(1394,1783495277937418316),(1395,309514329408786528776199782420),(1396,139103590645979),(1397,14020088505352483135548),(1398,140203236270257),(1399,1837521980522930254),(1400,1540298698834763798),(1401,139102986404013),(1402,30225949719762040749342724),(1403,125909249466541),(1404,31133566520768538924982345),(1405,129757876101284),(1406,129757876101316),(1407,118208774864936),(1408,1040457421293019271),(1409,130857387728993),(1410,1842020078028251140),(1411,6936816844380297962602180143947780),(1412,38386973832974677137874969),(1413,267426484283635822124312592404),(1414,1139548160517382318),(1415,12544240884268099248148),(1416,29319919527921814218211350),(1417,4612122917624860639254),(1418,12617964804669589348377),(1419,1126026915805282482),(1420,1387141674270367764),(1421,18135842874288826065534996),(1422,3579051193653321211926),(1423,10330613566177009647636),(1424,12544222866020157857817),(1425,103670074941846170930438166),(1426,1535760461839351828),(1427,1071983720075485385),(1428,140202833731774),(1429,11363577191111095369757),(1430,1139540462862344349),(1431,1148557008569901229),(1432,28412966877252667945926678),(1433,257522057164172478927826354196),(1434,26297272838392927807053849),(1435,36875853429412795251048468),(1436,1950094376806252576),(1437,11843246591219194896409),(1438,14093884498192558989367),(1439,15385134050509878386741),(1440,1950087779065298964),(1441,93091900179186579986096153),(1442,17114652898),(1443,1062975421308969141),(1444,9335178530961617600693),(1445,10330505461644010897425),(1446,15348082927575582801927),(1447,8818611126460476784800),(1448,1071986467646464175),(1449,127008962543780),(1450,25692699239116721896177684),(1451,11437553318590417379350),(1452,38387453493361538668937248),(1453,25692699239097478362071048),(1454,1139536614907093149),(1455,1148557008569802909),(1456,140201625723056),(1457,69288037731723697356571476103392280582),(1459,11806353092076257116189),(1460,140204712960220),(1461,1384500),(1462,126035018141776923609833493),(1463,84628017489329076144701465),(1464,995412079304810661),(1465,51509674085803495879067913687473897476),(1466,15680200880999730036744),(1467,9335115477817450897565),(1468,59489605699247644798192750719882567717),(1469,1837528577726980174),(1470,140203236311206),(1471,237713202851765106099821666348),(1472,71335072983966311997833381),(1473,1139536614571540648),(1474,38388006954232195318456352),(1475,83569393803297),(1476,1842018980395655174),(1477,15385147560759206117436),(1478,1148557009173799084),(1479,15237433991081979469849),(1480,1139548159443722414),(1481,14020088513049064284205),(1482,15385147558008279416877),(1483,12027736547755672788998),(1484,945889557857517472536567668758),(1485,37783433305411992103944221),(1486,107598235323386772274618404),(1487,10330361346455935025169),(1488,140204712763580),(1489,1139536614974202029),(1490,140204712976574),(1491,139103590547632),(1492,14093884498193632993367),(1493,12544348973408069525524),(1494,8744788131814651240580),(1495,12986944727637813633041),(1496,8523413693230765883526),(1497,139102985756733),(1498,1139548159779242141),(1499,1062976521022185685),(1500,1130524467044843668),(1501,2941237),(1502,1148557006153957565),(1503,567612091587574696761397413998729885794310),(1504,307037240588872628475169177628),(1505,7748752081750438496603893685411872),(1506,1391662868097286164),(1507,4612122914324513988628),(1508,1148557008704037036),(1509,1148557009107083447),(1510,139101979811997),(1511,71335072983983906331623621),(1512,29319882602901320300142598),(1513,56494238584414953737772551930726752262),(1514,12618036865012607426579),(1515,28412966877236173258014740),(1516,108202919607636520111628361),(1517,10330568524683177787400),(1518,1148557008368713906),(1519,139103322218702),(1520,17114833121),(1521,12617996332616565071891),(1522,127004733988935),(1523,465523393665058907057361380230751223595012),(1524,139652338819167),(1525,1148544911861473446),(1526,26296165952668867930267652),(1527,1013431975707672733),(1528,1032535084037082625523725967380),(1529,1720444884026613847),(1530,38386900045993434027507756),(1531,1022438075987951764),(1532,1585320401457225760),(1533,240187571441019956135555612716),(1534,5772050456),(1535,210469454010749894714980565017),(1536,30829305680793252013326340),(1537,8412679160296561352741),(1538,7383678546517717019819654160678953),(1540,29319808824936074953621524),(1541,28412966877248818111520788),(1542,28412966877248818111553561),(1543,1139548158437171381),(1544,122113313990051685577596960),(1545,99135754568063921825587268),(1546,76473265962750964663812252),(1547,11363649242107862130708),(1548,93092896375423604449542164),(1549,139104060407987),(1550,954848886466486293),(1551,8781690619463803961513),(1552,27203967239142594794635270),(1553,11437373172956055117849),(1554,11437445230550093045801),(1555,10330559516384411435016),(1556,1544748417559986184),(1557,38387195256937462955900969),(1558,15237433991081509568537),(1559,103367843486942513972305945),(1560,846811137941312940441556729943),(1561,954875284611965077),(1562,129757741858853),(1563,103374594950219900188172295),(1564,8707894651362471149736),(1565,12617996332616565317651),(1566,130857723240593),(1567,38386973832966430800666646),(1568,846844681832268996679970267158),(1569,1842007985816510510),(1570,124826276812127629019258942),(1571,4612122914324849532953),(1572,2109610781212689651809977171755033),(1573,881444743842984925567394422825),(1574,824256599484260375),(1575,11806353092076257017881),(1576,1711436585126027349),(1577,89464347903039054343864345),(1578,272378244514577812723161440294),(1579,27204041057644087159070738),(1580,1396207697397170198),(1581,162179173105668),(1582,59485062437019034444325738196334854148),(1583,1531274456680013892),(1584,15384967400829514850329),(1585,38388006882169101775986713),(1586,11363649245956354228265),(1587,12544240880419607224340),(1588,17531453733450004876681220),(1589,10330424396850718212115),(1590,1387177408666705956),(1591,1396149973305188390),(1592,14093884496543895789647),(1593,12618144960200965808201),(1594,107598235323386772274356229),(1595,871608923411475771952847912968),(1596,143617668984422448746939432964),(1597,12986944723789992796192),(1598,162181857787948),(1599,30829748429675369062522886),(1600,1819524072808636460),(1601,139105000063069),(1602,58488607987598038720321357927275659296),(1603,14647106637931078631428),(1604,6491138615640223706682639711019045),(1605,10330568516986596392967),(1606,1012738319093439253095324467204),(1607,115465033918169381509677135),(1609,11364045576467592421401),(1610,14020088513049668362285),(1611,51509674147710170283055637128829517828),(1612,1860056473280561246),(1613,123709890871453),(1614,6896269358449164832930028966830100),(1615,846840451219166216171825692679),(1616,1720513054888542302),(1617,14093884496544365289527),(1618,9335083946570127753244),(1619,15053115173532311601228),(1620,11363649248705133256724),(1621,8194826378765763946828538405265416),(1622,1819484489450373164),(1623,76471199486013560220024884),(1625,15237452002731642806327),(1626,5608377720134768689176),(1627,1040455772025577607),(1628,7951437456570546440298380358909958),(1629,11363487112520941248532),(1630,1837538475210555468),(1631,123324527485173324740878398),(1632,89464532510089730620424200),(1633,12986944728737727963168),(1634,140203236565190),(1635,1783494178157273166),(1636,9335079443514820132892),(1637,9335047906772287815708),(1638,140204712976447),(1639,1992356458997481521156),(1640,6896266878942124277306173086023684),(1641,940944446718610369150523506732),(1642,140203236565158),(1643,99135754523020228232028167),(1644,26297272815874931079487513),(1646,1139534415615606988),(1647,60819442677358917841001258359103873065),(1648,1819489987813892140),(1649,140203706310878),(1650,13960085615),(1651,31133566511758590756855830),(1652,98966247743509),(1653,1148548212476879039),(1654,140202632208556),(1655,13134568226422474448932),(1656,6715299436706505596949),(1657,7261830578286269596025549368918039),(1658,14020088505352482988085),(1659,31133049957870936080433159),(1660,114859316620739711664037924),(1661,1819489987679658030),(1662,6198808639032118452264),(1663,8264952076524132671509),(1664,12617964804669790674951),(1665,13134550211474074664996),(1666,810733705034899477),(1667,8412399899736201928725),(1668,8412526029114077519893),(1669,1253472),(1670,123705863938112),(1671,9408979011457529856190),(1672,1148548760823390391),(1674,11363649248705133297709),(1675,9371648620262064889941),(1676,10847144917140509089798),(1677,767611684168205080125381959686),(1678,1062190940680720776838831611925),(1679,586815014419263926450411569160),(1680,309518561276394047220952432686),(1682,1842018978516606982),(1683,56831393532343114407287293854401871892),(1684,83568722632727),(1685,1648378493358686271),(1686,126034354081518715711144013),(1687,115464222261428487545389103),(1688,139105067114692),(1689,139103590645956),(1690,13245226163519336554518),(1691,9371648634557662142485),(1692,8264843990133075779605),(1693,127008761045158),(1694,26297272829385728552280084),(1695,2109625644049759195788039638269977),(1696,139104127238318),(1697,38386973832974677137874966),(1698,93997672215712058747043860),(1699,13023856230184547663945),(1700,1139531664621781166),(1701,26297272829391227653955609),(1702,257522057164285086512844480532),(1703,125907840344228),(1704,1139548160047620270),(1705,140204511649887),(1706,8265145769249046364316),(1707,17114652901),(1708,631425892858771323693408026781),(1709,566250962119903323819352311819516678160404),(1710,10330505457795518857223),(1711,29319587441458402151284756),(1712,15975344274331910160431),(1714,6287858957367055425590093871939606),(1715,26297272851906477011935257),(1716,1384472),(1718,1843272),(1720,8264704341708907126809),(1721,11341840408),(1723,1384502),(1724,3763586205426519162884),(1725,9335092956519302922397),(1726,172880225866892682815704582640037576114196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755824,get4 s2755824 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755824 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5625182df0029 0x5ec2c989dd1941 0x1c5440c889504b6 0x10d435189250c5e) (w 0xfcc15484290856 0xefc2358b31133a 0x324a0bdc1dd0122 0x10a435185930c5e)) (q (w 0x2441df899d07e6 0x308c24389bc894b 0x118c2d6829d104e 0x2441df8569094a) (w 0x16f65648020890f 0x24942a7855b0e2a 0x18f611b876c8c03 0x24545d8800905f5))) (q (q (w 0x86c07f811f16a6 0x23041e446d1912a 0x2ccc31282e9104f 0x41c25181a103fe) (w 0x414419485383ba 0x227e0568cf69067 0x22c22b3c56713c9 0x20ca459c10705be)) (q (w 0x1a5c34689431966 0x169c090851a937b 0x18cc3888563042e 0x2bbc1ec8bbf1842) (w 0x22bc1ed451b8dd6 0x4146bc89bc915f 0x1a5c31781fd03fe 0x104c3b749bd83ba)))) (q (q (q (w 0x2d9611c87329593 0x2ec609283091395 0x14be0b7852f06ad 0x2efe1c9838d093d) (w 0x1db2603c54f11b1 0x351c2454b6596ca 0x1b1430688269923 0x128c08384b90d9e)) (q (w 0xac4687482783ba 0x15a45da8745165e 0x324e145885d089e 0x2362650c28b10b9) (w 0x30640fe874504b6 0x30660ee85690c5e 0x2174168c2d11779 0x306434b83db0852))) (q (q (w 0x2ef61df822b0e72 0x15a42d5839713f5 0xe561ca81ae9833 0x2032258c0f10961) (w 0x11ac05484a50c02 0x9440e8853e8c03 0x129c26184c5068e 0x18043b5425189fe)) (q (w 0x8c41158b650ed2 0x50c257878c8c03 0x21e4061889507ba 0x24942a685ef0c5e) (w 0x25cc2ad86a30d36 0x2a40ee84a5101a 0xb5a257c091077e 0x1d84396828b039e))))) (q (q (q (q (w 0x3c40bd856d053a 0x12943768d5f01ce 0x11ac1df80a91816 0x3c45cf417b8122) (w 0x10541db853e839f 0x33444308be6894b 0x30244c28a63086a 0x1daa2a6c091077e)) (q (w 0x8ac5b2860102f6 0x75c1db8ce482f7 0x1e64258871f09aa 0x25cc40f85e50a92) (w 0x1dfc0548127158e 0x2a4406869f0daa 0xefc11887a30f2a 0x18040bd822b08d6))) (q (q (w 0x1ec2300cb650c7a 0x7c42078251095e 0x1cb62a488b68ddb 0x1eac08387a39166) (w 0x12bc430c7b311fe 0x14c25cfc091077e 0x2e0c57e84c508a6 0x2e7c5f3c4a709fe)) (q (w 0xfb41ea86ed082a 0xf72376c1f1016e 0x22a445e8d5b05ca 0x41c5cfc8950c5a) (w 0x9443d887ef0152 0x7c41df8327081e 0x2252128c4cd0122 0x18cc6a288a9020e)))) (q (q (q (w 0x2440548c231963 0x41c4598b9e9967 0x7740548091077e 0x179430c80ce9167) (w 0x15444a80c30202 0x22cc3e88d45065a 0x77465982a90556 0x11bc04883bf0152)) (q (w 0x2f9c04883bf10c2 0x1bb42378251082a 0x7c405b83ed07aa 0x42c63e4251899a) (w 0x225415482ab0262 0x250c3178c230436 0xb7c1ee89630d2e 0x7740548091077e))) (q (q (w 0x13fc61a88948ddb 0x1e34430c32d094e 0x103c05487850dda 0x244128878b0f02) (w 0x50c0614251899a 0x25cc35188950bde 0x2a40ee880d065a 0x2032376c091077e)) (q (w 0x47c4c149639852 0x33c2f24b9f8602 0x4040a186190186 0xaa4155821b112a) (w 0x7746598d45065a 0x33e04883bf0152 0x1e8e08382df0f45 0x1bb2128c22b04a1)))))) (q (q (q (q (q (w 0x1fc442980cf819e 0x94420780910f62 0x1eac42987d28ddb 0x132434d4c358f46) (w 0xc1c04883bf07e2 0x30a430744c98f56 0x132606784c89853 0x31f6238846f1841)) (q (w 0x29c05189ed0992 0x1eac18380551852 0x1bb461a80cf0f6a 0x1d9c1288091077e) (w 0x267c69d42518456 0x1bb611887688993 0x2d9431e860104a2 0x22f45048b6e84a3))) (q (q (w 0x41c44a862d0bda 0x2a425784870ff6 0x1922300c091077e 0x1a5c349862f0d96) (w 0x10a4354885c933f 0x13cc4cf892f07b6 0x1ecc2b481070c46 0xefc300822b0f72)) (q (w 0x18f45b2809104a2 0x4840808a3e933f 0x86432288951413 0x7746a2832d0436) (w 0xd5a51fc0910152 0x164c5d08c29883a 0x1a9266dc569186b 0x1a5c317827184e2)))) (q (q (q (w 0x357c4978193014e 0x336c12d86a904fa 0x2cbc15889fb1832 0x28fc04883bf0f72) (w 0x267c1158b2f8956 0x121a4cfcb6504a2 0x8ac3c044878152 0x18f44cf8793090e)) (q (w 0x267e376825116ca 0x28fa142c2850ed1 0x1f5a300c6010956 0x1fd43fd87a3081e) (w 0xefc257846313f6 0x282410d44af8122 0x19141968d45112a 0x32cc14e84af0956))) (q (q (w 0x267c12880a903ba 0x173431e8b650122 0x12be11887a684a3 0x12be25782c70ed1) (w 0x1bb24cfc4631819 0x8ac3ca425184a2 0x32c410d4a098462 0x1d9a51fc0a903ba)) (q (w 0x1922128c63d04a2 0x165c317881109e6 0xfcc21486a30d36 0x1db231ec3bf133a) (w 0x17c4064425184a2 0x1b432c81fd0486 0xf7466882ed03c2 0x154024804310f2))))) (q (q (q (q (w 0x10d421586a30d36 0x26741f98963065a 0x1b6048846b077e 0xa4c064c5271719) (w 0x18bc10042439232 0x18f4406825b0d46 0x2ecc32445f1820e 0x24451f463d8402)) (q (w 0x2c2e16f8b0a947f 0xd225d9c52109cd 0x3036004803505fe 0x1da2419c83303fd) (w 0x2d820bdc23102f6 0x13b448d874715da 0x34141458c9310ba 0x1cd465a874b177a))) (q (q (w 0x2ef6128857707da 0x41c3118a451749 0x1ee43da87b30ad2 0x8ac1df8601165e) (w 0x10540bd8bbd0122 0x8e424183ed07aa 0x1e4a649c231046e 0x1eca243c781090e)) (q (w 0x18045978c9309da 0x5ec5de822b090e 0x120c1f683d5082a 0x94411882370472) (w 0x5ee3b682310ed2 0x21e444a84b307b9 0x2034351869b0c5e 0x121e04883bf0152)))) (q (q (q (w 0xc9c2788be70e89 0x216c3a1884f0e8e 0x121c23788b28967 0x1ec420787aa890f) (w 0x121e27884870c03 0x206c06183331629 0xf7434b868d0bde 0x103c054878505be)) (q (w 0x244243878b0f02 0x103c5f34487877e 0x33c3d887b50f66 0x2182459c48707aa) (w 0x1e3c3c0878d0152 0x1bb404884871166 0x8dc11883d50966 0x9440bd822b0472))) (q (q (w 0x216c277884e890f 0x1e2c2078784909f 0x1e62430c4ed09d6 0x1804067879f081e) (w 0x133c59f40cf89de 0x159c10d869b0ab6 0x1e146a2832d0c1e 0x103c04881dd0152)) (q (w 0x33c3c5877f0f02 0xefc243884f10c2 0x5ec11582370462 0x15c406140cf84a2) (w 0x41c0a48895090f 0x2a42578091147e 0x5ec11584f10c02 0x2252257c0cf04a2))))))) (q (q (q (q (q (q (w 0x2a451f832d028a 0x12bc2e681458122 0x8dc11c84b30ece 0xf54128817b0462) (w 0x1802257c2310ed2 0x1d9c2778caf028a 0x33c257884f10c2 0x15dc11882370456)) (q (w 0x1b42067c25102f6 0xfb41ea8d45065a 0x5160ee8091094e 0x1d9a067c0cf0ed9) (w 0x148429e417b846e 0x25c5e281f484a3 0x2b40928972895f 0xba439684ae8967))) (q (q (w 0x291429c44af812e 0x133e576851f174a 0xbc41ab83ab0a7d 0x153c261856b0196) (w 0x32e27f88d9159e 0xf22368c52d13b5 0x204430486d518ea 0x41c25186330c6e)) (q (w 0x287c324484f83ba 0x22a443c881107b6 0xa2415886d090c3 0x2184156427d84fa) (w 0x1a5c433868c855b 0x41c31146d187b6 0x22ce054876a90cf 0x802322c6450f41)))) (q (q (q (w 0x13c43d14a1f8ae2 0x291618b8bb2947f 0x8f2128c3ab04a1 0x2f2c4444b2f8826) (w 0x2ece2098732967f 0x5ba5dec44f0b25 0x153c2b680210a46 0x190c4c24bc58a0e)) (q (w 0xefc5e285930852 0x26d2321c0cf01e6 0x153c2ad80210a2a 0x190c2cb85910852) (w 0x190e067846b01e6 0x1df25e5c40f0eea 0x2f9e2278acd171a 0x99c5f38bc90ec9))) (q (q (w 0xf6c34b862f0402 0x33c1df81070122 0x2f243d34be78852 0x14145e2859317ce) (w 0x73c3974be78a0e 0x5bc1d885ef0bba 0xf6c2918acd0d2e 0x15ac2b680910042)) (q (w 0x16443d384290a9e 0xefc5f388890b2e 0x2f9c59f87f497cf 0x33c160840f165e) (w 0x21725e5cbb31796 0x2f9e2b489df092a 0x332c1ed82670c35 0x2ad46a4461b8852))))) (q (q (q (q (w 0x324e2c9854f0ada 0x1fea5e5cbcb0edd 0x1d143f78643167e 0x2f2c209840f165e) (w 0x1df2321c0cf0582 0x15ac4334b3f9792 0xec428f8acd0f4e 0x60c49a853f0a72)) (q (w 0xefc59f85070526 0x243c6618c9c8763 0x18b440d88bd0d72 0x2441008bd70c4a) (w 0x219e23583bf020e 0x96c06780f30ed2 0xec620783b10eea 0x257c112834516f9))) (q (q (w 0x147c5d28b8d126b 0x19544f18718967f 0x14f435181b50396 0x139c1808345121e) (w 0x1cc448c85230272 0x1cdc59f874b1242 0x104c59783b110b6 0x96c06782c1077e)) (q (w 0xec60798866868b 0x219e28381830a71 0x1dbc32183450eed 0x190e2908b26868b) (w 0xd3c1d384650919 0x2014582868b15de 0xba417281cf0182 0x22dc2f3869b0d6a)))) (q (q (q (w 0x41c27684a310c2 0x1fec3ff809101e6 0x123606783bf0e96 0x141c2b48d590b25) (w 0x8842ac49e39112 0x117c20e841f13f6 0x15a42c989e31742 0xfb41ea822f091a)) (q (w 0x209a110c4830952 0x104c2464b27895e 0x13b4593448d8fae 0x1f443e987ab020e) (w 0x8f427984290826 0x12342b488890b26 0x33c16083bf0442 0x123620787f48443))) (q (q (w 0x103c3f84b278fae 0x192430d84ed167f 0x18bc3658777020e 0x10a41ed86970d26) (w 0x15a4444859309e6 0xefc42d8091164e 0x8861a28221019e 0xadc22f841d13f5)) (q (w 0x103c283823d13c6 0x22245d085931126 0x8843cc87a70ad2 0x33c16083ed07aa) (w 0x24407989848443 0x203466783da9127 0x183440d88bd193e 0x224c36786c50d9a)))))) (q (q (q (q (q (w 0x1c624f1c3bf08d6 0x26d40b780f503a6 0x156c2b685150a52 0x13cc2c885370a7e) (w 0xeac25789e30972 0x246c27684a3020e 0x224c3a387450e62 0x248423583bf0852)) (q (w 0xc3415641d3819e 0x1de444d84ed13ba 0x302421a816f0326 0x3cc449826504ba) (w 0x11ac1df80910762 0x13442cf42ad819e 0x206c4248479121e 0x12e429e86c5036a))) (q (q (w 0x128c0b783ab0a52 0xab43a3835709da 0x1ddc23583bf020e 0x14142ad856b0ada) (w 0x165c2c984f30a0e 0xf54241841503a6 0x74e117820f07da 0x18bc3658c8d09f9)) (q (w 0x22bc34b869303c2 0x22dc17282e907b6 0x2441df81070946 0x32ec34242ad89da) (w 0x1b140c9862f0dde 0x15b425c816f0d9e 0x11e627985070ab6 0xab421485970b26)))) (q (q (q (w 0x22dc34d8b4d05d2 0x41c27684a310c2 0x15dc1df87ef0fe2 0x11e2257c091019e) (w 0x165c2c98b4d05d2 0x128c30d8861116e 0x1f443e9810709da 0x216c04884af081e)) (q (w 0xd1406783bf03a6 0x213c61241d38442 0x2cba23cc2a509da 0x1eaa257c0cf0582) (w 0x11e63e887d308f2 0x13463f88bb50ec1 0x33c0e984af08f1 0x32fa0e9c221068a))) (q (q (w 0x16fc30688491956 0x2040538b050176 0xba417286bd0d66 0x123c4c2886912c2) (w 0x164c2798429025e 0x3cc23583bf0b22 0x91c0f34221819e 0x19ec4248007197e)) (q (w 0x23c0538b051a5a 0x258435a86b30102 0xefc247898510d2 0x1da2003c46b0946) (w 0xa4c6ac41d383a6 0x188c0488d050e96 0x79e1df83ed0b1a 0x246445e892f0ec1))))) (q (q (q (q (w 0x2e3410085270c5a 0x96c3a387ff0122 0x1d2c0648918848f 0x18bc10080911a0a) (w 0x13b425184b90d9e 0x96c2798507048e 0x79c2c740c9820e 0x201464e80c083cf)) (q (w 0x18b440d85ed117a 0x24407982010c4a 0x79c2b487ff0e96 0x96c1df81070192) (w 0x8bc3bb8483019e 0x91e2768cee8193 0x91a23ccb3f0fa5 0x188c31584f30d96))) (q (q (w 0x1fba257c1070402 0x24423c84af17c2 0x324593885b0ad2 0x74c12d8345077e) (w 0x13f629485368193 0xec42c6c22f0e65 0x15321d8c0cf04b6 0x29c0518b630bce)) (q (w 0x1d14684806d01e6 0x24841d887f7045e 0x33c12d83bf08d6 0x89c14e889080db) (w 0x11142f8809f017a 0x5c408f8295019a 0x2acc602815902a6 0x32342df86ad0dc2)))) (q (q (q (w 0x2d340f081df055a 0x2cdc40d86090d96 0x189431588a905d2 0x22dc2a9855b0ada) (w 0x13b425184af0402 0xb042bb83bf020e 0x2f604880cf04b6 0x2f43e8840f0fdd)) (q (w 0x324036885b08f2 0x8f2036c1d3068a 0x33c16080bd9592 0x22ec0ad406d80da) (w 0xa9447082cb0193 0x1b6036876882a7 0xadc2928c290b59 0x164c2838505171a))) (q (q (w 0x14fa0e9c5691112 0x13141a382ad8302 0x129c57e83459872 0xf5420a87790763) (w 0x35b411784ff07da 0x2bf41d88bce888b 0x177461c43b1894e 0x1644397854f076e)) (q (w 0x14da23cc4ff1112 0x132c26a83470a2a 0x3fc0a1814d0a92 0x96c2c581e703fa) (w 0x3cc0e780c708f2 0x18bc2f780cf09fe 0xf6c34688c10d2e 0x10545c18429077e)))))))) (q (q (q (q (q (q (q (w 0x8bc1f683d50906 0x60c15b89fa83cf 0xd1c22f853f083a 0x188c07f84cb1a9e) (w 0x1d2c2b488890486 0x2e0c27f83bf03ce 0xfb41ea8483082a 0x2e1c24741e7845e)) (q (w 0x8bc06781e708d6 0xefc1ed88790d6a 0x1dd20f3cb830852 0xd1426143479ada) (w 0x11140f38346868b 0x14a448c41e780da 0xeac2a7853711b2 0x341439e891b068a))) (q (q (w 0x13fc11781e70122 0xb0405e806d1706 0x1312036c769019e 0x131205ecc39055a) (w 0xd5a0f3cc390302 0x113c2ca42ad89fa 0x326434644458ad6 0x47c5f244798a2a)) (q (w 0x1b60368766895f 0x281a27ec22f0829 0xc1c366866f117a 0x1ffc3738c4b002a) (w 0x5619383bf0ff6 0x13f22a6c1070d29 0x1b419383ed07aa 0x28fc3bb45958906)))) (q (q (q (w 0x13c42a645f1877e 0x13cc5e288c70a9b 0x15ac455867e8c37 0x22242c887650a9e) (w 0x2541df87770c36 0x10a442e46858be2 0xefc278854d002a 0x1a562f884f30eee)) (q (w 0x22243fd84f10029 0x562f886850d2a 0x18bc52d854903f5 0x2f4c2e0869715de) (w 0x1a0c3378c1319ae 0xefc278810705be 0x1ddc342c085012e 0x542f8c5f104b6))) (q (q (w 0x262c23c8020802b 0x1644214854f0ab6 0x16e223cc61b0b2e 0x256c2ad88031826) (w 0x1b342c9881b1092 0x153425f84290d8a 0x13c4067846b077e 0x222a2a6c2df020e)) (q (w 0x262c3da868d1092 0x1644214855b15f2 0x11e42a684f30b2e 0x13c43d1868504ca) (w 0x11e6067846b077e 0x15361df89bd108d 0x237c2d281210d8d 0x1a344a1881b1092))))) (q (q (q (q (w 0x25c5c4851b0d2e 0x113c1ab837f0a9a 0x13345e285930852 0x11ac0ee84b3054a) (w 0x24843af88ab077e 0x12ce0678d430156 0x19fa28dc3071141 0x12cc2c884450a9e)) (q (w 0x1d7c455851b0fee 0x5449084790f66 0x7ca00ac5f1019e 0x2df41cd84f30602) (w 0x6a40d6853d0a72 0x1284433824902de 0x7ce5a2851f174a 0x1b42ca80150ed1))) (q (q (w 0x15b455a816e802b 0x2442c644458a9e 0x1ddc1df84f10f46 0x1044160823c88f3) (w 0x5423c8775019e 0x14c200ac76900da 0x153c26184c506ea 0x2ba23cc4ff11b2)) (q (w 0xb640f081dd19ae 0x18bc21084cb03fa 0x1a5c34980ff020a 0xefc1ed862313ca) (w 0xe3c29b44b389de 0x113c360852706ae 0x1d4c48c828308ba 0x7ea298c4ff0f72)))) (q (q (q (w 0x128407f84d71776 0x337a2a6c4c30996 0x250c40d88c1100a 0xb641ec86970d1a) (w 0x227c5c486eb0a9a 0xefc29881dd024e 0x10a427f80cf0582 0x1daa298c09504b6)) (q (w 0xc1c25985310a36 0x105405b877909de 0x33c1f6848309fa 0x162c12d842909fe) (w 0x12ce1ea832708f2 0x6c1ab839900c9 0x3fc26582fb003e 0x14fc311818303b2))) (q (q (w 0x126c682816d0a6e 0x114c22484570932 0xefc1f684fd045e 0x162c27f80cf0582) (w 0x6e5c183d508f2 0x12cc00d8d0b0479 0x2e0c1d880cf0582 0x1da41ea832709fe)) (q (w 0x563b3806d002a 0x1f5c00dc4130e95 0x153c2ad85bc80cb 0x766276885280db) (w 0x7ea1ccc22509cd 0x12ce12d84f30de2 0x146e02780ef1381 0x30d2298c0f31815)))))) (q (q (q (q (q (w 0xa7412d89fb1832 0x3cc2b48c4f059e 0x162e02180c48a9b 0xc5607980550629) (w 0x22722cac2490529 0x61c4dd45bd8ab6 0x4040fd41878a1a 0x32606489568a1b)) (q (w 0x1de03b842307a5 0x108e0f5892304b2 0x24722f8c0ad1761 0x5e453d461b89da) (w 0x19fe2788c4a8c47 0x2682342ccaf0f49 0x13b460246958256 0x1bc62768c548d5b))) (q (q (w 0x209a002c0051a35 0xaa44b7472f89da 0x1e962758b788f47 0x9da1e4c1070791) (w 0x2b1464b4277847e 0x276260809c904f 0x294a260c4eb17b1 0x8a400a484f85be)) (q (w 0x216e21489d290a7 0x1fd418b80f31596 0x1b6c20783570152 0x33c1df821500ca) (w 0x357c3b282910fae 0x1fd411a874b0152 0xefc3dc87d7081e 0x2186606895c80cb)))) (q (q (q (w 0xeac18b8b61148a 0x15a44ef84150902 0x2ed436d88919742 0x15a41f683d50522) (w 0x10744484893846a 0x22462b489df0b26 0x6b40d4894116f9 0x2e9420a88911206)) (q (w 0xf54448c2350a3e 0x3a44cf489d87da 0x1d5c3d5873d13be 0x8d4449889d081e) (w 0x1960328569019e 0x196c33582e71a79 0x6bc08f80270d5e 0x179418088211306))) (q (q (w 0x20dc4e2846908ca 0x1fd43a580f30a62 0x1ee43eb840f046a 0x19425384cd019e) (w 0x19603284a7168a 0x2f6a173c85b1721 0x8d43a546af80aa 0x1a5c2f786af10b7)) (q (w 0xc9c1df86e707ba 0x11e2449c7b900ca 0xc044c184e114ae 0x1abc2f2881b162a) (w 0x224c42d84a7064e 0x1941df83d50f72 0x22761ea84149127 0x7cc66d48af87da))))) (q (q (q (q (w 0x23fc0e684f108f6 0x120c19384cd0f66 0x2a46a98962839b 0x2f9a463c56900aa) (w 0x1d1416f84f103e6 0xc9c45781cd118e 0x1944498d57046a 0x118c5c78734839b)) (q (w 0x2e944ef8235053a 0x319c34681f38ad2 0x2e8466e4893877e 0x14b420a890310ba) (w 0x129c56882350a56 0x1e043c988930f1a 0x214c0328327039a 0x19600a83ed07aa))) (q (q (w 0x230418882e9104d 0x271469e8d2d1042 0x3cc23285e70bca 0x13b41df8531163e) (w 0x6c0678b270152 0x32920e6c7d70ff6 0x3cc4e98d5f0852 0x33c1df80a9091a)) (q (w 0x1f5c00d81cd0fae 0x6c56a885a8037 0xefc3ff87930f72 0x27ec0d982e68037) (w 0x14c4079846311f6 0x15a406783bf0fe2 0x20844f041cd8152 0x2c7c23185e513f6)))) (q (q (q (w 0xb9e05480cf0a62 0xefc32b834d0da1 0x1d721a6c1270152 0x10a46a688a50866) (w 0xefc25184ed069a 0x49c1738569019e 0x23ec2938d50869b 0x10ce2b4865708c6)) (q (w 0x3a460584630d81 0x164c45282810eba 0xd343f784330852 0xb040e6812705ce) (w 0x1dac5f08569019e 0x214c00d87670e66 0x5411a801500ca 0xefc1438c668037))) (q (q (w 0x73611a873280cb 0x942143c4ff1691 0xeac18b8a4510c2 0xb9e36d821506ae) (w 0x11bc41088b50cb5 0x302c1c382e50bca 0x3a459a8d4b106e 0x1d7218bc0a9054a)) (q (w 0xf543f7831705ce 0x2a46a1840f099a 0xbc41ab4317819e 0xa1c3218afd0ad6) (w 0xc5c178c4a709fe 0x105c30843178ed6 0xf6c63a859b101a 0x21e44088d2d124a))))))) (q (q (q (q (q (q (w 0x8744bc86330c72 0x1fbc09384a309da 0x350c15283bf0fe2 0x33c2bb840f0152) (w 0x14dc0d5816e869b 0xa4456781ab8a7e 0x1d7427f83b70bba 0x20dc07780e90e56)) (q (w 0x49c10e86390bda 0x2a46a182a50fe2 0xc5c1a6840f019e 0x214c0e6876f0ed6) (w 0x6aa18bc0150036 0x6ae2a783ab1746 0x1b6c2c88acf06ae 0xd3627f8291042a))) (q (q (w 0x22ba18bc3170ecd 0x35ea219c0b7064e 0x31c07487530522 0x27b434b83010bde) (w 0x1ecc47f84f118ce 0x2bea246c055064e 0x14b627f84790412 0x123619383d5091a)) (q (w 0x14c619388ff13d9 0x153c16c8c831145 0x1d4c26284cb01d2 0x13fc23c8b5d0412) (w 0x1ed418384ef0a62 0xf542198229091a 0x1540678327077e 0x123643c8c668867)))) (q (q (q (w 0x285c58a8c5707b9 0x11bc43c88211036 0x1abc4b185e70bca 0x15421982a50152) (w 0x2372219c0cf077e 0x1052298c43303e2 0xf5411a832707da 0x22dc09089fe8b37)) (q (w 0x15042b288df18ea 0x30f402945658a8a 0x47c585815709e6 0x145427084e70942) (w 0xc9c4a885a70602 0x206c34b860d09e2 0xefc633868d1092 0x15240a188de80a7))) (q (q (w 0xd3c1af8b0b097e 0x27b419c804d0b82 0x1a5c4a184f105be 0x319c34986cb0842) (w 0x153c2798b0c897f 0x139c2728b0b0a46 0x87410c811f0a92 0x11c425f830107de)) (q (w 0x250c50b84f108de 0x340406782a50d2e 0xefc633868d1036 0x14f41dc8718897f) (w 0x14c28a81b5037e 0x34042b284bf0b4e 0x206c42486cb142e 0x1a5c34686931286))))) (q (q (q (q (w 0xefc16f84f118ce 0x14e20880cf054a 0x1044029852d0e89 0x192029c32707aa) (w 0x8d43a38745024e 0x10cc298859b00a6 0x10a44d986d280cb 0x128416c82bf09ae)) (q (w 0x49c18384ef0a9e 0x8243a384c50996 0x19427f8479046a 0x10cc19383d500a6) (w 0xc5c3b3859b0a62 0x35dc00dc0150036 0x33c2d98b6a80a7 0x6c11d87330eea))) (q (q (w 0x3502029cd6d00a6 0x24642c985970ada 0x350c08882c480cb 0x4fc00941118152) (w 0x13ac08640138e8a 0x2da2086c0cf0006 0x4343d9847b17be 0x1e543dc84150906)) (q (w 0x2dc19383ed07aa 0xfb4314410d845a 0xccc00142c5816e 0x2d6c346881b162a) (w 0x2a41df82df18ce 0x96c664885c862f 0x1fec3d0864519b2 0x159c2684433819e)))) (q (q (q (w 0x33640a2832d04b6 0x2a419381dd1ace 0x15dc34280cf062e 0xb14219877d0ad2) (w 0x43419380cf062e 0x43600d80531ad2 0x5160778051018d 0x15dc6bb811116d5)) (q (w 0xb166b98111819e 0x8ec39b8d7d0e85 0x33c09f8111058a 0x2b40558012862f) (w 0x22b42358d430e62 0xefc11d87370e86 0xc5c1628111019e 0x4e00d8053021a))) (q (q (w 0x1cc40c9845700c9 0x19740558b2b1802 0x2d5c4958d0103ba 0x250c317881b0e6e) (w 0x13ac34b868d0476 0x33c09f83bf18ce 0x211a18bc2c50222 0xb6445e8d330852)) (q (w 0x96c0fe8b550c5a 0x1cdc3a281dd08f2 0xc5c19383bf07aa 0xb14009823b0006) (w 0x6c029810d0222 0x4e00d8233019e 0x6e46086090791 0x240a029c553044d)))))) (q (q (q (q (q (w 0xecc1ba85370a46 0x2bec261811905f6 0x135a086c4ff094e 0x2ac45c6411195c2) (w 0x261208ccaa703a6 0x3a406042c5877e 0xcb646b85e4862f 0x4f21d9c10503fd)) (q (w 0x69e5228251034e 0xd5a064c0c90595 0x350a219c009034e 0xd41a4447b97da) (w 0xbfc4b28a45034e 0x88201ac3ab0866 0x13b425180070ab6 0x1e043d987b515de))) (q (q (w 0x23c5f68b050f72 0x1e04580cf01e6 0x1b3421483d71535 0x11ac68e84ed10d2) (w 0x1ee43c087b30f6a 0x33c079807b077e 0x8342798898834f 0xb6417f8025025e)) (q (w 0x2acc54a412f87aa 0x80c062829f0bd6 0x16fc0978349007e 0x29fc69f83010622) (w 0x1fec09384ed0946 0x69c6a187930ffe 0xdfc1d58035000e 0xa4410a86db06ae)))) (q (q (q (w 0x1ec1df83d50aee 0x33c079808f03e2 0x11ec3b240078102 0xfe045808f0ea6) (w 0x14dc5d1852902dd 0x2b3c0d5412f8a9e 0x1c1ab88d909fe 0xfc14882150db6)) (q (w 0x1d1a003c1f1019e 0x42400780350ce2 0x1b6c04c835705d2 0x7c41ea80cd042a) (w 0x32fa01ac7450e6a 0x2584424866b0696 0x10e42e084ed0d66 0x24c04189c701da))) (q (q (w 0xefc3a280350e62 0xa942358735064e 0x33c6a180ad00ce 0xd3c1ac8c14806b) (w 0xc342e08a1304b6 0x228404980ed02a6 0xd343a38731024e 0x2b401a82f109fe)) (q (w 0x11ac6a182a500ce 0x1c46e87350e96 0x1e0f880cf07aa 0x249434c846f07e5) (w 0x87431986391a5a 0x1fc409384ed0d42 0xefc1ea87ef05ce 0x4ba01ac0cf054a))))) (q (q (q (q (w 0xd427f88d9159e 0x85436d83570756 0x23c04080a90522 0x180469c878b0fea) (w 0x1e19380070e86 0x2a469f85491395 0x544298006806b 0x3bc43140078026)) (q (w 0x1c20a403f809e 0xb32003c3d507da 0x8d400a408381a2 0x19a447d4007800e) (w 0xf4a04cc4630127 0x8342ac811d0016 0xa7404c8b3103b6 0xa4436d82151a1e))) (q (q (w 0x2a9c2b483d507da 0x22442548d29148e 0x83c03d83d507da 0x149c50140d195b6) (w 0x82456c84cb082a 0xf5427f88d90502 0x4c1f680d10ad2 0x5411a8007002a)) (q (w 0x6a420e85ae800f 0x13fc607853908be 0x240c2938b5f057e 0x2b42068c56911b2) (w 0x72097c4a70a56 0x165c53b856d0316 0x115c46682910db6 0x54e2e5873c803b)))) (q (q (q (w 0x69e39a808b0e9d 0x1ec00e8235148d 0x7600a80070026 0x6ae5ae822912f9) (w 0x88609384ef13d5 0x54c110810d0ec1 0xf5404580a9081e 0x33e06782a5077e)) (q (w 0xab2086c40f0e79 0xafc22484530932 0x240c10484c50a9e 0x43419384ff08f2) (w 0x2d7469b81a7019e 0x1c00983d50356 0x5411a801d002a 0x15a44668a46803b))) (q (q (w 0x4c00a801d046a 0x92415d4007800e 0x313c5c7864a802b 0x8ec6748012803b) (w 0x1e0038233000e 0xed448185270a6d 0x13fc2b480d111b2 0x129c5c08afa8027)) (q (w 0x3461c0865a819f 0x1454113829d0b49 0x27c27284e70aae 0x212448783f30602) (w 0x5ba086c46b1036 0x164a0a9c903144a 0x102c3f141a78a9e 0x324c22d87708357))))))))) (q (q (q (q (q (q (q (q (w 0xab620587588443 0x1242173c40b0fb5 0x2a1c0e78bf90d12 0x18b442485ed0d72) (w 0x41c178c1ff0c4a 0x215420587dd0f0e 0xadc43381d285ff 0x8820e9cba50a3e)) (q (w 0x31340604349800e 0x43432585e50596 0x246455a81390aae 0x6ac079834904b6) (w 0xb9a1a4c00703a6 0xe0434442e7881e 0x73c5fc84911436 0x206c2f686b9121e))) (q (q (w 0x41c10086250c5a 0x102c13387dd0f0e 0x11ac079832710aa 0xc9c42c8349055a) (w 0xab600381d30356 0x152c2a183c505fd 0x2164079846b055a 0x1c0e981ab064e)) (q (w 0x188a156c00705ce 0x192463b82ff84ba 0x204421086bd0402 0x17ac2f781b71152) (w 0xd2606389c10bce 0x1e9c02a810709e2 0x3cc3eb87930ff6 0x80408686248697)))) (q (q (q (w 0x324c032825b0272 0x286c068434d88b6 0x2d344878bf90922 0x18b4454881b0d72) (w 0x1d5c13382010c4a 0x11ac07984cd069a 0xbc2068c0070f96 0x3442a58543078a)) (q (w 0x1e643c287d1020e 0x1a42068c46b01e6 0x155c086829d0bca 0x96c55a81390192) (w 0x11ac0798c9300ca 0x1dfc27887a085e3 0xbc622d82f08757 0x11ac19983370e01))) (q (q (w 0x243c1978490866f 0x17942f7881b0d7a 0xcde2358337018e 0x89c180881b139d) (w 0x155c273829d0c4a 0x148c09c80c903fa 0x324c032825b156a 0x213441843b588b6)) (q (w 0x10762f7862f018e 0xad42cf8a8711dd 0x10ce35e871717f2 0x150c1e283b5083a) (w 0x13341d583370a96 0x31a19bc46b01e6 0x4e402a810d0bca 0x116c17880650efe))))) (q (q (q (q (w 0xcc424842f181e6 0x18b440d86b9121e 0x3246408ca90c4a 0x1e343a785bf04ce) (w 0x28c05380550096 0x11ac07980c1018e 0x15140b985b88893 0x96c0fe8201059e)) (q (w 0x123c18184291926 0x212432986bd121e 0x17b42f788a91036 0x133422485e70bca) (w 0x29f2224c46b01e6 0x40c0ab8a1b036e 0x43430486bd023e 0x17942f585ef1092))) (q (q (w 0xc54063839d0742 0x1dfc3d0875100aa 0x11ac07982f10892 0x72c38f42f1866e) (w 0xc541cd83a50a7a 0xed4032877f0a46 0xcde23580f308b6 0x1dfa1dac5430865)) (q (w 0x17bc20e80c700aa 0x152c1e28337076a 0xfb406884fd05e2 0x11ac0798483099a) (w 0x3462bb81d30696 0xbc63fa84090fc5 0xcde3e584090f9d 0x1dc41a5c4090ee9)))) (q (q (q (w 0x10ce083869c883b 0x1c20e444980aa 0x3cc1a440d181a2 0x18f21a4c10700aa) (w 0x107608388a91022 0x173a068c2ad01a1 0x243c08f84910662 0x206c08686090d72)) (q (w 0x804312862b0c5a 0x1cfc1a6873104ce 0xd362358107000e 0xf140ff862f0769) (w 0x41c266834d0a96 0x1d0c3a58b8708d6 0x1cf439f840903a6 0x34439b87350e8a))) (q (q (w 0xb0411e8007055a 0xab641d80c081a3 0x7840518a9303fd 0x114e54385b8869b) (w 0xab61e380a30559 0x81a23dc8130181 0x81e6548201021e 0xb2a25fc8a917e1)) (q (w 0x103c3ed44d19902 0x1f7420487ee89fb 0x1e1c204878a8a5b 0x129c27f83448a63) (w 0x2e0c5db84148aa7 0x120c2a9856589fe 0x10241d8456787da 0xec627f8b830aca)))))) (q (q (q (q (q (w 0x1c1f6856705ce 0x102c1d840d181a2 0x1eb411587bc8acb 0x344003840b0acf) (w 0x107435e805a8b37 0x169e2f385ef08d6 0x13c40e980c70f92 0x1eec3d487c300aa)) (q (w 0x1ee42d380c68b5f 0x1eac267805509e2 0x169e2d7822b0f66 0x1940d3c1a70991) (w 0x8ac3a986a908b6 0x169c07380eb0eda 0x1e5a264c0070ace 0x166c26487950456))) (q (q (w 0x8ac3e044c981a2 0x166e2b384090f62 0x132606880070992 0x1e0a2d3c8070181) (w 0x159a2d7c7810456 0xfb42d784c90aca 0x2cb2264c0d1000e 0x8ac39d456588b6)) (q (w 0x34426487390acf 0x13261db853c81a3 0x6122d7c5230a79 0x1dc20c2c2d7038e) (w 0x1aec42241c7800e 0xe1c33545b38ad2 0xfcc1e283b48b97 0x8b4068460188d6)))) (q (q (q (w 0x18460d4816e81a3 0x1daa314cbc50b25 0xc8c27340d181a2 0x190e5ba85ea8c7b) (w 0x145427388351861 0x150c15a859f053a 0x212440d846b021a 0x114422b8758821b)) (q (w 0x7541dc85ae88a3 0x33ec10341d580ca 0x16be12f88f688af 0x7f2322c1370219) (w 0x12bc442464983be 0x1dd2257cc2f158e 0x1dc232bc0a9163e 0x19a6003865d8812))) (q (q (w 0x124c18483630675 0x226c2fe83a10262 0x19c623284690c26 0x9941008173059d) (w 0x30dc33886c28d0b 0x184c2fe81310002 0x3cc34280018152 0x774054821b099a)) (q (w 0x1dd461182a3053e 0x206c21086530d7a 0x17b42f788a91042 0x195c2f385e50bd6) (w 0x1db40688669027e 0x34433486568263 0x1c0d587d68caf 0x1aaa0d5c0a916ae))))) (q (q (q (q (w 0xcc2238b970cca 0x2fe424883c5109a 0x118c1f983f7091e 0x1dd407981ab13f6) (w 0x308c10d829d0cd2 0x22a4410881b0d7a 0x195c2f385e50bde 0x2a426680070aee)) (q (w 0x4c609880d103ba 0x2a440d8849095d 0x4c43b641ab88d6 0x111e4a18a508263) (w 0x2098c2370261 0x87455e81e302ea 0x108440d80f30432 0x29642f786bd0bd6))) (q (q (w 0x2a458f85e51042 0x1e9c2a68855199a 0x17942f681ab0ca6 0x10243cb879f163e) (w 0x4fc098879b046e 0x1c06880a9099a 0x4c6107823c8003 0x20ca257c00101a2)) (q (w 0x11ac15483f3078e 0x15360ee821b024a 0x120c00386af0a61 0x305c1d887dc8caf) (w 0x1c1f687670812 0x42f388a9081e 0xcda332c0d103ba 0x1c06886650cae)))) (q (q (q (w 0xcde20784830002 0x156c14e84471845 0xa2c22d8593030a 0x39c075871d0e9e) (w 0x2a406180c100a2 0x14623580070f0e 0x14602881ab0bc9 0x1e2c02884cf0f25)) (q (w 0xc9c1d887ee80a3 0xc9c1d887fa830b 0x4143618612888f 0x7f40ff823f0202) (w 0x153422389fb08c6 0x86c14e819b030a 0x208440d8c171846 0x1abc2f385e51152))) (q (q (w 0x405483ed00a2 0xcdc25780d103ba 0x1e1c20587848003 0x34617387ce80a3) (w 0x1dc40c2c40b0edd 0x206c2a68b8e85cf 0x179c2f288a91042 0x1c00082e6866f)) (q (w 0x7da000c7330ed2 0x1943a941f788b6 0x1d5209bc137026a 0xbd41ab44479a1a) (w 0x12be09c806485eb 0x22143618389153d 0xc2440a438987ee 0xa9c36344cf808a))))))) (q (q (q (q (q (q (w 0x2c1c1e28bf3118a 0x32e22a6c46b073a 0x29c2c546578b6a 0x199605384ce8b17) (w 0x22141f981a30569 0x2a45cc43898712 0x1d4c322875c8cd3 0xc6623583188c8b)) (q (w 0x116c3ae88d30c8a 0x2403a46458852 0x14f45fb838d05fa 0x71469d850509fe) (w 0x2ddc56b852300eb 0x102c09b875300ca 0x1ec2048645045a 0x4de11b80010112))) (q (q (w 0x1c09b822d0f59 0xc0416c8d1e826f 0x139c2508bf70b1e 0x148c55a84f1088a) (w 0x19429684af02d2 0x1d741d8805508b6 0x102c11e80d10a62 0x1ec00383ed0812)) (q (w 0xbf609b80010112 0x1ae463b854d0921 0x1342296c46b12b6 0x182c09981f90202) (w 0x17ec2df852d0ca6 0x29c046807f0b6a 0x1d7c02a838909e2 0x1d543a788d30eae)))) (q (q (q (w 0x434036813903ee 0x224266881b1092 0x292a036c46b011a 0x1b8c2b181930e2a) (w 0x16d453a8065124a 0x133c1ce874f07ee 0x2242bb80550662 0x10a4235807f011a)) (q (w 0x148c0e5853c83f3 0x1e143ab89af00ca 0x314214839b03f2 0x1334247849117f2) (w 0x4ca0fcc46b0112 0x316c099c10709e2 0x1dbc26687670eee 0x2a640fc80a70176))) (q (q (w 0x1b42f286030d66 0xbf4205823d0762 0x403f808d07da 0x18a4596406d826e) (w 0x166c3a986a908b6 0x1c03682c10456 0x542036c0010112 0x246411041378202)) (q (w 0x546003810d0272 0x233a036c06d038d 0xa945ab8b230c6a 0x21241c4422188d6) (w 0x4d403a42fd9036 0x148c2058b7715ae 0x18fa03ac45b00ca 0x164c565853d071a))))) (q (q (q (q (w 0x8f45e6828b0392 0x116c032852300ea 0x1d520e4c4090eba 0x18721c4c23700ea) (w 0x564090812502ea 0x41c27885cf03f6 0xe360ee874f0ebe 0x116c14586290ac9)) (q (w 0x13441c6875689a3 0xec40fc80bf01e2 0x18943598389047a 0x8840d585e50c06) (w 0x1ec1f6840b0392 0x403f808d0112 0x2fe03680a9041e 0x17b40e4c0ef1695))) (q (q (w 0x2d5c0ea86390e4e 0x75610787bd047a 0x75414580fd034d 0x13f422887cb00ca) (w 0xd5a07ec7590fb6 0x12941288bc5177a 0x144258872703ae 0xc9c11b8bcd0516)) (q (w 0x6ac20a87bd0bca 0x1d6407e84830442 0x22400383ed017e 0x14603680a90002) (w 0x2fdc18082d90685 0x2ad43d0866d09ce 0x8f40a881390a46 0x1d4032877f0762)))) (q (q (q (w 0x1e7c1f6845b09a2 0x102c42a807b0812 0x1c028879b0002 0xbf42f280c480db) (w 0xb2c1508ab2817f 0x194c305896b01fb 0x2124086852d023e 0xb3a086c0551036)) (q (w 0x43432580fd81fa 0x1af432a8082821b 0x97c2478c811566 0x28bc08680d304d6) (w 0x1541d580bf014e 0x8b43cb877f0762 0x11ac1f687951412 0x1f42058855099a))) (q (q (w 0x1b43a880eb010e 0x1c3cd84090f3e 0x29d2041c0510002 0x123c5fc8a1b073a) (w 0x6ac26786b30922 0x21c07580830152 0x15dc42a806d0ea2 0x1e6c204879f08d6)) (q (w 0x1460288001000e 0x1df2036c2431155 0x1d411e405180a2 0xd4c240407589a2) (w 0x1d43ba408386a2 0x102402881d30e9a 0x1dc4000808900f6 0x1ccc3b48001800e)))))) (q (q (q (q (q (w 0x34e1e38c3a80a3 0x2fe42488a1b14e1 0x4e60f085be821b 0x169408f8be5121d) (w 0x206c42488df056a 0x546152846b1042 0x69e1558121122d 0x3192056c0ad1469)) (q (w 0x1bd20eac10709be 0x7e620e868300f6 0x3192110c88118c9 0x474106425183ba) (w 0x3042b88b18823b 0x3ac0448b1a841b 0x7f215ac1dd0152 0x1794454881b1082))) (q (q (w 0x33a17ec0c10bce 0x22417e438989fe 0xeae2a383f0871b 0x12a414a824b17b9) (w 0x11341e58b690b66 0xec605484b08497 0x92e5d2824b1a1d 0x5b41258a2d1721)) (q (w 0x120c1f6823d0486 0xfc62b48a0f081a 0x560b680150495 0x7bc1f5800b1429) (w 0x35c031407180e2 0x307c03a803701b2 0xf2c03885590952 0x14f424081b10776)))) (q (q (q (w 0x149c0e286c113b6 0xa4c1418b69108a 0x102c00a845b00ca 0x120c1f683f1045a) (w 0x562b48a0f081a 0x164c22684810125 0x15a424183ed002a 0x60c29d4015941e)) (q (w 0x6a429e40378a0e 0xdc14a82430576 0x23ec1c78c190492 0x1d4a01bc0150a4a) (w 0x1cca031c7a904ce 0x1c63b5874d056a 0x305a03ac1690ce9 0x1b3c306862f1522))) (q (q (w 0x13b4083872f048e 0x1ddc049c12703ba 0x35e27987790ece 0x3ac0628571182d) (w 0x1dbc3a680550112 0x1ccc3bb80a903ba 0x2cb206cc7670816 0x36422d84d101ae)) (q (w 0x3662a5890e81af 0x1b14317881b18ca 0x35c2e6416d8d9e 0x130c12d8c0681af) (w 0x116c11583e500e2 0x103406b8b8309fe 0x35e32180c680e3 0x76c60d84b30b25))))) (q (q (q (q (w 0x173a029c22700a6 0x31a0d4c9ef0d1e 0x99c04481b1943e 0x92e1f284c283df) (w 0xbd2141c673067d 0x2bf429083e515d2 0x44214ac4ff1606 0x4464e5821b0a8e)) (q (w 0x1aba15acc5909c9 0xaee054846b066e 0x444231854b09a5 0xc1c093881f09de) (w 0xf9c004811c866f 0x6b44818153027a 0x2a419b8766823b 0xcde205876f039a))) (q (q (w 0x21141f580091429 0x1ec1c98a610646 0x179408e8b1f16fa 0x2e940f985570aaa) (w 0xfb43c78adf168a 0xb1c3b6840b154e 0x1de208ec0a9041e 0xf2c43f41f3974a)) (q (w 0x118c04c81db15be 0x7cc14e8b8f0432 0x15406285e51042 0x234c5078569023a) (w 0x26616380a9013a 0x236410483e50995 0x4762b48b6909fe 0x26620580990edd)))) (q (q (q (w 0x2b6c08e81cd066e 0xd42a58110823b 0x76e118876c806b 0x27ba0f9c47713bd) (w 0xebc39542c7824e 0x42417184ba866f 0x836054820c8727 0x49c01ac0a90069)) (q (w 0x49c1838034875f 0xf9e1e28900806b 0x1aba1f5c9451845 0x153c5a343f18cfa) (w 0x13fc15f88971706 0x206c1808c4088a3 0x47c2f284e71042 0x12060548203018a))) (q (q (w 0xd2252c28f02a5 0x2e34031403589de 0x22242c9850708b6 0x1d1a031c56904b6) (w 0x16ba254c76101d6 0xa3c0a98c110326 0xe74214842f0c2a 0x3b4248848f17f2)) (q (w 0xa3e2d78c1082a7 0xe84258c43d0925 0x133e0db82cc8967 0x12cc30a828f0546) (w 0x3b40a9846908ca 0x1ec5dc428f8eca 0x133a03dc41d0b1e 0x1544541441d854e)))))))) (q (q (q (q (q (w 0x75640881f903aa 0x16c20fcc0491401 0x2f0c24844cf8092 0x243a268c8491036) (w 0x2a1c1c0871311e2 0x9ac0dd82ce89a7 0x137e695859e84d7 0xc1c2a38cf307ed)) (q (w 0xe841a744fd9006 0x17f463889aa8a63 0x200c27e8543078a 0x13f642488c11036) (w 0x115e2df8a6908ad 0x263a055c0ab190d 0xfbc15a453b8056 0x1fc2e042b58602))) (q (q (w 0xcc41fb454d811a 0x154625982af0922 0xfdc1c0842f14e9 0x155e248848f17f2) (w 0x155c15783a30961 0x16d42e9855100b2 0x166007807d131e 0x26a1d1c6670bfd)) (q (w 0x3c0168059078e 0x31406083f307ee 0x12c62d885be80b3 0x20f441f85e500b1) (w 0x2a423582a50356 0x154618389a880b3 0x2d5a057c3c7015d 0x1fc15645578152)))) (q (q (q (w 0x29c18883f68acb 0x167e1e38be28b37 0x16ce1838bd518b9 0x1e72301cd3509ad) (w 0x17ec2ff85b5145e 0xfdc54080ae8c3b 0x1ec34d86d31006 0x2ba03dc30709da)) (q (w 0x200c1fb8a81009a 0x230462282c302b2 0x1b140b6860d1036 0xc1c27681070d9e) (w 0x292459c404d88d6 0x21cc21786a30a2e 0x11ac1838961121e 0xf1452440af81da))) (q (q (w 0x3b4057837f02c6 0x1dd4038876c815f 0xb0409840718ed2 0x16ca098c071081a) (w 0x12c359881b1182 0xc1c47c8491008a 0x118c03189468b67 0x217414e88fb0852)) (q (w 0xdc5c38c190a4a 0x103403882c1002a 0x70200ac7750262 0x42c15082a7149a) (w 0x96c25c82cb059e 0xde2c7859309e6 0x14f429f85291271 0x15ac2ee816f0396))))) (q (q (q (q (w 0x123c21480370ada 0x1c7432586b30d8a 0xe6c1d083a509fa 0x128c27580f30b66) (w 0x1e3439a892d0f26 0x2ba01bc3ed0f1e 0x1164398835704ce 0x1ec214845b089a)) (q (w 0xe4c27982d905ba 0x11ac02682470976 0x1d143a584a3020e 0x40a026c4ef0aee) (w 0x243c35686a30c1a 0x26ac67d83c502da 0x16fc1ce83a10dba 0x4a409188f9131e))) (q (q (w 0x6a4235807f011a 0xc1c3d987b90692 0x18e02a80f309de 0xb2c62782ff048d) (w 0x41c622864b0d8a 0x23e41d081a90246 0x154079830709de 0x10a41f3896080f7)) (q (w 0x1df403d829d00a6 0x20541ce83a1013e 0x128c079830711f2 0xd24046807f020e) (w 0x4a408f857709de 0xfb45f480550352 0x15dc02680630eee 0x181445481d4809b)))) (q (q (q (w 0x16fc2ff8cfb0266 0x116c03280a70326 0x1fc0468761017e 0x11ac079805503de) (w 0x1d1c08384f10692 0xdc02687f70ffe 0x1c400a87750aee 0x205200ac131081a)) (q (w 0xde05380430622 0x21f200ac0150edd 0x2c141a783c5085e 0x286c4ee404d810e) (w 0x1af426082a10206 0x17bc4608c450c12 0x13406385e50bd6 0x102400a8768809b))) (w 0x14e11a8734802b 0x1e4a031c1cd0029 0x71823a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,76473081297118850762317849),(1,761165517469425729),(2,93702598165064096694992915),(3,16979255381),(9,9408979014205906165941),(10,626467181525704934571931664471),(12,8412530502476195242009),(13,8621046651157975999391358970568708),(14,240188780588150954005828599833),(16,130857387704417),(17,8449626715836416032917),(26,3800421132487614603289),(27,31133308234798268361678855),(28,6494006103054195196039),(31,19647332181198187853430801),(32,10330320810210796642311),(38,428031941632457788847174270914528832999643897456288532949451929739272),(40,1139537711398584407),(41,99517076930584),(44,2575908954477684353411521773024124606762713113),(45,1585388571379613728),(49,626467181525704934571125694488),(50,139102986289309),(52,38388006895679902000422967),(53,12544200348019135275027),(54,1148557006959206557),(56,626462041856774926798508711976),(58,105565935550637),(59,117661972979867),(60,75868175800576053846638739),(65,123160269340877),(73,3984960646211910934569),(76,347130055719640737496531014126995971170329),(77,25389360799403214108672004),(78,139102516584605),(85,1787976884513071108),(86,11437373169107428777991),(88,6287759921559154487898967522721796),(89,6896247072203837765527830072967172),(94,8707894651364350263464),(100,314465182133603519358027694100),(101,1139536613296578748),(103,8707903660211597377704),(104,123151745450056),(105,1540282755446136851),(107,257515709381291294091886362632),(108,12618144956902162350131),(112,66498484090639526938230929),(124,7121298999746992775313),(126,122113314269277611589181472),(129,89464348029149190027550728),(134,980554901272057160655507292189),(136,257522661221262924919569956886),(137,6004316231099598000573751083728900),(138,1139536614974136489),(140,140204712583349),(142,77078356012300144627949655),(151,140203236565199),(155,89462466222551896017911816),(156,1823986989565788164),(162,10330505479785952739345),(168,1022608292601716743620715274290),(169,479170746876410546529360966803634413445149),(173,1720444882952634419),(177,29319919527907518755242016),(179,4648863265240792809516),(181,1135012671898681500),(189,1581096),(190,11363685274753373192237),(191,32945590042491546430193692),(194,1744968),(195,1139536614974521517),(206,1396146124410445839),(208,89767428043307229095829545),(210,128452426897000134244352014),(211,11437553313092724973609),(212,255046176679795866753950859272),(213,124830113842983000930181145),(215,8523413684433464918150),(216,18135842811238431282331656),(222,1825617434191872281639170223775790),(227,16980279383),(228,10330505479785952755729),(230,1482776),(231,10330613552982870097937),(233,140204712976567),(236,314467903544966805623409025044),(237,1482816),(243,8707894651362471190696),(249,1148555359436939483),(250,11363649242107861958661),(251,1139548158973821085),(252,10330361346456203501573),(257,18740379517029239962648584),(258,1017933926738911410),(259,762601591975086493424551100422),(262,26296350433634148407255060),(265,257519336601526065335468851208),(266,139101979713693),(271,215426352397781691466688806934),(272,250083535267882063511752671273),(288,1396149423549374502),(289,1148557005885464733),(291,13134568225872583925796),(293,1062975421309231317),(294,9298023808193998979227),(296,11363649245956488470569),(298,124258908332187),(299,4649007398023202455628),(309,11806208965891655467037),(312,762589200042650528713487319046),(315,2555742085427971398002517810921476),(316,12987070831177568526368),(317,106115557081245),(318,1148557008704118973),(319,103915996954781),(321,257515709381291294091886379016),(322,139101174472756),(323,1139548160047988917),(326,15385147558010427047996),(327,32156604486280554398726302515902797663873125507113),(330,1139537714687418465),(331,11806208974137992675345),(332,1071983720075419774),(333,12987070831176427241489),(342,3468379716618840866835),(343,1783478785128718412),(344,140200686117036),(345,106115690905654),(346,767592648161374726387134816306),(347,140200551833772),(348,13208364209916567396390),(349,2576106206328213556594696803000340),(350,139650863194294),(351,139105000005852),(354,29319919527919615060738068),(355,108202661339699891323461673),(360,140204712665277),(371,688200),(376,139646433230932),(378,1031444175731146949),(382,232759023736076107084845989908),(394,240188780329932567419241570324),(395,10330469431197724491796),(396,15200689127221835259936),(406,1265541735216627734),(411,1008921229388414992),(417,99135643779503741924089881),(418,8707894651363880501416),(419,786504),(421,1744992),(422,26296092093637178211598355),(423,224306412503116),(432,7449976913),(437,126034501605920164077404172),(440,15973589168),(442,139101979844796),(444,13208364209916566986790),(450,13208337187768711651407),(452,9335092958717722132648),(454,232759023736076107085114449942),(456,1144044063160664238),(458,591805162583386717836973244550),(460,1071983718196306103),(465,2679079),(469,1540285504695230534),(470,15101280465),(471,31435871731111196889522201),(472,84628386433217748785111057),(473,11363433067675876753413),(474,8762315416378687601646229107777568),(478,1540278906014556182),(484,7261835529744121302002566739337220),(486,1126024165952250003),(487,2793753),(496,1396146124611698710),(501,215420307399717210549720915988),(504,1764750391388116592179034271719444),(508,19647258394216945212899336),(510,4612100396326712680473),(511,999917328870719511),(524,1531276106215890964),(525,89464348038143194538647559),(526,11806488200064071442464),(528,3481929),(529,619038331847659695132846284983),(531,12544222866021097775172),(537,250079908047615781915729231880),(546,1139548709937668268),(547,1013415480079679516),(548,250085952787434856848778534932),(552,139103590645928),(553,63477776521383864298703544457057632288),(555,3457034750764152313174613684825386224296443908),(569,4649011904371877331020),(570,1400667318371532822),(572,1139536614034833596),(573,28412966809682178847457300),(576,589329277375936477927898816520),(579,1391626030229389320),(582,15385039467770878173204),(594,139102986346670),(596,8486204919017993150497),(598,8301989711202689261700),(599,9335092953769517047965),(600,1002816058584030047456911753222),(601,12986944719391476154397),(607,126034501659974902867107860),(612,130855374028945),(615,10330415394599735599109),(616,1022644862607760090003017424928),(617,7139722654131183034273999306219552),(620,108202919607636518030991401),(622,10330505466592283009046),(623,945896811412547758550583722047),(644,130855844028589),(646,11363464594523139973161),(647,139103590695076),(648,38388006873149807557795872),(653,257511174986999933356833144849),(662,321050808801649749157839027412987142747533709689290756),(663,8818584118607547416748),(664,15052980062794308763721),(669,1787950493750861828),(678,1842001386330562566),(680,812120101642940573180854870041),(681,9335092958718527439016),(683,93696436884977388666396697),(688,129756332138641),(690,3468379728164182761491),(691,100615515013144),(696,2531609),(698,4095636594410358423596),(707,114852565098902885036040252),(709,10330568516987066195975),(710,1499160),(714,7084410015749225414812),(717,12618036868861837647879),(718,1535794549719973938),(719,1540282755445891091),(723,1589788262325731348),(727,1819489987679600669),(728,10330415389651463372805),(730,216055242866692),(731,1724948484660625468),(732,945824577910268267328631742508),(733,117653516058678),(734,139102985871421),(735,222652312633348),(736,224851335888900),(737,15385147564608570695757),(738,15385147558008749203476),(739,1744982),(740,213858904293420),(741,30831113605845255811284996),(742,1581110),(743,89464237222577360865640456),(744,1711436584052031539),(746,19647332235249081641074710),(747,216057927548972),(748,213861052039244),(749,139644487065687),(750,139102180974737),(751,13208337187768711176199),(752,2629943),(753,881516070503235680685217357860),(756,3449113),(758,3514649),(759,3547417),(760,26297162171439285639913479),(761,3514653),(764,1648378493358686257),(766,3252519),(768,8762847738151551168705753575063574),(769,2109625644049759195789689912344598),(771,3449129),(772,3481897),(774,3547433),(775,12618036865013211799574),(776,105015844151468),(777,217707194990636),(778,222657145061452),(779,222105241501740),(780,224854020571180),(781,13134545706772720951337),(782,730469250679116152126979588102),(785,4575283464424686755886),(787,29319919505397767626555414),(791,3547445),(792,10957937972673969012774),(797,213856219611140),(798,71939609626716073085943942),(800,37478951172067865758367772),(803,1724914395572043808),(804,1387141674538803220),(810,3547457),(811,49183545467196757096742478844696510468),(813,30830929165428868883472390),(814,1843284),(815,3318085),(818,3468379739159299039239),(820,945889557857517472536567668761),(821,30830486416546749686530052),(828,224307217989731),(829,1878068121400131634),(831,107598198429891477224464425),(832,107598382910851808959569961),(834,96725429056282854917668884),(836,3320778767723590647824),(842,108210298305266000844955695),(844,31133160660864922755940356),(850,762589200042650530363560067078),(851,1950113068638199830),(855,84628017435285879810891796),(856,115759333124481663594061846),(859,1715907196182986784),(860,3514721),(863,59152755433121046056936124568792580132),(864,9408979010356273168566),(865,119998505593084561550655492),(868,3449189),(869,3481957),(874,3481959),(875,108504818881517118028062745),(877,139102919237789),(883,9371972920119111884869),(886,1581108),(887,1860053722890649650),(888,33249260523574189116170278),(889,1139540462392541341),(891,1139540463466283172),(892,1607802660835196936),(893,3136320334185749331972),(894,102762421323924269040902169),(897,3579051200253008257049),(899,257520848017045989606123896840),(902,3137877),(903,127008760193063),(918,257522056684620191652565516308),(977,4685968444562810036279),(978,7261914757906635710466344683380773),(995,8117414153834476961820),(1025,12618036868861838114889),(1026,12618036870511105556559),(1028,29319919527889374464344072),(1029,1720444885033271358),(1030,1540282755446382614),(1031,1878069770868924493),(1032,3416421),(1034,28412966809682178847457288),(1035,11363577188362718978073),(1036,11363577188362450542617),(1037,3383639),(1038,2109586025132282222282367259844616),(1040,3383607),(1041,2547993),(1042,18740379584583234373206036),(1044,3416445),(1045,37782916796576829731733536),(1046,38388006945224996063715360),(1047,37783433323428041827393568),(1050,130857387319462),(1051,10330568524683647590420),(1052,2810137),(1054,13023973324872827199510),(1056,1540282755446104086),(1057,1396149973036736534),(1058,140204713017564),(1059,1531274456680013844),(1060,3383679),(1061,314474552489432276284576596023),(1062,11363568183911840456729),(1063,31133566511758590756855849),(1064,1067469668241670228),(1067,105558754000960),(1068,5637734424),(1070,140204712886460),(1071,1873511190358032392),(1074,27808430103891370167156756),(1076,29319919527919614859411478),(1077,3137889),(1078,1724931989905735712),(1079,1544781406935744532),(1080,3121461),(1082,314463067251302467504370524185),(1083,14647097629632178044934),(1084,3416405),(1085,29319919527918515348176916),(1086,29319919527919614859722784),(1089,309521886043794948981476966473),(1091,2892085),(1093,14093884496543291547703),(1094,109953914445833),(1095,1445688469291827220),(1098,11363577185613537116185),(1101,3320765255823988736044),(1102,1008923977698181205),(1103,3800421137435417001991),(1105,27808430103891370167140360),(1107,139105066664108),(1108,3416373),(1109,139101979771037),(1112,25692699239112873404039188),(1113,100061396803607),(1115,257522057164249056065618214932),(1116,29319845709414273399390228),(1117,3137857),(1118,3514709),(1119,139102986403949),(1120,3383655),(1121,2941285),(1122,1720444883154198590),(1124,1139532215585702045),(1125,15384967400829514850324),(1128,15237582613719651172374),(1129,864776896871931929),(1130,215421214167891416914290016281),(1132,139105000005820),(1133,38388006895667805359087654),(1134,3624304664),(1135,11437553318590417354790),(1137,38388006873149807692054560),(1138,1499188),(1139,257511175429753319072771342344),(1140,1017933926403367090),(1141,1387154318989631508),(1142,4095636601008770613294),(1144,3449175),(1145,3449161),(1146,257520848090832965900827885576),(1148,257520848090832965900962103304),(1149,140204713033950),(1150,314473646016451012195346997273),(1152,3320765255821304053764),(1153,139100905971886),(1154,89464237222577360865640473),(1155,37783433305411993916112928),(1156,37783433305410893599178784),(1157,1387141674270367780),(1158,15052948535947314143303),(1159,12618144956902162448454),(1160,12581147876616525348872),(1161,11806488200064608370720),(1162,1139536614974398628),(1163,1396149973036736550),(1164,139100905914525),(1165,139103053660317),(1167,38387896215219308503482400),(1169,1126024165750956215),(1170,3514711),(1171,2810167),(1172,89464348029142593159110694),(1173,11437553318590417379366),(1175,12544222866021097578525),(1176,140203706310846),(1177,15385147574503235821645),(1178,77077802691053723294556333),(1179,15973351505),(1180,139104127500494),(1181,1711437685778513980),(1182,107598124629397786098835497),(1183,38387896201692564689485856),(1185,3547447),(1187,29319919527907518889558048),(1188,37783433354935644885319712),(1189,1139548709937578153),(1190,8412616123095850721344),(1191,125909249663172),(1192,1540282755446382662),(1193,4612235510912603635741),(1194,19647332235247982129479712),(1195,19647332235247982129446932),(1196,123708884181126),(1197,3514697),(1198,100067437764742),(1199,15973613741),(1200,38386973855493775927328800),(1202,8523404684932469547160),(1203,140202632265900),(1204,1135037963283595468),(1206,37783433354935644281241632),(1208,4612100396326377136148),(1209,28412966863738020437475350),(1210,28412966809694825110355993),(1211,1253462),(1213,13208364209916567248966),(1214,6715317487940734992405),(1215,12544348967910376710169),(1216,12544348966810663952413),(1217,127008962560166),(1219,1761364),(1220,2140029502323630850052),(1221,12544240884268099321929),(1222,1481731012152557588),(1223,218254266122244),(1224,567044848352607465658708041748),(1225,1873515038850056200),(1226,1531274456545517588),(1227,31131795439656287464644612),(1228,1135037963283333292),(1229,1607853794636169276),(1230,3468402264857574031380),(1233,37783433354950489835978772),(1234,15200680126069894455316),(1235,114861087508177387602452557),(1237,217709342736460),(1238,257520848017045989606124191776),(1240,14351814601070975533060),(1243,756683907134595081),(1244,29319845686869884097691656),(1247,2810165),(1248,257506036793989633953746812936),(1249,1265559329550417942),(1252,12987070831177568067609),(1253,26297162157928486757777430),(1254,267426484283635815526437519368),(1256,15975263202941212065817),(1257,27808430166941764950343700),(1258,10330424401798990340103),(1259,89464348038150891455676424),(1260,2629913),(1261,140204713033918),(1262,38387490413869084560539692),(1263,140204511650014),(1266,31133234447846165530722324),(1267,6715317457704702353462),(1268,37783433354946641343717405),(1271,13208332683068834390054),(1272,140203706032305),(1273,130857387729094),(1274,11438129865658947002390),(1275,9298185943824139460677),(1276,3579051193653321211912),(1277,140204712902846),(1278,1787959290313760772),(1282,1720444885033402462),(1285,123622995615113317506555912),(1286,1148556458747240655),(1288,14631403599),(1289,4685909893919564873760),(1292,1396149973036507155),(1293,12987079838376621506589),(1294,12987079838376621940768),(1296,314466089898014508338383159316),(1297,1396161518378606614),(1299,108202698242201285109932073),(1300,886471457437845056170932953120),(1301,7424248318089640411994315257593902),(1303,1823973793681547270),(1304,14094708658021262041135),(1305,99135643833552435346219033),(1307,32946918275626545650696196),(1308,119997324825803115358003204),(1309,12987070831176964505632),(1310,1787975782988161030),(1312,1711436584052031547),(1313,1720444884831576111),(1319,2361444477154332344336),(1322,25390246441303524251942918),(1326,114859759342597481028755488),(1327,1711436584052072507),(1328,139103053717710),(1329,10330559509787811454981),(1330,841829755485587614731245502468),(1331,1585320401323024416),(1332,11437445232199360462895),(1333,11437445226701466550279),(1334,140203236393136),(1335,13134568226422474448964),(1337,1639370194458026028),(1340,51509674068472335329081600336944316420),(1342,7748194933777994114737284432904236),(1346,99135754491495030974652441),(1347,115465402853049207104331808),(1348,11806488233050628382752),(1349,99135754568059523376398344),(1350,108312969494662),(1351,96718677746132252401057824),(1352,10920940888539839766533),(1355,115465402853036562720612384),(1356,105559626096665),(1358,869294795519344656),(1360,14093884496543492988990),(1361,1720444884026376251),(1362,96718677692073663508422681),(1364,4021840617514677665836),(1365,4021840617514879008812),(1366,14020462341507165143132),(1367,32946549363266367393218604),(1369,1819489987478298665),(1370,127008761110703),(1371,12544348975607361216585),(1372,257511175503540295367743766536),(1373,12544240884268098854917),(1375,19647332235236435579535368),(1376,19647184611749197334495236),(1377,4686022490505305563183),(1381,1139537714083315900),(1382,131407143452876),(1383,139103590383803),(1385,14020088513050138124341),(1390,38388006895683750760775712),(1391,140203236507745),(1393,1824027674583752780),(1394,1783495277937418316),(1395,309514329408786528776199782420),(1397,14020088505352483135548),(1398,140203236270257),(1399,1837521980522930254),(1400,1540298698834763798),(1401,139102986404013),(1402,30225949719762040749342724),(1403,125909249466541),(1405,129757876101284),(1406,129757876101316),(1407,118208774864936),(1408,1040457421293019271),(1409,130857387728993),(1410,1842020078028251140),(1412,38386973832974677137874969),(1415,12544240884268099248148),(1416,29319919527921814218211350),(1417,4612122917624860639254),(1418,12617964804669589348377),(1419,1126026915805282482),(1420,1387141674270367764),(1422,3579051193653321211926),(1423,10330613566177009647636),(1424,12544222866020157857817),(1425,103670074941846170930438166),(1426,1535760461839351828),(1428,140202833731774),(1429,11363577191111095369757),(1433,257522057164172478927826354196),(1437,11843246591219194896409),(1438,14093884498192558989367),(1440,1950087779065298964),(1441,93091900179186579986096153),(1442,17114652898),(1447,8818611126460476784800),(1448,1071986467646464175),(1449,127008962543780),(1451,11437553318590417379350),(1452,38387453493361538668937248),(1458,524312),(1459,11806353092076257116189),(1461,1384500),(1462,126035018141776923609833493),(1463,84628017489329076144701465),(1464,995412079304810661),(1465,51509674085803495879067913687473897476),(1469,1837528577726980174),(1470,140203236311206),(1471,237713202851765106099821666348),(1473,1139536614571540648),(1474,38388006954232195318456352),(1475,83569393803297),(1476,1842018980395655174),(1477,15385147560759206117436),(1479,15237433991081979469849),(1480,1139548159443722414),(1481,14020088513049064284205),(1482,15385147558008279416877),(1484,945889557857517472536567668758),(1485,37783433305411992103944221),(1486,107598235323386772274618404),(1487,127008961519655),(1488,140204712763580),(1489,1139536614974202029),(1490,140204712976574),(1491,139103590547632),(1492,14093884498193632993367),(1493,12544348973408069525524),(1494,8744788131814651240580),(1495,12986944727637813633041),(1497,1646616),(1503,1013430876330582176),(1504,307037240588872628475169177628),(1507,4612122914324513988628),(1512,29319882602901320300142598),(1514,12618036865012607426579),(1524,139652338819167),(1525,1148544911861473446),(1526,26296165952668867930267652),(1527,1013431975707672733),(1529,1720444884026613847),(1530,38386900045993434027507756),(1532,1585320401457225760),(1533,240187571441019956135555612716),(1534,5772050456),(1535,210469454010749894714980565017),(1536,30829305680793252013326340),(1537,8412679160296561352741),(1544,122113313990051685577596960),(1547,11363649242107862130708),(1550,954848886466486293),(1552,27203967239142594794635270),(1553,11437373172956055117849),(1554,11437445230550093045801),(1555,10330559516384411435016),(1557,38387195256937462955900969),(1558,15237433991081509568537),(1561,954875284611965077),(1563,103374594950219900188172295),(1564,8707894651362471149736),(1566,130857723240593),(1567,38386973832966430800666646),(1569,1842007985816510510),(1571,4612122914324849532953),(1572,2109610781212689651809977171755033),(1575,11806353092076257017881),(1576,1711436585126027349),(1577,89464347903039054343864345),(1579,27204041057644087159070738),(1583,1531274456680013892),(1584,15384967400829514850329),(1585,38388006882169101775986713),(1586,11363649245956354228265),(1587,12544240880419607224340),(1588,17531453733450004876681220),(1589,10330424396850718212115),(1590,1387177408666705956),(1591,1396149973305188390),(1592,14093884496543895789647),(1593,12618144960200965808201),(1595,871608923411475771952847912968),(1596,143617668984422448746939432964),(1597,12986944723789992796192),(1598,314465485176818752197870370822),(1599,30829748429675369062522886),(1600,1819524072808636460),(1602,58488607987598038720321357927275659296),(1604,6491138615640223706682639711019045),(1605,10330568516986596392967),(1606,1012738319093439253095324467204),(1607,115465033918169381509677135),(1608,250093207855174734044971270217),(1610,14020088513049668362285),(1613,123709890871453),(1616,1148557007965921437),(1617,14093884496544365289527),(1619,15053115173532311601228),(1622,1819484489450373164),(1627,1040455772025577607),(1629,11363487112520941248532),(1630,1837538475210555468),(1632,89464532510089730620424200),(1634,140203236565190),(1635,1783494178157273166),(1641,940944446718610369150523506732),(1642,140203236565158),(1643,99135754523020228232028167),(1648,1819489987813892140),(1649,140203706310878),(1651,31133566511758590756855830),(1652,98966247743509),(1653,1148548212476879039),(1654,140202632208556),(1656,6715299436706505596949),(1658,14020088505352482988085),(1660,114859316620739711664037924),(1661,1819489987679658030),(1662,6198808639032118452264),(1663,8264952076524132671509),(1664,12617964804669790674951),(1665,13134550211474074664996),(1666,810733705034899477),(1667,8412399899736201928725),(1672,1148548760823390391),(1674,11363649248705133297709),(1675,9371648620262064889941),(1676,10847144917140509089798),(1680,309518561276394047220952432686),(1682,1842018978516606982),(1683,56831393532343114407287293854401871892),(1684,83568722632727),(1687,115464222261428487545389103),(1688,139105067114692),(1691,9371648634557662142485),(1698,93997672215712058747043860),(1701,26297272829391227653955609),(1706,8265145769249046364316),(1710,10330505457795518857223),(1712,15975344274331910160431),(1714,6287858957367055425590093871939606),(1716,1384472),(1718,1843272),(1720,8264704341708907126809),(1723,1384502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755824 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e0203dc0a9187d 0x1e2c038807b0452 0x1df2043c1db060e 0x1343a940af823a) (w 0xe841ce8815075e 0xc1c277846b11f2 0x2bc114805501e6 0x21c3ba8015013a)) (q (w 0x13600a81db00c6 0xebc02682290f65 0x54031808709de 0x21245cc404d860e) (w 0x3143ff85e51646 0x27425480a90132 0x29f2031c2350e8e 0x8a43da4087873a))) (q (q (w 0x1543f881db00c6 0x543c782350e8e 0x2c8c578404d809a 0x18e23580a911fa) (w 0x1f5c03182290f55 0x8d439e81db023a 0x1343e980150f9e 0x16f444540158812)) (q (w 0x1acc32a88490596 0x40a026c2a50d7a 0x181c4878a7d0662 0xed41ce881b1092) (w 0x2fe4325864f0caa 0x1340a98a1b0922 0x3b427884a50326 0x2984252404d88d6)))) (q (q (q (w 0x180204cc5210a46 0x3142f285ef1036 0x16e42b18a7c815f 0x2fe32a8849083a) (w 0x1af435982dd0606 0x13c424888f511f2 0x2fc359413188d6 0x16bc16540bf8d7a)) (q (w 0x6dc0434133883a 0x40c25984911436 0x212430386b902b2 0x13c4325864f0ca6) (w 0x3204099408781da 0xe8405f8a1b0c2a 0x3b42358131073a 0x2ac59140bf84d6))) (q (q (w 0x16fc12f861301a6 0x107413581330596 0x14b2069c0ed08d6 0x21c40d88490212) (w 0x11ac278864b0ca6 0x21e05f805501da 0xa94026883d00b5 0x1d1439888dd01da)) (q (w 0x2ba02dc46b03e2 0x16e02d805501e6 0x2a43d980870ea5 0x21e02a80f30146) (w 0x1acc424815b02a1 0xa940268429091e 0x1d1439888dd01da 0x7c4266805b010e))))) (q (q (q (q (w 0x13623580510452 0x14c3c080f300b1 0x7e4069405383e2 0x192c2f280c5005a) (w 0xa940d580a900f6 0x1d5c39e87ab01da 0x1c2bb8053009a 0x10340288229013a)) (q (w 0x264240404d802a 0x1ec402a80e9054a 0x3443c587430eba 0x8a404e8007009a) (w 0x13600a840d00a2 0x154074829d0901 0x1d743d8851f174a 0x3443c582f10e86))) (q (q (w 0x14e0288229000e 0x17bc32986bd051d 0x3cc05480c50bda 0x1c43eb87b900aa) (w 0x134029811d039a 0x1034028809d0452 0x1034028404d802a 0x102400a804d03b6)) (q (w 0x13607d849e802b 0xb7c599854b116d 0x27ca029c10709e2 0x23ac1ed40598a42) (w 0x1c604880c080b7 0xeaa03dc12118f1 0x28e2043c3850706 0x77403f808d00f6)))) (q (q (q (w 0x22f44928d268133 0x2602057c3bf0bda 0x22c205fc095164a 0x2bca068c10505c2) (w 0x6540ac40d38512 0x47608380550b9e 0x30e2098c2df14dd 0x1dca099c4c50312)) (q (w 0x441ef4151800e 0x1af42f7808f018e 0x3020a9c6b510f2 0x239a0acc0c5001e) (w 0x56e07981bb04da 0x1acc06280610921 0x1860548b8f0bca 0x8740ac853b0189))) (q (q (w 0x1af44a185ef1432 0x184234834f0536 0x9840dc86130c32 0x2c4c16582cd04da) (w 0xac48040618152 0x11a40ac80c50536 0x17a435c8a19043a 0x193c3298821171e)) (q (w 0x2a458980610c96 0x31c0148a6480c3 0x3352014cabb0182 0x14320b6ccc5007a) (w 0x6e4344418984e6 0x1ebc00387ac8373 0x76e077829683ab 0x183a0f7c1dd07d5)))))) (q (q (q (q (q (w 0x1794454881b109a 0x97e04483170bce 0x319a144c0190f11 0x2bea147c0530a8e) (w 0xc1419c429b89fe 0x15a446c42dd870a 0x21404b80b085e3 0x21443b40b183ba)) (q (w 0xcc61e183da85ff 0xa3a1a4c2a91545 0x6c31543858122 0x313a00dc1dd0c4a) (w 0x2c521c9c2190bc2 0x2efc19143a5937e 0xebe45f84b68757 0x16fa1dac26d19c1))) (q (q (w 0x309a1f3c081011e 0xf3c63343eb80aa 0xfd2226c3bf0d5e 0x1fc2da44598a86) (w 0xefc1d28818894b 0x12a64148cf8874b 0x22a441485d118c9 0x3d607a8296896f)) (q (w 0x2fa14bc8a90951 0x41c1a640bf84ea 0xc0c40a44a980fe 0x10ec24944c188d2) (w 0xc7402c44fd8742 0x6040c583908a1b 0x49c1f0418182d2 0xe460ee83f08317)))) (q (q (q (w 0x2a448585710189 0x49c183811087c3 0x11a41ce86268223 0x4b419680c487e3) (w 0x66426d432d808a 0x18dc1c985470daa 0x4ac53482a3043e 0x1544eb41998152)) (q (w 0x11401780c4843f 0x136e2518b328727 0x196a296c26300f5 0x1040e0453b870e) (w 0x175c2df861f014e 0xb3c16581970c2e 0x7060cb81668083 0x37606e824d01c9))) (q (q (w 0x136a072c35b05dd 0x151c1d7424d820e 0x204463083dd04b6 0x152c4f442ef90f2) (w 0xd9c57a43af8a8a 0xf7c035804300aa 0x3040fc80c701aa 0x22c2f685f3117a)) (q (w 0x129c14c89f281ab 0x107457186168533 0x136e2358adc86cf 0x206c616870f07ed) (w 0x338c27445af8152 0x16ce0d9816e89d3 0x128c27786d709ad 0x42404789c08b73))))) (q (q (q (q (w 0x14f40c685b28b7b 0x26720c6c2490a7e 0x10dc16245b388d6 0x17464988020858b) (w 0x1ea03bc07704a9 0x1ac440545f383c6 0x187e23580a90c03 0x27cc271803d0755)) (q (w 0x2572314c40f094e 0xf627084e3007a 0x18d64bf83cf0d5d 0x18fe35783cf108d) (w 0x124a321c50115f9 0x1144c745a78b4e 0x5b419146458096 0xc14610416d998a))) (q (q (w 0x3cc030430b8616 0x199e402889a80c3 0x3e22efc5df14d5 0x11fc47d40f983ae) (w 0x109a336c52508ff 0x137c2d1442785b6 0x11b41ce848a89bf 0x23c37d83d88b47)) (q (w 0x436572810c8ce3 0x23ea1bec50106f9 0x15a42d68b910366 0x94e12986108367) (w 0xbea08ac4a70229 0x185200fc01f06ee 0x16142388c8106d2 0x2fcc50285a10b06)))) (q (q (q (w 0x189431788490e16 0x23425243778aba 0x21e1c08086894b 0x18421c0c46b09a1) (w 0x2e6a0c1c2490306 0x44175424981da 0x16b62a38b3289a3 0x23a218dc31b196d)) (q (w 0x9bc3ac43d187a2 0xc8465b46118f7a 0x1cfc00387408643 0x1e1c00387888ce7) (w 0x19f63708a728ceb 0xb2c2c48197155d 0x162652e8a5f059e 0x34620bfc23f02fd))) (q (q (w 0x263a11fc3130746 0xa6a1d1c1f90b16 0xa6e27f8afd16e2 0x2fea026c3b90099) (w 0x2fe42478491085a 0x86468c821a8d07 0x19c633883de8d13 0x160a347ca3d198d)) (q (w 0xb2613682c902f2 0x1a4640581a31409 0xefc05484750439 0x1546277855088eb) (w 0x8fa0c6c1830319 0x7741e4423f8066 0xfc618183f08793 0x93210fc4ef043d))))))) (q (q (q (q (q (q (w 0x6fc28d424d89da 0xfe0df803e8a37 0x2f021a6c07f0699 0x13bc088435d86ba) (w 0x34604b80d08223 0x16f2196c0a50659 0x6e40de45bd8092 0x6f604882ee8373)) (q (w 0x7ca177c0070ef5 0xebc05f41f38ade 0x1a7645989d2875f 0x32f43758ca709bd) (w 0x157c20b858489bf 0x1f9c00387dc8d43 0xd3c3228a0a8d53 0x31ea355c46d15ca))) (q (q (w 0x349463546ad8742 0x282c02580450b82 0x3cc05488688d5f 0xd5c18f80588d63) (w 0x2cca02cc4a7129e 0x55400d8011001e 0x77409381a11216 0x328a007c1070946)) (q (w 0x4607482a50c8e 0x2c546118b7f07e5 0x6e05488211036 0x110421881270a75) (w 0x2b410d8b1507e6 0x21e4410881b07b6 0x2a41df85e70bca 0xfca18fc09103ba)))) (q (q (q (w 0x14ee0548b150a76 0x24cc024808f10bd 0x226a323c65b0cd6 0x195441489330592) (w 0x191c58a86a30d36 0x11bc0908127024a 0xa94631821d08e2 0xb32323c0a9077e)) (q (w 0xf9c5598c11076a 0x17bc32a858b106e 0x12404780c2859b 0x844164807a876b) (w 0x8740f281e30a8a 0xcf2108c2a50432 0x183a072c33f01ca 0x319a19fc3bf10de))) (q (q (w 0x4bc0b646bb877e 0x305c04683c8825f 0x1b5430486331152 0x1b1e10d816d8c6e) (w 0xefc307883907d5 0xefc4c685508da3 0x1a5c2a489d08aa3 0x244083838500a6)) (q (w 0x1b5e39688b0870b 0x1b8e4a186551911 0x17942f786bd0701 0x147c49a82b68deb) (w 0x30c0a188948e03 0x25cc35185ef0c5e 0xefc0548091101a 0xc8c0d7470f83ba))))) (q (q (q (q (w 0x262c5e8828e835f 0x20e0418968851f 0x3082191c51f0ba1 0xf7c1ed83c10786) (w 0x1c7e02a88088e33 0x63e0c7837b0a25 0x28ea1bdc46b0d21 0x1104441451381e6)) (q (w 0xc0c545469189ea 0x1cbe2358c628e5b 0x78e13081e30ba9 0x208440d83bd0431) (w 0x32546478a7c877b 0x20a440d8849083a 0x1af435a86b30caa 0x134c24847378aba))) (q (q (w 0x1adc64a449188d6 0xdea269c26d0376 0xe0235bc41d1176 0x1d4632586530d72) (w 0x2d9a3b0c43718bd 0x186433e477f854a 0x1e3e35a86ac8cfb 0x23e23cac6af069d)) (q (w 0x1e3a3cbc39d0606 0xc144d6478f901e 0xf1443e4799873a 0x140c2b0479b88ca) (w 0xd3c27d8c508ac3 0x118c56f479d8dc2 0x5fe0bf85848f3f 0xd3a3d0c835044d)))) (q (q (q (w 0xd7c2c04087810e 0x23b23d3c43b0916 0x110469047af885a 0x35720b2c16514be) (w 0x15cc12c4807814a 0x204e04a8b189013 0x2bda40fc0a114f1 0x10e43f04827894e)) (q (w 0x11ac42085d49063 0x242a419c0f31646 0x17ca371c62f0dc6 0x13c52745f383ca) (w 0x20de0488bc6906b 0x308c13985b31ac9 0x10dc0ee8b190152 0x2eac34b862f1286))) (q (q (w 0xacc16b48398122 0x1d4c3dc852704f6 0x13cc28a83af1752 0x2a741db853f0a7a) (w 0x20e43c081cf0e42 0x1a5c34685ef1092 0x24416083bf1756 0xb5c675853e84f7)) (q (w 0x16aa159c1d7076e 0x140c2a782b1169e 0x228c16c84cb098e 0xacc39480f1009e) (w 0xf7a159c2370f12 0x208443c89a514e6 0x27f4370821b0c66 0x49c56186130c32)))))) (q (q (q (q (q (w 0x15744c884a70fd2 0x300c08282b30fda 0x62412d826301fe 0x24458c8895182e) (w 0x77411b8789086e 0x75c1db8aac8567 0x73c1ed87290a86 0x18bc2f688bd0e16)) (q (w 0x1e242dd82b30c5a 0x8dc160843704f6 0x1dea13dc0910456 0x9ee13d82b382a2) (w 0x1dc21d7c1270d8d 0x9ee376840b04f6 0x5e40d382411069 0x6840b6800f02aa))) (q (q (w 0x41c27680931856 0x3092007c12703ba 0x9ea049c1dd02da 0x79a0b6c76f080a) (w 0x147c14c41798a6a 0x1e1c200878884f7 0x6244388b928533 0x8e40b68732898f)) (q (w 0x5b4207877482db 0x10140a8416d8ede 0x2a41d787de82a3 0x1f643ee81dd0002) (w 0x102c0f881d50f0e 0x546115840502a2 0x32e0a882d50195 0x1e243c088390f0d)))) (q (q (q (w 0xefc34e41518f16 0x1dc40738091086e 0x2dba16ac40b0456 0xb543ed87b1063e) (w 0x103c205822b01ce 0x10143bd81510ee6 0x8ac160840b081e 0x8e40b6876f0196)) (q (w 0x5b623582c48197 0xb163b980070eb1 0x2622065c2370195 0x9cc13181a30062) (w 0x21a40428097123e 0x25842ae84db170a 0x10dc1df846b02da 0x8e406587328063))) (q (q (w 0x21a42a1891e8197 0x32c376416d88d6 0x4ac34a81a48197 0x4ae155819d0a32) (w 0x288a0cec365146d 0x299c01441a39286 0x10dc21f8758834b 0x71e0e3877285ab)) (q (w 0xc7e56988710401 0x4544a5829b057d 0xa6e14d8450822b 0x12b201ec03d0a79) (w 0x127401e4365804a 0x10fe6238738875f 0x18bc47880d903f5 0x3665d487170e26))))) (q (q (q (q (w 0x9417d836d0a7d 0xa6a0f3c4c303ce 0xc52256c2950aa6 0x10741b3889b073a) (w 0x97440b453581e6 0x1ab450e85350d2b 0x22a432986bd1976 0x31c2f385ed0bde)) (q (w 0x14d602a80f30122 0x3f620e8cfb01f9 0x1dc412483e50f8d 0x2d4037807317d2) (w 0xf8c03c83cc80df 0x1bc17d835707d2 0x94546836d0aba 0x14fc06781330efa))) (q (q (w 0x14845a284c5068a 0x84114822d02f2 0xf441ab406f894e 0xd5c102841480e7) (w 0x1cc00682f905e6 0x1bc281850102de 0x842908ab50906 0x1da462380b7094e)) (q (w 0x3643ad400d8452 0x4cc07f877d01c6 0x254c27984c5019e 0x2c5c2ad84251292) (w 0xfa41f283e305ea 0x89c20a8301053a 0xc6c1908b010076 0x1454241800d0276)))) (q (q (q (w 0x8b41348521168a 0x3cc05b84a70042 0x1f62006c2290ed2 0x1bfc1e588491752) (w 0x8142b98ad30ab2 0x1df41ab816f0aba 0x2bf44a784f30a06 0x2ad45a28515001a)) (q (w 0x311c25380210a42 0x1dca006c2290ed2 0x3fc3be832101b2 0xc0426184c5151a) (w 0x88c0b789830a06 0x145400681ed03d6 0x841348ab5168a 0x361148769094e))) (q (q (w 0xee3b8840d0e65 0x8bc3a585b71751 0x129c5a280210a2a 0x10dc114876904d2) (w 0x1dec00687328043 0x3401d802112ee 0xa5c35a400d8ef6 0x8b42564021891e)) (q (w 0x363b58229001a 0x8a4116838908f1 0x8ac006876c8077 0x21c42c1400d8ed6) (w 0x9a4048855d0402 0x1be3dd87cb0fae 0x2b4a039c2f706ad 0x1c3f240798a8a)))))))) (q (q (q (q (q (q (q (w 0x154c125803a816b 0x8a425384ff08a2 0x33a42ae831e8077 0x1da4134877d0ee2) (w 0x15cc21140cf8eda 0x1dd420880ce81c7 0x2bf45a984f301fe 0x129c5a2822b0452)) (q (w 0x33e1a5803b0ef6 0x2f626283650179 0x126424e85330c51 0x89407141338806) (w 0x5ac1cb84e506ae 0x37424f86290756 0x3760048229094e 0x179c06389b70edd))) (q (q (w 0x1dc439980911196 0x1da412d816b01f6 0x25b43b640e381ce 0x1cc290853d036a) (w 0x8a43b4855b0ae6 0xd544ac898280e7 0x2c5c12c83d3044a 0x37407380e300e6)) (q (w 0x7c20882d90076 0x2c0f58c3309e6 0x4cc28082fb0012 0x2f4281816f00ee) (w 0x100c2078ab50452 0x107c58b4073894e 0x93c06d40dd8ae6 0x3741e984611246)))) (q (q (q (w 0x2c03b80730936 0x5bc61982fb03d6 0x7c05e85030a02 0x2ad4114840f0806) (w 0x1dec3ba803b094e 0x33c1a5822b0076 0x1dac116800d0ed6 0x3609a8bea8017)) (q (w 0x157441680b91345 0x167c1d1401f886e 0x1ce11785668077 0x1f3203cc07903f9) (w 0x1f9c33987d9070a 0xe143dd40bd8cea 0x2432067c7c30f7a 0x92404d40db9a4a))) (q (q (w 0x564060880d0a86 0x167c35e85ef10d2 0x3cc24786b31036 0x1b2c21b85e28137) (w 0x37631688bd0c56 0x1afa071c3990ba1 0x1cb408e8c530a92 0x181c6368c65085a)) (q (w 0x22a440884b711e6 0x154083864d0c9e 0x1d5c1c2875e8267 0x4ee1c287f8826b) (w 0x8820acc0190ed1 0x5ae0ef825d0542 0x14e02985470dad 0x5e6048888f03b5))))) (q (q (q (q (w 0x1d02067c0cf0e75 0x76e3f387cd070a 0x1d2a0f5c22d0ecd 0x1fec0f6c7d7070a) (w 0x147c49842238f26 0x14405e4225968a 0x33c3c140bd8ed2 0x89e1c2876e819f)) (q (w 0xd5c1d68509056d 0x7cc506854f0b56 0x2c1118b450a3e 0x1dda0f9c2290ed2) (w 0x145461e42498016 0x13cc27b83770e4a 0x41c037820102f2 0x7cc2cc8249070a))) (q (q (w 0x1dec134876703b6 0x1dc405e80cf0122 0x1da420484110016 0x8b411587750452) (w 0x2f6048877080df 0x1be3ba840f00dd 0x1ddc0bcc2270ecd 0x100c03741db8ee2)) (q (w 0x1044399406f8eea 0x1dac03781f38eea 0x1a2c4d383a880df 0x28cc66b83031a4a) (w 0x108436587090686 0x3bc2788693117a 0x1c14364893c844f 0x92639b8490845b)))) (q (q (q (w 0xa8410388870d05 0x32613480c9054e 0xd3c64087511549 0x23403f85c10b7e) (w 0x19942ae882f0192 0x3cc26d842d08d6 0x20bc3d740c984d2 0x2ea41bd8381091e)) (q (w 0x1bfc424855d08d6 0x32464a87090d72 0x16cc3df40c981e6 0x10dc62380910f92) (w 0x2eac3868ba8840f 0x311c04887c90f7e 0x1a0c63b8ae28497 0x3cc0ad80fd083a))) (q (q (w 0x14d4111424f80aa 0x88e0bc878d03a6 0xb7c278810700a5 0x1bc111873280a7) (w 0x8ac6bb8401019e 0x1dac1148769045e 0x10043bd87710016 0x1443b942238ede)) (q (w 0x1dec3b5822f0452 0x186457742238446 0x32ec1ed841d150e 0x21e442486530d7a) (w 0x17942f685ef1152 0x15142a581df0bce 0x3cc0488433018e 0x3f409c8c1684b3)))))) (q (q (q (q (q (w 0x1e8209cc6530c5a 0x24640c684af0a46 0x10a421c8593058a 0x1ae4038809f034a) (w 0x111409c85ed117a 0x13c39483b70bba 0x1fb412c80490086 0x16ec04880f303a6)) (q (w 0x19cc33a87e70fb2 0x102c202877b00a2 0x1da4037800b0446 0x1dac1178d770452) (w 0x2a941278166809f 0x194c35e8c6d023a 0x17bc45486090842 0x56c2f385eb0bda))) (q (q (w 0x195a028c4f100aa 0x15427885cf0726 0xb3c12781c0813f 0x1ae43288c6d154a) (w 0x182c30488a912b6 0x234028809f0c0a 0x1540ad81b100fe 0x102c3e6813989e2)) (q (w 0x9a462380f30fb2 0x1e243f38c030b76 0x35dc037800b099a 0x1dac1148769009e) (w 0x1f2c0838138834b 0x311c07987dd0f0e 0x100420280cf04d2 0x1bc00584cd034a)))) (q (q (q (w 0x13c115822f1aee 0x33e3b582290ed2 0x15142a4822d0b09 0x13c416f80dd18ca) (w 0x10dc20282690e7a 0x2ff43a08073020e 0x2c06787350e8a 0x13c1178d7700de)) (q (w 0x1ce3b582290ed2 0x114a067c58d0ed5 0x16fa06ec6b50e22 0x185c44d808d061e) (w 0x3744548c6d0402 0x134c35b882f085a 0x9a407984a9120e 0x1da4083846b0aba))) (q (q (w 0x21ec1b0801e8273 0x2441df82070496 0x11ac2cc83ed086e 0x15d42a58248803f) (w 0x3744548c6d18ca 0x4e406c84d3105e 0x241c21686b7020e 0x1da42ae826901e6)) (q (w 0x102c3e840dd88d6 0x133442b80dd0fba 0x1cc067801f0016 0x8a43b4822b009e) (w 0x2ea206ec06f0ed6 0x185447680fd1176 0x12c407e41398d6e 0x1d4437a831500ce))))) (q (q (q (q (w 0x10b409c839d0982 0x3cc48386650876 0x11ac2ae876904d2 0x3243c2406780aa) (w 0x1e343c387830816 0x15746bb800b099a 0x13c03980cf003e 0x1dac11487690456)) (q (w 0x19c3b6401f80de 0x1bc266801f01ba 0x13c3b5822b0452 0x31b200fc0cf00e6) (w 0x65c0b386051152 0x16c455282cf013e 0x13c4028815b0266 0x12a420587d700aa))) (q (q (w 0x1e4c3fd87e3020e 0x1cc6bb800b099a 0x8a43b48c4704d2 0x7c3b680f3009e) (w 0x1bc067876b0456 0x15427888f8803f 0x1d9c3bb83010736 0x38c380895f0ede)) (q (w 0x147c19182b708c6 0x1db4079801f15be 0x8ac6bb806f0016 0x189a005c0cf0ed6) (w 0xc74273401f8736 0x311c0ac404f8a42 0x2a9445d880a80a3 0x1be623883880cf)))) (q (q (q (w 0x17b429d8c370185 0x110421888211036 0x20641fe86250c5a 0x9a41df80a90122) (w 0x19aa039c0070ef6 0x2c541c382b503ca 0x206c2d78c8b076a 0xf7434b868d0bde)) (q (w 0x2a41df84cd1a8a 0x1104218801a813f 0xe4431f85e50202 0x1c3bd83bf07d6) (w 0x10200dc0910152 0x15042c2404182e6 0x33e5598c4e8193 0x14ea06ec0a9062d))) (q (q (w 0x104167402d805a 0x22a42f6864b03f6 0x3cc31986391042 0x106134808d00fe) (w 0x18645698b7b0b09 0x11a4414881b08b2 0x20542f385e502e6 0xcc06283e107f2)) (q (w 0x10410d8c010056 0x9a446a82a3053e 0x1fc0ee80f30152 0x4fc3b6877b011a) (w 0x7c400084cd0016 0x43bd4041816e 0x2c62071c0b703e2 0x22a4071813384d2))))))) (q (q (q (q (q (q (w 0x2a40208b1f0bce 0x78a020c76d0016 0x1045b540e3853e 0xbc0584041846e) (w 0x2d5c49581ff005f 0x77415289430c5e 0x4e620387328163 0x164c1fd800d1231)) (q (w 0x85a006c5690366 0xbe0ee8219005e 0x83c01e84990c51 0x1f6a01ec4a70016) (w 0x17cc10e40b5816a 0x543b8415b8432 0x88427d4167800e 0x23b436f8161036e))) (q (q (w 0x105c1b4838b0c2a 0x24ec2c18b3d0b42 0x1574371870b0e2e 0x14b20b0c26903ba) (w 0x8e43b6417384e6 0x7063cf877c834b 0x7343b481610ecd 0x129c5a2877d054a)) (q (w 0x2d946b4800b099a 0xc8c3be41cd8eee 0x2c14e82a503a7 0x1dc20f1cb6503e6) (w 0x1b8c35e41e5886e 0x81e648848b0f0a 0xefc103839b0105 0x147c2318771086e)))) (q (q (q (w 0x15dc2418d6915be 0x1dcc0e684ab03e6 0x2d9413481e30016 0x736399840d0826) (w 0x58442584370f0d 0x133420681cd0efa 0x1ccc0f98d690016 0x2d9413481e30ee6)) (q (w 0x73611a876882c3 0x4e609c873302c2 0x129c09c82870e91 0x35a4005820f047a) (w 0x14ba0b0cb650582 0x2c0c0b0856b0ada 0x83c11e8ba303e6 0x2d941608d690016))) (q (q (w 0x58625381390e92 0x245457e820906e9 0x83c11e81610a16 0x2d941608d690016) (w 0x1d1425381390e92 0x101c20686a882c3 0x148458187f9040f 0x88e0b081f30272)) (q (w 0x4e43fc820702c1 0xdcc11a8b82840f 0x1dec1ab850b15fa 0x88c0b081391ad2) (w 0x104c0b04223840e 0xbec27f8afc8453 0x6bc004840d0ef6 0x4e46b4820f0452))))) (q (q (q (q (w 0xd4c1aa81610016 0x101c10384a70446 0x4e43bd416182c2 0x1e1416f8786835f) (w 0x1f3402987d8840f 0x151c550828e8447 0xd045ce80470a82 0x19dc34b86cf0e2e)) (q (w 0xb7c27882a50162 0x1b3c3404229820e 0x6d429f80b109e6 0x18c449440b1820e) (w 0x5ac110826500f6 0x25c114839b0162 0x1da40ee8223010a 0x2ff427882df046a))) (q (q (w 0x1dec33a81610f9a 0x35a409c8407081a 0x7cc5b2800b054a 0x1dec0b084ab02ce) (w 0x59a058cd690272 0x1dec6b481610956 0x1ec10b41678272 0x18bc1288d1504ba)) (q (w 0x12845ce86cf1286 0x13c45b281e3168a 0x584083800b03ba 0x1df41118085012e) (w 0x10343bd86750162 0x5845fe8d690272 0x73420381670f9a 0x2c6205807b8e66)))) (q (q (q (w 0x6bc20984050ce5 0x5fa03dc07b0162 0xaac21b85811392 0x18043de86ff0d66) (w 0x1574397846b0356 0xed410840b18152 0x1bfc2f289430273 0x2c541de86a30c96)) (q (w 0x5861df82a50152 0x420b3c0a90ee5 0xa940b6416b84de 0x5fe67e879082db) (w 0x1f520d7c1ab0631 0x179426e87bb0e5e 0x1620f1c0a90356 0x1efa02cc52105ea))) (q (q (w 0x5ae2ae875b02d6 0x5b20bfc17f0f05 0x1e320b6c0a901e6 0x2d62108c7ef0032) (w 0x1abc355834f073a 0x6ec1b342179426 0x194c1a485a5189e 0xa942f285ed1092)) (q (w 0x28410b422181e6 0x3cc152822109ba 0x1db43b38771042f 0x8e10580228443) (w 0x23c410e8b9f1629 0x328c38b87131286 0x2c03d80a9054a 0x326c22380de8417)))))) (q (q (q (q (q (w 0x68c38b40df819a 0x68e1528ca30416 0x2c03d80a901be 0x20a40b3813881bf) (w 0x1c4432a89430bde 0x1efc3ec8ca30e2e 0x1ec00580df0f12 0x2a40d140df8aba)) (q (w 0x18d209cc00b00f6 0x1ef43dd87550116 0x37c0b581390f06 0x1484291816f00ee) (w 0x8cc413800b0a2a 0x8c5a2877d0aba 0x129c03d80b7082a 0xebc01e40238ed2))) (q (q (w 0xf6253800b041e 0x8242628bad16a5 0xf41ca80230012 0x83c119829b0ef6) (w 0x105425387690016 0x4e2011c07b016e 0x47c23a403d8aba 0x14544f984e30602)) (q (w 0x2d143be82a5007a 0x1f043f280b50ef6 0x2c011840f0fb6 0x1dd2011c4a700f6) (w 0x8e011803d8806 0x262203bc3ff0405 0x107450c89d514c6 0x19544a185ef1512)))) (q (q (q (w 0xedc04140df854a 0x16a401f872b0107 0x147c112854f053a 0x1ec3f280a9168a) (w 0x286432341398016 0x328c3d187171286 0x59e152855d077e 0x2fd401381930279)) (q (w 0x192c0b282c90cb6 0x18cc41088291266 0x1454273811f043a 0xa942ae820f099a) (w 0x596180846f08e2 0x328c0b386a70e2d 0xa94631816102ca 0x1e2c09c877d0aba))) (q (q (w 0x2c054877b064e 0x2d45b5807b0fca 0x1ec05b87c1082a 0xb3209cc03d0046) (w 0x262c34b822701c6 0xc0c184898f198e 0x113440e808f0102 0xefc05484f100aa)) (q (w 0x2b344b4416185be 0xee424f8bef0896 0x94c070416581f6 0x29b44af8969031a) (w 0x318c3be851f044a 0x3ec0b28463092a 0x15dc03d800b0772 0x2c5468080da81c3))))) (q (q (q (q (w 0x203c40d8ab70d76 0xefc2f385e510f2 0x1aec347898a81b7 0x3ee1848303077e) (w 0x1df410e811f16f9 0x1a4464a84df19c2 0x17fc0b086890a8a 0x2a42668d2507ce)) (q (w 0xc241818301077e 0x1a3442486971286 0x1ec07d88bd0e12 0x38438e41618016) (w 0xccc00180e18e9e 0x352c0b0844d0186 0x35b406d81c905be 0xe005807b0152))) (q (q (w 0x10841a1823301c1 0x72400183f50d3e 0xefc054876901b6 0x1ec6b682df1a96) (w 0x13dc0ad40038016 0x11bc62886a104ee 0xd3a070c0a9101a 0x28cc69280e1134e)) (q (w 0x1a4c45e86cb0e12 0x2c54680830301f6 0xefc319866f0d36 0x36c05483b509e2) (w 0x22e22680810116 0x22c40e887901f5 0x2dac3c184f100aa 0xefc00187bb129a)))) (q (q (q (w 0x1dcc207807b0016 0x8c09c87770566 0x8943be4003807a 0x8e005829d054a) (w 0x11fa001c0030ee1 0xd2c001408b8a56 0x74a001c7690462 0x13743c187910e5e)) (q (w 0x2a437680030bca 0x1df206dc00b00f6 0x36c070c3230356 0xfb420a800b013a) (w 0xc241807b016e 0xc54c8769064e 0x2765b586ed00f6 0xf2c0f482551011))) (q (q (w 0x148c02c827f02de 0x129c4138b03072a 0x2c10784010512 0x166001876900f6) (w 0x1bb41ab83590441 0x81428a850d0016 0x27402c841503d2 0xc9c241807b016e)) (q (w 0x148c3b4882702de 0x36e25380031606 0x21243298a431225 0xd3c35785e50bda) (w 0x9b4130846d1136 0x1e3c50988e3123e 0x3cc15284370aba 0x1e343c187910f0e))))))))) (q (q (q (q (q (q (q (q (w 0xc3b480db0032 0x16400586ed00f6 0x237a06dc327013a 0x21e441083d90a96) (w 0x190207dc5e70bca 0xb2c0bb8a310482 0x250c1b588491226 0x1af435a86b30caa)) (q (w 0x1abc1a786ad0742 0x153c2c884f301f6 0x2b2c270811f0852 0xdfc4b28521009e) (w 0xa641ab8a13040e 0x3cc00c82a50f1a 0xa6c14882150db6 0x105406d85770eda))) (q (q (w 0x120c3b480b700b2 0x27406683270006 0x74c00586ed00f6 0x13a2027cb6b0006) (w 0xef45c7830108c6 0x137410185e5023e 0x1d9a02cc0550152 0x2a6402c409d96d6)) (q (w 0x9ec28f809d0032 0xa7400187690b32 0x2c376807b009e 0x2c10782bc80b3) (w 0x13e376804f00b2 0x12045c7851f0bb5 0x166001807b0016 0x15402c829d01c1)))) (q (q (q (w 0x13c46984dd0bca 0x1ec05480030dda 0x8c02c40cd8016 0x133441080050c8a) (w 0x2c03d800311a6 0x17f402786ed0f06 0x31403e8644800b 0x26ac00285e501ba)) (q (w 0x1ec054800311a6 0x1d3c37687830016 0x10bc5884005809e 0x1e7c420405988ca) (w 0x1f4022861d0d12 0x17bc40d80dd018a 0x1af4359877d1286 0x1421e84b302da))) (q (q (w 0x1e0c3a783f100b2 0x2c26680a9019a 0x1ec376804f11a6 0x5ac3f540058006) (w 0x145409782950efa 0x105400282891606 0x1da403d80b70016 0x1bb419380030906)) (q (w 0xe8410b4005809e 0x1ae416584930c22 0x328c38b87150caa 0xa94469855d05aa) (w 0x27e416d821680b3 0x15402c87630fc2 0x16413d877c80b3 0x1ec376804f0016))))) (q (q (q (q (w 0xa6c0018b030a2a 0xfb400c8401064e 0xc3b4807b000a 0x5bc0f4820480b3) (w 0x1484291864306ae 0x27e416c8b53022e 0x2c0c02c87550f7a 0x1da402a8019094e)) (q (w 0xc03d86ed009e 0x166002840107da 0x5fc3be855d0021 0xa6c5a285150f22) (w 0x1ec00584a71606 0x702008c74f0f06 0x1ad44d5848f143a 0xe841ce804b13fa))) (q (q (w 0x1c0c4fc8b1d10f2 0x4410882070dfa 0xc9c24187690016 0xfb403d86ed11a6) (w 0xc027874f0872 0x1420080590f0e 0x1914572848e800b 0x21e405083a10d6a)) (q (w 0x2c3c43288a31172 0x2dac002401185be 0x1c9c0da84c8800b 0xa742318061003a) (w 0x1df428f832315be 0x1ec00580030e5e 0x143e584050fb2 0x118c0da801c809f)))) (q (q (q (w 0x2c28f8adf0a7a 0x2b2a02cc00300f6 0x20cc214830104b6 0x1643be81af187e) (w 0x8c01f8727076e 0x1f64054804f0fc2 0x2c3c387cb080a 0x2dac03d800301e6)) (q (w 0x8e00280cb10ae 0x12e200ac2950029 0x192c362809b151e 0x74021814f0296) (w 0xa742318481171e 0xc8c56f87d10942 0x1df40978b450a3e 0x2a400a81e30faa))) (q (q (w 0x102c20087850f9a 0xc079800b0046 0x32c42b8b6b00f6 0x6457f4015800a) (w 0xc3b4807b0512 0x148c4534019800a 0x129c5818827050e 0x1da400382330032)) (q (w 0x1c5a00cc0150006 0x14442d0826d01be 0x1e243be82a50aba 0x2c0c5b58b450a2a) (w 0x3cc0058437094e 0x5400c877b00f6 0x8cc144401d8006 0x1ec0018769003a)))))) (q (q (q (q (q (w 0x704358401d880a 0x2c21b83bf1612 0x5400c877b00f6 0x743b740238006) (w 0xa00ec0050046 0x1eec20287bf0082 0x1ec00280cb003a 0xec404187228047)) (q (w 0xa742318b8f0bca 0x9ec28f832315be 0x8c3c180b10efa 0x743dd84050f7e) (w 0x541ea80190ef6 0x120c03d800b0196 0x1f32001c0050006 0x1f62002c40b0802))) (q (q (w 0x1600287cb080a 0x1efa00ac4050edd 0x543b940198196 0x2dc00181f10002) (w 0x43b9401580f6 0xc03d80b703e2 0xc9c08a829a8003 0x760008401002a)) (q (w 0x1dda011c9870001 0x541938179003a 0x8dc001807b0046 0x165c283894a807f) (w 0x255c214825b0b26 0x77407982a50022 0x543ba876d0122 0x8f401180010806)))) (q (q (q (w 0x7c4005820f007e 0x1ddc03d80b70006 0x15c40fa4011803a 0x18ca011c04b0b62) (w 0x263c34483c3091a 0x22c201fc5fd13fa 0x30a027c10f0b5a 0x11402cc6390bda)) (q (w 0x7744fe803f16ae 0x201fc3850122 0x343a64061807a 0x2c8458784290ece) (w 0x440c862d117a 0x18404880110efa 0x1ec0058003070a 0x1d32041c01505be))) (q (q (w 0x443be808b1192 0x99c5d085930002 0x1df42b4808304b6 0x2b7a041c0030022) (w 0x420084031aaa 0x15a42c980611742 0x164c48d80110efa 0x443be808b0ad2)) (q (w 0x10a4006408b8002 0x22f45908b0f0eaa 0x9f440c87830c5a 0xb7c041808b04b6) (w 0x400a800b070a 0x1ec04880110efa 0x743bb80610006 0x600084010ee2))))) (q (q (q (q (w 0x305a006c08d0045 0x9744ab4011890e 0x2340838c00802b 0x17544ab89550142) (w 0x31fa00ec1dd054a 0x30c60b819b0056 0x250c2f7862f1086 0x272c13982630d46)) (q (w 0x2441df83a507ea 0x1f943f787db0152 0x311c00c402383ba 0x1db2015c7e50fb2) (w 0x43bd40618196 0x208415a85ae8107 0x7741d288190c4a 0xf6c1b1853a8117))) (q (q (w 0xefc05684191162 0x208404881dd0e1e 0x18b445e86251036 0x14400c409b912a) (w 0x2c266809b0fca 0x1dec202840f00f6 0x41c25583270002 0x13d426840198006)) (q (w 0x19640a484bb0972 0x2084365863b0436 0x189431580430092 0x41c0ee8c170022) (w 0x31621d85868163 0x3384066c0cb10ad 0x31417584bd09ee 0x16fc31d81730cb2)))) (q (q (q (w 0x1c2c61180ad0436 0x18ac31788210d96 0x1f6c08381dd0c4a 0x2342a1840b081e) (w 0x2a42a383c70162 0x43bd8019000a 0x1ec001800b064e 0x7ec13480cc815b)) (q (w 0x43bd81dd015a 0xc9c00c8003020e 0x2b7c3be40ad8016 0x7744b9846308d6) (w 0x103c20587db0006 0xc9c00c80050152 0x2c6056800b00f6 0x206c1fa85cb07e5))) (q (q (w 0x4940b982510c4a 0x2340248010818b 0x12a407980cc8023 0x2b40588011018a) (w 0x6400287db0152 0x1ec00581dd099a 0x43bd840b081e 0x542002c003064e)) (q (w 0x9a44d28857046e 0x19ec0f7857b0afa 0x198c3198821094a 0x8fc18984a10432) (w 0xfcc180838709ca 0x77410784cd07ea 0x1dec202840b081e 0x47c00183270002))))))) (q (q (q (q (q (q (w 0x46005807b0152 0x2c64085826318fd 0x66c2fd84a503fe 0x250c3178c230d12) (w 0x77426680110d46 0x1400180010ef6 0x46005807b0152 0x1bc00cc0410f0d)) (q (w 0x103c03d84cd0046 0x43bd84050816 0x2c00284ab0006 0x8c01980108047) (w 0x103c015807a8023 0x43bd84050816 0xb2015c003064e 0xf6c20c80c30882))) (q (q (w 0xb643c80a90122 0xb400cc0190fb5 0x18cc31c85ed124a 0x8c008821b12e6) (w 0x774266802b0152 0x103c03d800b0006 0xc9c000877b0816 0xefc00c4011800a)) (q (w 0x1ec00280110056 0x62002c40b081e 0x4603d840b081e 0x22c13482370f81) (w 0x1bc3c587ef094e 0x103c03d800b0022 0x1400180010ef6 0xb6404f40118056)))) (q (q (q (w 0x3fc3f78b53094e 0x1334048809b00de 0x103c03d800b0006 0x1419380010ef6) (w 0x102c3b8802b0022 0xf7c19a8492800b 0x311c3b64011818e 0x261c041800300f6)) (q (w 0x8e1c287708033 0x1004001823703b5 0x1312015c07b000a 0x1400181f103ce) (w 0x2d04385402d894e 0x13cc4c8858101fe 0x7743be802d0aba 0x1ec04884a70016))) (q (q (w 0x2d14016c4370006 0x1004041813f130e 0x1e1a020c02b094e 0x1045a28237005a) (w 0xac25384010106 0x663b9803d0032 0xa9465188bb1549 0x29400e402b8aba)) (q (w 0x236c15285d5033e 0x77407982690056 0x26449386c2803b 0xae04680a90c26) (w 0x11436189270d11 0x18f2016c0a90096 0x137c08f851506fe 0xc2438a89751752))))) (q (q (q (q (w 0x1b0c4c78925004e 0xfb426686190c26 0x187c15582a90152 0x11ac2ae86ff0f4e) (w 0x23403f81ab0d66 0x9cc0be8582804f 0x9c01680c28083 0x179423580a9099a)) (q (w 0x1042eb85fb0c26 0x15740d586ff0c4a 0x187c15482ab03ba 0x18e42ab876c804f) (w 0x1dc40548091015e 0x197400d817a805b 0x120c204876f005a 0x2c03d8019000a))) (q (q (w 0xaea00dc77d0006 0x189401380410056 0x6ac15482ab0dfe 0x15740ee846b0c3e) (w 0x1403d80030eea 0x20c3be800b0032 0x1cbc3dd40278036 0x6c01380cb0f9e)) (q (w 0x64002807b0016 0x266200dc77d0106 0x83c11b815d00ea 0x141f6812f0002) (w 0xfdc1808b7d0a3e 0xa746118639124a 0x277c2318003044a 0x2c0548b450a9e)))) (q (q (q (w 0x9e00d807b0032 0xe3c1dd818f0071 0x14f41b88539092e 0x8f409e8aed05a6) (w 0xc045be81ad004e 0x308c31c892507ee 0x8944ef829d08c6 0x4bc5a2851f0a9e)) (q (w 0xc0f880b7041e 0x2a41f680050002 0x1ec00c801b0016 0x77415289568003) (w 0x1635085888007 0x2e2938b510b55 0x199a00cc42d0f35 0xb3c2a581df032e))) (q (q (w 0x7f4342842d154a 0x22a42e2881b0ca6 0x9a42f385e50bda 0x227c17f401b81e6) (w 0xae1348970804f 0x179c00d843b0b89 0x3cc00d80c6805b 0x157c21689068037)) (q (w 0x10614087688073 0x46a037c1f10479 0x8243b4407b83e2 0x22e14887688107) (w 0x33fa04cc9030ed1 0x7c4682409b83e2 0x2b608c8768813f 0x1652009c0130ed1)))))) (q (q (q (q (q (w 0x43ef40b183e2 0x31608082008187 0x77410d81a718d1 0x36e2a384d4819b) (w 0xf6a06ecd3111b1 0x16410d40db81b6 0x38604683b280b3 0x40448b82a90199)) (q (w 0x182410f80cd820a 0x3ee312862b1042 0x43e06180070fd1 0x13623b844b0099) (w 0x193c40d85e90075 0x9ac640403b8c96 0x18544d5803b16ce 0x10f4217846b01da))) (q (q (w 0x263c51782ac8077 0xa8464086130b16 0x2d9c135841d03f2 0x3b401d87510dea) (w 0x1f4156403b88d6 0x22a4414807880fb 0x15bc23e85a880f3 0x263c5fc89aa822b)) (q (w 0x16a08bc08d0172 0x330202dc8a910f2 0x2bac1ed41198202 0x18b431788bd0e16) (w 0x47e3658d028237 0x4964ed81830a71 0x7fa097c12304e1 0x7f209cc143132e)))) (q (q (q (w 0x2440a24117822e 0xbe048802e827b 0x51616d83a10671 0x120a4cb3b0efd) (w 0xa5a002c38304d2 0x9a467a8b8b096a 0x71a0a5c829086e 0x33444a41518812)) (q (w 0x5462018150819b 0x1cfa0adc0010ef1 0x11ea0aecc1d013e 0x47c34941618152) (w 0x47e58782df09d6 0x3f2034c06905dd 0x4c20b2c4cf0b7e 0x10e4398413189d6))) (q (q (w 0x5ae05089b082cf 0x5b616a88310ec5 0x1fb20b7c9e70f59 0x1bda003c7e3000e) (w 0x1240d8417389fe 0x106c0b24049811a 0x5de32a85ef0c1a 0x22c44ee82b905d9)) (q (w 0x53c0a3865f086a 0x1ac1e182a10376 0xb3c07e8a1d03c2 0x10c02481650596) (w 0x189446081b100aa 0x22a432686b9117a 0x80431685ed0182 0x20c23c404381e6))))) (q (q (q (q (w 0x12c4fe810c80d7 0x1ae406380c10966 0xb640a440838bda 0xd441aa845e821b) (w 0xce019833c828f 0x1d5a0a4c1e50ef5 0xbba0a7c7cb0872 0x8ec3b341798ec2)) (q (w 0x5fe117876a82fb 0x1b1404b88c10791 0x60e33f81d90342 0xb3c15081bb0c31) (w 0x63620e8c430596 0xb5a0c7c1d10321 0x43f441918562 0x67e5c387748337))) (q (q (w 0x6f20d0c47d1271 0x1c443285e70852 0x1c607982df0122 0xbba0d1c97f05dd) (w 0x102c00941a784f2 0x476278811c8027 0x1e20d5c4690f2d 0x2b4360407984d2)) (q (w 0xc601882ee815b 0x2db20d6c55d1a5d 0x128c67381310af2 0x10843d2876716d6) (w 0x340c19f869f0daa 0xefc307869b1022 0x4c616f82ef09d6 0x1d9a0d7c1c50ecd)))) (q (q (q (w 0x4fc03d415f82be 0x1be09f806e80f7 0x2e72016c2690059 0x4fe25189ef1186) (w 0x20aa0dac2690a21 0x6f61d0843b09f2 0x2c5451d835b0d31 0x1a5c35186bd02f2)) (q (w 0x2b9c1668081011e 0x2a458983bf01c6 0x250c4fa41c181e6 0x17e02f837c838b) (w 0x71e1f383310b7d 0x32c3df84050f75 0x1d1c11c87c48393 0xcc0aa41d18002))) (q (q (w 0xce3378605008e 0x33e2023c43719e9 0x1a5c45e862f0e12 0x3c152809282ab) (w 0x1c2c0648a268127 0x326312862f1182 0x1fcc12d80ff02e5 0x77409981fd03fe)) (q (w 0x74e13186488267 0x6ec5598ce118dd 0xc444e18c8a83b3 0x42c25c41db814e) (w 0x9cc27b899b09ee 0x78e235859a83c3 0x163c04c836f0015 0x2e2b485051742)))))))) (q (q (q (q (q (q (w 0x79623e844f0365 0x1c6208ac11506ad 0x9403d412d825a 0x1f8409d8748804b) (w 0x79e621834e8277 0x24e20f4c685103d 0x141c67641e583ca 0x246c1ab859708fa)) (q (w 0x1b603682430cda 0x4520f7c43f0f61 0x44a005c66d0016 0x2a440b580bb0bee) (w 0x2e540ce80468177 0x20a46698b8a8227 0x297c33e4115886e 0x20a421b80471716))) (q (q (w 0x98c520404784d2 0x2c293809882d7 0x28458f400b85e2 0x1dea04cc5bf07ce) (w 0x7a458f419d8016 0x7a607981dd14d2 0x1cfa0f8cd170fc5 0x10e43a6416782ce)) (q (w 0x7ee0c68aee83f3 0xe84244818d069d 0x77c00a418d88ce 0x19b40f28844802b) (w 0x22ac508889a83bf 0x164c2b5825b04ca 0x3cc5ff801504b6 0x64e03281930122)))) (q (q (q (w 0xa9416585e1005d 0xa940c9873283cb 0x1dac3be81dd080e 0x13a0c9c1eb03be) (w 0x10d40c9404f85d2 0x2d620c9c4290856 0x77e236839d0a2e 0x1b6438b8a971451)) (q (w 0x79400141ff8d7a 0x64e0c989868007 0x3b43bf80830ca5 0x21140d081b28107) (w 0x20c3f140ed8cda 0x1cfc1338c1d01da 0x5f40b781f90eb2 0x10a4202814f03d6))) (q (q (w 0x261a041c4010326 0x64e3bd816f886e 0x17bc0b240838106 0x7fc44d41658caa) (w 0x1bc409c81230c5e 0x13b408385bd1382 0x1c442d241a193ba 0x188c1618ae3097e)) (q (w 0x27740d081b71566 0x3cc021826504ba 0x7ea021c4ed020e 0x17b42f7865303fe) (w 0x3b43f141a181e6 0x130a0dbc4010fc2 0xafc2a7850f004a 0x6843fd402589fe))))) (q (q (q (q (w 0x13bc02a80f3018e 0x9468387d10e8a 0x1014076806502d2 0x68406341698852) (w 0x68607984ef00aa 0x1cf20b4c1690ef5 0x2f420f2c0530086 0x23044ad803305ba)) (q (w 0x186c36286cd1022 0x79404883d70e7a 0x13b408384350856 0x101407681ed0946) (w 0x152c36b40338852 0x7962768107049a 0x101c0b480330ef5 0x27c0d087308067))) (q (q (w 0x7c40a784070872 0xcc0b680ed080a 0x5bc0ad898707aa 0xce01e84290106) (w 0x20e01283850fdd 0x1fbc2c7854f030d 0x1f3c04183850a0e 0x5243ba4083880a)) (q (w 0x3c11587ac813f 0x3e5fe80c30fba 0xe143a381830e71 0x94000822b0eee) (w 0x94007817b01a6 0x7243b680d302f6 0x10a4200803307da 0x3ee09380fa801f)))) (q (q (q (w 0x3e200800f013d 0x6da04fc2730189 0x34c01287fb070a 0xfb407681c90f92) (w 0x31601984290aee 0x314076817b0f91 0x59a062c0330852 0x1cec3a58ca10802)) (q (w 0xce0198429018a 0x31630d80550df1 0x1dd400780330325 0xe744368c70801f) (w 0x101c201800e8067 0xf0c1e0830a801f 0x98c139861281a7 0x53e1d08ae48293))) (q (q (w 0x263c0a489071212 0x15740ee8ac3065a 0x5264fe814882cf 0x1ad40a988790165) (w 0x6541d081e68167 0xb2c48984930b46 0x194c35e892b118a 0x17b42f788211092)) (q (w 0x5a615280f30bca 0x2b9435c83a10925 0xb2c4a389fd0ca6 0x5b615280f30baa) (w 0x1af424780050925 0x17b42f788290ca6 0xd6c37d40058bce 0xf6c1ef8493002e)))))) (q (q (q (q (w 0x22a443c86bd112a 0x5e04885e70bde 0x22a443c8995182d 0x226c08e8aa882df) (w 0x27c0e9858109fa 0x22a441486090d7a 0x11b42f385eb0bde 0x15438f80c708ce)) (q (w 0x293c0ab409f8aba 0x18dc414860902d6 0x62c56184ef0c66 0x15740ee84c7024e) (w 0xe7432a818c823b 0x24ec48489070e16 0x55a0b5c2690aba 0xc1437d4187932e))) (q (q (w 0xb6c2a385df09ae 0x22f41ef892f05c2 0x204c31986d30c5a 0x25604a81dd00b6) (w 0x1ad41d08c8514dd 0x21e445c87990d96 0xb7c275810b0d26 0x168a08fc11f161e)) (q (w 0x4b20c5cc7110d6 0xa9449581df005e 0xa5c0808114805f 0x31c02280b2822b) (w 0x250c2f78879005e 0x169c24986bd0d6a 0x284c1a7402f81e6 0x3cc15281690d5e)))) (q (q (q (w 0x286434a8a78808b 0x2ce0ee89430c5e 0xf7a096c9d90319 0x25ec1ed418d9222) (w 0x179c2f288791182 0x64e45180c70652 0x10841ed80d31509 0x6342f385eb10f2)) (q (w 0x49c06640d380aa 0x34a066c62f1286 0x29438c418d8326 0x47407081488327) (w 0x77407d8b191586 0x2c3a070c55d00aa 0x36a07dc7db0136 0x33409386970db2))) (q (w 0x52602d899281b7 0x3a6048826701d2 0x63602a818d018d 0x1ffc3fe801d0fed) (w 0x311c3f1401d8e8e 0x36c3ee41959002 0x1ad450e80428343 0x87)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,231),(1,314462765019847563847076847648),(2,84931650950845872663339040),(3,1144053407936053374),(5,1148557008570081332),(6,30528070408622418444886021),(7,14429167669),(8,58492928527077281821234017083974688788),(9,1148557008569966644),(10,2398355985198288732180),(11,46691100973483384027893929944524464134),(12,4612122917624860950560),(13,20771276762515151198313905717109751816),(14,42208100602912531636905288088152367157),(15,63169953166600872457928726),(16,309514329740872973494287368224),(17,7821874390950945824793),(18,9335083946569523175465),(19,8052371654595078839079812725096469),(20,6896712542192339286123809593303060),(21,4612100396326712680468),(22,5699666614769359649473808560234516),(23,1416237532560621639661485315849165053773422612),(24,4685909891720541544480),(25,314473646016451016044577366048),(26,3800421132487614603289),(27,31133308234798268361678855),(28,4612122919274396745760),(29,2576106208142118839890548996939801),(30,1761376),(31,540389502233939234672094438806726587392004),(32,139100906020916),(33,311299758790416403823493594049323456505939816245043220),(34,172879561151477788463843169268807496015897),(35,8458074319959292453412463599534124),(36,18135842833758628912242693),(38,1148541614735728785),(39,31435797935118356612022277),(40,564538440425052069116923682841),(41,3726625148993387438100),(44,16624574865259053319356424),(45,15384998935372755279892),(47,69219120677191388044173457),(48,589888),(49,38387195238940657437827097),(50,139102986289309),(51,314474552489441271389002047513),(52,4685909891720541708343),(53,9335083942173356630068),(54,1148557007630295197),(55,864791194214244393),(56,42038944987389951777354750123716059158),(57,252566065287064981705584975897),(58,105565935550637),(59,36890438121090861197796418195944579080),(60,15385147566805177770004),(61,774709854475821097),(62,3468379716619109343251),(65,5132004293360325078770406127902745),(67,8276109586725004828985677803298892),(69,139100905775156),(73,38387195256937462955843609),(74,141574580417177669806435175992830825119773),(76,8215069165220513699564082417418244),(77,8264825944947502260245),(78,426024),(79,21104029974474171549829188373790793748),(85,1787976884513071108),(86,9408979010356273168436),(87,129660504269983906628026388),(88,7084410015748688412725),(89,589386175041676916766307126649909126832132),(90,1139533865390080096),(93,49183545462245299576906760018397945877),(94,116551789518869),(95,4612068869479248314397),(97,14227914836),(98,2089338275129462904356425829654548),(100,6267574083974059259697620790468649),(101,1581128),(102,1072094461216324197931559493657),(103,1000352269387117550816654073881),(104,25692699261630871540932613),(105,46691242977587406332416607242458177556),(106,8701401335782853755795872046882841),(107,257515709381291294091886362632),(108,2576175537922622588514282166984740),(109,172881721390404424268943285705681416691732),(110,139103590449340),(111,71947041447388937276398729787085160473),(112,1416267478405831646892168193092321519998238736),(113,4611978784842451255318),(114,6653432566578965862610439078215684),(116,27808430090392116425596936),(118,140204712886487),(122,11806353092076122742801),(124,869299194304897169),(125,6896573926457844499195319305183285),(126,122113314269277611119419424),(129,89464348029149190027550728),(134,3995949158008944925021685810438169),(135,1139537163924963430),(136,31133049917338539434254358),(137,38094623734682178902118509133009380527667413401604),(138,69293392386899705629063422469372026921),(139,32156470468085616536329460516289913459701316730886),(140,89464532510094128935411720),(141,93394131737687874129592340),(142,1416267478405831646892168193092321519796879368),(143,172884047519109688019327719477293204373524),(146,1148557009174233277),(149,8620910540316525224013882622099503),(150,46691709458153916396193545915008983081),(151,6247237191708650112672660593999878),(152,3800484190580992712726),(153,762640283467540913182038466580),(154,564561109960881122918252380185),(155,89462466222551896017911816),(156,6247237189592697886953732162265092),(157,623990696393653794982947364905),(158,84627943648315083336130577),(159,257522661737848336671320621092),(162,99135754568062822179741766),(163,1008927826794635420),(164,227806659116024778670662123528),(165,126035128835760413234176053),(167,14610393316863330885705),(168,2072801),(169,13023815693936053395461),(170,12581242458804897357860),(172,8412152194057900466201),(173,102),(174,954848893110493205),(175,11879620648),(176,28412966809694823700963348),(177,29319919527907518755242016),(178,8782597814798151888433700071948294),(179,1416267478405933105984628027383019670262136836),(180,5699671564715943531081832650416153),(181,2576175533993429144272856221556768),(182,21103462054620126217443973329011810308),(183,126034243351505879311917076),(185,139103590383780),(187,589390163111124138332913788712963226673170),(188,1531277205459083332),(189,1581096),(190,1253416),(191,1253430),(192,139653413183653),(193,314467903544966815519147991081),(194,1744968),(195,49183545469672335312847274702786330628),(196,11363757328498919055401),(197,38387896242242555535286345),(198,18278994567684829549066188538784194580),(199,8707732500884695056524),(200,9408708775685859410080),(201,6896247071901348141792026574381076),(202,628949710105595895423336620057),(204,2089328375840462830992616904319001),(205,14362132566),(206,1148543813490278452),(207,123155503390753),(208,20828762383838132220859938339397113108388372488212),(209,1531271707766267929),(210,1253440),(211,12986944728738264948768),(212,255046176679795866753950859272),(213,31435650370187261385113608),(214,115464222261430136812830767),(215,11879702568),(216,18135842811238431282331656),(217,140204712902876),(218,38388006873149807222235168),(220,222853690697250034379781521457),(222,37782510878124768871424032),(224,2535556245424212833295324724666393),(226,15976028907791496699926),(227,122416283436329223074136068),(230,1253428),(231,10330613552982870097937),(232,6845628440),(234,1139528367697477686),(236,122112945055167462204842022),(237,31133049957863237821300743),(239,38387195238936259928244256),(240,37783433336941040000999469),(241,103367843513969610435272711),(242,31133566480222945857052692),(244,29233489781398231726437662924015126709490277318660),(245,1499176),(247,554652149333016023876988485685),(249,786456),(250,11363649242107861958661),(251,1139548158973821085),(257,18740379517029239962648584),(262,26296350433634148407255060),(265,257519336601526065335468851208),(271,89464311009554755215458329),(289,1148557005885464733),(291,13134568225872583925796),(293,5152261935697389953410177455005721),(299,4649007398023202455628),(303,255041944922882352690147565590),(316,12987070831177568526368),(321,257515709381291294091886379016),(322,139101174472756),(326,15385147558010427047996),(343,1783478785128718412),(345,14362312789),(351,139105000005852),(355,108202661339699891323461673),(360,140204712665277),(371,688200),(375,8322211925),(382,232759023736076107084845989908),(383,1787975784867209222),(406,31132533327436932286980103),(411,1008921229388414992),(417,99135643779503741924089881),(419,786504),(420,1720444884026351671),(421,1744992),(422,3209972179399069605907),(423,224306412503116),(430,37480131907821365780660252),(444,13208364209916566986790),(450,3726625148993387438105),(454,232759023736076107085114449942),(466,26297272838395678129823769),(487,2793753),(504,3579060206902842753046),(510,4612100396326712680473),(524,1531276106215890964),(528,3481929),(531,12544222866021097775177),(548,250085952787434856848778534932),(550,250090185208498719256916205588),(555,3457034750764152313174613684825386224296443908),(569,4649011904371877331020),(572,1139536614034833596),(615,10330415394599735599109),(620,108202919607636518030991401),(621,38388006895682650913603616),(622,10330505466592283009046),(638,12987070831176427577376),(647,139103590695076),(648,38388006873149807557795872),(649,106390084249001693230407705),(653,31434469571377318393446417),(664,15052980062794308763721),(678,1842001386330562566),(680,255041945365640247503338283028),(683,93696436884977388666396697),(688,125908041441425),(690,3468379728164182761491),(718,1535794549719973938),(721,12987079838376689000521),(728,10330415389651463372805),(730,216055242866692),(732,255046176163273530137538510873),(735,222652312633348),(736,224851335888900),(737,15385147564608570695757),(739,1744982),(740,213858904293420),(742,1581110),(748,213861052039244),(758,3514649),(759,3547417),(760,26297162171439285639913479),(764,1648378493358686257),(769,2109625644049759195789689912344598),(772,3481897),(774,3547433),(777,217707194990636),(778,222657145061452),(779,222105241501740),(781,13134545706772720951337),(787,29319919505397767626555414),(791,3547445),(802,1787969185918369801),(810,3547457),(814,1843284),(818,3468379739159299039239),(820,945889557857517472536567668761),(824,841827035144207538489986850822),(828,224307217989731),(844,31133160660864922755940356),(850,762589200042650530363560067078),(852,1139536064413335652),(854,12986944723789791436832),(855,123622995615123214654767129),(860,3514721),(861,12544240881519320178708),(872,255041945365640239257001074710),(883,9371972920119111884869),(886,1581108),(887,1860053722890649650),(889,1139540462392541341),(899,257520848017045989606123896840),(908,102762089251001896586608646),(911,240188780772654411993527296020),(918,99135754568063921825587208),(936,11843381705806361255968),(970,5679297543922090788354788400824345),(974,1010273924621870119213886701612),(1025,12618036868861838114889),(1026,12618036870511105556559),(1027,10330505474288394600455),(1030,1540282755446382614),(1032,3416421),(1034,28412966809682178847457288),(1036,11363577188362450542617),(1037,3383639),(1038,2109586025132282222282367259844616),(1040,3383607),(1041,2547993),(1042,18740379584583234373206036),(1044,3416445),(1051,4612122914324513988633),(1059,1531274456680013844),(1060,3383679),(1063,31133566511758590756855849),(1064,1067469668241670228),(1068,5637734424),(1070,140204712886460),(1074,27808430103891370167156756),(1082,314463067251302467504370524185),(1084,3416405),(1085,29319919527918515348176916),(1094,109953914445833),(1101,3320765255823988736044),(1102,1008923977698181205),(1103,3800421137435417001991),(1105,27808430103891370167140360),(1108,3416373),(1116,29319845709414273399390228),(1118,3514709),(1120,3383655),(1128,15237582613719651172374),(1129,864776896871931929),(1137,38388006873149807692054560),(1138,1499188),(1148,257520848090832965900962103304),(1154,89464237222577360865640473),(1155,37783433305411993916112928),(1156,37783433305410893599178784),(1161,11806488200064608370720),(1164,139100905914525),(1170,3514711),(1179,15973351505),(1183,38387896201692564689485856),(1185,3547447),(1187,29319919527907518889558048),(1192,1540282755446382662),(1203,140202632265900),(1214,6715317487940734992405),(1219,1761364),(1221,12544240884268099321929),(1223,218254266122244),(1227,31131795439656287464644612),(1233,37783433354950489835978772),(1237,217709342736460),(1244,29319845686869884097691656),(1248,257506036793989633953746812936),(1254,267426484283635815526437519368),(1258,10330424401798990340103),(1266,31133234447846165530722324),(1272,140203706032305),(1274,11438129865658947002390),(1275,9298185943824139460677),(1277,140204712902846),(1278,1787959290313760772),(1289,4685909893919564873760),(1294,12987079838376621940768),(1296,314466089898014508338383159316),(1301,7424248318089640411994315257593902),(1322,25390246441303524251942918),(1326,114859759342597481028755488),(1327,1711436584052072507),(1332,11437445232199360462895),(1346,99135754491495030974652441),(1347,115465402853049207104331808),(1365,4021840617514879008812),(1369,1819489987478298665),(1372,257511175503540295367743766536),(1375,19647332235236435579535368),(1376,19647184611749197334495236),(1383,139103590383803),(1393,1824027674583752780),(1399,1837521980522930254),(1410,1842020078028251140),(1415,12544240884268099248148),(1417,4612122917624860639254),(1428,140202833731774),(1429,11363577191111095369757),(1433,257522057164172478927826354196),(1441,93091900179186579986096153),(1458,524312),(1465,51509674085803495879067913687473897476),(1476,1842018980395655174),(1491,139103590547632),(1495,12986944727637813633041),(1497,1646616),(1514,12618036865012607426579),(1526,26296165952668867930267652),(1532,1585320401457225760),(1544,122113313990051685577596960),(1550,954848886466486293),(1552,27203967239142594794635270),(1554,11437445230550093045801),(1571,4612122914324849532953),(1572,2109610781212689651809977171755033),(1579,27204041057644087159070738),(1586,11363649245956354228265),(1592,14093884496543895789647),(1593,12618144960200965808201),(1598,314465485176818752197870370822),(1600,1819524072808636460),(1606,1012738319093439253095324467204),(1617,14093884496544365289527),(1622,1819484489450373164),(1629,11363487112520941248532),(1635,1783494178157273166),(1648,1819489987813892140),(1656,6715299436706505596949),(1661,1819489987679658030),(1665,13134550211474074664996),(1672,1148548760823390391),(1682,1842018978516606982),(1684,83568722632727),(1691,9371648634557662142485),(1706,8265145769249046364316),(1712,15975344274331910160431),(1720,8264704341708907126809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755824 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x3820bdc17b0ed9 0x1f7a04fc09f01e2 0x40e887f7070a 0x1a5c28b819281c3) (w 0x24406681a100b2 0x1d143fd87dd00aa 0x1f8a0c9c12703ba 0x1cfa049c3850126)) (q (w 0x64c049874b0306 0x265c30489048127 0x112417181750bd6 0x3140d889c1018e) (w 0x1dda062c055020e 0x1a5c38c40238046 0x13bc06d80cd0a2e 0x77402a8059014a))) (q (q (w 0x2543b240cd824e 0x200423c825b0516 0x32c2778987019a 0x256200815b024e) (w 0x188204fc09f0fc5 0x65c0e18105038e 0x87c0ab88bd0232 0x18b408d8c25039e)) (q (w 0x206431985e70c0a 0x16405284ef00b6 0x16609381dd00aa 0x25404f80cd0ef9) (w 0x256200815b0196 0x47204fc28b08f1 0x1f840b380f10172 0x307403f87e3013e)))) (q (q (q (w 0x56c04a8091011a 0x1ccc20080cb00aa 0x3842778092812b 0x173420080cb012a) (w 0x332049c17b001e 0x1fd43ed87b10136 0x4201822b0fe2 0xe143d940958196)) (q (w 0x100404a409f8ee2 0x2542018742812b 0x1db40bd800f0126 0x25616884788127) (w 0x145406989f1126d 0x13bc02a818d018e 0x3fc304821e819b 0x140c612818f0c6e))) (q (q (w 0x3e40c8829d00ba 0x39c078871b03ae 0x96c13a874d019a 0x32c3b8809100b2) (w 0x2543bc877b0ed6 0x32c01180010456 0x5ec00784010e66 0x8e3b6803d0126)) (q (w 0xc3fe825b08f1 0x43ff87df036a 0x5b40258abe80b3 0x17607987e3054a) (w 0x179c35a88bd0021 0x17440c805b0c5a 0x1f8a008c1dd01e6 0x44048808d02da))))) (q (q (q (q (w 0x1abc298401183ba 0x5a40178a1303be 0x1f844008091054a 0x11e4134805d81e6) (w 0x3cc02c801104b6 0x40f587b480b3 0x1640f5876a8127 0x1dc202cc3ed0802)) (q (w 0x1eaa04ac77b188e 0x11e40f5825b0006 0x1f5c3e58c470faa 0x10041f680f300b2) (w 0x150c28b8ca28007 0x22f440383db0e32 0x189431688490bda 0x420187f10266))) (q (q (w 0x3361fe877a80b3 0x26c02c81eb0f61 0xc3fa87cf0fb6 0xe39984030802) (w 0x3cc38f812d018d 0x3cc4dc839d00aa 0x2f605e805980aa 0x2f43f180910291)) (q (w 0x154079847904b6 0x162069c4010006 0x3cc0b587e10122 0xc069819501b7) (w 0x14da069c76f0802 0x179c294813d066e 0x1174227805b06ae 0x13fc041825b1232)))) (q (q (q (w 0x154074875d08f2 0x33420187db0f9e 0x100406987db0136 0xe39980030806) (w 0x22e401f814f1441 0x1f7c16f800d0122 0xa940ee80f30fee 0xbc1d08044807f)) (q (w 0xfc0ef87710122 0xbe15280f307da 0x1eb40498cf1023d 0x3cc000802f0f66) (w 0x7a2017c1eb0aee 0x19544a1862f03ea 0x11b400b80290d2e 0x209400a8a21014a))) (q (q (w 0x1eac04881dd054a 0xbc3e987d10f96 0xc20080f30002 0x3584309401583d6) (w 0x2c3c43289fd0d2e 0x1b9c132825d001a 0x1fec00881dd0122 0x1ffc3eb87b90fc6)) (q (w 0x3cc00081eb002a 0x72008c0030802 0x5607981b500ba 0x5e3d681ef0f6d) (w 0xa9c1d084671135 0x242448381e10542 0x9a42ae88e30316 0x1f743f084a309d6)))))) (q (q (q (q (q (w 0x24408f87f8803b 0x54049801d188e 0x1f5200ac0f30002 0x65200ec7cb188e) (w 0x1004008801d002a 0x2ca008c00307da 0x250c460812b0216 0x1a34349804f1666)) (q (w 0x26c0ee82a50d2e 0x3ec25184eb05be 0x1f3c3f887db0f62 0x100c0f587ef0fea) (w 0x4420080030002 0x3c05e80118e66 0x10a00ac0230802 0x2440f2816f05ca))) (q (q (w 0x543e987d10f96 0x4400180010aee 0x8c20080f3001e 0x5406d801c802b) (w 0x100400780230022 0x1f8c1c287fa802b 0xc20080150fae 0xf400780230022)) (q (w 0x1d405840038e66 0x2e9c0af84ca8023 0x27ec6aa836f06e6 0x49429389190022) (w 0xb04076847909fe 0x460f584010906 0x563ef8c470ff9 0x4620080110129)))) (q (q (q (w 0x2844a1862f08ad 0x3403880298d2e 0x1ddc19684eb161e 0x24407981dd0ede) (w 0x1de43b8876b005f 0x219201fc00103d6 0x27dc587800d0052 0xcb40488c470ff2)) (q (w 0x5c3b880f303ba 0x540f5801d0906 0x10040008011007e 0x4e40a68378801b) (w 0x18b41008cbb1656 0x1543e9875701aa 0x179c36984cf018e 0x57428a877100b6))) (q (q (w 0x13fc036825b024a 0x1004079800108f2 0xb04006806f0956 0x1eaa008c401012a) (w 0x1de43b8802f013e 0x4400684010002 0x5e00780230006 0x1dc409a888d01d1)) (q (w 0x34200801700da 0x3c01180030022 0x4ec0288770802f 0x340088017003a) (w 0x8c001840107da 0x1014399803d001e 0x153417e4003880e 0x3633283f1069e))))) (q (q (q (q (w 0x6a007c02d0181 0xabc1a786450a9a 0xc1c079801908d2 0x3cc133838c8023) (w 0x206c239880c802f 0x2d0c1d28625061a 0x135a00dc2ef04d2 0x1524369862f025e)) (q (w 0x68c05f805b0d2e 0xefc04882750886 0xb42d8401d85de 0x34582854d0096) (w 0xcc332843b069e 0x3cc2ae846b09b6 0x3cc007400d84d2 0xd3c2a6871e801f))) (q (q (w 0x1a8a011c3a106ba 0x28c0118c7302ca 0x11ac332881511f2 0x13bc0d5830705de) (w 0x2172011c0f300aa 0x121400240298486 0x15407984dd0506 0xb61508ac0800b)) (q (w 0x78c5fc8a550c35 0x5dc35186bd0d9e 0x1fc048810709da 0x116c014402f81e6) (w 0x6ec08380468053 0x58c01086b5032e 0x9a421b81a7128e 0x41c0aa402185de)))) (q (q (q (w 0x52c08940339316 0x25c1348829051a 0x35a01ec4370056 0x414024403f80aa) (w 0x1f2411c874a8087 0x58c053802c808b 0x1534298402d928e 0x58419683f10c4e)) (q (w 0x184a023c1dd0152 0x1fc4c78011037a 0xcb40cc80e3011a 0x9a40ee80a9041a) (w 0xe84383401181e6 0xc3b940498876 0x4440d28d288097 0x9c4f2404f83ba))) (q (q (w 0x9e1df81dd0156 0x18ca00ac0150fe1 0x6245b986dd022a 0x227c09380c9004e) (w 0x25c13483bf03ba 0x4da013c84f0056 0x3d45b981d900ae 0x193431986050ba6)) (q (w 0x49c01e85bf0b6a 0x9a41df81dd113e 0xf604b8085188e 0x10c422080a90035) (w 0x61c0fe401b87fa 0x17ac08088a90c12 0x4f428d80430bce 0x13bc04880ef037e))))))) (q (q (q (q (q (q (w 0x71435e405180aa 0xe8427e84631212 0x2c4c1a780470876 0x15e054830707e2) (w 0x250c38b86690ee9 0x12c2ab8639124a 0x153c287405b82f6 0x7c29e405d857e)) (q (w 0x6cc29381af08c6 0x3cc3a6845b03ee 0x12c054825f060e 0x1dec3ba856902f6) (w 0x105402d815b0efa 0xb9c05b8003064e 0x3cc5898046803f 0x1ffc3fa83070022))) (q (q (w 0x67c10640118152 0x15a023c269016e 0x3cc0ad832d0a9a 0x5ec134804b03ba) (w 0x12c00880470eea 0x1dc40c2817b0002 0x19743b5805b003e 0x9a443a401183d6)) (q (w 0x5ec025876b05de 0x6c039401f8022 0x2d0c054862d015e 0x1dac1778c470122) (w 0x440bd804b003e 0x6e6b882ee8023 0x32008c1eb0021 0x6e2006c3070032)))) (q (q (q (w 0x195438a82cf18e2 0x189c1fb86a3124a 0x3c046807f0d32 0x136c21d80390aba) (w 0x11ac03382a104d2 0x1de401a876a801f 0x7e00880010096 0x211c542839f198d)) (q (w 0x1a6c34f88790842 0x7c065806e808f 0x16200fc011016e 0x15e04482670076) (w 0x9202cc22b003d 0x13fc22d86f30526 0x16602c876c80b7 0x3cc00680570045))) (q (q (w 0x56c02c834b001b 0x1a92011c04b0022 0x1e438a8119035a 0x249432a860d0c5e) (w 0x15e13486a30d36 0x1f401d80430059 0x11ac0798267002e 0x40428b80d8802f)) (q (w 0x16fc30b8699069e 0xa9c150843b160a 0xe402180a3014e 0x9a4007806709b6) (w 0x612007c46b01e6 0x8ac3e240238046 0x52016c01f0002 0xc02c800d021e))))) (q (q (q (q (w 0x8c008804b0002 0x1724343400d8906 0xd7c1d3826304e6 0x3c428c8517106e) (w 0x92c2ae89a310f6 0xefc0488031086e 0xc3e287bd05de 0x11ac01185990002)) (q (w 0x5600680cb0096 0x5c40b184290049 0x3c3f08c811566 0x8c00087df001a) (w 0x4423580f30042 0x9600a82a10096 0x1ae42a28563022d 0x1d4449f88d11152))) (q (q (w 0x94325864d0ca6 0x159402185bf01fa 0x401087df006e 0x11ac00a80f30046) (w 0x1ea012c04b0022 0x3740b982f30302 0x1f2c2cc802504b6 0x1f7c006800f0fc2)) (q (w 0x3cc01080230002 0x12c00a801108d6 0x14fc0e58064804b 0x91c1db842909e6) (w 0x1af43678727091e 0x13b401781770a36 0x159401286a9020e 0x5c00787590fc2)))) (q (q (q (w 0x3cc01087df0f96 0xc235800d002a 0x8c02580110002 0x3e0a880b4801b) (w 0x206c4608c73010d 0x15401f80c70bca 0x3da00ac30709de 0x31f400e8803008e)) (q (w 0x263c2fa830709de 0x76c17085c1002a 0xb6c36880a3077e 0xb43b880910aa2) (w 0x34007877b0022 0x18401180030096 0x560118770801f 0xbbc63e80571005))) (q (q (w 0x76c05184ef077e 0x2440ad86d10aa2 0x12c02a8015077e 0xd1a007c00f0022) (w 0x3232006c00f001a 0x196433085d9078a 0x206c2108bd501ca 0x17942f583a1073a)) (q (w 0x31402180c701ae 0x13bc02a808901d6 0x2052007c267060e 0x160798055000a) (w 0x565828049069d 0x9a400c8043000a 0x3c3b2805b1002 0x15400687fb0356)))))) (q (q (q (q (q (w 0x44277805901e6 0x5e025815b060e 0x440ad800f00b1 0x16c3bd400f8096) (w 0x1d7a00ec0110e9a 0x7c00e87f90052 0x10c0d58014803b 0x1541348019000a)) (q (w 0x5c3f1400581e6 0x3c00e4015801a 0x56c2778307000a 0x54025801100b2) (w 0x265c63240058ee2 0x3e306862f0206 0x19dc36c872d1455 0x16fc3758cfb001e))) (q (q (w 0x48c094808d0b82 0x128c0d480c5069a 0x1540068005020e 0x44277805901e6) (w 0xd2c025815b060e 0x110c07440058ee2 0x36006877c801f 0x5659485251a21)) (q (w 0x541ab845500bd 0x14438d83b9009a 0x343ba874d0eee 0x3c0ad855105b2) (w 0x2440298269188e 0x12c02a800505de 0x1602c801f0022 0x6a006c771030a)))) (q (q (q (w 0x14006876f081e 0x2d94002c0590096 0x3e0028732801b 0x742008c771081a) (w 0x5f43994015809e 0x120c193889c802f 0x66008817d0006 0x1ffc18384ef004d)) (q (w 0xbbc21b8001008a 0xc002877300d2 0x1dcc00a80188037 0x55200ac0050006) (w 0x109c109821b0286 0xabc24483ef18ae 0x304431982ff08ca 0x2142df82690c9a))) (q (q (w 0x17c406884370056 0x541df81dd0032 0xc3b9801105de 0x5e42af859c803b) (w 0x122c1d083291356 0xac17f8303003a 0x17c400a82ef086e 0x441df81dd0032)) (q (w 0x7635a80030ee6 0x744a88145055d 0xbbc21b802b05fe 0x77400c85f1002a) (w 0xc3b98011077e 0x1bba00ec69b0cde 0x118c1f7868d13ea 0xcbc195848b02f2))))) (q (q (q (q (w 0x7e1778437077e 0x109c19d814d02a9 0x11a415784891842 0x7400f895108ca) (w 0x19bc34d86b51822 0x45433c864d0c66 0x16fc5c482690036 0xbfc36e80d1010a)) (q (w 0x5417784370056 0xefc0ee80190be2 0x6e00187730022 0x29a4402851d09b1) (w 0x1a6c369830709de 0xcc08a801b0c66 0xac17f86dd0dca 0x642f8801504d2))) (q (q (w 0x10dc1df81dd00d2 0x44001877305de 0xf540018414802b 0x6400a817e8033) (w 0x5600883270906 0x7ca00bc005002d 0x1f4a002c005002a 0x1eaa00ac0010826)) (q (w 0x5401e822f0826 0x1400680170056 0xbbc0078775086e 0x104400880030ee6) (w 0x160e68003801e 0x2b3a006c0030139 0x32b2007c0030082 0x4610e82190242)))) (q (q (q (w 0x4442a4854b0c05 0x13bc6948307024e 0x343a383d510b2 0x562e3840d0002) (w 0x102c00bc0350edd 0x1de42e3800d002a 0xc472876b0002 0x17e200cc771002b)) (q (w 0x9141a48127150e 0x244c1658ab303b2 0x6e37480f3054a 0x123c24984671555) (w 0x28743ca401d950e 0x1c5c00e8580803f 0x9b406f86bd0e16 0x76079855d0a22))) (q (q (w 0x297c52e8ce1019d 0x17bc41489d50132 0x1af435a81530caa 0x194c00d402181e6) (w 0x17942f688211092 0x168c356801f15c6 0x1cca00dc0f3091e 0x18c003401f800a)) (q (w 0x1f8420280130ee6 0x32c00a80c30f7a 0x1dca003c003064e 0x1c1778013880a) (w 0x1edc20281d4800f 0x1e00f8015000e 0x1f8c19282a500ed 0x1f6417d80ad0012)))))))) (q (q (q (q (q (w 0x15540a383731aaa 0x234c093803500aa 0x143c02e84cb0f7a 0x1ac142808b013a) (w 0x1f2c3f08479001e 0x120c25580c310a2 0x2600180150002 0x132c3eb810d0ead)) (q (w 0x1ac005825b0116 0x543ea847909fe 0x2e00182ef0ee6 0x1854357882303b1) (w 0x3e079843515de 0x228c35e860d0175 0x294610800f0036 0x77c1018c490142))) (q (q (w 0x1543fe812709de 0xc15280f31426 0x194c35c801a801f 0x17412d84290596) (w 0xa94007847900d6 0x3cc00a80010956 0x228a007c0030016 0x10a469b801b85b2)) (q (w 0x1ac02e808b0996 0x54400847909fe 0x3c0ce8003016e 0xbbc3b9800b00aa) (w 0xc00680f30012 0x2600186ed0eda 0x25f446980550035 0xa1404e84cb0852)))) (q (q (q (w 0x13fc035805d0116 0x1eb43d587b708f2 0x2dc00a80070012 0x72003c003003e) (w 0x2e3be8009886e 0x4c007c1c10ef1 0x1db400c8001001a 0x1c3b583270196)) (q (w 0xf3c20c4013803e 0x12ac005401b818e 0x1814414879c8017 0x29405d81bb1a4a) (w 0x259c14e82031572 0x1c6c12b85610036 0x1ab41cd839d08c6 0x13bc2898279175e))) (q (q (w 0x3cc3bc8021024e 0x1542558009086e 0x2c20a83ed0006 0x120c00c800d0ede) (w 0x2600a80b70002 0x1db4005c0030dd9 0x7c00980070012 0xc47240078ed6)) (q (w 0x4e00181588013 0x1dd2001c00317d9 0x1ccc2088007800e 0x6e2018006802b) (w 0x43b980170ef1 0x5400d800d081e 0x1e004876b000e 0x243d440158eee))))) (q (q (q (q (w 0x21e42e18670802f 0x21e400186ba8037 0x4fc36984430212 0xe1638131109e) (w 0x1439980130ee9 0x100c003800d07da 0x340e08012800b 0x2ecc3ba80070032)) (q (w 0x4e00c80050566 0x1fc40cd800f0e8d 0x1415980010026 0x1dac00c800d0826) (w 0x213c3b7400f8012 0x1dcc3ba8437002a 0x6400780050566 0x1db40008779001a))) (q (q (w 0x4e0028772801f 0x1d1401a840f0fa1 0x3c00087f70822 0x7600680070026) (w 0x3a00fc40f001d 0x49c00140218822 0xe006801909da 0x74001801f0edd)) (q (w 0x6400282b30026 0x40c67080108047 0x331c00d86330c0a 0xc0c18485bf131e) (w 0x113440e8081011e 0xacc16f84f100aa 0x2a400e8005077e 0x8c00784110e8e)))) (q (q (q (w 0x6400680130002 0x3c00f87d2801f 0x1cca007c0010046 0x50468140118042) (w 0x15fc32a8811059e 0x273433b866f0172 0x1541a185510b72 0xacc427830705be)) (q (w 0x5425184ed000a 0x6400680130022 0x1eaa006c01f0ede 0x4c4007801f0012) (w 0x640098015001a 0x1eea004c0010ef2 0x1f0c1598003003e 0x243df80010f8a))) (w 0x5c0038019000a 0xb0012 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h58 h59 h64 h79 h116 h120 h122 h123 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u124 := (R (R (R Z3978 u15 15) u60 60) u79 79)
  have u108 := (R (R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124) u128 128)
  have good : Claims4 f s2755824 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4167,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1314 u28 28) u58 58),(R u124 (R u108 Z2252 108) 124),Z3506⟩,⟨Z463,Z1533,(R Z2430 u79 79),Z3668⟩,⟨Z894,Z1765,(R u120 Z2791 120),Z3874⟩,⟨(R u85 Z1103 85),(R u37 Z1959 37),(R (R Z3179 u58 58) u64 64),Z4018⟩⟩,⟨⟨(R u65 Z69 65),(R u92 Z1368 92),(R u101 Z2313 101),Z3550⟩,⟨Z515,Z1557,Z2488,Z3722⟩,⟨Z941,Z1811,(R u120 Z2838 120),Z3902⟩,⟨(R u21 Z1143 21),Z2022,(R (R Z3233 u59 59) u64 64),Z4042⟩⟩,⟨⟨Z146,(R u21 Z1452 21),Z2346,Z3602⟩,⟨(R (R Z588 u28 28) u44 44),Z1606,Z2586,Z3773⟩,⟨Z990,(R Z1844 u44 44),(R u57 Z2923 57),Z3930⟩,⟨(R Z1205 u56 56),(R u57 Z2070 57),Z3327,Z4070⟩⟩,⟨⟨Z372,Z1504,Z2380,Z3641⟩,⟨Z721,Z1727,(R (R Z2641 u116 116) u123 123),Z3817⟩,⟨(R u21 Z1044 21),(R u37 Z1909 37),(R u57 Z3112 57),Z3954⟩,⟨(R u57 Z1245 57),(R u108 Z2144 108),Z3424,Z4122⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u92 Z1325 92),(R u124 (R u108 Z2261 108) 124),Z3512⟩,⟨Z471,Z1541,Z2444,Z3690⟩,⟨Z899,Z1774,(R u120 Z2795 120),Z3878⟩,⟨(R u85 Z1108 85),(R u37 Z1970 37),(R (R Z3184 u58 58) u64 64),Z4024⟩⟩,⟨⟨(R u1 Z90 1),(R u124 (R u92 Z1424 92) 124),Z2329,Z3566⟩,⟨Z522,Z1566,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3742⟩,⟨Z946,Z1819,(R u120 Z2842 120),Z3908⟩,⟨(R u85 Z1157 85),(R Z2035 u56 56),(R (R Z3258 u123 123) u128 128),Z4050⟩⟩,⟨⟨Z155,(R u85 Z1475 85),Z2358,Z3613⟩,⟨(R (R Z642 u5 5) u15 15),(R (R Z1628 u28 28) u64 64),(R Z2592 u122 122),Z3778⟩,⟨Z999,(R Z1867 u116 116),(R u57 Z2927 57),Z3938⟩,⟨(R u120 Z1217 120),(R u57 Z2083 57),Z3334,Z4078⟩⟩,⟨⟨(R u1 Z411 1),Z1513,Z2387,Z3649⟩,⟨Z789,Z1732,(R Z2646 u123 123),Z3824⟩,⟨(R u85 Z1060 85),(R u37 Z1913 37),(R u121 Z3132 121),(R (R Z3964 u15 15) u79 79)⟩,⟨(R u121 Z1268 121),(R u108 Z2158 108),Z3434,Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1352,(R u124 (R u108 Z2268 108) 124),Z3519⟩,⟨Z475,Z1545,(R (R Z2460 u44 44) u64 64),Z3710⟩,⟨(R Z906 u17 17),Z1785,Z2799,Z3882⟩,⟨Z1128,(R u101 Z1987 101),(R (R Z3206 u122 122) u128 128),Z4032⟩⟩,⟨⟨(R u1 Z103 1),(R u124 (R u92 Z1433 92) 124),Z2335,Z3572⟩,⟨(R Z534 u15 15),Z1583,Z2554,Z3756⟩,⟨(R Z959 u17 17),Z1825,(R Z2858 u117 117),Z3918⟩,⟨(R u85 Z1169 85),(R u120 Z2049 120),Z3317,Z4056⟩⟩,⟨⟨Z159,(R u85 Z1484 85),Z2367,Z3617⟩,⟨Z683,(R u92 Z1633 92),Z2613,Z3784⟩,⟨(R Z1010 u28 28),(R u101 Z1889 101),(R u121 Z2940 121),Z3944⟩,⟨(R u120 Z1223 120),(R u121 Z2109 121),Z3341,Z4106⟩⟩,⟨⟨(R u65 Z440 65),Z1517,Z2399,Z3654⟩,⟨Z795,Z1750,Z2663,Z3835⟩,⟨Z1076,(R u101 Z1934 101),(R u121 Z3144 121),(R (R Z3970 u15 15) u79 79)⟩,⟨Z1288,(R (R Z2191 u44 44) u59 59),Z3441,Z4134⟩⟩⟩,⟨⟨⟨Z61,(R (R Z1364 u28 28) u59 59),(R u37 Z2287 37),Z3525⟩,⟨Z480,Z1549,(R u108 Z2472 108),Z3716⟩,⟨Z929,Z1799,Z2824,Z3895⟩,⟨(R u21 Z1133 21),(R u101 Z2000 101),Z3211,Z4038⟩⟩,⟨⟨(R u65 Z126 65),(R u124 (R u92 Z1439 92) 124),Z2342,Z3578⟩,⟨Z566,Z1597,(R Z2563 u58 58),Z3762⟩,⟨Z980,(R Z1839 u44 44),(R (R u120 (R Z2907 u116 116) 120) u128 128),Z3924⟩,⟨Z1190,(R u120 Z2057 120),Z3321,Z4064⟩⟩,⟨⟨Z164,Z1496,Z2372,Z3632⟩,⟨Z714,Z1712,(R Z2619 u59 59),Z3792⟩,⟨(R Z1015 u28 28),Z1905,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3950⟩,⟨Z1229,(R (R Z2138 u44 44) u58 58),Z3410,Z4114⟩⟩,⟨⟨Z455,Z1525,Z2414,Z3661⟩,⟨Z817,Z1758,Z2773,Z3861⟩,⟨(R u21 Z1080 21),(R u101 Z1939 101),Z3166,(R (R Z3974 u15 15) u79 79)⟩,⟨Z1305,(R u108 Z2198 108),Z3495,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u92 Z1315 92),(R u124 (R u108 Z2255 108) 124),Z3508⟩,⟨Z466,Z1536,Z2435,Z3670⟩,⟨Z896,Z1770,(R u120 Z2792 120),Z3875⟩,⟨(R u85 Z1104 85),(R u37 Z1960 37),(R (R Z3180 u58 58) u64 64),Z4019⟩⟩,⟨⟨(R u65 Z70 65),(R u92 Z1369 92),(R u101 Z2320 101),Z3559⟩,⟨Z516,Z1558,(R u57 Z2490 57),Z3724⟩,⟨Z943,(R Z1813 u97 97),(R u120 Z2839 120),Z3903⟩,⟨(R u21 Z1144 21),Z2026,(R (R Z3234 u59 59) u64 64),Z4043⟩⟩,⟨⟨Z149,(R u21 Z1455 21),Z2348,Z3603⟩,⟨(R (R Z589 u28 28) u44 44),Z1608,(R (R Z2588 u116 116) u122 122),Z3774⟩,⟨Z992,(R u108 Z1846 108),(R u57 Z2924 57),Z3931⟩,⟨(R Z1206 u56 56),(R u57 Z2074 57),Z3328,Z4071⟩⟩,⟨⟨Z400,Z1507,Z2382,Z3644⟩,⟨Z722,Z1728,(R (R Z2642 u116 116) u123 123),Z3820⟩,⟨(R u21 Z1046 21),(R u37 Z1910 37),(R u57 Z3117 57),Z3959⟩,⟨(R u57 Z1248 57),(R u108 Z2145 108),Z3427,Z4123⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u92 Z1328 92),(R u124 (R u108 Z2263 108) 124),Z3514⟩,⟨Z472,Z1542,(R (R Z2456 u44 44) u64 64),Z3696⟩,⟨Z901,Z1775,Z2796,Z3879⟩,⟨(R u85 Z1109 85),(R u37 Z1972 37),Z3194,Z4025⟩⟩,⟨⟨(R u1 Z91 1),(R u124 (R u92 Z1427 92) 124),Z2330,Z3568⟩,⟨Z528,Z1571,Z2541,Z3746⟩,⟨Z954,Z1821,Z2849,Z3909⟩,⟨(R u85 Z1159 85),(R u120 Z2043 120),(R (R Z3259 u123 123) u128 128),Z4053⟩⟩,⟨⟨Z156,(R u85 Z1478 85),Z2359,Z3614⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z1629 u28 28) u64 64),(R (R Z2593 u116 116) u122 122),Z3780⟩,⟨Z1001,(R u37 Z1873 37),(R u57 Z2928 57),Z3939⟩,⟨(R u120 Z1218 120),(R u121 Z2096 121),Z3335,Z4103⟩⟩,⟨⟨(R u1 Z421 1),Z1514,Z2388,Z3651⟩,⟨Z790,(R Z1734 u33 33),Z2650,Z3825⟩,⟨(R u85 Z1062 85),Z1931,(R u121 Z3137 121),(R (R Z3965 u15 15) u79 79)⟩,⟨(R u121 Z1274 121),(R Z2168 u122 122),Z3436,Z4131⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1353,(R u124 (R u108 Z2269 108) 124),Z3521⟩,⟨Z477,Z1546,(R (R Z2461 u44 44) u64 64),Z3712⟩,⟨(R Z908 u17 17),(R Z1788 u33 33),(R Z2804 u117 117),Z3883⟩,⟨Z1129,(R u101 Z1995 101),(R (R Z3207 u122 122) u128 128),Z4033⟩⟩,⟨⟨(R u1 Z104 1),(R u124 (R u92 Z1435 92) 124),Z2336,Z3574⟩,⟨(R Z538 u15 15),Z1586,Z2557,Z3758⟩,⟨(R Z962 u17 17),Z1828,(R u120 Z2888 120),(R (R Z3919 u15 15) u79 79)⟩,⟨(R u85 Z1170 85),(R u120 Z2051 120),Z3318,Z4057⟩⟩,⟨⟨Z160,(R u85 Z1487 85),Z2369,Z3618⟩,⟨Z690,(R u92 Z1638 92),(R Z2615 u59 59),Z3786⟩,⟨(R Z1011 u28 28),(R u101 Z1891 101),(R u121 Z2941 121),Z3945⟩,⟨(R u120 Z1224 120),(R Z2112 u97 97),Z3352,Z4107⟩⟩,⟨⟨(R u65 Z443 65),Z1518,(R Z2406 u15 15),Z3656⟩,⟨Z796,Z1754,Z2753,Z3840⟩,⟨(R u21 Z1077 21),(R u101 Z1936 101),(R u121 Z3150 121),(R (R Z3971 u15 15) u79 79)⟩,⟨Z1293,(R (R Z2193 u44 44) u59 59),Z3456,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1365 u28 28) u59 59),Z2299,Z3540⟩,⟨Z484,Z1552,(R u108 Z2474 108),Z3718⟩,⟨(R Z930 u81 81),Z1801,(R (R Z2829 u53 53) u56 56),(R (R Z3897 u15 15) u79 79)⟩,⟨(R u21 Z1140 21),Z2011,Z3227,Z4039⟩⟩,⟨⟨(R u65 Z129 65),(R u124 (R u92 Z1440 92) 124),Z2343,Z3579⟩,⟨Z567,(R Z1600 u79 79),(R Z2565 u58 58),Z3763⟩,⟨Z982,(R Z1840 u44 44),(R (R u120 Z2909 120) u128 128),Z3925⟩,⟨Z1193,Z2059,Z3322,Z4067⟩⟩,⟨⟨(R Z271 u5 5),Z1500,Z2374,Z3635⟩,⟨Z718,Z1723,(R Z2620 u59 59),Z3810⟩,⟨(R u92 Z1017 92),(R u37 Z1906 37),Z3105,Z3951⟩,⟨Z1235,(R (R Z2140 u44 44) u58 58),Z3412,Z4115⟩⟩,⟨⟨Z459,Z1529,Z2416,Z3663⟩,⟨Z818,(R Z1760 u97 97),(R (R Z2776 u53 53) u56 56),Z3866⟩,⟨(R u21 Z1081 21),(R u101 Z1941 101),Z3167,(R (R Z3979 u15 15) u79 79)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u108 Z2201 108),Z3500,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u92 Z1316 92),(R u124 (R u108 Z2257 108) 124),Z3509⟩,⟨Z469,Z1539,Z2437,Z3672⟩,⟨Z897,Z1771,(R u120 Z2793 120),Z3876⟩,⟨(R u85 Z1106 85),(R u37 Z1961 37),(R (R Z3181 u58 58) u64 64),Z4022⟩⟩,⟨⟨(R u65 Z71 65),(R u92 Z1372 92),(R u101 Z2322 101),Z3563⟩,⟨Z520,Z1560,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3735⟩,⟨Z944,(R Z1814 u97 97),(R u120 Z2840 120),Z3906⟩,⟨Z1154,Z2029,(R (R Z3236 u59 59) u64 64),Z4048⟩⟩,⟨⟨Z150,(R u21 Z1456 21),Z2353,Z3608⟩,⟨(R (R Z590 u28 28) u44 44),Z1609,(R (R Z2589 u116 116) u122 122),Z3775⟩,⟨Z993,(R u108 Z1849 108),(R u57 Z2925 57),Z3932⟩,⟨(R u120 Z1215 120),(R u57 Z2076 57),Z3331,Z4072⟩⟩,⟨⟨Z401,Z1511,Z2383,Z3645⟩,⟨Z723,Z1729,(R (R Z2644 u116 116) u123 123),Z3821⟩,⟨(R u21 Z1050 21),(R u37 Z1911 37),(R u57 Z3118 57),Z3960⟩,⟨(R u57 Z1251 57),(R u108 Z2154 108),Z3432,Z4124⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1339 u122 122),(R u124 (R u108 Z2265 108) 124),Z3515⟩,⟨Z473,Z1543,(R Z2457 u44 44),Z3707⟩,⟨Z902,Z1782,Z2797,Z3880⟩,⟨(R u85 Z1111 85),(R u101 Z1985 101),Z3204,Z4026⟩⟩,⟨⟨(R u1 Z92 1),(R u124 (R u92 Z1429 92) 124),Z2332,Z3569⟩,⟨Z532,(R Z1577 u15 15),Z2548,Z3749⟩,⟨Z956,Z1822,Z2850,Z3911⟩,⟨(R u85 Z1166 85),(R u120 Z2045 120),(R (R Z3260 u123 123) u128 128),Z4054⟩⟩,⟨⟨Z157,(R u85 Z1481 85),Z2361,Z3615⟩,⟨Z671,(R (R Z1631 u28 28) u64 64),Z2594,Z3782⟩,⟨Z1005,(R u37 Z1879 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z3940 u15 15) u79 79)⟩,⟨(R u120 Z1221 120),(R u121 Z2100 121),Z3337,Z4104⟩⟩,⟨⟨Z429,Z1515,Z2390,Z3652⟩,⟨Z793,(R Z1735 u33 33),Z2651,Z3830⟩,⟨(R u85 Z1066 85),(R u101 Z1932 101),(R u121 Z3138 121),(R (R Z3966 u15 15) u79 79)⟩,⟨(R u121 Z1277 121),Z2170,Z3437,Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1358,(R u108 Z2271 108),Z3522⟩,⟨Z478,Z1547,(R u108 Z2462 108),Z3713⟩,⟨Z922,(R Z1791 u33 33),Z2806,Z3885⟩,⟨(R u21 Z1130 21),(R u101 Z1996 101),(R Z3209 u122 122),Z4034⟩⟩,⟨⟨(R u65 Z117 65),(R u124 (R u92 Z1436 92) 124),Z2340,Z3575⟩,⟨Z554,Z1588,Z2560,Z3759⟩,⟨Z969,Z1831,(R u120 Z2889 120),Z3922⟩,⟨Z1182,(R u120 Z2054 120),Z3319,Z4058⟩⟩,⟨⟨Z161,(R u85 Z1490 85),Z2370,Z3619⟩,⟨Z697,(R u92 Z1644 92),(R Z2616 u59 59),Z3789⟩,⟨(R Z1013 u28 28),(R u101 Z1895 101),(R u121 Z2942 121),Z3946⟩,⟨(R u120 Z1227 120),Z2117,Z3380,Z4112⟩⟩,⟨⟨(R u65 Z449 65),Z1519,(R Z2408 u15 15),Z3658⟩,⟨Z797,Z1755,Z2770,Z3841⟩,⟨(R u21 Z1078 21),(R u101 Z1937 101),(R Z3155 u117 117),(R (R Z3972 u15 15) u79 79)⟩,⟨Z1294,(R (R Z2194 u44 44) u59 59),Z3471,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z1366 u28 28) u59 59),(R u101 Z2304 101),Z3545⟩,⟨Z504,Z1553,(R u108 Z2479 108),Z3719⟩,⟨(R Z932 u81 81),Z1808,(R (R Z2830 u53 53) u56 56),Z3900⟩,⟨(R u21 Z1141 21),Z2016,Z3231,Z4040⟩⟩,⟨⟨(R u65 Z130 65),(R u92 Z1441 92),Z2344,Z3598⟩,⟨Z570,(R Z1602 u79 79),(R Z2566 u58 58),Z3764⟩,⟨(R Z983 u81 81),(R Z1842 u44 44),(R (R u120 (R Z2910 u116 116) 120) u128 128),Z3928⟩,⟨Z1196,Z2064,Z3323,Z4068⟩⟩,⟨⟨Z287,Z1501,Z2375,Z3637⟩,⟨Z719,Z1724,Z2636,Z3813⟩,⟨(R u92 Z1020 92),(R u37 Z1907 37),(R u57 Z3106 57),Z3952⟩,⟨(R u57 Z1239 57),(R (R Z2141 u44 44) u58 58),Z3415,Z4116⟩⟩,⟨⟨Z460,Z1530,Z2420,Z3665⟩,⟨Z819,(R Z1761 u97 97),(R (R Z2777 u53 53) u56 56),Z3868⟩,⟨(R u21 Z1083 21),Z1957,Z3168,(R (R Z3980 u15 15) u79 79)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u108 Z2205 108),Z3501,Z4152⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u92 Z1317 92),(R u124 (R u108 Z2259 108) 124),Z3510⟩,⟨Z470,Z1540,Z2439,Z3689⟩,⟨Z898,Z1773,(R u120 Z2794 120),Z3877⟩,⟨(R u85 Z1107 85),(R u37 Z1969 37),(R Z3183 u58 58),Z4023⟩⟩,⟨⟨Z88,(R Z1393 u123 123),Z2325,Z3564⟩,⟨Z521,Z1562,(R u121 Z2516 121),Z3739⟩,⟨Z945,Z1818,(R u120 Z2841 120),Z3907⟩,⟨(R u85 Z1156 85),(R Z2034 u56 56),(R Z3237 u59 59),Z4049⟩⟩,⟨⟨Z151,(R u21 Z1458 21),Z2354,Z3610⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1627 u28 28),(R (R Z2591 u116 116) u122 122),Z3776⟩,⟨Z995,(R u108 Z1855 108),(R u57 Z2926 57),Z3933⟩,⟨Z1216,(R u57 Z2080 57),Z3333,Z4077⟩⟩,⟨⟨(R u1 Z408 1),Z1512,Z2385,Z3647⟩,⟨Z777,Z1730,(R (R Z2645 u116 116) u123 123),Z3823⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1912 37),(R u57 Z3124 57),(R (R Z3963 u15 15) u79 79)⟩,⟨(R Z1256 u17 17),(R u108 Z2156 108),Z3433,Z4125⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1341,(R u124 (R u108 Z2266 108) 124),Z3517⟩,⟨Z474,Z1544,(R (R Z2458 u44 44) u64 64),Z3708⟩,⟨Z903,Z1783,Z2798,Z3881⟩,⟨(R u85 Z1112 85),(R u101 Z1986 101),(R (R Z3205 u122 122) u128 128),Z4027⟩⟩,⟨⟨(R u1 Z102 1),(R u124 (R u92 Z1430 92) 124),Z2333,Z3570⟩,⟨(R Z533 u15 15),(R Z1579 u15 15),Z2551,Z3752⟩,⟨(R Z957 u17 17),Z1824,Z2851,Z3917⟩,⟨(R u85 Z1168 85),(R u120 Z2047 120),(R (R Z3262 u123 123) u128 128),Z4055⟩⟩,⟨⟨Z158,(R u85 Z1482 85),Z2365,Z3616⟩,⟨Z677,(R (R Z1632 u28 28) u64 64),Z2598,Z3783⟩,⟨Z1008,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2939 121),Z3943⟩,⟨Z1222,(R u121 Z2102 121),Z3339,Z4105⟩⟩,⟨⟨(R u65 Z434 65),Z1516,Z2394,Z3653⟩,⟨Z794,(R Z1737 u33 33),Z2657,Z3833⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1933 101),(R u121 Z3143 121),(R (R Z3969 u15 15) u79 79)⟩,⟨(R Z1282 u81 81),Z2188,Z3439,Z4133⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1363 u28 28) u59 59),(R u37 Z2278 37),Z3524⟩,⟨Z479,Z1548,(R u108 Z2466 108),Z3715⟩,⟨Z927,Z1797,Z2823,Z3886⟩,⟨(R u21 Z1131 21),(R u101 Z1998 101),(R (R Z3210 u122 122) u128 128),Z4035⟩⟩,⟨⟨(R u65 Z118 65),(R u124 (R u92 Z1438 92) 124),Z2341,Z3577⟩,⟨Z565,Z1592,(R Z2562 u58 58),Z3760⟩,⟨Z971,Z1837,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z3923⟩,⟨Z1187,(R u120 Z2056 120),Z3320,Z4063⟩⟩,⟨⟨Z163,(R u85 Z1493 85),Z2371,Z3620⟩,⟨Z709,(R Z1656 u128 128),(R Z2618 u59 59),Z3791⟩,⟨(R Z1014 u28 28),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2943 121),Z3949⟩,⟨(R u120 Z1228 120),Z2135,Z3403,Z4113⟩⟩,⟨⟨(R u65 Z450 65),Z1521,Z2411,Z3660⟩,⟨(R Z801 u15 15),Z1757,Z2771,Z3854⟩,⟨(R u21 Z1079 21),(R u101 Z1938 101),Z3158,(R (R Z3973 u15 15) u79 79)⟩,⟨Z1296,(R (R Z2195 u44 44) u59 59),Z3488,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1367 u59 59),(R u101 Z2307 101),Z3546⟩,⟨Z512,Z1554,(R Z2485 u128 128),Z3721⟩,⟨Z936,Z1810,(R u120 Z2837 120),Z3901⟩,⟨(R u21 Z1142 21),Z2018,(R (R Z3232 u59 59) u64 64),Z4041⟩⟩,⟨⟨Z141,(R u21 Z1449 21),Z2345,Z3601⟩,⟨Z576,(R Z1604 u79 79),(R Z2567 u58 58),Z3769⟩,⟨Z989,(R Z1843 u44 44),(R (R u120 (R Z2911 u116 116) 120) u128 128),Z3929⟩,⟨Z1199,(R u57 Z2067 57),Z3325,Z4069⟩⟩,⟨⟨Z288,Z1503,Z2377,Z3639⟩,⟨Z720,Z1726,Z2639,Z3816⟩,⟨(R u92 Z1026 92),(R u37 Z1908 37),(R u57 Z3111 57),Z3953⟩,⟨(R u57 Z1242 57),(R (R Z2143 u44 44) u58 58),Z3417,Z4117⟩⟩,⟨⟨Z462,Z1532,Z2425,Z3666⟩,⟨Z883,(R Z1763 u97 97),(R u120 Z2790 120),Z3873⟩,⟨(R u21 Z1085 21),Z1958,Z3178,Z4017⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2222 u123 123),Z3505,Z4153⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
