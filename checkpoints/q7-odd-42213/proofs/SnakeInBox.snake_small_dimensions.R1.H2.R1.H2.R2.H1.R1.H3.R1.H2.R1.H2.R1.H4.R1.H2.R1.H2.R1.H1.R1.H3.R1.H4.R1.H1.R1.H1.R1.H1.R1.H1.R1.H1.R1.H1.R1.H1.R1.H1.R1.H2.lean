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
private def s2646371 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 12282405043) (lf 6241820749) (lf 98965710602256)) (node (lf 14161240211) (lf 4094124085) (lf 7449927759) (lf 14161240211)) (node (lf 1270064574820999186) (lf 127008023109831) (lf 3408153) (lf 1270064574820999186)) (node (lf 10920940888539839889416) (lf 6107603027) (lf 3244363) (lf 10920940888539839889416))) (node (node (lf 11074183301) (lf 103915996995749) (lf 193520355475536) (lf 100066027552796)) (node (lf 83418980840616371454885892) (lf 4228309039) (lf 811059) (lf 83418980840616371454885892)) (node (lf 1351717) (lf 119310502125705) (lf 3375401) (lf 1351717)) (node (lf 1433773) (lf 121510599237829) (lf 3490139) (lf 1433773))) (node (node (lf 40133852209159) (lf 101717107957927) (lf 13134568224772871192612) (lf 109962437656616)) (node (lf 7822122132367603810436) (lf 55531042054213) (lf 25502253116) (lf 7822122132367603810436)) (node (lf 99517413499013) (lf 6241755205) (lf 3391797) (lf 99517413499013)) (node (lf 8707709976289488437388) (lf 972895731106496662) (lf 3457383) (lf 8707709976289488437388))) (node (node (lf 6198790635083801870468) (lf 12416622745) (lf 130857387704518) (lf 125357748158536)) (node (lf 118209782145171) (lf 1026932878649892996) (lf 3260675) (lf 118209782145171)) (node (lf 10847144912193109417990) (lf 14966989007) (lf 3506497) (lf 10847144912193109417990)) (node (lf 3288703017) (lf 14832853203) (lf 3219847) (lf 3288703017)))) (node (node (node (lf 9798992004) (lf 12282388627) (lf 121510666272924) (lf 85772107743256)) (node (lf 29138736029715) (lf 499757) (lf 16040911055) (lf 29138736029715)) (node (lf 85837127663781805736280084) (lf 1035945575865442438) (lf 3522841) (lf 85837127663781805736280084)) (node (lf 101716168335525) (lf 14430150867) (lf 3375445) (lf 101716168335525))) (node (node (lf 1543577607) (lf 846777897163571348) (lf 193520221159456) (lf 125354795368476)) (node (lf 117108525670547) (lf 4228309039) (lf 2056403) (lf 117108525670547)) (node (lf 29139809902597) (lf 972891882211819656) (lf 3506473) (lf 29139809902597)) (node (lf 1417261) (lf 972894631594852500) (lf 3440993) (lf 1417261))) (node (node (lf 22541666230281) (lf 855785096552530086) (lf 129757741858980) (lf 100067638165556)) (node (lf 30238247673863) (lf 11953868503918762827780) (lf 208914457788476) (lf 30238247673863)) (node (lf 1026919682631073957) (lf 14832771277) (lf 3522869) (lf 1026919682631073957)) (node (lf 7449485359) (lf 14564384981) (lf 3244399) (lf 7449485359))) (node (node (lf 1187857) (lf 4094124083) (lf 57731273498697) (lf 126458065109076)) (node (lf 1253401) (lf 56630687899719) (lf 3416479) (lf 1253401)) (node (lf 100616656707719) (lf 16040845519) (lf 3342661) (lf 100616656707719)) (node (lf 11879702697) (lf 14698569883) (lf 3441021) (lf 11879702697)))) (node (node (node (lf 4630585349) (lf 33538661720085) (lf 6376054863) (lf 109961363914776)) (node (lf 46731190542357) (lf 103916399665309) (lf 16040960177) (lf 46731190542357)) (node (lf 1318945) (lf 44535120453641) (lf 3490077) (lf 1318945)) (node (lf 828759099802173604) (lf 14430134419) (lf 3359063) (lf 828759099802173604))) (node (node (lf 11208302727) (lf 1499191) (lf 15504023779) (lf 1490998)) (node (lf 99516071190661) (lf 4228358177) (lf 1728691) (lf 99516071190661)) (node (lf 55528894275589) (lf 1794253) (lf 3244331) (lf 55528894275589)) (node (lf 7315234853) (lf 1540282755446358086) (lf 3228003) (lf 7315234853))) (node (node (lf 110510650499207) (lf 855784546461073558) (lf 57731273252903) (lf 125356405981236)) (node (lf 47832446984199) (lf 125908377215173) (lf 25636356158) (lf 47832446984199)) (node (lf 1368103) (lf 15906611405) (lf 3522871) (lf 1368103)) (node (lf 12819243183) (lf 119311307448473) (lf 3482023) (lf 12819243183))) (node (node (lf 1543675923) (lf 16845873339) (lf 1941613) (lf 1543675923)) (node (lf 1261025489527685140) (lf 56630687883271) (lf 3547567) (lf 1261025489527685140)) (node (lf 127005875298439) (lf 5436448785) (lf 3375433) (lf 127005875298439)) (node (lf 797232803100295312) (lf 761947) (lf 3359103) (lf 797232803100295312)))) (node (node (node (lf 10000343173) (lf 1387141674136010772) (lf 14967062734) (lf 126454038577176)) (node (lf 46732801187861) (lf 103915929829532) (lf 1941681) (lf 46732801187861)) (node (lf 2214797329) (lf 12101424440460528091144) (lf 3309861) (lf 2214797329)) (node (lf 828759099802157192) (lf 46734814781461) (lf 3490135) (lf 828759099802157192))) (node (node (lf 13355901063) (lf 1396149973036711974) (lf 59930430971973) (lf 1867876)) (node (lf 117108525670533) (lf 175925887369248) (lf 16846119099) (lf 117108525670533)) (node (lf 99517413531813) (lf 5436448837) (lf 3211569) (lf 99517413531813)) (node (lf 12684992677) (lf 119311441748167) (lf 3424613) (lf 12684992677))) (node (node (lf 110510650499205) (lf 12416639145) (lf 13208364209916567371814) (lf 125356540198966)) (node (lf 118207768879251) (lf 117111747289221) (lf 3195139) (lf 118207768879251)) (node (lf 56627600613383) (lf 7449747535) (lf 3375425) (lf 56627600613383)) (node (lf 8781505959783715618958) (lf 6376104027) (lf 3506547) (lf 8781505959783715618958))) (node (node (lf 10403094675) (lf 9224227824150620029082) (lf 15906676941) (lf 10403094675)) (node (lf 119307280507029) (lf 113812943986823) (lf 3277077) (lf 119307280507029)) (node (lf 26940786663461) (lf 14027432137) (lf 3490121) (lf 26940786663461)) (node (lf 3557187603) (lf 6241820701) (lf 3506559) (lf 3557187603))))) (node (node (node (node (lf 1106053) (lf 12550840499) (lf 6241820701) (lf 100065222246416)) (node (lf 7748434236364146507923) (lf 4094074925) (lf 7449927727) (lf 7748434236364146507923)) (node (lf 1286173) (lf 127007486173319) (lf 3424537) (lf 1286173)) (node (lf 10920940892388331929608) (lf 5704933395) (lf 3293515) (lf 10920940892388331929608))) (node (node (lf 13221666949) (lf 103916265447589) (lf 1585318752055590944) (lf 109961632350236)) (node (lf 99516071190675) (lf 516151) (lf 679987) (lf 99516071190675)) (node (lf 29140078370853) (lf 972891882211819716) (lf 3408169) (lf 29140078370853)) (node (lf 1532077) (lf 119311307415701) (lf 3318163) (lf 1532077))) (node (node (lf 13745036271621) (lf 105015777091751) (lf 13134568226422339960868) (lf 116559507521576)) (node (lf 1237015) (lf 46734143692805) (lf 25502122044) (lf 1237015)) (node (lf 125906229502117) (lf 7315497029) (lf 3424565) (lf 125906229502117)) (node (lf 1433647) (lf 999917878962077846) (lf 3178861) (lf 1433647))) (node (node (lf 7379382255801213173892) (lf 12416524441) (lf 130857387704486) (lf 126457259802696)) (node (lf 118209782145159) (lf 1026937276964839556) (lf 3293443) (lf 118209782145159)) (node (lf 100617059377319) (lf 16040730831) (lf 3522881) (lf 100617059377319)) (node (lf 3288702993) (lf 16846135515) (lf 3375485) (lf 3288702993)))) (node (node (node (lf 1089541) (lf 837769598330101906) (lf 1826911) (lf 1245208)) (node (lf 46730922074131) (lf 499741) (lf 16040911023) (lf 46730922074131)) (node (lf 85837127663781805736230924) (lf 1646665) (lf 3195163) (lf 85837127663781805736230924)) (node (lf 101716705222823) (lf 14698586323) (lf 3391829) (lf 101716705222823))) (node (node (lf 2617434119) (lf 828761849185206420) (lf 1859683) (lf 126454307012636)) (node (lf 117110136283283) (lf 12819316918) (lf 2056371) (lf 117110136283283)) (node (lf 55528894308389) (lf 972891882211803272) (lf 3522857) (lf 55528894308389)) (node (lf 3288703013) (lf 990909030104334484) (lf 3490145) (lf 3288703013))) (node (node (lf 40134926016521) (lf 855785096552530070) (lf 125909249589412) (lf 109963242962996)) (node (lf 47830433718279) (lf 11953940561512800755716) (lf 7449862207) (lf 47830433718279)) (node (lf 1026915284316102788) (lf 15906513101) (lf 3359031) (lf 1026915284316102788)) (node (lf 7449468967) (lf 14564384969) (lf 3285391) (lf 7449468967))) (node (node (lf 114908697059465) (lf 4228341811) (lf 57731273498665) (lf 125358687682646)) (node (lf 18143619768341) (lf 47833655336967) (lf 3449251) (lf 18143619768341)) (node (lf 127005875314855) (lf 1712209) (lf 3227975) (lf 127005875314855)) (node (lf 11879686313) (lf 16846119067) (lf 3473789) (lf 11879686313)))) (node (node (node (lf 2483200005) (lf 1387141674136125476) (lf 778327) (lf 116558433779736)) (node (lf 29138736029701) (lf 103915996946589) (lf 1958097) (lf 29138736029701)) (node (lf 2214830105) (lf 57729796874309) (lf 3522845) (lf 2214830105)) (node (lf 792726454291169416) (lf 14698569875) (lf 3408215) (lf 792726454291169416))) (node (node (lf 13355786375) (lf 34638307680279) (lf 15436906723) (lf 1638472)) (node (lf 117108257235077) (lf 175926021685296) (lf 137454121795762) (lf 117108257235077)) (node (lf 10773132750418941878276) (lf 1794255) (lf 3309867) (lf 10773132750418941878276)) (node (lf 7315365933) (lf 1540282755446358038) (lf 3342691) (lf 7315365933))) (node (node (lf 110511187370119) (lf 101717107974313) (lf 61029808365639) (lf 109963377180726)) (node (lf 10256632912558071889926) (lf 117111478853765) (lf 210014103650366) (lf 10256632912558071889926)) (node (lf 30239724216359) (lf 1695823) (lf 3359035) (lf 30239724216359)) (node (lf 12819226791) (lf 14564368537) (lf 3359091) (lf 12819226791))) (node (node (lf 1812111379) (lf 16845889723) (lf 7315693645) (lf 1812111379)) (node (lf 1261025489527685128) (lf 12027736550504854511622) (lf 3383707) (lf 1261025489527685128)) (node (lf 819750800968704134) (lf 5436416017) (lf 3408201) (lf 819750800968704134)) (node (lf 1466419) (lf 6241869853) (lf 3383707) (lf 1466419)))) (node (node (node (lf 11074084997) (lf 103916265447603) (lf 6376104017) (lf 1277980)) (node (lf 46732801122309) (lf 1564735) (lf 1712305) (lf 46732801122309)) (node (lf 270361) (lf 12101532526851584983048) (lf 3211559) (lf 270361)) (node (lf 385069) (lf 1531274456545771588) (lf 3539287) (lf 385069))) (node (node (lf 13356032135) (lf 1396149973036711958) (lf 59930162274341) (lf 1884262)) (node (lf 117110136348821) (lf 1613893) (lf 16846110906) (lf 117110136348821)) (node (lf 125905692598437) (lf 6241787981) (lf 3227955) (lf 125905692598437)) (node (lf 11611185293) (lf 119311441649815) (lf 3457381) (lf 11611185293))) (node (node (lf 110511187370117) (lf 12416639129) (lf 13208337187768711561254) (lf 126456051843126)) (node (lf 100615582834823) (lf 125907840311429) (lf 3219847) (lf 100615582834823)) (node (lf 56628540137479) (lf 7449731143) (lf 3408193) (lf 56628540137479)) (node (lf 1450033) (lf 6376087579) (lf 3252619) (lf 1450033))) (node (node (lf 14161191059) (lf 1548349) (lf 15906676909) (lf 14161191059)) (node (lf 7969822190145161576596) (lf 127008023060679) (lf 3211543) (lf 7969822190145161576596)) (node (lf 26940786647049) (lf 14027399313) (lf 3539273) (lf 26940786647049)) (node (lf 3959873587) (lf 761933) (lf 3539327) (lf 3959873587))))) (node (node (node (node (lf 1204357) (lf 12148170899) (lf 121510733455517) (lf 125353990062096)) (node (lf 1220629) (lf 4094074909) (lf 7449731119) (lf 1220629)) (node (lf 33537051025429) (lf 127008023044231) (lf 3473689) (lf 33537051025429)) (node (lf 10920940892388331913224) (lf 6107619411) (lf 3342667) (lf 10920940892388331913224))) (node (node (lf 13221798021) (lf 101716973625493) (lf 193520355475488) (lf 116558702215196)) (node (lf 117108257235091) (lf 516143) (lf 203416228479026) (lf 117108257235091)) (node (lf 24741763391493) (lf 936859236700815496) (lf 3424553) (lf 24741763391493)) (node (lf 1532079) (lf 990910679573217476) (lf 3375457) (lf 1532079))) (node (node (lf 22541666164741) (lf 101717107859607) (lf 130307497435301) (lf 117659019165736)) (node (lf 30238247673875) (lf 55530236715013) (lf 208914457788476) (lf 30238247673875)) (node (lf 125906229436549) (lf 7315628109) (lf 3473717) (lf 125906229436549)) (node (lf 3288719399) (lf 999917328870719638) (lf 3309933) (lf 3288719399))) (node (node (lf 15944059559941) (lf 833265998702641304) (lf 127008761233574) (lf 117661971955796)) (node (lf 819738705199775878) (lf 1630279) (lf 3326211) (lf 819738705199775878)) (node (lf 96218610196615) (lf 16040714439) (lf 3547567) (lf 96218610196615)) (node (lf 3288670225) (lf 14832853147) (lf 3391869) (lf 3288670225)))) (node (node (node (lf 1409359877) (lf 1482805) (lf 6376087639) (lf 98966247473176)) (node (lf 46732801122323) (lf 4094074925) (lf 131407076245678) (lf 46732801122323)) (node (lf 8117414157133615939732) (lf 44535120453701) (lf 3293467) (lf 8117414157133615939732)) (node (lf 97318121824393) (lf 14295916691) (lf 3424597) (lf 97318121824393))) (node (node (lf 4764917767) (lf 846776247694688404) (lf 6913040483) (lf 1376296)) (node (lf 99516339658901) (lf 12819316910) (lf 1859795) (lf 99516339658901)) (node (lf 55528088969221) (lf 181425459019852) (lf 3162411) (lf 55528088969221)) (node (lf 4094042157) (lf 990910679573102740) (lf 3514795) (lf 4094042157))) (node (node (lf 40134926082057) (lf 828762948696850582) (lf 129757741613220) (lf 116560312827956)) (node (lf 47832447000599) (lf 117111747322053) (lf 25636487262) (lf 47832447000599)) (node (lf 1026919682362613892) (lf 14832738501) (lf 3408183) (lf 1026919682362613892)) (node (lf 7449600047) (lf 14564384921) (lf 3309935) (lf 7449600047))) (node (node (lf 97317584773261) (lf 11584834534455804051482) (lf 57731273269289) (lf 126459138850916)) (node (lf 13745439023113) (lf 56629748359175) (lf 3457285) (lf 13745439023113)) (node (lf 127004935774343) (lf 5436465225) (lf 3293511) (lf 127004935774343)) (node (lf 11879686289) (lf 1810525) (lf 3506557) (lf 11879686289)))) (node (node (node (lf 4630683653) (lf 1387141674136125460) (lf 778319) (lf 117657945423896)) (node (lf 46730922074117) (lf 103916332548252) (lf 1958065) (lf 46730922074117)) (node (lf 2214830105) (lf 44535120437257) (lf 3178789) (lf 2214830105)) (node (lf 828755251310133384) (lf 981902380739747986) (lf 3424599) (lf 828755251310133384))) (node (node (lf 13355835527) (lf 30239992635415) (lf 1876069) (lf 1736788)) (node (lf 117110136316053) (lf 175926021685280) (lf 1777849) (lf 117110136316053)) (node (lf 10773348923201055662084) (lf 14631420108) (lf 3326251) (lf 10773348923201055662084)) (node (lf 11879686309) (lf 1540278906820018198) (lf 3375461) (lf 11879686309))) (node (node (lf 110512261111943) (lf 101717107974297) (lf 61029808136231) (lf 116560447045686)) (node (lf 10256777044238822162438) (lf 125907571875973) (lf 3162371) (lf 10256777044238822162438)) (node (lf 30239321546759) (lf 5436465223) (lf 3391803) (lf 30239321546759)) (node (lf 16040452263) (lf 14564270233) (lf 3391859) (lf 16040452263))) (node (node (lf 1812127763) (lf 12550824091) (lf 7315693613) (lf 1812127763)) (node (lf 1261025489527668744) (lf 118211393167559) (lf 3178773) (lf 1261025489527668744)) (node (lf 1035923583082487942) (lf 12396576851988690042896) (lf 3424585) (lf 1035923583082487942)) (node (lf 3691421747) (lf 6241820749) (lf 3408255) (lf 3691421747)))) (node (node (node (lf 13221568645) (lf 101716973740197) (lf 6376103969) (lf 92369446043676)) (node (lf 83417800140907063963435012) (lf 4228341815) (lf 130857723101360) (lf 83417800140907063963435012)) (node (lf 270353) (lf 12101532530700077023240) (lf 3309863) (lf 270353)) (node (lf 483373) (lf 1531274456545771540) (lf 3359067) (lf 483373))) (node (node (lf 1122313) (lf 1396146124410372118) (lf 13134568226422340206660) (lf 98967321215016)) (node (lf 117110136283269) (lf 46734412161093) (lf 7315628093) (lf 117110136283269)) (node (lf 99517145063557) (lf 7315529805) (lf 3309875) (lf 99517145063557)) (node (lf 15906218149) (lf 999917878962176198) (lf 3359079) (lf 15906218149))) (node (node (lf 110512261111941) (lf 101716973658265) (lf 127008828350631) (lf 116561655005256)) (node (lf 118207768879239) (lf 125908377182341) (lf 3227907) (lf 118207768879239)) (node (lf 10846928735012546469894) (lf 7449862223) (lf 3440961) (lf 10846928735012546469894)) (node (lf 3288719401) (lf 12765570287955625000986) (lf 3449251) (lf 3288719401))) (node (node (lf 10403111059) (lf 4094124085) (lf 130307430383788) (lf 10403111059)) (node (lf 7969822190145161560200) (lf 118210990497927) (lf 3277079) (lf 7969822190145161560200)) (node (lf 57727649128485) (lf 1728595) (lf 3162443) (lf 57727649128485)) (node (lf 3691405331) (lf 6241755165) (lf 83572547584016) (lf 3691405331))))) (node (node (node (node (lf 1204359) (lf 12550856883) (lf 121510330736797) (lf 126453501706256)) (node (lf 15944596496403) (lf 499765) (lf 1648378493358686254) (lf 15944596496403)) (node (lf 33537319477269) (lf 963883583378350214) (lf 3490073) (lf 33537319477269)) (node (lf 97318121824421) (lf 5839151123) (lf 3211601) (lf 97318121824421))) (node (node (lf 1105927) (lf 846777897163571364) (lf 193520355377184) (lf 117658213859356)) (node (lf 99516339626131) (lf 4228341815) (lf 2056419) (lf 99516339626131)) (node (lf 55528357437477) (lf 972888033719779464) (lf 3457321) (lf 55528357437477)) (node (lf 12483674284) (lf 990910679573217428) (lf 3408225) (lf 12483674284))) (node (node (lf 40133852209157) (lf 105015642841255) (lf 129757741859012) (lf 125355600674856)) (node (lf 47830433718291) (lf 55531042021381) (lf 208914457788476) (lf 47830433718291)) (node (lf 810742502202318980) (lf 14027432133) (lf 3506485) (lf 810742502202318980)) (node (lf 4228259887) (lf 119311441764553) (lf 3211631) (lf 4228259887))) (node (node (lf 918820095555379332) (lf 4228358203) (lf 130857387475110) (lf 125358553464916)) (node (lf 963853893275631750) (lf 47834058006599) (lf 3350935) (lf 963853893275631750)) (node (lf 127005338443943) (lf 13893165199) (lf 3227973) (lf 127005338443943)) (node (lf 11215841098488869093392) (lf 16846151899) (lf 3416479) (lf 11215841098488869093392)))) (node (node (node (lf 2483101701) (lf 33538661834773) (lf 778331) (lf 100065759117336)) (node (lf 29139004497941) (lf 4094074909) (lf 1958125) (lf 29139004497941)) (node (lf 8117414155484147122316) (lf 57729796874311) (lf 3326235) (lf 8117414155484147122316)) (node (lf 101716168319113) (lf 14698602707) (lf 3490133) (lf 101716168319113))) (node (node (lf 10134560903) (lf 846777897163456660) (lf 194620404039779) (lf 1474612)) (node (lf 117108525703317) (lf 12819284142) (lf 1859763) (lf 117108525703317)) (node (lf 55528894341157) (lf 1695949) (lf 3195179) (lf 55528894341157)) (node (lf 7315267629) (lf 1761367) (lf 3539297) (lf 7315267629))) (node (node (lf 92918464454791) (lf 855785096552431766) (lf 1892455) (lf 117659824472116)) (node (lf 47832446984211) (lf 125907840344261) (lf 25636487230) (lf 47832446984211)) (node (lf 1026919682631049348) (lf 15906480325) (lf 3424567) (lf 1026919682631049348)) (node (lf 11879702695) (lf 14564368585) (lf 3342703) (lf 11879702695))) (node (node (lf 7674638247921714299016) (lf 12819341499) (lf 57731139051561) (lf 7674638247921714299016)) (node (lf 10330320810210796666888) (lf 56630687948871) (lf 3514795) (lf 10330320810210796666888)) (node (lf 127005875364007) (lf 5436448841) (lf 3342663) (lf 127005875364007)) (node (lf 11879653521) (lf 6241869909) (lf 3539325) (lf 11879653521)))) (node (node (node (lf 78582687194285503361908741) (lf 1387137825643986964) (lf 6376087639) (lf 125354526933016)) (node (lf 46732801155093) (lf 103916332482716) (lf 1941713) (lf 46732801155093)) (node (lf 270365) (lf 12101532530700077023300) (lf 3227941) (lf 270365)) (node (lf 828759099802173576) (lf 1744981) (lf 3473751) (lf 828759099802173576))) (node (node (lf 11208417415) (lf 34638307581975) (lf 55531981545509) (lf 1753174)) (node (lf 99516339626117) (lf 175926021586976) (lf 1769656) (lf 99516339626117)) (node (lf 10773348927599370608644) (lf 1679437) (lf 3178801) (lf 10773348927599370608644)) (node (lf 12685025453) (lf 1540282755446259734) (lf 3391845) (lf 12685025453))) (node (node (lf 84122371432581) (lf 12416639157) (lf 13208364209916567371846) (lf 117659958689846)) (node (lf 100615582834835) (lf 125908377247941) (lf 3187075) (lf 100615582834835)) (node (lf 56628540153895) (lf 6376005711) (lf 3350935) (lf 56628540153895)) (node (lf 16040583343) (lf 977398781112287384) (lf 3424627) (lf 16040583343))) (node (node (lf 10134659219) (lf 16845856923) (lf 1639370194458083372) (lf 10134659219)) (node (lf 101715094462613) (lf 127007486189767) (lf 3227925) (lf 101715094462613)) (node (lf 1384489) (lf 14027448521) (lf 3457353) (lf 1384489)) (node (lf 3959857203) (lf 761941) (lf 3441023) (lf 3959857203)))) (node (node (node (lf 13221601413) (lf 101716973740181) (lf 6376005665) (lf 98966515908636)) (node (lf 83418980732527781374738436) (lf 516155) (lf 811091) (lf 83418980732527781374738436)) (node (lf 88521223381137) (lf 12101532530700077006856) (lf 3326247) (lf 88521223381137)) (node (lf 163831125229612) (lf 1531274456545656852) (lf 3391835) (lf 163831125229612))) (node (node (lf 22541666164743) (lf 1396149973036613654) (lf 13134550210374361710628) (lf 100066832859176)) (node (lf 6641530511650192507012) (lf 55530505183301) (lf 25502253148) (lf 6641530511650192507012)) (node (lf 125906229469349) (lf 5436448781) (lf 3375413) (lf 125906229469349)) (node (lf 15906349229) (lf 999917878962176150) (lf 3424615) (lf 15906349229))) (node (node (lf 110511187435657) (lf 12416622761) (lf 131407143297191) (lf 117661166649416)) (node (lf 118209782161559) (lf 954875284611965060) (lf 3252619) (lf 118209782161559)) (node (lf 10847144907794660253702) (lf 14027448519) (lf 3473729) (lf 10847144907794660253702)) (node (lf 3288719377) (lf 14967087323) (lf 3187075) (lf 3288719377))) (node (node (lf 14161207443) (lf 499771) (lf 1957999) (lf 14161207443)) (node (lf 1270046982634954770) (lf 127007083520135) (lf 3375385) (lf 1270046982634954770)) (node (lf 10920940892388331929636) (lf 5839167571) (lf 3195211) (lf 10920940892388331929636)) (node (lf 11289668611578937106450) (lf 761885) (lf 1179664) (lf 11289668611578937106450))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec2337c2e90761 0x16a2338c2ef0822 0x19d628186738bba 0x8ba33bc2010495) (w 0xeca33cc0b7027a 0x16c004467b86fe 0x179c2db405380a6 0x13cc2c883b680b7)) (q (w 0x16422dbc0f309fe 0x17cc2a5467d8be6 0x1792340c4ff0cff 0x1a162d386838bce) (w 0x11cc1fd8425097e 0xfc02280008d0f 0x1a2e25784628d13 0x1a361d9867d09fd))) (q (q (w 0x1a3e27585f709a1 0x128c1d946918b2a 0x1a5605480088d27 0x1a5e1d283a70046) (w 0x2234cc37f0739 0x17c234dc0a30162 0x1a7e2f1869d8be6 0x1a8605e82d30751)) (q (w 0x1a8e1e983d50cb9 0x1a8c30883cf0c25 0x16442f985888d47 0x1a9e2f3855a8d4b) (w 0x1692354c5e10afd 0x1ab62f886ab8be6 0x174c25246af884e 0x17742a145d389e6)))) (q (q (q (w 0x17042e885968d63 0x170633f853e8b2f 0x162a359c49f087d 0x1ade2d386b58bce) (w 0xec4355c6ab0b21 0x1aee2d685aa8d73 0x1a9c2a046bd8ac2 0x1b0617d83c08d7f)) (q (w 0x169a361c5dd0b19 0xa8c26846c58bce 0x1b262f985588d8f 0x34a285c5e10a15) (w 0x19fc2ac40d389f6 0x1b2e09c81a689f7 0x2d630f80b50c49 0xeb2366c0ad0c5d))) (q (q (w 0x168c2c146cf859a 0x1b460cf832d0a66 0x22369c2050451 0x139c29a46d58156) (w 0x2bc3264535833e 0xcd2056c0b5015a 0x8a205ac405080e 0xd1c19446d78402)) (q (w 0x179c2a046d9864e 0xf541e6865e8db7 0x1b7e35b84288dbb 0xe7a364c6c90be1) (w 0x16b42c746df8dbe 0x1b862f985bc8b1f 0x65a299c533033d 0xd3419a46e382da))))) (q (q (q (q (w 0x36400446e587be 0xbdc32f40dd81ba 0x13ec15a46e78602 0x1ac635885e889f7) (w 0xa3c374c4c3042a 0x1a5a375c08f07fe 0x17742f440b5816a 0x1ac635884c28ddb)) (q (w 0x2f436a46ef8432 0x156c15182b48dab 0x7d410a854109d2 0x1bce0b586570de3) (w 0x13ac2f483ff0985 0x191409582190a86 0xd4419a46f38de6 0x841d483ad0716))) (q (q (w 0x112c0c481bd028e 0x1bcc33582d1088e 0x12dc327808f051e 0x6c1164351822a) (w 0xeb41a482970656 0xe3419a8009059a 0x12ca379c4b10716 0x2419a820507c6)) (q (w 0xea41d382d3059a 0xeb2379c6d50de6 0x2420382cd0172 0x2d41c5838d066a) (w 0x1b3e20386ce8deb 0x127237bc38b066a 0x29400446f988fa 0x11c424e46fb8166)))) (q (q (q (w 0xb641f184088dfb 0x12cc1d483a7016a 0x3dc06c80dd0416 0xea437283a681b3) (w 0x130207bc6fb01bb 0x19fc2f1420b8d3e 0xe2407b83be85b3 0x130c16c823881ef)) (q (w 0x95c30742d98546 0x98432446e58c1a 0x1b1a372c6e504b6 0x8fc06183bf0816) (w 0x1564279854b0be2 0x8e237dc2a3056e 0x13ec11c46ff8546 0x1a9c2f244fb8546))) (q (q (w 0xb62380c2b50d4f 0x17742ae4703850e 0xb4422547058a4a 0x1c2625c84b28e0f) (w 0xb34385c3790655 0x2d405d86f68e1b 0x5cc0d081a50de6 0xf3c25b825f04ae)) (q (w 0x1bde03b80088de7 0xe941d383bf0046 0x1c3e1c483e307ce 0x121c19686a90b8d) (w 0xc1c1c480b48d53 0x1a3c2a747118076 0x104c389c2390d1f 0x17742ca47158546)))))) (q (q (q (q (q (w 0x1b1c1d885f70e2f 0x1c5620987150946 0x16a438cc5dd0ae9 0x109c38ec31d0e37) (w 0x17dc2ee854e8e3f 0x1c8e2ed84dc8e43 0x1602392c5dd0a49 0xcb400087238e46)) (q (w 0x133415284868e4f 0x136c069472989a2 0x12ea069c00109b2 0x824259824b04e6) (w 0x13a42f284c289b7 0x1a1634284c28e57 0x178c260472d8852 0x1cc6365822a8e5f))) (q (q (w 0x1602399c1f50425 0x1c8c19647358bb6 0x1cde100822a8e47 0x15ca39cc4130761) (w 0x69a39dc58b0bce 0xa8c15b473d8406 0x1d0613d82288e7f 0x10fa3a1c1f50471)) (q (w 0x1ab426847458256 0x139627384e48e8f 0x89a273c2050105 0x69c10184b304e2) (w 0x223a4c19903d6 0x8a43a5c0b7014e 0x183437286090402 0x8c413d82870516)))) (q (q (q (w 0x1d3610384b28c1b 0x13ac2fb8487099d 0x1c4c11c84150a9e 0x16662d685988a9f) (w 0x69a369c0a70da5 0xac4268474f840e 0x178c2fb84250986 0x165427984eb0b4a)) (q (w 0xfdc1bf83b10b22 0x1d4615187128563 0x1d4e1fc80990739 0xad2362c6c50a81) (w 0x1ae421246bd8d7a 0x1d56251839a8d73 0x130a3abc479088d 0x1afc15a47018e02))) (q (q (w 0x10923adc2150eb3 0x1a9c26046858d0a 0x1d7e14382b90ebb 0x7d408d828709f5) (w 0x15e62d685788ec3 0x13c428447638a52 0x3ca3b2c0f50a13 0xbec32947678186)) (q (w 0xe7c1bf82c10cae 0xb041cd4657873a 0x1dae1b584288ed3 0x19623b6c6c30bd1) (w 0x14c40cf46578cae 0x426e84df0a63 0x1dc626e80008edf 0x16341ce477389be))))) (q (q (q (q (w 0x8542f484a309d6 0x3d2358c6b10986 0xfac04147758a02 0x51425980090976) (w 0xfae0d2821d044a 0x18ba3bbc46f0635 0x1d5411c477984ae 0x13cc275854b0b1a)) (q (w 0xb7a3aac5e30bd2 0x12740a2877b868e 0x1df625f84710892 0x1dfe1cb82bb0eaa) (w 0xfac2a580c3047d 0xcd42f1838f09e6 0x112c2388479097e 0x1dfe151877f088e))) (q (q (w 0x13a41f585010ecd 0x12fc19a85e5071e 0x111c225847108f2 0x102c1be83be87d7) (w 0x3cc212839b0186 0x13ac28085a70b1a 0x1d9e2f285e909d2 0x1341f582bb0efa)) (q (w 0x9943bf863f0ca6 0xfdc1cb815102e6 0x943bd43eb8236 0x1c223bdc449093a) (w 0x69c19a877d871e 0x111a3bfc47b08f2 0x9043bf877b8ef6 0xfae1cb83eb02de)))) (q (q (q (w 0x6d43c0c025028d 0x5cc224844704ae 0x12d41f581cf0932 0x1dde026877687d7) (w 0xa1c31e864b0ca2 0x13ac2b985e90986 0xe6c2c5858d09d2 0x192c16086508f07)) (q (w 0x1e1e14386b08f0b 0x16a42124789812e 0x15d41df84eb0816 0x11bc3c1831b06fa) (w 0x19443c28245009a 0xb94132863d0c96 0x1e2e1fb87890236 0x13ac24e85a90ed5))) (q (q (w 0xc6c25f857508e2 0xb94026846f0ece 0x14d42e7476b87ee 0xa243c6c27f0b9f) (w 0xa8c27d878f8a9e 0xa8c3c747918c7e 0x1dac3b386590986 0x46c1fb8791009a)) (q (w 0x1e3e1b586fc8ecf 0x17a43c9c429097e 0x163427484eb0b4e 0x1e323cac3f70b16) (w 0x1bec27d854f03c2 0x1e443b386530546 0xfdc1cd837d0946 0x3c22a7c11b0f2a))))))) (q (q (q (q (q (q (w 0x13cc1df84ff0186 0x8e4389854b0816 0x128c1cc86570546 0x178c3c9439986fa) (w 0x136232bc3f70b4a 0x121c00085c70bc2 0x1b1c26780c9082a 0xb0432946fb847e)) (q (w 0xa8c37d47678cb2 0x13cc2a585f10ece 0xe7404580950cae 0x73c3ca854f0732) (w 0x1e2c12b81730386 0xec0a8844f07d6 0xc0417d845d08be 0x12d4305811b07ee))) (q (q (w 0xaec22587848733 0x152c11c84a30736 0x1e5432b82a309e6 0x97c0c4818b0c92) (w 0x5443c4839902d6 0xfdc17d845d08be 0x12fa0c4c60b0236 0xcb42f2818b8686)) (q (w 0x137c2ad858109d2 0x121426e840f056e 0x426784d10392 0x13cc04a85f10df6) (w 0xfdc3ca8657073a 0x8fc06280c90236 0x1d021ccc2390946 0x1e141ce84c3010a)))) (q (q (q (w 0x13a4226858b0bca 0xadc0b9855b030e 0xe640ed81cf0932 0x54411c81f30946) (w 0xfdc3c482bb0236 0x76c15b43998462 0x19021f5c5590cae 0x10e43b3817f02d6)) (q (w 0x11dc21a82c10876 0xcb42be84d70b86 0xa241a1840f082a 0x16ac26184bf084a) (w 0x13ac27785e50a4a 0x156c2ae856109d2 0x5fe1fb8151056e 0x13bc2f285ab0f25))) (q (q (w 0xfdc2ad856109d2 0x187402686228687 0x3d400480a7090b 0x8a411380850042) (w 0x1d9c0b584ef8402 0x140c223854f8f0a 0xdac21485a909d6 0x18822bec2bb093a)) (q (w 0x51427780090da6 0x60431e44ef827e 0x192c0b58313062a 0x112c09084ef0c92) (w 0x148c2d384290a9e 0x12fc2f284e90a02 0x9ec145857d08e2 0x5fc0ed8343056a))))) (q (q (q (q (w 0xfac279854b0732 0xaec08d8151089e 0x92a0bfc3f70f12 0x18fa1a1c16f0e9e) (w 0x4fc18983150302 0x10a41a186490ca6 0x179427485230b4e 0x11c41dd8121097e)) (q (w 0x111c23d84b70896 0xfdc17d845d02a2 0xeec25b43138576 0xc4c3c287670cee) (w 0x1e240bf829b0546 0xbec22e845f0076 0x1dfa0bfc11b07ee 0x11ec0b78343048e))) (q (q (w 0x73c0c38172848f 0x12fc23884490ef6 0x54431882a30eaa 0xbec22e845f0076) (w 0x136a189c3f7072e 0x9400482df0662 0xc4c12384470892 0xec25b83bb0772)) (q (w 0xe5c18082fb08ba 0x11bc18b424782fe 0x1b5c32586510c7a 0x17942ba84c304f6) (w 0x169c2d484e909d6 0xe7c1b580970852 0xc4e1fb8795093a 0x12cc33b8273034d)))) (q (q (q (w 0xe7a0a4c1490402 0x1e541898315810a 0x6d40a4431387ee 0xc5e10082268293) (w 0xa1c32583730c01 0x163427585e90986 0xe661fb86df073e 0x60c21486730a49)) (q (w 0x1804237804d06e6 0x25c32586510c7a 0x7b40db83170732 0x7b60ed811b07ee) (w 0xd0c10382730965 0x7b41a1c16f034e 0xeec1dc83130292 0x117422f815105ca))) (q (q (w 0x5bc0b5811b05f6 0x7b6278852a8293 0xc6c0ed857b0306 0x18f4237804d0ed6) (w 0x46c172864b0ca2 0xe6627885508627 0xc6c151857b0472 0x524026846f0c92)) (q (w 0x1e0c189863d0946 0x5fc22f815105ca 0x91c32882fb0c96 0xada189c3f70f12) (w 0x1e5427481db0ab6 0x8e4251839b0b16 0xa8c1f584f30a96 0x544189816b0c92)))))) (q (q (q (q (q (w 0x1e240bf811b08be 0x6343a4431387ee 0x814004418d830e 0x13be114867909b7) (w 0x13a42f284c304f6 0x24421486210b4e 0x12741cf836b010a 0x6361fb818d0f2a)) (q (w 0x89c1cd81870f29 0x9ec11c81f30946 0x1d5427984c30a96 0x59c0c682a307d6) (w 0x61e08d83f702a2 0x1bfc329804d0631 0x1e442d484eb0aea 0xdac251854b0852))) (q (q (w 0x195c24e839b09e6 0x5cc0e181cf0f2a 0x12dc1dc8149030e 0x54422782e50626) (w 0xbec22e845f0076 0x91c0bf811b07ee 0x61e0b381a68293 0x18fc0c6c2930522)) (q (w 0x10f4090846f045e 0x194c32c86210882 0x12cc13982ac8627 0xc4c0b782010cee) (w 0xbec22e84b70776 0x10f4237863c8627 0x1924325865102d6 0x152c2dc86ff0626)))) (q (q (q (w 0x127c25180850122 0xe7c27984eb06fa 0x1e5432b85e90736 0x5242388499097e) (w 0x6240bf82470f12 0x182c22f81510236 0x15220a4c3f705f6 0x11c425f417f89e2)) (q (w 0x91e1a782de8313 0x10a2189c2570e6d 0x1e2430543198e36 0x1db41ce43b987ee) (w 0x13c62c0832c87d7 0xa4e1498291034d 0x136a277c25f09de 0x136e1178229027a))) (q (q (w 0x14ae25582710e61 0x14022a7c03d01e9 0x148a2a8c5410bce 0x84114457580b6) (w 0x162e0dc82288afb 0x1b1a2bbc5d10aed 0x16942c6c4f30be2 0x192e08d84270c7f)) (q (w 0x19da328c257062d 0x1a04079465784ae 0x1a0635a85008ce7 0x135626b84d50001) (w 0x174429344d78192 0xac236bc5050a4f 0x30c1db42b18826 0x1bfe38a86488df7))))) (q (q (q (q (w 0x1cc6061829b0cad 0x5ca3a0c2e50561 0x32407944ef89de 0x137434480010e93) (w 0x1d0431b44dd89be 0x140a0a4c14909bf 0x1d562ae874f8bba 0x1ce23b5c4130d71)) (q (w 0xa7c2e7477b86fe 0x133426881cd090e 0xedc39884d08eff 0x1cc620985910be2) (w 0x1e0e04283ed074d 0x1bca3c2c1a90685 0x1bce22e803b05ee 0x223c5c3cf096d))) (q (q (w 0x12c410283ab003a 0x4e40db822b0332 0x223c6c6d509b6 0x8ac259813d071a) (w 0x10243c6873d0daa 0xc1c197833309de 0x12dc29583c9079e 0x5ac0b3825f09b6)) (q (w 0x13be01d86d508ba 0x128c11e452b8c5a 0xccc25d473d876a 0x112a3c6c03b060e) (w 0x2437c879185ba 0x1e34259838d0f27 0x117422f821b0446 0xcbc0e781a50342)))) (q (q (q (w 0xec379830706be 0x1e3610287928437 0xd7c19786d50456 0x51437c4793860e) (w 0xe343cbc0090f2b 0xc1c1af832f0966 0x1bcc10d87930442 0x117c22e81a1039e)) (q (w 0x164439e421b8076 0x12ec10d42218a96 0x1bcc1838333034a 0x2d414b421b8076) (w 0x86c18083c90712 0x2d60d281a10076 0xf8c259820501c9 0xea41df834d066a))) (q (q (w 0xf241c480dd074e 0xec36a845d0602 0x8143cb421b82de 0x1e322a5c229045e) (w 0x111424e473d843a 0x240a5838d0752 0x12d439e822d0f2a 0x1b5422e845f0a96)) (q (w 0x2d40e781a109de 0x86c183835f065e 0x3ca05ac03b0de6 0x13415c821b8eaa) (w 0x13407944458cbe 0x13cc2ac82b88de7 0x12740ed84450e62 0x30c004814508fa)))))))) (q (q (q (q (q (q (q (w 0x46c2598657071a 0xd7c0d3827104de 0xf3c13d8307065e 0x12dc11481b90792) (w 0x5cc12b82010626 0x1b54277852b016a 0x117422f803b05ca 0xa8c38040b58c16)) (q (w 0x5260a48634888b 0x24c07a40b5816a 0x13040ed878e89df 0x16942f182b9084e) (w 0x11bc0c0452b8ab2 0x1d8430547318256 0xf3c37a473d82a2 0x18c237ac03b060e))) (q (q (w 0xf24388473d8e7a 0x1bf2388c6f505f6 0xae426086fd83b6 0xedc35584268eab) (w 0x1bac251876a8ec3 0xb741d646eb87fe 0x3d436b87308f1b 0x187416b804d0c52)) (q (w 0x1a141f683ff074a 0x1c4406e8335010a 0xefc259840b0e1e 0x18cc25b82450482) (w 0xbec18083c90712 0x52422e803b02a2 0x182c08d873d02d6 0x13a43ba46d7850e)))) (q (q (q (w 0x130c19585e5007a 0xea41f68349010a 0x1dd625482cd074a 0xd6427485a7084d) (w 0x8643bf84cd0a82 0x18a4279812b0be2 0x6a404282d10a56 0x69c1d383a50826)) (q (w 0x1dd419a84b907c6 0xc1c313861d079e 0xa1c08d803b0dea 0x1a5c30d43e38952) (w 0x5ec31646978076 0x150c07a82b90432 0x13a427585010ab6 0xfb426185e50bd2))) (q (q (w 0x150e34b82870236 0x12a41a181a30975 0x1a5e0ed849c8687 0x13ac2f2855d0ea9) (w 0x3c4280850309d2 0x150c25a83430186 0x12a4143811b08ba 0x1b5c1f1835f0666)) (q (w 0x52439e816b02de 0x150e227845f0c16 0xae237ac10f0c35 0x140c275855d0d2e) (w 0x1b408644eb8236 0x9c40f88485021e 0x127425d81a304ee 0xfb423884eb01e6))))) (q (q (q (q (w 0x30c08d84c30982 0x18cc026862c80db 0x12ec0d1847c821b 0x434079410f893a) (w 0x1b42f284e90a02 0x1b6143811b0186 0xb7413b80830011 0x12ac254810f0976)) (q (w 0x156c15c81db021f 0xfb426185e509d2 0xd0c25a83a70752 0xbdc2a1808500da) (w 0xf8c197833306be 0x117c01d844f0952 0x5bc0b5814908ba 0xa1c305811b0e7a))) (q (q (w 0x9043c2406d8dae 0xdf406184b30efe 0x18dc2098739076e 0x113c17285910be2) (w 0x1d520f8c35308ba 0x13cc1a1c5590bc6 0xa1c08d845f03e2 0xa1c1a141f186be)) (q (w 0x3d4026865e8687 0xeaa1f1c08f0dd6 0xfb423ec215010a 0x1ce421284a306fa) (w 0x17942f385a70826 0x12162f785650a92 0xb941f1806d03e1 0x182c08d82f70602)))) (q (q (q (w 0x17942f385010e7a 0x76c24e84710982 0x1914143845f06be 0x127423884c1090a) (w 0x164414382b903b6 0xc0408d83430be6 0x117c305814906be 0x11d43bf41f185ca)) (q (w 0xf8e32286470826 0x11f6251837d08f9 0x197c335804d0e61 0x111c1f1847d0e72) (w 0x1304261847107da 0x17742a085e50a4a 0x7c42ad855d0bce 0xd0c2f985910be2))) (q (q (w 0x1174172844f02a2 0xd7c1a9814908be 0x182c08d82f70602 0x104c32241f1850e) (w 0xf8e20986e68687 0x7400f806f0c09 0x12cc1c6800905ba 0x5f4087821303e6)) (q (w 0x3d418d80c3010a 0xf8c026877701e6 0x15942a4834303ca 0x127423884c90bde) (w 0x169c15c842503b6 0xb942ad85010ae6 0x52422f845d0076 0xd9c1af8333065e)))))) (q (q (q (q (q (w 0xa1c305811b0602 0xa1c39581f10576 0xe3410484b2803f 0x1ddc3b18730821f) (w 0x32c3b8417d809a 0x16042db85db018e 0x5f4335832d0826 0x17c4394417d809a)) (q (w 0x14ac2f085f30b8e 0xf8c1b3c32d0afe 0xd9a1f1c353089e 0x2c1f1817d0686) (w 0x1b4087800905ba 0x7c1ff83fb07e2 0x1cf414381f10576 0xec172844f02a2))) (q (q (w 0xd4c0a4845f08ba 0x7e305811b0602 0x16b414485f90efd 0x104c21285ab0d0a) (w 0x2d400f862e82fb 0x1cf437f864e803f 0xb940a8801f02d6 0x16ba00fc301016a)) (q (w 0x7c621280850eca 0xefc026840b01ba 0xe2412c82450c7a 0x37601d83070792) (w 0xffc08a828b0889 0x4541ff80dd0c92 0x18cc36b87110c3e 0x182c18383c9096e)))) (q (q (q (w 0xec0a4801f016a 0x1694209842481bb 0x17cc08a83ff06cf 0x33438882210c3e) (w 0x54439e86490c9e 0x7c05a860b05ca 0x8860a480dd05f6 0xdec24e84710989)) (q (w 0xae40ed81e50c02 0x16ac2d685610bda 0xffc1458413084a 0x18f4388811b0c3e) (w 0x2d4305845f0c9e 0x88412c82fb003e 0x52406e83cf096e 0xf8e2f684c283b7))) (q (q (w 0x10441a187230d11 0x109406383db067e 0x3c4084810b0852 0x141c28885ab01ea) (w 0xffc1a883e30b5a 0xbec05a845d011e 0x182c08d822104b2 0xf3c25b801f050e)) (q (w 0x2d60ed814901ba 0xfb41d680190e15 0xe2c16983350ed6 0x43c259800906fa) (w 0x1c4405a806d0c4e 0x90417d845d05ca 0x7c305811b0442 0x3741e784b70076))))) (q (q (q (q (w 0x12da00fc1db0292 0xf5425b406d87a6 0x3760fa8750816b 0x1ba2084c5f30a41) (w 0x84a0a4c28f0132 0xf3431b41db8eb2 0x7c12d84b70443 0x18c40fa870286a3)) (q (w 0x544209835106fb 0x37431843db87ee 0x121a1f1c15101bb 0xd640e6847d8b9e) (w 0x133426881b30502 0x17dc25f84c30842 0x17cc2ee85e30b4a 0xfdc3bd85910b2a))) (q (q (w 0x12141a883e2890b 0xd46172844f07b6 0xf6e12d806d0c69 0x98c03644c5803e) (w 0xd4426283e289d3 0x18dc18080f687c7 0x18d400f803b07a6 0x3de1a883e30826)) (q (w 0x18dc0a8841301b9 0xc041c480d881bb 0x98c0b981a501ba 0xec1e9806d04b6) (w 0x3dc106801f08ba 0x54412d837c81b3 0x9dc13a84b281bb 0x18dc209848481ef)))) (q (q (q (w 0xfdc06e84b7079a 0xb9422780d90c6a 0x98425b40d9803e 0xf3413ac62f01bb) (w 0xd4606c801f04ef 0x1b9413087150c9d 0x7c07482e502a2 0x19321bec35101b2)) (q (w 0x7c1be806d0e82 0x36606c83510c9e 0x19521f1c1b9052d 0x11760a8816f0e2a) (w 0x18941ff811702f9 0xb94227845d0526 0x199401d830706a6 0xf541be806d06a2))) (q (q (w 0x5f600f80d901ba 0x5cc0a081cf0a95 0x8a410282010012 0x5f20a0c4db045e) (w 0xcbc1af814109be 0xd4406e83d5060e 0xdf406c801f0d36 0xa6200fc03b08be)) (q (w 0x85206cc2950346 0x1d8c18d41418b82 0x5f602682c10306 0x16d20a4c4030291) (w 0xf2425b41cf8be6 0xa66201839c852b 0xab21a8c1cf0be1 0x11921bec1a10346))))))) (q (q (q (q (q (q (w 0xc073445d8862 0x1bb42dc4485800a 0x8042be8650898b 0x137e070800889b7) (w 0x13ae33d86a50739 0xfae20183eb0985 0x13ce01c803b0499 0x140e24084830da1)) (q (w 0x16e2288c43108c5 0x4242de45258bba 0x14ae14d84d08213 0x131622184c5098d) (w 0xf8a263c5d10b75 0xf8e115822904de 0xed421f81cf0b21 0x73e21682e90582))) (q (q (w 0x89a2a0c03308c9 0x12bc1154227895e 0x139627280008a87 0xab22a4c1710499) (w 0x100c26142ad84de 0x15ce0a2822a8a97 0x9322bec1d50491 0x1606100867703a6)) (q (w 0xab222cc42d08b1 0x8aa156c6770b02 0x15942b145818b16 0xba4216845a8ac7) (w 0x80415682288b17 0x165601b82488b23 0x111a2d5c5dd0b7d 0x11822dac479059e)))) (q (q (q (w 0xdfc27545b98862 0x82e10584d089d7 0x159a2ddc28b0c55 0xb2e165832d0e6a) (w 0x136a2b3c0550dc5 0x11a42c544db84ae 0x16f612c84b68b17 0x20bec46f02f9)) (q (w 0x136400044e389c6 0x6270800089b3 0x67a00bc4ed002d 0x14bc0cf44e18a5a) (w 0x13b629d81fe833f 0x9b20ffc53d03fd 0x1554136452d8aa6 0x14be2bf832c84db))) (q (q (w 0xcb229dc5830659 0x16741ee432d8b0a 0x154e2cf83dc8a7b 0x10ba1eec5a107b9) (w 0x16cc21745558b62 0x15fe2ea84a4885f 0x12922c1c5d70949 0x17cc29644a58bb2)) (q (w 0x14f62f9853c8a5b 0x154a136c5e704d9 0x179c2bf45538bce 0x5e2e880168aff) (w 0x141a2c1c5dd0b05 0x16b41ee45078b5a 0x144e2b2851287bb 0x1362270c5df09c1))))) (q (q (q (q (w 0x17840cf44d98bc2 0x14be2f0852e833f 0x145a27bc5db09ed 0x176c2b545178bb6) (w 0x13b62ed84ec8acb 0x22aac5db0aa9 0x168c28640018b96 0x15ae2d1856c8a1b)) (q (w 0x14ea271c5a309c5 0x155c287453b8b46 0x147e2ab851e8a1f 0x220e7c469039d) (w 0x1dba2abc38d05a6 0xcaa2b6c1f903ee 0x5ac232458585a2 0x17ec1cc823a8b3b))) (q (q (w 0x80c23d82968b3f 0x150c117822b0892 0xbac3b94297827e 0x16861d983b7070e) (w 0x1b7a2d1c091073d 0xe7a2d6c3f90122 0x16ce07a85b18d02 0xc7a2dfc3f90122)) (q (w 0x48421f43198632 0xe6c042849f045e 0x170635a805b073e 0x13422e3c0c50ee5) (w 0x1d408045cb881e 0x11660ab845880eb 0x174607982370305 0x8e409681fb0edd)))) (q (q (q (w 0x14242e845d58302 0x427e45d183da 0x32427240d581aa 0x3d407980950116) (w 0x31404580f089fb 0x11401f84e48baf 0x176e35684248bb3 0x17761f7840f0b96)) (q (w 0x13940fd80c50475 0x49c0aa81530a6a 0x177e0c28183025a 0x3142f0c1fd0475) (w 0x17942ec85de8bcb 0x177e1f7839a8bb3 0xfbe1f7840f0849 0x60c11a84370afd))) (q (q (w 0x134221bc0f3030a 0x1d1c21245e78d3a 0x600084f88be3 0x179400980a10192) (w 0x174407a80f3030a 0x13e60f685090732 0x17461cc81ed0bb1 0xc7a2f9c0bd074d)) (q (w 0x171a300c04d0582 0x1a7427f45c78192 0x18f61fb84288c0b 0x192605d83c7074d) (w 0x137a28cc4e30a31 0x724267464d81c6 0x14bc2c3464f838e 0x138429b437586ea)))))) (q (q (q (q (q (w 0x14de00a84428a5f 0xcd22c3c2fb0779 0x13b4298465185ea 0x4b40c0426b84d6) (w 0x13260d684c889db 0x282335c27f0985 0xb422d40018002 0x11404a80f48143)) (q (w 0x3d402682c88d03 0x627280010ad2 0x3d4079807109c9 0x2820bdc17b025a) (w 0x4b429b40a18056 0x14de21680a08593 0x133218ec04d0639 0x15a620a842706b2))) (q (q (w 0x1922344c29f0569 0x9400446498712 0x18d4324861a8d2f 0xfc3a446498c66) (w 0x1b8e00981808daf 0x1322373c04509c5 0xf1c36041af835e 0x15ac17944c98712)) (q (w 0x121c13385ce8ad7 0x1ba62e484868b9f 0x1bae29d85c508ed 0x9fc34446ed867a) (w 0x7740f085328d13 0x122c0b784628dff 0x109c38d831e8e07 0x1c462f385588e17)))) (q (q (q (w 0x19ae33586a70d11 0x1c6e15b87050305 0x8dc29884ed0ee5 0x1b5c079829d018a) (w 0x158c28481ed056a 0x1c6a11bc4c30bde 0x402150c1530542 0x14b43a780f3018a)) (q (w 0x7ec15a85590aba 0x1742276c27f053a 0x143c2bd84ed0dfe 0x106c29d832d063e) (w 0xfec1ff82a3082a 0x5a276c04d07e2 0xcfc09680450592 0x1b5c21487730672))) (q (q (w 0x142429286bb0bca 0x17a42f585ed0732 0x1b4423984bf0bde 0x5e0ee81e10a62) (w 0x12fc2ec84730659 0x157433f86830e4a 0x5c15b85590ab6 0x19ac1518415081e)) (q (w 0x5c2ed86c6802f 0xce62b182b48593 0x116a296c71d0851 0x1c4415a45d982b2) (w 0x13c42f284dc8bb7 0xb1415f83990a12 0x11bc21483190b5e 0x1a7426944dd809a))))) (q (q (q (q (w 0x19ae27186fe8bd7 0x602084c1090305 0x10b40ab843f0aea 0x1c7618d82f30aeb) (w 0x11642b286d705e5 0x132c27885090dc2 0x137415f85af0b4a 0x11bc29683190852)) (q (w 0xc662078415009a 0x161a11fc673047d 0x14ca22cc3c70712 0x11fc26644cb8552) (w 0x161e244833489bb 0xca2339c5090dad 0xde419a472385f6 0x5dc086472586ee))) (q (q (w 0xea41a682e0821b 0x1ca600280ab074e 0xefc1de803901ca 0x12fa39ac3890792) (w 0x19aa21cc39b0872 0xe6434482b70bca 0xa8c26885fb0ac6 0x18d412b82948cd7)) (q (w 0xc4c04285b28e7b 0x60430081210836 0x3cc28285270aee 0x19dc12480c302a2) (w 0xb0423782570402 0x8a413d87008837 0x8041fb85b3010a 0xb0420d829b04ae)))) (q (q (q (w 0xfdc212441b8e7a 0x3cc3a785a90e83 0x16a612b86770186 0x95c18b84db0295) (w 0x1d1e245846689b7 0xab415a80c30435 0xa6c1be84db04f6 0x1cf412b81770b52)) (q (w 0x18cc31886390836 0x11d4262421b821a 0x7c2156c1270512 0x7c61d283a907da) (w 0xdf607482310e69 0x141c2f286d70001 0x629085290cfe 0x106e1ff828b0e01))) (q (q (w 0x14ea262c75d0569 0x17ea26dc415081e 0x16a6268866b0ce6 0x131413f86ff09b6) (w 0x40c181810876 0x106c23782c5057e 0x13b400b40018546 0x15ac18d443b88de)) (q (w 0x13e438c86ff0dae 0x17dc1b681fb0a12 0x134432587130bf6 0x106c23780010876) (w 0x1c842f244c58546 0xcb424384e5099e 0x136c20a840f0b9a 0xa8c16282bf0cd6))))))))) (q (q (q (q (q (q (q (q (w 0x110c25e842489db 0x158c02d86bb056a 0x17ec2fa85f9025a 0x13b421d84d10cd6) (w 0x11bc262815302aa 0x4b42d444438546 0x55c00085750876 0x6151846f0886)) (q (w 0x174436b817b0301 0xa820bdc50903da 0x103c27842a183ba 0x1bfc21b443b882a) (w 0x128c0fd850903da 0x172c38985fb0bea 0x10ec325836d09e2 0xb1415f85c709c6))) (q (q (w 0x8fc06480c508de 0x7842ea44378546 0x15ec27c839903da 0xdbc18c831f07fa) (w 0x324062846f0542 0xc6621b82a3047e 0x5ec096857b0e39 0x10ec19685650b8e)) (q (w 0x11bc20a840f0632 0x10dc151823f0192 0x10fc09385d482f7 0x12841cc81ed00b6) (w 0x134438985fb0bea 0x314064843702f6 0x11bc15082a3047e 0x86c1be863482f7)))) (q (q (q (w 0x17c41fb80168633 0x14ca00bc2a307ee 0x22c04a84e3055a 0xb0423783f70b66) (w 0xdf62e380f2855b 0xdbc29d83810bbd 0x60c30086ff06da 0x141435a85270aee)) (q (w 0x10de160846f0a02 0xfdc156827f046d 0x5a11bc46f0542 0x67411b401788de) (w 0x5c31942ad855a 0x5e10d83190c72 0x7c61c483c903e1 0xc661c483c9074d))) (q (q (w 0xfb418c817b0cb9 0x169407a8425010a 0x83415185e709fe 0x15c20bdc6390816) (w 0x17ec26944438bce 0x17240798509090e 0xbcc1e085650186 0x110c3bb448785ca)) (q (w 0x11bc385836d090e 0xf240f886330576 0x19720f8c40b0712 0x55410681f10002) (w 0x5ec0ab82a302a6 0x5c10d810d0c72 0xbcc37f817c8003 0x1a0427e84e30ade))))) (q (q (q (q (w 0x5ee21b86d70bae 0xa7411f80c9046d 0x14c20bdc17b033a 0xab20bec43706fa) (w 0x5f414e823f0192 0x5ec2ba812d024e 0x11bc38582a106da 0x32620586330582)) (q (w 0x5540a982ad0c65 0x5c00086390192 0x116a000c10d0436 0x11ac21681570212) (w 0x3261fb85f0802f 0x42607a8675084d 0x4361e284ad08c9 0x12fa000c11b0001))) (q (q (w 0x158c34182b70dfa 0x1b1c1b485fb0bea 0x19441de840b0832 0xea41f6834d080a) (w 0xe5c1c480bb0c92 0x49e151861b0616 0xcc41c884190779 0x1641718009065e)) (q (w 0xbec391832300a2 0xfdc164846b0c76 0xf2c1bd81270c6a 0xa8c20d40598c72) (w 0x95c2ff863100b2 0x156433f823a80b3 0x16602c8000824f 0xae2096c3890d41)))) (q (q (q (w 0xb8c19341538d4e 0x7540b941558db2 0xca20b9c46508c2 0x18c2028c05106f6) (w 0xddc20c417b84ae 0x5f61de832907be 0x67631584050669 0x7940ce80170c71)) (q (w 0x5f417282fb05ea 0x1841d48319059a 0x1a40bb80e90daa 0xf2c09683890092) (w 0xbc0be8648833b 0xc2c0ce82fd0782 0x6761c483970796 0x1c3c0eac4330965))) (q (q (w 0xb340be840905f6 0x81405583a90632 0x4b41c480610012 0x752096c1030796) (w 0x1064233821f07ce 0x5f41bb84930632 0xf0401780370652 0x67409682fd077a)) (q (w 0x1a41e5817701d2 0x1840aa412d8712 0xca400e832282fb 0xf0c1c7841906ee) (w 0x5f400280e50782 0x79400b863a81cb 0x5e17282fb0092 0xcbc1bb82e30645)))))) (q (q (q (q (q (w 0xf041e1838f0832 0x3940018155005e 0x5dc0748639002e 0x5ec09680690796) (w 0x5e02c82570002 0x1c6a024c0ab0751 0x1adc1ce405982ae 0x1a742674069884a)) (q (w 0xf2c00b84b681cb 0x1ab426640018002 0x46c0004017884a 0xa4c11440018c6e) (w 0x11cc21e412d8176 0x11cc25f4155857e 0x56c11e417b8d06 0x14cc29884e30b8e))) (q (q (w 0xd641aa845682b7 0x6760f182b882fb 0xe7a099c1b10265 0x13020eac2c7012a) (w 0x170c23b41f1850e 0x694157421b89c2 0xc42a0421f8556 0x109435583b2846f)) (q (w 0x15e02b80fc8543 0xaae07d802f01f9 0xab611585810295 0xabe23d81430891) (w 0xafe230801f08c5 0xb2633786a50ed1 0x111a171c4310891 0x75c2be42f38862)))) (q (q (q (w 0xbf61c483c085eb 0x195a1a6c17108b9 0x168a1acc2010b2a 0x10c415f43698582) (w 0x31c06584e486fb 0x10ce1c483a4878b 0xbf221bc3cb096d 0xb041cf42fd81c6)) (q (w 0xa861c282a08887 0xae2239c3f1081a 0x10c425941af835e 0x12860fa8214890f) (w 0x12f61d28023074d 0x3c2262c1150b7d 0x4541fc84e18b62 0x46c07844ed8122))) (q (q (w 0x2441fc839e89f3 0x104c15186908123 0x2e416983ac8a83 0x15ae17b84608acb) (w 0x15be12e813f045d 0xea22b8c1bd028d 0xbec193457585a2 0x15f613184b68af7)) (q (w 0x8a22cac3c9077d 0x49c15a45a384c2 0x7960f282b68b53 0xf241de8039077d) (w 0xe3c19a45b18712 0x1b641e083c306c2 0xc401b83cb0652 0xde01b83c086c3))))) (q (q (q (q (w 0x1b1a1c7c1570e29 0xddc19543c18826 0xfa41f283a68787 0x170e1c683a68b7f) (w 0x112a2e4c38d0ae9 0xa8c11d45cd8862 0x5cc1b084648ba3 0x1abc269436185f6)) (q (w 0x175e21883608bab 0xad22efc2d10645 0xb442194601822e 0x192612d84b68867) (w 0x12b42258571088d 0x29605285c88ae3 0x10622e4c16b0499 0x96c03644198662))) (q (q (w 0x19461ea86488c97 0x1272335c48f0891 0x11ec2244673868e 0xe8e1d1844a8ceb) (w 0x8f2352c2870569 0xf34324423d8d26 0xb6420e87128d4f 0x65a16cc2a309f6)) (q (w 0x1e0220ec16703d2 0x5720dcc4470372 0x57622b845b0396 0x80412b80bb0455) (w 0x13ee1fb80168397 0x182a355c11d0bfd 0xfdc39546ad8236 0xe3405584e68db3)))) (q (q (q (w 0x15b62b682148dfb 0xeda0e7c37f039d 0x165e174858b0b2e 0x1a12339c67305c1) (w 0x652385c3ff0516 0x1442387c13d0032 0x12c4115451182de 0xe241e385748963)) (q (w 0xa8c39084ce8e27 0x1c6e20984cc8e2b 0x1d1a34cc3f70d31 0xd94183471d82ce) (w 0xd62391c4630e43 0xe242ca435984ae 0xf1e1e384328b2b 0x1b2052c3d10149))) (q (q (w 0x10040bd443384c2 0x106e08b841a82f7 0x1ca22d6c1150b59 0x10b43a24729871a) (w 0x14c428185548e6b 0x13340d981cd04ce 0x154c2fc84bf09a2 0x164c2cc86830afe)) (q (w 0x7f406780730cf6 0x99c298407386fe 0x134426681b3039a 0x166434185f9097e) (w 0xbac06883b50b26 0x7f627a84f709aa 0x13440d982670995 0x166434185f9097e))))))) (q (q (q (q (q (q (w 0x6cc29844f78b26 0xaa42e985e3097e 0xf722a9c23304ce 0x83c196809d020a) (w 0x13442fa85f90afe 0xb9c174842f0aa6 0x138c27284f70762 0x7f406880cd0ee6)) (q (w 0x99c154821a820b 0x17e425f84d10366 0x19ec2c985990d06 0xb041bf8073020a) (w 0x174a039c2bd0586 0x33c11984e5085e 0xecc26882eb05d2 0x41633e869d0762))) (q (q (w 0x162426180730739 0xb0416181050bc6 0x6cc23e407386fe 0xb9c17482670552) (w 0x134426684bf0986 0x19f434e85ed0762 0x1cc1cd85890b1e 0xfc0c0407386fe)) (q (w 0x19f411e403f82b2 0x31c1da41058cfe 0xa620acc2e9070e 0x7f625184c30eda) (w 0x10b410dc2e908ad 0x8f606383b28467 0xe6a133c2ef0e4d 0x1a0c35a84010316)))) (q (q (q (w 0x135427a809c8317 0x4de0d58136813b 0x165a02bc0b100ad 0x104c31b42998186) (w 0x7d414382d88553 0x33c068809c85b3 0x4640ce42ef819a 0x7d409382b2833b)) (q (w 0xcec21241278546 0xdb4368433b884e 0xf241e98614876b 0x1006160844087bb) (w 0x10be33283cd0c25 0x1106271851d02bd 0x13de1ba81e30da1 0x12721eec3dd085d))) (q (q (w 0xce42fd442f891a 0x6f40da849c8673 0x4d628c8134836b 0x6f60cb801b0321) (w 0x4d20c3c18708cd 0x4d610982150026 0x15ca18bc253062d 0x1c9a058c0b104aa)) (q (w 0xf441d64519857a 0x8ea059c2d30166 0xc1a2a9c1f5019a 0x104c03945558066) (w 0x15fe06683b680e7 0x165e12882e50df5 0x174e2248781088d 0x561cd801505dd))))) (q (q (q (q (w 0xbbe2098541076d 0x1bee13e82830a69 0x1e2235fc6bf0565 0x1dcc21d472787ee) (w 0x9fc14486d08e7b 0x1d1e08d82b68e8b 0xda3a4c08d01a5 0x167c26940378076)) (q (w 0x33415185410d26 0x138c28e47518826 0xfc4281475582ba 0x19bc24f821a8eb3) (w 0x1c6c2fb87170b56 0x1a4c2cf421b8826 0x3342cfc6c70d22 0x1da23b1c2a30ebb))) (q (q (w 0x84a3b2c4bf0eda 0xa8c02c476b8256 0xae4382818480b3 0x15fe209857e8e0b) (w 0x10f23b8c0c501e1 0x84a099c43f0266 0x7ec11c443d83ee 0x105424084cc8473)) (q (w 0xe1420b83b08eeb 0xd04214477785d2 0x10fa1a0c36f063e 0xe1c3b947818026) (w 0x1a9608d86a48f0b 0x14ca1fac3f50851 0x1e323c4c2a5053e 0x5e43a140b98172)))) (q (q (q (w 0x7416f41798566 0x1da416086b28f1b 0x79608e81e48d67 0x5823c7c4750981) (w 0x5860c08185038a 0x60a0c2c2a3099d 0x7fa09bc181026e 0x4bc10c418189c6)) (q (w 0xa243c741838506 0x1e3e0b8846483ff 0x582006c00d0dc5 0x26c3a441618a36) (w 0xa06140843c8dc7 0x178221ec07101a5 0x6cc23b45e1819e 0x1d2609d86748367))) (q (q (w 0x57207dc0c301f5 0x6ac15940a18142 0x14ca09ac213026a 0x18723c9c27d0506) (w 0x47c2ff47958516 0x4fc2e647978c36 0x7a40f581a68f33 0xc5e09f83168f37)) (q (w 0x1822016c02d0dc5 0x4bc10946e38e96 0x12bc2ce412f8506 0xd54196479d8b92) (w 0x109c1f7833b078a 0x3ae20980eb012a 0x14623cdc79b032d 0x25427245198586)))))) (q (q (q (q (q (w 0x334305479f8116 0xc84103879a8f43 0x17260b5879d0b92 0xb23cdc1b10425) (w 0x1c8c232402d812e 0x19ec07583b0812f 0x3ae1bf85990d76 0xfaa391c3d7096d)) (q (w 0x125423343eb8516 0x1e8e0f481bc8f3b 0x7ac2e48555032d 0x12dc0eb8365034e) (w 0x12bc127868b0b3a 0x118a2e4c24d040e 0x150433d47a58916 0xfdc03947a78826))) (q (q (w 0x1ea6123844880e7 0x91a35bc6b70ed1 0x91e22584490046 0x8a411782030d95) (w 0x1e723d5c2930d97 0x159e0b6856705fe 0x11323cec0cd0f4d 0x119a3d6c479059e)) (q (w 0x5ac2e447af88fe 0x158c0bf81348b93 0x25e0b58096826b 0xf02164c37f0591) (w 0x65a34fc4c30d3e 0xc860b5859d0642 0x1eba133c2f104cd 0x3c18d47af85ca)))) (q (q (q (w 0xc6e1b18334801f 0x132a1b1c1f50ba1 0x1e940d3429d853a 0x172612c85c88997) (w 0x182a2e8c29b0be1 0x137415f47b184c6 0x1d4e2c7875289bb 0x5ca35bc6b70841)) (q (w 0xbfc00447218e42 0xb540a2844a8f67 0x1ed62a8821885ab 0x15aa2b3c5670011) (w 0x5443d7456b8912 0x133414f85028f5f 0xba41c747b789a2 0x1ee638181a6871f))) (q (q (w 0x422253c4a709b9 0xe5226ec11b009a 0x1d3413c808107d2 0x8040584081840e) (w 0xfa623587348163 0x8ca0fec40303f9 0x13cc1a6423388d2 0x1a61bf80688e6b)) (q (w 0x18223a6c11301e1 0x34a3ddc1170236 0x104c07540d385e2 0x15ae2b5833481d7) (w 0xb8a3dec4af0495 0x61a0dcc4310372 0x694245841d0aaa 0x69634680f0830f))))) (q (q (q (q (w 0x6922aac5690efd 0x15b20d2c387018e 0x60e0c182190262 0xeb22b6c7890569) (w 0xb743c8868d8042 0x1efe218870685bb 0x25e04b80390b39 0x165a0e8c1d1034d)) (q (w 0xa6c23f84670d16 0x19f420984d1099a 0x1e4c0c145978d3a 0x1f060b585968d17) (w 0x15fc08287af0999 0x8640d582b8820b 0x1a7408241ab8506 0x41620980cd0cfa))) (q (q (w 0x1ba2141c2d70669 0xedc26685a106b6 0xd6e01c824e85af 0x15fe02082eb0b6d) (w 0x15fa0b0c4d902c1 0x73426844d98196 0xb5e16b81cd899a 0xcac1d382ff0aad)) (q (w 0x22266c3cf0652 0x74256838d046e 0xf3c26683a7075a 0xa8c3478362846f) (w 0x1a7416b44cd8826 0xa7c37f42d78cfa 0x27a2abc2b9056a 0xc6a04fc4d509ea)))) (q (q (q (w 0x1afc3b5431b868e 0x3c42a884a089ab 0x19f4349821489eb 0x3c428084ff0db6) (w 0x15fe24f83b08aa3 0xa62347c4a30e71 0x546124824b02a2 0x23c14cc7b501e9)) (q (w 0x33427a4285850a 0x5060a0855289eb 0x186a2a9c1dd056d 0xa942a946bf822e) (w 0x1ba60b882488aa7 0x15a239cc3d10ae9 0x4c04f476b8d3a 0x24c04484e4813f))) (q (q (w 0xc9616883248f5f 0xcd23dac4ef09c5 0x3341b147c38716 0xcac01983228f8b) (w 0x1f2604984e28f8f 0x1d5211ec3870479 0xcaa0acc2e902b2 0x1b840ac4387831e)) (q (w 0x10402385a50cfa 0x566174871f084e 0x84a297c52f03cd 0x146c098819f04fa) (w 0x344097815f0882 0x5fc3a185e10476 0x16e2097c1f50732 0x12340da41318912)))))))) (q (q (q (q (q (q (q (w 0x57e0d0832f06f2 0x6d608b83ff0889 0x3a4372823b8516 0x186a13ec2610c3e) (w 0xa1c12d8631036a 0xd5c2bf41b584fa 0x474213417d82fa 0xeec279830684b7)) (q (w 0x118c232824d0912 0xd7c1a5833484fb 0x6f403181968697 0x11240dd85d280c7) (w 0x3d4008839e837b 0x1ad42d78509012a 0xb4422640118b4e 0x78414487048883))) (q (q (w 0x17c2ff448d8236 0x1e4202fc0fd0c66 0xcb207ec1450a86 0x77c1ba451b87e2) (w 0xcbc1a3842e83bf 0x5060fa8140868f 0x133a217c0010c89 0xa6c3524543854e)) (q (w 0x7d414385a88aff 0x22c04a84e28bc3 0xfb436a83aa8bff 0x187e24782f28757) (w 0x1c1620882e70b6d 0x1d0e1b783fb0851 0xca23aac3010261 0x44c14247cb807a)))) (q (q (q (w 0x1a36012868c850b 0xcaa0edc28703b5 0xdb43b047258e4a 0xac07947cd8822) (w 0xe3402447cf8082 0x3761e680dc8093 0xe9a3e8c405074d 0x14ca3e9c38d0156)) (q (w 0x10223eac55309b6 0x1a12199c32f0666 0x128c3b447d78826 0x1f6e1e6857c8fb3) (w 0xda23eec003017d 0xc1417e476d8eda 0x13ae20984ea85fb 0x1d72034c3f700d1))) (q (q (w 0x11e4179475d8826 0x11c020877288f3 0xf241c483bc8fbf 0x19c633886d08fc3) (w 0x108220cc32f0831 0x9323f1c41506da 0xc923f2c20901c2 0x13c2192c05505f2)) (q (w 0x104c240866f0f0a 0x16c437b85948f0b 0x16c600387dc8b2b 0xf2425e85950631) (w 0xa8c0f244bd8712 0xb4c32684c883cb 0x5f61aa817c8993 0x6de13781b703a1))))) (q (q (q (q (w 0x5ac129870f0625 0x45c38541d1827a 0xcbc1af86f88def 0x61e0f4871d030e) (w 0xa5415f84af025a 0x1e12197c25f0f16 0xedc16283850a6e 0x16ac0aa843f0cde)) (q (w 0x17d42fb805b0e2e 0x86c174842d0826 0xb14007435f88d2 0x55401583850f0a) (w 0x162c3378233076e 0x104c174835f08d2 0x1c6438b85f500b6 0x3e21685f70b56))) (q (q (w 0x11540aac77b0d45 0x8d40c042338e2e 0x844009807104d2 0xbc41ce85830986) (w 0x115c1bf867b07ee 0x1a0c35a84130d46 0x8cc2d587170bea 0x11440aa40138bee)) (q (w 0x8d4107818082ab 0x130c163807104d2 0xbc421f839d0b06 0x4c1bf867b07ee) (w 0x8cc0aa86a308ae 0x1a0c02d86b50826 0x17dc2d587170bea 0x41c04e4013885a)))) (q (q (q (w 0x130c038820f058e 0xbc41ce85830736 0xdfc3a0867b07ee 0x1a0c35a86a308b6) (w 0x17dc2d587170bea 0x27621685f90d76 0x1a8c1bf83f70871 0x1ad42098013013a)) (q (w 0x3e00785f50d06 0xedc1d8849f0141 0x1e3a009c6e10cfa 0xe4c384409d85fe) (w 0x139a050c335034e 0x41e1008229048a 0x5bc28881d704a1 0xcd42da830682ab))) (q (q (w 0x10c423283650303 0x75e1c98391000e 0x80413782430451 0xd3c2b582de841f) (w 0x19dc111844b0892 0x12a400284310102 0xe4c03f8391071a 0x83c0eb8462800b)) (q (w 0x16218807b000a 0x9441b280e10301 0x12e4003846508c6 0x80400284b304e6) (w 0xd3c2b5407b8862 0x894123844b0892 0x41c05580770cee 0x9c425c827300f6)))))) (q (q (q (q (q (w 0x10c400284b301ee 0xa2c31240058402 0x5bc15781a680f7 0x19d203fc0050862) (w 0x55412681a7044a 0x1fc002820100ee 0x6fc11640818862 0x132c083c1430892)) (q (w 0x10c4002807f0102 0x91c2b940058402 0x2203fc14505aa 0x112c0118247013a) (w 0x8042188143020e 0x95c2794081800a 0x804218817108ca 0x1fa083c0050012))) (q (q (w 0x804218810704ae 0xa0c3ab833480ff 0x94413984b30716 0x80422f83070072) (w 0x10c438182af034e 0x2201cc48900fe 0x1e440044107828a 0x6060b88155820e)) (q (w 0x10c4002803908ca 0x604231403980fe 0x1fe03f80050862 0xe404e82d50011) (w 0xe6002843100fe 0x1fe218800502a9 0x161a04ec3050f1d 0x112a0aac00905b6)))) (q (q (q (w 0x69c3be8155020e 0x1194230816f0102 0x27403f80050402 0x1ee2083c4310072) (w 0x112c16d83350efa 0x8040408009028a 0x10c404e807f000a 0x1601c81070602)) (q (w 0x7f201cc0e30a91 0x111a03fc1490132 0x10142d840818506 0x2661c583a9074a) (w 0x6415f84ad0751 0xc9c1bd849300c2 0x118a083c3cf0646 0x91c2b78297031a))) (q (q (w 0x52612e8431027e 0xed202fc6a300bd 0xcec212842707e2 0x606000862c82ab) (w 0x177a07ec0bd01f9 0xa3c03f418d879e 0x6fe1a7834680ff 0x17a0ebc2e70f99)) (q (w 0x77c27b405f81d2 0x7f6167847883bf 0x1ea20cec2890339 0x83e2188799027e) (w 0x112400e84910331 0x1e6409f820f0292 0x13f200ec25d0862 0x105421d832d0fbe))))) (q (q (q (q (w 0x83e1b783f48293 0x104272879f0ee1 0x4c2020c4fd008e 0x10c43ab83350606) (w 0xa8c19c81848263 0x2a42e141138226 0x88e12f84b68423 0x12bc1038749034d)) (q (w 0xe642b181788467 0x5ac190827c82f3 0x14242d7876a846b 0x1214156424789fe) (w 0x97612b84b684a3 0x1462134c4e30d15 0xe7c1ce83810706 0x936100824c84e7))) (q (q (w 0x732128c2510b21 0x46c31e427d8826 0xab62098762852f 0x7962fd856303c9) (w 0x12b42b8801b0e0d 0x7840a981fe858f 0x1b242a941538512 0x154c364827c85b7)) (q (w 0x158435d876a85cf 0x49424642f18ab2 0x7960f283c0824b 0x83a190c2a30c01) (w 0x10419643398b4e 0x5ee0bd8338868f 0xce620683850d71 0xd3e13f82890a05)))) (q (q (q (w 0xfec210833d097d 0xd7e1f886a8867b 0x9e218fc047063d 0x103c3bf43818972) (w 0xabe21882ae8727 0xa9e0fd82a704d9 0x89e11383a3045d 0x150420986930b51)) (q (w 0x5e4399422f8236 0x140c23e417982fe 0x1a620980688737 0xc8a1d1c4130be1) (w 0xbc12742f985f2 0x6c410c43b58062 0xe3407385908363 0xfdc1ff862481cf))) (q (q (w 0xfd61fd87588433 0x5fc38b868f0425 0x108638d85fb0bee 0x155a1cfc73b073d) (w 0x8d221cc5530f26 0x1c0c12c84950466 0xd6c1a642338862 0x76c34b829b02e2)) (q (w 0x1431781f30412 0xe8437a41db8242 0x1f415486350dee 0x156203ec0e100ee) (w 0x92c14d86a501ca 0x76c39a800900fa 0x11240dc81bd004a 0x11fc24784b5088e))))))) (q (q (q (q (q (q (w 0x1c9c21882bf0466 0x1f6002862f0236 0x39631a83d30c15 0x11fc36c85f50e35) (w 0x18bc1438431057e 0x1f430541b9800a 0x1f407281b90442 0x109c1aa86ea80fb)) (q (w 0xfec34186bb0982 0x1f5c2fa85f907e2 0x39638d84130842 0x10141d380850531) (w 0xe2c02682850c4e 0x191416880810cbe 0x46c22481210cca 0xefc1f384ba8373))) (q (q (w 0x1a5c1048391090e 0x3940dc809d0c9a 0x6a430587270236 0x174c09080250346) (w 0x192424784470892 0x1224143807d0b7a 0x11fc002862f086a 0x1722002c431057e)) (q (w 0xf2c2bd4025812e 0x25e002863080fb 0x27625c83e1090d 0x12bc2ce83bb0049) (w 0x5ac12c8249049e 0xa2429a40258b7a 0x68e090831281cb 0x151426383f70d65)))) (q (q (q (w 0x8da0dcc5470b1e 0x109421383ed06d6 0x76e000862e837b 0x18b20f9c4ad0d81) (w 0x104c35b422184b2 0x1b140aa423386fe 0x176c152829f0306 0xbc43524183850e)) (q (w 0x1394271832d0f12 0x1a1c0c180930112 0x1f5c1f8841309b2 0xd7a0c1c2870236) (w 0x9f43b584250d0e 0x178c34e84130e36 0xcba11ac5ed0d76 0x1eac0d082378916))) (q (q (w 0x8d40ff427d8176 0x18820c1c11b0306 0xd0426d42858dee 0x123421c855302aa) (w 0xa040aac04d0236 0x1b6c2bb85610b5e 0x140428285070a12 0x1f3c0b0434188de)) (q (w 0x586026846f0e62 0xd362d385f50aa9 0x1aa421c86c90e35 0x10e2173c2e70a76) (w 0x91c26e80710f6a 0xb9c1b6870505e2 0x1a1426c83fb07e2 0x104c31782870236))))) (q (q (q (q (w 0x2ec1284071809a 0x173c26142518402 0x17b4268871b039a 0x11d42c4858f0d3a) (w 0xdfc1b687650ed2 0x8ce1fb84130466 0x18dc173c6a70c61 0xd5639381da85e3)) (q (w 0x17a410986c30fb1 0xa1c09584c30372 0x6e623783f70c5e 0x127c04281a3087d) (w 0x1b0c29287690886 0xe430684c30bd2 0xd540dc82570402 0xfdc318809708de))) (q (q (w 0x220d1c62d0582 0x1f9410081d10072 0xe6318825902d6 0xe601c83b90c5d) (w 0x68c32383550c2d 0x25c17886370072 0x18441aa864082d7 0xbc431b803902d6)) (q (w 0x148c0b04039812e 0x5520b5c12b0a02 0x149c2bc86bb0abe 0xa041a081610a52) (w 0x224049816b0db6 0x46c237812b0532 0x18bc31c8287009a 0x18b404b844f0002)))) (q (q (q (w 0x18d20aac6330c16 0x18c412c8637052a 0xf6c0aa41618072 0xe6318803902c2) (w 0x15fa0aac1830c8d 0x18c43e080250ab2 0x113c03881550072 0x9601c820d012e)) (q (w 0x18c4038c64b0c15 0x10f416b4155804a 0x1ac417585e30136 0x18d41fb82b10986) (w 0x104c227802502aa 0x9631982870072 0x72c0968139046d 0x80404b83d704a2))) (q (q (w 0x5563188257096e 0x1b431a82330c71 0x95c01c8097089e 0x18cc012862f0c62) (w 0x16442a486d482c3 0x1e04077416b8402 0x1f7c24f82c5061e 0xecc1db85a1084e)) (q (w 0x142438b86bb047a 0x1dfc2fd85f70bf2 0x30c0eb847309e2 0x7fc1a6805b02d6) (w 0x18243148687046a 0x1bdc3dd8413089e 0x18cc0b083d702aa 0x943178257096e)))))) (q (q (q (w 0x25c01c83af0826 0xaa437b40258c62 0x19941aa86148073 0x1892077c4130686) (w 0x1b8c08d80c90e96 0x16442a480ef0536 0xe410085c90cee 0x95c3c58437016a)) (q (w 0x32604b80250c62 0x13ac00480b70c4d 0xfdc061808500ee 0xaa4356874080ef) (w 0x9ec26185ed0d76 0x3be1fb82010452 0x1ba415486ad0ba1 0x8041fb80ef00ee))) (q (q (w 0x2d401c80c90c6a 0x18c412b84370f16 0x1c443524039804a 0xe7401683b280ef) (w 0xb61fb837f0562 0x32630a86dd0c91 0x1b0c06484130059 0x130c2f185e90cfa)) (w 0xa1c31a83f70e4e 0x5b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1026920226614485017),(2,15504023735),(6,10920940888539839766533),(7,14131183298212283473944),(8,13023815693936053395461),(9,8377363106487111451337596602859560),(10,56494056017969720086927536568496480277),(11,60479448514592),(14,69823915646403678127333529),(15,15503777959),(18,15503786038),(22,7896161327278836858933),(27,972895731106242695),(28,15503630390),(31,89464348038143194538647559),(32,123622995615123214654767129),(36,972894630655205523),(40,972888033719361671),(41,110511187443849),(43,65288783476248604302254213),(44,31435871586983913246162952),(45,3416421),(47,55616491349508641578876944),(49,495231632795869496454140788870),(52,47834460323860),(54,14295695513),(56,14295687192),(57,47834460659767),(58,1270064574820999191),(59,51681207689241),(61,116558702215229),(62,1040449724913057928),(63,5704687645),(64,8707894651365021622478),(72,1531270607113789465),(75,15504023606),(76,66196658576715274691739783),(78,8523427207879213932722),(79,25388807397082652290990086),(80,68311909785617108902969491),(82,1031441426146336915),(86,689132662241525788),(88,1031424932129742981),(89,990909029500002437),(90,13490389145),(92,8449599696438547423365),(105,255041944849045820856086970372),(106,3173083187703512612868),(108,12685050012),(110,14429888665),(114,224854221996078),(115,4340963081415819253470880695746694),(117,1932092074602209301),(123,124258908332187),(125,7969822190145161560087),(126,1031441425005715589),(130,1860113645535944729),(131,571992680866223104127822659718),(132,3468348191421449273352),(134,8523395679381877997718),(135,1126024165952250003),(137,495428948050812953),(146,3837125451856484564997),(147,270246217769156630),(150,7859141737249454276765),(151,8782535928677774469136868375380008),(152,1040457422635303047),(153,7221260807318735326679160785797124),(154,8782530965129594421658007711662086),(155,6004316231099598000573751083728900),(160,26296424243129542303227924),(164,46524906904239302009592674665856442386),(168,3854113441943198152676959230550089),(169,55528357437472),(172,141574580437465031774965210708468721516569),(173,51509674068472335329081600336944316420),(174,7261830578286269596025549368918022),(175,1035940627727360165),(185,8523413684433464918150),(188,15975159623998408925225),(189,454910296776581152),(190,108211478896886720404004943),(191,3547445),(192,1026920232117780505),(194,25636487223),(195,4827785482883915231904952137121961),(196,25503309916),(197,229253879316557),(198,1031441426616492230),(206,175924880547857),(207,216057927548972),(210,3468379716618840866835),(213,11807303344999421444116),(215,14020966698481579565088),(216,11363685274753373151252),(217,1639370194458083389),(218,12416417945),(219,12819341489),(222,106393995481226652668379168),(223,1035940627458949294),(229,959367338091905181),(230,25636356143),(231,31133566489239492302766102),(234,12544240884268098854917),(235,391856603189739542),(237,1026867997530464281),(239,27203819665191654587318321),(242,47832447131665),(246,3547433),(248,25502253109),(249,8523418197930911801494),(254,127008962617545),(255,25502195757),(261,59379936641084),(263,1585313803246575648),(264,990910679572783251),(268,14228357213),(269,495453140528324681),(271,1564854),(272,12416639016),(273,14496997545),(275,69219010019235597269770404),(279,3210012724991398977558),(284,1396149973305188390),(285,450589),(286,1540282755445891091),(287,18740379517029239962648584),(291,18858237984),(294,828762948898177174),(301,193520355377169),(302,14497013941),(307,31133160660864922755940356),(308,762601591532301567116917653508),(309,19042574141505591390339090),(310,15384863813639971684378),(313,102762089251001896586608646),(314,14496768052),(315,14429659188),(318,69823878757410334242578589),(321,1031444175731146949),(322,100066027880502),(329,103915996954781),(330,14430150840),(331,193519751397401),(332,18135842811238431282331656),(334,222105577119788),(336,3468402267056731586582),(339,1878034033922203674),(340,1753183),(341,7969822190145161560199),(342,5838921753),(343,127008962420909),(344,5839167558),(351,15973802210),(355,567040921078029975302104744073),(356,31133566520768538924982345),(357,30226466255621554296102916),(362,1031448572972146821),(364,3691421734),(365,210559631171616),(366,8449626720235536687237),(369,129757876101284),(371,14429659190),(375,47833453879318),(377,129757876101316),(378,1076461478293684399),(380,7969930302377963323527),(382,8523368657785120546951),(393,100617461989524),(394,1531305793096949828),(395,1031427681043259561),(396,120960709206164),(397,131406270963909),(398,99135754491495030974652441),(399,99135754491495030840303621),(400,175925887426589),(402,69218862422775455957721223),(406,224306412503116),(407,589329282578598419536354287773),(409,14832754844),(412,414381199336194080),(413,193520355352608),(414,208930832367693),(419,5679297543922090788354788400824345),(421,130306759336135),(423,499956189527375933),(424,3137893),(428,104465887043719),(432,8523413693780588937384),(433,170427993726998),(435,226505570050080),(436,102762421323924269040902169),(442,3320778767723590647824),(446,15973802213),(448,8080529691580627828890),(451,65289669010055928265121957),(455,463918595274367017),(457,1720431138856091692),(460,3547447),(461,33551012259561783586832428),(463,1481734860644581396),(465,50583373856800),(469,7859258839086304116829),(474,855785096552194183),(476,10201243701),(480,25636298807),(481,972891332455989384),(482,1842020078028251140),(483,1031445275377049801),(494,119302783664152),(497,7047484998006233858196),(500,13134545706772720951337),(501,46734747344916),(503,193520154091552),(506,499956189728555052),(512,107598382897339361951031332),(524,1827021),(525,507933),(526,1040432680737775752),(528,4058675547870616526884),(535,8412679167448890130457),(537,14295670937),(539,14430052536),(540,1819630174875230240),(541,26575888460),(544,1062975420436652196),(545,12544240884268099248148),(546,50581561860128),(556,1040453574143418569),(558,127008962560166),(578,117657945956485),(579,1126026915805282482),(592,1387141674270367764),(594,235302065684530),(595,210023567122526),(600,950360688592978068),(606,122060556394709),(610,382843353668198408),(612,8523364153085176357047),(614,47832447229974),(618,30527664611779644701933609),(619,14351814601070975533060),(620,3468379739159299039239),(621,27179868236),(622,3468348213962511425556),(623,968374535333134468),(624,27808430103891370167156756),(625,222652312633348),(628,14295572633),(630,382843353668198422),(631,10330415389651463372805),(632,217709342736460),(634,26296350433634148407255060),(636,153933305790484),(637,60479448457248),(641,4095641104608263618604),(643,3514649),(644,3547417),(645,3219739),(646,3318043),(647,3350811),(649,3547421),(651,3252517),(653,224306613829708),(655,3350823),(658,3449189),(661,25637150814),(662,31435465871218028161794056),(663,2140043014223769698320),(664,217707194990636),(665,222105241501740),(666,224854020571180),(669,222657145061452),(670,15237433993832704917530),(673,210014103363639),(677,208912914022429),(679,1261083214357930004),(680,232759023736076107084845989908),(681,175925014896672),(689,3547457),(690,8117540287063193264261),(691,8523301086745326665860),(692,210030343872544),(694,1819630175345016864),(696,8449559153044570308740),(697,8449437547608159715461),(698,8449581680390569533588),(699,3481929),(702,14496899225),(704,828761849185280148),(706,8449581680390435315848),(710,27716730935),(712,828762948898046100),(714,999917329071644804),(715,1860113651979305047),(716,3514711),(719,423386197889835030),(721,846776247694598292),(725,3449191),(726,382849953355243545),(728,810733705035423879),(729,27808430103891370167140360),(730,125909249663177),(731,28412966809682178847457288),(732,130857387729094),(733,126454307012669),(735,986407079945396372),(736,8458230325794783761826883509592132),(739,1787959290313760772),(741,25636331582),(742,127008962543780),(746,495447641426477088),(747,8523427204579471048872),(748,108202698242201285109817351),(749,51681207746592),(750,50033483825184),(752,279253417023766550),(754,1396149973036507155),(755,27716730942),(757,227056533880894),(760,51683221028896),(761,8117540287063797440645),(767,1824004580007124998),(768,175926021685277),(770,3137817),(783,131407143542980),(799,23690199095),(805,14295687321),(807,25635987503),(808,13490380953),(811,104465887043734),(821,131407009300644),(824,6936839127301005117461525831204908),(825,71939794157203906228519044),(828,6936804533563372576901),(830,3383639),(831,3383607),(832,10330559509787811454981),(833,3416445),(834,51683221012512),(835,55531646066720),(836,21475319840),(838,990910679572848773),(840,23019110462),(842,959353042293014660),(844,186922815889428),(845,99516071190662),(846,3383679),(847,50583373840439),(848,7969952822025367494789),(849,119302649348120),(850,175926021627929),(851,14429905049),(852,4095636601008770613294),(853,1179681),(854,1245217),(855,210562785607712),(858,3416405),(861,3514721),(862,194067963543584),(863,1277985),(865,3449173),(867,25636356151),(869,6936804533563708219540),(870,86321931657268),(871,7969952819276588228756),(872,3320765255823988736044),(873,846777897163399315),(874,117110136283270),(875,10330424401798990340103),(876,27985092668),(877,3416373),(879,3394583759515912765460),(880,3383655),(881,6678405983748827086872),(882,101708449873944),(883,14942047361034562379782),(885,4021840617514677665836),(886,4021840617514879008812),(887,414364154623983636),(888,270246217769025556),(889,10330505466592283009046),(891,770077),(893,224854221955118),(894,959366236768223379),(895,222105241526313),(896,50581696118816),(902,972894631259349128),(904,21542715454),(905,1031442526463664276),(906,20871757879),(907,3449175),(910,127006881996969),(911,31435539658194323000000520),(912,591805162583386717836973244550),(913,963886881913110680),(914,981903479513055368),(915,5704687641),(916,8412688192242479177875),(917,27985150012),(918,50582904078368),(919,27649736764),(921,1387141674270367780),(923,828762948898160788),(924,8449568167941815607444),(926,427883747250061316),(927,175925551824928),(928,193520355418144),(929,193519214469152),(930,405366852517601326),(931,175926021586969),(934,1261023840260243476),(935,3449113),(936,60478978449433),(937,1932090974889484317),(938,127008962699471),(941,2287666510258040471572),(942,47832917008409),(943,59377185062944),(944,3468379743010139930646),(945,51682885427225),(947,8412616117598292582454),(950,115153910974974218081640473),(951,2140029502323630850052),(953,218254266122244),(954,25636429903),(955,1540287703517159497),(956,12416639028),(958,1017933926738911410),(961,972894631594008597),(963,50583239565332),(964,27112497196),(965,14295834808),(966,954875284611965065),(970,92369446215720),(971,88520953921552),(973,11363685274753373192237),(974,47834460512281),(976,83568722632727),(977,828758550046359685),(978,127008761045158),(979,47834460512278),(981,6789217066326523355284),(982,125907840344228),(983,1842001386330562566),(984,12416524312),(985,1040442028197036164),(987,14093776394758803521580),(990,1022421581367271574),(991,1040457422299799716),(993,117112150016204),(994,1396163716932083737),(995,972891882211803271),(996,14942101404230292226054),(997,972891882211819529),(1000,8080646798916378140820),(1001,990910679572979859),(1002,96717570792849799261790240),(1003,50583373840416),(1005,14429790361),(1007,1787969185918369801),(1008,122060220833990),(1009,193520221151305),(1010,968375087236694163)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2646371,get4 s2646371 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2646371 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xe431782e70771 0xc2c318802d0c6a 0xb601c862f004a 0xbec17e84c9020d) (w 0x1e2c12c83cf0c96 0x9401686370c62 0xca4042854e8193 0x13fc2d28493037a)) (q (w 0x5c417f859708ce 0x9401683cf0c62 0x3be064811b0826 0x18bc2a9804504d1) (w 0x18b4209811b034a 0x46c07880f50052 0x191c373843882ab 0x694078802902aa))) (q (q (w 0x16940de808501ea 0x165c2ac84ff0a7e 0x96401c862f012e 0x18c4012802d0f16) (w 0xa6064811b0826 0x2141b587cb01e9 0x13fc2d281bd084e 0x7040d34155879e)) (q (w 0x1e406c806704f2 0x16fc04140678152 0x126c24b833500ce 0x19e1c6837706f6) (w 0xe9c1f682870fad 0x32408d838d0c5e 0x96408382d30012 0x18c43c5864b01de)))) (q (q (q (w 0xf3c014801f0072 0x77a041c025005a 0xae419d8393053e 0x15842d781a9056a) (w 0x141c2848247034e 0x42406c828704f2 0x214054807901ea 0x19c194803d0106)) (q (w 0x240aa869d094e 0x41c16982cd029a 0x7c12182450482 0x46c077802902de) (w 0x18bc1858097089e 0x9641e7864b0072 0x18c4012802d0f16 0x192c30580c90826))) (q (q (w 0xca200fc631005a 0x11740b980310926 0x96218801f0462 0x992014c1670f49) (w 0xb605983ad017a 0xe61c483c90749 0x6ba033c0cd0e99 0x140428386830ac2)) (q (w 0xc6c19440798512 0x1bdc13e86088107 0xa5430a84350826 0x4fc33540978c26) (w 0x185c054c43106fa 0x7140974097812e 0x158c09a80b38566 0x13342fd802b019e))))) (q (q (q (q (w 0x7d415183c105b2 0xa5430a80970c5e 0x184c0bb801f089e 0xac27486348057) (w 0x61a04bc7b1050e 0x18943d581a10916 0x1ec420986f7015a 0x1a8c18583dd075e)) (q (w 0x25c31786130446 0x1a8c1858613003a 0x7604b862f0446 0x8a40b384af0f49) (w 0xa2c30480bb0f56 0x74274802b04f6 0x763d880970c5e 0x18cc00e8073003d))) (q (q (w 0xae31b857d07aa 0x1ad43d380150d31 0xf0434f85f5050e 0x40c00ac3f706fe) (w 0x740158615003e 0x25e145869e80e7 0x18541fb80730c12 0x7600e801f0056)) (q (w 0x182a015c0dd0c15 0x11da00ec01d0fb6 0x17140cd81dd09aa 0xd141ae853b0d52) (w 0x130436384cf07b2 0x5e42f785fb0986 0x1f42039c28703ea 0xa8c03940c98716)))) (q (q (q (w 0xdf4218866a81b3 0x3be34e83c081bb 0x7d414382130a7e 0x48400f81430c5e) (w 0x1b416f861e820f 0x374083814704c2 0x2b206ec37d003a 0x9c42d180850d32)) (q (w 0x3741988395090e 0x80c37b80070006 0x2d403681a70e42 0x8c41068261055e) (w 0xdf4245860b003a 0x10c41e085f50d6a 0x1cc31640ad803e 0xa8c056862f016b))) (q (q (w 0x7400f844f0552 0x7a056c6370c72 0xfdc31a40dd8546 0x98403684130be2) (w 0x41e06e86370c16 0xa1c15a80ef0ab1 0x18dc06e81070c5e 0x158c05940ef803e)) (q (w 0xf0416c80730bf6 0x2b400f844f050e 0x18d2039c0dd0c6e 0x18bc130806d002a) (w 0x18dc305801f00e6 0xd82039c0ef022e 0x7c11883cb03e6 0x170413d86d8815b)))))) (q (q (q (q (q (w 0xac03940b387ee 0x18bc22780b48057 0x7c00e80dd0056 0x19041608642803b) (w 0x74156801e8057 0x7f424580a080e7 0x5cc1028365055e 0xb5400f82310012)) (q (w 0xbfc01240a18862 0x1914000837d0142 0x18bc111801d00e6 0x9601285b88143) (w 0x190c08d863f0e81 0x175c1d7801d0002 0xd8425683bd0816 0xbec111801f0462))) (q (q (w 0x44a050c62f0142 0xaa400b40b58516 0xafc00e811b08fe 0x3be1f684ad0712) (w 0x7a083c6d50751 0x88c21780c305de 0xcd41f286fd003a 0x41c16682d10012)) (q (w 0xb9417b82fb05fe 0x72083c0ef0d42 0x12416882230302 0x45e15183a28213) (w 0x46c097c10506cd 0xfb400e801f0212 0x74097801e8213 0x20c03e413587da)))) (q (q (q (w 0xdc01783df08ce 0x191400480ad08b2 0x88c00e80250002 0x46c09a40258d42) (w 0x41c077801d004a 0x9631780a10212 0x13fa016c2d30059 0x21427c8037820a)) (q (w 0x1f600e801f019a 0x12b41c5831b08c1 0x2041c3a7075a 0x1efc316801d00fa) (w 0x12dc1118083044a 0x7c3a8864480fb 0x1d440004083803a 0x88c00e801f0106))) (q (q (w 0xc4056846708fe 0x1f40c68329005e 0xb43e980090446 0x7c1188223096e) (w 0x943e9802d0f66 0x7c11884b70142 0xafa012c62f0446 0x12b41c4830706ca)) (q (w 0xb63e980090be6 0x8c42f984ad02e5 0x240168223003e 0x1064170402d8fa6) (w 0x20e156842e80fb 0x28600e8223003e 0x2843f0807d0071 0x19aa03ec02d0006))))) (q (q (q (q (w 0x10c425b83a7044a 0x12241418130815b 0xeb411285cc81df 0x2b41c580ee820f) (w 0x1f6016807d0b72 0x28425b8283020d 0xb418283030716 0xc14050410780fa)) (q (w 0x118a050c02d00fa 0x41c0508431015a 0xb6016807d0076 0x119a03ec0b50c4d) (w 0x1a3425840a1860a 0x18ba056c5f3017a 0x272016c025005a 0xb8c04081a7043a))) (q (q (w 0xabc218848b091e 0x276199837d0103 0x4bc00087950889 0xfb425b809d0236) (w 0x18bc111801d005a 0x102c3f0409d803e 0x10bc19a83010be2 0x7408d82a3025e)) (q (w 0x2d61f68223003e 0x2d41be84890101 0x46c08b4081896e 0x10142038080816b) (w 0xb6317802d013a 0x1752040c0010c8d 0x1040a4832d06da 0x7843ea409d8bba)))) (q (q (q (w 0x15842a184d30e8e 0xa8c27f85070d3a 0x31404e41078236 0x46c15181070de6) (w 0x20e041862e813b 0x7404183af0301 0x20e00f862f0446 0x41e316809d0c69)) (q (w 0x51416f83370c66 0x11fc24782f305c6 0x7c111801d06fa 0xb431780250106) (w 0x1b5c340876e804b 0x142434485530bca 0xb615185630732 0x20e00e8105003d))) (q (q (w 0xe2c10180f70701 0x122c0778293034e 0x10c4157837d0e42 0x7c11883c9085e) (w 0x3be012862f003a 0x7c19a8337020d 0x80c3be847f0eaa 0x3a403980ef07ae)) (q (w 0x69c1858025003a 0xdf4245862f055e 0x193c39f40f78862 0x13fc283869d0ac2) (w 0x1054368832d0082 0x1c042f8828904fe 0xa8c1fb817b0bba 0x432386430236))))))) (q (q (q (q (q (q (w 0x7c00e862f01ee 0x3be185807301de 0x16c31a84010c71 0x127415a84710ab6) (w 0x18c369806b04f6 0x76401981210012 0x1e8c2158191065e 0xa40f4848b083a)) (q (w 0x3a40d081670e3a 0x46c317825f0616 0x3bc00f82a3003a 0x240b680a08053) (w 0x13fc20585ea8067 0xf401780f5021a 0x240b68305032e 0xf5c019847f092a))) (q (q (w 0x21405d80b7014e 0x9407480290f56 0x46c317825f0616 0x3bc00f82a3003a) (w 0xce054862e8053 0x87a014c0ef0052 0xa6014801f0462 0x33408d80370de5)) (q (w 0x1f7a01bc01f003a 0x13fc03380f3010e 0x33408d84f10106 0xa430e801f003a) (w 0x10341f982a0807b 0xf41fe80b480b7 0xdc30e81d700b6 0xa408d801f019a)))) (q (q (q (w 0x11fc03e4037803a 0x7c01b842f06fa 0xde014862f003a 0x10a403d836f0139) (w 0x17e42b186bb056a 0x46c10c81850bf6 0x74014801f0546 0x941e4837d08fe)) (q (w 0x7401b83af0002 0x1e5408940018c5e 0x7400f837d08fe 0xfbc278403d8c3a) (w 0xdb402385c70b4e 0x131427686b506de 0x20401583690b5a 0xc2c317801f007a))) (q (q (w 0xfe41d7801d0236 0x432180290c3a 0x601280370792 0x169c3ef843b0849) (w 0x1b7c35a80c506de 0xb0422184e10b66 0x1b2c0e185328057 0x9fc14485f109b6)) (q (w 0xa8c222817b04f6 0xae08d802b010a 0xaa01bc23b0c51 0x1892015c03707ee) (w 0x8ec31340378476 0x109c18882ee807b 0x104c27f85a501e6 0xf2401e80cd020a))))) (q (q (q (q (w 0x7c019802b006e 0x74014811b004a 0x6000862f04be 0xf3c1e482ad0cbd) (w 0xf2c03986648053 0xa401280010cba 0x94000801d003e 0xa2401685fa8053)) (q (w 0x19141518445099e 0xfdc1be803308fe 0xa400e811b003e 0x19e436985668057) (w 0x97c222803d04f6 0xfdc317802b085e 0x7408d801f0052 0x7a012c0250796))) (q (q (w 0xa6014801d0f3a 0x401480250c65 0x961e586328003 0x2014c71506c5) (w 0x1112015c01d0e4e 0x1d6c042831907da 0x46c143863501ba 0x7400f81f50056)) (q (w 0x1302000c6370002 0x200ec28d0f36 0x97c317400180e6 0xae15185e0803f) (w 0xde416783870f59 0xde1d5862e8067 0x18ba009c2e90025 0xfc419c403d8176)))) (q (q (q (w 0x7dc0e3867080b7 0xfc435282b90946 0x19f42b082150356 0x13fc28386db0e56) (w 0x18e08d82870a02 0x1caa033c6570c5d 0x1ae280806307f6 0x3d2039c2050c5d)) (q (w 0x1a12031c11b00c6 0x17bc261407b87e2 0x1f4289810a80fb 0x4e4317407d8806) (w 0x20e130862e8103 0x18ba043c22b0c5d 0x8b4317409d8452 0x2a610680be8143))) (q (q (w 0x18ba05ac0b70c5d 0x28c31740a7814e 0x2ae055862e8147 0x18ba05bc0bd0c5d) (w 0x4f431740bb844a 0x2fe129862e817b 0x18ba06ec2550c5d 0x80c31740ef8402)) (q (w 0x3de148862e81e7 0x51a082c13f0c5d 0x8340a74107841a 0x42e149862e8213) (w 0x18ba086c3130c5d 0xf8c31741138b02 0x4be2b9862e822f 0x18ba098c7290c5d)))))) (q (q (q (q (q (w 0x1b5431741358d42 0x4b6096862e8273 0x18ba09ec3590c5d 0x8342b8413f8d36) (w 0x51639b862e8287 0x18ba0a3c1cb0c5d 0x15c31741498866 0x2c6058862e80af)) (q (w 0x18ba0a6c5910c5d 0xc5c317414f8dc6 0x58616a862e82ab 0x18ba07ec0fd0c5d) (w 0x83404c40498092 0x59e10685b08133 0xb1a0b5c24d0c5d 0x974317416d841a))) (q (q (w 0x5c6113862e82df 0x18ba073c0e70c5d 0x2b431740b38166 0x5ce0008668815b) (w 0x7c2072c27f01c9 0xa3c2a541798d06 0x60e0ab82d88303 0x1ce20c3c2870db1)) (q (w 0xf442c2418d815e 0x10220cdc0a500a6 0xd2c19341a38692 0x12b41e882d1088e) (w 0x66c05280530716 0x6340da84b680a7 0x12da029c3d100a6 0x18424b8441031e)))) (q (q (q (w 0xcd41c585750032 0xc8c1a4837b06ee 0x18602982d1064e 0x17400c816d0ae9) (w 0x125c22640a585a2 0xb4400c80210656 0x8638985950e26 0x12dc0af8033020d)) (q (w 0x1eb4195801b0f5a 0x841ef84090346 0x6e03082d105f6 0x6c00083330611) (w 0x16d4204401b80c2 0x59c04c8575095a 0x6e02982d10036 0x12b41c682dd0151))) (q (q (w 0xb4400d83a5075a 0xf0c19a401b80a6 0x50c00485b500aa 0x2e410884ad0716) (w 0x8600d82d1074a 0x50c00483770649 0xce168838d066a 0x14e19a837705f1)) (q (w 0x14c01986950ae9 0x6c0108407080a 0x294392403385a2 0x6c01084050066) (w 0x124004401b85a2 0x1f1a010c2d10036 0x4d2019c05306f2 0x82029c161095a))))) (q (q (q (q (w 0x6c02982d10066 0x125c05d844c8043 0x1f1c1c58575096e 0x12402980210012) (w 0x6e1e782d10036 0x454147808f09e9 0xce1b9825a8043 0x18ea024c3150141)) (q (w 0x1e0c26140538002 0x23e0aa862c80c3 0x195204cc0c509ad 0x11414c40a187ee) (w 0x66431640458126 0x2a6082862c814b 0x28e0518073010d 0x1b6c34180610941))) (q (q (w 0x2e60ca862c80c3 0xae414f81e10a69 0x2ee2a986fb056a 0x48431981cf0c71) (w 0xf54058863b0c6a 0x2400083d3021a 0x35c06d80c301f2 0x1aac02b80df0c6e)) (q (w 0x44406d80d70012 0x1b3435f40c581ba 0x1ab406e80c5029a 0x35e00d8632818b) (w 0x39a06dc2a3045d 0x98c31640dd8712 0x17b41bf875281cf 0x7ac31640f98302)))) (q (q (q (w 0x206040862c820b 0x18b2083c1ef0c59 0x13c316411183d2 0x15602a862c809f) (w 0x18b205ec0bd0c59 0x58c31640bf817e 0x4860b2862c822b 0x18b209ac13b0c59)) (q (w 0x5a4316405d80ba 0x7e00f862c8277 0x18b20a1c1910c59 0x64c3164155832e) (w 0x5860bb817482bf 0x1aa0a5c1770295 0x4ec004406b850e 0x25e04b801482c7))) (q (q (w 0x15b20b2c2870889 0x14ba0b3c119033a 0x43c0b141698c9e 0x43e11087bd049e) (w 0x58e0828111034d 0x5b604481f9042d 0x15602e80550011 0x42202ec221096d)) (q (w 0xec0af806f0376 0xdec0288107006a 0x74c0b040038006 0x82407087e50496) (w 0xee08a81a6806b 0x8e2028c0a90289 0x1be0f086ff053a 0x41e12481b70285)))))))) (q (q (q (q (q (q (q (w 0x4261528483099d 0x29202ec3cf00b9 0x48401881a70102 0x206054844c8063) (w 0x5aa018c0310285 0x38e05f813b01c6 0x51608d80c50c1d 0x67c08081fb04d9)) (q (w 0x4060f385390a16 0x112415d84af0091 0x145409b4049889a 0x36006809901da) (w 0xcb204cc0a902bd 0x103c1b7841f0176 0x6a4103803a8177 0x182a01dc24b049e))) (q (q (w 0x12042ea40df81be 0x18c2076c41506da 0x884042811b0de2 0x1842fa4137852a) (w 0x39c09b860f0d8e 0xc6414a840b0442 0xa1c1c484bd0792 0xa6c01d878880c3)) (q (w 0xfb403086348077 0x1bac0bc406187ee 0xdb428081230256 0x13426e80f50532) (w 0xc6420580850c66 0x18d408d8287097a 0x1841fb83fb07e2 0xd443db413787da)))) (q (q (q (w 0x18ec31c83e902a6 0xe41e3840b0576 0x4dc31a8001097a 0xfdc1fd83f10236) (w 0x186a01cc3ed00c2 0x18d418c860b015e 0xfb41fb83ff0072 0x400380348073)) (q (w 0xdb43578774800f 0x186161831e806b 0x17bc1b685630175 0xa1c261872d0d0a) (w 0xb0c1cf8060815f 0xe0c176873c80c3 0x16bc1ce831d0846 0x141428486b50aee))) (q (q (w 0x16cc07a82bd0a02 0x1762030c061009a 0x1b841ce8273093e 0x140427f836d0d6a) (w 0x16cc07a8061061a 0x6fc3c64061809a 0x11ec09a80a5089a 0x59205dc1a1020a)) (q (w 0xa5411086310236 0x4d63938668820b 0x41409bc7270c69 0x46c05741058c16) (w 0xe430581050c66 0x1740b28630815f 0x1f22082c1370236 0x5fc377803f02da))))) (q (q (q (q (w 0x4ac235878903da 0x18e431d81530bde 0xa1c08d87010986 0x4dc08280010036) (w 0xe630580af0072 0xfe1e680e7096d 0x18c2057c0d90cb5 0x435380af0306)) (q (w 0x154201cc039007e 0x13640eb832d0f5e 0x2be03580f0807f 0x1ebc023806b09dd) (w 0xfec196803f078a 0x104c3eb803509b2 0x2ba023c2870236 0x74080406b8236))) (q (q (w 0x72436d86830112 0x49c014854d0282 0x7d406687c50546 0x1b6c0d8401d850e) (w 0x59c0f1855b0ebe 0x10c3b984e30a62 0x11b438f4029850e 0x1af4019404385d2)) (q (w 0x1c443004033823a 0xdcc02140af8826 0x1862021c11d0096 0x4a402240218042) (w 0xffc14787d6808b 0xfec1b7852c8097 0x39e01c863681b3 0xac20b81190039)))) (q (q (q (w 0xec200ec0cd0ec6 0xd2069c3b301a6 0x69401440f1882a 0x196c010801c8053) (w 0x76073800101d2 0x11a010c0cd0055 0x18a015c2e900b6 0xa1c3eb83fb0052)) (q (w 0x104c03b829f054a 0xcb41a987c28053 0xa404287af074e 0x1c3401380030c06) (w 0x159410880550012 0xfec32983cf0036 0xac310807b07da 0x195402584130fae))) (q (q (w 0x39c14387270042 0x43a001c11b003a 0x92c27184ab0016 0x30c063800b8076) (w 0x13641fd829b007e 0x104c3eb807700f6 0x39c00182870442 0x3a401c830b0e46)) (q (w 0x4d200ec0030442 0x86000866300ba 0x17e415c877503bd 0xedc2cd85990ac6) (w 0x24c04482670ec2 0x1f5c1fd807b00d6 0x104c03b829f050e 0x31c065800a8053)))))) (q (q (q (q (q (w 0x8411080290186 0x1dc14d8003003a 0x1c9c31a80e70826 0xaa001c0e90d5a) (w 0x2e07380530236 0xcb409184810841 0xf14271853304ce 0x32c152829f07f6)) (q (w 0x1f5c03d8045018e 0x46c143802900ee 0x2c02980030826 0x27c399400381ce) (w 0x34429f81f5042a 0xa8c26685e7019e 0x18dc20986f7050e 0x192c31880390006))) (q (q (w 0x2e31a80030c16 0x182a00ec29b0d21 0x17430740218006 0xba415840298c22) (w 0xe431b80530057 0x3e400a403f8016 0x433186510cb6 0xfc00580390c6e)) (q (w 0x164c06940218042 0xdfc0c380150826 0x26c046807f0042 0xc31b83f70f0e) (w 0x146a001c00b0072 0x8f407f400b87f6 0x19f420683850a7a 0x10440be8426802b)))) (q (q (q (w 0xc0a440218da2 0x48402780988073 0x12da01fc0030222 0xf24022c003003e) (w 0x41c09d8138808f 0x2a4077808f00a2 0x7c3c5404b803e 0x394005404f8006)) (q (w 0x1cc055808680a7 0xad43a1874480ab 0x15842d781090b96 0x13fc28385090d3a) (w 0xc02a405d81e2 0x1bc3a184da80ab 0x14a433f858d0d76 0x8fc07a800d0a42))) (q (q (w 0x55c236805900ba 0xc151811b009a 0x2e40db83b4801b 0xc09d80bf0286) (w 0xc13b860a80b3 0x18ea035c63700c7 0x10d43188633001a 0x18dc023801b0002)) (q (w 0xfc085400d80d6 0x2bc01986090bfa 0x15400482a30826 0x2a40b8827b01fa) (w 0xe40278611003e 0xe4006860f0006 0x33406d4033808a 0x3dc0888030807f))))) (q (q (q (q (w 0x32018c0030216 0x5c4019827b007e 0xc00f80450152 0x1bdc01886208067) (w 0x3f400480330826 0x7c022805502e2 0xc6001800d0152 0x1844041879700bd)) (q (w 0x167a019c003071e 0x181c041811f01f6 0x40c01e80330c32 0x7941518001072e) (w 0x188a019c0030826 0xc8201fc38f0476 0xcc01f862b0b76 0x41e085fb0ac6))) (q (q (w 0xc400d875d0067 0x186200dc2a3001a 0x1d7401fc6a3071e 0x41cb801b07a6) (w 0x18c41518031001a 0x176c0928788801b 0x14ec19683c501ca 0x16c06c85b70906)) (q (w 0x46c209821b01e2 0x6e23682e9009a 0x12a018c0710019 0x6c06b40478006) (w 0xa5402380310c6e 0x18ec001800d0ef2 0xfdc04b400d8002 0x11e00686348063)))) (q (q (q (w 0x1094214840f0dd9 0xfbc1a3404b8ad2 0x1a0c0c48048809b 0xe6a024c0030d6a) (w 0x614327816906e2 0x169c2fa873f052e 0x177420a80490ab6 0x9ec13f82890be2)) (q (w 0x2a408d84450546 0x12c25f40498006 0xb42d785ef0bf6 0xb608d84450512) (w 0x1a0c25f81b30985 0x136c02685c50a02 0x12e3f184250e86 0x11202ac4990149))) (q (q (w 0xf5413a405f87aa 0x11a035c60b0006 0xc13b86370062 0x196c015865280df) (w 0x9dc31b804700de 0x182c001806b0002 0xaac02b80088057 0x15e00186cd023e)) (q (w 0x12602383f70091 0x11c02483f70059 0xae0158631086a 0x114c152826b0949) (w 0x13ec04580eb0512 0x1a43eb82b10be2 0xc1bf811b0826 0x1e43c4805c805b))))))) (q (q (q (q (q (q (w 0x6c06a85ff0de6 0x11b4030808b012a 0x83c02640498236 0x15742b0874f0d76) (w 0xc043404d8236 0x1c6001809c80df 0x2da01ec0030079 0xc07740738006)) (q (w 0x1e600180f280ef 0x1b92033c00300cd 0xc085407b8006 0x20e001810c80ff) (w 0x45a043c0030225 0xc09740898006 0x23600181308117 0x4b2049c00303b5))) (q (q (w 0xc09e40958006 0x2660018146812f 0x53204dc0030161 0xc0a7409d8006) (w 0x2960018276813f 0x4ca01bc003006d 0xc09c40ab8006 0x2c6001816e815f)) (q (w 0x37205bc003027d 0xc05340b98006 0x2ce00180b2814f 0x2b205fc0030ef1) (w 0xc05a40ad8006 0x7e001801e816b 0x2f2054c0030151 0xc06240bd8006)))) (q (q (q (w 0x28e00180a2818b 0x142047c003011d 0xc04040518006 0x31e00180e28103) (w 0x22001c0030289 0xf5c02240b5816a 0x16405b40cb801a 0x23c054800d0c26)) (q (w 0x2de015822100a2 0x2a404d80a30011 0x182c04dc02b0442 0x27a051c02b018e) (w 0xdfc02c809b07d6 0x2a405b80a30c6e 0x8840288085011e 0x15404040598056))) (q (q (w 0x38406080230032 0x2ec0d3826f00ce 0x41c08a807f086e 0x2a40028077001a) (w 0x3a41108051011e 0xb2a006c02b00b2 0x1b0c1ba809100ca 0x103c03e85e9067e)) (q (w 0x1a1431384c306ae 0x10d403483f70e5a 0x144042808f04f6 0x16401580c50442) (w 0x32c185800d008e 0x41c08a807f01d2 0x8840548059001a 0x36015808f00ee))))) (q (q (q (q (w 0x214013808b0011 0xfdc23680610092 0x1dc031863b0c66 0x11c11880c5000a) (w 0xac05f8007086e 0x9ec0384005801a 0x1431b4007810a 0xfdc0038684800b)) (q (w 0x1e03b841300d2 0xfdc01640098056 0x2fc0628008801b 0x1600280470056) (w 0x2603980bd00dd 0x1b4402086050c9d 0x6b40bd8689065a 0xa8c02682b5056e))) (q (q (w 0x1431c40198236 0xae049860a8047 0x62023c0a70169 0x46c15185dd01da) (w 0x8c31a863b0c66 0x2cc2d340498002 0x122028c469084a 0x7c25b83cb052a)) (q (w 0x2f426f404980c6 0x31c0238083013a 0x46c0284055803e 0x195432d86530ece) (w 0x402480230142 0x7c25b83cb052a 0x146002805500c6 0x179408484a302b5)))) (q (q (q (w 0x6b41cc869d0316 0x169c2d28011065a 0x1cfc34482b50b5e 0xfdc02e804b0082) (w 0x19b408d82a3009a 0x12da008c0050cc2 0x4400c801f004a 0x18c31a80010796)) (q (w 0x105400f8295096e 0x1543188051081e 0x25c02380708023 0x17c4342829b04f6) (w 0x4431b401980ee 0x136c01d841a8023 0x183c0bd86f701be 0xf7430b86110c12))) (q (q (w 0x1400183cb003e 0xb0423480b2804b 0x1894311862b0b4e 0x2aa01dc6f7084a) (w 0x17a4361852503aa 0xcb428b80e50986 0x10620a840f0876 0x2cc02085f50211)) (q (w 0x106160842d08d2 0x16ec315876d0985 0x18d4319817b0082 0xc01280230076) (w 0xf2c10c801f0002 0xa5405284b70092 0xac31b8011003e 0x4631b8005014a)))))) (q (q (q (q (q (w 0xf4c30b800f0c31 0x4420986c7008a 0x4415680050002 0x9601886128047) (w 0x9fc153850f00e9 0x120428183b7065a 0x86c174877703fe 0x19740b9866708d2)) (q (w 0xcf4012805f0062 0x17e434187170d76 0x1b1c37b85f50bee 0x9600880050826) (w 0x8c01282ad0021 0x9600f806c8047 0x2c40a8800f0a55 0x1864307802900ee))) (q (q (w 0x7c00084130c2e 0x922012c025000a 0x30c08a83b7003a 0x1dc04e82e9012a) (w 0xf433686590cc2 0x11c4397401d800a 0x11fc28f849d0026 0x56410d800b06d6)) (q (w 0x194c2168469006a 0x4e3eb84130cb6 0x2e401b84710ce5 0x55414d802f0416) (w 0x27408a82f50492 0x44413d87d70026 0x3a4004809500e2 0x14209801d007a)))) (q (q (q (w 0x86c02d834e8013 0x58c23482e90026 0x1dc03c865b0ca6 0x400e86870012) (w 0x104c027811b003e 0x1437b86288013 0x9c2d5815c8027 0x1344057851d0bee)) (q (w 0x16c14d80890a76 0xba40a88035085a 0x1bdc311862b08d2 0xa1403b80130d0e) (w 0x104c08d804f0012 0x44012801f0002 0xf5430440098046 0x18c406280b10032))) (q (q (w 0xb24329401d8dee 0x9600286590cb6 0x31400c803b0025 0x4209801d004a) (w 0xb2009c63507ee 0x7632a865b0142 0x14336800d0ccd 0x740038634801b)) (q (w 0x7c00980010236 0x2601180090022 0xfd421280150b49 0x732009c4130a06) (w 0x12140a5401585b6 0x183a00fc09d010e 0x8e1e780b10072 0xa8c2cf80390f41))))) (q (q (q (q (w 0x8e00884130046 0x4401983d3007d 0x180a013c3970002 0x194c32d80570086) (w 0xf4c04680b1050a 0x52a014c0050002 0x21c1f6800f015a 0xf404c801909a2)) (q (w 0x1bdc0a886090536 0x183c001861100ee 0x1ec01486170c32 0x442098023004e) (w 0xe00280010012 0x3e2f880530bb5 0x14340058013002d 0x3c14f87890a6a))) (q (q (w 0x1a1c0a9833506a6 0x40c01e86cf0192 0xab414286590cb6 0x14209811b002a) (w 0x4400083cf0162 0x194c00d865a8017 0x6c315400f855a 0x4e20986f70c46)) (q (w 0x4c01e801f0131 0x2c0078077017e 0x441d7800301d2 0xe00280010012) (w 0x16ac35d86890041 0x17dc2fc85630e2e 0x641f887b70bf6 0x1c0b9862508d6)))) (q (w 0x1a1c0a98015017e 0x46c00e86f7001a 0x40088413055a 0x1ec0628006800b) (w 0x18d41fb8031004a 0x44209800500d6 0x180010012 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u32 := (R (R (R Z3966 u15 15) u79 79) u96 96)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u62 := (R (R (R Z3979 u15 15) u79 79) u126 126)
  have u63 := (R (R (R Z3980 u15 15) u79 79) u127 127)
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have good : Claims4 f s2646371 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u121 Z1265 121),(R u62 Z2346 62),Z3901⟩,⟨(R u65 Z450 65),(R u62 Z1507 62),(R u63 Z2823 63),(R u65 Z450 65)⟩,⟨(R (R Z640 u5 5) u15 15),Z1808,Z3433,(R (R Z640 u5 5) u15 15)⟩,⟨(R Z1013 u28 28),(R u57 Z2070 57),Z3665,(R Z1013 u28 28)⟩⟩,⟨⟨(R u65 Z69 65),Z1319,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3945⟩,⟨Z484,(R u32 Z1558 32),(R u57 Z2927 57),Z484⟩,⟨Z883,Z1853,Z3508,Z883⟩,⟨(R u85 Z1060 85),Z2154,Z3739,(R u85 Z1060 85)⟩⟩,⟨⟨Z150,Z1369,(R Z2566 u58 58),Z4022⟩,⟨Z507,Z1726,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z507⟩,⟨Z926,(R u37 Z1910 37),Z3564,Z926⟩,⟨Z1128,(R Z2220 u123 123),Z3789,Z1128⟩⟩,⟨⟨Z188,(R u124 Z1436 124),(R (R Z2641 u116 116) u123 123),Z4106⟩,⟨Z554,(R Z1761 u97 97),Z3323,Z554⟩,⟨(R Z962 u17 17),(R u101 Z1986 101),Z3618,(R Z962 u17 17)⟩,⟨(R u32 Z1193 32),(R u101 Z2307 101),Z3868,(R u32 Z1193 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u121 Z1277 121),(R (R Z2379 u112 112) u126 126),Z3918⟩,⟨Z462,(R u62 (R u32 Z1515 32) 62),(R u120 Z2838 120),Z462⟩,⟨Z694,(R Z1817 u97 97),Z3439,Z694⟩,⟨Z1017,(R u121 Z2093 121),Z3707,Z1017⟩⟩,⟨⟨(R u1 Z90 1),(R Z1337 u122 122),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3953⟩,⟨Z492,(R u63 Z1571 63),(R u121 Z2940 121),Z492⟩,⟨Z897,(R Z1869 u116 116),Z3514,Z897⟩,⟨Z1076,(R Z2167 u122 122),Z3760,Z1076⟩⟩,⟨⟨Z158,(R Z1389 u123 123),(R (R Z2589 u116 116) u122 122),Z4034⟩,⟨Z520,(R Z1734 u33 33),(R (R u62 (R Z3184 u58 58) 62) u64 64),Z520⟩,⟨(R Z931 u81 81),(R u101 Z1933 101),Z3570,(R Z931 u81 81)⟩,⟨(R u21 Z1133 21),(R u124 Z2252 124),Z3821,(R u21 Z1133 21)⟩⟩,⟨⟨Z353,(R u21 Z1452 21),Z2650,Z4117⟩,⟨Z565,Z1773,Z3331,Z565⟩,⟨Z970,(R u101 Z1998 101),Z3641,Z970⟩,⟨(R u120 Z1215 120),(R u101 Z2320 101),Z3876,(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1305,(R u48 Z2387 48),Z3928⟩,⟨Z472,Z1532,(R u120 Z2889 120),Z472⟩,⟨Z777,Z1825,Z3456,Z777⟩,⟨(R Z1037 u116 116),(R u121 Z2106 121),Z3716,(R Z1037 u116 116)⟩⟩,⟨⟨(R u65 Z117 65),Z1341,(R u121 Z2516 121),(R (R Z3965 u15 15) u79 79)⟩,⟨Z499,(R u32 Z1609 32),(R u121 Z2944 121),Z499⟩,⟨Z903,(R u101 Z1891 101),Z3521,Z903⟩,⟨(R u21 Z1083 21),(R (R Z2191 u44 44) u59 59),Z3769,(R u21 Z1083 21)⟩⟩,⟨⟨Z174,(R Z1393 u123 123),Z2604,Z4042⟩,⟨Z532,Z1752,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z532⟩,⟨Z936,(R u101 Z1939 101),Z3579,Z936⟩,⟨(R u85 Z1157 85),Z2264,Z3830,(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z408 1),(R u85 Z1482 85),Z2753,(R u1 Z408 1)⟩,⟨(R (R Z588 u28 28) u44 44),Z1785,Z3339,(R (R Z588 u28 28) u44 44)⟩,⟨Z982,(R u48 Z2026 48),Z3652,Z982⟩,⟨(R Z1229 u96 96),(R u62 (R u48 Z2332 48) 62),Z3880,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1314 u28 28) u58 58),(R (R (R Z2432 u79 79) u112 112) u127 127),Z3933⟩,⟨Z478,(R (R Z1552 u96 96) u126 126),(R u128 (R u120 Z2900 120) 128),Z478⟩,⟨(R u32 Z794 32),(R Z1840 u44 44),Z3495,(R u32 Z794 32)⟩,⟨(R Z1041 u116 116),Z2126,Z3722,(R Z1041 u116 116)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1363 u28 28) u59 59),Z2553,(R (R Z3973 u15 15) u79 79)⟩,⟨Z503,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u121 Z3150 121),Z503⟩,⟨Z920,(R u37 Z1906 37),Z3546,Z920⟩,⟨(R u85 Z1107 85),Z2198,Z3778,(R u85 Z1107 85)⟩⟩,⟨⟨Z180,(R u124 Z1429 124),(R Z2616 u59 59),Z4057⟩,⟨Z542,Z1756,Z3319,Z542⟩,⟨Z946,(R u37 Z1961 37),Z3614,Z946⟩,⟨Z1180,(R u37 Z2278 37),Z3840,Z1180⟩⟩,⟨⟨(R u65 Z437 65),Z1496,(R u120 Z2791 120),(R u65 Z437 65)⟩,⟨Z595,Z1798,Z3417,Z595⟩,⟨Z990,(R u120 Z2049 120),Z3658,Z990⟩,⟨(R u57 Z1245 57),(R u48 Z2342 48),Z3885,(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1268 121),(R u62 Z2348 62),Z3902⟩,⟨Z455,(R u32 Z1511 32),(R u63 Z2824 63),Z455⟩,⟨Z671,Z1810,Z3434,Z671⟩,⟨(R Z1014 u28 28),(R u57 Z2074 57),Z3668,(R Z1014 u28 28)⟩⟩,⟨⟨(R u65 Z70 65),Z1325,(R u48 (R Z2457 u44 44) 48),Z3949⟩,⟨Z488,(R u63 (R u32 Z1560 32) 63),(R u57 Z2928 57),Z488⟩,⟨Z894,(R Z1865 u116 116),Z3509,Z894⟩,⟨(R u85 Z1062 85),Z2158,Z3756,(R u85 Z1062 85)⟩⟩,⟨⟨Z152,Z1372,(R Z2567 u58 58),Z4023⟩,⟨Z512,Z1727,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z512⟩,⟨Z927,(R u37 Z1911 37),Z3566,Z927⟩,⟨Z1129,(R Z2221 u123 123),Z3810,Z1129⟩⟩,⟨⟨Z189,(R u124 Z1440 124),(R (R Z2642 u116 116) u123 123),Z4107⟩,⟨Z558,(R Z1763 u97 97),Z3325,Z558⟩,⟨Z967,(R u101 Z1987 101),Z3619,Z967⟩,⟨(R u32 Z1196 32),(R u101 Z2310 101),Z3873,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨Z35,(R Z1282 u81 81),Z2382,(R (R Z3919 u15 15) u79 79)⟩,⟨Z463,(R u62 (R u32 Z1516 32) 62),(R u120 Z2839 120),Z463⟩,⟨Z697,Z1818,Z3443,Z697⟩,⟨Z1020,(R u121 Z2096 121),Z3708,Z1020⟩⟩,⟨⟨(R u1 Z102 1),(R Z1338 u122 122),Z2488,Z3954⟩,⟨Z495,(R (R (R Z1602 u79 79) u96 96) u127 127),(R u121 Z2941 121),Z495⟩,⟨Z898,(R Z1870 u116 116),Z3515,Z898⟩,⟨(R u21 Z1077 21),(R Z2168 u122 122),Z3762,(R u21 Z1077 21)⟩⟩,⟨⟨Z160,(R Z1390 u123 123),(R (R Z2591 u116 116) u122 122),Z4038⟩,⟨Z521,(R Z1735 u33 33),(R u63 Z3231 63),Z521⟩,⟨(R Z932 u81 81),(R u101 Z1934 101),Z3572,(R Z932 u81 81)⟩,⟨(R u21 Z1142 21),(R u124 Z2257 124),Z3823,(R u21 Z1142 21)⟩⟩,⟨⟨Z386,(R u21 Z1458 21),Z2651,Z4125⟩,⟨Z566,Z1774,Z3333,Z566⟩,⟨Z971,Z2011,Z3645,Z971⟩,⟨(R u120 Z1221 120),(R u101 Z2322 101),Z3877,(R u120 Z1221 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1310 u28 28) u58 58),(R u63 (R u48 Z2388 48) 63),Z3929⟩,⟨Z473,Z1543,(R u128 (R u120 Z2893 120) 128),Z473⟩,⟨(R u32 Z789 32),Z1830,Z3458,(R u32 Z789 32)⟩,⟨(R Z1038 u116 116),(R u121 Z2109 121),Z3718,(R Z1038 u116 116)⟩⟩,⟨⟨(R u65 Z118 65),Z1353,(R (R (R Z2537 u81 81) u97 97) u117 117),(R (R Z3969 u15 15) u79 79)⟩,⟨Z500,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R (R u121 Z2945 121) u122 122) u123 123),Z500⟩,⟨(R Z904 u17 17),(R u101 Z1895 101),Z3524,(R Z904 u17 17)⟩,⟨(R u21 Z1085 21),(R (R Z2193 u44 44) u59 59),Z3774,(R u21 Z1085 21)⟩⟩,⟨⟨Z176,Z1422,Z2606,Z4053⟩,⟨(R Z533 u15 15),Z1753,(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z533 u15 15)⟩,⟨Z941,Z1958,Z3589,Z941⟩,⟨(R u85 Z1166 85),(R u124 Z2265 124),Z3833,(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z411 1),(R u85 Z1488 85),(R u62 Z2770 62),(R u1 Z411 1)⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1791 u33 33),Z3341,(R (R Z590 u28 28) u44 44)⟩,⟨(R Z983 u81 81),(R u48 Z2029 48),Z3653,(R Z983 u81 81)⟩,⟨Z1235,(R u48 Z2333 48),Z3881,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1315,(R u48 Z2437 48),(R (R Z3940 u15 15) u79 79)⟩,⟨Z479,Z1553,(R u128 (R u120 Z2905 120) 128),Z479⟩,⟨(R u48 (R u32 Z796 32) 48),(R Z1842 u44 44),Z3500,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u21 Z1044 21),(R (R Z2138 u44 44) u58 58),Z3724,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1364 u28 28) u59 59),Z2560,(R (R Z3974 u15 15) u79 79)⟩,⟨Z504,Z1712,(R (R (R Z3155 u117 117) u126 126) u127 127),Z504⟩,⟨Z922,(R u37 Z1907 37),Z3557,Z922⟩,⟨(R u85 Z1108 85),Z2205,Z3780,(R u85 Z1108 85)⟩⟩,⟨⟨Z182,(R u124 Z1430 124),(R Z2618 u59 59),Z4058⟩,⟨Z546,Z1757,Z3320,Z546⟩,⟨Z956,(R u37 Z1970 37),Z3615,Z956⟩,⟨Z1182,(R u37 Z2291 37),Z3854,Z1182⟩⟩,⟨⟨(R u65 Z441 65),Z1500,(R u120 Z2792 120),(R u65 Z441 65)⟩,⟨Z614,Z1799,Z3424,Z614⟩,⟨Z1001,(R u120 Z2056 120),Z3660,Z1001⟩,⟨(R u57 Z1248 57),(R u62 (R u48 Z2343 48) 62),Z3886,(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1271 121),Z2362,Z3910⟩,⟨Z459,(R u32 Z1512 32),(R u63 Z2826 63),Z459⟩,⟨Z677,Z1811,Z3436,Z677⟩,⟨(R Z1015 u28 28),(R u57 Z2076 57),Z3670,(R Z1015 u28 28)⟩⟩,⟨⟨(R u65 Z71 65),Z1328,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3950⟩,⟨Z489,(R u63 (R u32 Z1562 32) 63),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z489⟩,⟨Z895,(R Z1867 u116 116),Z3510,Z895⟩,⟨(R u85 Z1066 85),(R Z2164 u122 122),Z3758,(R u85 Z1066 85)⟩⟩,⟨⟨Z155,Z1375,Z2586,Z4024⟩,⟨Z515,Z1728,(R (R u62 (R Z3182 u61 61) 62) u64 64),Z515⟩,⟨Z929,(R u37 Z1913 37),Z3568,Z929⟩,⟨(R u21 Z1130 21),(R Z2222 u123 123),Z3816,(R u21 Z1130 21)⟩⟩,⟨⟨Z258,(R Z1441 u96 96),(R (R Z2644 u116 116) u123 123),Z4114⟩,⟨(R Z559 u79 79),Z1765,Z3327,(R Z559 u79 79)⟩,⟨Z968,(R u101 Z1996 101),Z3620,Z968⟩,⟨(R u32 Z1199 32),(R u101 Z2311 101),Z3874,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1288,(R u48 Z2383 48),Z3923⟩,⟨Z469,(R u62 Z1518 62),(R (R Z2858 u117 117) u127 127),Z469⟩,⟨Z720,Z1819,Z3447,Z720⟩,⟨Z1021,(R u121 Z2100 121),Z3710,Z1021⟩⟩,⟨⟨(R u1 Z103 1),(R Z1339 u122 122),(R u57 Z2490 57),(R (R Z3963 u15 15) u79 79)⟩,⟨Z497,(R (R (R Z1603 u79 79) u96 96) u127 127),(R u121 Z2942 121),Z497⟩,⟨Z899,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3517,Z899⟩,⟨(R u21 Z1078 21),(R Z2169 u122 122),Z3763,(R u21 Z1078 21)⟩⟩,⟨⟨Z161,(R Z1391 u123 123),(R (R Z2593 u116 116) u122 122),Z4039⟩,⟨Z522,Z1749,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z522⟩,⟨(R Z933 u81 81),(R u101 Z1936 101),Z3574,(R Z933 u81 81)⟩,⟨(R u21 Z1144 21),(R u124 Z2259 124),Z3824,(R u21 Z1144 21)⟩⟩,⟨⟨Z393,(R Z1470 u61 61),Z2657,Z4141⟩,⟨Z567,Z1775,Z3334,Z567⟩,⟨Z972,(R u48 Z2016 48),Z3649,Z972⟩,⟨(R u120 Z1224 120),Z2329,Z3878,(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1311 u28 28) u58 58),(R u63 (R u48 Z2390 48) 63),Z3930⟩,⟨Z474,(R (R Z1549 u96 96) u126 126),(R u128 (R u120 Z2894 120) 128),Z474⟩,⟨(R u48 Z790 48),Z1831,Z3488,(R u48 Z790 48)⟩,⟨(R Z1039 u116 116),(R Z2112 u97 97),Z3719,(R Z1039 u116 116)⟩⟩,⟨⟨(R u65 Z127 65),Z1355,Z2541,(R (R Z3970 u15 15) u79 79)⟩,⟨Z501,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u128 (R u124 Z3097 124) 128),Z501⟩,⟨(R Z906 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3525,(R Z906 u17 17)⟩,⟨(R u85 Z1103 85),(R (R Z2194 u44 44) u59 59),Z3775,(R u85 Z1103 85)⟩⟩,⟨⟨Z177,Z1423,Z2613,Z4054⟩,⟨(R Z538 u15 15),Z1754,Z3317,(R Z538 u15 15)⟩,⟨Z944,(R u37 Z1959 37),Z3591,Z944⟩,⟨(R u85 Z1168 85),(R u124 Z2269 124),Z3835,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z417 1),(R u85 Z1490 85),(R u62 Z2771 62),(R u1 Z417 1)⟩,⟨(R (R Z591 u28 28) u44 44),Z1796,Z3412,(R (R Z591 u28 28) u44 44)⟩,⟨(R Z985 u81 81),(R Z2034 u56 56),Z3654,(R Z985 u81 81)⟩,⟨(R u57 Z1239 57),(R u48 Z2340 48),Z3882,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1316,(R u48 Z2439 48),Z3943⟩,⟨Z480,(R u32 Z1554 32),(R u120 (R Z2908 u116 116) 120),Z480⟩,⟨(R u48 (R u32 Z797 32) 48),(R Z1843 u44 44),Z3505,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u21 Z1046 21),(R (R Z2140 u44 44) u58 58),Z3733,(R u21 Z1046 21)⟩⟩,⟨⟨Z141,(R (R Z1365 u28 28) u59 59),(R Z2562 u58 58),Z4017⟩,⟨Z505,Z1723,(R u62 Z3178 62),Z505⟩,⟨Z923,(R u37 Z1908 37),Z3560,Z923⟩,⟨(R u85 Z1109 85),(R Z2217 u123 123),Z3784,(R u85 Z1109 85)⟩⟩,⟨⟨Z183,Z1434,Z2636,Z4103⟩,⟨Z547,Z1758,Z3321,Z547⟩,⟨(R Z957 u17 17),(R u37 Z1972 37),Z3616,(R Z957 u17 17)⟩,⟨(R u32 Z1187 32),(R Z2299 u61 61),Z3861,(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z443 65),(R u32 Z1501 32),(R (R Z2804 u117 117) u126 126),(R u65 Z443 65)⟩,⟨Z617,Z1800,Z3427,Z617⟩,⟨Z1002,Z2064,Z3661,Z1002⟩,⟨(R u57 Z1251 57),(R u48 Z2344 48),Z3895,(R u57 Z1251 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z1274 121),Z2373,Z3911⟩,⟨Z460,(R u62 (R u32 Z1513 32) 62),(R (R Z2829 u53 53) u56 56),Z460⟩,⟨Z683,(R Z1813 u97 97),Z3437,Z683⟩,⟨Z1016,(R u57 Z2080 57),Z3690,Z1016⟩⟩,⟨⟨Z88,(R Z1336 u122 122),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3951⟩,⟨Z491,(R u63 Z1566 63),(R u121 Z2939 121),Z491⟩,⟨Z896,(R Z1868 u116 116),Z3512,Z896⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2166 u122 122),Z3759,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z156,Z1378,(R (R Z2588 u116 116) u122 122),Z4026⟩,⟨Z516,Z1732,(R u62 (R (R Z3183 u58 58) u61 61) 62),Z516⟩,⟨(R Z930 u81 81),(R u101 Z1932 101),Z3569,(R Z930 u81 81)⟩,⟨(R u21 Z1131 21),Z2251,Z3820,(R u21 Z1131 21)⟩⟩,⟨⟨(R Z295 u69 69),(R u21 Z1449 21),(R (R Z2645 u116 116) u123 123),Z4116⟩,⟨(R Z560 u79 79),Z1770,Z3328,(R Z560 u79 79)⟩,⟨Z969,(R u101 Z1997 101),Z3635,Z969⟩,⟨(R Z1205 u56 56),(R u101 Z2316 101),Z3875,(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1294,(R u63 (R u48 Z2385 48) 63),Z3924⟩,⟨Z471,(R u62 Z1519 62),(R u128 (R u120 Z2887 120) 128),Z471⟩,⟨Z722,Z1824,Z3449,Z722⟩,⟨Z1029,(R u121 Z2102 121),Z3713,Z1029⟩⟩,⟨⟨(R u65 Z116 65),(R Z1340 u122 122),(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R Z3964 u15 15) u79 79)⟩,⟨Z498,(R (R (R Z1604 u79 79) u96 96) u127 127),(R u121 Z2943 121),Z498⟩,⟨Z901,(R u101 Z1889 101),Z3519,Z901⟩,⟨(R u21 Z1080 21),Z2170,Z3764,(R u21 Z1080 21)⟩⟩,⟨⟨Z173,(R Z1392 u123 123),Z2594,Z4040⟩,⟨Z528,Z1750,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z528⟩,⟨(R Z934 u81 81),(R u101 Z1937 101),Z3575,(R Z934 u81 81)⟩,⟨(R u85 Z1156 85),(R u124 Z2263 124),Z3825,(R u85 Z1156 85)⟩⟩,⟨⟨Z402,(R u85 Z1475 85),Z2663,Z402⟩,⟨(R Z587 u44 44),Z1782,Z3337,(R Z587 u44 44)⟩,⟨Z980,(R u48 Z2022 48),Z3651,Z980⟩,⟨(R u120 Z1227 120),(R u48 Z2330 48),Z3879,(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨Z61,(R (R Z1312 u28 28) u58 58),(R u63 Z2394 63),Z3932⟩,⟨Z475,(R (R Z1550 u96 96) u126 126),(R u128 (R u120 Z2899 120) 128),Z475⟩,⟨(R u48 (R u32 Z793 32) 48),(R Z1839 u44 44),Z3491,(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1040 u116 116),Z2117,Z3721,(R Z1040 u116 116)⟩⟩,⟨⟨(R u65 Z128 65),Z1358,Z2551,(R (R Z3971 u15 15) u79 79)⟩,⟨Z502,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),Z502⟩,⟨(R Z908 u17 17),Z1905,Z3545,(R Z908 u17 17)⟩,⟨(R u85 Z1104 85),(R (R Z2195 u44 44) u59 59),Z3776,(R u85 Z1104 85)⟩⟩,⟨⟨Z178,(R u124 Z1424 124),(R Z2615 u59 59),Z4055⟩,⟨Z541,Z1755,Z3318,Z541⟩,⟨Z945,(R u37 Z1960 37),Z3613,Z945⟩,⟨(R u85 Z1170 85),(R Z2271 u112 112),Z3837,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z434 65),(R u85 Z1493 85),(R (R Z2776 u53 53) u56 56),(R u65 Z434 65)⟩,⟨Z594,Z1797,Z3415,Z594⟩,⟨Z989,(R u120 Z2043 120),Z3656,Z989⟩,⟨(R u57 Z1242 57),(R u62 (R u48 Z2341 48) 62),Z3883,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1317,(R u48 Z2444 48),Z3944⟩,⟨Z481,(R u63 (R u32 Z1557 32) 63),(R u57 Z2926 57),Z481⟩,⟨Z814,(R Z1844 u44 44),Z3506,Z814⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2143 u44 44) u58 58),Z3735,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z149,(R (R Z1366 u28 28) u59 59),(R Z2565 u58 58),Z4018⟩,⟨Z506,Z1724,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z506⟩,⟨Z924,(R u37 Z1909 37),Z3563,Z924⟩,⟨(R u85 Z1111 85),(R Z2219 u123 123),Z3787,(R u85 Z1111 85)⟩⟩,⟨⟨Z185,(R u124 Z1435 124),Z2639,Z4104⟩,⟨Z548,(R Z1760 u97 97),Z3322,Z548⟩,⟨(R Z959 u17 17),(R u101 Z1985 101),Z3617,(R Z959 u17 17)⟩,⟨(R u32 Z1190 32),(R u101 Z2304 101),Z3866,(R u32 Z1190 32)⟩⟩,⟨⟨(R u65 Z447 65),(R u62 (R u32 Z1504 32) 62),Z2806,(R u65 Z447 65)⟩,⟨(R (R Z639 u5 5) u15 15),Z1801,Z3432,(R (R Z639 u5 5) u15 15)⟩,⟨(R Z1011 u28 28),(R u57 Z2067 57),Z3663,(R Z1011 u28 28)⟩,⟨(R Z1256 u17 17),(R u62 (R u48 Z2345 48) 62),(R (R Z3897 u15 15) u79 79),(R Z1256 u17 17)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
